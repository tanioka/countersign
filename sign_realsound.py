"""sign_realsound.py — `--real-dev` の音の装置(0x9800000)の中継ルーチン(AArch64 アセンブリ)。

処理系の Sound(sign_audio.py)と同じ番地の並び(PATH PLEN FREQ MS VOL GO RET BUSY TIMBRE)・同じ命令(1 PLAY 2 TONE 3 STOP)・同じエラー番号を、
Linux の子プロセス `/usr/bin/aplay -q`(alsa-utils。Raspberry Pi OS には入っている)で動かす。ALSA を直に叩く代わりに、WAV を aplay の標準入力に渡す。
  - PLAY: 名前(PATH・PLEN。作業フォルダの中だけ。openat2 + RESOLVE_BENEATH。sys 装置と同じ検査)を開き、先頭 12 バイトが RIFF....WAVE であること・1 GiB 以下であることを確かめ、
    その fd を aplay の標準入力にして fork + execve。すぐ戻る。
  - TONE: FREQ(20〜20000)・MS(1〜10000)・VOL(0〜100)・TIMBRE(0〜7)の音を、処理系の sign_audio.tone_samples と同じ整数の手順・同じ表で作り
    (48000 Hz・16 ビット・モノラル。標本は 1 つずつ同じ)、memfd に WAV として作って渡す。
  - 鳴らしている最中の新しい PLAY・TONE: 前の音は止めずに、もう 1 つ aplay を起こして重ねる(混ぜるのは PipeWire・PulseAudio・ALSA の dmix)。
    子の pid は 8 枠(MAXV)に置き、埋まっていれば古い音の枠から SIGTERM を送って待ってから使う。STOP: すべての aplay に SIGTERM を送って待つ。
    BUSY: wait4(WNOHANG) で、どれか 1 つでも aplay が生きているか聞く(終わった子は片付けて枠を空ける)。
  - 子は prctl(PR_SET_PDEATHSIG, SIGTERM) を付けるので、プログラムが終わると鳴りやむ(処理系の close と同じ)。
  - エラー: 引数が範囲外・WAV でない -22、見つからない -2(ディレクトリも)、作業フォルダの外 -13、aplay が無い -19、memfd や fork の失敗 -5。
実装の決め(処理系との違い): ① 音を出す手段は aplay だけ(paplay・pw-play・ffplay は探さない)。aplay が音の装置を開けなかった場合は、BUSY がすぐ 0 になるだけで RET は 0 のまま。
  ③ 環境変数は起動時のものをそのまま aplay に渡す(PipeWire・PulseAudio の接続に XDG_RUNTIME_DIR が要るため)。
  ④ 名前の UTF-8 の正しさは見ない(sys 装置と同じ)。
実機では未実行(疑似カーネルで確認)。"""
import math

from sign_audio import RATE, TIMBRES, BANDS, MAXV, wave_table, timbre_params, _SM
SNDPATH = b"/usr/bin/aplay\0"


def _imm(reg, v):
    from sign_asm import emit_imm
    out = []; emit_imm(out, reg, v); return out


def _adr(reg, sym):
    return ["\tadrp %s, %s" % (reg, sym), "\tadd %s, %s, :lo12:%s" % (reg, reg, sym)]


def shim():
    L = []
    add = lambda *xs: L.extend(xs)
    add("// ===== 音 (0x98…) =====", "")
    # 状態 _sign_snd: 0 PATH / 8 PLEN / 16 FREQ / 24 MS / 32 VOL / 40 RET / 48 (使わない) / 56 初期化済み / 64 TIMBRE / 72 次に使う枠
    # 鳴っている音の子(aplay)の pid は _sign_snd_pids の 8 枠(MAXV)。重ねて鳴らし、枠が埋まっていれば、次に使う枠(いちばん古い音)を止めて使う
    add("_sign_dev_snd_init:")
    add(*_adr("x15", "_sign_snd"))
    add("\tldr x2, [x15, #56]", "\tcbnz x2, 1f", "\tmov x2, #1", "\tstr x2, [x15, #56]", "\tmov x2, #440", "\tstr x2, [x15, #16]", "\tmov x2, #200", "\tstr x2, [x15, #24]", "\tmov x2, #100", "\tstr x2, [x15, #32]", "1:", "\tret", "")
    # 枠 x0 の音を止める(SIGTERM を送って待つ)
    add("_sign_dev_snd_kill1:", "\tstp x29, x30, [sp, #-48]!", "\tmov x29, sp", "\tlsl x4, x0, #3")
    add(*_adr("x3", "_sign_snd_pids"))
    add("\tldr x0, [x3, x4]", "\tcbz x0, 1f", "\tstr xzr, [x3, x4]", "\tstr x0, [sp, #16]", "\tmov x1, #15", "\tmov x8, #129", "\tsvc #0",
        "\tldr x0, [sp, #16]", "\tadd x1, sp, #24", "\tmov x2, #0", "\tmov x3, #0", "\tmov x8, #260", "\tsvc #0", "1:", "\tldp x29, x30, [sp], #48", "\tret", "")
    # 鳴っている音をすべて止める
    add("_sign_dev_snd_stop:", "\tstp x29, x30, [sp, #-32]!", "\tmov x29, sp", "\tstr xzr, [sp, #16]",
        "1:", "\tldr x0, [sp, #16]", "\tcmp x0, #%d" % MAXV, "\tb.ge 2f", "\tbl _sign_dev_snd_kill1", "\tldr x0, [sp, #16]", "\tadd x0, x0, #1", "\tstr x0, [sp, #16]", "\tb 1b",
        "2:", "\tldp x29, x30, [sp], #32", "\tret", "")
    # どれかが鳴っているか → x0。鳴り終わった子は wait4(WNOHANG) で片付けて枠を空ける(以後は聞かない)
    add("_sign_dev_snd_busy:", "\tstp x29, x30, [sp, #-48]!", "\tmov x29, sp", "\tstr xzr, [sp, #32]", "\tstr xzr, [sp, #40]",
        "1:", "\tldr x4, [sp, #32]", "\tcmp x4, #%d" % MAXV, "\tb.ge 4f", "\tlsl x4, x4, #3")
    add(*_adr("x3", "_sign_snd_pids"))
    add("\tldr x0, [x3, x4]", "\tcbz x0, 3f", "\tadd x1, sp, #16", "\tmov x2, #1", "\tmov x3, #0", "\tmov x8, #260", "\tsvc #0", "\tcbnz x0, 2f",
        "\tmov x0, #1", "\tstr x0, [sp, #40]", "\tb 3f",
        "2:", "\tldr x4, [sp, #32]", "\tlsl x4, x4, #3")
    add(*_adr("x3", "_sign_snd_pids"))
    add("\tstr xzr, [x3, x4]",
        "3:", "\tldr x4, [sp, #32]", "\tadd x4, x4, #1", "\tstr x4, [sp, #32]", "\tb 1b",
        "4:", "\tldr x0, [sp, #40]", "\tldp x29, x30, [sp], #48", "\tret", "")
    # 使う枠を選ぶ → x0。次に使う枠(+72)から順に空きを探す。無ければ次に使う枠(いちばん古い音)を止めて使う。次に使う枠を選んだ枠の次へ進める
    add("_sign_dev_snd_slot:", "\tstp x29, x30, [sp, #-32]!", "\tmov x29, sp", "\tbl _sign_dev_snd_busy")
    add(*_adr("x15", "_sign_snd"))
    add("\tldr x5, [x15, #72]", "\tmov x6, #0")
    add(*_adr("x3", "_sign_snd_pids"))
    add("1:", "\tcmp x6, #%d" % MAXV, "\tb.ge 2f", "\tadd x0, x5, x6", "\tand x0, x0, #%d" % (MAXV - 1), "\tlsl x4, x0, #3", "\tldr x1, [x3, x4]", "\tcbz x1, 3f",
        "\tadd x6, x6, #1", "\tb 1b",
        "2:", "\tmov x0, x5", "\tstr x0, [sp, #16]", "\tbl _sign_dev_snd_kill1", "\tldr x0, [sp, #16]")
    add(*_adr("x15", "_sign_snd"))
    add("3:", "\tadd x1, x0, #1", "\tand x1, x1, #%d" % (MAXV - 1), "\tstr x1, [x15, #72]", "\tldp x29, x30, [sp], #32", "\tret", "")
    # 起動: x0 = 標準入力にする fd → x0 = 0 か -19(aplay が無い)か -5(fork 失敗)。fd は閉じない
    add("_sign_dev_snd_start:", "\tstp x29, x30, [sp, #-64]!", "\tmov x29, sp", "\tstr x0, [sp, #16]", "\tmov x0, #-100")
    add(*_adr("x1", "_sign_snd_path"))
    add("\tmov x2, #1", "\tmov x3, #0", "\tmov x8, #48", "\tsvc #0", "\tcmp x0, #0", "\tb.ge 1f", "\tmov x0, #-19", "\tb 9f",
        "1:", "\tbl _sign_dev_snd_slot", "\tstr x0, [sp, #48]", "\tmov x0, #17", "\tmov x1, #0", "\tmov x2, #0", "\tmov x3, #0", "\tmov x4, #0", "\tmov x8, #220", "\tsvc #0",
        "\tcmp x0, #0", "\tb.lt 8f", "\tb.eq 5f")
    add(*_adr("x15", "_sign_snd"))
    add(*_adr("x3", "_sign_snd_pids"))
    add("\tldr x4, [sp, #48]", "\tlsl x4, x4, #3", "\tstr x0, [x3, x4]", "\tmov x0, #0", "\tb 9f",
        "8:", "\tmov x0, #-5", "\tb 9f",
        "5:", "\tmov x0, #1", "\tmov x1, #15", "\tmov x8, #167", "\tsvc #0",                         # 子: 親が死んだら SIGTERM
        "\tldr x0, [sp, #16]", "\tmov x1, #0", "\tmov x2, #0", "\tmov x8, #24", "\tsvc #0")           # dup3(fd, 0, 0)
    add(*_adr("x1", "_sign_snd_a0"))
    add("\tstr x1, [sp, #24]")
    add(*_adr("x1", "_sign_snd_a1"))
    add("\tstr x1, [sp, #32]", "\tstr xzr, [sp, #40]")
    add(*_adr("x0", "_sign_snd_path"))
    add("\tadd x1, sp, #24")
    add(*_adr("x2", "_sign_envp"))
    add("\tldr x2, [x2]", "\tmov x8, #221", "\tsvc #0", "\tmov x0, #127", "\tmov x8, #94", "\tsvc #0",
        "9:", "\tldp x29, x30, [sp], #64", "\tret", "")
    # 命令。x0 = GO の値 → x0。枠: +16 fd +24 結果 +32 補助
    add("_sign_dev_snd_go:", "\tstp x29, x30, [sp, #-64]!", "\tmov x29, sp")
    add(*_adr("x15", "_sign_snd"))
    add("\tcmp x0, #3", "\tb.ne 1f", "\tbl _sign_dev_snd_stop", "\tmov x0, #0", "\tb .Lsg_ret",
        "1:", "\tcmp x0, #1", "\tb.eq .Lsg_play", "\tcmp x0, #2", "\tb.eq .Lsg_tone",
        ".Lsg_einval:", "\tmov x0, #-22", ".Lsg_ret:", "\tldp x29, x30, [sp], #64", "\tret")
    # PLAY
    add(".Lsg_play:", "\tldr x1, [x15, #8]", "\tsub x2, x1, #1", "\tcmp x2, #1024", "\tb.hs .Lsg_einval", "\tldr x0, [x15]", "\tbl _sign_dev_spath", "\tcmp x0, #0", "\tb.lt .Lsg_ret",
        "\tmov x0, #0", "\tbl _sign_dev_open2", "\tcmp x0, #0", "\tb.lt .Lsg_ret", "\tstr x0, [sp, #16]")
    add(*_adr("x1", "_sign_sbuf"))
    add("\tmov x2, #12", "\tmov x8, #63", "\tsvc #0", "\tcmp x0, #12", "\tb.ge 2f", "\tmov x1, #-21", "\tcmp x0, x1", "\tb.ne 3f", "\tmov x0, #-2", "\tb 5f", "3:", "\tmov x0, #-22", "\tb 5f", "2:")
    add(*_adr("x1", "_sign_sbuf"))
    add("\tldr w2, [x1]", "\tmov w3, #0x4952", "\tmovk w3, #0x4646, lsl #16", "\tcmp w2, w3", "\tb.ne 4f", "\tldr w2, [x1, #8]", "\tmov w3, #0x4157", "\tmovk w3, #0x4556, lsl #16", "\tcmp w2, w3", "\tb.ne 4f",
        "\tldr x0, [sp, #16]", "\tmov x1, #0", "\tmov x2, #2", "\tmov x8, #62", "\tsvc #0", "\tmov x1, #0x40000000", "\tcmp x0, x1", "\tb.hi 4f",
        "\tldr x0, [sp, #16]", "\tmov x1, #0", "\tmov x2, #0", "\tmov x8, #62", "\tsvc #0",
        "\tldr x0, [sp, #16]", "\tbl _sign_dev_snd_start", "\tb 5f",
        "4:", "\tmov x0, #-22",
        "5:", "\tstr x0, [sp, #24]", "\tldr x0, [sp, #16]", "\tmov x8, #57", "\tsvc #0", "\tldr x0, [sp, #24]", "\tb .Lsg_ret")
    # TONE
    add(".Lsg_tone:", "\tldr x1, [x15, #16]", "\tsub x1, x1, #20", "\tmov x2, #19980", "\tcmp x1, x2", "\tb.hi .Lsg_einval",
        "\tldr x1, [x15, #24]", "\tsub x1, x1, #1", "\tmov x2, #9999", "\tcmp x1, x2", "\tb.hi .Lsg_einval", "\tldr x1, [x15, #32]", "\tcmp x1, #100", "\tb.hi .Lsg_einval",
        "\tldr x1, [x15, #64]", "\tcmp x1, #%d" % len(TIMBRES), "\tb.hs .Lsg_einval",
        "\tmov x0, #0")
    add(*_adr("x0", "_sign_snd_a1"))
    add("\tmov x1, #1", "\tmov x8, #279", "\tsvc #0", "\tcmp x0, #0", "\tb.ge 1f", "\tmov x0, #-5", "\tb .Lsg_ret", "1:", "\tstr x0, [sp, #16]")
    add(*_adr("x15", "_sign_snd"))
    add("\tldr x2, [x15, #24]", "\tmov x1, #%d" % RATE, "\tmul x3, x1, x2", "\tmov x1, #1000", "\tudiv x3, x3, x1",            # x3 = n
        "\tldr x2, [x15, #32]", "\tmov x1, #32767", "\tmul x6, x1, x2", "\tmov x1, #100", "\tudiv x6, x6, x1", "\tmov x1, #4", "\tmul x6, x6, x1", "\tmov x1, #5", "\tudiv x6, x6, x1",   # x6 = 振幅
        "\tlsl x13, x3, #1", "\tstr x13, [sp, #32]")                                                                                 # データの長さ
    add(*_adr("x9", "_sign_sbuf"))
    add("\tmov x1, #0")
    add(*_adr("x7", "_sign_snd_hdr"))
    add("1:", "\tldrb w2, [x7, x1]", "\tstrb w2, [x9, x1]", "\tadd x1, x1, #1", "\tcmp x1, #44", "\tb.ne 1b",
        "\tadd x2, x13, #36", "\tstr w2, [x9, #4]", "\tstr w13, [x9, #40]", "\tadd x9, x9, #44")
    add("\tmov x0, x9", "\tmov x1, x3", "\tldr x2, [x15, #16]", "\tmov x3, x6", "\tldr x4, [x15, #64]", "\tbl _sign_dev_snd_synth")
    add("3:", "\tldr x13, [sp, #32]", "\tadd x13, x13, #44")                                                                           # 送る全長
    add(*_adr("x9", "_sign_sbuf"))
    add("\tmov x14, #0",
        "4:", "\tcmp x14, x13", "\tb.ge 5f", "\tldr x0, [sp, #16]", "\tadd x1, x9, x14", "\tsub x2, x13, x14", "\tmov x8, #64", "\tsvc #0", "\tcmp x0, #0", "\tb.le 6f", "\tadd x14, x14, x0", "\tb 4b",
        "5:", "\tldr x0, [sp, #16]", "\tmov x1, #0", "\tmov x2, #0", "\tmov x8, #62", "\tsvc #0", "\tldr x0, [sp, #16]", "\tbl _sign_dev_snd_start", "\tb 7f",
        "6:", "\tmov x0, #-5",
        "7:", "\tstr x0, [sp, #24]", "\tldr x0, [sp, #16]", "\tmov x8, #57", "\tsvc #0", "\tldr x0, [sp, #24]", "\tb .Lsg_ret", "")
    # 書き: x0 = 領域の中の位置, x1 = 値
    add("_sign_dev_snd_st:", "\tstp x29, x30, [sp, #-32]!", "\tmov x29, sp", "\tstr x0, [sp, #16]", "\tstr x1, [sp, #24]", "\tbl _sign_dev_snd_init", "\tldr x0, [sp, #16]", "\tldr x1, [sp, #24]",
        "\tcmp x0, #0x14", "\tb.ne 1f", "\tmov x0, x1", "\tbl _sign_dev_snd_go")
    add(*_adr("x15", "_sign_snd"))
    add("\tstr x0, [x15, #40]", "\tb 9f", "1:", "\tcmp x0, #0x20", "\tb.ne 2f", "\tstr x1, [x15, #64]", "\tb 9f", "2:", "\tcmp x0, #0x10", "\tb.hi 9f", "\tand x2, x0, #3", "\tcbnz x2, 9f", "\tlsl x0, x0, #1", "\tstr x1, [x15, x0]", "9:", "\tldp x29, x30, [sp], #32", "\tret", "")
    # 読み: x0 = 領域の中の位置 → x0
    add("_sign_dev_snd_ld:", "\tstp x29, x30, [sp, #-32]!", "\tmov x29, sp", "\tstr x0, [sp, #16]", "\tbl _sign_dev_snd_init", "\tldr x0, [sp, #16]",
        "\tcmp x0, #0x18", "\tb.ne 1f", "\tldr x0, [x15, #40]", "\tb 9f", "1:", "\tcmp x0, #0x1C", "\tb.ne 2f", "\tbl _sign_dev_snd_busy", "\tb 9f",
        "2:", "\tcmp x0, #0x20", "\tb.ne 3f", "\tldr x0, [x15, #64]", "\tb 9f",
        "3:", "\tcmp x0, #0x10", "\tb.hi 8f", "\tand x2, x0, #3", "\tcbnz x2, 8f", "\tlsl x0, x0, #1", "\tldr x0, [x15, x0]", "\tb 9f", "8:", "\tmov x0, #0", "9:", "\tldp x29, x30, [sp], #32", "\tret", "")
    # 音を作る: x0 = 標本を書く所, x1 = 標本の数 n, x2 = 高さ, x3 = 振幅, x4 = 音色。sign_audio.tone_samples と 1 標本ずつ同じ。
    # 補助の約束(x19〜x28 を使わない)に合わせ、x5〜x17 に載せ、減衰・sustain・A→B の係数は枠に置く(+16 kd / +24 s30 / +32 km)
    add("_sign_dev_snd_synth:", "\tstp x29, x30, [sp, #-48]!", "\tmov x29, sp", "\tmov x12, x0", "\tmov x10, x1", "\tmov x11, x3")
    add("\tmov x0, #0", "\tmov x1, #%d" % BANDS[0], "1:", "\tcmp x2, x1", "\tb.ls 2f", "\tadd x0, x0, #1", "\tlsl x1, x1, #1", "\tb 1b", "2:",      # x0 = 帯
        "\tmov x1, #%d" % len(BANDS), "\tmul x1, x4, x1", "\tadd x1, x1, x0", "\tlsl x1, x1, #3")
    add(*_adr("x3", "_sign_snd_wtix"))
    add("\tadd x3, x3, x1", "\tldr w0, [x3]", "\tldr w1, [x3, #4]")
    add(*_adr("x13", "_sign_snd_wt"))
    add("\tadd x14, x13, x1", "\tadd x13, x13, x0")
    add(*_adr("x3", "_sign_snd_tp"))
    add("\tmov x1, #40", "\tmul x1, x4, x1", "\tadd x3, x3, x1", "\tldp x16, x17, [x3]", "\tldr x0, [x3, #16]", "\tstr x0, [sp, #16]",
        "\tldr x0, [x3, #24]", "\tstr x0, [sp, #24]", "\tldr x0, [x3, #32]", "\tstr x0, [sp, #32]")
    add(*_adr("x15", "_sign_snd_sm"))
    add("\tlsl x5, x2, #32", "\tmov x1, #%d" % RATE, "\tudiv x5, x5, x1", "\tmov x6, #0", "\tmov x7, #0x40000000", "\tmov x8, #0x40000000", "\tmov x9, #0")
    add("3:", "\tcmp x9, x10", "\tb.ge 9f",
        "\tlsr x0, x6, #22", "\tlsl x0, x0, #2", "\tlsr x1, x6, #6", "\tand x1, x1, #0xFFFF", "\tadd x4, x0, #4",
        # A の表 → x2 = va
        "\tldr w2, [x13, x0]", "\tlsl x2, x2, #32", "\tasr x2, x2, #32", "\tldr w3, [x13, x4]", "\tlsl x3, x3, #32", "\tasr x3, x3, #32",
        "\tsub x3, x3, x2", "\tmul x3, x3, x1", "\tasr x3, x3, #16", "\tadd x2, x2, x3",
        # B の表 → x3 = vb
        "\tldr w3, [x14, x0]", "\tlsl x3, x3, #32", "\tasr x3, x3, #32", "\tldr w4, [x14, x4]", "\tlsl x4, x4, #32", "\tasr x4, x4, #32",
        "\tsub x4, x4, x3", "\tmul x4, x4, x1", "\tasr x4, x4, #16", "\tadd x3, x3, x4",
        "\tsub x2, x2, x3", "\tmul x2, x2, x8", "\tasr x2, x2, #30", "\tadd x3, x3, x2",                        # x3 = w
        # 立ち上がり → x0
        "\tmov x0, #32768", "\tcmp x9, x16", "\tb.ge 4f", "\tlsl x1, x9, #8", "\tudiv x1, x1, x16", "\tlsl x1, x1, #2", "\tldr w0, [x15, x1]", "4:",
        # 立ち下がり → x4
        "\tmov x4, #32768", "\tsub x2, x10, #1", "\tsub x2, x2, x9", "\tcmp x2, x17", "\tb.ge 5f", "\tlsl x1, x2, #8", "\tudiv x1, x1, x17", "\tlsl x1, x1, #2", "\tldr w4, [x15, x1]", "5:",
        "\tmul x0, x0, x4", "\tasr x0, x0, #15", "\tasr x1, x7, #15", "\tmul x0, x0, x1", "\tasr x0, x0, #15",   # x0 = e
        "\tmul x3, x3, x11", "\tasr x3, x3, #15", "\tmul x3, x3, x0", "\tasr x3, x3, #15",                     # 標本
        "\tlsl x1, x9, #1", "\tstrh w3, [x12, x1]",
        "\tldr x1, [sp, #24]", "\tsub x1, x1, x7", "\tldr x2, [sp, #16]", "\tmul x1, x1, x2", "\tasr x1, x1, #30", "\tadd x7, x7, x1",   # 減衰
        "\tldr x2, [sp, #32]", "\tmul x1, x8, x2", "\tasr x1, x1, #30", "\tsub x8, x8, x1",                 # A → B
        "\tadd x6, x6, x5", "\tand x6, x6, #0xFFFFFFFF", "\tadd x9, x9, #1", "\tb 3b",
        "9:", "\tldp x29, x30, [sp], #48", "\tret", "")
    return L


def hdr():
    le = lambda v, n: list(int(v).to_bytes(n, "little"))
    return list(b"RIFF") + le(0, 4) + list(b"WAVEfmt ") + le(16, 4) + le(1, 2) + le(1, 2) + le(RATE, 4) + le(RATE * 2, 4) + le(2, 2) + le(16, 2) + list(b"data") + le(0, 4)


def data_lines():
    words = lambda vs: ["\t.word " + ", ".join(str(v & 0xFFFFFFFF) for v in vs[i:i + 32]) for i in range(0, len(vs), 32)]
    quads = lambda vs: ["\t.quad %d" % v for v in vs]
    uniq, ix = {}, []                                   # 同じ表は 1 つにまとめる。_sign_snd_wtix: (音色 × 10 + 帯) ごとに A と B の表の位置(バイト)
    for tb in range(len(TIMBRES)):
        for j in range(len(BANDS)):
            for w in (0, 1):
                key = tuple(wave_table(tb, j, w))
                if key not in uniq: uniq[key] = len(uniq) * (len(key) * 4)
                ix.append(uniq[key])
    tp = [v for tb in range(len(TIMBRES)) for v in timbre_params(tb)]
    ro = ["\t.section .rodata", "_sign_snd_path:", "\t.byte " + ", ".join(str(b) for b in SNDPATH), "_sign_snd_a0:", "\t.byte " + ", ".join(str(b) for b in b"aplay\0"),
          "_sign_snd_a1:", "\t.byte " + ", ".join(str(b) for b in b"-q\0"), "_sign_snd_hdr:", "\t.byte " + ", ".join(str(b) for b in hdr()),
          "\t.balign 8", "_sign_snd_tp:"] + quads(tp) + ["_sign_snd_wtix:"] + words(ix) + ["_sign_snd_sm:"] + words(_SM) + \
         ["_sign_snd_wt:"] + [ln for key in uniq for ln in words(list(key))]
    return ro, ["\t.balign 8", "_sign_snd:", "\t.skip 80", "_sign_snd_pids:", "\t.skip %d" % (8 * MAXV), "_sign_envp:", "\t.skip 8"]
