# signet-ring — Sign のもう一つの実装

[Sign](https://github.com/johnny-shaman/Sign) の alpha1 を、Python のインタープリタと AArch64 のコンパイラで実装したもの。
仕様は johnny-shaman/Sign の alpha1（README と `alpha1/docs` の R・V の規則。最上位）に従い、alpha1 が黙っている所は `documents/` で補う。仕様は設計者のもので、実装が仕様と食い違えば実装を直す。

版: `alpha1 実装 2026-12-02 12:45 JST`（`python3 sign_interp.py --version`）。基準にした仕様は johnny-shaman/Sign 54acc07f（2026-11-29）。

## 中身

| 場所 | 中身 |
| --- | --- |
| `sign_interp.py` | インタープリタ（`--strict`・`--check-int`・`--asm` ほか）。REPL も兼ねる |
| `sign_asm.py` ほか `sign_*.py` | AArch64 のコンパイラ（`sign_interp.py --asm` から呼ぶ）と周りの道具・装置 |
| `sign_sir.py` | SIR(strict の正規化中間表現)。コンパイラの別の道 `--via-sir` で使う(`docs/sir/README.md`) |
| `formal/lean/` | SIR の評価器の意味(Lean。`test_sirz_lean.py`・`test_sirzc_lean.py` が突き合わせる) |
| `std.sn` | 実装が用意した標準の部品（並び `arr_`・メモリの文字列 `str_`・印字ほか） |
| `a64emu.py` | `--target=bare` のアセンブリを走らせる小さな模擬機（試験用） |
| `dt.py` | インタープリタとコンパイラを全試験で比べる道具 |
| `tests/` | 試験の源（`cases*.txt`）と基準（`baseline/`） |
| `samples/` | 見本（`layer : 1`。`DEMOS.md` に動かし方） |

## 動かし方

```bash
python3 sign_interp.py samples/ja/primes.sn                  # インタープリタ(既定のモード)
python3 sign_interp.py --strict file.sn                   # 仕様どおりの読み(値の段も)
python3 sign_interp.py --asm file.sn > out.s                # コンパイラ
python3 a64emu.py out.s                                   # 模擬機で走らせる
python3 sign_interp.py --asm --strict --via-sir file.sn > out.s   # 別の道: SIR を通して出す(下げられない形はふつうの道)
```

- 日本語などU+0080 以上の文字を書くファイルは、置き場の option.ms に `charset : `utf32`` を書く(仕様の既定は ascii で、インタープリタもコンパイラも断る。option_ms_schema.md §4.2・§6)。日本語の見本は `samples/ja/` にある。
- 既定のモードは、`--strict` の読む段が通る源を `--strict` の値の段で走らせ、断る源だけ前からの読みで走らせる。Int は桁無し（実装の決め）。
- ファイルの最後の行の値は出さない（V9）。答えは `print` の類で出す。REPL は値を出す。
- layer はファイルの置き場所から親へ `option.ms` を探して決める（無ければ L4）。

## 試験

リポジトリの根で走らせる（作業のファイル `t.sn`・`t.s` を根に作る）。

```bash
python3 dt.py tests/cases41.txt strict                     # --strict どうしで比べる
DT_CHECKINT=1 python3 dt.py tests/cases41.txt default      # 既定のモード(インタープリタは --check-int)
```

- 出力を `tests/baseline/<名前>.strict.out`・`<名前>.default.ci.out` と比べる。行末の `<<<` は両者の答えが違う所。
- `cases79.txt` は countersign の試験の源(出どころは `cases79_origin.tsv`)。
- ほかに `python3 test_laws.py`(法則ごとの試験。countersign から移した。期待の違う物は `test_laws_signet.py` に理由つき)、`python3 test_sir.py`(SIR の道)と、countersign から移した `test_*.py`。くわしくは `docs/port_countersign.md` の「試験を移した」。
- `cases74.txt`（番地の演算の表）は layer で答えが変わる。L4 の基準は `cases74.L4.strict.out`（`option.ms` の無い場所で走らせる）、L0 の基準は `cases74.L0.*.out`（`tests/L0/option.ms` と同じ `layer : 0` の場所で走らせる）。
- `cases90.txt`・`cases93.txt`（メモリへの書き込みと読み返し）は、`tests/L1/option.ms` と同じ `layer : 1` の場所でも走らせ、`<名前>.L1.*.out` と比べる(`ci_dt.sh` も、L1 の基準がある試験は L1 でも比べる)。`option.ms` の無い場所(layer 4)では、幅つきの番地の算術が `!_` になって書き込みが届かず、読み返しが 0 のままになる試験があるので、画素などの書いた値は L1 で確かめる。
- `cases86.txt`〜`cases93.txt` は、tanioka/signet-ring で `cases78`〜`cases85` と呼んでいた試験(2026-12-02 に ring-of-signs へ混ぜた時、ring-of-signs 側の `cases78`〜`cases81` と名前がぶつかったので付け替えた)。

## 決めごと（利用者の決め・実装の決め）

- 【仕様】と【実装】を分けて書く。仕様の不備は設計者への問いとして記録する（仕様は書き換えない）。
- コンパイラは、仕様が決めていて出せない形を名指しで断る。誤った値は出さない。
- コンパイラで比べる時は、インタープリタに `--check-int` を付ける。
- 書いていない番地の読みは、普通のメモリだけ 0、装置の帯（`0x09000000`〜`0x09FFFFFF`）は `!_`。
- 関数の番地を答えに含む形は、番地を印の数にして出す。

## 文書

claude.ai の文書（2026-11-30 に書き出し）を Markdown にしたもの。元の文書が新しくなれば、こちらも書き出し直す。

| ファイル | 中身 |
| --- | --- |
| [`docs/spec_lag_list.md`](docs/spec_lag_list.md) | 仕様の文書で遅れている所の一覧（documents/・alpha1/docs・実装） |
| [`docs/interp_vs_compiler.md`](docs/interp_vs_compiler.md) | インタープリタとコンパイラの違い（答えの表示・値の表し方・メモリ・走らせ方） |
| [`docs/designer_questions.md`](docs/designer_questions.md) | 実装から設計者への問い（N11〜N20 を含む） |
| [`docs/discussions_check.md`](docs/discussions_check.md) | 設計者の例（Discussions）とインタープリタの照合（2026-11-30 17:19 の版で再照合。試しは `tests/discussions/`） |
| [`docs/spec_audit_2026-12-01.md`](docs/spec_audit_2026-12-01.md) | 仕様の総点検: 未解決の問いを仕様の文書で裁いた結果・documents/ の遅れ・直した実装 |
| [`docs/sir/README.md`](docs/sir/README.md) | SIR を通す別の道(`--asm --via-sir`)。signet-ring で変えた所・確かめ・Lean |
| [`docs/port_countersign.md`](docs/port_countersign.md) | countersign の変更(2026-11-19 以後)を移した記録。1本ごとの扱いとわけ |

## 関係するリポジトリ

- [johnny-shaman/Sign](https://github.com/johnny-shaman/Sign) — 仕様（documents/・alpha1）
- [tanioka/countersign](https://github.com/tanioka/countersign) — 別系統の実装と Lean の証明

## 既知の違い(直していない)

- 標準入力の終わりで、UART を直に読んだ `@0x9000000` は、評価器では `!_`、コンパイルしたコードでは生の語(Int のいちばん小さい数の下、-9223372036854775808)になる。`(@U) | 3` は評価器で 3、コンパイルしたコードでは 3 にならない。`std.sn` の行を読む関数は終わりを負の数で見分けるので、どちらでも正しく動く。

## ゲーム機(sign_console.py)の値の読み

- 既定のモードの決め方は `sign.py` と同じ(`--strict` の読む段が通る源は `--strict` の値の段、断る源は前からの読み)。`--strict` と `--layer=N` も使える。
- 番地を計算するゲームの置き場には `option.ms`(`layer : 1`)が要る。

## std.sn と layer

- 【仕様】番地の計算(`0x… + 0x…` など)を書けるのは layer 0〜3 のファイルだけ。`option.ms` に `layer` の無い置き場のファイルは layer 4 で、番地の計算の答えは `!_`(alpha1 R62)。装置を自分で動かすプログラムの置き場には、`option.ms` に `layer : 1` と書く。
- 【実装】`std.sn` は実装の物なので、置き場に依らず layer 1 と読む。隣に `std.sn` が無ければ、処理系に付いている物を読む。だから `option.ms` を書かなくても `print_int` などは動く。
- 【実装】コマンド行の `--layer N`(`--layer=N`)は、option.ms より先に効く(`--charset` と同じ)。`std.sn` には効かない。
- 【実装】既定のモードでも、layer 4 で番地を計算した所を警告する(address-layer4。名前は仮)。コンパイラは、layer の違うファイルを取り込んだプログラムの layer 4 の側に番地の計算があれば、`!_` とせずに断り、option.ms の書き方を言う。
- 試験: `test_std_layer.py`。

## コンパイラの資源の上限

走っている行を打ち切って知らせ、答えは `!_`、次の行は走る【仕様】(value_spec V10・V11)。出し方と上限の数は【実装】。

- 深さ: スタックの残りで決める(`--target=linux`・`--target=bare`)。`--par` では限界をスレッドごとに持ち、どのスレッドで尽きても、主スレッドの走っている行へ戻る。検査するのは、自分へ戻る関数のうち Int を返す物だけで、ほかの深すぎる再帰は知らせを出して終わる(linux)。
- 計算の量: `--work-limit[=N]`(既定の N は 20,000,000)を付けたときだけ、1 行の中で再帰する関数に入る・末尾の輪を回る回数を数える。`--target=linux` だけで、`--par` とは併せられない。定義の右辺(行の外)で尽きたら、知らせを出して止まる。
- 試験: `test_row_cut.py`・`test_limits.py`(`--par` は qemu で本物のスレッドを使う)。
