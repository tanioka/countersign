# countersign — Sign 言語のインタープリタとコンパイラ

<p align="center"><img src="assets/countersign_logo.svg" width="480" alt="countersign のロゴ。紺の左の角かっこと朱の右の角かっこが等号をはさむしるしと、i の点がチェックになった countersign の文字"></p>

[Sign](https://github.com/johnny-shaman/Sign) は、岡崎 登氏が設計したプログラミング言語です。`if` も `for` も `return` も使わず、短い記号の式だけでプログラムを書きます。このリポジトリは、Sign を動かす**もう一つの実装**です。Python のインタープリタと、Raspberry Pi で走る機械語を出すコンパイラが入っています。

| ゲーム | 並べ替えを見せる | ライフゲーム |
|:---:|:---:|:---:|
| ![果物を落として、同じ物をくっつけるゲーム](docs/images/suika.gif) | ![棒グラフが小さい順に並んでいく](docs/images/sort.gif) | ![升目の生き物が増えたり減ったりする](docs/images/life.gif) |
| [`suika_flat.sn`](samples/suika_flat.sn) | [`sort_viz.sn`](samples/sort_viz.sn) | [`life.sn`](samples/life.sn) |

どれも Sign だけで書いた見本を、この処理系で走らせた画面です。

## どんな言語か

[`samples/readme_demo.sn`](samples/readme_demo.sn) の全部です。

```
`std.sn`@~

fact : n ?
	n < 2 : 1
	n * (fact (n - 1))

hello : [~name] ? println `Hello, ` name

hello `Sign`
println_int (fact 10)
println_int ((3 > 5) | 99)
```

```
$ python3 sign.py samples/readme_demo.sn
Hello, Sign
3628800
99
```

- **関数は空白で呼びます。** `fact 10` のように、名前の後ろに値を並べるだけです。
- **`if` はありません。** `条件 : 値` の行を並べ、最初に成り立った行の値が答えになります。
- **`for` もありません。** 繰り返しは、自分を呼ぶことで書きます。
- **「偽」と「値が無い」は同じ物です。** `3 > 5` は成り立たないので値が無く、`| 99` の右側が答えになります。
- **番地を直接読み書きできます。** `@` で読み、`#` で書きます。画面・センサー・LED も番地の読み書きで動かします(装置は、この実装が足した物です)。

## すぐ試す

Python 3.12 以上があれば、ほかに入れる物はありません。

```bash
git clone https://github.com/tanioka/countersign
cd countersign
python3 sign.py                                                      # 1 行ずつ打って試す
python3 sign_console.py samples/life.sn --display=window:4:128x96    # 窓で動かす(tkinter が要る)
python3 tools/thermometer.py --practice                              # 温度計を、部品なしで試す
```

Windows では `python3` を `python` と読み替えてください。言語だけを入れるなら[かんたんインストール](#かんたんインストール)へ。

## Raspberry Pi で温度計を作る

温湿度センサーで測り、暑くなったら LED を点け、MQTT で送り、SQLite に記録します。全部 Sign で書いてあり、Pi の上で機械語に直して走ります。Raspberry Pi 4 の実機で動かしました(2026-12-19)。

```
T=25.53 C RH=32.46 %
T=30.57 C RH=38.44 %
  LED: 点灯
```

つなぎ方と動かし方: [第11巻 第5章「温度計を作る」](books/11_raspberry-pi.md)

## 次に読む物

| したいこと | 読む物 |
| --- | --- |
| 言語を覚える | [Sign 入門](books/00_sign-nyumon.md)(2 時間ほど) |
| 短い例から始める | [動くレシピ集](books/01_recipes.md) |
| ゲームを作る | [描画とゲーム](books/03_draw-and-game.md)・[ブロックでゲーム](books/05_blocks-game.md) |
| エラーの意味を知る | [知らせとエラーの読み方](books/09_messages-and-errors.md) |
| 言語の仕様を知る | [johnny-shaman/Sign](https://github.com/johnny-shaman/Sign) の alpha2(alpha1 に空白2つ以上の余積を足した物)と alpha1 |

本の例は、処理系を直すたびに自動で走らせて、書いてある結果と照らしています。

---

ここから下は、この実装をくわしく使う人・直す人のための説明です。

## 仕様との関係

仕様は johnny-shaman/Sign の alpha2(最上位。alpha1 に足した物は `alpha2/README.md` に書かれ、読む段と値の段の規則は alpha1 と同じ)と alpha1(README と `alpha1/docs` の R・V の規則)に従い、alpha1 が黙っている所は `documents/` で補います。alpha2 で足した空白2つ以上の余積(`+ 2  * 4  5` は `[+ 2] [* 4] 5`)は既定で読み、`--no-group-space` で alpha1 の読み(空白の数を数えない)にできます。本体の枝は、条件の成り立った最初の枝の値が `!_` でも答えで(2026-12-31 の決め)、`--branch-fall` で alpha1 の読み(値が `!_` なら次の枝へ進む)にできます。仕様は設計者の物で、実装が仕様と食い違えば実装を直します。仕様の側の疑問は `docs/designer_questions.md`・`QUESTIONS_FOR_DESIGNER_*.md` に書いて設計者へ渡します。

> **2026-12-18 に処理系を入れ替えました。** それまで根にあった処理系は [`old/`](old/README.md) に、試験と Lean の証明ごとそのまま残してあります(直しません)。今の処理系は tanioka/signet-ring → tanioka/ring-of-signs から来た物です。使い方が変わった所は次の節です。

## 前の処理系から変わったこと

- **ファイルの最後の行の値は出ません**【仕様 V9】。値を見るには `println_int` などで書き出すか、REPL(`python3 sign.py`)を使います。
- **並びを関数へ渡すと、裸の口は前から 1 つずつ取ります**【仕様 R142】。`add [1 2]` は 3 です。丸ごと渡すには、受ける側を最後の括りの口 `[~xs]` にするか、渡す側で `(~xs)` と書きます。
- **番地を計算するファイルの置き場には `option.ms` に `layer : 1` が要ります**【仕様 R62】。番地に足せるのは `0x…` の差だけです(`p + (0x4 * i)`)。`samples/`・`sign_projects/`(ブロック編集)・インストーラが作る作業フォルダには、はじめから置いてあります。
- **日本語などの文字列を書くファイルの置き場には `` charset : `utf32` `` が要ります**【仕様】。
- 見本は `samples/`(日本語を使う物は `samples/ja/`)へ移りました。

## 中身

| 場所 | 中身 |
| --- | --- |
| `sign.py` / `sign_interp.py` | 起動口 / インタープリタ(REPL も兼ねる) |
| `sign_asm.py` ほか `sign_*.py` | AArch64 のコンパイラ(`sign.py --asm`)と、最適化・装置・道具 |
| `std.sn` | 実装が用意した標準の部品(印字・文字列・並び ほか)【実装】 |
| `samples/` | 見本。[`DEMOS.md`](samples/DEMOS.md) に動かし方 |
| `sign_editor.py`・`sign_blocks.html`・`sign_scratch.html`・`sign_projects/` | ブロック編集とゲーム作り(`python3 sign_editor.py`) |
| `web/` | ブロックのエディタとゲーム機を、ブラウザだけで動く Web サイトにまとめる(`python3 web/build.py --serve`。`web/README.md`) |
| `sentinel/` | 検証できる判定の見本 |
| `tests/`・`test_*.py`・`dt.py`・`a64emu.py`・`emu_cpu.py`・`emu_dev.py` | 試験 |
| `tools/thermometer.py` | **デモ: Sign の温度計**。`python3 tools/thermometer.py --practice` で部品なしでも試せる。配線は [第11巻の第5章](books/11_raspberry-pi.md) |
| `tools/pi-kit/` | Raspberry Pi の確認キットを作る道具 |
| `tools/compile_cost.py` | コンパイルにかかる時間とメモリを、この機械で測る道具(Windows・Raspberry Pi でも同じ) |
| `docs/` | 仕様との照合・設計者への問い・インタープリタとコンパイラの違い |
| `books/` | [Sign 入門とレシピ集](books/README.md)。例は `python3 books/check_books.py` が走らせて照らす |
| `old/`・`cross/` | 前の処理系(凍結)と、今の処理系との照合 |

## 動かし方

```bash
python3 sign.py samples/ja/primes.sn                      # インタープリタ(既定のモード)
python3 sign.py --strict file.sn                          # 仕様どおりの読み
python3 sign.py                                           # REPL(行の値が出る)
python3 sign_console.py samples/live_demo.sn --display=window     # ゲーム機
python3 sign.py --asm file.sn --target=linux --elf=prog   # AArch64 の実行ファイル(clang と ld.lld が要る)
python3 sign.py --asm file.sn > out.s && python3 a64emu.py out.s   # 模擬機で走らせる
```

- 既定のモードは、`--strict` の読む段が通る源を `--strict` の値の段で走らせ、断る源だけ前からの読みで走らせます。Int は桁無しです【実装】。
- layer と charset は、ファイルの置き場所から親へ `option.ms` を探して決めます。無ければ layer 4・ascii です。
- 出せた結果は `~/.cache/sign` に覚えます。源・取り込んだファイル・オプション・コンパイラがどれも同じなら、次は覚えた物をすぐ書き出します【実装】。源を直した時も、直していない関数の最適化と、`std.sn` などを読んだ結果は使い回します【実装】。使わないなら `SIGN_NO_CACHE=1` を付けます。
- コンパイラのオプションの一覧は `python3 sign.py --asm` で出ます。対象は AArch64 だけです。

## かんたんインストール

インタープリタと `std.sn` だけを入れます(コンパイラ `--asm`・試験・本は入りません)。Python 3.12 以上が要ります。置き場所は `install_manifest.txt` が決めます。

- **Linux**: `curl -fsSL https://raw.githubusercontent.com/tanioka/countersign/main/install.sh | sh`(`~/.sign` に置き、`~/.local/bin/sign` を作る。消す: `sh install.sh --uninstall`)
- **Windows 11**: `irm https://raw.githubusercontent.com/tanioka/countersign/main/install.ps1 | iex`(`%LOCALAPPDATA%\Sign` に置き、利用者の PATH に足す。消す: `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/tanioka/countersign/main/install.ps1))) -Uninstall`)

`install.sh` は Linux で試験済み(`test_install.py`)。`install.ps1` は Windows 11 の PowerShell で、入れる(`irm | iex`)・`sign` の実行・消す(`-Uninstall`、PATH からも外れる)を実機で確認済みです(2026-11-24)。`test_install.py` が見るのは中身の取り決めだけで、Windows の動作そのものは自動では試していません。

## 試験

リポジトリの根で走らせる（`dt.py` は作業のファイル `t.sn`・`t.s` を根に作る）。`test_*.py` は 1 本ずつ `python3 test_std.py` のように走らせる。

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
| [`docs/external_form.md`](docs/external_form.md) | 値の外部表現（型ごとに 1 つに決めた表示の綴りと、正規化の決まり） |
| [`docs/designer_questions.md`](docs/designer_questions.md) | 実装から設計者への問い（N11〜N20 を含む） |
| [`docs/discussions_check.md`](docs/discussions_check.md) | 設計者の例（Discussions）とインタープリタの照合（2026-11-30 17:19 の版で再照合。試しは `tests/discussions/`） |
| [`docs/spec_audit_2026-12-01.md`](docs/spec_audit_2026-12-01.md) | 仕様の総点検: 未解決の問いを仕様の文書で裁いた結果・documents/ の遅れ・直した実装 |
| [`docs/sir/README.md`](docs/sir/README.md) | SIR を通す別の道(`--asm --via-sir`)。signet-ring で変えた所・確かめ・Lean |
| [`docs/port_countersign.md`](docs/port_countersign.md) | countersign の変更(2026-11-19 以後)を移した記録。1本ごとの扱いとわけ |

## 既知の違い(直していない)

- 標準入力の番地を関数に渡して中で読む形（`rd : p ? @p` に `0x9000000` を渡す）は、入力の終わりが評価器では `!_`、コンパイルしたコード（`--real-dev`）では負の大きな数になる。組むときに知らせる。`@0x9000000` や `@UART` と、番地を書いた所で読む形はどちらも `!_`。
- 仕様が断る書き方の源は、既定のモードの評価器だけが前からの読みになることがあります(コンパイラは多くを「出せません」と断ります)。記録で答えが違うのは、空の器を手で書いた `bd 3 []` と、書いた `_` を並べた `add 1 _ _`・`inc _ _` の 3 本です。定義の終わりの空行が無いだけの源は、評価器もコンパイラも空行があるものとして読み、知らせます【実装】(`--strict` は断る。試験は `test_blank_line.py`)。
- 型の静的な読み(エディタの注釈と `sign_types.py`)は、実行せずに決めるので、値で種類が変わる所を `Atom`（決まらない）と言います。溢れや 0 回の繰り返しで答えが `!_` になる所では、型と実際の種類が違うことがあります。実行の答えには関わりません。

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

## ライセンスと出どころ

このリポジトリは、Sign 言語の **派生した実装**(インタープリタとコンパイラ)です。オリジナルのリポジトリは [johnny-shaman/Sign](https://github.com/johnny-shaman/Sign) で、**Sign Language License** に従います(全文は [`license/`](license/) に写しを置きました。正は上記リポジトリの `documents/License/` です)。

- 言語の設計・仕様・公式の実装例の著作権は、「一般社団法人 Sign Foundation」に帰属します(ライセンス §1・§2)。
- 派生したコンパイラを公開するときは、オリジナルのリポジトリを示し、ライセンスを維持すること(§2)。この節はそのための表示です。
- ゲームの窓のアイコンと、エディタのタブのアイコンは、countersign の独自のロゴです(`assets/`。作り方は `assets/README.md`)。
- Sign の実装は、公式・コピー・改変を問わず、一部でも**販売しません**(§2)。
- 無保証・「現状のまま」の提供です(§6)。準拠法は日本法です(§7)。

この節は、ライセンスの要点を実装側の言葉で写したものです。条文の解釈は、`license/` の全文とオリジナルのリポジトリを正としてください。

設計者(岡崎 登氏)には、このリポジトリの公開について確認しました。返事は「取り敢えず、無断で商用利用だけする場合は自己責任としているだけですので大丈夫です」(要旨。2026-11-19、リポジトリの持ち主を通じて受領)でした。したがって、公開と、Sign Language License の範囲での利用は差し支えありません。ただし、これは設計者からの口頭に近い回答で、このコード独自の別ライセンスを付与するものではありません。このリポジトリのライセンスは、元の Sign Language License に従います。

あわせて、設計者(一般社団法人 Sign Foundation 理事長、岡崎 登氏)から、次の 2 つの使用の許可を得ました(2026-12-30、リポジトリの持ち主を通じて受領)。

- **countersign という名前**: この実装の名前として使うこと。
- **ロゴ**: Sign のロゴを、この実装の道具(エディタ・ゲーム機)と本で使うこと。countersign の独自のロゴを作って使うこと。
