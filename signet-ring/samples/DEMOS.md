# 新しい見本(2026-11-29)

どれも既定のモードで動かします。`samples/` のフォルダで動かしてください。日本語の文字列を使う見本は `ja/` に置いています(下の「日本語を使う見本」)。

| ファイル | 何をするか | 動かし方 |
|---|---|---|
| `morse_led.sn` | 文字列をモールス信号にして、GPIO17 の LED で点滅させる | `python3 sign_console.py morse_led.sn --display=null --gpio`(練習は `--gpio=fake`) |
| `ja/primes.sn` | 200 までの素数・個数・いちばん大きい双子素数を出す。インタープリタとコンパイラで同じ出力 | `python3 sign_interp.py ja/primes.sn` / `python3 sign_interp.py --asm ja/primes.sn > primes.s` |
| `rot13.sn` | 標準入力の英字を 13 文字ずらして出す(2 回かけると元に戻る)。インタープリタとコンパイラで同じ出力 | `printf 'Hello, Sign!\n' \| python3 sign_interp.py rot13.sn` |
| `ja/wordfreq.sn` | 標準入力の英単語を数え、多い順に 10 個出す。インタープリタとコンパイラで同じ出力 | `printf 'the cat and the hat\n' \| python3 sign_interp.py ja/wordfreq.sn` |
| `sort_viz.sn` | バブルソートを 1 こまずつ棒グラフで見せる。比べている 2 本が赤、終わると緑 | `python3 sign_console.py sort_viz.sn --display=window:4:128x64` |
| `life.sn` | ライフゲーム(32×24 の升目、端はつながる)。キーで種をまき直す | `python3 sign_console.py life.sn --display=window:4:128x96` |
| `backoff.sn` | やり直しの待ち時間を倍々に延ばす計算 | `python3 sign_interp.py backoff.sn` |
| `interlock.sn` | センサーが読めない時も安全側に倒れるヒーターの制御を、純粋な関数だけで書く | `python3 sign_interp.py interlock.sn` |
| `led_pure_run.sn` | L チカを「時刻の関数」(`led_pure.sn`)として書く。止めるのは Ctrl+C | `python3 sign.py led_pure_run.sn --gpio=fake`(ゲーム機なら `python3 sign_console.py led_pure.sn --display=null --gpio=fake`) |

## つなぎ方(morse_led.sn)

GPIO17(11 番ピン)── 330Ω ── LED の長い足、LED の短い足 ── GND(9 番ピン)。`led_gpio.sn` と同じです。

## 確かめたこと

- `morse_led.sn`: `--gpio=fake --timer=virtual` で、ピンの 0/1 の並びが国際規格の長さどおり(点 1・線 3・符号の間 1・文字の間 3・語の間 7 単位)になることを確かめました。`SOS` は `1010100011101110111000101010000000…`。
- `ja/primes.sn`: インタープリタの出力と、`--asm` で出したコード(`ja/option.ms` の charset utf32)をエミュレータで走らせた出力が一致。
- `life.sn`: 升目の計算をグライダーで確かめました(4 世代で右下へ 1 升進む)。
- `rot13.sn`: インタープリタの出力と、コンパイルしたコードをエミュレータで走らせた出力が一致(日本語のバイトはそのまま通る)。ファイルの最後の行の値は、どちらも出さない(V9。2026-11-30 から既定のモードも)。
- `ja/wordfreq.sn`: インタープリタの出力と、コンパイルしてエミュレータで走らせた出力が一致。
- `sort_viz.sn`: 32 本を 300 こまで並べ終えることを、絵を書き出して確かめました。

## std.sn の並び(arr_)・メモリの文字列(str_)を置く番地

`arr_` と `str_` は 4 バイト刻みです。置き場の番地は幅 4 の `4x…` で書いてください(`std_demo.sn` の `LINE : 4x00600000` と同じ)。`0x…` は 8 バイトで読み書きするので、インタープリタでは動いても、コンパイルしたコードでは隣の要素と重なります。見本はどれも `4x…` にしました。

## コンパイラの直し

幅つきの番地を返す関数(`slot : k ? WORDS + (STD_W4 * (32 * k))`)の答えの幅が落ちて、8 バイトで読んでいました。返し方がどれも同じ幅の番地なら、その幅で読み書きするように直しました(value_representation.md §5 の、番地が幅を運ぶ読み)。`wordfreq.sn` の単語の照合がこれで正しくなりました。

## sign_console.py の直し

`sign_console.py` は取り込みの行(`` `std.sn`@~ ``)を「定義でない行」として読み飛ばしていたので、`std.sn` の関数が使えませんでした。取り込みを先に読み、自分の定義が勝つように直しました。`std.sn` を取り込むほかの見本(`aht25.sn`・`i2c_scan.sn` など)を `sign_console.py` で動かすときにも効きます。

## コンパイルするときの付け方と、実機向けの今(2026-11-30)

**日本語の文字を含む見本は `ja/` に置き、`ja/option.ms` で `charset : `utf32`` にしています**(2026-12-03)。仕様では charset の既定は ascii で、U+0080 以上の文字はコンパイルエラーです(option_ms_schema.md §4.2)。option.ms はフォルダごとの設定で、ファイルの置き場から親へ探して近いものが効き、書かないキーは親から受け継ぎます(§6。`layer : 1` は `samples/option.ms` から)。インタープリタもコンパイラも、この option.ms を読みます(ascii のフォルダで日本語を書くと、インタープリタも断る)。コマンド行の `--charset=utf32` は実装が足した上書きで、仕様にはありません。
`ja/` の見本は `echo_server.sn`・`http_get.sn`・`iot_demo.sn`・`mqtt_demo.sn`・`primes.sn`・`robust_csv.sn`・`robust_csv_stdin.sn`・`std_demo.sn`・`wd.sn`〜`wd4.sn`・`wordfreq.sn` です。取り込みは `` `../std.sn`@~ `` のように親のフォルダを指します。通常のコンパイルも `--target=linux --real-dev` も通ります。
例: `python3 sign_interp.py --asm ja/wordfreq.sn > wordfreq.s`

**仕様に合わせて直した見本**
- `ball.sn`・`star_catch.sn`・`star_rain.sn`: 絵の器を `ldart`・`ldrow` へ渡す所を `(~ART1_1)`・`(~rows)`・`(~s)` にしました。器を裸の口へ渡すと前から要素を取る(list_cheat_sheet 2026-11-21)ので、前の形はインタープリタでも絵が読めていませんでした。
- `morse_led.sn`・`mt.sn`: 文の i 番目の文字を `MSG ' (i)` にしました。`'` の右に書いた名前は欄の名前(鍵)で、仮引数の値で引くなら括ります。前の `MSG ' i` は `!_` になり、どの文字も語の間として送っていました。
- `mt.sn`: 並びの置き場を `4x00500000`(上の節)にし、空の文字列 `` `` `` を手で書かない形(`newline 0`)にしました。インタープリタの出力と、コンパイルしてエミュレータで走らせた出力が一致します。
- `sprite_demo.sn`: 絵の行(文字列)を `lrow` の裸の口 `s` へ渡す所を `(~(ART ' (r)))`・`(~s)` にしました(ball.sn と同じ理由)。前の形は文字列が前から 1 文字ずつ口に取られ、実機向けでは「種類の違う物」として断っていました。`.` の画素は `colorof` の既定の行 `_` が返す所の `!_`(R125)になり、`#` は何も書きません。インタープリタとコンパイルしたコードで、書いた画素が一致することを確かめました。

**実機向け(`--target=linux --real-dev`)でまだ通らない見本**(どれも名指しで断り、誤った値は出しません)

**外した見本(2026-11-30)**: `suika.sn`・`suika_live.sn` は、果物1つを並びにしてメモリの1つの番地に丸ごと置く作りでした。メモリに並びを置けるのはインタープリタだけの動きで、仕様のメモリは幅のある数の置き場なので、コンパイルできません。また並びを関数へ渡す所が 2026-11-21 の決まり(器を裸の口へ渡すと前から要素を取る)の前の書き方で、インタープリタでも正しく動いていませんでした。スイカゲームは、果物の項目を番地に1つずつ並べる `suika_flat.sn`(インタープリタでもコンパイルでも動く)を使ってください。

## 実機で確かめた見本(2026-12-01)

Raspberry Pi 4(64 ビットの Raspberry Pi OS、カーネル 6.18.60+rpt-rpi-v8)で、`--target=linux --real-dev --charset=utf32 --elf` で作った静的な実行ファイルを走らせ、インタープリタ(既定のモード + `--check-int`)の標準出力と比べた。次の 13 本はすべて一致した: draw\_circle・fib\_bench・lt・mt・primes・robust\_csv・se・std\_demo・rot13・echo・robust\_csv\_stdin・wordfreq・sys\_demo(標準入力は UART の読み、標準出力は UART の書き、ファイルはシステムコール装置の中継)。配線の要る見本のうち、aht25\_demo(I2C の AHT25。温度 24.5 ℃・湿度 28 % 前後を 5 回)・spi\_loopback(MOSI と MISO をつないで `1 2 3 4`)・i2c\_scan(AHT25 の `0x38` を見つけた)・led\_gpio と morse\_led(GPIO17 の LED の点滅)も実機で動いた。キットに入れた見本は、すべて実機で確かめた。

iot\_demo(2026-12-02): Pi の上で gcc と libsqlite3 で組み立て(`--pi-bundle`。SQLite の中継は `sign_db.c`)、試しのブローカー(`tools/pi-kit/broker.py`)を相手に走らせた。AHT25 で 6 回測り(24.91〜24.95 ℃)、`iot.db` に 6 件記録し、要約 `記録 件数・最低・最高(×100): 6 2491 2495` を出した。ブローカーに届いた包みは CONNECT 1・SUBSCRIBE 1・PUBLISH 13(温度と湿度を 6 回ずつ、LED の状態を初めの 1 回)・DISCONNECT 1 で、インタープリタで作り物の AHT25 を相手にしたときと同じ数・同じ並びだった。【実装】の `sign_db.c` が本物の libsqlite3 と動いたのは、これが初めて。

統合後の確かめ(2026-12-02): tanioka/signet-ring を ring-of-signs に混ぜた後のコンパイラ(ring-of-signs PR #28・#30)でキットを作り直し、Raspberry Pi 4(カーネル 6.18.65+rpt-rpi-v8)で走らせた。配線の要らない 13 本はすべて基準と一致し、aht25\_demo(25.0 ℃・27 % 前後を 5 回)・spi\_loopback(`1 2 3 4`)・i2c\_scan(`0x38`)・mqtt\_demo(出力と包みが一致)・iot\_demo(測定 6・記録 6・PUBLISH 13)も前と同じに動いた。led\_gpio と morse\_led も、GPIO17 の LED が点滅するのを目で確かめた。キットの 18 本すべてが、統合後のコンパイラでも実機で動く。

## mqtt.sn の「無し」の印(2026-12-01)

【仕様】N12 の答え(alpha1 R62、U 2026-11-15): 番地と数を混ぜた比べ・算術は `!_`。`mqtt.sn` はユーザー名・パスワードの番地 `um`・`pm` に「無し」の印として数の `0` を渡し、`um > 0` で見ていた。番地を渡すと `um > 0` が番地と数の混ぜで `!_` になり、`mqtt_connect_auth` のユーザー名とパスワードが黙って落ちていた(インタープリタでも。CONNECT の旗が 0x02 のまま)。無しの印を番地の `0x0` にし、比べも `um > 0x0` にした。これで `mqtt_connect_auth` は旗 0xC2 でユーザー名とパスワードを送り、仮引数に番地と数の両方が来なくなったので、`iot_demo.sn`・`mqtt_demo.sn` も実機向けにコンパイルできる。小さな MQTT のブローカー(試しに書いた物)を相手に、インタープリタで CONNECT・SUBSCRIBE・PUBLISH 5 回・DISCONNECT が出ることを確かめた。コンパイルしたもの(`--target=linux --real-dev`)も、Raspberry Pi 4 の上で同じ試しのブローカー(`tools/pi-kit/broker.py`)を相手に走らせ、出力(`受信 sign/in: hello`)とブローカーに届いた包みが、インタープリタと一致した(2026-12-01)。
