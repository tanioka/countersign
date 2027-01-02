Sign alpha1 実機確認キット(リポジトリの根で  python3 tools/pi-kit/build.py  と打つと作れる)

中身
  bin/   コンパイラ(--target=linux --real-dev --charset=utf32 --elf)で作った AArch64 の静的な実行ファイル
  exp/   同じ見本をインタープリタ(既定のモード + --check-int)で走らせた標準出力(比べる基準)
         *.told は、行の打ち切りの知らせ(標準エラー)の数
  in/    標準入力を読む見本に渡す入力
  run.sh 走らせて比べるスクリプト

要るもの: 64 ビットの Raspberry Pi OS(uname -m が aarch64)。32 ビットの OS では動きません。

手順(Windows から)
  scp sign-pi-kit.tar.gz pi@<Pi のアドレス>:~
  ssh pi@<Pi のアドレス>
  tar xzf sign-pi-kit.tar.gz && cd sign-pi-kit && sh run.sh

速さの比べ(任意。配線は要らない。数分かかる)
  sh run.sh speed  同じプログラムを「今」「溢れの検査を残した物」「最適化を切った物」の 3 通りに組み、5 周ずつ走らせて秒数を比べる
  sh run.sh par    並列(--par)の比べ。直列・2 本・4 本・投機つき・軽さの判定を切った物を 5 周ずつ(1 分ほど)
  sh run.sh div    字面で割る所の比べ。同じプログラムを「sdiv(--no-rangediv)」「掛け算とずらし(--divconst)」「今(既定。範囲の掛け算)」の 3 通りに組み、5 周ずつ(1〜2 分)
  sh run.sh mul    掛け算の比べ。「短い掛け算なし(--no-mul32)」「2 乗と余りだけ(--mul32=1)」「今(既定)」の 3 通りに組み、5 周ずつ(1〜2 分)
  sh run.sh sdiv   割り算の幅の比べ。割り算の命令 1 つの待ち時間(64 ビットと 32 ビット)と、素数の割り算を手で 32 ビットに替えた物(1 分ほど)
  sh run.sh call   呼び出しの比べ。今(すぐ返る呼びを、枠を作る前に返す)と、そうしない版(--no-early)を、5 周ずつ(1 分ほど)
  sh run.sh copies レジスタの写しを減らす段の比べ。写しを残す版(--no-copies)と今を、10 のプログラムで 5 周ずつ(1 分ほど)
  sh run.sh trace  溢れない道を、溢れた道と分ける段(--trace)の比べ。今と、その段を入れた版を、5 つのプログラムで 5 周ずつ(1 分ほど)
  sh run.sh align  並ぶ位置の比べ。同じ関数を 0・4・8・12 バイトずらした物を並べ、位置だけで時間がどれだけ変わるかを見る(2 分ほど)
  sh run.sh thread 確かめを飛ばす段と短い掛け算を、それぞれ切った物と今の版の比べ。位置を 4 通りにずらして平均を見る(5 分ほど)
  sh run.sh loop   輪の頭の位置の比べ。輪の頭を 9 通りの位置に置き、どこが速いかを見る(3 分ほど)
  sh run.sh intmin 最小値の比べ。8 つのプログラムを「--no-intmin(前の既定)」と「既定(Int の最小値 -2^63 を値の語と印の対で運ぶ。2026-12-29 から)」の 2 通りに組み、5 周ずつ(数分)

配線の要る確認(任意)
  sh run.sh led    GPIO17(11 番ピン)― 330Ω ― LED(+)、LED(−)― GND(9 番ピン)。1 秒周期で点滅
  sh run.sh morse  同じ配線で、文字列をモールスで点滅
  sh run.sh i2c    raspi-config で I2C を有効に。応答したアドレスを 16 進で出す
  sh run.sh aht25  AHT25 を SDA=GPIO2・SCL=GPIO3・3.3V に。温度と湿度を 5 回
  sh run.sh iot    AHT25(I2C)・LED(GPIO17)をつないだまま。先に  sudo apt install gcc libsqlite3-dev
                   iot/ の prog.s と sign_db.c を gcc で組み立て、試しのブローカーを相手に 6 回測って送り、SQLite(iotrun/iot.db)に記録する。
                   温度が 30.00 ℃ を超えると LED が点く。最後に記録の件数・最低・最高(×100)を出す
  sh run.sh mqtt   試しのブローカー(broker.py、python3 で動く)を 127.0.0.1:1883 で立てて mqtt_demo を走らせ、
                   出力(受信 sign/in: hello)とブローカーに届いた包み(CONNECT・SUBSCRIBE・PUBLISH 5 回・DISCONNECT)を比べる。
                   1883 番を Mosquitto などが使っていれば、先に止めてください
  sh run.sh spi    raspi-config で SPI を有効にし、MOSI(GPIO10)と MISO(GPIO9)を線でつなぐ。1 2 3 4 なら成功
  GPIO・I2C・SPI は /dev/gpiochip0・/dev/i2c-1・/dev/spidev0.0 を使います(権限が無ければ sudo を付けてください)。

結果の「一致 / 違い」と、違った時に出る差分を、そのまま貼ってください。
