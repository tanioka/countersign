#!/bin/sh
# Sign alpha1 のコンパイラ(--target=linux --real-dev)が作った AArch64 の静的な実行ファイルを、
# Raspberry Pi(64 ビットの Raspberry Pi OS)で走らせ、インタープリタの出力と比べる。
# 使い方: sh run.sh            (配線の要らない 22 本を比べる)
#         sh run.sh speed      (速さの比べ。4 つのプログラムを 3 通りに組んだ物を 5 周。数分)
#         sh run.sh par        (並列の比べ。2 つのプログラムを 直列・2 本・4 本・投機・軽さ見ず で 5 周。1 分ほど)
#         sh run.sh div        (割り算の比べ。字面で割る 4 つのプログラムを sdiv・掛け算とずらし・今(範囲の掛け算) で 5 周。1〜2 分)
#         sh run.sh intmin     (最小値の比べ。8 つのプログラムを --no-intmin(前の既定) と 既定 で 5 周。数分)
#         sh run.sh mul        (掛け算の比べ。5 つのプログラムを 短い掛け算なし・2 乗だけ(--mul32=1)・今 で 5 周。1 分ほど)
#         sh run.sh sdiv       (割り算の幅の比べ。sdiv x と sdiv w の待ち時間と、素数の割り算を手で sdiv w に替えた物。1 分ほど)
#         sh run.sh call       (呼び出しの比べ。3 つのプログラムを 今 と、早く返らない版(--no-early)で 5 周。1 分ほど)
#         sh run.sh align      (並ぶ位置の比べ。fib・deep・tree の関数を 0〜12 バイトずらした 36 本を 5 周。2 分ほど)
#         sh run.sh thread     (確かめを飛ばす段と、短い掛け算の比べ。3 つのプログラムを 4 つの版・4 通りの位置で 5 周。5 分ほど)
#         sh run.sh loop       (輪の頭の位置の比べ。5 つのプログラムを 9 通りの位置で 5 周。3 分ほど)
#         sh run.sh copies     (レジスタの写しを減らす段の比べ。10 のプログラムを、写しを残す版(--no-copies)と今で 5 周。1 分ほど)
#         sh run.sh trace      (溢れない道を、溢れた道と分ける段の比べ。5 つのプログラムを、分けない版(--no-trace)と今で 5 周。1 分ほど)
#         速さの比べは、後ろに周の数を書ける(sh run.sh call 20。書かなければ 5)
#         sh run.sh led        (GPIO17 の LED を点滅: led_gpio。Ctrl+C で止める)
#         sh run.sh morse      (GPIO17 の LED でモールス: morse_led。Ctrl+C で止める)
#         sh run.sh i2c        (I2C バス 1 の部品を探す: i2c_scan)
#         sh run.sh aht25      (AHT25 の温度・湿度: aht25_demo)
#         sh run.sh spi        (MOSI と MISO を線でつないだ SPI の自己診断: spi_loopback。1 2 3 4 なら成功)
#         sh run.sh iot        (iot/ を gcc と libsqlite3 で組み立て、AHT25・GPIO17・試しのブローカーで iot_demo を 6 回まわす)
#         sh run.sh mqtt       (試しのブローカー broker.py を 127.0.0.1:1883 で動かし、mqtt_demo の出力と届いた包みを比べる)
cd "$(dirname "$0")"
chmod +x bin/* 2>/dev/null
case "$1" in
  speed) shift; exec python3 speed.py "$@" ;;
  par)   shift; exec python3 speed.py par "$@" ;;
  div)   shift; exec python3 speed.py div "$@" ;;
  intmin) shift; exec python3 speed.py intmin "$@" ;;
  mul)   shift; exec python3 speed.py mul "$@" ;;
  sdiv)  shift; exec python3 speed.py sdiv "$@" ;;
  trace) shift; exec python3 speed.py trace "$@" ;;
  copies) shift; exec python3 speed.py copies "$@" ;;
  call)  shift; exec python3 speed.py call "$@" ;;
  thread) shift; exec python3 speed.py thread "$@" ;;
  loop)  shift; exec python3 speed.py loop "$@" ;;
  align) shift; exec python3 speed.py align "$@" ;;
  led)   exec ./bin/led_gpio ;;
  morse) exec ./bin/morse_led ;;
  i2c)   exec ./bin/i2c_scan ;;
  aht25) exec ./bin/aht25_demo ;;
  spi)   exec ./bin/spi_loopback ;;
  iot)
    command -v gcc >/dev/null || { echo "gcc がありません: sudo apt install gcc libsqlite3-dev"; exit 1; }
    (cd iot && sh build.sh) || { echo "組み立てに失敗しました(libsqlite3-dev は入っていますか)"; exit 1; }
    rm -rf iotrun && mkdir iotrun
    python3 broker.py got_iot_broker.log & bp=$!
    sleep 1
    (cd iotrun && timeout 60 ../iot/prog < /dev/null > ../got_iot.out 2> ../got_iot.err); rc=$?
    sleep 1; kill $bp 2>/dev/null
    cat got_iot.out
    t=$(grep -c '^T=' got_iot.out); s=$(grep -c '^記録 件数・最低・最高(×100): 6' got_iot.out)
    c=$(grep -c '^10 ' got_iot_broker.log); u=$(grep -c '^82 ' got_iot_broker.log); p=$(grep -c '^3' got_iot_broker.log); d=$(grep -c '^e0' got_iot_broker.log)
    echo "測定 $t 回(6)、記録の要約 $s 行(1)、CONNECT $c(1)・SUBSCRIBE $u(1)・PUBLISH $p(13 以上)・DISCONNECT $d(1)、rc=$rc"
    if [ $t = 6 ] && [ $s = 1 ] && [ $c = 1 ] && [ $u = 1 ] && [ $p -ge 13 ] && [ $d = 1 ]; then echo "OK    iot_demo"; else echo "DIFF  iot_demo"; head -c 300 got_iot.err; fi
    ls -la iotrun
    exit 0 ;;
  mqtt)
    python3 broker.py got_broker.log & bp=$!
    sleep 1
    timeout 60 ./bin/mqtt_demo < /dev/null > got_mqtt.out 2> got_mqtt.err; rc=$?
    sleep 1; kill $bp 2>/dev/null
    if cmp -s got_mqtt.out exp/mqtt_demo.out && cmp -s got_broker.log exp/mqtt_broker.log; then echo "OK    mqtt_demo(出力とブローカーに届いた包みが一致)"
    else echo "DIFF  mqtt_demo (rc=$rc)"; diff exp/mqtt_demo.out got_mqtt.out; diff exp/mqtt_broker.log got_broker.log; head -c 300 got_mqtt.err; fi
    exit 0 ;;
esac
echo "uname: $(uname -m)  $(uname -r)"
mkdir -p got
ok=0; ng=0
for b in draw_circle fib_bench lt mt primes robust_csv se std_demo rot13 echo robust_csv_stdin wordfreq sys_demo regress regress2 regress3 regress4 regress5 regress6 regress7 regress8 regress9; do
  in=/dev/null; [ -f in/$b.in ] && in=in/$b.in
  if [ $b = sys_demo ]; then
    rm -rf work && mkdir work && (cd work && timeout 30 ../bin/sys_demo < /dev/null > ../got/$b.out 2> ../got/$b.err); rc=$?
  else
    timeout 30 ./bin/$b < $in > got/$b.out 2> got/$b.err; rc=$?
  fi
  told=ok                                   # 行の打ち切りの知らせの数(resource-shape・resource-depth)も比べる
  if [ -f exp/$b.told ]; then
    t="$(grep -c 'information resource-shape' got/$b.err) $(grep -c 'information resource-depth' got/$b.err)"
    [ "$t" = "$(cat exp/$b.told)" ] || { told=ng; echo "      知らせの数が違います: 今 $t、基準 $(cat exp/$b.told)"; }
  fi
  if [ $told = ok ] && cmp -s got/$b.out exp/$b.out; then echo "OK    $b"; ok=$((ok+1))
  else echo "DIFF  $b (rc=$rc)"; ng=$((ng+1)); diff exp/$b.out got/$b.out | head -6; head -c 300 got/$b.err; fi
done
echo "一致 $ok 本、違い $ng 本"
