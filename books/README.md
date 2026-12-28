# 本(Sign入門・Sign で作る)

Sign の入門書と、作りながら覚える全 12 巻です。例は今の処理系(`samples/` の見本と `python3 sign.py`)で書いてあり、確かめた版は「alpha1 実装 2026-12-18 JST」です。

**例は自動で確かめています。** `python3 books/check_books.py` が、本に載せた例を 1 つずつ走らせ、本に書いた結果と比べます。処理系を直すたびに CI でも走ります。本物の部品や窓が要る物など、走らせられない例は、わけを書いて飛ばしています(`-v` を付けると一覧が出ます)。

| 巻 | ファイル |
|---|---|
| Sign入門 | [00_sign-nyumon.md](00_sign-nyumon.md) |
| 第1巻 動くレシピ集 | [01_recipes.md](01_recipes.md) |
| 第2巻 ネットワークと保存 | [02_network-and-storage.md](02_network-and-storage.md) |
| 第3巻 描画とゲーム | [03_draw-and-game.md](03_draw-and-game.md) |
| 第4巻 音・部品・ファイル | [04_sound-parts-files.md](04_sound-parts-files.md) |
| 第5巻 ブロックでゲーム | [05_blocks-game.md](05_blocks-game.md) |
| 第6巻 標準ライブラリと確かめる道具 | [06_stdlib-and-checks.md](06_stdlib-and-checks.md) |
| 第7巻 大きなゲームを読む | [07_reading-suika.md](07_reading-suika.md) |
| 第8巻 仕様と実装の違い | [08_spec-vs-impl.md](08_spec-vs-impl.md) |
| 第9巻 知らせとエラーの読み方 | [09_messages-and-errors.md](09_messages-and-errors.md) |
| 第10巻 資源の上限と、止まり方 | [10_resource-limits.md](10_resource-limits.md) |
| 第11巻 Raspberry Pi で Sign を動かす | [11_raspberry-pi.md](11_raspberry-pi.md) |
| 第12巻 Sign のコンパイラ | [12_compiler.md](12_compiler.md) |

中学生向けの本: [junior/README.md](junior/README.md)(『Sign ではじめるプログラミング』。下書き。第 12 章と付録まで)

最適化の本: [optimization/README.md](optimization/README.md)(今の処理系に合わせて書き直している途中です。第 1〜10 章まで済みました)

「印の無い記述」「【仕様】【実装】【拡張】の区別」は、各巻の「はじめに」を読んでください。
