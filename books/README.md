# 本(Sign入門・Sign で作る)

> **お知らせ(2026-12-18)**: このリポジトリの処理系を入れ替えました。本の例には、前の処理系の書き方の物がまだあります(順に直します)。
> 主な違い: 見本は `samples/` にあります。ファイルの最後の行の値は出ません。並びを途中の引数に丸ごと渡すときは `(~xs)` と書きます。番地を計算するファイルの置き場には `option.ms`(`layer : 1`)が要ります。
> 前の処理系で試すときは、`old/` の中で走らせてください。

Claude Docs で書いた本を Markdown にして置いています。実行はすべて既定のモード、確かめた版は「alpha1 実装 2026-11-06 00:50 JST」です。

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

最適化の本(目次と各章の要約のみ): [optimization/README.md](optimization/README.md)

「印の無い記述」「【仕様】【実装】【拡張】の区別」は、各巻の「はじめに」を読んでください。
