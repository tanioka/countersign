# assets

countersign のロゴ(C 案「角かっこの等号」)の素材です。左の紺の `[` が仕様、右の朱の `]` が実装、間の `=` が両者の一致を表します。Sign の段 `[+]` の書き方にもかけています。文字の「i」の点は、確かめのしるし(チェック)です。

| ファイル | 中身 |
| --- | --- |
| `countersign_logo.svg`・`countersign_logo.png` | しるしと文字を並べたロゴ(README の頭)。PNG は幅 1280 ピクセル、周りは透明 |
| `countersign_mark.svg` | しるしだけ(白い角丸の地。48 ピクセル以上のアイコンの元) |
| `countersign_mark_small.svg` | 小さいアイコン用のしるし(線を太く、2 本の横棒の間を詰めた形。16・32 ピクセルの元) |
| `countersign_16.png` … `countersign_256.png` | エディタのタブ(64 ピクセルを HTML に埋めた物)と、ゲームの窓(`sign_gfx.py` の `--display=window`)のアイコン。16・32・48・64・128・256 ピクセル四方 |

色: 紺 `#142140`、朱 `#C8412B`。

ロゴの文字は IBM Plex Mono SemiBold(SIL Open Font License 1.1)の字形を、線(パス)に直して SVG に入れた物です。フォントが無い環境でも同じ形に見えます。

countersign という名前とロゴの使用は、設計者(一般社団法人 Sign Foundation 理事長、岡崎 登氏)から許可を得ています(2026-12-30。リポジトリの README の「ライセンスと出どころ」)。

作り直すとき(`rsvg-convert` は librsvg の道具):

```sh
for n in 16 32; do rsvg-convert -w $n -h $n assets/countersign_mark_small.svg -o assets/countersign_$n.png; done
for n in 48 64 128 256; do rsvg-convert -w $n -h $n assets/countersign_mark.svg -o assets/countersign_$n.png; done
rsvg-convert -w 1280 assets/countersign_logo.svg -o assets/countersign_logo.png
```

エディタのタブのアイコンは、`countersign_64.png` を base64 にして、`sign_scratch.html`・`sign_flow.html`・`sign_blocks.html` の `<link rel="icon">` に埋めています。作り直したら、3 つとも埋め直します。
