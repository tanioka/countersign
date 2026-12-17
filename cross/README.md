# cross/ — 2 つの処理系の照合

`old/`(2026-12-18 まで根にあった countersign の処理系。凍結)と、今の根の処理系(signet-ring から来た物)に同じ源を通し、評価器 2 つ・コンパイラ 2 つの答えを照らして仕分けます。

```bash
python3 cross/check.py --check                       # 今の試験(約 4,700 本)。CI(cross)と同じ
python3 cross/check.py --part=0/40                   # 40 分の 1 だけ(15 秒ほど)
python3 cross/check.py --spec=../sign-spec --why --out=r.jsonl     # 仕様の見本と、設計者の alpha1 本体の答えも並べ、違いを原因ごとに分ける
python3 cross/check.py --from=r.jsonl --list="評価器が違う: 実引数"     # 1 件ずつ見る
```

- `--spec` には node と、仕様のリポジトリの `alpha1/javascript` での `npm install --ignore-scripts` が要ります。alpha1 の値の段は小さいので、多くの源は「まだ」と断ります(`alpha1 は断る`)。
- `--core` は設計者の実装 `experimental/core0.2`(`tsc --noCheck` で組んだ場所)の答えを並べます。手がかりで、正解役ではありません。
- `--why` は、signet-ring の規則を 1 つずつ切って根と同じ答えになるかを見ます。なれば、その規則が違いの原因です(`why.py`)。
- 既定のモードの評価器は、どちらも `--check-int`(コンパイラの Int は 64 ビットなので)。
- 比べる前に、`__` と `!_`、16 進と 10 進、長さ 1 の括りなどの綴りの違いをならします(`canon.py`)。定義で終わる源は答えが無いので数えません。
- `known.json` は今わかっている食い違いの一覧です。**正しいと認めた一覧ではありません。** 直したら `--spec=… --save` で書き直します。

2026-12-17 の結果と読みは `old/IMPLEMENTATION_NOTES.md`「2 つの処理系の照合」。

- 表の札の「根」は `old/` の処理系、「signet」は今の処理系です(`known.json` と合わせて、前の名前のままにしています)。
- `old/` は直さないので、今の処理系を直すほど食い違いは増えます。CI は、この道具か `old/` を変えたときと、手で起こしたときだけ走ります。
