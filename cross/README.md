# cross/ — 2 つの処理系の照合

根の処理系(countersign)と `signet-ring/` の処理系に同じ源を通し、評価器 2 つ・コンパイラ 2 つの答えを照らして仕分けます。

```bash
python3 cross/check.py --check                       # signet-ring の試験(約 4,700 本)。CI(cross)と同じ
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

2026-12-17 の結果と読みは `IMPLEMENTATION_NOTES.md`「2 つの処理系の照合」。

## 根の試験を signet-ring の処理系で走らせる(overlay.py)

signet-ring を土台にする切り替えの準備です。一時フォルダに、根のファイル → signet-ring の処理系 → signet-ring の見本の順に重ね、根の試験を走らせます。根のファイルは変わりません。

```bash
python3 cross/overlay.py                    # cross/overlay_tests.txt の試験(CI の overlay と同じ)
python3 cross/overlay.py test_std test_iot  # 名前を挙げて
python3 cross/overlay.py --all              # 一覧に無い物も(どれが通るようになったか)
```

- 通らない試験は、理由ごとに `overlay_tests.txt` の終わりに書いてあります。
- 試験が両方の処理系で走るように、違いは `sample_path.py` にまとめています(見本の置き場・器の渡し方 `(~x)`・番地に足す幅 `0x…`・コンパイラの呼び方)。
- 試験用の環境変数 `SIGN_SHOW_LAST=1` は、signet-ring の処理系にファイルの最後の行の値を出させます。ふだんは出しません(仕様 V9)。
- ブロック編集(`sign_scratch.html`)は、`ADDR_WIDTH` を true にした形で試します(番地の幅が仕様どおりの `0x4 * i` になる)。
