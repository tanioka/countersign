# 設計者の例（Discussions）の照合

`cases.py` は設計者が Discussions に書いた例 116 個と期待値。結果の読み方は `docs/discussions_check.md`。

```bash
cd tests/discussions
python3 run.py last_value.py result.json   # 例ごとに c001.sn… を作って走らせ、OK/NG/?? を出す
```

`last_value.py` は、既定のモードで走らせてファイルの最後の行の値を表示する包み（V9 でインタープリタはもう出さないので、照合のためだけに使う）。
`result_2026-11-30.json` は 2026-11-30 17:19 JST の版の結果。
