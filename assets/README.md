# assets

| ファイル | 中身 |
| --- | --- |
| `sign_logo_16.png` … `sign_logo_256.png` | ゲームの窓(`sign_gfx.py` の `--display=window`)のアイコン。16・32・48・64・128・256 ピクセル四方 |

アイコンは、Sign のロゴ([johnny-shaman/Sign](https://github.com/johnny-shaman/Sign) の `Sign_logo.svg`、コミット af6d5bfa)を、形を変えずに `rsvg-convert -w N -h N Sign_logo.svg` で PNG にした物です。ロゴの権利は Sign の側にあります(Sign Language License §1。`license/` を見てください)。

作り直すとき:

```sh
for n in 16 32 48 64 128 256; do rsvg-convert -w $n -h $n Sign_logo.svg -o assets/sign_logo_$n.png; done
```
