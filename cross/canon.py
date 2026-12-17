"""答えの綴りをならす。"""
import re


def canon(v):
    """綴りの違い(`__` と `!_`、16 進と 10 進、`3 5` と `[3, 5]`、長さ 1 の括り、1 文字の文字列と文字)をならした値"""
    toks = re.findall(r"`[^`]*`|\\.|[\[\]]|[^\s,\[\]`\\]+", v); st = [[]]
    for t in toks:
        if t == "[": st.append([]); continue
        if t == "]":
            if len(st) < 2: return v
            x = st.pop(); st[-1].append(x[0] if len(x) == 1 else tuple(x)); continue
        if t in ("__", "!_", "None"): st[-1].append(()); continue
        if t[0] == "`" and len(t) == 3: t = "\\" + t[1]
        elif t.startswith("<fn"): t = "<fn>"
        else:
            try: t = int(t, 0)
            except ValueError:
                try: t = int(t)
                except ValueError:
                    try: t = float(t)
                    except ValueError: pass
        st[-1].append(t)
    if len(st) != 1: return v
    x = [y for y in st[0] if y != ()] if len(st[0]) > 1 else st[0]
    return x[0] if len(x) == 1 else tuple(x)
