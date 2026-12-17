"""仕様の例(tests/spec/examples.txt)を、インタープリタ(--strict・既定)とコンパイラ(--strict --asm)で走らせ、
仕様の答えと比べて docs/spec_coverage.md に表と充足率を書く。

使い方(リポジトリの signet-ring/ で): python3 tools/spec_check.py
dt.py の組(番号§プログラム)を書き出して dt.py で走らせる(試験と同じ走らせ方・比べ方)。
"""
import os, re, sys, subprocess, tempfile, shutil, datetime
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EX = os.path.join(HERE, 'tests', 'spec', 'examples.txt')
OUT = os.path.join(HERE, 'docs', 'spec_coverage.md')


def load():
    rows = []
    for line in open(EX, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line or line.startswith('`'): continue
        p = line.split('§')
        if len(p) < 4: continue
        rows.append(dict(id=p[0], src=p[1], want=p[2], prog=p[3], note=p[4] if len(p) > 4 else ''))
    return rows


def norm(s):
    s = s.strip()
    s = re.sub(r'\s*<<<\s*$', '', s)
    return re.sub(r'\s+', ' ', s)


def run_dt(rows):
    w = tempfile.mkdtemp()
    for f in os.listdir(HERE):
        if f.endswith('.py') or f == 'std.sn': shutil.copy(os.path.join(HERE, f), w)
    with open(os.path.join(w, 'spec.txt'), 'w', encoding='utf-8') as fo:
        for r in rows: fo.write('%s§%s\n' % (r['id'], r['prog']))
    out = subprocess.run(['python3', 'dt.py', 'spec.txt', 'strict'], cwd=w, env=dict(os.environ, DT_CHECKINT='1'), capture_output=True, text=True, timeout=3600).stdout
    shutil.rmtree(w, ignore_errors=True)
    res = {}
    for l in out.split('\n'):
        m = re.match(r'(\S+): strict=(.*?)\s+default=(.*?)\s+sasm=(.*)$', l)
        if m: res[m.group(1)] = dict(strict=norm(m.group(2)), default=norm(m.group(3)), sasm=norm(m.group(4)), flag='<<<' in l)
    return res


def verdict(want, got):
    if want == 'ERR': return '一致' if got.startswith(('ERR', 'ASMERR')) else '違う'      # 仕様が断る形
    if got.startswith('ERR'): return 'エラー'
    if got.startswith('ASMERR'): return '断る'
    if got.startswith(('EMU', 'END', 'LIST[')): return '違う'
    return '一致' if norm(got) == norm(want) else '違う'


def main():
    rows = load(); res = run_dt(rows)
    for r in rows:
        x = res.get(r['id'], dict(strict='?', default='?', sasm='?', flag=True))
        r.update(x)
        r['vi'] = verdict(r['want'], x['strict'])
        r['vd'] = verdict(r['want'], x['default'])
        # コンパイラ: dt が出す側とインタープリタ(--strict)の一致を見て(並び・長さ1の器の読みを含む)、インタープリタの答えが仕様と同じなら一致
        if r['want'] == 'ERR': r['vc'] = verdict('ERR', x['sasm'])
        elif x['sasm'].startswith('ASMERR'): r['vc'] = '断る'
        elif not x['flag'] and r['vi'] == '一致': r['vc'] = '一致'
        else: r['vc'] = verdict(r['want'], x['sasm'])
    for r in rows: r['excl'] = '[食い違い]' in r['note'] or '[要確認]' in r['note']
    def rate(key, sel):
        rs = [r for r in rows if sel(r) and not r['excl']]
        n = len(rs); ok = sum(1 for r in rs if r[key] == '一致')
        from collections import Counter
        c = Counter(r[key] for r in rs)
        return n, ok, c
    norm_ = lambda r: r['src'].startswith('impl/')
    guide_ = lambda r: r['src'].startswith('guide/')
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=9))).strftime('%Y-%m-%d %H:%M JST')
    L = []
    L.append('# 仕様の例の充足率(%s)\n' % now)
    L.append('仕様書(johnny-shaman/Sign 54acc07f の documents/ja-jp)に書かれた「式とその答え」の例を、インタープリタとコンパイラで走らせて、仕様の答えと比べた表。例は `tests/spec/examples.txt`、走らせ方は `python3 tools/spec_check.py`(試験と同じ dt.py の走らせ方)。\n')
    L.append('- 例は、文書の表(「例」「結果」の列)、`sign` の囲みの「` → 答え」「` 評価結果: 答え」の注、本文の「`式` は `答え`」から、値として比べられる物を手で選んだ。型の話・機械語の話・答えが文の説明だけの物は入れていない。')
    L.append('- 文書が手で書いた `!_`(説明の綴り、R138)は `(3 < 2)` に置き換えた(文書が「実行時に `!_` が来ても同じ」と述べている所だけ)。')
    L.append('- impl/ は実装の仕様(規範)、guide/ は手引き(説明。古い書き方が残ることがある)として分けて数える。')
    L.append('- 注の [遅れ] は、文書の答えより新しい設計者の答えがある物。仕様の答えは新しい方にした(率に入れる)。[食い違い]（文書どうしで答えが違う）と [要確認]（新しい答えがありそうだが言い切れない）は率から外し、下の表に挙げる。')
    L.append('- 仕様と比べるので、既定のモードは `--check-int`(Int を 64 ビットにし、溢れは `!_`)を付けて走らせる。付けない既定のモードの Int は桁無し(【実装】の決め)で、溢れの例は仕様と違って当然。')
    L.append('- 【実装】コンパイラの「断る」は、出せない形を名指しで断った物(違う値は出していない)。\n')
    L.append('## 充足率\n')
    L.append('| 範囲 | 例の数 | インタープリタ `--strict` | インタープリタ 既定 `--check-int` | コンパイラ `--strict --asm` |')
    L.append('| --- | --- | --- | --- | --- |')
    for name, sel in (('impl/(規範)', norm_), ('guide/(手引き)', guide_), ('合計', lambda r: True)):
        cells = []
        for key in ('vi', 'vd', 'vc'):
            n, ok, c = rate(key, sel)
            extra = '、'.join('%s %d' % (k, v) for k, v in sorted(c.items()) if k != '一致')
            cells.append('%d/%d(%.0f%%)%s' % (ok, n, 100.0 * ok / n if n else 0, '、' + extra if extra else ''))
        L.append('| %s | %d | %s |' % (name, rate('vi', sel)[0], ' | '.join(cells)))
    L.append('')
    L.append('率から外した例(食い違い・要確認): %d 個。\n' % sum(1 for r in rows if r['excl']))
    L.append('## 合わなかった例\n')
    L.append('| 番号 | 出どころ | プログラム | 仕様の答え | `--strict` | 既定 `--check-int` | コンパイラ | 注 |')
    L.append('| --- | --- | --- | --- | --- | --- | --- | --- |')
    esc = lambda s: s.replace('|', '\\|').replace('⏎', ' ⏎ ').replace('\t', '⇥')
    for r in rows:
        if r['vi'] == r['vd'] == r['vc'] == '一致': continue
        L.append('| %s | %s | `%s` | `%s` | %s | %s | %s | %s |' % (r['id'], r['src'], esc(r['prog']), esc(r['want']), esc(r['strict'][:60]), esc(r['default'][:60]), esc(r['sasm'][:60]), esc(r['note'])))
    L.append('')
    L.append('## すべての例\n')
    L.append('| 番号 | 出どころ | プログラム | 仕様の答え | `--strict` | 既定 `--check-int` | コンパイラ |')
    L.append('| --- | --- | --- | --- | --- | --- | --- |')
    for r in rows:
        L.append('| %s | %s | `%s` | `%s` | %s | %s | %s |' % (r['id'], r['src'], esc(r['prog']), esc(r['want']), r['vi'], r['vd'], r['vc']))
    open(OUT, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    for name, sel in (('impl', norm_), ('guide', guide_), ('all', lambda r: True)):
        print(name, [rate(k, sel)[:2] for k in ('vi', 'vd', 'vc')])


if __name__ == '__main__': main()
