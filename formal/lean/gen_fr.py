#!/usr/bin/env python3
"""SirZLoopY.lean の表 FR と各命令の保存の補題を、同じファイルの `def itemsR`(Python が出した命令列)から生成する。
  python3 formal/lean/gen_fr.py --check   … BEGIN FR〜END FR が生成物と一致するか(CI 用)
  python3 formal/lean/gen_fr.py --write   … その区間を作り直す
  2 つ目以降の関数(SirZLoopZ8 など): 環境変数 GEN_FR_LEAN(対象ファイル)・GEN_FR_SFX(名前の接尾辞。FR8・qs8_k・qbase8)・GEN_FR_EXTRA(保存の補題の締めの追加)。
  対象ファイルに `-- BEGIN QB`〜`-- END QB` があれば、命令ごとの場合分けの `qbase` も生成する。
生成物が間違っていても Lean の補題が通らないので信頼は要らない。手で直した食い違いを --check が検出する。"""
import sys,io,contextlib,re,os
LF=os.environ.get('GEN_FR_LEAN') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'SirZLoopY.lean')
SYM = 'import re,sys,json\n_m=re.search(r\'def itemsR[^\\n]*:= \\[\\.lab 1\\] \\+\\+ (\\[.*\\])\\n\',open(LF).read())\ntxt=_m.group(1).strip()[1:-1]\n# split items at top-level commas\nitems=[];depth=0;cur=\'\'\nfor ch in txt:\n    if ch==\'(\' : depth+=1\n    if ch==\')\' : depth-=1\n    if ch==\',\' and depth==0:\n        items.append(cur.strip());cur=\'\'\n    else: cur+=ch\nitems.append(cur.strip())\n# build instruction list with labels\nins=[];labs={}\nfor it in items:\n    if it.startswith(\'.lab\'):\n        labs[int(it.split()[1])]=len(ins)\n    else: ins.append(it)\nprint(len(ins),labs,file=sys.stderr)\ndef parse(it):\n    m=re.match(r\'\\.ins \\(emb \\(I\\.(\\w+)([^)]*)\\)\\)$\',it)\n    if m: return (m.group(1),m.group(2).split())\n    m=re.match(r\'\\.ins \\(FI\\.call (\\d+)\\)\',it)\n    if m: return (\'call\',[m.group(1)])\n    m=re.match(r\'\\.bcL \\(embC \\.(\\w+)\\) (\\d+)\',it)\n    if m: return (\'bc\',[m.group(1),int(m.group(2))])\n    m=re.match(r\'\\.bL (\\d+)\',it)\n    if m: return (\'bL\',[int(m.group(1))])\n    m=re.match(r\'\\.ovL (\\d+)\',it)\n    if m: return (\'bvs\',[int(m.group(1))])\n    raise Exception(it)\nP=[parse(i) for i in ins]\nA=2\nfor k,p in enumerate(P): print(A+k,p)\nprint({k:A+v for k,v in labs.items()})\n\n# ---- symbolic execution ----\ndef aff(v):\n    a,b=v\n    if a==0: return f"({b}:Int)"\n    s="x" if a==1 else f"{a} * x"\n    if b>0: s+=f" + {b}"\n    elif b<0: s+=f" - {-b}"\n    return s\ndef pyaff(v):\n    a,b=v; return f"({a}*x+{b})"\nclass S:\n    def __init__(s):\n        s.r={}; s.m={0:(\'E\',1,0)}; s.z=None; s.n=None; s.v=None; s.lo=0; s.hi=1000\n    def copy(s):\n        t=S(); t.r=dict(s.r); t.m=dict(s.m); t.z=s.z;t.n=s.n;t.v=s.v;t.lo=s.lo;t.hi=s.hi; return t\ndef val(s,e):  # e is python expr string over x, or bool\n    if isinstance(e,bool): return e\n    vs={eval(e,{\'x\':xx}) for xx in range(s.lo,s.hi+1)}\n    return vs.pop() if len(vs)==1 else None\ndef flagexpr(a,b,kind):\n    # a,b are (\'E\',coef,const)\n    d=(a[1]-b[1],a[2]-b[2])\n    if kind==\'z\': return (f"({pyaff((a[1],a[2]))}=={pyaff((b[1],b[2]))})", f"decide (({aff((a[1],a[2]))}) = ({aff((b[1],b[2]))}))")\n    if kind==\'n\': return (f"({pyaff(d)}<0)", f"decide (({aff(d)}) < 0)")\ndef setflags_sub(s,a,b):\n    if a is None or b is None or a[0]==\'U\' or b[0]==\'U\': s.z=s.n=s.v=None; return\n    if a[0]==\'N\' and b[0]==\'N\': s.z=(True,\'true\'); s.n=None; s.v=None; return\n    if a[0]==\'N\' or b[0]==\'N\': s.z=(False,\'false\'); s.n=None; s.v=None; return\n    z=flagexpr(a,b,\'z\'); n=flagexpr(a,b,\'n\')\n    s.z=z; s.n=n; s.v=(False,\'false\')\ndef flag_lean(s,f):\n    if f is None: return None\n    pyv,lean=f\n    c=val(s,pyv) if not isinstance(pyv,bool) else pyv\n    if c is True: return \'true\'\n    if c is False: return \'false\'\n    return lean\ndef condval(s,cd):\n    def fv(f):\n        if f is None: return None\n        pyv,_=f\n        return val(s,pyv) if not isinstance(pyv,bool) else pyv\n    z=fv(s.z); n=fv(s.n); v=fv(s.v)\n    if cd==\'eq\': return z\n    if cd==\'ne\': return None if z is None else (not z)\n    if cd==\'gt\':\n        if z is None or n is None or v is None: return None\n        return (not z) and (n==v)\n    raise Exception(cd)\ndef facts(s):\n    out=[f"{s.lo} ≤ x", f"x ≤ {s.hi}"]\n    for k in sorted(s.m):\n        v=s.m[k]\n        if v and v[0]==\'E\': out.append(f"c.m {k} = encode (some ({aff(v[1:])}))")\n    for d in sorted(s.r):\n        v=s.r[d]\n        if v is None: continue\n        if v[0]==\'E\': out.append(f"c.r {d} = encode (some ({aff(v[1:])}))")\n        elif v[0]==\'N\': out.append(f"c.r {d} = NICHE")\n    for nm,f in ((\'z\',s.z),(\'n\',s.n),(\'v\',s.v)):\n        l=flag_lean(s,f)\n        if l: out.append(f"c.{nm} = {l}")\n    return out\nFACT={}   # pc -> facts list\ndef run(pc,s,depth=0):\n    while True:\n        if pc>=A+len(P):  # end\n            FACT.setdefault(pc,facts(s)) if False else None\n            FACT[pc]=[]  # True\n            return\n        if pc in FACT and FACT[pc]!=facts(s):\n            # merge point: require same facts\n            if FACT[pc]!=facts(s): print("MERGE MISMATCH",pc,FACT[pc],facts(s),file=sys.stderr)\n            return\n        FACT[pc]=facts(s)\n        op,a=P[pc-A]\n        if op==\'ldr\': s.r[int(a[0])]=s.m.get(int(a[1]))\n        elif op==\'movi\': s.r[int(a[0])]=(\'E\',0,int(a[1]))\n        elif op==\'mov\': s.r[int(a[0])]=s.r.get(int(a[1]))\n        elif op==\'movz\': s.r[int(a[0])]=(\'N\',)\n        elif op==\'cmpR\': setflags_sub(s,s.r.get(int(a[0])),s.r.get(int(a[1])))\n        elif op in(\'subs\',\'adds\'):\n            va,vb=s.r.get(int(a[1])),s.r.get(int(a[2]))\n            if op==\'subs\':\n                res=(\'E\',va[1]-vb[1],va[2]-vb[2])\n            else: res=(\'E\',va[1]+vb[1],va[2]+vb[2])\n            # flags: z = (res==0), n=(res<0), v=false\n            r=(res[1],res[2])\n            s.z=(f"({pyaff(r)}==0)",f"decide (({aff(r)}) = 0)"); s.n=(f"({pyaff(r)}<0)",f"decide (({aff(r)}) < 0)"); s.v=(False,\'false\')\n            s.r[int(a[0])]=res\n        elif op==\'csel\':\n            d,ra,rb,cd=int(a[0]),int(a[1]),int(a[2]),a[3]\n            assert cd==\'Cond.vs\'\n            vv=None if s.v is None else (s.v[0] if isinstance(s.v[0],bool) else val(s,s.v[0]))\n            assert vv is False\n            s.r[d]=s.r.get(rb)\n        elif op==\'str\': s.m[int(a[1])]=s.r.get(int(a[0]))\n        elif op==\'ccmpVc\':\n            assert s.v is not None and s.v[0] is False\n            setflags_sub(s,(\'E\',0,0),s.r.get(int(a[0])))\n        elif op==\'bvs\':\n            assert s.v is not None and s.v[0] is False\n        elif op==\'call\':\n            s.r={0:(\'E\',0,0)}; s.z=s.n=s.v=None\n            # memory facts stay\n        elif op==\'bL\':\n            if a[0]==1:\n                return\n            pc=A+labs[a[0]]; continue\n        elif op==\'bc\':\n            cd,lab=a; tgt=A+labs[lab]\n            cv=condval(s,cd)\n            if cv is None:\n                # fork on x\n                t=s.copy(); f=s\n                # find split: evaluate cond per x\n                xs=range(s.lo,s.hi+1)\n                tx=[xx for xx in xs if True]\n                # compute truth per x by re-evaluating flags\n                def truth(xx):\n                    def fv(f_): return None if f_ is None else (f_[0] if isinstance(f_[0],bool) else eval(f_[0],{\'x\':xx}))\n                    z,n,v=fv(s.z),fv(s.n),fv(s.v)\n                    return {\'eq\':z,\'ne\':not z,\'gt\':(not z) and (n==v)}[cd]\n                tr=[xx for xx in xs if truth(xx)]; fa=[xx for xx in xs if not truth(xx)]\n                assert tr and fa and tr==list(range(tr[0],tr[-1]+1)) and fa==list(range(fa[0],fa[-1]+1))\n                t.lo,t.hi=tr[0],tr[-1]; f.lo,f.hi=fa[0],fa[-1]\n                run(tgt,t,depth+1)\n                pc+=1; continue\n            elif cv: pc=tgt; continue\n            else: pc+=1; continue\n        else: raise Exception(op)\n        pc+=1\ns0=S(); s0.m={0:(\'E\',1,0)}\nrun(A,s0)\nfor pc in range(A,A+len(P)+1):\n    print(pc, FACT.get(pc,\'UNREACHABLE\'))\n'
import sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
    exec(SYM)
n=len(P)
def lean_instr(k):
    op,a=P[k-A]
    if op in('ldr','mov','cmpR','str'): return f"I.{op} {a[0]} {a[1]}"
    if op=='movi': return f"I.movi {a[0]} ({a[1]})"
    if op=='movz': return f"I.movz {a[0]}"
    if op in('subs','adds'): return f"I.{op} {a[0]} {a[1]} {a[2]}"
    if op=='csel': return f"I.csel {a[0]} {a[1]} {a[2]} Cond.vs"
    if op=='ccmpVc': return f"I.ccmpVc {a[0]}"
    if op=='bvs': return "I.bvsC"
    if op=='bc':
        tgt=A+labs[a[1]]; return f"I.bc Cond.{a[0]} {tgt-k}"
    if op=='bL':
        tgt=A+labs[a[0]]; return f"I.b {tgt-k}"
    raise Exception(op)
def fr_def_line(k):
    f=FACT.get(k)
    if f is None: return "False"
    if f==[]: return "True"
    return "(" + " ∧ ".join(f) + ")"
def nflat(k):
    f=FACT.get(k)
    return None if f is None else len(f)
out=[]
out.append("def FR : Nat → Int → St → Prop")
for k in range(A,A+n+1):
    out.append(f"  | {k}, x, c => {fr_def_line(k)}")
out.append("  | _, _, _ => True")
FRDEF="\n".join(out)
HYPS=lambda m: ", ".join(f"h{i}" for i in range(m))
SUBS=os.environ.get("GEN_FR_SUBS","")   # 追加の定義名(Z10 では `sub2`)。`sub1, ` の後ろに入る
LITS=os.environ.get("GEN_FR_LITS","")
LITS=LITS+", " if LITS else ""
SUBS=SUBS+", " if SUBS else ""   # 追加のリテラル補題(Z10 では `enc_lit2`)。`enc_lit1, ` の後ろに入る
EXTRA=os.environ.get("GEN_FR_EXTRA","")   # 追加の締め(Z8 では分岐の条件が含意の形で残るので `; try (split <;> first | omega | simp_all)`)
SIMP="(first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, {lits}Cond.holds, {h}, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega)))" + EXTRA + ")"
def lemma(k):
    op,a=P[k-A]
    X=lean_instr(k)
    f=FACT.get(k); m=0 if f is None else len(f)
    s=[f"theorem qs_{k} (c : St) (x : Int) (hk : c.pc = {k}) (h : FR {k} x c) : ∃ x', FR (step ({X}) c).pc x' (step ({X}) c) := by"]
    if f is None:
        s.append("  have h' : False := by simpa [FR] using h"); s.append("  exact h'.elim"); return "\n".join(s)
    pat="⟨"+", ".join(f"h{i}" for i in range(m))+"⟩" if m>1 else "h0"
    if m==0: pat="_"
    if op!='bc':
        if op=='bL':
            tgt=A+labs[a[0]]
            nxt=tgt
        else: nxt=k+1
        s.append("  refine ⟨x, ?_⟩")
        if op=='ccmpVc':
            s.append(f"  have e : (step ({X}) c).pc = {nxt} := by simp only [step]; split <;> simp [St.flagsSub, hk]")
        elif op=='bvs':
            s.append(f"  have e : (step ({X}) c).pc = {nxt} := by simp only [FR] at h; obtain {pat} := h; simp [step, hk, {HYPS(m)}]")
        else:
            s.append(f"  have e : (step ({X}) c).pc = {nxt} := by simp [step, hk]; try omega")
        s.append("  rw [e]")
        g=FACT.get(nxt)
        if g is not None and len(g)==0:
            s.append("  simp only [FR]"); return "\n".join(s)
        s.append("  simp only [FR] at h ⊢")
        s.append(f"  obtain {pat} := h")
        if g is None:
            s.append("  exfalso; sorry"); return "\n".join(s)
        if len(g)==0: s.append("  trivial"); return "\n".join(s)
        s.append("  refine ⟨"+", ".join("?_" for _ in g)+"⟩" if len(g)>1 else "  refine ?_")
        s.append("  all_goals "+SIMP.format(h=HYPS(m),lits=LITS))
        return "\n".join(s)
    cd,lab=a; tgt=A+labs[lab]
    s.append("  simp only [FR] at h")
    s.append(f"  obtain {pat} := h")
    s.append(f"  by_cases hc : Cond.{cd}.holds c = true")
    for taken in (True,False):
        nxt=tgt if taken else k+1
        g=FACT.get(nxt)
        s.append("  · " if taken else "  · ")
        ind="    "
        if g is None:
            s[-1]+="exfalso"
            s.append(ind+"simp (disch := omega) [Cond.holds, "+HYPS(m)+"] at hc"+("" if not taken else ""))
            s.append(ind+"try omega")
            continue
        # feasible
        s[-1]+="refine ⟨x, ?_⟩"
        s.append(ind+"have hca := hc")
        s.append(ind+"try simp (disch := omega) [Cond.holds, "+HYPS(m)+"] at hca")
        if taken:
            s.append(ind+f"have e : (step ({X}) c).pc = {tgt} := by simp [step, hc, hk]; try omega")
        else:
            s.append(ind+f"have e : (step ({X}) c).pc = {k+1} := by simp [step, hc, hk]")
        s.append(ind+"rw [e]")
        s.append(ind+"simp only [FR]")
        if len(g)==0: s.append(ind+"trivial"); continue
        s.append(ind+"refine ⟨"+", ".join("?_" for _ in g)+"⟩" if len(g)>1 else ind+"refine ?_")
        s.append(ind+"all_goals "+SIMP.format(h=HYPS(m)+", hc, hca",lits=LITS))
    return "\n".join(s)
lems=[]
for k in range(A,A+n):
    op,a=P[k-A]
    if op=='call' or (op=='bL' and a[0]==1): continue
    lems.append(lemma(k))
BLOCK=FRDEF+"\n\n"+"\n\n".join(lems)
SFX=os.environ.get('GEN_FR_SFX','')   # 名前の接尾辞(2 つ目以降の関数用: FR8・qs8_k)
if SFX: BLOCK=re.sub(r"\bFR\b","FR"+SFX,BLOCK).replace("theorem qs_","theorem qs"+SFX+"_")

def qbase_block():
    """qbase(命令ごとの場合分け。命令の字面は P2 の番地から決まる)を生成する。P2 は fcodeG 1 body で、本体は番地 A から。"""
    sf=os.environ.get('GEN_FR_SFX','')
    out=[f"theorem qbase{sf} (c : St) (x : I) (hge : 2 ≤ c.pc) (hlt : c.pc < {A+n}) (hP : P2R{sf}[c.pc]? = some (I2.base x)) (hQ : QR{sf} c) : QR{sf} (step x c) := by",
         "  obtain ⟨x0, h⟩ := hQ"]
    pcs=list(range(A,A+n))
    out.append("  have hd : "+" ∨ ".join(f"c.pc = {k}" for k in pcs)+" := by omega")
    out.append("  rcases hd with "+" | ".join("hk" for _ in pcs))
    for k in pcs:
        op,a=P[k-A]
        if op=='call':
            out.append(f"  · exfalso; rw [hk] at hP; have e : P2R{sf}[{k}]? = some (I2.bl (-{k})) := by decide +kernel")
            out.append("    rw [e] at hP; cases hP")
        elif op=='bL' and a[0]==1:
            out.append(f"  · exfalso; rw [hk] at hP; have e : P2R{sf}[{k}]? = some (I2.bk {k-A}) := by decide +kernel")
            out.append("    rw [e] at hP; cases hP")
        else:
            out.append(f"  · rw [hk] at hP h; have e : P2R{sf}[{k}]? = some (I2.base ({lean_instr(k)})) := by decide +kernel")
            out.append(f"    rw [e] at hP; cases hP; exact qs{sf}_{k} c x0 hk h")
    return "\n".join(out)

def qc_block():
    """qcall(呼びの所の事実から戻りの所の事実)と qbk(後ろ向き分岐の所から先頭の事実)を生成する。呼びが複数なら qcall は番地の場合分け。"""
    sf=os.environ.get('GEN_FR_SFX','')
    kcs=[A+i for i,(op,a) in enumerate(P) if op=='call']
    kb=[A+i for i,(op,a) in enumerate(P) if op=='bL' and a[0]==1]
    assert len(kcs)>=1 and len(kb)==1, "呼び 1 つ以上・後ろ向き分岐 1 つの形だけ"
    kb=kb[0]
    def conj(k): return FACT[k]
    def body(kc,ind):
        fa=conj(kc); fb=conj(kc+1)
        names=[f"a{i}" for i in range(len(fa))]
        parts=[]
        for f in fb:
            if f=="c.r 0 = encode (some ((0:Int)))": parts.append("hr")
            elif f in fa:
                nm=names[fa.index(f)]
                parts.append(f"by rw [hm]; exact {nm}" if f.startswith("c.m ") else nm)
            else: raise Exception("qcall: 対応する事実が無い: "+f)
        return [ind+"obtain ⟨x, h⟩ := hQ",ind+"rw [hpc] at h",ind+f"simp only [FR{sf}] at h",
                ind+"obtain ⟨"+", ".join(names)+"⟩ := h",ind+"refine ⟨x, ?_⟩",ind+"rw [h1, hpc]",ind+f"simp only [FR{sf}]",
                ind+"exact ⟨"+", ".join(parts)+"⟩"]
    if len(kcs)==1:
        out=[f"theorem qcall{sf} (c c'' : St) (hpc : c.pc = {kcs[0]}) (hQ : QR{sf} c) (h1 : c''.pc = c.pc + 1) (hr : c''.r 0 = encode (some 0)) (hm : c''.m = c.m) : QR{sf} c'' := by"]
        out+=body(kcs[0],"  ")+[""]
    else:
        out=[f"theorem qcall{sf} (c c'' : St) (hpc0 : "+" ∨ ".join(f"c.pc = {k}" for k in kcs)+f") (hQ : QR{sf} c) (h1 : c''.pc = c.pc + 1) (hr : c''.r 0 = encode (some 0)) (hm : c''.m = c.m) : QR{sf} c'' := by",
             "  rcases hpc0 with "+" | ".join("hpc" for _ in kcs)]
        for k in kcs:
            bl=body(k,"    "); bl[0]="  · "+bl[0].lstrip(); out+=bl
        out+=[""]
    # qbk: 新しい x' は FR(kb) の `c.m 0 = encode (some (E))` の E
    fk=conj(kb); nk=[f"a{i}" for i in range(len(fk))]
    m0=[f for f in fk if f.startswith("c.m 0 = encode (some (")]
    assert len(m0)==1
    E=m0[0][len("c.m 0 = encode (some ("):-2]
    fr0=conj(A)  # 先頭: 0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x))
    ps=[]
    for f in fr0:
        if f.startswith("c.m 0 ="): ps.append(nk[fk.index(m0[0])])
        else: ps.append("by omega")
    out+=[f"theorem qbk{sf} (c : St) (t : Nat) (hpc : c.pc = {kb}) (ht : t = {kb-A}) (hQ : QR{sf} c) : QR{sf} {{ c with pc := c.pc - t }} := by",
          "  obtain ⟨x, h⟩ := hQ","  rw [hpc] at h",f"  simp only [FR{sf}] at h",
          "  obtain ⟨"+", ".join(nk)+"⟩ := h",f"  refine ⟨{E}, ?_⟩",f"  have e : c.pc - t = {A} := by omega",
          f"  show FR{sf} (c.pc - t) ({E}) _","  rw [e]",f"  simp only [FR{sf}]","  exact ⟨"+", ".join(ps)+"⟩"]
    return "\n".join(out)

def sc_params():
    kcs=[A+i for i,(op,a) in enumerate(P) if op=='call']
    kb=[A+i for i,(op,a) in enumerate(P) if op=='bL' and a[0]==1][0]
    sf=os.environ.get('GEN_FR_SFX','')
    SIZE=A+n+2
    rets=[k+1 for k in kcs]+[SIZE]
    def lrd(x): return " ∨ ".join(f"{x} = {r}" for r in rets)
    def argE(k):
        r0=[f for f in FACT[k] if f.startswith("c.r 0 = encode")]
        assert len(r0)==1
        return r0[0][len("c.r 0 = encode (some ("):-2], [i for i,f in enumerate(FACT[k]) if f.startswith("c.r 0 = encode")][0]
    fa=FACT[kcs[0]]
    _,r0i=argE(kcs[0])
    if len(kcs)==1:
        callp=f"p = {kcs[0]}"; calls_or=f"s.pc = {kcs[0]}"
    else:
        callp="("+" ∨ ".join(f"p = {k}" for k in kcs)+")"; calls_or=" ∨ ".join(f"s.pc = {k}" for k in kcs)
    cases=[]
    if len(kcs)>1:
        cases.append("    rcases hcall with "+" | ".join("h27" for _ in kcs))
        for k in kcs:
            E,ri=argE(k); fk=FACT[k]
            cases+=["    · rw [h27] at hF","      simp only [FR%s] at hF"%sf,"      obtain ⟨"+", ".join(f"a{i}" for i in range(len(fk)))+"⟩ := hF",
                    f"      exact ⟨{E}, by omega, by omega, a{ri}⟩"]
    return {'S':sf,'N':str(n),'CALL':str(kcs[0]),'RET1':str(kcs[0]+1),'BK':str(kb),'BKT':str(kb-A),'LEAVE':str(A+n),'RETI':str(A+n+1),'SIZE':str(SIZE),
            'OBT':", ".join(f"a{i}" for i in range(len(fa))),'R0':str(r0i),'SUBS':SUBS,
            'CALLP':callp,'CALLS_OR':calls_or,'CALLCASES':"\n".join(cases),
            'OKRET':" || ".join(f"decide (k + 1 = {r})" for r in rets),'_LRD':lrd}
def sc_block(tag):
    tpl=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'selfcall.tpl')).read()
    i=tpl.index('-- TPL '+tag+'\n')+len('-- TPL '+tag+'\n'); j=tpl.index('\n-- TPL END',i)
    t=tpl[i:j]
    ps=sc_params(); multi=len([1 for (op,a) in P if op=='call'])>1
    # 呼び 1 つ(IF1)/複数(IFN)の場合分け
    while '-- IF1\n' in t:
        x=t.index('-- IF1\n'); y=t.index('-- IFN\n',x); z=t.index('-- ENDIF\n',y)
        one=t[x+len('-- IF1\n'):y]; many=t[y+len('-- IFN\n'):z]
        t=t[:x]+(many if multi else one)+t[z+len('-- ENDIF\n'):]
    t=re.sub(r"@LRD\[(.*?)\]@",lambda m:ps['_LRD'](m.group(1)),t)
    for k,v in ps.items():
        if k!='_LRD': t=t.replace('@'+k+'@',v)
    return t
def region(src,tag):
    i=src.index('-- BEGIN '+tag); i=src.index('\n',i)+1; j=src.index('-- END '+tag+'\n'); return i,j
if __name__=='__main__':
    src=open(LF).read()
    want_all=[('FR',BLOCK.rstrip('\n')+'\n')]
    if '-- BEGIN QB' in src: want_all.append(('QB',qbase_block()+'\n'))
    if '-- BEGIN QC' in src: want_all.append(('QC',qc_block()+'\n'))
    for tg in ('SC1','SC2A','SC2B'):
        if '-- BEGIN '+tg in src: want_all.append((tg,sc_block(tg)+'\n'))
    if '--write' in sys.argv:
        for tag,want in want_all:
            i,j=region(src,tag); src=src[:i]+want+src[j:]
        open(LF,'w').write(src); print('written')
    else:
        for tag,want in want_all:
            i,j=region(src,tag)
            if src[i:j]!=want:
                print(tag,'の区間が生成物と違う: --write で作り直す'); sys.exit(1)
        print('FR 一致', len(P), '命令', '(QB も)' if len(want_all)>1 else '')
