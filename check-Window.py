"""Independent finite tests, Lean kernel check, axiom audit and mutations."""
from pathlib import Path
from itertools import product
from collections import Counter
import subprocess,tempfile,hashlib,re,sys

def need(ok,why):
    if not ok:raise ValueError(why)
root=Path(__file__).resolve().parent
src=root/'Window.lean'
digest=hashlib.sha256(src.read_bytes()).hexdigest()
need(digest==(root/'window.sha256').read_text().split()[0],'source changed')
print('SHA256',digest)
slots=range(5)
moves=range(3)
available=[tuple(i for i in slots if a&(1<<i)) for a in range(32)]
finishes=list(product(*(range(s,5) for s in slots)))
deadlines=list(product(slots,repeat=3))
need(len(finishes)==120 and len(deadlines)==125,'grid')
def answers(a,f,d):
    return tuple(any(t<=s and f[s]<=end for s in a)for t,end in enumerate(d))
def fold(d):
    r=list(d)
    for i in range(len(d)-2,-1,-1):
        r[i]=min(r[i],r[i+1])
    return tuple(r)
stats=Counter()
signatures={}
for d in deadlines:
    ok=all(t<=d[t] for t in moves)
    up=d[0]<=d[1]<=d[2]
    subs=fold(d)
    need(all(subs[t]==min(d[t:]) and t<=max(i for i in moves if d[i]==subs[t]) for t in moves),d)
    sig=0
    forgot=False
    for a in available:
        after={0}|{s+1 for s in a if s<2}
        watch=after|{t for t in (1,2) if d[t]<d[t-1]}
        for f in finishes:
            orig=answers(a,f,d)
            adj=answers(a,f,subs)
            full=all(orig)
            need(full==all(orig[t]for t in watch),('pivot',a,f,d))
            need(full==all(adj) and full==all(adj[t] for t in after),('fold',a,f,d))
            sig=(sig<<1)|int(full)
            if full:stats['full']+=1
            elif all(orig[t]for t in after):
                stats['missed by opening tests']+=1
                if f==(0,1,2,3,4):forgot=True
            else:stats['other failures']+=1
    need(bool(sig)==ok,d)
    if ok:need(forgot== (not up),('universal',d))
    signatures[d]=sig
need(sum(stats.values())==480000,stats)
print('Profiles',len(available)*len(finishes),'rules',len(deadlines),'triples',sum(stats.values()),sorted(stats.items()))

cmp=Counter()
for d in deadlines:
    good=all(t<=d[t]for t in moves)
    for e in deadlines:
        direct=(signatures[d] & ~signatures[e])==0
        later=all(any(d[u]<=e[t] for u in range(t,3))for t in moves)
        point=all(x<=y for x,y in zip(d,e))
        cut=all(x<=y for x,y in zip(fold(d),fold(e)))
        need(direct==(not good or later)==(not good or cut),('compare',d,e))
        if not good:cmp['impossible baseline']+=1
        elif not direct:cmp['loses at least one']+=1
        elif not point:cmp['earlier entry protected']+=1
        else:cmp['no entry earlier']+=1
need(len(cmp)==4 and sum(cmp.values())==15625,cmp)
print('Ordered rule pairs',sum(cmp.values()),sorted(cmp.items()))
# Same length and number of openings, different placement.
need(answers((0,2),(1,2,3),(1,2,3))==(True,False,True),'Tuesday')
need(answers((0,2),(1,2,3),(2,3,4))==(True,True,True),'later vote')
need(answers((0,1),(1,2,3),(2,3,4))==(True,True,False),'front loading')
# Three grammatical but false claims. Each witness is independent of Lean tactics.
a=(2,);f=tuple(slots);d=(2,1,2)
need(answers(a,f,d)==(True,False,True) and set(a).isdisjoint((0,1)), 'drop')
need(answers(a,f,(2,2,2))==(True,True,True),'comparative witness')
need(answers(a,f,(1,2,2))==(False,True,True),'zero matters')
need(signatures[(4,1,3)]==signatures[(1,1,3)]!=0,'raw cutoff')
print('Finite tests passed.')
def run(*args):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout.decode('utf8',errors='replace').replace('\\r','').strip()
if len(sys.argv)>1:
    lean=sys.argv[1]
    rc,out=run(lean,'--version')
    need(rc==0 and 'version 3.42.1,' in out,out);print(out)
    code=src.read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe|meta)\b',code),'placeholder')
    rc,out=run(lean,'-j1','-t0',str(src))
    need(rc==0 and not out,out)
    names=re.findall(r'^theorem (\w+)',code,re.M)
    need(len(set(names))==len(names)==13,names)
    with tempfile.TemporaryDirectory()as t:
        p=Path(t)/'Audit.lean'
        p.write_text(code+'\n'+'\n'.join('#print axioms Window.'+n for n in names)+'\n',encoding='utf8')
        rc,out=run(lean,'-j1','-t0',str(p))
        need(rc==0 and out.splitlines()==['propext' if n in ('comparison','scale') else 'no axioms' for n in names],out)
        for n,a in zip(names,out.splitlines()):print('Window.'+n,a)
        mutations=[
            ('t < n → d (t+1) < d t → answer','t < n → d t < d (t+1) → answer'),
            ('answer a f d 0 ∧ ∀ t','answer a f d 1 ∧ ∀ t'),
            ('r t ≤ q t :=','q t ≤ r t :=')]
        for old,bad in mutations:
            need(code.count(old)==1,old)
            cut=code.split('theorem ordered',1)[0]+'end Window\n' if code.index(old)<code.index('theorem pivots') else code
            p.write_text(cut.replace(old,bad),encoding='utf8')
            rc,out=run(lean,'-j1','-t0',str(p))
            need(rc!=0 and 'error:' in out and 'type mismatch' in out and 'unknown identifier'not in out and 'invalid syntax'not in out,(bad,out[:480]))
            print('Rejected modified source',bad)
    print('Lean checks passed.')
