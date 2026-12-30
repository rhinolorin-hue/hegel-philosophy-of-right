"""Exhaust a labelled grid by listing departures and comparing wallet sets.
The finite grid checks the implementation. Gate.lean has no grid size bound.
"""
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import Counter
import subprocess,re,hashlib,tempfile,sys
def req(ok,cause):
    if not ok:raise ValueError(cause)
root=Path(__file__).resolve().parent
src=root/'Gate.lean'
digest=hashlib.sha256(src.read_bytes()).hexdigest()
req(digest==(root/'gate.sha256').read_text().split()[0],'hash')
print('SHA256',digest)
days=range(5)
def departures(a):
    close,day,travel,back,price=a
    return tuple(k for k in range(day+1) if k+travel<=close and k+travel+back<=day)
def shape(a):
    close,day,travel,back,p=a
    return travel<=close and travel+back<=day,min(max(0,close-travel),max(0,day-travel-back)),p
def possible(a,money):
    return [k for k in departures(a) if money[k]>=a[-1]]
# Price, travel and day are abstract natural numbers. Even zero travel is allowed.
aa=list(product(days,days,range(4),range(4),days))
mm=list(combinations_with_replacement(days,5))
req(len(mm)==126 and len(aa)==2000,'grid')
masks=[]
for a in aa:
    d=departures(a)
    ok,k,p=shape(a)
    req(bool(d)==ok and (not ok or k==max(d)),('arithmetic',a))
    by_list=sum(1<<i for i,m in enumerate(mm) if any(m[t]>=p for t in d))
    by_screen=sum(1<<i for i,m in enumerate(mm) if ok and m[k]>=p)
    req(by_list==by_screen,a)
    masks.append(by_list)
print('Reachable monotone wallets checked for',len(aa)*len(mm),'pairs')
# Compare two ways of checking every reform. The left test enumerates witnesses,
# the right test only knows the two valid flags, latest departures and prices.
summary=Counter()
f=[shape(a) for a in aa]
for (valid,ka,pa),old in zip(f,masks):
    for (good,kb,pb),new in zip(f,masks):
        incl=(old & ~new)==0
        rule=(not valid)or(good and pb<=pa and (pb==0 or ka<=kb))
        req(incl==rule,'comparison')
        if incl:
            if not valid:summary['vacuous']+=1
            elif pb==0 and kb<ka:summary['needs free exception']+=1
            else:summary['other']+=1
        else:summary['lost access']+=1
req(sum(summary.values())==4000000 and all(summary.values()),'pairs')
print('Ordered reforms',len(aa)**2,sorted(summary.items()))
# All 5^5 profiles, including drops in money. A direct witness test for each
# closing time 0..4, prices 0..4 and zero-length travel, not assuming monotonicity.
passed=0
for w in product(days,repeat=5):
    screen=True
    for t in days:
        for price in days:
            screen&=(bool(possible((t,t,0,0,price),w))==(w[t]>=price))
    grows=all(b>=a for a,b in zip(w,w[1:]))
    req(grows==screen,('wallet',w))
    passed+=int(screen)
req(passed==len(mm),'wallet count')
print('All wallets',5**5,'always pass latest-departure test',passed)
# Examples that genuinely separate the missing hypotheses.
req(not departures((1,9,2,0,0)),'saturated subtraction')
req(possible((3,3,1,1,2),(0,2,0,0))==[1],'wages')
req(possible((4,4,1,1,2),(0,2,0,0))==[1],'non-monotone wallet')
req(possible((1,2,1,1,0),(0,0,0))==[0],'free exception')
req(not possible((1,2,1,1,1),(0,1,1)),'early')
req(possible((2,3,1,1,1),(0,1,1,1))==[1],'late')
offers=[(10,10,2,1,7),(6,10,3,2,4),(7,10,3,2,4)]
plans=[possible(a,range(11))for a in offers]
req(plans==[[7],[],[4]],'story')
print('Story departures',plans)
print('Finite tests passed.')
def run(*args):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout.decode('utf8',errors='replace').replace('\r','').strip()
if len(sys.argv)>1:
    lean=sys.argv[1]
    rc,out=run(lean,'--version')
    req(rc==0 and 'version 3.42.1,' in out,out);print(out)
    code=src.read_text('utf8')
    req(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe|meta)\b',code),'placeholder')
    rc,out=run(lean,'-j1','-t0',str(src))
    req(rc==0 and not out,out)
    names=re.findall(r'^theorem (\w+)',code,re.M)
    req(len(set(names))==len(names)==10,names)
    with tempfile.TemporaryDirectory()as t:
        p=Path(t)/'Audit.lean'
        p.write_text(code+'\n'+'\n'.join('#print axioms Gate.'+n for n in names)+'\n',encoding='utf8')
        rc,out=run(lean,'-j1','-t0',str(p))
        req(rc==0 and out.splitlines()==['no axioms' if n=='delayed' else 'propext' for n in names],out)
        for n,a in zip(names,out.splitlines()):print('Gate.'+n,a)
        mutations=[
            ('⟨6,10,3,2,4⟩','⟨7,10,3,2,4⟩'),
            ('b.price = 0 ∨ last a ≤ last b','b.price = 1 ∨ last a ≤ last b'),
            ('(base : valid a)','(base : valid b)')]
        for old,bad in mutations:
            req(code.count(old)==1,old)
            p.write_text(code.replace(old,bad),encoding='utf8')
            rc,out=run(lean,'-j1','-t0',str(p))
            req(rc!=0 and 'error:' in out and 'unknown identifier'not in out and 'invalid syntax'not in out,(bad,out[:320]))
            print('Rejected modified source',bad)
    print('Lean checks passed.')
