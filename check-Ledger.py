"""Finite, separately executable tests. Supply Lean 3.42.1 as the last argument to audit the proofs."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction
from math import floor,ceil
import re,subprocess,sys,tempfile,hashlib
def require(b,m):
    if not b:raise ValueError(m)
here=Path(__file__).resolve().parent
f=here/'Ledger.lean'
source=f.read_text('utf-8')
hashcode=hashlib.sha256(f.read_bytes()).hexdigest()
require(hashcode==(here/'ledger.sha256').read_text('utf8').split()[0],'SHA256')
print('SHA256',hashcode)
def daily(q,x,y):
    # A finite line. Issue one unit per admitted request while stocks last.
    issue=0
    for i in range(x):
        if issue<q:issue+=1
    return (issue,q-issue),x+y-issue
total=0;flags={}
for q,x,y in product(range(16),repeat=3):
    pair,u=daily(q,x,y)
    require(pair==(min(q,x),q-min(q,x)),'issue')
    require(pair[0]+u==x+y,'reconstruct')
    flags.setdefault((pair,u>0),set()).add(x+y)
    total+=1
print('Daily triples, quantity and two columns in 0..15',total)
require({13,14}<=flags[((12,0),True)],'flag gap')
print('Same public pair + alert, possible request totals at (12,0) with alarm:',sorted(flags[((12,0),True)]))
# Two days, all order functions into 0,1,2. The attainable first pair is one
# of (0,0),(0,1),(1,0),(0,2),(1,1),(2,0). Only the six entries are used.
pairs=[(i,q-i) for q in range(3) for i in range(q+1)]
n=0;worlds=0
for code in product(range(3),repeat=7):
    rule=dict(zip(pairs,code[1:]))
    n+=1
    for a,b in product(range(3),repeat=2):
        observations=set()
        for y,z in product(range(2),repeat=2):
            fst=daily(code[0],a,y)[0]
            snd=daily(rule[fst],b,z)[0]
            observations.add((fst,snd))
            worlds+=1
        require(len(observations)==1,'two-day reactive order')
print('Two dates. All rules on the finite menu',n,'world/rule runs',worlds)
n=0
for s in range(6):
    for a in product(range(6),repeat=5):
        now=s
        for i,v in enumerate(a,1):
            now=daily(now,v,0)[0][0]
            require(all(now<=a[j] for j in range(i)),'ceiling')
            for k in range(7):
                require((now>=k)==(s>=k and all(j>=k for j in a[:i])),'threshold')
        n+=1
print('One-day rollover. 0..5 start and five dates',n)
res=Counter()
for days in range(1,101):
    for q in range(21):
        for issued in range(days*q+1):
            returns=days*q-issued
            average=Fraction(issued,days)
            rounded=floor(average),ceil(average)
            require((rounded[0]<q)==(returns>0),'down')
            require((rounded[1]<q)==(returns>=days),'up')
            res[(rounded[0]<q,rounded[1]<q)]+=1
print('Rounding tests. days 1..100, quota 0..20, all possible totals:',sum(res.values()),sorted(res.items()))
print('Finite tests passed.')
def run(*args):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout.decode('utf8',errors='replace').strip().replace('\r','')
if len(sys.argv)>1:
    exe=sys.argv[1]
    code,v=run(exe,'--version')
    require(code==0 and 'version 3.42.1,' in v,v);print(v)
    require(not re.search(r'\b(?:sorry|admit|axiom|axioms|constant|unsafe|meta)\b',source),'placeholder')
    code,log=run(exe,'-j1','-t0',str(f));require(code==0 and not log,log)
    names=re.findall(r'^theorem (\w+)',source,re.M)
    require(len(set(names))==len(names)==8,names)
    with tempfile.TemporaryDirectory() as d:
        a=Path(d)/'Audit.lean'
        a.write_text(source+'\n'+'\n'.join('#print axioms Ledger.'+name for name in names)+'\n',encoding='utf8')
        code,log=run(exe,'-j1','-t0',str(a))
        expected=['no axioms','no axioms','propext','no axioms','propext','propext','propext','propext']
        require(code==0 and log.splitlines()==expected,log)
        for name,b in zip(names,log.splitlines()):print('Ledger.'+name,b)
        for old,bad in [('(r.1 - min q r.1) + r.2','(r.1 - min q r.1) + 0'),('up x d < q ↔ d ≤ u','up x d < q ↔ 0 < u'),('x / d < q ↔ 0 < u','x / d < q ↔ 1 < u')]:
            require(source.count(old)==1,old)
            a.write_text(source.replace(old,bad),encoding='utf8')
            code,log=run(exe,'-j1','-t0',str(a))
            require(code!=0 and 'error:' in log and 'unknown identifier' not in log,'mutation '+bad)
            print('Rejected modified text',bad)
    print('Lean checks passed.')
