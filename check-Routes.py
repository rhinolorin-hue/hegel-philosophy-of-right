"""Check timetables using enumerations, not a call to the Lean implementation."""
from itertools import permutations,combinations,product
from math import comb
import subprocess, pathlib, re, tempfile, sys, hashlib

def req(c,detail):
    if not c:raise ValueError(detail)
root=pathlib.Path(__file__).resolve().parent
src=root/'Routes.lean'
digest=hashlib.sha256(src.read_bytes()).hexdigest()
req(digest==(root/'routes.sha256').read_text().split()[0],'source hash')
print('SHA256',digest)

# The ports are numbered. Reports and pre-committed actions carry labels.
S=range(3)
def repetitions(n,k):return list(product(range(n),repeat=k))
def full_action(mapping,table):return all(table[mapping[a]]==a for a in S)
def first_only(mapping,table):
    return all(any(a not in p and p[0]==table[mapping[a]] for p in permutations(S,2))for a in S)
for size in [1,2,3]:
    full=early=0
    for reply in repetitions(3,size):
        success=can_start=False
        for send in repetitions(size,3):
            u,v=full_action(send,reply),first_only(send,reply)
            full+=u;early+=v
            success|=u;can_start|=v
            for i in range(size):
                possible={j for j in S if send[j]==i}
                req(not u or not (possible-{reply[i]}),'unreported closure')
            req(u==all(not any(send[j]==i for j in S if j!=reply[i])for i in range(size)),'fixed report')
        req(success==all(a in reply for a in S),'single commitment cover')
        req(can_start==all(any(a!=b for b in reply)for a in S),'prefix cover')
    print('Messages',size,'full protocols',full,'early protocols',early)
    req((full>0)==(size>=3) and (early>0)==(size>=2),'critical alphabet')
routes=list(map(frozenset,combinations(S,2)))
req(all(a&b for a,b in product(routes,repeat=2)),'intersecting')
def robust(plans):return not frozenset.intersection(*plans)
req(robust(routes),'one missing bay')
for control in repetitions(3,3):
    mapped=[frozenset(control[i] for i in a)for a in routes]
    req(robust(mapped)==(len(set(control))==3),'three-bay merger')
print('Checked 27 assignments of bays to three named controllers.')
# General small systems. Prefix may be empty. A complete chosen route
# has r distinct bays and there are exactly t closed bays.
def subsets(items,k):return list(map(frozenset,combinations(items,k)))
def min_cover(n,r,t,m):
    whole=frozenset(range(n))
    plans=subsets(range(n),r)
    fails=subsets(range(n),t)
    prefixes=subsets(range(n),m)
    bits=[]
    for first in prefixes:
        possible=[any(first<=p and not f&p for p in plans)for f in fails]
        cover=[f<=whole-first for f in fails]
        req(possible==cover,('extension',n,r,t,m,first))
        bits.append(sum(1<<i for i,c in enumerate(possible)if c))
    for num in range(1,len(bits)+1):
        count=0;example=None
        for idx in combinations(range(len(bits)),num):
            all_states=0
            for j in idx:all_states|=bits[j]
            if all_states==(1<<len(fails))-1:
                if example is None:example=idx
                count+=1
        if count:return num,count,[''.join(str(z+1)for z in sorted(whole-prefixes[j]))for j in example]
    raise ValueError((n,r,t,m))
runs=0
for n in range(1,6):
    for r in range(1,n+1):
        for t in range(n-r+1):
            a=[min_cover(n,r,t,m)[0]for m in range(r+1)]
            runs+=len(a)
            req(a==sorted(a) and a[0]==1,('monotone',n,r,t,a))
            if t==1:
                req(a==[(n+n-m-1)//(n-m) for m in range(r+1)],'one closure')
print('Prefix/extension tests n=1..5:',runs)
n,c,witness=min_cover(6,3,2,3)
req(n==6,'six-bay lower bound')
print('C(6,3,2)',n,'optimal sets',c,'blocks',*witness)
lines=['123','145','167','246','257','347','356']
pairs=[p for s in lines for p in combinations(s,2)]
req(len(set(pairs))==len(pairs)==comb(7,2) and len(lines)*comb(3,2)==comb(7,2),'seven')
print('C(7,3,2) upper and pair count lower 7, blocks',*lines)
print('Finite tests passed.')

def run(*args):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout.decode('utf-8',errors='replace').replace('\r','').strip()
if len(sys.argv)>1:
    lean=sys.argv[1]
    rc,out=run(lean,'--version')
    req(rc==0 and 'version 3.42.1,' in out,out);print(out)
    code=src.read_text('utf8')
    req(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe|meta)\b',code),'placeholder')
    rc,out=run(lean,'-j1','-t0',str(src));req(rc==0 and not out,out)
    names=re.findall(r'^theorem (\w+)',code,re.M)
    req(len(set(names))==len(names)==13,names)
    with tempfile.TemporaryDirectory()as t:
        p=pathlib.Path(t)/'Audit.lean'
        p.write_text(code+'\n'+'\n'.join('#print axioms Routes.'+n for n in names)+'\n',encoding='utf8')
        rc,out=run(lean,'-j1','-t0',str(p))
        req(rc==0 and out.splitlines()==['classical.choice']*2+['no axioms']*11,out)
        for n,ax in zip(names,out.splitlines()):print('Routes.'+n,ax)
        for old,bad in [('send z = i ∧ closed z a','send z = send z ∧ closed z a'),
                        ('| tt := north','| tt := east'),
                        ('| north := east','| north := north')]:
            req(code.count(old)==1,old)
            p.write_text(code.replace(old,bad),encoding='utf8')
            rc,out=run(lean,'-j1','-t0',str(p))
            req(rc!=0 and 'error:' in out and 'unknown identifier'not in out,(bad,out))
            print('Rejected modification',bad.replace('\n',' / '))
    print('Lean checks passed.')
