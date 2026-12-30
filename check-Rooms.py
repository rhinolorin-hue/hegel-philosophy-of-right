"""Finite checks of the two-period housing model. No dependencies beyond Python 3.10+."""
from pathlib import Path
import hashlib,subprocess,tempfile,sys,re
from itertools import permutations,product
from collections import Counter
def req(p,d):
    if not p:raise ValueError(d)
root=Path(__file__).resolve().parent
src=root/'Rooms.lean'
digest=hashlib.sha256(src.read_bytes()).hexdigest()
req(digest==(root/'rooms.sha256').read_text().split()[0],'hash')
print('SHA256',digest)
Q=range(3)
rooms=list(permutations(Q))
def admits(m,i,b):return bool(m & (1<<(3*i+b)))
def legal(m):return [f for f in rooms if all(admits(m,i,f[i])for i in Q)]
def mask(*s):return sum(1<<(3*i+'ABC'.index(j)) for i,a in enumerate(s)for j in a)
def show(f):return ''.join('ABC'[j]for j in f)
def fixed(f,g):return sum(1<<i for i in Q if f[i]==g[i])
def subsets(u):return (i for i in range(8)if u&i==i)
def residual(m,n,f,u):
    g=[i for i in Q if (u>>i)&1]
    if not all(admits(n,i,f[i])for i in g):return False
    rest=[i for i in Q if i not in g]
    available=set(Q)-{f[i]for i in g}
    # no use of a full second-period assignment here
    return any(all(admits(n,i,b)for i,b in zip(rest,v))for v in permutations(available))
def available_stable(m,n,u):
    group=[i for i in Q if (u>>i)&1]
    return any(all(admits(m&n,i,b)for i,b in zip(group,v))for v in permutations(Q,len(group)))
m=mask('AC','AB','BC')
n=mask('AB','AC','BC')
pairs=list(product(legal(m),legal(n)))
print('Gu, Lin, Deng | first / second / indices staying')
for f,g in pairs:
    print(show(f),show(g),*[i for i in Q if f[i]==g[i]])
req(len(pairs)==4 and set(fixed(f,g)for f,g in pairs)=={1,2,4},'exactly one household stays in each')
req(available_stable(m,n,5) and not available_stable(m,n,7),'intersection partial')
req(show(legal(m&mask('AB','ABC','BC'))[0])=='ABC','bus extension')
print('With B added in term 2 for Lin: ABC both terms')
# All 512 x 512 labelled graphs, including periods with no feasible complete plan.
plans=[legal(x)for x in range(512)]
partial=[max(i.bit_count()for i in range(8)if available_stable(a,a,i))for a in range(512)]
exceptional=set()
count=Counter()
diff=Counter()
for a,b in product(range(512),repeat=2):
    aa,bb=plans[a],plans[b]
    all_together=bool(plans[a&b])
    req(all_together==bool(set(aa)&set(bb)),'shared plan')
    if not aa or not bb:
        count['infeasible term']+=1
        continue
    achieved={fixed(f,g)for f in aa for g in bb}
    req(3 not in achieved and 5 not in achieved and 6 not in achieved,'one mover impossible')
    possible={k for u in achieved for k in subsets(u)}
    exact=max(k.bit_count() for k in achieved)
    diff[partial[a&b],exact]+=1
    req(partial[a&b]>=exact,'partial bound')
    for k in range(8):
        req((k in possible)==any(residual(a,b,f,k)for f in aa),('residual',a,b,k))
    count['both feasible']+=1
    if {1,2,4}<=possible and 7 not in possible:
        exceptional.add((a,b))
        count['each separately but not jointly']+=1
    if all_together:count['jointly']+=1
req(count['infeasible term']+count['both feasible']==512**2,'count')
print('All graph pairs',512**2,sorted(count.items()))
print('(maximum on intersection alone, maximum extendible) and count',sorted(diff.items()))
req(len(exceptional)==72 and sum(diff.values())==61009,'exceptional pairs')
def rename(a,p,q):
    return sum(1<<(3*p[i]+q[j])for i,j in product(Q,repeat=2)if admits(a,i,j))
def shape(a):
    return '/'.join(''.join('ABC'[j]for j in Q if admits(a,i,j))for i in Q)
orbits=[]
while exceptional:
    a,b=min(exceptional)
    orbit={(rename(m1,p,q),rename(m2,p,q)) for p,q in product(rooms,repeat=2) for m1,m2 in ((a,b),(b,a))}
    req(orbit<=exceptional,'orbit closed')
    exceptional-=orbit
    orbits.append(len(orbit))
    print('Orbit',len(orbit),shape(a),shape(b))
req(sorted(orbits)==[18,18,36],orbits)
# Arbitrary-size constructions in the text. Verify the witnesses and
# their claimed intersections for samples. Do not enumerate n! permutations.
for n in range(2,65):
    R=[{i}for i in range(n)]
    S=[{(i+1)%n}|({i}if i else set())for i in range(n)]
    req(sum(bool(a&b)for a,b in zip(R,S))==n-1,n)
    taken=set()
    for i,row in enumerate(S):
        req(row-taken=={(i+1)%n},i)
        taken|=row
for n in range(5,65):
    k=n-1 # room k is the hub, 0..k-1 are arranged on a circle
    R=[{k}|({i,i-1}&set(range(k))) for i in range(n)]
    S=[{k}|{(x+2)%k for x in r if x!=k} for r in R]
    req(all(r&s=={k}for r,s in zip(R,S)),n)
    for fixed_row in range(n):
        f=[k if i==fixed_row else i-(i>fixed_row)for i in range(n)]
        g=[k if a==k else (a+2)%k for a in f]
        req(len(set(f))==len(set(g))==n,'injective')
        req(all(f[i] in R[i] and g[i] in S[i] for i in range(n)),'legal')
        req([i for i in range(n) if f[i]==g[i]]==[fixed_row],'unique fixed')
print('Sample sizes 2..64 (forced displacement) and 5..64 (each may stay).')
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
    names=re.findall(r'^theorem (\w+)',code,re.M);req(len(set(names))==len(names)==5,names)
    with tempfile.TemporaryDirectory()as t:
        p=Path(t)/'Audit.lean'
        p.write_text(code+'\n'+'\n'.join('#print axioms Rooms.'+n for n in names)+'\n',encoding='utf8')
        rc,out=run(lean,'-j1','-t0',str(p));req(rc==0 and out.splitlines()==['no axioms']*5,out)
        for n in names:print('Rooms.'+n,'no axioms')
        for old,bad in [('(full : ∀ b,∃ y, f y = b)','(full : ∀ b,∃ y, g y = b)'),('h x ≠ f y)','h x = h x)')]:
            req(code.count(old)==1,old)
            # Failure of this proof alone does not establish a mathematical counterexample.
            p.write_text(code.replace(old,bad),encoding='utf8')
            rc,out=run(lean,'-j1','-t0',str(p))
            req(rc!=0 and 'error:' in out and 'unknown identifier'not in out,bad)
            print('Rejected changed assumption',bad)
    print('Lean checks passed.')
