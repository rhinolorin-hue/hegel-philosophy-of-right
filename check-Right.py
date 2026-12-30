"""Community checks: Python 3.10+ standard library, Lean 3.42.1.
Examples: python verify.py --finite | python verify.py --lean /path/to/lean
No downloads, writes only to a fresh temporary directory.
"""
from pathlib import Path
from itertools import product,permutations,combinations
from collections import Counter
import hashlib,subprocess,sys,re,argparse,tempfile
P=Path(__file__).resolve().parent
def need(x,msg):
    if not x:raise RuntimeError(str(msg))
def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n),k)
def reach(adj,i):
    old=set()
    new={i}
    while new!=old:
        old=new
        new=old.union(*(adj[y] for y in old))
    return new
def core(adj,ok,nonblock):
    state={i for i,b in enumerate(ok) if b}
    last=None
    while state!=last:
        last=state
        state={x for x in last if set(adj[x])<=last and (adj[x] or not nonblock)}
    return state
def hall(m):
    return all(len(set().union(*(m[i] for i in s)))>=len(s) for s in subsets(len(m)))
def grants(m,n):
    return {f for f in permutations(range(n),len(m)) if all(j in m[i] for i,j in enumerate(f))}
def graphs(m,n):
    yield from product([set(x) for x in subsets(n)],repeat=m)
def matrix():
    rows=[]
    for m,n in product(range(1,5),range(1,5)):
        count=ind=joint=0
        for e in graphs(m,n):
            count+=1
            a=all(e); b=bool(grants(e,n))
            need(b==hall(e),(m,n,e))
            ind+=int(a);joint+=int(b)
        rows.append((m,n,count,ind,joint))
    print('01 Hall  m applicants n slots  graphs / individual / joint / gap')
    for m,n,c,i,j in rows:print(m,n,c,i,j,i-j)
    print('graphs',sum(x[2] for x in rows))
    n=0;ex=rob=0
    edges=list(graphs(2,2))
    for left,right in product(edges,repeat=2):
        n+=1
        L=grants(left,2);R=grants(right,2)
        common=[a&b for a,b in zip(left,right)]
        need(grants(common,2)==L&R and hall(common)==bool(L&R),(left,right))
        ex+=int(bool(L and R));rob+=int(bool(L&R))
    print('02 two records / each world possible / constant plan / loss',n,ex,rob,ex-rob)

def civic():
    # Two public states, two hidden worlds per state. A single record per
    # state. Each world contributes one of 16 two-by-two incidence matrices.
    elig=list(graphs(2,2))
    outcomes=[]
    for a,b in product(elig,repeat=2):
        robust=grants(a,2)&grants(b,2)
        condition=hall([x&y for x,y in zip(a,b)])
        outcomes.append((robust,condition))
    # Enumerate assignments explicitly through their two-bit masks.
    def mask(v): return int((0,1) in v)+2*int((1,0) in v)
    mult=Counter((mask(s),b) for s,b in outcomes)
    total=may=keep=open_count=0
    for adj in graphs(2,2):
        for (p,k),(q,l) in product(mult,repeat=2):
            w=mult[(p,k)]*mult[(q,l)]
            start=reach(adj,0)
            ok=[k,l]
            # A policy must work in all states reachable from the initial one.
            has=any(all((p,q)[i]&(1<<policy[i]) for i in start) for policy in product(range(2),repeat=2))
            survives=(0 in core(adj,ok,False))
            active=(0 in core(adj,ok,True))
            need(has==survives and active==(has and all(adj[i] for i in start)),(adj,p,q))
            total+=w;may+=w*k;keep+=w*survives;open_count+=w*active
    need(total==16**5,total)
    print('03 two states, invisible two worlds per state. enumerated by policy-mask classes')
    print('systems / now / safe / safe and nonblocking',total,may,keep,open_count)
    # Closed-loop control: for each of two states and two actions, choose
    # one of four successor sets. Include nonterminal and terminal arenas.
    n=ok=strong=0
    for trans in graphs(4,2):
        for p,q in product(range(4),repeat=2):
            n+=1
            for must in (False,True):
                def direct(policy):
                    e=[trans[2*i+policy[i]] for i in range(2)]
                    return all(((p,q)[i]>>policy[i])&1 and (e[i] or not must) for i in reach(e,0))
                possible=any(direct(y) for y in product(range(2),repeat=2))
                K={0,1}
                while True:
                    prev=K
                    K={i for i in prev if any(((p,q)[i]>>a)&1 and trans[2*i+a]<=prev and
                           (trans[2*i+a] or not must) for a in range(2))}
                    if K==prev:break
                need(possible==(0 in K),(trans,p,q,must))
                if must:strong+=possible
                else:ok+=possible
    print('04 action-dependent systems / safe / safe and nonblocking',n,ok,strong)

def society():
    n=pair=common=cint=pint=0
    for m in graphs(3,4):
        n+=1
        together=bool(set.intersection(*m))
        two=all(a&b for a,b in product(m,repeat=2))
        pair+=two;common+=together
        if all(a and len(a)==1+max(a)-min(a) for a in m):
            cint+=1;pint+=two
            need(two==together,m)
    print('05 three members four slots / pairwise / joint / fragmented counterexamples',n,pair,common,pair-common)
    print('closed nonempty intervals / pairwise (=joint)',cint,pint)
    gcount=0
    for adj,b in product(graphs(3,3),product((False,True),repeat=3)):
        gcount+=1
        nodes=core(adj,b,False)
        need(nodes=={x for x in range(3) if all(b[y] for y in reach(adj,x))},adj)
    print('06 supply networks with endowments checked against deletion',gcount)
    # Sen. a,b,z are coded as 0,1,2. Include strict social orders only.
    scores=[]
    for r in permutations(range(3)):
        scores.append((r[0]<r[1],r[2]<r[0],r[1]<r[2]))
    need(not any(map(all,scores)),scores)
    need(all(any(all(v for i,v in enumerate(s) if i!=j) for s in scores) for j in range(3)),scores)
    print('07 strict orders / satisfying all / counts after dropping each condition',len(scores),0,
          [sum(all(v for i,v in enumerate(s) if i!=j) for s in scores) for j in range(3)])
    # Each agent works or cares in a period. Exactly one of each duty.
    duties=turn=0
    for r in product(range(2),repeat=4):
        if all(r[i]!=r[i+1] for i in (0,2)):
            duties+=1;turn+=(r[0]!=r[2])
    print('08 valid household schedules / rotating / standing',duties,turn,duties-turn)
    # Two sales of independently held items. Check commutation.
    def apply(state,s):
        item,seller,buyer,valid=s
        ans=list(state)
        if valid and state[item]==seller:ans[item]=buyer
        return tuple(ans)
    deals=list(product(range(2),range(2),range(2),range(16)))
    deals=[(a,b,c,d==15) for a,b,c,d in deals]
    count=diff=0
    for s,t,own in product(deals,deals,product(range(2),repeat=2)):
        if s[0]!=t[0]:
            count+=1
            need(apply(apply(own,s),t)==apply(apply(own,t),s),(s,t,own))
        else:diff+=apply(apply(own,s),t)!=apply(apply(own,t),s)
    print('09 independent sale pairs with initial title / same-item noncommuting',count,diff)
    # Output, demand, new output, extra buying power in 0..5.
    bad=total=gap=0
    for q,d,a,b in product(range(6),repeat=4):
        if d<q:
            total+=1;gap+=(d+b>=q+a)
            if b<=a:bad+=d+b>=q+a
    need(bad==0,bad)
    print('10 initial surplus states / reversals allowing all buy / reversals if buy<=add',total,gap,bad)
    # Finite schedules, history visibility and responsibility.
    for n in [2,3,4]:
        lost=0;limited=0
        for slots in graphs(n,n):
            if all(len(x)<n for x in slots):
                limited+=1;lost+=len(set.union(*slots))==n
        print('11 finite schedules square size / all limited / all slots sold',n,limited,lost)
    d={}
    for cause,k,f,e in product((0,1),repeat=4):
        d.setdefault((cause,k,f),set()).add(bool(cause and (k or f) and not e))
    print('12 responsibility observations / conflicting when excuse erased',len(d),sum(len(v)==2 for v in d.values()))

def councils():
    # Ballots and coalitions use bit i for seat i. A decision rule has
    # one bit for each of the 2^n ballots. Test the raw definitions first.
    def test(n):
        seats=range(n)
        ballots=range(1<<n)
        tables=range(1<<(1<<n))
        def val(f,v):return (f>>v)&1
        def obey(f,c):
            for v in ballots:
                if (v&c)==0 and val(f,v)!=0:return False
                if (v&c)==c and val(f,v)!=1:return False
            return True
        honours={c:{f for f in tables if obey(f,c)} for c in ballots}
        pivots={f:{i for i in seats if any(val(f,v)!=val(f,v^(1<<i)) for v in ballots)} for f in tables}
        results={}
        for P in tables:
            fam=[c for c in ballots if P>>c&1]
            legal=set(tables).intersection(*(honours[c] for c in fam))
            cross={a&b for a,b in product(fam,repeat=2)}
            need(bool(legal)==(0 not in cross),(n,P,'meets'))
            forced={i for i in seats if all(i in pivots[f] for f in legal)}
            if legal:
                need(forced=={i for i in seats if (1<<i) in cross},(n,P,'sole'))
            results[P]=(legal,forced)
        return results,pivots
    data,piv=test(3)
    legal=sum(bool(v[0]) for v in data.values())
    forced=sum(bool(v[0]) and len(v[1])==3 for v in data.values())
    pairs=sum(1<<c for c in (3,5,6,7))
    majority=sum(1<<v for v in range(8) if v.bit_count()>=2)
    need(data[pairs]==({majority},{0,1,2}),data[pairs])
    print('13 three seats / promise families / feasible / guarantee every seat / majority rule code',len(data),legal,forced,majority)
    direct=0;total=0
    for P,(rules,active) in data.items():
        for edges in graphs(2,3):
            total+=1
            works=bool(rules) and any(all(all(pos in piv[f] for pos in g) for f in rules) for g in grants(edges,3))
            # Eligible requires sole overlap; Hall on the filtered graph.
            fam=[c for c in range(8) if P>>c&1]
            cross={a&b for a,b in product(fam,repeat=2)}
            empirical=[{i for i in s if (1<<i) in cross} for s in edges]
            theory=0 not in cross and hall(empirical)
            need(works==theory,(P,edges))
            direct+=works
    print('14 two applicants / three seats / one record / configurations / admitted',total,direct)
    data,piv=test(2)
    def assess(rules,mask):
        available={i for i in (0,1) if mask>>i&1}
        weak=any(any(i in piv[f] for f in rules) for i in available)
        strong=bool(rules) and any(all(i in piv[f] for f in rules) for i in available)
        return (weak,strong)
    count=Counter();n=0
    for P,Q,mask,other in product(data,data,range(4),range(4)):
        n+=1
        L,M=data[P][0],data[Q][0]
        s,t=assess(L,mask),assess(M,other)
        old=assess(L&M,mask&other)
        new=tuple(x and y for x,y in zip(s,t))
        need(L&M==data[P|Q][0],(P,Q))
        need(not old[0] or new[0],(P,Q,mask,other))
        need(not old[1] or old[0],(P,Q))
        need(not new[1] or new[0],(P,Q))
        for idx,kind in enumerate(('chosen','forced')):
            count[kind,int(old[idx]),int(new[idx])]+=1
    need(count['forced',1,0] and count['forced',0,1],count)
    for kind in ('chosen','forced'):
        print('15 two records / one applicant / two seats / old-new 00 01 10 11',kind,n,*(count[kind,i,j] for i,j in product((0,1),repeat=2)))

def call(exe,args,cwd):
    r=subprocess.run([exe,*args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return r.returncode,r.stdout.decode('utf8',errors='replace').strip()
def names(s):
    ns=''
    for line in s.splitlines():
        if line.startswith('namespace '):ns=line.split()[1]
        if line.startswith('theorem '):yield ns+'.'+line.split()[1]
def lean(exe,src):
    code,log=call(exe,['--version'],P)
    need(code==0 and '3.42.1' in log,log);print(log)
    code,log=call(exe,['-j1','-t0','Right.lean'],P)
    need(code==0 and not log,log)
    print('Right.lean -t0  exit 0; no output')
    ns=list(names(src));need(len(ns)==len(set(ns)) and len(ns)>0,ns)
    with tempfile.TemporaryDirectory() as tmp:
        trial=Path(tmp)/'Inspect.lean'
        out='\n'.join('#eval "@@'+n+'"\n#print axioms '+n for n in ns)
        trial.write_text(src+'\n'+out+'\n',encoding='utf8')
        code,log=call(exe,['-j1','-t0',trial.name],tmp)
        need(code==0 and 'warning:' not in log and 'error:' not in log,log[:1000])
        records=log.replace('\r','').replace('"','').split('@@')
        need(len(records)==len(ns)+1,log[:500]);counts=Counter()
        for name,s in zip(ns,records[1:]):
            first,*deps=s.strip().splitlines()
            need(first==name and deps and set(deps)<={'no axioms','quot.sound','propext','classical.choice'},s)
            label=' / '.join(sorted(deps));counts[label]+=1
            print(name,'   ',label)
        print('axiom audit',len(ns),dict(counts))
        bad=[
        ('mutual', 'theorem h (a b : Prop) (p : a) (q : b) : a ∧ b := ⟨p,q⟩','(q : b)','(q : a)'),
        ('time','theorem h (F : ℕ → ℕ → Prop) (p : ∃ t,∀ n,F n t) : ∃ t,∀ n,F n t := p','p : ∃ t,∀ n','p : ∀ n,∃ t'),
        ('coverage','theorem h (f : bool → bool) (n : f tt ≠ f ff) : f tt ≠ f ff := n','n : f tt ≠','n : f tt ='),
        ('transition','theorem h (x : ℕ) : x+1 = nat.succ x := rfl','x+1','x+2')]
        for name,good,part,mutation in bad:
            for i,program in enumerate([good,good.replace(part,mutation)]):
                trial.write_text(program+'\n',encoding='utf8')
                code,log=call(exe,['-j1',trial.name],tmp)
                need((code==0 and not log) if i==0 else (code!=0 and 'error:' in log),log)
                print('control',name,'accepted' if i==0 else 'mutant rejected',log.replace(tmp,'<temp>').splitlines()[:1])
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--finite',action='store_true',help='finite tests only')
    ap.add_argument('--lean',default='lean',help='executable name or absolute path')
    args=ap.parse_args()
    f=P/'Right.lean';sha=hashlib.sha256(f.read_bytes()).hexdigest()
    need(sha==(P/'proof.sha256').read_text(encoding='utf8').split()[0],'source SHA changed')
    src=f.read_text(encoding='utf8')
    print('SHA256',sha,flush=True)
    need(not re.search(r'\b(sorry|admit|axiom|axioms|unsafe|constant)\b',src),'unexpected token')
    matrix();civic();society();councils();print('finite tests passed',flush=True)
    if not args.finite:lean(args.lean,src)
    print('OK finite only' if args.finite else 'OK finite and Lean')
