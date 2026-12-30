"""Three-file exhaustive oracle, comparison and deadline tests, Lean audit. Python 3.10+."""
from pathlib import Path
from functools import lru_cache
from itertools import product
from collections import Counter
import subprocess, tempfile, hashlib, re, sys

def need(ok, why):
    if not ok:
        raise ValueError(why)

root = Path(__file__).resolve().parent
src = root/'Relay.lean'
digest = hashlib.sha256(src.read_bytes()).hexdigest()
need(digest == (root/'relay.sha256').read_text().split()[0], 'source changed')
print('SHA256',digest)
nodes = range(3)
masks = range(8)
arcs = [(a,b) for a in nodes for b in nodes if a!=b]
graphs = range(64)
def arc(a,b):
    return 1<<arcs.index((a,b))
def has(mask, node):
    return (mask>>node)&1
edges = {g:[(a,b) for a,b in arcs if arc(a,b)&g] for g in graphs}
transpose = {g:sum(arc(b,a) for a,b in edges[g]) for g in graphs}
row = [sum(arc(a,b) for b in nodes if a!=b) for a in nodes]
col = [sum(arc(a,b) for a in nodes if a!=b) for b in nodes]
# The oracle enumerates all truth tables, without computing any paths.
gain = [sum(arc(a,b) for a,b in arcs if not has(f,a) and has(f,b)) for f in masks]
def legal(p,q,r):
    return [f for f in masks if f&p==p and not f&q and not gain[f]&transpose[r]]
def classify(js,e):
    common, starts, ends = e,7,7
    if not js:
        return 0
    for j in js:
        good = e & gain[j]
        if not good:
            return 1
        common &= good
        starts &= sum(1<<a for a in nodes if row[a]&good)
        ends &= sum(1<<b for b in nodes if col[b]&good)
    need(bool(starts)==bool(ends)==bool(common), ('one endpoint',js,e))
    return 3 if common else 2

# Graph side: reflexive transitive closure by elimination of intermediate vertices.
def closure(g):
    z = [1<<i for i in nodes]
    for a,b in edges[g]:
        z[a] |= 1<<b
    for k in nodes:
        for a in nodes:
            if has(z[a],k):
                z[a] |= z[k]
    return z
reach = {g:closure(g) for g in graphs}
@lru_cache(None)
def least(p,r):
    out = 0
    for a in nodes:
        if has(p,a):
            out |= reach[r][a]
    return out
counts = Counter()
sign = {}
for r in graphs:
    table = [[0,0] for _ in graphs]
    for p,q in product(masks,repeat=2):
        js = legal(p,q,r)
        pos = least(p,r)
        neg = sum(1<<a for a in nodes if reach[r][a]&q)
        need(bool(js)==(not pos&q),(p,q,r))
        if js:
            need(pos in js and (7^neg) in js and all(f&pos==pos and not f&neg for f in js),'extremal')
        for e in graphs:
            c = classify(js,e)
            counts[c] += 1
            mix = r|transpose[e]
            forced = any(has(neg,a) and has(pos,b) for a,b in edges[e])
            need((c>=2)==bool(js and least(p,mix)&q),(r,e,p,q,'each'))
            need((c==3)==bool(js and forced),(r,e,p,q,'fixed'))
            if c==1:
                f = least(p,mix)
                need(f in js and not gain[f]&e,(r,e,p,q,'avoiding rule'))
            if c>=2:
                table[e][0] |= 1<<(8*p+q)
            if c==3:
                table[e][1] |= 1<<(8*p+q)
    sign[r] = table
need(len(counts)==4 and sum(counts.values())==262144,counts)
print('Three-file instances (contradiction, avoidable, each only, fixed)',sum(counts.values()),[counts[k] for k in range(4)])

pairs = Counter()
drops = 0
for r,e,g in product(graphs,repeat=3):
    before,after = sign[r][e],sign[r][g]
    each = (before[0]&~after[0])==0
    fixed = (before[1]&~after[1])==0
    sim = all(has(reach[r|transpose[g]][b],a) for a,b in edges[e])
    repl = all(has(reach[r][b],a) or
               any(has(reach[r][x],a) and has(reach[r][b],y) for x,y in edges[g])
               for a,b in edges[e])
    need(each==sim and fixed==repl,(r,e,g,each,fixed))
    pairs[int(each)+int(fixed)] += 1
    need(not fixed or each,('stronger comparison',r,e,g))
    if not g&~e:
        # All possible sets of amendments closing at a given minute.
        need((after[0]&~before[0])==(after[1]&~before[1])==0,'earlier')
        lost = before[0]&~after[0]
        while lost:
            k = (lost&-lost).bit_length()-1
            lost &= lost-1
            p,q = divmod(k,8)
            f = least(p,r|transpose[g])
            need(f in legal(p,q,r) and not gain[f]&g and gain[f]&(e^g),('expiry',r,e,g,p,q))
            drops += 1
need(len(pairs)==3 and sum(pairs.values())==262144 and drops>0,pairs)
print('Ordered comparisons (neither, each only, both)',sum(pairs.values()),[pairs[k] for k in range(3)])
print('Losses with an expiring witness over all survivor subsets',drops)
trips = arc(0,1)|arc(1,2)
van = arc(0,2)
js = legal(4,1,0)
need(js==[4,6] and classify(js,trips)==2 and classify(js,van)==3,'first marking')
need(classify(legal(4,2,0),trips)==3 and classify(legal(4,2,0),van)==1,'move white')
need(classify(legal(7,0,0),63)==1,'universal grant')
for t in range(20):
    g = sum(arc(a,b) for a,b in edges[trips] if t<=(8,17)[a])
    need((classify(js,g)==2)==(t<=8) and bool(gain[4]&g)==(t<=17) and classify(js,g)!=3,t)
# Independent counterexamples for the four edits below.
need(not least(4,trips)&1 and least(4,transpose[trips])&1,'wrong direction')
need(not sign[0][van][0]&~sign[0][trips][0] and not has(reach[transpose[trips]][0],2),'reverse comparison')
need(sign[0][van][1]&~sign[0][trips][1],'a path is not a fixed amendment')
need(classify(js,arc(1,2))==1 and classify(js,trips)==2,'closing minute')
print('Finite tests passed.')

def run(*args):
    p = subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return p.returncode,p.stdout.decode('utf8',errors='replace').replace('\r','').strip()

if len(sys.argv)>1:
    lean = sys.argv[1]
    rc,out = run(lean,'--version')
    need(rc==0 and 'version 3.42.1,' in out,out)
    print(out)
    code = src.read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe|meta)\b',code),'placeholder')
    names = re.findall(r'^theorem (\w+)',code,re.M)
    need(len(set(names))==len(names)==18,names)
    classic = set('evade each fixed comparison fixed_comparison last_minute gap clock express'.split())
    with tempfile.TemporaryDirectory() as t:
        path = Path(t)/'Audit.lean'
        extra = '\n'.join('#eval "@@Relay.'+n+'"\n#print axioms Relay.'+n for n in names)
        path.write_bytes((code+'\n'+extra+'\n').encode('utf8'))
        rc,out = run(lean,'-j1','-t0',str(path))
        need(rc==0 and 'warning:' not in out and 'error:' not in out,out)
        blocks = out.replace('"','').split('@@')
        need(not blocks[0] and len(blocks)==19,'count')
        for n,block in zip(names,blocks[1:]):
            name,*ax = block.strip().splitlines()
            expected = ['classical.choice','propext','quot.sound'] if n in classic else ['no axioms']
            need(name=='Relay.'+n and sorted(ax)==expected,block)
            print(name,' / '.join(sorted(ax)))
        mutations = [
            (':= r a b ∨ e b a',':= r a b ∨ e a b','theorem each'),
            ('e a b → Walk (Mix r g) b a','e a b → Walk (Mix r g) a b','theorem comparison'),
            ('Fixed p q r g) ↔ Replaces r e g','Fixed p q r g) ↔ Simulates r e g','def OpenAt'),
            ('until t) ↔ t ≤ 8','until t) ↔ t < 8','theorem express')]
        for old,bad,stop in mutations:
            cut = code.split(stop)[0]+'end Relay\n'
            need(code.count(stop)==1 and cut.count(old)==1,old)
            if stop=='def OpenAt':
                # Reuse the proved equivalence at the altered type. This makes the
                # type mismatch explicit before any tactics are run.
                claim = cut.split('theorem fixed_comparison : ')[1].split(' :=')[0]
                cut = cut.replace('end Relay\n', 'example : '+claim.replace(old,bad)+
                                  ' := fixed_comparison\nend Relay\n')
            else:
                cut = cut.replace(old,bad)
            path.write_bytes(cut.encode('utf8'))
            rc,out = run(lean,'-j1','-t0',str(path))
            type_error = ('type mismatch' in out or
                          (stop=='theorem express' and 'invalid type ascription' in out and
                           't ≤ until bare b' in out and 't < 8' in out))
            need(rc!=0 and 'error:' in out and type_error and
                 all(k not in out for k in ['unknown identifier','invalid syntax','unexpected token']),
                 (bad,out[:900]))
            print('Rejected modified source',bad)
    print('Lean checks passed.')
