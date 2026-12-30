"""Run the finite experiment with Python 3; add the path to Lean 3.42.1 for formal verification."""
from pathlib import Path
from itertools import product
import subprocess,tempfile,re,hashlib,sys
d=Path(__file__).resolve().parent
f=d/'Threshold.lean'
def require(cond,label):
    if not cond:raise ValueError(label)
def run(*cmd):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=p.stdout.decode('utf8',errors='replace').replace('\r','').strip()
    require(p.returncode==0,s)
    return s
source=f.read_text('utf-8')
digest=hashlib.sha256(f.read_bytes()).hexdigest()
require(digest==(d/'threshold.sha256').read_text('utf8').split()[0],'SHA256')
print('SHA256',digest)
def distinguish(total,msg,queries,cap):
    evidence={}
    for w,m in zip(total,msg):
        answers=tuple(w+q<=cap for q in queries)
        if m in evidence and evidence[m]!=answers:return False
        evidence[m]=answers
    return True
for cap in [0,1,2,3,4,5,9,48,120]:
    used=range(cap+1)
    rows={tuple(x+y<=cap for y in used) for x in used}
    require(len(rows)==cap+1,('distinguishable rows',cap))
    require(all((x+y<=cap)==(y<=cap-x)for x in used for y in used),('remaining',cap))
    if cap==9:
        print('used=0..9; columns are possible extra hours 0..9')
        for x in used:print(x,''.join('Y' if x+y<=cap else '.'for y in used))
print('All encoders of four totals into m symbols, ordinary cap=3')
for m,count in [(1,0),(2,0),(3,0),(4,24),(5,120)]:
    t=0
    for code in product(range(m),repeat=4):
        ok=distinguish(range(4),code,range(4),3)
        require(ok==(len(set(code))==4),'full question family')
        t+=ok
    print(m,t,'of',m**4);require(t==count,'enumeration')
code=[x+1<=9 for x in range(10)]
require(distinguish(range(10),code,[1],9),'restricted')
require(not distinguish(range(10),code,range(10),9),'expanded')
print('Fixed one-hour question: 2 reports work. Same reports for all questions: rejected.')
scales=[[1]+[1+i+k for i in range(1,30)]for k in range(80)]
require(all(a[0]==1 and all(x<y for x,y in zip(a,a[1:])) for a in scales),'order')
require(len(set(a[1]for a in scales))==len(scales),'identifiability')
print('80 scales, 30 levels each: unit fixed, each strictly increasing, level two always distinct.')
print('Finite checks passed.')
if len(sys.argv)>1:
    exe=sys.argv[1];v=run(exe,'--version');require('3.42.1' in v,v);print(v)
    require(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe)\b',source),'placeholder')
    require(not run(exe,'-j1','-t0',str(f)),'diagnostic')
    names=re.findall(r'^theorem (\w+)',source,re.M);require(len(names)==13,'count')
    with tempfile.TemporaryDirectory() as t:
        a=Path(t)/'Audit.lean'
        a.write_text(source+'\n'+'\n'.join('#print axioms Threshold.'+s for s in names)+'\n',encoding='utf8')
        out=run(exe,'-j1','-t0',str(a)).splitlines()
        require(out==['no axioms']*len(names),out)
        for s,b in zip(names,out):print('Threshold.'+s,b)
        neg=Path(t)/'Negative.lean'
        for i,(a,b) in enumerate([('used + y ≤ cap','used + y < cap'),('scale k 0 = 1','scale k 0 = 2')]):
            require(a in source,'missing mutation')
            neg.write_text(source.replace(a,b,1),encoding='utf8')
            bad=subprocess.run([exe,'-j1','-t0',str(neg)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(bad.returncode!=0 and b'error:'in bad.stdout,'kernel should reject mutation')
            print('Broken claim',i+1,'rejected')
    print('Proof and dependency checks passed.')
