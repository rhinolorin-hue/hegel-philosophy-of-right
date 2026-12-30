"""Independent checks for SixDays.lean. Standard library only."""
from pathlib import Path
from itertools import product
from math import comb
from collections import Counter
import subprocess,tempfile,hashlib,re,sys
here=Path(__file__).resolve().parent
file=here/"SixDays.lean"
digest=hashlib.sha256(file.read_bytes()).hexdigest()
src=file.read_text('utf-8')
def check(ok,what):
    if not ok:raise ValueError(what)
def run(*args):
    z=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=z.stdout.decode('utf-8',errors='replace').strip().replace('\r','')
    check(z.returncode==0,out)
    return out
print("SHA256",digest)
expected=(here/'sixdays.sha256').read_text('utf-8').split()[0]
check(expected==digest,"source hash")
n=Counter()
for a in product(range(11),repeat=6):
    day=max(a)<=9
    week=sum(a)<=48
    eight=max(a)<=8
    n[day,week,eight]+=1
print('0..10 per day for six ordered days. day<=9, week<=48, day<=8, count')
for x,count in sorted(n.items()):print(*x,count)
check(sum(n.values())==11**6,"sample size")
check(n[True,True,True]==9**6,"uniform eight")
check(n[True,True,False]==10**6-comb(11,6)-9**6,"extra schedules")
check(n[True,False,False]==comb(11,6),"fail weekly only")
check(n[False,False,False]+n[True,False,False]==comb(17,6)-6,"fail weekly")
print('Fits',n[True,True,False]+n[True,True,True])
print('Daily 8',9**6)
print('Two mills. Total pairs, both local, jointly valid, overlooked violations')
counts=Counter((max(x,y)<=9,x+y<=9) for x,y in product(range(11),repeat=2))
check(counts=={(True,True):55,(True,False):45,(False,False):21},counts)
print(sum(counts.values()),counts[True,False]+counts[True,True],counts[True,True],counts[True,False])
if len(sys.argv)>1:
    exe=sys.argv[1]
    version=run(exe,'--version')
    check('3.42.1' in version,version)
    print(version)
    check(not re.search(r'\b(sorry|admit|axiom|axioms|constant|unsafe)\b',src),'placeholder')
    check(run(exe,'-j1','-t0',str(file))=='','unexpected diagnostics')
    names=re.findall(r'^theorem (\w+)',src,re.M)
    check(len(names)==7,'count')
    with tempfile.TemporaryDirectory() as t:
        trial=Path(t)/'Audit.lean'
        trial.write_text(src+'\n'+'\n'.join('#print axioms SixDays.'+s for s in names)+'\n',encoding='utf8')
        out=run(exe,'-j1','-t0',str(trial)).splitlines()
        check(out==['no axioms']*7,out)
        for s,ax in zip(names,out):print('SixDays.'+s,ax)
    print('Lean checks passed.')
print('Finite checks passed.')
