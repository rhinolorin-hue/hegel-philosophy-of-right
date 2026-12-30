"""Offline audit of the published Hegel comparison edition. Python 3.10+.
The full run requires the community release of Lean 3.42.1.
"""
import argparse
import csv
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

P = Path(__file__).resolve().parent
FILES = [('Right','T',144), ('SixDays','SD',7), ('Threshold','TH',13),
         ('Ledger','LD',8), ('Rooms','RM',5), ('Routes','RT',13),
         ('Gate','GT',10), ('Window','WN',13), ('Relay','RY',18)]
AX = {'no axioms':158, 'classical.choice':3, 'propext':16,
      'classical.choice / propext / quot.sound':54}
INDEX = '180aa6a7ca6282084b2d2cee6c46d3d23b0dfc3470e3f6e22e6688941435df19'
SCAN = '510332256dc68dd5dfc134d43ceddde4362b8bf5518432edb8888c2e770725ef'


def need(ok, message):
    if not ok:
        raise ValueError(str(message))


def digest(name):
    return hashlib.sha256((P/name).read_bytes()).hexdigest()


def data(name):
    with (P/name).open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t' if name.endswith('.tsv') else ','))


def check_release():
    listed = set()
    for line in (P/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        expected, name = line.split('  ',1)
        need(Path(name).name == name and name not in listed, name)
        need(digest(name) == expected, 'Checksum mismatch in '+name)
        listed.add(name)
    need({'Proofs.csv','Passages.csv','Reader.html','Original-index.csv',
          'Hegel-1821.pdf','verify.py'} <= listed, 'Incomplete release manifest')
    print('Release checksums match for',len(listed),'files.')


def named(src):
    ns = None
    for i, line in enumerate(src.splitlines(), 1):
        if line.startswith('namespace '):
            ns = line.split()[1]
        if line.startswith('theorem '):
            need(ns, 'missing namespace')
            yield ns + '.' + line.split()[1],i


def inspect():
    need(digest('Original-index.csv') == INDEX, 'Unexpected HR-P02 table')
    need(digest('Hegel-1821.pdf') == SCAN, 'Unexpected PDF')
    old = data('Original-index.csv')
    pub = data('Proofs.csv')
    main = data('Primary-zh.csv')
    need(len(pub) == len(old) == 231 and len(main) == 144, 'index lengths')
    names, blocks = {}, []
    for stem, prefix, count in FILES:
        filename = stem + '.lean'
        src = (P/filename).read_text(encoding='utf-8-sig')
        need(not re.search(r'\b(sorry|admit|axiom|axioms|unsafe|constant)\b',src),stem)
        h = digest(filename)
        blocks.append(src)
        items = list(named(src))
        need(len(items)==count,filename)
        for k,(name,line) in enumerate(items,1):
            num = len(names)
            ident = prefix + str(k).zfill(3 if prefix=='T' else 2)
            a,b = old[num],pub[num]
            need((ident,name,str(line),filename,h)==(a['编号'],a['Lean 声明'],a['起行'],
                 Path(a['源码相对路径']).name,a['声明所在文件 SHA-256']),ident)
            need(a['内核检查']=='通过' and a['公理依赖'] in AX,ident)
            need((ident,name,str(line),filename,h,a['公理依赖'],a['中文释义'],
                 a['原节局部重构'],a['原节模型对照']) ==
                 tuple(b[t] for t in ('id','name','line','file','sha256','axioms','zh',
                 'reconstruction','comparison')),ident)
            need(b['en'].strip() and name not in names.values() and ident not in names,ident)
            names[ident] = name
            if stem=='Right':
                c = main[num]
                st = '\n'.join(src.splitlines()[line-1:int(c['止行'])])
                need((ident,name,str(line),a['公理依赖'],a['中文释义'])==
                     (c['编号'],c['Lean 声明'],c['起行'],c['公理'],c['中文释义']),ident)
                need(' '.join(st.partition(':=')[0].split())==c['形式声明'],ident)
                need(c['直接引用']==b['uses'] and c['直接被引']==b['used_by'],ident)
    need(Counter(x['axioms'] for x in pub)==AX,'axiom totals')
    ids = ['V'+str(i) for i in range(1,21)]+list(map(str,range(1,361)))
    zh,con,loc,para = [data(f) for f in
            ('Reading-zh.csv','Concordance.csv','Locations.tsv','Passages.csv')]
    need(ids == [x['读码'] for x in zh] == [x['key'] for x in con] ==
            [x['读码'] for x in loc] == [x['id'] for x in para],'passage keys')
    labels = {'局部重构':'local','模型对照':'comparison','文本论证':'text'}
    for rows,counts in [(para[:20],(0,5,15)),(para[20:],(30,216,114))]:
        need(Counter(x['kind'] for x in rows) == Counter(dict(zip(labels.values(),counts))),
             'section counts')
    for z,w,l,r in zip(zh,con,loc,para):
        i = r['id']
        need((w['link'],w['R_blocks']) == (z['德文链接'],z['自注块数']),i)
        need((r['kind'],r['proofs'],r['page'],r['print'],r['web'],r['x'],r['y']) ==
             (labels[z['形式化状态']],z['关联编号'],l['PDF页序'],l['初版起页序'],
              w['link'],l['横坐标pt'],l['纵坐标pt']),i)
        need(1<=int(r['page'])<=380 and r['en'].strip() and r['title'].strip(),i)
        need(l['初版影印本'].endswith('#page='+r['page']),i)
        need((z['类型']=='验') == (r['kind']=='local'),i)
        need(bool(r['proofs'])==(r['kind']!='text'),i)
        keys = r['proofs'].split()
        need(all(k.startswith('T') for k in keys) and
             [names[a] for a in keys]==z['Lean 声明'].split(),i)
    for r in pub:
        for mode,col in [('local','reconstruction'),('comparison','comparison')]:
            expected = [x['id'] if x['id'].startswith('V') else '§'+x['id']
                        for x in para if x['kind']==mode and r['id'] in x['proofs'].split()]
            need(expected==r[col].split(),r['id'])
        need([x['id'] for x in pub if r['id'] in x['uses'].split()]==r['used_by'].split(),r['id'])
        need(all(t in names and list(names).index(t)<list(names).index(r['id'])
                 for t in r['uses'].split()),r['id'])
    notes=data('Notes.tsv')
    need([r['编号'] for r in notes] == ['FN%02d'%i for i in range(1,11)]+
            ['ER%02d'%i for i in range(1,13)],'apparatus')
    for note in notes:
        need(note['读码'] in ids and 1<=int(note['PDF首页'])<=int(note['PDF末页'])<=380,note)
    print('HR-P02 index SHA-256',INDEX)
    print('380 passage links and 231 names, source lines, hashes and backlinks agree.')
    print('Sections 1 to 360: 30 local reconstructions, 216 comparisons, 114 textual readings.')
    print('Preface: 5 comparisons, 15 textual readings. 10 notes and 12 errata located.')
    return pub,blocks


def run_checks(exe):
    for stem,_,_ in FILES:
        print('\n---',stem,'---',flush=True)
        args = (['--lean',exe] if exe else ['--finite']) if stem=='Right' else ([exe] if exe else [])
        proc = subprocess.run([sys.executable,'-B','-X','utf8','check-'+stem+'.py',*args],
                              cwd=P,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log = proc.stdout.decode('utf8',errors='replace').replace('\r','').strip()
        print(log,flush=True)
        need(proc.returncode==0,stem+' check failed')


def lean(exe,src):
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'Audit.lean'
        f.write_bytes(src.encode('utf8'))
        result=subprocess.run([exe,'-j1','-t0',f.name],cwd=tmp,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        log=result.stdout.decode('utf8',errors='replace').replace('\r','').strip()
        need(result.returncode==0 and 'warning:' not in log and 'error:' not in log,log[:1500])
        return log


def audit(exe,rows,blocks):
    code='\n\n'.join(blocks)+'\n'
    extra=['#eval "@@'+r['name']+'"\n#print axioms '+r['name'] for r in rows]
    items=lean(exe,code+'\n'.join(extra)+'\n').replace('"','').split('@@')
    need(not items[0] and len(items)==len(rows)+1,'audit length')
    print('\n--- Combined audit ---')
    for r,s in zip(rows,items[1:]):
        name,*ax=s.strip().splitlines()
        need((name,' / '.join(sorted(ax)))==(r['name'],r['axioms']),(r['id'],s))
        print(r['id'],name,'PASS',r['axioms'])
    print('231 named theorems accepted with zero errors and zero warnings in the combined run.')
    print('Axiom profiles',dict(Counter(r['axioms'] for r in rows)))
    graph=references(exe,code,[r['name'] for r in rows])
    ids={r['name']:r['id'] for r in rows}
    for r in rows:
        need([ids[n] for n in graph[r['name']]]==r['uses'].split(),r['id']+' references')
    print('Checked',sum(map(len,graph.values())),'direct references among named results.')


def references(exe,code,names):
    extra="""
open tactic
meta def showLocalUses (n : name) : tactic unit := do
 d ← get_decl n,
 let acc := expr.fold d.value ([] : list name) (λ e _ a,
      match e with
      | expr.const k _ := if k ∈ a then a else k::a
      | _ := a
      end),
 trace ("@@" ++ to_string n ++ "|" ++ string.intercalate " " (acc.map to_string))
"""
    extra+='\n'.join('run_cmd showLocalUses `'+k for k in names)
    log=lean(exe,code+extra+'\n')
    graph={}
    for t in log.split('@@')[1:]:
        k,uses=t.split('|',1)
        constants=set(uses.split())
        graph[k]=[p for p in names if p in constants]
    need(list(graph)==names,'reference extraction')
    return graph


def main():
    q=argparse.ArgumentParser(description=__doc__)
    opt=q.add_mutually_exclusive_group()
    opt.add_argument('--finite',action='store_true',help='Python checks only, without Lean')
    opt.add_argument('--lean',default='lean',help='executable name or path')
    q.add_argument('--release',action='store_true',help='also check the release file manifest')
    a=q.parse_args()
    if a.release:
        check_release()
    rows,blocks=inspect()
    exe=None
    if not a.finite:
        exe=shutil.which(a.lean)
        need(exe,'Install Lean 3.42.1, pass --lean PATH, or select --finite for Python only.')
        exe=os.path.abspath(exe)
        version=subprocess.run([exe,'--version'],cwd=P,check=True,capture_output=True).stdout.decode().strip()
        need('version 3.42.1,' in version,version+' (requires Lean 3.42.1)')
        print(version)
        # Preserve a toolchain selection for elan when checking in temporary directories.
        os.environ.setdefault('ELAN_TOOLCHAIN','leanprover-community/lean:3.42.1')
    run_checks(exe)
    if exe:
        audit(exe,rows,blocks)
        print('PASS. Nine files checked separately and together. All recorded dependencies agree.')
    else:
        print('PASS. Python checks only. Lean has not run.')


if __name__=='__main__':
    main()
