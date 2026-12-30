"""Rebuild English indexes and local reading data. No network or extra packages."""
from pathlib import Path
import hashlib, json, csv, re
P=Path(__file__).resolve().parent
def read(name):
    with (P/name).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f,delimiter='\t' if name.endswith('.tsv') else ','))
def save(name,s):
    (P/name).write_bytes((s.rstrip()+'\n').encode('utf8'))
def fingerprint(f):
    return hashlib.sha256((P/f).read_bytes()).hexdigest()
def show(k):
    return k if k.startswith('V') else '§'+k
def linkpass(k):
    k=k.lstrip('§')
    return '['+show(k)+'](Comparison.md#'+k.lower()+')'
def linkproof(k):
    return '['+k+'](Proofs.md#'+k.lower()+')'
def links(s,fn):
    return ' · '.join(fn(k) for k in s.split()) or '—'
def url(page):
    return 'https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page='+str(page)
def ids(s):
    return [e.lstrip('§') for e in s.split()]
def main():
    rows=read('Passages.csv')
    z=read('Reading-zh.csv')
    pr=read('Proofs.csv')
    notes=read('Apparatus.csv')
    zn=read('Notes.tsv')
    if [x['id'] for x in rows]!=[x['读码'] for x in z] or len(z)!=380:
        raise ValueError('passage alignment')
    if [x['id'] for x in notes]!=[x['编号'] for x in zn] or len(zn)!=22:
        raise ValueError('notes alignment')
    if len(pr)!=231:
        raise ValueError('proof count')
    books={'Right.lean':'The main study','SixDays.lean':'Six days and two mills',
        'Threshold.lean':'Hours and scales','Ledger.lean':'Returns and hidden demand',
        'Rooms.lean':'Three keys','Routes.lean':'Before departure',
        'Gate.lean':'Before the stall closes','Window.lean':'Time to reply',
        'Relay.lean':'A second sheet'}
    kinds={'local':'Local reconstruction','comparison':'Model comparison','text':'Textual reading'}
    toc=[('V1','Preface'),('1','Introduction'),('33','Division of the work'),
        ('34','Abstract right'),('41','Property'),('71','Contract'),('82','Wrong'),
        ('105','Morality'),('115','Purpose and responsibility'),('119','Intention and welfare'),
        ('129','The good and conscience'),('142','Ethical life'),('158','The family'),
        ('182','Civil society'),('189','The system of needs'),('209','The administration of justice'),
        ('230','Public provision and the corporation'),('257','The state'),
        ('260','Constitutional law'),('275','The crown'),('287','The executive'),
        ('298','The legislature'),('321','External sovereignty'),('330','International law'),
        ('341','World history')]
    sources={n:(P/n).read_text('utf-8-sig').splitlines() for n in books}
    for j,r in enumerate(pr):
        if fingerprint(r['file'])!=r['sha256']:
            raise ValueError(r['file'])
        code=sources[r['file']]
        start=int(r['line'])-1
        if not code[start].startswith('theorem '+r['name'].split('.')[-1]+' ' ) and code[start].strip()!='theorem '+r['name'].split('.')[-1]:
            raise ValueError(r['name'])
        # Show the named proof and its immediate proof body. The source viewer
        # also provides the complete file, including variables and definitions.
        stop=start+1
        while stop<len(code):
            if re.match(r'^(theorem |def |end \w|namespace |variables? |structure |/-|--|example |inductive |universe)',code[stop]):
                break
            stop+=1
        while stop>start+1 and not code[stop-1].strip():
            stop-=1
        r['end']=str(stop)
    for item,zh in zip(notes,zn):
        item.update(section=zh['读码'],first=zh['PDF首页'],last=zh['PDF末页'],
                    printed=zh['初版印页'],zhtitle=zh['短题'],zh=zh['提示'],loc=zh['位置'])
    for r,c in zip(rows,z):
        r.update(zhtitle=c['短题'],reading=c['重构'],case=c['对照与例证'],
                 review=c['复核短句'],notes=[n['id'] for n in notes if n['section']==r['id']])
    out=dict(passages=rows,proofs=pr,notes=notes,books=books,kinds=kinds,code=sources,toc=toc)
    save('Reader-data.js','window.edition = '+json.dumps(out,ensure_ascii=False,separators=(',',':'))+';')
    # The anchors below are the entire text of the heading. GitHub lowercases them.
    a=['# A companion to the German text','',
       'Read the [method](README.md) or browse [all 231 proofs](Proofs.md). Download the repository and open **Reader.html** for the facing pages, original Chinese commentary and searchable source. The English text below is a reading guide. Quotation and textual judgments should be checked against the German page.','',
       'Each numbered heading records a **starting point**. The first link opens the Berlin facsimile at that PDF page. The printed page is given in parentheses. The second link opens a modern German reading edition on its own site. A section or note can extend over several pages.','',
       ' · '.join('['+t+'](#'+k.lower()+')' for k,t in toc),'']
    for r in rows:
        i=r['id']
        a+=['## '+i,'','**'+show(i)+' · '+r['title']+'**','',r['en'],'',
            '[Berlin scan '+r['page']+']('+url(r['page'])+') (p. '+r['print']+') · [German text]('+r['web']+') · '+kinds[r['kind']]+(' · '+links(r['proofs'],linkproof) if r['proofs'] else ''),'']
        for n in notes:
            if n['section']==i:
                a+=['> ['+n['id']+' · '+n['title']+']('+url(n['first'])+') — '+n['en']+(' [Errata in print]('+url(380)+')' if n['id'].startswith('ER') else ''),'']
    save('Comparison.md','\n'.join(a))
    a=['# 231 named results','',
       'Each entry links to a theorem declaration in one of nine files. The English gloss is a guide to the formal statement. Check the definitions, types and hypotheses above the declaration before drawing conclusions. [Run the audit](README.md#run-the-checks) · [Inspect the graph and hashes](Proofs.csv) · [Read by section](Comparison.md)','',
       'The arrows recorded here are direct uses of named results in proof terms. The section links preserve the original crosswalk for the main study. Blank section links on supplements mark the boundary of that crosswalk.','',
       ' · '.join('['+v+'](#'+next(r['id'].lower() for r in pr if r['file']==k)+')' for k,v in books.items()),'']
    for r in pr:
        fr=r['file']
        line=r['line']
        a+=['## '+r['id'],'',
            '[`'+r['name']+'`]('+fr+'#L'+line+') · '+fr+' line '+line,'',
            r['en'],'','Axioms `'+r['axioms']+'`','']
        for col,lab,fn in [('reconstruction','Local reconstruction',linkpass),('comparison','Model comparison',linkpass),('uses','Uses',linkproof),('used_by','Used by',linkproof)]:
            if r[col]:
                a+=['- '+lab+' · '+links(r[col],fn)]
        a+=['']
    save('Proofs.md','\n'.join(a))
    print('Built 380 passages, 22 apparatus entries and 231 proof records.')
if __name__=='__main__':
    main()
