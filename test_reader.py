"""Optional Playwright test of the local reader. No network during the run."""
import os
from pathlib import Path
from playwright.sync_api import sync_playwright
import sys,hashlib,csv,json
R=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).parent).resolve()
def req(x,msg='failed'):
    if not x:raise AssertionError(msg)
with sync_playwright() as p:
    b=p.chromium.launch(executable_path=os.environ.get('TEST_CHROMIUM'),headless=True,args=['--disable-gpu','--disable-background-networking','--disable-sync','--no-first-run'])
    c=b.new_context(viewport={'width':1440,'height':940},offline=True)
    page=c.new_page()
    bad=[]
    page.on('pageerror',lambda e:bad.append(str(e)))
    page.on('console',lambda e:bad.append(e.text[:330]) if e.type=='error' else None)
    page.on('request',lambda r:bad.append(r.url[:160]) if r.url.startswith(('http:','https:')) else None)
    page.set_default_timeout(16000)
    page.goto((R/'Reader.html').as_uri())
    if bad: print('diagnostics',bad[:8])
    def ready():
        page.wait_for_function('() => document.getElementById("scan").naturalWidth>600')
    ready()
    print('start',page.title(),page.locator('#page').input_value(),flush=True)
    req(page.locator('#page').input_value()=='94')
    page.locator('#chinese summary').click()
    req('白班' in page.locator('#chinese').inner_text())
    page.locator('#article a[href="#T024@67"]').click()
    page.wait_for_function('()=>document.title.startsWith("T024")')
    req(page.locator('h1').inner_text()=='Hours.two_shifts')
    req(page.locator('#chinese').get_attribute('open') is not None)
    page.locator('[data-source]').click()
    req('theorem two_shifts' in page.locator('.codeview .hl').first.inner_text())
    page.keyboard.press('Escape')
    page.locator('.back').click()
    page.wait_for_function('()=>document.title.startsWith("§67")')
    page.locator('#next-page').click()
    req(page.locator('#page').input_value()=='95')
    page.locator('#locate').click()
    page.locator('#in').click()
    req(page.locator('#fit').inner_text()=='115%')
    page.locator('#fit').click()
    for q,r in [('T135','T135'),('§360','360'),('RY18','RY18'),('V20','V20'),('FN09','FN09'),('ER12','ER12')]:
        page.locator('#search').click()
        page.locator('#q').fill(q)
        req(page.locator('#view a').first.get_attribute('href')=='#'+r,q)
        page.locator('#q').press('Enter')
        page.wait_for_function('x=>location.hash==="#"+x',arg=r)
        print('search',q,page.evaluate("document.getElementById('catalog').open"),bad[:2],flush=True)
        page.wait_for_function('()=>!document.getElementById("catalog").open')
        page.wait_for_function('r=>document.title.startsWith(r)',arg='§'+r if r.isdigit() else r)
    page.locator('[data-page="380"]').click()
    req(page.locator('#page').input_value()=='380')
    for w,h in [(1360,768),(1024,768),(790,850),(390,844),(320,680)]:
        page.set_viewport_size({'width':w,'height':h})
        page.evaluate("location.hash='#67'")
        page.wait_for_function('()=>document.title.startsWith("§67")')
        page.locator('#chinese').evaluate('e=>e.open=false')
        if w<=780: page.locator('#to-read').click()
        measure=page.evaluate('''() => [document.documentElement.scrollWidth-innerWidth,
            ...['.mast','.study','#article','.study .strip'].map(s=>{const a=document.querySelector(s);return a.scrollWidth-a.clientWidth})]''')
        print(w,measure,flush=True)
        req(max(measure)<3,str(measure))
        if w==390:
            page.locator('#to-book').click()
            ready()
            page.locator('#to-read').click()
    page.set_viewport_size({'width':1320,'height':840})
    stats=page.evaluate("""async () => {
      const pages=window.plates,d=window.edition, problems=[];
      for(let i=1;i<=380;i++){
        const im=new Image();im.src=pages[i];await im.decode();
        if(im.naturalWidth<600 || im.naturalHeight<1000)problems.push('scan '+i);
      }
      for(const entry of [...d.passages,...d.proofs,...d.notes]){
        history.replaceState(null,'','#'+entry.id);
        window.dispatchEvent(new HashChangeEvent('hashchange'));
        const heading=document.querySelector('h1')?.textContent;
        if(heading!==(entry.title||entry.name))problems.push('title '+entry.id);
        if(entry.page && +document.querySelector('#page').value!==+entry.page)problems.push('page '+entry.id);
        if(entry.file && !document.querySelector('#article code').textContent.includes('theorem '+entry.name.split('.')[1]))problems.push('proof '+entry.id);
        for(const a of document.querySelectorAll('#article a[href^="#"]')){
          const k=a.hash.substring(1).split('@')[0];
          if(![...d.passages,...d.proofs,...d.notes].some(x=>x.id===k))problems.push('bad link '+a.hash);
        }
      }
      return [pages.length-1,d.passages.length,d.proofs.length,d.notes.length,problems];
    }""")
    print('scans, passages, proofs, notes, faults',stats[:4],stats[4][:12],flush=True)
    req(stats==[380,380,231,22,[]])
    req(not bad,str(bad[:12]))
    for k,lines in page.evaluate('edition.code').items():
        req(lines==(R/k).read_text('utf8').splitlines(),k)
    print('PASS. Verified all nine source views, 633 routes and 380 local images. No network requests or JS errors.')
    b.close()
