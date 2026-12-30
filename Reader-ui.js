'use strict';
(() => {
const $ = key => document.getElementById(key);
const D = window.edition;
if (!D) {
  $('article').textContent='Reader-data.js is missing. Extract the entire repository before opening Reader.html.';
  return;
}
const passages = new Map(D.passages.map(x=>[x.id,x]));
const proofs = new Map(D.proofs.map(x=>[x.id,x]));
const notes = new Map(D.notes.map(x=>[x.id,x]));
const markers = new Map(D.toc);
const safe = s => String(s).replace(/[&<>"']/g, a=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[a]));
const keys = s => s.split(/\s+/).filter(Boolean).map(x=>x.replace(/^§/,''));
const label = id => /^\d+$/.test(id)?'§'+id:id;
const title = r => r.title||r.name;
const route = (id,from='')=>'#'+id+(from?'@'+from:'');
const item = (id,txt,sub='',from='') => '<a class="item" href="'+route(id,from)+'"><b>'+safe(label(id))+'</b><span>'+safe(txt)+(sub?'<small>'+safe(sub)+'</small>':'')+'</span><em aria-hidden="true">›</em></a>';
const link = (id,from='') => '<a href="'+route(id,from)+'">'+safe(label(id))+'</a>';
const sectionLinks = s=>keys(s).map(x=>link(x)).join(' · ');
let page=94,zoom=100,current='67',origin='',source=passages.get('67'),mode='p',zhOpen=false;
let lastPassage='67',positionVersion=0;
const topic = new Map();
let part='';
for(const p of D.passages){
  if(markers.has(p.id))part=markers.get(p.id);
  topic.set(p.id,part);
}
const adjacent = (r,seq,n)=>seq[seq.indexOf(r)+n];
const typeOf=id=>passages.has(id)?'p':proofs.has(id)?'t':notes.has(id)?'n':null;
const sets={p:D.passages,t:D.proofs,n:D.notes};
const maps={p:passages,t:proofs,n:notes};
function showPanel(name){
  document.body.dataset.panel=name;
  $('to-read').setAttribute('aria-pressed',String(name==='read'));
  $('to-book').setAttribute('aria-pressed',String(name==='scan'));
  if(name==='scan') locateImage();
}
function locateImage(){
  const myVersion=++positionVersion;
  const pic=$('scan');
  const position=()=>{
    if(myVersion!==positionVersion || !pic.naturalWidth) return;
    const area=$('folio'), sheet=$('sheet');
    const atStart=source && +source.page===page;
    $('marker').hidden=!atStart;
    const y = atStart ? +source.y / 597.3 : 0;
    $('marker').style.top=y*100+'%';
    area.scrollTop=atStart?Math.max(0,sheet.offsetTop+sheet.offsetHeight*y-area.clientHeight*.21):0;
    area.scrollLeft=Math.max(0,(sheet.offsetWidth-area.clientWidth)/2);
  };
  if(pic.complete && pic.naturalWidth)position();
  else pic.onload=position;
}
function turn(value){
  page=Math.min(380,Math.max(1,Math.round(+value||page)));
  $('page').value=page;
  $('prev-page').disabled=page===1;
  $('next-page').disabled=page===380;
  $('locate').textContent=source?'Locate '+label(source.id):'Title page';
  $('scan').alt='Berlin first edition, PDF page '+page+' of 380';
  $('pdf').href='Hegel-1821.pdf#page='+page;
  const plate=window.plates&&window.plates[page];
  $('scan-error').hidden=!!plate;
  $('sheet').hidden=!plate;
  if(plate){
    $('scan').src=plate;
    locateImage();
  }
}
function resize(d){
  zoom=Math.max(70,Math.min(250,d?zoom+d:100));
  $('sheet').style.width=(zoom*.96)+'%';
  $('fit').textContent=zoom+'%';
  $('out').disabled=zoom===70;
  $('in').disabled=zoom===250;
  locateImage();
}
function bilingual(title,txt,detail='',q=''){
  return '<details id="chinese"'+(zhOpen?' open':'')+'><summary>Chinese commentary · 中文原注</summary><div class="zh" lang="zh">'+(title?'<h2>'+safe(title)+'</h2>':'')+
    '<p>'+safe(txt)+'</p>'+(detail?'<p>'+safe(detail)+'</p>':'')+
    (q?'<div class="quote">'+safe(q)+'</div>':'')+'</div></details>';
}
function passage(r){
  const proofLinks=keys(r.proofs).map(k=>item(k,proofs.get(k).en,proofs.get(k).name,r.id)).join('');
  const noteLinks=r.notes.map(k=>item(k,notes.get(k).title,'PDF '+notes.get(k).first,r.id)).join('');
  const explanation={local:'The model reconstructs one inference in this passage. Its definitions and scope are open to challenge.',comparison:'A model tests a related inference or offers a counterexample. The connection to this text is an interpretation.',text:'The original crosswalk treats this passage through textual argument alone.'};
  return '<p class="micro">'+safe(label(r.id))+' &nbsp; / &nbsp; '+safe(topic.get(r.id))+'</p><h1>'+safe(r.title)+'</h1>'+
   '<p class="lead">'+safe(r.en)+'</p>'+
   '<div class="meta"><span class="badge '+r.kind+'">'+safe(D.kinds[r.kind])+'</span><span>Print p. '+safe(r.print)+'</span>'+
   '<button class="inline" data-page="'+r.page+'">PDF '+r.page+' ↗</button><a href="'+safe(r.web)+'" target="_blank" rel="noopener noreferrer">German online ↗</a></div>'+
   bilingual(r.zhtitle,r.reading,r.case,r.review)+
   (noteLinks?'<h2>Notes &amp; corrections</h2>'+noteLinks:'')+
   '<div class="gloss"><h2>'+(proofLinks?'Linked proofs':'Reading this passage')+'</h2><p class="pale">'+explanation[r.kind]+'</p>'+proofLinks+'</div>';
}
function proof(r){
  const first=+r.line-1, last=+r.end;
  const code=D.code[r.file].slice(first,last).join('\n');
  const rel=(caption,s)=>s?'<h3>'+caption+'</h3><p>'+sectionLinks(s)+'</p>':'';
  return '<p class="micro">'+r.id+' &nbsp; / &nbsp; '+safe(D.books[r.file])+'</p><h1>'+safe(r.name)+'</h1><p class="lead">'+safe(r.en)+'</p>'+
    '<div class="meta"><span class="badge">Lean 3.42.1</span><span>'+r.file+' · lines '+r.line+'–'+r.end+'</span></div>'+
    '<pre><code>'+safe(code)+'</code></pre><button class="inline" data-source="'+r.id+'">View full source</button> <a class="pale" href="'+r.file+'" target="_blank" rel="noopener">Open .lean file</a>'+
    '<h3>Axiom dependencies</h3><p class="pale">'+safe(r.axioms)+'</p>'+
    bilingual('',r.zh)+
    rel('Local reconstruction',r.reconstruction)+rel('Model comparisons',r.comparison)+
    rel('Directly uses',r.uses)+rel('Used directly by',r.used_by)+
    (!r.comparison&&!r.reconstruction?'<p class="pale gloss">This result has no direct passage entry in the main crosswalk. The facsimile remains at your previous reading position.</p>':'');
}
function note(r){
  return '<p class="micro">'+r.id+' &nbsp; / &nbsp; '+(r.id.startsWith('FN')?'Page note':'Printed erratum')+'</p>'+
    '<h1>'+safe(r.title)+'</h1><p class="lead">'+safe(r.en)+'</p>'+
    '<div class="meta"><span>Print p. '+safe(r.printed)+'</span>'+Array.from({length:+r.last-Number(r.first)+1},(_,i)=>'<button class="inline" data-page="'+(+r.first+i)+'">PDF '+(+r.first+i)+'</button>').join('')+
    (r.id.startsWith('ER')?'<button class="inline" data-page="380">Errata list · 380</button>':'')+'</div>'+
    bilingual(r.zhtitle,r.zh,r.loc)+'<h3>Related passage</h3>'+item(r.section,passages.get(r.section).title)+
    (r.id==='FN09'?'<p class="pale"><a target="_blank" rel="noreferrer" href="https://catalogue.museogalileo.it/indepth/VillaGioiello.html">D35 · Museo Galileo</a> · <a target="_blank" rel="noreferrer" href="https://galileo.library.rice.edu/chron/galileo.html">D36 · Rice University</a></p>':'');
}
function draw(){
  const parts=location.hash.slice(1).toUpperCase().replace(/^%C2%A7/,'').split('@');
  current=typeOf(parts[0])?parts[0]:'67';
  origin=typeOf(parts[1])?parts[1]:'';
  mode=typeOf(current);
  const r=maps[mode].get(current);
  const linked=mode==='p'?r.id:mode==='n'?r.section:
    (passages.has(origin)?origin:keys(r.reconstruction+' '+r.comparison)[0]);
  if (linked)lastPassage=linked;
  source=passages.get(lastPassage);
  $('contents').textContent=(mode==='p'?'Contents  /  '+label(current)+'  ·  '+topic.get(current):
    mode==='t'?'Proofs  /  '+r.id:'Notes  /  '+r.id)+'  ▾';
  const seq=sets[mode],back=adjacent(r,seq,-1),forward=adjacent(r,seq,1);
  const previous=origin||((mode!=='p')?lastPassage:'');
  const prior=previous?'<a class="back" href="#'+previous+'">← Back to '+label(previous)+'</a><br>':'';
  $('prev').disabled=!back;$('next').disabled=!forward;
  const jump=v=>{if(v)location.hash=route(v.id);};
  $('prev').onclick=()=>jump(back);$('next').onclick=()=>jump(forward);
  const trail='<div class="subnav"><div>'+(back?'← '+link(back.id):'')+'</div><button class="inline" id="browse">Browse '+(mode==='p'?'passages':mode==='t'?'proofs':'notes')+'</button><div>'+(forward?link(forward.id)+' →':'')+'</div></div>';
  const z=$('chinese');
  if(z)zhOpen=z.open;
  $('article').innerHTML=prior+({p:passage,t:proof,n:note}[mode])(r)+trail;
  $('browse').onclick=()=>catalog(mode);
  $('article').scrollTop=0;
  document.title=label(r.id)+' · '+title(r)+' | Philosophy of Right';
  showPanel('read');
  turn(mode==='n'?r.first:source.page);
}
const all = [...D.passages,...D.proofs,...D.notes];
const prepared = all.map(r=>[r,[r.id,r.title,r.name,r.en,r.zh,r.zhtitle,r.reading,r.case,r.review,r.file].filter(Boolean).join(' ').toLowerCase()]);
function results(){
  const kind=$('kind').value,q=$('q').value.trim().toLowerCase().replace(/^§\s*/,'');
  const toc=kind==='toc';
  const matches=prepared.filter(([r,hay])=>
    (kind==='all'||(toc?markers.has(r.id):kind===typeOf(r.id))) &&
    (!q||hay.includes(q)||(toc&&markers.get(r.id).toLowerCase().includes(q))));
  if(q)matches.sort(([a],[b])=>Number(b.id.toLowerCase()===q)-Number(a.id.toLowerCase()===q));
  $('view').innerHTML=matches.map(([r])=>item(r.id,toc?markers.get(r.id):title(r),
    toc?r.title:typeOf(r.id)==='p'?r.zhtitle:r.en)).join('')||'<p class="pale">No matches. Try a section number or a theorem name.</p>';
  $('view').scrollTop=0;
  $('total').textContent=matches.length+' '+(matches.length===1?'entry':'entries')+' · 20 preface passages · 360 sections · 231 proofs · 22 notes';
}
function catalog(kind){
  $('kind').value=kind;
  $('q').value='';
  results();
  $('catalog').showModal();
  $('q').focus();
}
function info(name,html){
  $('heading').textContent=name;
  $('info').innerHTML=html;
  $('preview').showModal();
  $('info').scrollTop=0;
}
function showSource(id){
  const r=proofs.get(id);
  const code=D.code[r.file].map((line,i)=>'<span'+(i+1>=+r.line && i+1<=+r.end?' class="hl"':'')+'><i>'+(i+1)+'</i>'+safe(line)+'</span>').join('');
  info(r.file+' · '+r.name,'<pre class="codeview">'+code+'</pre>');
  const block=$('info').querySelector('.codeview');
  block.scrollTop=Math.max(0,(+r.line-6)*parseFloat(getComputedStyle(block).lineHeight));
}
function help(){
  info('How to read this edition',
    '<p>Start with <a href="#67">§67</a>. The line in the margin points to the start of the selected passage. Many passages continue onto later pages. Use the PDF page controls to turn the original, or the arrows above the guide to change passages.</p>'+
    '<h3>What is on each side?</h3><p>The scan is the Berlin edition dated 1821. The English questions and Chinese reconstructions are editorial commentary. V1–V20 divide the preface for reference. The numbered sections follow Hegel.</p>'+
    '<h3>What passed?</h3><p>Lean 3.42.1 checked 231 named results in nine files. Each result concerns the definitions and assumptions in its source. A green check could never settle which interpretation of freedom to adopt.</p>'+
    '<ul><li><b>Local</b> · one inference reconstructed in 30 numbered sections</li><li><b>Comparison</b> · a related model in 216 sections and 5 preface passages</li><li><b>Text</b> · textual argument in 114 sections and 15 preface passages</li></ul>'+
    '<p>Try <a href="#T024">T024</a> for two shifts, <a href="#T135">T135</a> for majority rule, or <a href="#RY07">RY07</a> for a supplementary filing. Choose “View full source” for the hypotheses and definitions.</p>'+
    '<h3>Navigation</h3><p>Press / to search and use ← or → to step between entries. The browser Back button follows your reading path. On a small screen switch between the commentary and German original. The Chinese panel remains open as you move.</p>'+
    '<p><button class="inline" data-page="1">First title page</button> <button class="inline" data-page="380">Printed errata</button> <a href="Hegel-1821.pdf" target="_blank" rel="noopener">Open PDF</a></p>'+
    '<p class="pale">Everything needed for reading is local. Only links to external sources require a connection. See README.md for the checking commands and Sources.md for provenance.</p>');
}
$('kind').onchange=results;
$('q').oninput=results;
$('q').onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();e.stopPropagation();$('view').querySelector('a')?.click();}};
$('search').onclick=()=>catalog('all');
$('contents').onclick=()=>catalog(mode==='p'?'toc':mode);
$('allproofs').onclick=()=>catalog('t');
$('about').onclick=help;
$('prev-page').onclick=()=>turn(page-1);
$('next-page').onclick=()=>turn(page+1);
$('locate').onclick=()=>turn(source.page);
$('page').onchange=()=>turn($('page').value);
$('page').onkeydown=e=>{if(e.key==='Enter')$('page').blur();};
$('out').onclick=()=>resize(-15);
$('in').onclick=()=>resize(15);
$('fit').onclick=()=>resize(0);
$('to-read').onclick=()=>showPanel('read');
$('to-book').onclick=()=>showPanel('scan');
document.addEventListener('click',e=>{
  const t=e.target.closest('button,a');
  if(!t)return;
  const d=t.closest('dialog');
  if(d&&(t.hasAttribute('data-close')||t.matches('a[href^="#"]')||t.dataset.page))d.close();
  if(t.dataset.page){turn(+t.dataset.page);showPanel('scan');}
  if(t.dataset.source)showSource(t.dataset.source);
  if(t.matches('a[href^="#"]') && t.hash===location.hash)draw();
});
document.addEventListener('keydown',e=>{
  if(document.querySelector('dialog[open]') || e.target.matches('input,select,textarea') ||
    e.ctrlKey || e.altKey || e.metaKey || e.shiftKey) return;
  if(e.key==='/'){e.preventDefault();catalog('all');}
  if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
    e.preventDefault();
    const pdf=document.body.dataset.panel==='scan'&&matchMedia('(max-width:780px)').matches;
    $( (e.key==='ArrowLeft'?'prev':'next') + (pdf?'-page':'') ).click();
  }
});
window.addEventListener('hashchange',draw);
draw();
})();
