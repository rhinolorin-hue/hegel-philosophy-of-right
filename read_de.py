"""Index body and author remarks in local snapshots of grundlinien.de.
Needs Python 3 and lxml. Input folder contains 1.gz ... 360.gz,
vorrede.gz and page/2.gz ... page/20.gz with compressed UTF-8 HTML.
The private reading copy is not redistributed. Base URLs and hashes
of the extracted paragraphs only go in the public concordance.
"""
from pathlib import Path as P
import re,gzip,hashlib,csv,json,sys,os
from lxml import html
def href(key):
 return 'https://grundlinien.de/'+(key if not key.startswith('V') else 'vorrede' if key=='V1' else 'page/'+key[1:])+'/'
def read(f,key):
 buf=gzip.open(f).read()
 doc=html.fromstring(buf.decode('utf8'))
 if not key.startswith('V'):
  assert re.search('§\\s*'+key+'(?![0-9])',doc.findtext('.//title')),(key,doc.findtext('.//title'))
 main=doc.xpath('//*[contains(@class,"entry-content")]')[0]
 types={'T':[],'R':[],'N':[]}
 pages=[]
 for e in main:
  if not isinstance(e.tag,str) or e.tag not in ('p','blockquote'):continue
  meta=e.get('class','')
  if 'wp-block-paragraph' not in meta and e.tag!='blockquote':continue
  if re.fullmatch(r'\[\d+\. Absatz\]',e.text_content().strip()):continue
  kind='R' if e.tag=='blockquote' else 'N' if 'small-font' in meta else 'T'
  for x in e.xpath('.//span[@class="gl-tip-body"] | .//sup[@data-fn] | .//sup[@class="fn"]'):x.drop_tree()
  for x in e.xpath('.//span[@class="ed-s"]'):
   pages.append(x.text_content().strip('| '));x.drop_tree()
  for x in e.xpath('.//p | .//br'):x.tail=' '+(x.tail or '')
  val=' '.join(e.text_content().split())
  if val:types[kind].append(val)
 return dict(key=key,link=href(key),title=doc.findtext('.//title'),marks=pages,**types)
def fingerprint(row):
 def digest(a):return hashlib.sha256('\n'.join(a).encode()).hexdigest() if a else ''
 return [row['key'],row['link'],','.join(row['marks']),*sum(([len(row[k]),digest(row[k])] for k in ['T','R','N']),[])]
def index(b):
 rows=[]
 for key in ['V'+str(i) for i in range(1,21)]+list(map(str,range(1,361))):
  f=b/(href(key)[len('https://grundlinien.de/'):-1]+'.gz')
  if f.is_file():
   try:rows.append(read(f,key))
   except Exception as e:print('CHECK',key,e)
 return rows
def write(rows,f):
 with f.open('w',encoding='utf-8-sig',newline='')as fp:
  w=csv.writer(fp);w.writerow(['key','link','page_marks_in_text','T_blocks','T_sha256','R_blocks','R_sha256','N_blocks','N_sha256'])
  for row in rows:w.writerow(fingerprint(row))
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('web',type=P,help='directory of local HTML snapshots')
 ap.add_argument('out',type=P,help='new output CSV')
 args=ap.parse_args()
 if args.out.exists():ap.error('Choose a new file for the extracted fingerprints.')
 rows=index(args.web)
 if len(rows)!=380:ap.error('Expected 380 local entries.')
 write(rows,args.out)
 print(len(rows),'records')
