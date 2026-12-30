"""Render the complete facsimile for local browsers without a PDF viewer.
Optional only. Dependencies for this conversion: PyMuPDF and Pillow.
"""
from pathlib import Path
from base64 import b64encode
import io, hashlib, fitz
from PIL import Image
root=Path(__file__).resolve().parent
pdf=root/'Hegel-1821.pdf'
if hashlib.sha256(pdf.read_bytes()).hexdigest()!='510332256dc68dd5dfc134d43ceddde4362b8bf5518432edb8888c2e770725ef':
    raise ValueError('Check the 1821 PDF before rebuilding the plates.')
doc=fitz.open(pdf)
if len(doc)!=380:
    raise ValueError('The page sequence has changed.')
for a,b in [(1,190),(191,380)]:
    out=root/('Pages-%03d-%03d.js'%(a,b))
    with out.open('w',encoding='ascii',newline='\n') as f:
        f.write('/* Hegel, Berlin, 1821. Page images from Hegel-1821.pdf. */\n')
        f.write('window.plates = window.plates || [null];\n')
        for i in range(a,b+1):
            pix=doc[i-1].get_pixmap(dpi=215,colorspace=fitz.csGRAY)
            im=Image.frombytes('L',(pix.width,pix.height),pix.samples)
            data=io.BytesIO()
            im.point(lambda v: 255 if v>161 else 0,mode='1').save(data,format='PNG',optimize=True)
            f.write("window.plates[%d]='data:image/png;base64,%s';\n"%(i,b64encode(data.getvalue()).decode('ascii')))
    print(out.name,out.stat().st_size,flush=True)
