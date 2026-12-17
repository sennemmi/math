"""Plot the 230-step witness. Run with Python 3 (standard library)."""
from pathlib import Path
import xml.etree.ElementTree as xml
row = Path(__file__).with_name("nonhalting.txt").read_text().strip().split("_")
trace = []
h = s = 0
ones = set()
for t in range(231):
    trace.append((h, s, sorted(ones)))
    if t == 230:
        break
    x = 3 * (h in ones)
    write, d, state = row[s][x:x+3]
    if write == '1': ones.add(h)
    elif write == '0': ones.discard(h)
    else: raise ValueError("unexpected early halt")
    h += 1 if d == 'R' else -1
    s = ord(state)-65
lo = min(h for h,s,_ in trace)-1
hi = max(h for h,s,_ in trace)+1
assert (h, s) == (-6, 1) and min(ones)>h
assert ''.join('1' if k in ones else '0' for k in range(h+1,max(ones)+1))=='01010101011101110101'
p = xml.Element('svg', xmlns='http://www.w3.org/2000/svg', width='880', height='1160', viewBox='0 0 880 1160')
xml.SubElement(p, 'title').text = 'BB(6) #126: blank tape to the renewal checkpoint, every step'
def rect(x,y,w,h,fill):
    xml.SubElement(p,'rect',x=str(x),y=str(y),width=str(w),height=str(h),fill=fill)
def label(x,y,txt,sz=13,c='#34495e',bold=False,anchor='start'):
    e=xml.SubElement(p,'text',x=str(x),y=str(y),fill=c)
    e.set("font-size",str(sz))
    e.set("font-family","DejaVu Sans, Arial, sans-serif")
    e.set("font-weight","bold" if bold else "normal")
    e.set("text-anchor",anchor)
    e.text=str(txt)
navy = '#102c45'; coral='#ff6348'; pale='#e3ecf0'; teal='#057669'
rect(0,0,880,1160,'#fafcfd')
label(60,42,'BUSY BEAVER   /   6 STATES, 2 SYMBOLS   /   HOLDOUT 126',13,teal,True)
label(60,82,'230 steps to the renewal checkpoint',31,navy,True)
label(60,112,'_'.join(row),16,navy)
X=lambda k:94+(k-lo)*470/(hi-lo+1)
dx=X(1)-X(0)
Y=lambda t:164+4*t
rect(X(lo),Y(0),470,4*len(trace),pale)
for k in range(lo,hi+1):
    if k%5==0 or k==-6:
        rect(X(k)+dx/2,Y(0),1,4*len(trace),'#b5c9d6')
        if k!=-5: label(X(k)+dx/2,Y(0)-9,k,12,teal if k==-6 else navy,k==-6,'middle')
for t,(h,s,ones) in enumerate(trace):
    if t%25==0 or t==230:
        label(84,Y(t)+5,t,12,teal if t==230 else navy,t==230,'end')
        rect(X(lo),Y(t),470,1,'#bdced9')
    for k in ones: rect(X(k),Y(t),dx,4,navy)
    rect(X(h)+1,Y(t),dx-2,4,coral)
label(60,152,'t',12,navy,True)
label(596,168,'READ DOWN',13,teal,True)
for k,(color,name) in enumerate([(pale,'Blank / 0'),(navy,'Written 1'),(coral,'Head (overlaid)')]):
    rect(596,192+26*k,17,12,color)
    label(622,203+26*k,name)
label(596,318,'t = 0',19,navy,True)
label(596,342,'Blank tape, state A, x = 0.')
label(596,403,'t = 230',19,teal,True)
for j,line in enumerate(['State B, x = -6, reading 0.','Everything left is blank.','To the right:','01010101011101110101','then blanks forever.']):
    label(596,427+21*j,line,14,navy,j==3)
label(596,608,'THE INVARIANT',13,teal,True)
for j,line in enumerate(['After renaming B to C,','the right half has the form','a⁴ d d z, with','a = 01, d = 0111, z = 0101…','and A(d z) = 3.','The renewal inequalities are','2 ≤ 3 + 1 and 3 < 6.']):
    label(596,635+21*j,line,14,navy,j in (2,6))
label(596,910,'PROOF SCOPE',13,teal,True)
for j,line in enumerate(['This picture verifies no','infinite claim by itself.','The Lean proof propagates','the checkpoint to arbitrarily','late nonhalting times.']):
    label(596,937+21*j,line,14,navy)
rect(94,Y(231)+2,470,2,teal)
label(60,1130,'Integer tape coordinates   /   Every row is a pre-step configuration   /   #126 of the 515 list',13,navy)
Path(__file__).with_name("prefix.svg").write_bytes(xml.tostring(p,encoding="utf-8",xml_declaration=True))
