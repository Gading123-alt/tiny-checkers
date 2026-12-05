import json,os,sys
from urllib.request import Request,urlopen
U=os.environ.get("MAKEFUN_ENV_URL")or sys.exit()
def post(p,b):
 q=Request(U+p,json.dumps(b).encode(),{"content-type":"application/json"})
 return json.load(urlopen(q))
SU=[()]*32;SD=[()]*32;JU=[()]*32;JD=[()]*32;NM=[""]*32
for i in range(32):
 r,f=i//4,(i%4)*2+(i//4&1)
 NM[i]="abcdefgh"[f]+str(r+1)
 su,sd,ju,jd=[],[],[],[]
 for df,dr in((1,1),(-1,1),(1,-1),(-1,-1)):
  nf,nr=f+df,r+dr
  if 0<=nf<8 and 0<=nr<8:
   j=nr*4+nf//2
   (su if dr>0 else sd).append(j)
   lf,lr=f+2*df,r+2*dr
   if 0<=lf<8 and 0<=lr<8:(ju if dr>0 else jd).append((j,lr*4+lf//2))
 SU[i],SD[i],JU[i],JD[i]=tuple(su),tuple(sd),tuple(ju),tuple(jd)
AB=(0,2,4,7,11,16,22)
KV=260
TT={};N=[0];CP=[14000]
class Ab(Exception):pass
def bits(x):
 while x:
  l=x&-x;yield l.bit_length()-1;x^=l
def jd2(cur,occ,en,path,mids,king,fw,res):
 ext=0
 for mid,land in(JU[cur]+JD[cur] if king else(JU[cur] if fw else JD[cur])):
  if en>>mid&1 and not occ>>land&1:
   ext=1
   if not king and(land>=28 if fw else land<4):res.append((path+(land,),mids+(mid,)))
   else:jd2(land,occ&~(1<<mid),en&~(1<<mid),path+(land,),mids+(mid,),king,fw,res)
 if not ext and mids:res.append((path,mids))
def gen(B,sd):
 bm,bk,wm,wk=B
 men,kgs=(wm,wk)if sd else(bm,bk)
 occ=bm|bk|wm|wk
 en=(bm|bk)if sd else(wm|wk)
 caps=[]
 for s in bits(men):jd2(s,occ^(1<<s),en,(s,),(),0,1-sd,caps)
 for s in bits(kgs):jd2(s,occ^(1<<s),en,(s,),(),1,1-sd,caps)
 if caps:return caps
 mv=[]
 for bb,tb in((men,SD if sd else SU),(kgs,0)):
  for s in bits(bb):
   for t in(tb[s]if tb else SU[s]+SD[s]):
    if not occ>>t&1:mv.append(((s,t),()))
 return mv
def ap(B,sd,mv):
 L=list(B)
 path,mids=mv
 s,t=path[0],path[-1]
 for m in mids:
  x=~(1<<m);L=[y&x for y in L]
 mi=2*sd;bs,bt=1<<s,1<<t
 if L[mi]&bs:
  L[mi]&=~bs
  if(t>=28 if sd<1 else t<4):L[mi+1]|=bt
  else:L[mi]|=bt
 else:L[mi+1]=L[mi+1]&~bs|bt
 return tuple(L)
def ev(B,sd,ncp):
 bm,bk,wm,wk=B
 s=0
 for bb,sg,kg in((bm,1,0),(wm,-1,0),(bk,1,1),(wk,-1,1)):
  for i in bits(bb):
   r=i//4;cn=2<=r<=5 and 1<=i%4<=2
   if kg:s+=sg*(KV+(8 if cn else 0))
   else:
    q=r if sg>0 else 7-r
    s+=sg*(100+AB[q]+(7 if q<1 else 0)+(5 if cn else 0))
 mb,mw,cb,cw=bm.bit_count(),wm.bit_count(),bk.bit_count(),wk.bit_count()
 mat=(mb-mw)*100+(cb-cw)*KV
 s+=mat*(24-mb-mw-cb-cw)//96
 v=s if sd<1 else-s
 if(mat if sd<1 else-mat)<=-100:v+=ncp
 return v+4
def sr(B,sd,dep,a,b,ply,ncp):
 N[0]+=1
 if N[0]>CP[0]:raise Ab
 if ncp>=40:return 0
 key=(B,sd,ncp)
 e=TT.get(key)
 tm=None
 if e:
  ed,val,fl,tm=e
  if ed>=dep:
   if fl==0:return val
   if fl==1:a=max(a,val)
   else:b=min(b,val)
   if a>=b:return val
 mv=gen(B,sd)
 if not mv:return-100000+ply
 if dep<=0 and not mv[0][1]:return ev(B,sd,ncp)
 o=[]
 for m2 in mv:
  mids=m2[1]
  v=30000 if m2==tm else 10000 if mids else 0
  for m in mids:v+=300 if(B[1]>>m&1 or B[3]>>m&1)else 100
  o.append((v,m2))
 o.sort(reverse=True)
 a0=a;best=-10**9;bmv=None
 for _,m2 in o:
  cap=bool(m2[1])
  v=-sr(ap(B,sd,m2),1-sd,dep-1,-b,-a,ply+1,0 if cap else ncp+1)
  if v>best:best=v;bmv=m2
  if v>a:a=v
  if a>=b:break
 TT[key]=(dep,best,1 if best>=b else(0 if best>a0 else 2),bmv)
 return best
def mstr(mv):return"".join(NM[x]for x in mv[0])
def choose(pos,legal,pl):
 w=pos.split()
 bd=[0]*4
 for i,ch in enumerate(w[0]):
  if ch!=".":bd["bBwW".index(ch)]|=1<<i
 B=tuple(bd)
 sd=w[1]=="w"
 ncp=int(w[2])
 mv=gen(B,sd)
 if len(mv)==1:return mstr(mv[0])
 if len(TT)>200000:TT.clear()
 CP[0]=14000 if pl<120 else 9000 if pl<220 else 4000
 N[0]=0
 best=mv[0]
 for dep in range(2,15):
  try:
   a=-10**9;cb=None
   for m2 in mv:
    v=-sr(ap(B,sd,m2),1-sd,dep-1,-10**9,-a,1,0 if m2[1]else ncp+1)
    if v>a:a=v;cb=m2
   if cb:
    best=cb;mv.remove(cb);mv.insert(0,cb)
  except Ab:break
 s=mstr(best)
 return s if s in legal else legal[0]
while True:
 g=post("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  try:m=choose(g["position"],g["legal_moves"],g.get("plies",0))
  except Exception:m=g["legal_moves"][0]
  g=post("/move",{"game":g["game"],"move":m})