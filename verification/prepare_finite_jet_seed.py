import numpy as np, hashlib, pathlib
p=pathlib.Path(__file__).parent
PINS={'inputs.npz':'b00224274744026baf7c77c0269a24f91e623108','rational-DPS48.npz':'4da1db440451524e82192d77f0eaf3348f9c8ec4'}
for n,h in PINS.items():
 b=(p/n).read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
point=np.load(p/'inputs.npz',allow_pickle=False)['DPS48'];k=np.load(p/'rational-DPS48.npz',allow_pickle=False)['kernel'];assert point.shape==(48,3,16) and k.shape==(151,2304)
def orbit_rows(p):
 for s in range(48):
  for leg in (1,2):
   d=np.zeros_like(p);d[s,0]=p[s,0];d[s,leg]=-p[s,leg];yield d.ravel()
 a,b,c=p.transpose(1,0,2).reshape(3,48,4,4);z=np.zeros_like(a)
 for g in range(3):
  for i in range(4):
   for j in range(4):
    e=np.zeros((4,4),dtype=np.int64);e[i,j]=1
    d=(e.T@a,z,-e@c) if g==0 else (-a@e.T,e.T@b,z) if g==1 else (z,-b@e.T,c@e)
    yield np.stack(d,axis=1).ravel()
piv={}
def insert(row):
 a=row.copy()%3
 while 1:
  nz=np.flatnonzero(a)
  if not len(nz):return False
  i=int(nz[0]);b=piv.get(i)
  if b is None:piv[i]=a*a[i]%3;return True
  a=(a-a[i]*b)%3
for row in orbit_rows(point):insert(row)
assert len(piv)==141
sel=[i for i,r in enumerate(k) if insert(r)];assert len(sel)==10 and len(piv)==151
print('selected',sel,flush=True)
np.concatenate([point.reshape(1,2304),k[sel]]).astype('<i4').tofile(p/'seed.bin')
