# Numerical study of the Gauss map of a Hopf link: C = unit circle in xy-plane about 0, D = unit circle in xz-plane about (1,0,0).
# Output used in the review: J sign regions, int|J|/4pi per region, sheet multiplicities. Resolution-limited evidence, not a proof.
import numpy as np
tp=2*np.pi
def pos(s,t):
    th=tp*s; ph=tp*t
    C=np.stack([np.cos(th),np.sin(th),0*th],-1)
    D=np.stack([1+np.cos(ph),0*ph,np.sin(ph)],-1)
    return C,D
def tang(s,t):
    th=tp*s; ph=tp*t
    Cp=tp*np.stack([-np.sin(th),np.cos(th),0*th],-1)
    Dp=tp*np.stack([-np.sin(ph),0*ph,np.cos(ph)],-1)
    return Cp,Dp
def g(s,t):
    C,D=pos(s,t); d=D-C; return d/np.linalg.norm(d,axis=-1,keepdims=True)
def J(s,t):
    C,D=pos(s,t); Cp,Dp=tang(s,t); d=D-C; n=np.linalg.norm(d,axis=-1,keepdims=True)
    rd=lambda w:(w/n)-(np.sum(d*w,-1,keepdims=True)/n**3)*d
    gg=d/n
    return np.sum(gg*np.cross(rd(-Cp),rd(Dp)),-1)
N=1200
s=(np.arange(N)+.5)/N; S,T=np.meshgrid(s,s,indexing='ij')
Jv=J(S,T)
print('min dist',np.min(np.linalg.norm(pos(S,T)[1]-pos(S,T)[0],axis=-1)))
print('int J /4pi',Jv.mean()/(4*np.pi))
P=Jv>0
print('int_P |J|/4pi',(Jv*P).mean()/(4*np.pi),' int_N |J|/4pi',(-Jv*(~P)).mean()/(4*np.pi),' frac P',P.mean())
# multiplicities via triangulation
M=500
a=np.arange(M+1)/M
S2,T2=np.meshgrid(a,a,indexing='ij')
G=g(S2,T2)
def tri(i0,j0,i1,j1,i2,j2):
    return G[i0:i0+M,j0:j0+M].reshape(-1,3),G[i1:i1+M,j1:j1+M].reshape(-1,3),G[i2:i2+M,j2:j2+M].reshape(-1,3)
tris=[tri(0,0,1,0,1,1),tri(0,0,1,1,0,1)]
A=np.concatenate([t[0] for t in tris]);B=np.concatenate([t[1] for t in tris]);Cc=np.concatenate([t[2] for t in tris])
orient=np.sign(np.einsum('ij,ij->i',A,np.cross(B,Cc)))
ctr=A+B+Cc
rng=np.random.default_rng(1)
Y=rng.normal(size=(300,3)); Y/=np.linalg.norm(Y,axis=1,keepdims=True)
signed=[];unsigned=[]
for y in Y:
    d1=np.einsum('ij,j->i',np.cross(A,B),y)*orient>0
    d2=np.einsum('ij,j->i',np.cross(B,Cc),y)*orient>0
    d3=np.einsum('ij,j->i',np.cross(Cc,A),y)*orient>0
    ins=d1&d2&d3&(ctr@y>0)
    signed.append(int(orient[ins].sum())); unsigned.append(int(ins.sum()))
print('signed counts',np.unique(signed,return_counts=True))
print('unsigned counts',np.unique(unsigned,return_counts=True))
