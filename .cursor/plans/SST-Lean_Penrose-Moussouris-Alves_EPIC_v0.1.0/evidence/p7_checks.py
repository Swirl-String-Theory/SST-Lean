import sympy as s
x,y,z,t,q=s.symbols('x y z t q', real=True)
X=s.Matrix([x,y,z])
def grad(f): return s.Matrix([s.diff(f,a) for a in X])
def div(v): return sum(s.diff(v[i],X[i]) for i in range(3))
def curl(v): return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),s.diff(v[0],z)-s.diff(v[2],x),s.diff(v[1],x)-s.diff(v[0],y)])
def simp(f): return s.factor(s.cancel(f))
def ss(v): return v.applyfunc(simp)
r2=X.dot(X); D=1+x*x+y*y+(t-z)**2; den=r2-t*t+1+2*s.I*t
a=(r2-t*t-1+2*s.I*z)/den; b=2*(x-s.I*y)/den
F=ss(grad(a).cross(grad(b)))
print('Bateman residual',ss(F-s.I*(s.diff(a,t)*grad(b)-s.diff(b,t)*grad(a))),flush=True)
print('null',simp(F.dot(F)),flush=True)
print('div F',simp(div(F)),flush=True)
print('Maxwell residual',ss(curl(F)-s.I*F.diff(t)),flush=True)
rho=16*D**2/((r2-t*t+1)**2+4*t*t)**3
print('rho residual',simp(F.dot(F.conjugate())/2-rho),flush=True)
# At origin and exact sample; all fields directly from Bateman formula
for point in [{x:0,y:0,z:0,t:0},{x:1,y:2,z:3,t:1},{x:1,y:0,z:0,t:0}]:
    f=F.subs(point).applyfunc(s.simplify)
    e=f.applyfunc(s.re); B=f.applyfunc(s.im)
    v=ss(e.cross(B)/((e.dot(e)+B.dot(B))/2))
    print('sample',point,'F',f.T,'rho',s.simplify(f.dot(f.conjugate())/2),'v',v.T,flush=True)
v=s.Matrix([2*(y+x*(t-z))/D,2*(-x+y*(t-z))/D,(x*x+y*y-1-(t-z)**2)/D])
print('v RS residual',ss(s.I*F.cross(F.conjugate())/F.dot(F.conjugate())-v),flush=True)
print('speed',simp(v.dot(v)),flush=True)
print('Euler dust acceleration',ss(v.diff(t)+v.jacobian(X)*v),flush=True)
print('continuity',simp(s.diff(rho,t)+div(rho*v)),flush=True)
print('div v',simp(div(v)),flush=True)
w=ss(curl(v)); print('vorticity',w.T,'helicity density',simp(v.dot(w)),flush=True)
V=v.subs({t:q,z:0}); B=ss(V[:2,:]/(1-V[2])); Y=s.Matrix([x,y])
print('beta',B.T,'beta Burgers',ss(B.diff(q)+B.jacobian(Y)*B),flush=True)
print('div planar',simp(s.diff(V[0],x)+s.diff(V[1],y)),flush=True)
p=-2/(1+x*x+y*y); V0=V[:2,:].subs(q,0)
print('steady Euler residual',ss(V0.jacobian(Y)*V0+s.Matrix([s.diff(p,a) for a in Y])),flush=True)
# Published eq 38 inconsistent: at x=1/2 y=0 tau=0 predicts v_y=4/3 vs -1/2
bad=s.Matrix([2*(y+q*x)/(x*x+y*y-1-q*q), 2*(-x+q*y)/(x*x+y*y-1-q*q)])
print('eq38 sample',bad.subs({x:s.Rational(1,2),y:0,q:0}).T,B.subs({x:s.Rational(1,2),y:0,q:0}).T,flush=True)
# Eq40 curl integrability for arbitrary tau (may actually exact radial + swirl term)
G=ss((1-V[2])*V[:2,:].diff(q)); print('pressure gradient curl',simp(s.diff(G[1],x)-s.diff(G[0],y)),flush=True)
# SST unit scales
import math
c=299792458.; U=1.09384563e6; L=1.40897017e-15; rf=7e-7
print('SST scale U/c',U/c,'Gamma',2*math.pi*L*U,'t0',L/U,'omega',U/L,'head U2',U*U,'p0',rf*U*U,'Hscale',U*U*L*L)
