"""Independent scalar and Cartesian native-connection quadratures. No target fitting."""
import argparse, json, math
from pathlib import Path

def coeff(k):
    return (1-k*k)/2, 3*(1-4*k*k+k**4)/8

def remainder_constant(k,beta):
    # Taylor remainder of normalized f, uniform for real |b| <= beta < 1.
    d=1+k*k; P=2*(1+d*beta); lower=1-beta
    return sum(math.prod(i+.5 for i in range(6-j))*P**(6-2*j)*d**j /
               (math.factorial(6-2*j)*math.factorial(j)*lower**(2*(6-j)+1))
               for j in range(4))

def dot(a,b): return math.fsum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def geometry(p,q,b,t):
    cp,sp,c,s=math.cos(p*t),math.sin(p*t),math.cos(q*t),math.sin(q*t)
    r=1+b*c
    vel=(-p*r*sp-q*b*s*cp,p*r*cp-q*b*s*sp,q*b*c)
    normal=(c*cp,c*sp,s)
    nd=(-q*s*cp-p*c*sp,-q*s*sp+p*c*cp,q*c)
    speed=math.sqrt(dot(vel,vel))
    return dot(cross(vel,normal),nd)/speed, dot(cross(vel,normal),nd)

def evaluate(p,q,b,N):
    k=q/p
    a=math.fsum(1/math.sqrt((1+b*math.cos(2*math.pi*q*j/N))**2+(k*b)**2) for j in range(N))/N
    cart=[]; triples=[]
    for j in range(N):
        x,y=geometry(p,q,b,2*math.pi*j/N);cart.append(x);triples.append(abs(y+p*q))
    return -q*a,math.fsum(cart)/N,max(triples)

def run():
    rows=[]; beta=.156
    for p,q in [(1,1),(2,3),(3,2),(2,5),(5,2),(7,2),(9,2)]:
        for b in [0,.001,.02,.05,.15,.152,.154,.156,.35,.7]:
            v,c,tr=evaluate(p,q,b,2048);v2,c2,tr2=evaluate(p,q,b,4096);vn,_,_=evaluate(p,q,-b,2048)
            a2,a4=coeff(q/p); approximation=-q*(1+a2*b*b+a4*b**4)
            rem=abs(v2-approximation); bound=q*remainder_constant(q/p,max(beta,b))*b**6
            rows.append(dict(p=p,q=q,b=b,native_twist=v2,cartesian_twist=c2,scalar_cartesian_error=abs(v2-c2),max_triple_error=max(tr,tr2),refinement_error=abs(v2-v),evenness_error=abs(v-vn),order2=-q*(1+a2*b*b),order4=approximation,remainder_abs=rem,analytic_bound=bound,bound_slack=bound-rem))
    checks={
      'scalar_cartesian':max(r['scalar_cartesian_error'] for r in rows)<1e-11,
      'triple_identity':max(r['max_triple_error'] for r in rows)<1e-10,
      'quadrature_refinement':max(r['refinement_error'] for r in rows)<1e-10,
      'evenness':max(r['evenness_error'] for r in rows)<1e-11,
      'thin_limit_exact_b0':all(abs(r['native_twist']+r['q'])<1e-13 for r in rows if r['b']==0),
      'remainder_bound_diagnostic':all(r['remainder_abs']<=r['analytic_bound']+1e-12 for r in rows),
    }
    # Independent algebra and finite-difference regression are not kernel proofs.
    return {'status':'PASS' if all(checks.values()) else 'FAIL','scope':'CPU binary64 scalar/Cartesian quadrature; no GPU, no Lean replay, no empirical closure','N':[2048,4096],'checks':checks,'cases':len(rows),'rows':rows}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path);args=p.parse_args();d=run();s=json.dumps(d,indent=2)+'\n';print(json.dumps({k:v for k,v in d.items() if k!='rows'},indent=2));
    if args.out: args.out.write_text(s)
    raise SystemExit(d['status']!='PASS')
