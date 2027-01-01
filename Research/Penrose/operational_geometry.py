"""Independent finite checks for clocks, rods, conformal data and ray reduction."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import cos, cosh, sin, sinh


@dataclass(frozen=True)
class RadarReading:
    length: Q
    duration: Q

    @classmethod
    def from_clock(cls, calibration, duration):
        c, duration = Q(calibration), Q(duration)
        if min(c,duration) <= 0:
            raise ValueError("the clock interval and calibration speed must be positive")
        return cls(c*duration/2,duration)

    def speed(self):
        return 2*self.length/self.duration


@dataclass(frozen=True)
class IndependentReading:
    rod_length: Q
    clock_duration: Q

    @classmethod
    def from_patch(cls, lapse, spatial_scale, distance, propagation):
        lapse, spatial_scale, distance, propagation = map(Q,(lapse,spatial_scale,distance,propagation))
        if min(lapse,spatial_scale,distance,propagation) <= 0:
            raise ValueError("the static homogeneous patch requires positive inputs")
        return cls(spatial_scale*distance,2*lapse*distance/propagation)

    def speed(self):
        return 2*self.rod_length/self.clock_duration


def coordinate_light_speed(c,lapse,spatial_scale):
    c, lapse, spatial_scale = map(Q,(c,lapse,spatial_scale))
    if min(c,lapse,spatial_scale) <= 0:
        raise ValueError("the scalar null speed needs positive metric scales")
    return c*lapse/spatial_scale


def conformal_curvature(slope):
    """Ricci, e^(2 k x) times scalar, and e^(−2 k x) times Weyl."""
    slope = Q(slope)
    eta = (-1,1,1,1)
    d = (0,slope,0,0)
    def flat(a,b):
        return eta[a] if a==b else 0

    def christoffel(a,b,c):
        return int(a==c)*d[b]+int(a==b)*d[c]-flat(b,c)*eta[a]*d[a]

    def riemann(a,b,c,e):
        return sum(christoffel(a,c,k)*christoffel(k,e,b)
                   - christoffel(a,e,k)*christoffel(k,c,b) for k in range(4))

    ricci = tuple(tuple(sum(riemann(i,a,i,b) for i in range(4)) for b in range(4)) for a in range(4))
    scalar = sum(eta[i]*ricci[i][i] for i in range(4))
    weyl = tuple(flat(a,a)*riemann(a,b,c,e)
                 - Q(1,2)*(flat(a,c)*ricci[b][e]-flat(a,e)*ricci[b][c]
                            - flat(b,c)*ricci[a][e]+flat(b,e)*ricci[a][c])
                 + Q(1,6)*scalar*(flat(a,c)*flat(b,e)-flat(a,e)*flat(b,c))
                 for a,b,c,e in product(range(4),repeat=4))
    return ricci, scalar, weyl


def jacobi_axis(parameter, curvature):
    """Position/velocity transfer on one axis for the three test curvatures."""
    t = parameter
    if curvature==0:
        return ((1,t),(0,1))
    if curvature==1:
        return ((cos(t),sin(t)),(-sin(t),cos(t)))
    if curvature==-1:
        return ((cosh(t),sinh(t)),(sinh(t),cosh(t)))
    raise ValueError("the analytic reference covers curvature −1, 0 and 1")


def null_ray_slice(point, covector):
    """Local time-zero representative of a nonzero flat null covector."""
    p = tuple(map(Q,covector))
    x = tuple(map(Q,point))
    if len(p)!=4 or len(x)!=4 or not p[0] or p[0]**2!=sum(value**2 for value in p[1:]):
        raise ValueError("the slice requires a nonzero null covector in four dimensions")
    flow = (-p[0],*p[1:])
    duration = -x[0]/flow[0]
    return tuple(value+duration*direction for value,direction in zip(x,flow,strict=True))


def twistor_inner(x,y):
    """Exact h(x,y) with each complex coordinate represented by (real, imag)."""
    if len(x)!=4 or len(y)!=4:
        raise ValueError("the twistor carrier has four complex coordinates")
    real = imaginary = Q(0)
    for (a,b),(c,d),sign in zip(x,y,(1,1,-1,-1),strict=True):
        a,b,c,d = map(Q,(a,b,c,d))
        real += sign*(a*c+b*d)
        imaginary += sign*(a*d-b*c)
    return real,imaginary


def latent_moments(distribution):
    population = tuple((Q(mass),Q(q)) for mass,q in distribution)
    if sum(mass for mass,_ in population)!=1 or any(mass<0 or not 0<=q<=1 for mass,q in population):
        raise ValueError("latent data requires normalized weights and probabilities in [0,1]")
    first = sum(mass*q for mass,q in population)
    second = sum(mass*q*q for mass,q in population)
    return first, second, second-first**2
