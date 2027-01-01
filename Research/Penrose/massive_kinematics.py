"""Exact (+---) massive kinematic certificates and relative orientation."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt

from .network_norm import permutation_sign
from .recoupling import SignedRoot
from .tetrahedral_geometry import determinant

SIGN = (1,-1,-1,-1)


def inner(p,q):
    return sum(s*Q(a)*Q(b) for s,a,b in zip(SIGN,p,q,strict=True))


def _future_mass_squared(p):
    square = inner(p,p)
    if p[0] <= 0 or square <= 0:
        raise ValueError("the massive kinematics requires a future timelike momentum")
    return square


def gram(momenta):
    momenta = tuple(momenta)
    return tuple(tuple(inner(p,q) for q in momenta) for p in momenta)


def inertia(entries):
    """Count positive, negative and zero eigenvalues by exact congruence."""
    matrix = tuple(tuple(map(Q,row)) for row in entries)
    n = len(matrix)
    if any(len(row)!=n for row in matrix) or any(matrix[i][j]!=matrix[j][i]
                                                  for i in range(n) for j in range(i)):
        raise ValueError("inertia requires a symmetric square matrix")
    positive = negative = 0
    while matrix:
        size = len(matrix)
        pivot = next((i for i in range(size) if matrix[i][i]), None)
        if pivot is None:
            pair = next(((i,j) for i in range(size) for j in range(i) if matrix[i][j]),None)
            if pair is None:
                return positive,negative,size
            i,j = pair
            # Replace e_i by e_i+e_j. Its quadratic value is 2 M_ij.
            matrix = tuple(tuple(matrix[r][c]+(matrix[j][c] if r==i else 0)
                                 +(matrix[r][j] if c==i else 0) for c in range(size))
                           for r in range(size))
            pivot = i
        value = matrix[pivot][pivot]
        positive += value>0
        negative += value<0
        rest = tuple(i for i in range(size) if i!=pivot)
        matrix = tuple(tuple(matrix[i][j]-matrix[i][pivot]*matrix[pivot][j]/value for j in rest)
                       for i in rest)
    return positive,negative,0


def future_gram(entries):
    matrix = tuple(tuple(map(Q,row)) for row in entries)
    positive,negative,_ = inertia(matrix)
    return positive<=1 and negative<=3 and all(value>0 for row in matrix for value in row)


def pair_invariant(c,m1,m2,total_mass):
    c,m1,m2,total_mass = map(Q,(c,m1,m2,total_mass))
    if min(c,m1,m2)<=0 or total_mass<m1+m2:
        raise ValueError("the pair requires positive masses and the future mass threshold")
    return c*c*(total_mass**2-m1**2-m2**2)/2


def pair_momentum_squared(c,m1,m2,total_mass):
    invariant = pair_invariant(c,m1,m2,total_mass)
    c,m1,m2,total_mass = map(Q,(c,m1,m2,total_mass))
    return (invariant**2-(m1*m2*c*c)**2)/(c*total_mass)**2


def rest_projection(p,q):
    m2 = _future_mass_squared(p)
    factor = inner(p,q)/m2
    return tuple(Q(other)-factor*Q(axis) for axis,other in zip(p,q,strict=True))


def pauli_lubanski(p, angular):
    """epsilon^0123=+1, lower P with (+---), angular has lower indices."""
    if len(angular)!=4 or any(len(row)!=4 for row in angular) or any(
        angular[i][j] != -angular[j][i] for i in range(4) for j in range(4)
    ):
        raise ValueError("the lower angular-momentum tensor must be skew")
    lower = tuple(sign*Q(value) for sign,value in zip(SIGN,p,strict=True))
    output = [Q(0)]*4
    for order in permutations(range(4)):
        a,b,c,d = order
        output[a] += Q(permutation_sign(order),2)*angular[b][c]*lower[d]
    return tuple(output)


def _noncollinear(p,q):
    mass2,other2 = _future_mass_squared(p),_future_mass_squared(q)
    numerator = inner(p,q)**2-mass2*other2
    if numerator<=0:
        raise ValueError("the rest-projected direction requires a noncollinear massive pair")
    return numerator


def relative_helicity(p,q,w,hbar=1):
    if hbar<=0 or inner(p,w)!=0:
        raise ValueError("helicity requires a positive action unit and W orthogonal to P")
    return SignedRoot.from_product(inner(w,q)/Q(hbar),1/_noncollinear(p,q))


def relative_angle_cosine(p,q,r):
    d,e = _noncollinear(p,q),_noncollinear(p,r)
    numerator = inner(p,q)*inner(p,r)-inner(p,p)*inner(q,r)
    return SignedRoot.from_product(numerator,1/(d*e))


@dataclass(frozen=True)
class ProjectionGeometry:
    status: str
    residual_squared: Q


def two_projections(length,first,second,cosine):
    length,first,second,cosine = map(Q,(length,first,second,cosine))
    if length<0 or abs(cosine)>1:
        raise ValueError("the spin length is nonnegative and cosine lies in [−1,1]")
    if abs(cosine)==1:
        residual = length**2-first**2
        return ProjectionGeometry("collinear" if second==cosine*first and residual>=0 else "forbidden",
                                  residual)
    residual = length**2-(first**2+second**2-2*first*second*cosine)/(1-cosine**2)
    return ProjectionGeometry("two_orientations" if residual>0 else
                              "planar" if not residual else "forbidden",residual)


def matrix_product(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col,strict=True)) for col in zip(*b)) for row in a)


def matrix_vector(matrix,vector):
    return tuple(sum(a*b for a,b in zip(row,vector,strict=True)) for row in matrix)


def _lorentz_inverse(matrix):
    return tuple(tuple(SIGN[i]*matrix[j][i]*SIGN[j] for j in range(4)) for i in range(4))


def standard_boost(p):
    """Rotation-free rest section in the rational-mass reference."""
    p = tuple(map(Q,p))
    m2 = _future_mass_squared(p)
    numerator,denominator = isqrt(m2.numerator),isqrt(m2.denominator)
    if (numerator**2,denominator**2)!=(m2.numerator,m2.denominator):
        raise ValueError("the exact matrix reference requires a rational rest mass")
    m = Q(numerator,denominator)
    tail = p[1:]
    return ((p[0]/m,*(x/m for x in tail)),
            *((x/m,*(int(i==j)+x*y/(m*(p[0]+m)) for j,y in enumerate(tail)))
              for i,x in enumerate(tail)))


def wigner_rotation(transform,p):
    identity = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    if (len(transform)!=4 or any(len(row)!=4 for row in transform)
            or matrix_product(_lorentz_inverse(transform),transform)!=identity
            or determinant(transform)!=1 or transform[0][0]<1):
        raise ValueError("the transformation must be proper and orthochronous Lorentz")
    target = matrix_vector(transform,p)
    return matrix_product(_lorentz_inverse(standard_boost(target)),
                          matrix_product(transform,standard_boost(p)))


def quarter_turn_wigner_d(n,row,column):
    """Exact symmetric-power d(π/2) entry in the positive top-column convention."""
    if type(n) is not int or n<0 or not 0<=row<=n or not 0<=column<=n:
        raise ValueError("magnetic indices must lie in the doubled-spin representation")
    value = sum((-1)**(column-j)*comb(n-column,row-j)*comb(column,j)
                for j in range(max(0,row-(n-column)),min(row,column)+1))
    return SignedRoot.from_product(value,Q(comb(n,column),2**n*comb(n,row)))
