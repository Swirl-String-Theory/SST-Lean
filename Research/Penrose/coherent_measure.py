"""Exact beta and Fourier calculations for the coherent-state POVM."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial


def beta(a, b):
    """Integral of x^a (1−x)^b on [0,1] for nonnegative integers."""
    return Q(factorial(a)*factorial(b), factorial(a+b+1))


def coherent_moment(n, row, column, axes=()):
    """Return real and imaginary parts in the symmetric monomial basis.

    The label is doubled spin. Components 0,1,2 are x,y,z. The output
    coordinate convention and its Hilbert metric are the same as spin_tree.
    """
    if not (0 <= row <= n and 0 <= column <= n and all(a in (0,1,2) for a in axes)):
        raise ValueError("invalid spin coordinate or direction component")
    harmonics = {0: 1}
    for axis in (a for a in axes if a != 2):
        updated = defaultdict(int)
        for harmonic, coefficient in harmonics.items():
            updated[harmonic+1] += (-1 if axis == 1 else 1)*coefficient
            updated[harmonic-1] += coefficient
        harmonics = updated
    angular = harmonics.get(column-row, 0)
    if not angular:
        return (Q(0), Q(0))
    z = axes.count(2)
    transverse = len(axes)-z
    a = n+(transverse-row-column)//2
    b = (transverse+row+column)//2
    integral = sum((-1)**(z-i)*2**i*comb(z,i)*beta(a+i,b) for i in range(z+1))
    value = (n+1)*comb(n,row)*angular*integral
    return ((value,Q(0)), (Q(0),value), (-value,Q(0)), (Q(0),-value))[axes.count(1)%4]


def local_moment_error(j):
    """The conservative bound for Q_ab−A_a A_b, for positive spin j."""
    j = Q(j)
    if j <= 0:
        raise ValueError("the operational bound requires positive spin")
    alpha = 2*j*j/((j+1)*(2*j+3))
    return 1-alpha+1/(2*j+3)+1/(2*j)


def pair_error_bound(j, k, variance):
    j, k = Q(j), Q(k)
    if variance < 0:
        raise ValueError("a variance cannot be negative")
    local_error = local_moment_error(j)+local_moment_error(k)
    return variance + 9*local_error + 18*(1-j*k/((j+1)*(k+1)))
