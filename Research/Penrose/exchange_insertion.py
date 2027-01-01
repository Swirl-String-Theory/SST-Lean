"""Paired-spinor realization of the label-two Fig. I insertion."""

from collections import defaultdict
from fractions import Fraction as Q


def _slot(label, h, basis):
    # B00 J raises, (B01+B10) J is minus the diagonal Pauli generator,
    # and B11 J is minus the lowering generator. Divide by the slot count.
    if basis == 0:
        return (h-1, Q(h,label)) if h else (h, Q(0))
    if basis == 1:
        return (h, Q(2*h-label,label))
    return (h+1, -Q(label-h,label)) if h < label else (h, Q(0))


def exchange_column(m, n, i, j, *, reverse_right=False):
    if min(m,n) <= 0:
        raise ValueError("a label-two insertion requires two positive spins")
    # Inverse of g(B,C)=-tr(BJ CJ) in basis B00,B01+B10,B11.
    inverse = ((0,2,Q(1)), (1,1,Q(-1,2)), (2,0,Q(1)))
    result = defaultdict(Q)
    for a,b,metric in inverse:
        h, left = _slot(m,i,a)
        k, right = _slot(n,j,b)
        result[h,k] += (-1 if reverse_right else 1)*metric*left*right
    return {key: value for key, value in result.items() if value}
