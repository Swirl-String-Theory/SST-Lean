"""Zero-boundary 1→4 subdivision in the signed Ponzano–Regge convention."""

from .recoupling import wigner_six_j


def radial_term(label):
    # All four radial labels coincide because each radial face has a
    # zero-spin boundary edge. The combined planar sign is (-1)^(2n).
    kernel = wigner_six_j((0,0,0,label,label,label))
    return (label+1)**4*kernel.square**2


def zero_boundary_cutoff(limit):
    if type(limit) is not int or limit < 0:
        raise ValueError("the doubled-spin cutoff must be a natural number")
    return sum(radial_term(n) for n in range(limit+1))
