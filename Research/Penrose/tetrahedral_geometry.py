"""Exact metric checks and separate floating-point tetrahedral diagnostics."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations
from math import acos, cos, pi, prod, sqrt

from .direction_gram import gram_factor
from .network_norm import permutation_sign
from .recoupling import six_j_admissible, wigner_six_j

# { a b c ; d e f }, with four triples on the four faces.
SIX_J_EDGES = ((0,1),(1,2),(0,2),(2,3),(0,3),(1,3))


def determinant(matrix):
    return sum(permutation_sign(perm)*prod(matrix[i][j] for i,j in enumerate(perm))
               for perm in permutations(range(len(matrix))))


@dataclass(frozen=True)
class Tetrahedron:
    lengths: tuple[Q, ...]

    def __post_init__(self):
        lengths = tuple(map(Q,self.lengths))
        if len(lengths) != 6 or min(lengths) <= 0:
            raise ValueError("the six tetrahedral lengths must be positive")
        object.__setattr__(self,"lengths",lengths)

    @classmethod
    def from_spins(cls, labels):
        if not six_j_admissible(labels):
            raise ValueError("the quantum triangle or parity condition failed")
        return cls(tuple(Q(n+1,2) for n in labels))

    def squared_distances(self):
        lengths = dict(zip(SIX_J_EDGES,self.lengths,strict=True))
        return tuple(tuple(lengths.get(tuple(sorted((i,j))),Q(0))**2 for j in range(4))
                     for i in range(4))

    def gram(self):
        d = self.squared_distances()
        return tuple(tuple((d[0][i]+d[0][j]-d[i][j])/2 for j in range(1,4))
                     for i in range(1,4))

    def volume_squared(self):
        return determinant(self.gram())/36

    def cayley_menger(self):
        return determinant(((0,1,1,1,1),
                            *((1,*row) for row in self.squared_distances())))

    def classical_status(self):
        try:
            factor = gram_factor(self.gram())
        except ValueError:
            return "classical_forbidden"
        return "euclidean" if len(factor)==3 else "degenerate"

    def exterior_angles(self):
        if self.classical_status() != "euclidean":
            raise ValueError("the dihedral phase requires a nondegenerate Euclidean tetrahedron")
        b = self.gram()
        det = determinant(b)
        # The gradients of barycentric coordinates are dual to the three
        # edge vectors from vertex 0. Face i is the face opposite vertex i.
        def minor(i,j):
            return tuple(tuple(b[k][l] for l in range(3) if l!=j) for k in range(3) if k!=i)

        inverse = tuple(tuple(Q((-1)**(i+j))*determinant(minor(j,i))/det for j in range(3))
                        for i in range(3))
        negative_rows = tuple(-sum(row) for row in inverse)
        gradients = ((-sum(negative_rows),*negative_rows),
                     *((negative_rows[i],*row) for i,row in enumerate(inverse)))
        angles = []
        for i,j in SIX_J_EDGES:
            a,c = (k for k in range(4) if k not in (i,j))
            cosine = float(gradients[a][c])/sqrt(float(gradients[a][a]*gradients[c][c]))
            if not -1 < cosine < 1:
                raise ValueError("floating-point precision is insufficient for this dihedral angle")
            angles.append(acos(cosine))
        return tuple(angles)


def ponzano_regge_diagnostic(labels):
    geometry = Tetrahedron.from_spins(labels)
    angles = geometry.exterior_angles()
    volume = sqrt(float(geometry.volume_squared()))
    reference = wigner_six_j(labels)
    exact_as_float = reference.sign*sqrt(float(reference.square))
    phase = sum(float(l)*angle for l,angle in zip(geometry.lengths,angles,strict=True))+pi/4
    factor = sqrt(12*pi*volume)
    return exact_as_float, cos(phase)/factor, abs(factor*exact_as_float-cos(phase))
