"""Symmetric spin-half transfer with exact weighted-coordinate adjoints.

The donor is split in the maximal channel. The receiver uses both CG
embeddings. An output coordinate for a non-unit embedding inherits its
constant squared scale in the Hilbert metric.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q

from .spin_tree import cg_columns, inner, input_basis


@dataclass(frozen=True)
class TransferBranch:
    source: tuple[int, int]
    target: tuple[int, int]
    columns: dict
    scale: Q

    def apply(self, vector):
        result = defaultdict(Q)
        for key, coefficient in vector.items():
            for index, value in self.columns[key].items():
                result[index] += coefficient*value
        return {key: value for key, value in result.items() if value}

    def adjoint(self, vector):
        return {key: value for key, col in self.columns.items()
                if (value := self.scale*inner(self.target, col, vector)
                    / inner(self.source, {key: 1}, {key: 1}))}

    def effect(self, vector):
        return self.adjoint(self.apply(vector))

    def weight(self, vector):
        result = self.apply(vector)
        return self.scale*inner(self.target, result, result)


def _receiver_coordinates(n, root):
    columns = tuple(cg_columns(n, 1, root))
    labels = (n, 1)
    scale = inner(labels, columns[0], columns[0])
    coordinates = defaultdict(list)
    for k, column in enumerate(columns):
        for key, coefficient in column.items():
            if coefficient:
                coordinates[key].append((k, inner(labels, column, {key: 1})
                                         / inner(labels, column, column)))
    return coordinates, scale


def transfer(m, n):
    """Return +1 and, for n>0, −1 on the prescribed outgoing carriers."""
    if type(m) is not int or type(n) is not int or m < 1 or n < 0:
        raise ValueError("the donor must have positive spin and the receiver nonnegative spin")
    donor = tuple(cg_columns(m-1, 1, m))
    source = (m, n)
    branches = {}
    for outcome in ((1, -1) if n else (1,)):
        root = n+outcome
        receiver, scale = _receiver_coordinates(n, root)
        columns = {}
        for i,j in input_basis(source):
            column = defaultdict(Q)
            for (h, probe), split in donor[i].items():
                for k, merged in receiver[j,probe]:
                    column[h,k] += split*merged
            columns[i,j] = {key: value for key, value in column.items() if value}
        branches[outcome] = TransferBranch(source, (m-1, root), columns, scale)
    return branches


def joint_weights(m, n, vector):
    """All four unconditional probabilities on the actual successive carriers."""
    if m < 2 or n < 1:
        raise ValueError("two transfers require M ≥ 2 and N ≥ 1")
    norm = inner((m,n), vector, vector)
    if not norm:
        raise ValueError("the state must have nonzero norm")
    result = {}
    for outcome, first in transfer(m,n).items():
        intermediate = first.apply(vector)
        second = transfer(*first.target)[1]
        plus = first.scale*second.weight(intermediate)/norm
        result[outcome, 1] = plus
        result[outcome, -1] = first.weight(vector)/norm - plus
    return result


def effect_eigenvalue(m, n, root):
    return Q(root*(root+2) - (m-n)*(m-n-2), 4*m*(n+1))


def slopes(m, n):
    if m < 2 or n < 1:
        raise ValueError("calibration requires M ≥ 2 and N ≥ 1")
    return (Q(m*(n+1), (m-1)*(n+2)), Q(m*(n+1), (m-1)*n))


def variance_estimates(m, n, joint):
    plus, minus = slopes(m,n)
    mu = joint[1, 1]+joint[1, -1]
    return ((joint[1, 1]-(1-plus)*mu)/plus-mu**2,
            mu*(1-mu)-joint[-1, 1]/minus)


def calibrated_conditionals(m, n, joint):
    plus, minus = slopes(m,n)
    mu = joint[1, 1]+joint[1, -1]
    return ((joint[1, 1]/mu-(1-plus))/plus if mu else None,
            joint[-1, 1]/((1-mu)*minus) if mu != 1 else None)
