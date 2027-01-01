"""Exact multiplicative and normalized brackets on typed tangle layers."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, replace
from itertools import product

from .temperley_lieb import PlanarMatching


@dataclass(frozen=True)
class Laurent:
    terms: tuple[tuple[int, int], ...] = ()

    def __post_init__(self):
        terms = defaultdict(int)
        for exponent, coefficient in self.terms:
            terms[exponent] += coefficient
        object.__setattr__(self, "terms", tuple(sorted((i, c) for i, c in terms.items() if c)))

    def __add__(self, other: Laurent) -> Laurent:
        return Laurent(self.terms + other.terms)

    def __mul__(self, other: Laurent) -> Laurent:
        return Laurent(tuple((i + j, a * b) for i, a in self.terms for j, b in other.terms))

    def __pow__(self, n: int) -> Laurent:
        if n < 0:
            raise ValueError("a Laurent polynomial is not assumed to be a unit")
        result, base = ONE, self
        while n:
            if n % 2:
                result = result * base
            base, n = base * base, n // 2
        return result

    def mirror(self) -> Laurent:
        return Laurent(tuple((-i, c) for i, c in self.terms))

    def at_minus_one(self) -> int:
        return sum(-c if i % 2 else c for i, c in self.terms)


def monomial(exponent: int, coefficient: int = 1) -> Laurent:
    return Laurent(((exponent, coefficient),))


ZERO = Laurent()
ONE = monomial(0)
DELTA = Laurent(((-2, -1), (2, -1)))


@dataclass(frozen=True)
class Crossing:
    width: int
    index: int
    sign: int

    def __post_init__(self):
        if self.sign not in (-1, 1) or not 0 <= self.index < self.width - 1:
            raise ValueError("a signed crossing requires adjacent strands")

    def smooth(self, turnback: bool) -> PlanarMatching:
        if turnback:
            return PlanarMatching.generator(self.width, self.index)
        return PlanarMatching.identity(self.width)


Layer = Crossing | PlanarMatching


def _widths(layer: Layer) -> tuple[int, int]:
    return (layer.width, layer.width) if isinstance(layer, Crossing) else (layer.diagram.inputs, layer.diagram.outputs)


def _check_boundaries(width: int, layers: tuple[Layer, ...]) -> int:
    if width < 0:
        raise ValueError("a boundary width is a natural number")
    for layer in layers:
        inputs, outputs = _widths(layer)
        if inputs != width:
            raise ValueError("incompatible tangle layers")
        width = outputs
    return width


def matching_expansion(width: int, layers: tuple[Layer, ...]) -> dict[PlanarMatching, Laurent]:
    """Multiply one crossing or planar layer at a time in the matching basis."""
    _check_boundaries(width, layers)
    expansion = {PlanarMatching.identity(width): ONE}
    for layer in layers:
        choices = [(layer, ONE)]
        if isinstance(layer, Crossing):
            choices = [(layer.smooth(turn), monomial(-layer.sign if turn else layer.sign)) for turn in (False, True)]
        updated = defaultdict(Laurent)
        for current, coefficient in expansion.items():
            for basis, weight in choices:
                joined = current.then(basis).diagram
                loopless = PlanarMatching(replace(joined, loops=0))
                updated[loopless] = updated[loopless] + coefficient * weight * DELTA ** joined.loops
        expansion = {d: w for d, w in updated.items() if w.terms}
    return expansion


def tl_trace(width: int, layers: tuple[Layer, ...]) -> Laurent:
    if _check_boundaries(width, layers) != width:
        raise ValueError("trace closure requires equal boundary widths")
    return sum((c * DELTA ** basis.trace_circles() for basis, c in matching_expansion(width, layers).items()), ZERO)


def _smoothing_pairings(layer: Layer, turn: bool) -> tuple[tuple[tuple[int, int], ...], int]:
    """Independent local wiring for the simultaneous state enumerator."""
    if not isinstance(layer, Crossing):
        return layer.diagram.pairs, layer.diagram.loops
    n, i = layer.width, layer.index
    if not turn:
        return tuple((j, n + j) for j in range(n)), 0
    pairs = tuple((j, n + j) for j in range(n) if j not in (i, i + 1))
    return (*pairs, (i, i + 1), (n + i, n + i + 1)), 0


def _state_circles(width: int, layers: tuple[Layer, ...], state: tuple[bool, ...]) -> tuple[int, int]:
    # Each interface gets its own vertex for every port. This does not stack
    # matching diagrams or simplify loops before computing the global components.
    parent = {}

    def representative(p):
        while parent[p] != p:
            p = parent[p]
        return p

    def join(a, b):
        parent.setdefault(a, a)
        parent.setdefault(b, b)
        parent[representative(a)] = representative(b)

    choices = iter(state)
    external_loops = exponent = 0
    for i, layer in enumerate(layers):
        inputs, _ = _widths(layer)
        turn = False
        if isinstance(layer, Crossing):
            turn = next(choices)
            exponent += -layer.sign if turn else layer.sign
        pairs, old_loops = _smoothing_pairings(layer, turn)
        external_loops += old_loops

        def place(p):
            return (i, p) if p < inputs else (i + 1, p - inputs)

        for a, b in pairs:
            join(place(a), place(b))
    for i in range(width):
        join((0, i), (len(layers), i))
    return exponent, external_loops + len({representative(p) for p in parent})


def smoothing_trace(width: int, layers: tuple[Layer, ...], *, usual: bool = False) -> Laurent:
    if _check_boundaries(width, layers) != width:
        raise ValueError("trace closure requires equal boundary widths")
    count = sum(isinstance(layer, Crossing) for layer in layers)
    result = ZERO
    for state in product((False, True), repeat=count):
        exponent, loops = _state_circles(width, layers, state)
        if usual and not loops:
            raise ValueError("the usual bracket requires a nonempty link")
        result += monomial(exponent) * DELTA ** (loops - int(usual))
    return result


def normalized_trace(width: int, layers: tuple[Layer, ...], writhe: int) -> Laurent:
    # Writhe belongs to the oriented diagram. At a bend a crossing's oriented
    # sign need not be the same as its vertical braid convention.
    return monomial(-3 * writhe, -1 if writhe % 2 else 1) * smoothing_trace(width, layers, usual=True)


def two_strand_braid(power: int) -> tuple[Crossing, ...]:
    return (Crossing(2, 0, 1 if power >= 0 else -1),) * abs(power)
