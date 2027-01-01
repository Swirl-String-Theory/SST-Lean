"""Exact local, Laurent, coloring and state-sum fixtures for EG2."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction
from itertools import product
import unittest

from Research.Penrose.cubic_states import CubicRotationGraph
from Research.Penrose.kauffman_bracket import (
    Crossing, DELTA, Laurent, ONE, matching_expansion, monomial, normalized_trace,
    smoothing_trace, tl_trace, two_strand_braid,
)
from Research.Penrose.matching_diagram import MatchingDiagram
from Research.Penrose.temperley_lieb import PlanarMatching as D
from Verification.penrose_eg1 import matrix_mul, pairings


def planar_basis(n):
    for pairs in pairings(range(2*n)):
        try:
            yield D(MatchingDiagram(n, n, pairs))
        except ValueError:
            continue


def j(i, k):
    return 0 if i == k else (1 if i == 0 else -1)


def binor_generator(n, i):
    states = tuple(product(range(2), repeat=n))
    return tuple(tuple(-j(a[i], a[i+1])*j(b[i], b[i+1]) * int(
        all(a[k] == b[k] for k in range(n) if k not in (i, i+1))) for b in states) for a in states)


def disk_rotation(basis, shift):
    diagram = basis.diagram
    n, m = diagram.inputs, diagram.outputs
    ports = tuple(range(n)) + tuple(reversed(range(n, n+m)))
    renamed = dict(zip(ports, ports[shift:] + ports[:shift], strict=True))
    return D(MatchingDiagram(n, m, tuple((renamed[a], renamed[b]) for a, b in diagram.pairs), diagram.loops))


def graph_from_neighbors(rotations):
    edges = {}
    result = []
    for i, neighbors in enumerate(rotations):
        local = []
        for k in neighbors:
            e = tuple(sorted((i, k)))
            local.append(edges.setdefault(e, len(edges)))
        result.append(tuple(local))
    return CubicRotationGraph(tuple(result))


def prism(n):
    return graph_from_neighbors(tuple(((k+1)%n, k+n, (k-1)%n) for k in range(n)) +
                                tuple((n+(k+1)%n, n+(k-1)%n, k) for k in range(n)))


THETA = CubicRotationGraph(((0, 1, 2), (0, 2, 1)))
TETRAHEDRON = graph_from_neighbors(((1, 3, 2), (2, 3, 0), (0, 3, 1), (0, 1, 2)))
BRIDGE = CubicRotationGraph(((0, 0, 1), (1, 2, 2)))
K33 = graph_from_neighbors(tuple(tuple(x-1 for x in v) for v in
                                 ((2,4,6), (3,5,1), (2,4,6), (1,3,5), (6,2,4), (1,3,5))))
PETERSEN = graph_from_neighbors(tuple(((k+1)%5, (k-1)%5, k+5) for k in range(5)) +
                                tuple((5+(k+2)%5, 5+(k-2)%5, k) for k in range(5)))


class LocalDiagrams(unittest.TestCase):
    def test_planar_matching_and_binor_relations(self):
        with self.assertRaises(ValueError):
            D(MatchingDiagram(2, 2, ((0, 3), (1, 2))))
        for n, catalan in enumerate((1, 1, 2, 5, 14)):
            basis = tuple(planar_basis(n))
            self.assertEqual(len(basis), catalan)
            for a, b, c in product(basis, repeat=3):
                self.assertEqual(a.then(b).then(c), a.then(b.then(c)))
            for i in range(n-1):
                u = D.generator(n, i)
                once = D(replace(u.diagram, loops=1))
                self.assertEqual(u.then(u), once)
                x = binor_generator(n, i)
                self.assertEqual(matrix_mul(x, x), tuple(tuple(-2*v for v in row) for row in x))
                for k in range(n-1):
                    v = D.generator(n, k)
                    y = binor_generator(n, k)
                    if abs(k-i) == 1:
                        self.assertEqual(u.then(v).then(u), u)
                        self.assertEqual(matrix_mul(matrix_mul(x, y), x), x)
                    elif abs(k-i) > 1:
                        self.assertEqual(u.then(v), v.then(u))
                        self.assertEqual(matrix_mul(x,y), matrix_mul(y,x))
            if n < 2:
                with self.assertRaises(ValueError):
                    D.generator(n, 0)
        i, cup, cap = D.identity(1), D.cup(), D.cap()
        self.assertEqual(cup.tensor(i).then(i.tensor(cap)), i)
        self.assertEqual(i.tensor(cup).then(cap.tensor(i)), i)
        self.assertEqual(cup.then(cap).trace_circles(), 1)

    def test_reidemeister_local_and_context(self):
        for sign in (-1, 1):
            self.assertEqual(matching_expansion(2, (Crossing(2,0,sign), Crossing(2,0,-sign))),
                             {D.identity(2): ONE})
        self.assertNotEqual(matching_expansion(2, (Crossing(2,0,1),)),
                            matching_expansion(2, (Crossing(2,0,-1),)))
        # Six allowable height orders of the three strands at the local move.
        patterns = ((1,1,1),(-1,-1,-1),(1,1,-1),(-1,1,1),(1,-1,-1),(-1,-1,1))
        for signs in patterns:
            a = tuple(Crossing(3, i, s) for i,s in zip((0,1,0), signs, strict=True))
            b = tuple(Crossing(3, i, s) for i,s in zip((1,0,1), reversed(signs), strict=True))
            left, right = matching_expansion(3,a), matching_expansion(3,b)
            self.assertEqual(left,right)
            for shift in range(6):
                self.assertEqual({disk_rotation(d,shift): c for d,c in left.items()},
                                 {disk_rotation(d,shift): c for d,c in right.items()})
            opening = D.identity(1).tensor(D.cup())
            closing = D.cap().tensor(D.identity(1))
            self.assertEqual(smoothing_trace(1,(opening,*a,closing)), smoothing_trace(1,(opening,*b,closing)))
        left_cup, right_cup = D.cup().tensor(D.identity(1)), D.identity(1).tensor(D.cup())
        left_cap, right_cap = D.cap().tensor(D.identity(1)), D.identity(1).tensor(D.cap())
        for sign in (-1,1):
            for cup, index, cap, direction in ((left_cup,1,left_cap,1),(right_cup,0,right_cap,1),
                                                (left_cup,1,right_cap,-1),(right_cup,0,left_cap,-1)):
                curl = (cup,Crossing(3,index,sign),cap)
                writhe = sign * direction
                self.assertEqual(matching_expansion(1,curl), {D.identity(1):monomial(3*writhe,-1)})
                self.assertEqual(normalized_trace(1,curl,writhe), ONE)
                self.assertEqual(tl_trace(1,curl).at_minus_one(), -2)

    def test_laurent_and_collapse(self):
        targets = {0:DELTA, 1:ONE, 2:Laurent(((-2,-1),(-10,-1))),
                   3:Laurent(((-4,1),(-12,1),(-16,-1)))}
        self.assertEqual(smoothing_trace(0, ()), ONE)
        with self.assertRaises(ValueError):
            smoothing_trace(0, (), usual=True)
        for k in range(-3,4):
            diagram = two_strand_braid(k)
            full = tl_trace(2,diagram)
            self.assertEqual(full, smoothing_trace(2,diagram))
            self.assertEqual(full, DELTA * smoothing_trace(2,diagram,usual=True))
            target = targets[abs(k)] if k >= 0 else targets[abs(k)].mirror()
            self.assertEqual(normalized_trace(2,diagram,k), target)
            self.assertEqual(full.at_minus_one(), -2 if k % 2 else 4)
        self.assertNotEqual(targets[3], targets[1])
        self.assertNotEqual(targets[2], targets[0])
        self.assertNotEqual(targets[3], targets[3].mirror())
        for signs in product((-1,1), repeat=3):
            word = (Crossing(3,0,signs[0]),Crossing(3,1,signs[1]),Crossing(3,0,signs[2]))
            positive = (Crossing(3,0,1),Crossing(3,1,1),Crossing(3,0,1))
            self.assertEqual(tl_trace(3,word).at_minus_one(),tl_trace(3,positive).at_minus_one())


class CubicStates(unittest.TestCase):
    def test_binor_six_ports(self):
        def left(bits):
            a,b,c,d,e,f = bits
            return j(a,f)*j(b,c)*j(d,e)

        def right(bits):
            a,b,c,d,e,f = bits
            return -j(a,d)*j(b,e)*j(c,f)

        for bits in product(range(2), repeat=6):
            sym = 0
            for swaps in product((False,True),repeat=3):
                order = tuple(2*i + (t ^ sw) for i,sw in enumerate(swaps) for t in (0,1))
                sym += left(tuple(bits[i] for i in order))
            self.assertEqual(sym, 4*(left(bits)-right(bits)))

        # D_a = i σ_a J, in Gaussian-integer coordinates. Dividing each of
        # the three legs by √2 and multiplying the vertex by i/√2 gives i ε.
        re = (((0,0),(0,0)), ((-1,0),(0,-1)), ((0,0),(0,0)))
        im = (((-1,0),(0,1)), ((0,0),(0,0)), ((0,1),(1,0)))

        def paired_entry(label, row, column):
            return (re[label][row][column], im[label][row][column])

        def multiply(a, b):
            return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

        for a, b in product(range(3), repeat=2):
            real = imaginary = 0
            for i, j_, k, l in product(range(2), repeat=4):
                sign = j(i, k) * j(j_, l)
                term_real, term_imaginary = multiply(paired_entry(a, i, j_), paired_entry(b, k, l))
                real += sign * term_real
                imaginary += sign * term_imaginary
            self.assertEqual((real, imaginary), (2 if a == b else 0, 0))

        for a,b,c in product(range(3),repeat=3):
            value = [0,0]
            for bits in product(range(2),repeat=6):
                term = (left(bits)-right(bits), 0)
                for k, label in enumerate((a,b,c)):
                    i,l = bits[2*k:2*k+2]
                    term = multiply(term, paired_entry(label, i, l))
                value[0] += term[0]
                value[1] += term[1]
            epsilon = 0 if len({a,b,c}) != 3 else (1 if (b-a)%3 == 1 else -1)
            self.assertEqual(value,[4*epsilon,0])

    def test_coloring_and_both_state_sums(self):
        for graph, expected in ((THETA,6),(TETRAHEDRON,6),(prism(3),6),(prism(4),24),(BRIDGE,0)):
            self.assertTrue(graph.spherical(),graph.euler_data())
            self.assertEqual(graph.coloring_count(), expected)
            self.assertEqual(graph.epsilon_value(), expected)
            self.assertEqual(graph.epsilon_contributions()[-1], 0)
            coeff = graph.edge_polynomial()
            self.assertEqual(sum(c*3**p for p,c in coeff.items()),expected)
            self.assertEqual(sum(c*(-2)**p for p,c in coeff.items()),(-4)**(len(graph.rotations)//2)*expected)
            self.assertEqual(graph.directed_values(),(expected,expected))
            self.assertTrue(all(c%2 == len(graph.rotations)//2%2 for _,c in graph.directed_terms()))
        self.assertEqual(THETA.edge_polynomial(), {3:1,2:-3,1:2})
        self.assertEqual(tuple(THETA.directed_terms()),((1,3),(-1,1),(-1,1),(1,3)))
        self.assertIsNone(BRIDGE.cancellation_ratio(3))
        self.assertIsNone(BRIDGE.cancellation_ratio(-2))
        self.assertEqual(THETA.cancellation_ratio(3), 11)
        self.assertEqual(THETA.cancellation_ratio(-2), Fraction(7, 6))
        disconnected = CubicRotationGraph(THETA.rotations + ((3,4,5),(3,5,4)))
        self.assertEqual(disconnected.euler_data(),((2,3,3),(2,3,3)))
        self.assertEqual(disconnected.directed_values(),(36,36))
        empty = CubicRotationGraph(())
        self.assertEqual((empty.coloring_count(), empty.epsilon_value(), empty.edge_polynomial()),(1,1,{0:1}))
        circle = CubicRotationGraph((), circles=1)
        self.assertEqual((circle.coloring_count(), circle.epsilon_value(), circle.edge_polynomial()),(3,3,{1:1}))
        self.assertEqual(circle.directed_values(),(3,3))

    def test_nonplanar_controls(self):
        self.assertFalse(K33.spherical())
        self.assertEqual(K33.coloring_count(), 12)
        self.assertEqual((K33.epsilon_contributions()[1],K33.epsilon_contributions()[-1]),(6,6))
        self.assertEqual(K33.epsilon_value(),0)
        self.assertEqual(PETERSEN.coloring_count(),0)
        self.assertEqual(PETERSEN.epsilon_value(),0)


if __name__ == '__main__':
    unittest.main()
