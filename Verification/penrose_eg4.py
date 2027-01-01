"""Independent exact controls for the P05 transfer and common directions."""

import unittest
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod

from Research.Penrose.coherent_directions import spin_dot_column, spin_dot_moments
from Research.Penrose.coherent_measure import coherent_moment, pair_error_bound
from Research.Penrose.exchange_insertion import exchange_column
from Research.Penrose.fixed_wiring import fixed_network_norm, fixed_theta, fusion_probability, theta_factorials
from Research.Penrose.network_norm import isolated, vertex
from Research.Penrose.spin_transfer import (
    calibrated_conditionals, effect_eigenvalue, joint_weights, slopes, transfer, variance_estimates,
)
from Research.Penrose.spin_tree import inner, input_basis, mixed_probability, tree_branches
from Verification.penrose_eg3 import graph_theta


def combine(*terms):
    result = defaultdict(Q)
    for scale, vector in terms:
        for key, coefficient in vector.items():
            result[key] += scale*coefficient
    return {key: value for key, value in result.items() if value}


def generator(labels, mode, vector):
    result = defaultdict(Q)
    for index, coefficient in vector.items():
        for axis, (label, h) in enumerate(zip(labels, index, strict=True)):
            if mode == "z":
                result[index] += Q(label-2*h, 2)*coefficient
            elif mode == "up" and h:
                result[index[:axis]+(h-1,)+index[axis+1:]] += h*coefficient
            elif mode == "down" and h < label:
                result[index[:axis]+(h+1,)+index[axis+1:]] += (label-h)*coefficient
    return {key: value for key, value in result.items() if value}


class FixedWiring(unittest.TestCase):
    def test_theta_and_normalization(self):
        checked = 0
        for labels in product(range(7), repeat=3):
            try:
                expected = theta_factorials(*labels)
            except ValueError:
                continue
            self.assertEqual(fixed_theta(*labels), expected, labels)
            checked += 1
        self.assertEqual(checked, 106)
        self.assertEqual(fixed_theta(2,3,3), Q(10,3))
        self.assertEqual(fixed_theta(4,4,4), Q(35,12))
        self.assertEqual(graph_theta(2,1,1).signed_value(), -6)
        self.assertEqual(fixed_theta(2,1,1), 3)
        self.assertEqual(vertex(1,1,2).norm(), 6)
        self.assertEqual(isolated(2).norm()/vertex(1,1,2).norm(), Q(1,2))
        for labels in ((0,1,1),(1,1,2),(2,2,2),(2,3,3)):
            self.assertEqual(fixed_network_norm(vertex(*labels)), fixed_theta(*labels))
        self.assertEqual(fixed_network_norm(isolated(2).disjoint(isolated(0))), 3)

    def test_signed_ratio_against_projectors(self):
        for a,b in ((1,1),(2,2),(2,3)):
            mixed = isolated(a).disjoint(isolated(b))
            for branch in tree_branches((a,b)):
                self.assertEqual(fusion_probability(mixed,0,2,branch.root), mixed_probability(branch))
        singlet = vertex(1,1,0)
        self.assertEqual([fusion_probability(singlet,3,4,r) for r in (0,2)], [1,0])
        triplet = vertex(1,1,2)
        self.assertEqual([fusion_probability(triplet,3,4,r) for r in (0,2)], [0,1])
        with self.assertRaises(ValueError):
            fusion_probability(singlet,3,4,3)
        with self.assertRaises(ValueError):
            fusion_probability(vertex(1,1,4),3,4,0)
        # Racah numerator for { (2,3,3); (7,6,6) }. All four triangle
        # factors are positive, while the two signed terms cancel.
        lower = (4,7,8,8)
        upper = (9,9,9)
        terms = [Q((-1)**k*factorial(k+1),
                   prod(factorial(k-l) for l in lower)*prod(factorial(u-k) for u in upper))
                 for k in range(max(lower), min(upper)+1)]
        self.assertEqual(terms, [15120, -15120])


class OrderedInstrument(unittest.TestCase):
    def test_actual_matrices_and_sequential_pullbacks(self):
        pairs = ((2,1),(2,2),(3,2),(2,3),(3,3),(4,2),(4,3))
        for m,n in pairs:
            branches = transfer(m,n)
            plus, minus = branches[1], branches[-1]
            a, b = slopes(m,n)
            for i,j in input_basis((m,n)):
                unit = {(i,j):1}
                e = plus.effect(unit)
                e2 = plus.effect(e)
                dot_column = spin_dot_column(m,n,i,j)
                self.assertEqual(e, combine((Q(n+2,2*(n+1)),unit), (Q(2,m*(n+1)),dot_column)))
                self.assertEqual(combine((1,e),(1,minus.effect(unit))), unit)
                for sign, branch in branches.items():
                    for mode in ("z", "up", "down"):
                        self.assertEqual(branch.apply(generator((m,n),mode,unit)),
                                         generator(branch.target,mode,branch.apply(unit)))
                    second = transfer(*branch.target)[1]
                    joint_column = branch.adjoint(second.effect(branch.apply(unit)))
                    formula = combine((a,e2),(1-a,e)) if sign == 1 else combine((b,e),(-b,e2))
                    self.assertEqual(joint_column, formula, (m,n,sign,i,j))
            for channel in tree_branches((m,n)):
                eigen = effect_eigenvalue(m,n,channel.root)
                self.assertTrue(0 <= eigen <= 1)
                for v in channel.columns:
                    self.assertEqual(plus.effect(v), combine((eigen,v)))
            state = {(0,0):1,(1,0):2,(1,1):-1}
            weighted = plus.effect(state)
            norm = inner((m,n), state, state)
            mu = inner((m,n), state, weighted)/norm
            variance = inner((m,n), weighted, weighted)/norm-mu**2
            self.assertEqual(variance_estimates(m,n,joint_weights(m,n,state)), (variance,variance))
            self.assertTrue(0 <= variance <= mu*(1-mu))
        self.assertEqual(set(transfer(1,0)), {1})
        self.assertEqual(transfer(1,0)[1].effect({(1,0):1}), {(1,0):1})
        self.assertEqual(transfer(1,1)[1].effect({(0,0):1}), {(0,0):1})
        half = transfer(1,1)[1]
        self.assertEqual(half.weight({(0,1):1,(1,0):-1}), 0)
        self.assertEqual(sum(half.weight({p:1}) for p in input_basis((1,1)))/4, Q(3,4))
        with self.assertRaises(ValueError):
            transfer(0,2)

    def test_sharp_mixed_and_endpoints(self):
        branches = {branch.root: branch for branch in tree_branches((2,2))}
        sharp = joint_weights(2,2,branches[2].columns[0])
        upper = joint_weights(2,2,branches[4].columns[0])
        lower = joint_weights(2,2,branches[0].columns[0])
        self.assertEqual(variance_estimates(2,2,sharp), (0,0))
        self.assertEqual((sharp[1,1], sharp[-1,1]/(sharp[-1,1]+sharp[-1,-1])), (0,1))
        self.assertEqual(calibrated_conditionals(2,2,sharp), (Q(1,3),Q(1,3)))
        mixed = {key: (sharp[key]+upper[key])/2 for key in sharp}
        self.assertEqual(variance_estimates(2,2,mixed), (Q(1,9),Q(1,9)))
        self.assertEqual(calibrated_conditionals(2,2,mixed), (Q(5,6),Q(1,3)))
        for endpoint, expected in ((lower,(None,0)), (upper,(1,None))):
            self.assertEqual(variance_estimates(2,2,endpoint), (0,0))
            self.assertEqual(calibrated_conditionals(2,2,endpoint), expected)
        for distribution in (sharp, upper, lower, mixed):
            self.assertEqual(sum(distribution.values()), 1)
            self.assertTrue(all(w >= 0 for w in distribution.values()))
        with self.assertRaises(ValueError):
            joint_weights(2,2,{})
        with self.assertRaises(ValueError):
            joint_weights(1,2,{(0,0):1})

    def test_latent_repeatability_control(self):
        mu, second = Q(1,2), Q(1,2)
        self.assertEqual(second/mu, 1)
        self.assertEqual((mu-second)/(1-mu), 0)
        # Independent resampling of the latent variable destroys the correlation.
        self.assertEqual(mu**2/mu, mu*(1-mu)/(1-mu))
        self.assertEqual(second-mu**2, Q(1,4))


class CoherentDirections(unittest.TestCase):
    def test_exchange_coefficient(self):
        for m,n in ((1,1),(2,2),(2,3),(3,4)):
            for i,j in input_basis((m,n)):
                dot = spin_dot_column(m,n,i,j)
                self.assertEqual(exchange_column(m,n,i,j), combine((-Q(2,m*n),dot)))
                self.assertEqual(exchange_column(m,n,i,j,reverse_right=True), combine((Q(2,m*n),dot)))

    def test_coherent_beta_230_cases(self):
        count = 0
        for n in range(1,21):
            j = Q(n,2)
            for h in range(n+1):
                m = j-h
                self.assertEqual(coherent_moment(n,h,h), (1,0))
                self.assertEqual(coherent_moment(n,h,h,(2,)), (m/(j+1),0))
                self.assertEqual(coherent_moment(n,h,h,(2,2)),
                                 ((2*m*m+j+1)/((j+1)*(2*j+3)),0))
                count += 1
        self.assertEqual(count, 230)
        for a,b in product(range(3),repeat=2):
            self.assertEqual(coherent_moment(0,0,0,(a,b)), (Q(1,3) if a==b else 0,0))

    def test_off_diagonal_coherent_moments(self):
        # Local Cartesian generators in the same weighted coordinates, written
        # as Gaussian rational pairs. This path does not use beta integrals.
        def entry(n, a, i, j):
            if a == 2:
                return (Q(n-2*j,2) if i==j else 0, 0)
            up = Q(j,2) if i==j-1 else 0
            down = Q(n-j,2) if i==j+1 else 0
            return (up+down,0) if a==0 else (0,down-up)

        def product_entry(n, a, b, i, j):
            real = imaginary = 0
            for k in range(n+1):
                x,y = entry(n,a,i,k)
                u,v = entry(n,b,k,j)
                real += x*u-y*v
                imaginary += x*v+y*u
            return real, imaginary

        for n in range(1,6):
            j = Q(n,2)
            for a,b,i,k in product(range(3),range(3),range(n+1),range(n+1)):
                self.assertEqual(coherent_moment(n,i,k,(a,)), tuple(x/(j+1) for x in entry(n,a,i,k)))
                x,y = product_entry(n,a,b,i,k)
                u,v = product_entry(n,b,a,i,k)
                identity = j+1 if a==b and i==k else 0
                denominator = (j+1)*(2*j+3)
                self.assertEqual(coherent_moment(n,i,k,(a,b)),
                                 ((x+u+identity)/denominator,(y+v)/denominator))


# The following exact small-spin checks use a six-point coherent POVM.
# Its first and second operator moments match the sphere at spin one-half.
I, X, Y, Z = range(4)


def pauli_action(word, bits):
    result = []
    phase = 0
    for a,h in zip(word,bits,strict=True):
        result.append(1-h if a in (X,Y) else h)
        phase += {I:0, X:0, Y:1+2*h, Z:2*h}[a]
    return tuple(result), phase%4


def pauli_expectation(word, state):
    parts = [0,0,0,0]
    for bits, coefficient in state.items():
        out, phase = pauli_action(word,bits)
        parts[phase] += state.get(out,0)*coefficient
    norm = sum(v*v for v in state.values())
    return Q(parts[0]-parts[2],norm), Q(parts[1]-parts[3],norm)


def pair_word(i, j, a):
    return tuple(a if k in (i,j) else I for k in range(3))


class JointWitness(unittest.TestCase):
    def test_product_povm_for_one_entangled_state(self):
        state = {(0,1,0):1, (1,0,0):-1}
        pairs = tuple(combinations(range(3),2))
        expected = [sum(pauli_expectation(pair_word(i,j,a),state)[0] for a in (X,Y,Z))
                    for i,j in pairs]
        self.assertEqual(expected, [-3,0,0])
        mass = loss = 0
        moments = [[0,0] for _ in pairs]
        outcomes = tuple(product((X,Y,Z),(-1,1)))
        best = None
        for choice in product(outcomes,repeat=3):
            probability = Q(0)
            for picked in product((False, True),repeat=3):
                word = tuple(a if use else I for (a,_),use in zip(choice,picked,strict=True))
                sign = prod(s for (_,s),use in zip(choice,picked,strict=True) if use)
                probability += sign*pauli_expectation(word,state)[0]/216
            self.assertGreaterEqual(probability, 0)
            mass += probability
            dots = [choice[i][1]*choice[j][1] if choice[i][0]==choice[j][0] else 0 for i,j in pairs]
            error = sum((z-t)**2 for z,t in zip(dots,expected,strict=True))
            best = error if best is None else min(best,error)
            loss += probability*error
            for rows,z in zip(moments,dots,strict=True):
                rows[0] += probability*z
                rows[1] += probability*z*z
        self.assertEqual(mass,1)
        self.assertEqual(moments, [[Q(t,9),Q(1,3)] for t in expected])
        self.assertLessEqual(best,loss)
        self.assertLessEqual(loss, sum(pair_error_bound(Q(1,2),Q(1,2),var) for var in (0,3,3)))
        # Locally allowed off-diagonals do not supply a shared Gram matrix.
        from Research.Penrose.direction_gram import direction_gram
        with self.assertRaises(ValueError):
            direction_gram(((1,-1,-1),(-1,1,-1),(-1,-1,1)))
        # Convert the independent ladder calculation of Var(C) to Var(T).
        for m,n in ((2,2),(4,7),(20,30)):
            _, normalized_variance = spin_dot_moments(m,n)
            calibration = Q((m+2)*(n+2),m*n)
            self.assertEqual(normalized_variance*calibration, calibration/3)
            self.assertGreater(normalized_variance*calibration, Q(1,3))

    def test_triple_sign_and_noncommuting_pair_order(self):
        def ordered(first, second, bits):
            result = defaultdict(int)
            for a,b in product((X,Y,Z),repeat=2):
                mid,p = pauli_action(pair_word(*second,b),bits)
                out,q = pauli_action(pair_word(*first,a),mid)
                phase = (p+q)%4
                result[out,phase%2] += 1 if phase<2 else -1
            return {key:value for key,value in result.items() if value}

        signs = ((X,Y,Z,1),(Y,Z,X,1),(Z,X,Y,1),(X,Z,Y,-1),(Z,Y,X,-1),(Y,X,Z,-1))
        for bits in product(range(2),repeat=3):
            observed = defaultdict(int)
            for operator, sign in ((ordered((0,1),(0,2),bits),1),(ordered((0,2),(0,1),bits),-1)):
                for key,value in operator.items():
                    observed[key] += sign*value
            expected = defaultdict(int)
            for a,b,c,sgn in signs:
                out,phase = pauli_action((a,b,c),bits)
                phase = (phase+1)%4
                expected[out,phase%2] += 2*sgn*(1 if phase<2 else -1)
            self.assertEqual({k:v for k,v in observed.items() if v},
                             {k:v for k,v in expected.items() if v})
        self.assertNotEqual(ordered((0,1),(0,2),(0,0,1)),ordered((0,2),(0,1),(0,0,1)))
        for axes, handedness in ((((X,1),(Y,1),(Z,1)),1),
                                 (((X,-1),(Y,1),(Z,1)),-1),
                                 (((X,1),(Y,1),(X,-1)),0)):
            value = sum(sign*prod(s if a==b else 0 for a,(b,s) in zip((u,v,w),axes,strict=True))
                        for u,v,w,sign in signs)
            self.assertEqual(value,handedness)
            if handedness:
                self.assertEqual([int(axes[i][0]==axes[j][0])*axes[i][1]*axes[j][1]
                                  for i,j in combinations(range(3),2)], [0,0,0])


if __name__ == "__main__":
    unittest.main()
