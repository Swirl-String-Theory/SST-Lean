"""Independent exact reference controls for P07-S02 through P07-S10."""

import unittest

import sympy as sp

from Research.Penrose.knotted_fields import (
    RADIUS_SQUARED, SPACE, advective, curl, divergence, gradient, hopf_field, hopf_pair,
    initial_magnetic_potential, null_dust, reduce_scalar, reduce_vector, t, x, y, z,
)


class ExactChecks(unittest.TestCase):
    def equal_exact(self, actual, expected):
        if isinstance(actual, sp.MatrixBase):
            self.assertEqual(reduce_vector(actual - expected), sp.zeros(*actual.shape))
        else:
            self.assertEqual(reduce_scalar(actual - expected), 0)

    def euler_potential_residuals(self, velocity, head, kappa):
        self.equal_exact(divergence(velocity), 0)
        self.equal_exact(velocity.diff(t) + advective(velocity) + gradient(head), sp.zeros(3, 1))
        electric = -kappa * (velocity.diff(t) + gradient(head))
        magnetic = kappa * curl(velocity)
        self.equal_exact(electric, kappa * advective(velocity))
        self.equal_exact(divergence(magnetic), 0)
        self.equal_exact(curl(electric) + magnetic.diff(t), sp.zeros(3, 1))
        return divergence(electric), curl(magnetic) - electric.diff(t)

    def test_potential_map_vacuum_failures_are_independent(self):
        kappa, omega, height, wave_number = sp.symbols("kappa omega U k", positive=True)
        rotation = sp.ImmutableMatrix([-omega * y, omega * x, 0])
        gauss, ampere = self.euler_potential_residuals(rotation, omega**2 * (x**2 + y**2) / 2, kappa)
        self.equal_exact(gauss, -2 * kappa * omega**2)
        self.equal_exact(ampere, sp.zeros(3, 1))
        shear = sp.ImmutableMatrix([height * sp.sin(wave_number * y), 0, 0])
        gauss, ampere = self.euler_potential_residuals(shear, sp.S.Zero, kappa)
        self.equal_exact(gauss, 0)
        self.equal_exact(ampere, sp.Matrix([kappa * height * wave_number**2 * sp.sin(wave_number * y), 0, 0]))
        self.equal_exact(ampere[0].subs(y, sp.pi / (2 * wave_number)), kappa * height * wave_number**2)
        gauss, ampere = self.euler_potential_residuals(sp.zeros(3, 1), sp.S.Zero, kappa)
        self.equal_exact(gauss, 0)
        self.equal_exact(ampere, sp.zeros(3, 1))

    def test_lamb_pressure_and_local_helicity_flux(self):
        omega = sp.symbols("omega", positive=True)
        # A steady screw: nonzero helicity together with nonzero centripetal acceleration.
        velocity = sp.Matrix([-omega * y, omega * x, 1 + x**2 + y**2])
        head = omega**2 * (x**2 + y**2) / 2
        vorticity = curl(velocity)
        self.equal_exact(advective(velocity), vorticity.cross(velocity) + gradient(velocity.dot(velocity) / 2))
        pressure_source = -sum(velocity[i].diff(SPACE[j]) * velocity[j].diff(SPACE[i])
                               for i in range(3) for j in range(3))
        self.equal_exact(divergence(gradient(head)), pressure_source)
        helicity = velocity.dot(vorticity)
        flux = helicity * velocity + (head - velocity.dot(velocity) / 2) * vorticity
        self.equal_exact(helicity, 2 * omega)
        self.equal_exact(helicity.diff(t) + divergence(flux), 0)

    def test_gauge_boundary_clebsch_and_orientation_controls(self):
        potential = sp.Matrix([0, x, 0])
        magnetic = curl(potential)
        for gauge, flux in ((z, 1), (z * (1 - z), 0), (-z, -1)):
            shifted = potential + gradient(gauge)
            difference = shifted.dot(magnetic) - potential.dot(magnetic)
            self.equal_exact(curl(shifted), magnetic)
            self.equal_exact(difference, divergence(gauge * magnetic))
            self.equal_exact(sp.integrate(difference, (z, 0, 1), (y, 0, 1), (x, 0, 1)), flux)
        clebsch = x * gradient(y) + gradient(z)
        self.equal_exact(clebsch.dot(curl(clebsch)), divergence(z * gradient(x).cross(gradient(y))))
        velocity = initial_magnetic_potential()
        a = sp.symbols("a", real=True)
        helicity = velocity.dot(curl(velocity))
        self.equal_exact((a * velocity).dot(curl(a * velocity)), a**2 * helicity)
        reflection = sp.diag(-1, 1, 1)
        reflected = reflection * velocity.subs(x, -x)
        self.equal_exact(reflected.dot(curl(reflected)), -helicity.subs(x, -x))

    def test_bateman_maxwell_null_and_density(self):
        alpha, beta = hopf_pair()
        field = hopf_field()
        relation = sp.I * (alpha.diff(t) * gradient(beta) - beta.diff(t) * gradient(alpha))
        self.equal_exact(field, relation)
        self.equal_exact(field.dot(field), 0)
        self.equal_exact(divergence(field), 0)
        self.equal_exact(curl(field), sp.I * field.diff(t))
        density, _ = null_dust()
        self.equal_exact(field.dot(field.conjugate()) / 2, density)
        self.equal_exact(field.subs({x: 0, y: 0, z: 0, t: 0}), sp.Matrix([-4, 4 * sp.I, 0]))
        self.equal_exact(field.subs({x: 1, y: 2, z: 3, t: 1}),
                         sp.Matrix([(31 + 17 * sp.I) / 2500, 0, (-17 + 31 * sp.I) / 2500]))

    def test_null_complex_gradient_pair_needs_bateman_relation(self):
        field = gradient(x + sp.I * y).cross(gradient((1 + t) * z))
        self.equal_exact(field.dot(field), 0)
        self.equal_exact(divergence(field), 0)
        self.equal_exact(curl(field) - sp.I * field.diff(t), sp.Matrix([1, sp.I, 0]))

    def test_bateman_power_map_and_multiplier(self):
        alpha, beta = hopf_pair()
        factor = 6 * alpha * beta**2
        field = hopf_field()
        self.equal_exact(gradient(alpha**2).cross(gradient(beta**3)), factor * field)
        origin = {x: 0, y: 0, z: 0, t: 0}
        self.equal_exact(factor.subs(origin), 0)
        # Complex multiplication gives the same real cross product up to |factor|².
        a, b = sp.symbols("a b", real=True)
        electric = sp.Matrix(sp.symbols("e0:3", real=True))
        magnetic = sp.Matrix(sp.symbols("b0:3", real=True))
        rescaled_e, rescaled_b = a * electric - b * magnetic, b * electric + a * magnetic
        self.equal_exact(rescaled_e.cross(rescaled_b), (a**2 + b**2) * electric.cross(magnetic))
        self.equal_exact(rescaled_e.dot(rescaled_e) + rescaled_b.dot(rescaled_b),
                         (a**2 + b**2) * (electric.dot(electric) + magnetic.dot(magnetic)))

    def test_oriented_unit_hopf_pullback_and_regular_fibres(self):
        alpha, beta = (v.subs(t, 0) for v in hopf_pair())
        self.equal_exact(alpha * sp.conjugate(alpha) + beta * sp.conjugate(beta), 1)
        product = reduce_scalar(sp.conjugate(alpha) * beta)
        h = reduce_vector(sp.Matrix([2 * sp.re(product), 2 * sp.im(product),
                                    alpha * sp.conjugate(alpha) - beta * sp.conjugate(beta)]))
        self.equal_exact(h.dot(h), 1)
        self.equal_exact(h.subs({x: 0, y: 0}), sp.Matrix([0, 0, 1]))
        self.equal_exact(h.subs({x: sp.cos(t), y: sp.sin(t), z: 0}).applyfunc(sp.trigsimp),
                         sp.Matrix([0, 0, -1]))
        connection = reduce_vector((sp.conjugate(alpha) * gradient(alpha)
                                    + sp.conjugate(beta) * gradient(beta)).applyfunc(sp.im) / (2 * sp.pi))
        pullback = sum((h[i] * gradient(h[(i + 1) % 3]).cross(gradient(h[(i + 2) % 3]))
                        for i in range(3)), sp.zeros(3, 1)) / (4 * sp.pi)
        self.equal_exact(curl(connection), pullback)
        self.equal_exact(connection.dot(curl(connection)), 4 / (sp.pi**2 * (1 + RADIUS_SQUARED)**3))
        radius = sp.symbols("r", positive=True)
        self.equal_exact(sp.integrate(16 * radius**2 / (sp.pi * (1 + radius**2)**3), (radius, 0, sp.oo)), 1)

    def test_finite_initial_vorticity_and_integrals(self):
        potential = initial_magnetic_potential()
        magnetic = curl(potential)
        d = 1 + RADIUS_SQUARED
        self.equal_exact(magnetic, 4 * potential / d)
        self.equal_exact(divergence(potential), 2 * y / d**2)
        self.equal_exact(divergence(potential).subs({x: 0, y: 1, z: 0}), sp.Rational(1, 2))
        self.equal_exact(potential.dot(potential), 1 / d**2)
        self.equal_exact(potential.dot(magnetic), 4 / d**3)
        velocity = reduce_vector(magnetic / 4)
        self.equal_exact(divergence(velocity), 0)
        self.equal_exact(velocity.dot(velocity), 1 / d**4)
        self.equal_exact(velocity.dot(curl(velocity)), 4 / d**5)
        # The velocity and its vorticity can have distinct directions.
        point = {x: 1, y: 0, z: 0}
        self.equal_exact(velocity.cross(curl(velocity)).subs(point), sp.Matrix([sp.Rational(-1, 16), 0, 0]))
        radius = sp.symbols("r", positive=True)
        for power, factor, total in ((3, 4, sp.pi**2), (4, 1, sp.pi**2 / 8), (5, 4, 5 * sp.pi**2 / 16)):
            radial = 4 * sp.pi * radius**2 * factor / (1 + radius**2)**power
            self.equal_exact(sp.integrate(radial, (radius, 0, sp.oo)), total)

    def test_si_poynting_gap_null_stress_and_plane_wave(self):
        c, eps = sp.symbols("c epsilon_0", positive=True)
        e = sp.Matrix(sp.symbols("E0:3", real=True))
        b = sp.Matrix(sp.symbols("B0:3", real=True))
        energy = eps * (e.dot(e) + c**2 * b.dot(b)) / 2
        flux = eps * c**2 * e.cross(b)
        gap = eps**2 * ((e.dot(e) - c**2 * b.dot(b))**2 + 4 * c**2 * e.dot(b)**2) / 4
        self.equal_exact(energy**2 - flux.dot(flux) / c**2, gap)
        a = e.dot(e)
        scaled_b = c * b
        transverse = e.cross(scaled_b)
        d = e.dot(scaled_b)
        b2 = scaled_b.dot(scaled_b)
        # Unreduced cofactor identity, so the null proof does not choose a frame.
        cofactor = (a * b2 - d**2) * sp.eye(3) - b2 * e * e.T - a * scaled_b * scaled_b.T
        cofactor += d * (e * scaled_b.T + scaled_b * e.T)
        self.equal_exact(transverse * transverse.T, cofactor)

        amplitude, k = sp.symbols("E_a k", positive=True)
        wave = amplitude * sp.cos(k * (z - c * t))
        e_wave, b_wave = sp.Matrix([wave, 0, 0]), sp.Matrix([0, wave / c, 0])
        self.equal_exact(divergence(e_wave), 0)
        self.equal_exact(divergence(b_wave), 0)
        self.equal_exact(curl(e_wave) + b_wave.diff(t), sp.zeros(3, 1))
        self.equal_exact(curl(b_wave) - e_wave.diff(t) / c**2, sp.zeros(3, 1))
        energy_wave = eps * wave**2
        direction = reduce_vector(eps * c * e_wave.cross(b_wave) / energy_wave)
        self.equal_exact(direction, sp.Matrix([0, 0, 1]))
        spatial_stress = energy_wave * sp.eye(3) - eps * (e_wave * e_wave.T + c**2 * b_wave * b_wave.T)
        self.equal_exact(spatial_stress, energy_wave * direction * direction.T)
        self.equal_exact(curl(c * direction), sp.zeros(3, 1))
        self.equal_exact((energy**2 - flux.dot(flux) / c**2).subs(dict(zip(e, (2, 0, 0))) |
                         dict(zip(b, (0, 1, 0))) | {c: 1, eps: 1}), sp.Rational(9, 4))

    def test_rs_factor_and_signed_longitudinal_branch(self):
        field = hopf_field()
        _, direction = null_dust()
        norm_squared = field.dot(field.conjugate())
        self.equal_exact(sp.I * field.cross(field.conjugate()) / norm_squared, direction)
        origin = {x: 0, y: 0, z: 0, t: 0}
        self.equal_exact(direction.subs(origin), sp.Matrix([0, 0, -1]))
        self.equal_exact((2 * direction).subs(origin).dot((2 * direction).subs(origin)), 4)
        self.equal_exact(direction[2].subs(origin | {x: 2}), sp.Rational(3, 5))

    def test_dust_conservation_and_divergent_helicity(self):
        density, direction = null_dust()
        denominator = 1 + x**2 + y**2 + (t - z)**2
        self.equal_exact(direction.dot(direction), 1)
        self.equal_exact(direction.diff(t) + advective(direction), sp.zeros(3, 1))
        self.equal_exact(density.diff(t) + divergence(density * direction), 0)
        for component in direction:
            self.equal_exact((density * component).diff(t) + divergence(density * component * direction), 0)
        self.equal_exact(divergence(direction), 4 * (t - z) / denominator)
        self.equal_exact(divergence(direction).subs({t: 1, x: 0, y: 0, z: 0}), 2)
        self.equal_exact(direction.dot(curl(direction)), 4 / denominator)
        radius = sp.symbols("r", positive=True)
        ball_helicity = 16 * sp.pi * (radius - sp.atan(radius))
        self.equal_exact(ball_helicity.diff(radius), 16 * sp.pi * radius**2 / (1 + radius**2))
        self.assertEqual(sp.limit(ball_helicity, radius, 0, dir="+"), 0)
        self.assertEqual(sp.limit(ball_helicity, radius, sp.oo), sp.oo)
        self.equal_exact(sp.integrate(64 * sp.pi * radius**2 / (1 + radius**2)**4,
                                      (radius, 0, sp.oo)), 2 * sp.pi**2)

    def test_light_cone_burgers_density_and_no_shock(self):
        tau = sp.symbols("tau", real=True)
        _, direction = null_dust()
        self.equal_exact(direction.diff(t) + direction.diff(z), sp.zeros(3, 1))
        velocity = direction.subs({t: tau, z: 0})
        d = 1 - velocity[2]
        denominator = 1 + x**2 + y**2 + tau**2
        self.equal_exact(d, 2 * (1 + tau**2) / denominator)
        planar = (x, y)
        beta = reduce_vector(velocity[:2, :] / d)
        self.equal_exact(beta, sp.Matrix([tau * x + y, tau * y - x]) / (1 + tau**2))
        self.equal_exact(beta.diff(tau) + advective(beta, planar), sp.zeros(2, 1))
        self.equal_exact(divergence(beta, planar), 2 * tau / (1 + tau**2))
        flow = sp.Matrix([[1, tau], [-tau, 1]])
        self.equal_exact(flow.det(), 1 + tau**2)
        self.equal_exact(beta.subs(dict(zip(planar, flow * sp.Matrix(planar))), simultaneous=True),
                         flow.diff(tau) * sp.Matrix(planar))
        rho0 = sp.symbols("rho_0", positive=True)
        density_2d = rho0 / flow.det()
        self.equal_exact(density_2d.diff(tau) + divergence(density_2d * beta, planar), 0)
        published_gradient = gradient(sp.log(x**2 + y**2 - 1 - tau**2), planar)
        published = sp.Matrix([published_gradient[1], -published_gradient[0]]) + tau * published_gradient
        point = {x: sp.Rational(1, 2), y: 0, tau: 0}
        self.equal_exact(published.subs(point), sp.Matrix([0, sp.Rational(4, 3)]))
        self.equal_exact(beta.subs(point), sp.Matrix([0, sp.Rational(-1, 2)]))

    def test_planar_pressure_and_reverse_branch_guard(self):
        tau = sp.symbols("tau", real=True)
        _, direction = null_dust()
        velocity = direction.subs({t: tau, z: 0})
        w = velocity[:2, :]
        d = 1 - velocity[2]
        radius_squared = x**2 + y**2
        denominator = 1 + radius_squared + tau**2
        self.equal_exact(divergence(w, (x, y)), 4 * tau * (1 + tau**2) / denominator**2)
        required_gradient = reduce_vector(d * w.diff(tau))
        self.equal_exact(required_gradient[1].diff(x) - required_gradient[0].diff(y),
                         -16 * tau * (1 + tau**2) * (2 * radius_squared - 1 - tau**2) / denominator**4)
        head = -2 / (1 + radius_squared)
        steady = w.subs(tau, 0)
        self.equal_exact(required_gradient.subs(tau, 0), gradient(head, (x, y)))
        self.equal_exact(divergence(steady, (x, y)), 0)
        self.equal_exact(advective(steady, (x, y)) + gradient(head, (x, y)), sp.zeros(2, 1))
        lifted = sp.Matrix([*steady, 0])
        self.equal_exact(curl(lifted), sp.Matrix([0, 0, -4 / (1 + radius_squared)**2]))
        self.equal_exact(lifted.dot(curl(lifted)), 0)
        point = {x: 1, y: 0, tau: 0}
        self.equal_exact((1 - w.dot(w)).subs(point), 0)
        self.equal_exact(d.subs(point), 1)
        self.equal_exact(w.diff(tau).subs(point), sp.Matrix([1, 0]))
        # The opposite ± branches agree in speed but have unequal denominators.
        for sign, expected in ((1, sp.Rational(2, 5)), (-1, sp.Rational(8, 5))):
            self.equal_exact(1 - sign * sp.sqrt(1 - sp.Rational(4, 5)**2), expected)
        self.equal_exact(1 - sp.sqrt(1 - 0**2), 0)

    def test_local_invariant_nled_and_derivative_boundary(self):
        invariant_i, invariant_j = sp.symbols("I J", real=True)
        b, gamma, delta, theta = sp.symbols("b gamma delta theta", positive=True)
        born_infeld = b**2 * (1 - sp.sqrt(1 + invariant_i / b**2 - invariant_j**2 / (4 * b**4)))
        quartic = -invariant_i / 2 + gamma * invariant_i**2 + delta * invariant_j**2 + theta * invariant_j
        for lagrangian, expected in ((born_infeld, (sp.Rational(-1, 2), 0)),
                                    (quartic, (sp.Rational(-1, 2), theta))):
            coefficients = [lagrangian.diff(i).subs({invariant_i: 0, invariant_j: 0})
                            for i in (invariant_i, invariant_j)]
            self.assertEqual(tuple(coefficients), expected)
            self.assertTrue(all(coefficient.diff(t) == 0 for coefficient in coefficients))
        # This source-free static Maxwell field does not solve the quartic model.
        magnetic = sp.Matrix([x, -y, 0])
        self.equal_exact(divergence(magnetic), 0)
        self.equal_exact(curl(magnetic), sp.zeros(3, 1))
        coefficient = quartic.diff(invariant_i).subs({invariant_i: magnetic.dot(magnetic), invariant_j: 0})
        self.equal_exact(curl(coefficient * magnetic), sp.Matrix([0, 0, -8 * gamma * x * y]))
        # At a point of the null Hopfion, individual derivative tensors survive.
        origin = {x: 0, y: 0, z: 0, t: 0}
        field = hopf_field()
        derivatives = [reduce_vector(field.diff(axis).subs(origin)) for axis in (t, *SPACE)]
        self.assertNotEqual(derivatives[0], sp.zeros(3, 1))
        pairings = sp.Matrix(4, 4, lambda i, j: sp.re(derivatives[i].dot(derivatives[j])))
        signature = sp.diag(-1, 1, 1, 1)
        self.assertNotEqual(pairings, sp.zeros(4, 4))
        self.assertNotEqual(sp.trace((signature * pairings)**2), 0)


if __name__ == "__main__":
    unittest.main()
