"""Exact Cartesian representatives in the dimensionless P07 conventions."""

from functools import cache

import sympy as sp


x, y, z, t = sp.symbols("x y z t", real=True)
SPACE = (x, y, z)
RADIUS_SQUARED = x**2 + y**2 + z**2


def reduce_scalar(expression):
    return sp.factor(sp.cancel(expression))


def reduce_vector(vector):
    return sp.ImmutableMatrix(vector.applyfunc(reduce_scalar))


def gradient(scalar, coordinates=SPACE):
    return sp.ImmutableMatrix([scalar.diff(axis) for axis in coordinates])


def divergence(vector, coordinates=SPACE):
    return sum(component.diff(axis) for component, axis in zip(vector, coordinates, strict=True))


def curl(vector):
    return sp.ImmutableMatrix([
        vector[2].diff(y) - vector[1].diff(z),
        vector[0].diff(z) - vector[2].diff(x),
        vector[1].diff(x) - vector[0].diff(y),
    ])


def advective(vector, coordinates=SPACE):
    return vector.jacobian(coordinates) * vector


@cache
def hopf_pair():
    denominator = 1 + RADIUS_SQUARED - t**2 + 2 * sp.I * t
    alpha = (RADIUS_SQUARED - t**2 - 1 + 2 * sp.I * z) / denominator
    beta = 2 * (x - sp.I * y) / denominator
    return alpha, beta


@cache
def hopf_field():
    alpha, beta = hopf_pair()
    return reduce_vector(gradient(alpha).cross(gradient(beta)))


@cache
def initial_magnetic_potential():
    """The imaginary part of (alpha d beta - beta d alpha)/2 at t=0."""
    alpha, beta = (a.subs(t, 0) for a in hopf_pair())
    complex_potential = reduce_vector((alpha * gradient(beta) - beta * gradient(alpha)) / 2)
    return reduce_vector(complex_potential.applyfunc(sp.im))


@cache
def null_dust():
    tau = t - z
    denominator = 1 + x**2 + y**2 + tau**2
    direction = sp.ImmutableMatrix([
        2 * (y + tau * x),
        2 * (-x + tau * y),
        x**2 + y**2 - 1 - tau**2,
    ]) / denominator
    density = 16 * denominator**2 / ((1 + RADIUS_SQUARED - t**2)**2 + 4 * t**2)**3
    return density, direction
