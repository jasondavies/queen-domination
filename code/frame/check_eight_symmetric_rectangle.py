#!/usr/bin/env python3
"""Verify the interpolation and modular certificates for a symmetric unequal-span frame."""

from functools import cache
from math import comb

import sympy as s
from check_odd_half_moments import FIELD, T, coefficient


h = FIELD.to_sympy(T)
d, z = s.symbols("d z")
# Homogeneity permits c=1 in all the interpolation equations.
total = [2*h, 2*z, *s.symbols("U2:6")]
signed = [2, 2*h*z, *s.symbols("V2:6")]
plus = [(a+b)/2 for a, b in zip(total, signed)]
minus = [(a-b)/2 for a, b in zip(total, signed)]


def shift(values, t, power):
    return sum(comb(power, j)*t**(power-j)*values[j] for j in range(power+1))


@cache
def moments(power, full):
    values = total if power % 2 == 0 else signed
    x, y = (shift(values, t, power) for t in (1, -1))
    diff, summ = (0, 0) if power % 2 else (
        2*(shift(minus, d, power)+2**power),
        2*(shift(plus, d, power)-(2*d)**power))
    if full:
        return (0, 0, 0, 0) if power % 2 else (2*x, 2*y, diff+summ, diff+summ)
    return x, y, diff, summ


@cache
def symmetric(axis, power, full):
    if power == 0:
        return s.Integer(1)
    sign = 1 if axis < 2 else -1
    return s.expand(sign*sum(moments(i, full)[axis]*symmetric(axis, power-i, full)
                             for i in range(1, power+1))/power)


@cache
def normalized(full, offset, diff, summ):
    return FIELD.to_sympy(coefficient(2*T if full else T, 0, offset, diff, summ))


def equation(power, offset, full):
    result = 0
    for i in range(power+1):
        for j in range(power+1-i):
            for k in range(power+1-i-j):
                ell = power-i-j-k
                result += (symmetric(0, i, full)*symmetric(1, j, full)
                           *symmetric(2, k, full)*symmetric(3, ell, full)
                           *normalized(full, offset+i, k, ell))
    return result


def eliminate():
    pivots = {
        2: ((signed[2], -h/(2*h-1)),),
        3: ((signed[3], -h/(3*(h+1))), (total[2], 6*h/((h+1)*(2*h-1)))),
        4: ((signed[4], h/(2*(2*h-3)*(2*h-1))),
            (total[4], -5*h*(h-1)/(4*(h+1)*(2*h-3))),
            (total[3], 8*h**2*d/((h-1)*(2*h+1)*(4*h-3)))),
        5: ((signed[5], h*(h-1)/(5*(h+1)*(h+2))),),
    }
    known = []
    for power in range(2, 6):
        rows = [s.factor(equation(power, offset, full).subs(known))
                for full in (False, True) for offset in range(1-power, 0)]
        for variable, expected in pivots[power]:
            pivot = next(e for e in rows if e.has(variable) and s.degree(e, variable) == 1)
            factor = s.factor(s.diff(pivot, variable))
            assert s.factor(factor-expected) == 0
            value = s.factor(-pivot.subs(variable, 0)/factor)
            known.append((variable, value))
            rows = [s.factor(e.subs(variable, value)) if e.has(variable) else e for e in rows]
        if power < 5:
            assert not any(rows)
    remaining = [s.fraction(e)[0] for e in rows if e]
    assert len(remaining) == 3
    return dict(known)[total[2]], remaining


def main():
    second, (p, q, last) = eliminate()
    F = 12*h**2+48*h-36
    G = 12*h**2-12*h+12
    H = 48*h**4-24*h**3+24*h**2-12*h
    I = 24*h**3-12*h**2+12
    observed = 3*h*(3*second+4*d*z+(2*h-4)*d**2+4*h+4)
    assert s.factor(observed-(F+G*d**2+H*z**2-I*d*z)) == 0
    rhs = 128*h**4-2*h**2
    lower = 25*(4*H*G-I**2)-16*G*rhs
    assert all(v > 0 for v in s.Poly(lower.subs(h, h+3), h).all_coeffs())

    P, Q = (s.Poly(e, z) for e in (p, q))
    assert P.LC() == Q.LC()
    cross = P.as_expr()-Q.as_expr()
    quad = h*(6*h-1)*(2*h+1)*z**2-2*d*z-(3*h-2)*(d**2-4)
    unit = -16*h*(h-1)**2*(2*h-1)*(4*h-1)
    assert s.factor(cross-unit*d*(h*z-1)*(h*z+1)*quad) == 0

    # Move from c=1 to z=1 by homogenizing the last numerator.
    c = s.Symbol("c")
    polynomial = s.Poly(last, d, z)
    degree = polynomial.total_degree()
    lifted = sum(a*d**i*c**(degree-i-j) for (i, j), a in polynomial.terms())
    c2 = ((3*h-2)*d**2+2*d-h*(6*h-1)*(2*h+1))/(4*(3*h-2))
    reduced = s.Poly(lifted, c).rem(s.Poly(c**2-c2, c)).as_expr()
    factors = s.factor_list(s.fraction(s.factor(reduced))[0])[1]
    cubic = next(f for f, e in factors if s.degree(f, d) == 3)
    rest = s.factor(reduced/(cubic*(d-2*h-1)))
    # In this homogeneous lift the even powers of c have already been removed.
    assert not rest.has(d, c)
    for factor, multiplicity in s.factor_list(s.fraction(rest)[0])[1]:
        assert factor in (h, h-1)

    for magnitude, prime in ((s.Rational(1, 2), 11), (1, 17),
                             (s.Rational(3, 2), 17), (2, 23)):
        energy = s.fraction(s.factor(magnitude**2*(F*c2+G*d**2+H-I*d)-rhs))[0]
        resultant = s.resultant(energy, cubic, d)
        polynomial = s.Poly(s.cancel(resultant/(h**3*(3*h-2)**2)), h).primitive()[1]
        assert polynomial.degree() == 24
        assert all(polynomial.eval(i) % prime != 0 for i in range(prime))
    print("Symmetric rectangle energy, two fifth-order identities and all modular certificates verified.")


if __name__ == "__main__":
    main()
