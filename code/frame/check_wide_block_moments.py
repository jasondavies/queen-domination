#!/usr/bin/env python3
"""Verify the symbolic interpolation identities for a wide rectangle. Requires SymPy."""

from functools import cache
from math import comb
import sympy as s


m, r = s.symbols("m r", integer=True, positive=True)
c, d, u = s.symbols("c d u")
z = [m - r, r*u, *s.symbols("z2:6")]
index = s.Symbol("i", integer=True)


@cache
def progression(power, start, step, size):
    return s.factor(s.summation((start + index*step)**power, (index, 0, size - 1)))


@cache
def moments(power):
    # The regular centres after subtracting the common row mean have moments z.
    def paired(offset, start, step):
        return s.expand(sum(
            2*comb(power, j)*(z[j]*offset**(power-j)
                              + (-u)**j*progression(power-j, start, step, r))
            for j in range(power % 2, power + 1, 2)))
    x = 0 if power % 2 else 2*(
        progression(power, d+c, -2*c, r+1)
        + sum(comb(power, j)*u**(power-j)*z[j] for j in range(power+1)))
    return (s.expand(x), paired(c, d, -2*c), paired(d, c, 2*c))


@cache
def coefficient(i, j, b):
    # [t^(2m+b)] (1-t)^(2m-i) (1+t)^(2m-j), divided by
    # (-1)^m binom(2m,m). Factor out (1-t^2)^(2m-max(i,j)).
    v = max(i, j)
    terms = []
    for ell in range(abs(i-j)+1):
        if (b-ell) % 2:
            continue
        h = (b-ell)//2
        sign = (-1)**((h + (ell if i < j else 0)) % 2)
        ratio = s.ff(m, -h)*s.ff(m, v+h)/s.ff(2*m, v)
        terms.append(sign*comb(abs(i-j), ell)*ratio)
    return s.factor(sum(terms))


@cache
def symmetric(axis, degree):
    # h_i on the axis sets, [w^i] prod(1-w*l) on the label set.
    if degree == 0:
        return s.Integer(1)
    sign = -1 if axis == 2 else 1
    return sign*sum(moments(j)[axis]*symmetric(axis, degree-j)
                    for j in range(1, degree+1))/degree


def equation(weight, b):
    terms = []
    for i in range(weight+1):
        for j in range(weight-i+1):
            for v in range(weight-i-j+1):
                terms.append(symmetric(2, i)*symmetric(2, j)*symmetric(0, v)
                             *symmetric(1, weight-i-j-v)*coefficient(i, j, b+v))
    return sum(terms)


def remove_highest(weight, substitutions):
    first, second = equation(weight, 0), equation(weight, -2)
    a, b = [s.factor(s.diff(expr, z[weight])) for expr in (first, second)]
    return s.factor((b*first-a*second).subs(substitutions))


def main():
    z2 = s.factor(s.solve(equation(2, 0), z[2])[0])
    z3 = s.factor(s.solve(equation(3, 0).subs(z[2], z2), z[3])[0])
    substitutions = [(z[3], z3), (z[2], z2)]
    fifth = remove_highest(5, substitutions)
    ordinary = s.factor(fifth/(r*u*(c+d)*(c*r-d)))
    u2 = s.factor(s.solve(ordinary, u**2)[0])
    q = m**2*(m-2)*u2
    expected_q = (
        c**2*(m**3-4*m**2+3*m*r**2+2*m-2*r**2)
        + c*d*(-3*m*r+3*m-r**2+2*r-1)+d**2*(r-1))
    assert s.factor(q-expected_q) == 0
    assert s.factor(ordinary/(u**2-u2)) == 16*m**2*(m-2)/((m+1)*(2*m-3)*(2*m-1))
    fourth = remove_highest(4, substitutions)
    factors = (r-1)*(2*c*m-d)*(r+1-m)*(c*r+c-d)*(c*m+c*r-c-d)
    expected = 10*m*(2*c+d)*(2*m+1)*factors/(
        (m-2)*(m+1)**2*(m+2)*(2*m-3)*(2*m-1))
    assert s.factor(fourth.subs(u**2, u2)-expected) == 0
    for choice, answer in [
        ({r: 1}, (m-1)*c),
        ({r: m-1}, 2*m*c-c-d),
        ({d: (m+r-1)*c}, (m-r)*c),
    ]:
        assert s.factor((m**2*u2).subs(choice)-answer**2) == 0
    # In a two-progression hull, its half-square-sum determines z_2.
    # Here m is the half-side, e is a chain centre and a is its half-step.
    e, a = s.symbols("e a")
    largest = e+m*a
    half_square_sum = (m+1)*e**2+a**2*m*(m+1)*(m+2)/3
    absolute_second = half_square_sum-largest**2-(largest-2*a)**2
    centred_second = absolute_second-(m+1)*u**2
    two_chain = equation(2, 0).subs(r, 1).subs(z[2], centred_second)
    two_chain = two_chain.subs({c: a, d: largest-a}).subs(u**2, ((m-1)*a/m)**2)
    assert s.factor(two_chain-2*(m-1)*(e-a)*(e-(m+1)*a)/(2*m-1)) == 0
    print("Wide-block interpolation factors and all three specializations verified.")


if __name__ == "__main__":
    main()
