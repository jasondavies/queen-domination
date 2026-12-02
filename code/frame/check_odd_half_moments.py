#!/usr/bin/env python3
"""Verify the odd-half frame identities over Q(T), T=m/2. Requires SymPy."""

from functools import cache
from math import comb

from sympy import Matrix, Poly, Symbol, cancel, factor, primitive
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring


FIELD = QQ.frac_field("T")
T, = FIELD.gens
POLYS, HX, HY, DX, DY, LY2, S2, D2_MAJ, S2_MAJ, D4_MAJ, S4_MAJ = ring(
    "hx,hy,dx,dy,ly2,s2,d2maj,s2maj,d4maj,s4maj", FIELD
)
# The eight moment sequences in a row are Hx, Hy, Lx, Ly, Dmin, Smin, Dmaj, Smaj.
# Each grid records floor(g/2), g%2, |C|-g, |R|-g, and its four line multisets.
GRIDS = (
    (T, 0, 1, 0, ((0,), (3,), (4,), (5,))),
    (T, 0, 0, 1, ((2,), (1,), (4,), (5,))),
    (T, 1, 0, 0, ((0,), (1,), (6,), (7,))),
    (2*T, 1, 0, 0, ((0, 2), (1, 3), (4, 6), (5, 7))),
    (T, 1, -1, -1, ((2,), (3,), (6,), (7,))),
)


def falling(x, length):
    value = FIELD.one
    if length >= 0:
        for i in range(length):
            value *= x-i
    else:
        for i in range(1, 1-length):
            value /= x+i
    return value


@cache
def coefficient(half, parity, offset, d, s):
    """[z^(g+offset)] (1-z)^(g-d)(1+z)^(g-s), divided by (-1)^half C(g,half)."""
    g = 2*half+parity
    value = FIELD.zero
    # Factor (1-z²)^(g-d-s) before evaluating the short binomial sum.
    for i in range(s+1):
        for j in range(d+1):
            if (parity+offset-i-j) % 2:
                continue
            shift = (parity+offset-i-j)//2
            ratio = (falling(half, -shift) * falling(g-half, d+s+shift)
                     / falling(g, d+s))
            value += (-1)**((i+shift) % 2)*comb(s, i)*comb(d, j)*ratio
    return value


def symmetric_coefficients(moments, sign):
    """Coefficients of exp(sign * sum p_j w^j/j)."""
    result = [POLYS.one]
    for i in range(1, len(moments)):
        result.append(sum(sign*moments[j]*result[i-j] for j in range(1, i+1))/i)
    return result


def equations(moments, weight):
    result = []
    for half, parity, dx, dy, families in GRIDS:
        series = []
        for indices, sign in zip(families, (1, 1, -1, -1)):
            powers = [sum(row[index] for index in indices) for row in moments]
            series.append(symmetric_coefficients(powers, sign))
        cols, rows, diffs, sums = series
        multiplier_degree = weight-(2-dx-dy)
        for a in range(multiplier_degree+1):
            value = POLYS.zero
            for i in range(weight+1):
                for j in range(weight-i+1):
                    for d in range(weight-i-j+1):
                        s = weight-i-j-d
                        value += (cols[i]*rows[j]*diffs[d]*sums[s]
                                  * coefficient(half, parity, dx-1-a+i, d, s))
            result.append(value)
    return result


def reduce_second_moment_identity(poly):
    """Use dy²=dx²-hx²+hy², already proved at weight two."""
    reduced = POLYS.zero
    for exponents, scalar in poly.items():
        powers = list(exponents)
        n, powers[3] = divmod(powers[3], 2)
        reduced += POLYS.from_dict({tuple(powers): scalar})*(DX**2-HX**2+HY**2)**n
    return reduced


def eliminate(moments, weight, free_values, determinant):
    # Every equation is linear in the newest moments. Extract their coefficients
    # by setting lower moments to zero and evaluating on each coordinate vector.
    zero = [POLYS.zero]*8
    columns = []
    for j in range(8):
        basis = [POLYS(int(i == j)) for i in range(8)]
        columns.append(equations([zero]*weight+[basis], weight))
    matrix = DomainMatrix.from_list(
        [[entry.get(POLYS.zero_monom, FIELD.zero) for entry in row] for row in zip(*columns)],
        FIELD,
    )
    pivots = matrix.rref()[1]
    independent = matrix.transpose().rref()[1]
    minor = matrix.extract(independent, pivots)
    assert minor.det() == determinant
    inverse = minor.inv()
    free = [i for i in range(8) if i not in pivots]
    values = zero.copy()
    assert len(free) == len(free_values)
    for i, val in zip(free, free_values):
        values[i] = val

    constant = equations(moments+[zero], weight)
    rhs = [-constant[i]-sum(values[j]*matrix[i, j].element for j in free)
           for i in independent]
    for i, j in enumerate(pivots):
        values[j] = sum(val*inverse[i, h].element for h, val in enumerate(rhs))
    values = [reduce_second_moment_identity(z) for z in values]
    unused = [i for i in range(len(constant)) if i not in independent]
    remainders = [reduce_second_moment_identity(
        -constant[i]-sum(values[j]*matrix[i, j].element for j in range(8))
    ) for i in unused]
    return values, remainders


def check_discriminant(fourth_equation, fifth_equation, branch):
    """Eliminate the three physical square sums in the unequal-magnitude case."""
    m = 2*T
    lower_bound_factor = m*(m-1)*HY**2-(m-1)*LY2-(T+1)*S2
    linear_factor = 2*(2*T-1)*LY2+(2*T**2-2*T+2)*S2-T*(2*T-1)*S2_MAJ
    assert fifth_equation == (2*HY*lower_bound_factor*linear_factor /
                              (T**2*(T+2)*(2*T-1)**2*(4*T+1)))

    t = FIELD.to_sympy(T)
    w = Symbol("w")
    k = 4*t+1
    low, minority, majority = (p.as_expr() for p in (LY2, S2, S2_MAJ))
    high_squared = (t+1)/t*(low+minority/(2*t-1))
    board_squared = k*(4*k**2-1)/3+2*k*(1+9*w**2)/4
    energy = (2*high_squared-k**2*(1+w**2)+2*low+minority+majority-board_squared)
    equations = (linear_factor.as_expr(), energy)
    coefficients = Matrix([[eq.diff(v) for v in (low, minority)] for eq in equations])
    assert factor(coefficients.det()) == -2*(2*t-1)**2
    rhs = Matrix([-eq.subs({low: 0, minority: 0}) for eq in equations])
    low_value, minority_value = map(factor, coefficients.inv()*rhs)

    residual = fourth_equation.compose(branch).as_expr().subs({
        HX.as_expr(): -k, HY.as_expr(): k*w, low: low_value, minority: minority_value
    })
    # The displayed scaling is positive for every T>=4.
    scale = t*k/(18*(2*t-1)**4*(2*t+1)*(4*t-1))
    quadratic = Poly(cancel(residual/scale), majority)
    assert quadratic.degree() == 2
    assert factor(quadratic.LC()-81*(2*t+1)) == 0
    linear = (256*t**4+144*t**3*w**2+560*t**3-6*t**2*w**2
              +422*t**2+195*t*w**2+133*t+21*w**2+15)
    assert factor(quadratic.nth(1)+18*linear) == 0
    positive = ((192*w**2-256)*t**3+(240*w**2-304)*t**2
                +(54*w**2-118)*t+15*w**2-15)
    assert factor(quadratic.discriminant()+15552*t*w**2*(2*t-1)**4*positive) == 0
    sample = Poly(quadratic.as_expr().subs({t: 10, w: -3}), majority)
    assert primitive(sample)[1].as_expr() == 63*majority**2-2981256*majority+1684909846768


def main():
    ax, ay = HX+DX, HY+DY
    zero = POLYS.zero
    moments = [[zero]*8, [HX, HY, zero, zero, zero, zero, ay-ax, ay+ax]]
    # These determinants are nonzero for every T>=2.
    determinants = (
        T**2/(16*(T+1)*(2*T-1)),
        -T**5/(729*(T+1)*(2*T-1)**4*(4*T-1)**2),
        T**3*(2*T+1)**2/(512*(T+1)**2*(T+2)**2*(2*T-3)**2*(2*T-1)**2),
    )
    free_values = ((LY2, S2, D2_MAJ, S2_MAJ), (), (D4_MAJ, S4_MAJ))
    for weight, free, det in zip((2, 3, 4), free_values, determinants):
        values, remainder = eliminate(moments, weight, free, det)
        moments.append(values)
        if weight < 4:
            assert not any(remainder)

    diff = HX**2-HY**2
    assert remainder[4] == diff*(HX**2-DX**2)*(-4*(T+1)/(2*T+1)**2)
    assert remainder[8] == reduce_second_moment_identity(diff*ax*ay)*(4*T*(T+1)/(2*T+1)**2)
    assert remainder[3] == reduce_second_moment_identity(
        diff*((2*T+1)*(D2_MAJ-S2_MAJ)+4*ax*ay)
    ) * (-(T+1)/(2*(2*T+1)**2))

    # This fourth-moment factor controls all three cubic discrepancies
    # under reflected transposition when the two high sums are opposite.
    reflected = [(HY, -HX), (DY, DX)]
    phi = 2*(2*T-1)*LY2 + (2*T**2-2*T+2)*S2 - T*(2*T-1)*D2_MAJ
    assert (remainder[5]+remainder[7]).compose(reflected) == (
        8*DX*HX*phi/((2*T-1)*(2*T+1)*(4*T+1)**2))
    cubic = [term.compose(reflected) for term in moments[3]]
    assert cubic[0]+cubic[1] == cubic[2]+cubic[3] == (
        2*DX*(T+1)*phi/(T*(2*T-1)*(4*T+1)))
    assert cubic[5] == -2*DX*phi/(T*(4*T+1))

    # If |hx| and |hy| differ, take the shared-mean axis to be x.
    for sign in (-1, 1):
        branch = [(DX, -HX), (DY, sign*HY), (D2_MAJ, S2_MAJ)]
        cubic = [term.compose(branch) for term in moments[3]]
        assert cubic[0] == HX**3 and cubic[2] == 0
        assert cubic[4] == cubic[5] and cubic[6] == cubic[7]

    # Reflection induction at weight five, normalized by C(2T,T)^2.
    determinant5 = (coefficient(T, 0, -1, 5, 0)*coefficient(T, 0, 2, 0, 0)
                    - coefficient(T, 0, -3, 5, 0)*coefficient(T, 0, 4, 0, 0))
    assert determinant5 == -5*T**2*(2*T+1)/(4*(T+1)*(T+2)*(2*T-3)*(2*T-1))
    # The unmatched axis has dy=hy and hy is nonzero. Its degree-five
    # determinant is needed only for T>=4.
    branch = [(DX, -HX), (DY, HY), (D2_MAJ, S2_MAJ)]
    specialized = [[entry.compose(branch) for entry in row] for row in moments]
    det = (T**6*(T-3)*(T-1)*(2*T+1)**2 /
           (250000*(T+1)**2*(T+2)**2*(2*T-3)**4*(2*T-1)**4))
    _, fifth = eliminate(specialized, 5, (), det)
    assert fifth[5] == (HY*(D4_MAJ-S4_MAJ)
                        * (-(T+1)/(2*(2*T-1)*(2*T+1))))
    check_discriminant(remainder[5], fifth[2], branch)
    print("Fourth moments and shared-mean reflection verified over Q(T), T=m/2 >= 2.")
    print("Fifth moments and the negative discriminant verified for T >= 4, |w| >= 3.")


if __name__ == "__main__":
    main()
