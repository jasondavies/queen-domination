#!/usr/bin/env python3
"""Check cubic reflection identities for one repeated column. Requires SymPy."""

from sympy.polys.matrices import DomainMatrix
from check_odd_half_moments import (
    FIELD, POLYS, T, HX, HY, DX, DY, LY2, S2, D2_MAJ, S2_MAJ, D4_MAJ,
    coefficient, symmetric_coefficients,
)


# Columns H,L, rows 0,1, then D0,S0,D1,S1.
GRIDS = [
    (T, 1, ((0,), (2,), (4,), (5,))),
    (T, 1, ((0,), (3,), (6,), (7,))),
    (T, 0, ((1,), (3,), (4,), (5,))),
    (T, 0, ((1,), (2,), (6,), (7,))),
    (2*T, 1, ((0, 1), (2, 3), (4, 6), (5, 7))),
]


def equations(moments, weight, grids=GRIDS):
    rows = []
    for half, excess, groups in grids:
        series = []
        for group, sign in zip(groups, (1, 1, -1, -1)):
            powers = [sum(row[j] for j in group) for row in moments]
            series.append(symmetric_coefficients(powers, sign))
        cols, heights, diffs, sums = series
        for a in range(weight-1+excess):
            rows.append(sum(
                cols[i]*heights[j]*diffs[d]*sums[weight-i-j-d]
                * coefficient(half, 0, excess-1-a+i, d, weight-i-j-d)
                for i in range(weight+1)
                for j in range(weight-i+1)
                for d in range(weight-i-j+1)))
    return rows


def solve_moments(lower, weight, selected, pivots, free, expected_det, grids=GRIDS):
    size = len(lower[0])
    zero = [POLYS.zero]*size
    columns = []
    for j in range(size):
        basis = [POLYS(int(i == j)) for i in range(size)]
        columns.append(equations([zero]*weight+[basis], weight, grids))
    matrix = DomainMatrix.from_list(
        [[v.get(POLYS.zero_monom, FIELD.zero) for v in row] for row in zip(*columns)],
        FIELD)
    minor = matrix.extract(selected, pivots)
    assert minor.det() == expected_det
    inverse = minor.inv()
    constant = equations(lower+[zero], weight, grids)
    rhs = [-constant[i]-sum(matrix[i, j].element*val for j, val in free.items())
           for i in selected]
    moments = [free.get(j, POLYS.zero) for j in range(size)]
    for i, j in enumerate(pivots):
        moments[j] = sum(val*inverse[i, h].element for h, val in enumerate(rhs))
    return moments


def check_shared_mean_cubics():
    grids = [(half, 0, groups) for half, _, groups in GRIDS]
    z = POLYS.zero
    x, y = HX, HY
    d, s = y-x, y+x
    moments = [
        [z]*8,
        [z, z, z, z, z, z, d, s],
        [LY2, S2, S2, LY2, D2_MAJ, D2_MAJ, S2_MAJ-4*x*y, S2_MAJ],
        [z, z, z, z, z, z, d**3, s**3],
    ]
    assert not any(equations(moments, 3, grids))
    selected = (0, 1, 2, 3, 4, 5, 8, 9)
    columns = []
    for i in range(8):
        basis = [POLYS(int(j == i)) for j in range(8)]
        columns.append(equations([[z]*8]*3+[basis], 3, grids))
    matrix = DomainMatrix.from_list(
        [[col[i].get(POLYS.zero_monom, FIELD.zero) for col in columns] for i in selected],
        FIELD)
    det = -4*T**10/(729*(T+1)**4*(2*T-1)**4*(2*T+1)**2*(4*T-1)**2)
    assert matrix.det() == det


def check_one_matched_axis():
    grids = [(T, 0, ((0,), (1,), (2,), (3,)))]
    z = POLYS.zero
    # Axis sums 0 and D4_MAJ (an arbitrary free symbol). Label means vanish.
    lower = [[z]*4, [z, D4_MAJ, z, z]]
    choices = {
        2: ((0,), (2,), (HX, HY, LY2)),
        3: ((0, 1), (0, 1), (DX, DY)),
        4: ((0, 1), (0, 2), (S2, S2_MAJ)),
        5: ((0, 1, 2, 3), (0, 1, 2, 3), ()),
        6: ((0, 1, 3), (0, 1, 2), (D2_MAJ,)),
    }
    dets = (
        T/(2*(2*T-1)), T**2/(9*(T+1)**2),
        -T**2/(16*(T+1)*(2*T-3)*(2*T-1)),
        T**4*(2*T+1)**2/(200*(T+1)**2*(T+2)**2*(2*T-3)**2*(2*T-1)**2),
        T**3*(2*T+1)*(2*T**2-5*T-6)/(144*(T+1)**2*(T+2)**2*(2*T-5)*(2*T-3)*(2*T-1)),
    )
    for weight, expected in zip(range(2, 7), dets):
        selected, pivots, free_values = choices[weight]
        free = dict(zip((j for j in range(4) if j not in pivots), free_values))
        lower.append(solve_moments(lower, weight, selected, pivots, free, expected, grids))
    residual = -equations(lower, 6, grids)[2]
    assert residual == T*(DX-DY)*(DX+DY)/((2*T-1)**2*(2*T**2-5*T-6))


def check_complementary_centres():
    grids = [(half, 0, groups) for half, _, groups in GRIDS]
    z, one = POLYS.zero, POLYS.one
    m = 2*T
    first = [one, -one, 2*HX, z, -one, one, one, -one]
    second = [LY2, S2, D2_MAJ, S2_MAJ, D4_MAJ, D4_MAJ, DX, DX]
    lower = [[z]*8, first, second]
    select = (0, 1, 2, 3, 4, 5, 8, 9)
    det = -4*T**10/(729*(T+1)**4*(2*T-1)**4*(2*T+1)**2*(4*T-1)**2)
    cubic = solve_moments(lower, 3, select, tuple(range(8)), {}, det, grids)
    residual = equations(lower+[cubic], 3, grids)[6]
    assert residual == -(DX-D4_MAJ-(m-1)*(LY2-S2))/(m-1)
    # Switch to a distinct column origin for each colour (means +1/m,-1/m).
    assert cubic[4]+cubic[5] == cubic[6]+cubic[7]
    plus = cubic[4]-cubic[5]+6*D4_MAJ/m-4/m**2
    minus = cubic[6]-cubic[7]-6*DX/m+4/m**2
    expected = -4*(T-1)*(2*T-1)*(S2-LY2)/T
    # The only remaining cubic constraint is the linear residual above.
    assert (plus+minus-expected) % residual == z


def check_centred_square():
    def c(b):
        return coefficient(T, 0, b, 0, 0)

    def f(degree, b):
        return coefficient(T, 0, b, degree, 0)

    k = (T+1)/(2*(2*T-1))
    assert f(3, -1) == k*c(2) and f(3, -2) == -k*c(-2)

    def mixed(b):
        return f(6, b)-2*k**2*c(b+3)-2*k*f(3, b+3)+2*k*f(3, b)

    minor = mixed(-1)*f(6, -3)-mixed(-3)*f(6, -1)
    assert minor == 9*T**2/((2*T-5)*(2*T-3)*(2*T-1)**3)


def main():
    check_centred_square()
    check_shared_mean_cubics()
    check_one_matched_axis()
    check_complementary_centres()
    z = POLYS.zero
    moments = [[z]*8, [HX, z, HY, -HY, HY, HY, -HY, -HY]]
    det2 = -T**4/(16*(T+1)*(2*T-1)**2*(2*T+1))
    det3 = -2*T**7/(729*(T+1)**2*(2*T-1)**4*(2*T+1)*(4*T-1)**2)
    second = solve_moments(moments, 2, (0,1,2,3,6), (0,1,2,4,6),
                           {3: LY2, 5: S2, 7: D2_MAJ}, det2)
    moments.append(second)
    cubic = solve_moments(moments, 3, (0,1,3,4,6,7,10,11), tuple(range(8)), {}, det3)
    assert cubic[0] == HX**3 and cubic[1] == 0
    assert cubic[4] == cubic[5] and cubic[6] == cubic[7]
    print("Single-repeat, centred-square and shared-mean identities verified.")


if __name__ == "__main__":
    main()
