"""Verify the initial anti-transposition identities for the aligned one-match frame."""

import sympy as sp

from check_eight_grid_reflection import matrix_rows
from check_odd_half_moments import FIELD, T, coefficient


def check_cubic():
    h = FIELD.to_sympy(T)
    v, a, b, d0, s0, d1, s1 = sp.symbols('v a b d0 s0 d1 s1')
    first = sp.sympify([1, -1, 1, -1, -2, 0, 0, 2*v])
    second = [a, b, b, a, d0, s0, d1, s1]
    quadratic = matrix_rows([first, second], 2)
    pivot = quadratic[:2,:].jacobian((d0, d1)).det()
    assert sp.factor(pivot-(h/(2*(2*h-1)))**2) == 0
    lower = sp.solve(quadratic, (d0, d1))
    second = [value.subs(lower) for value in second]
    third = sp.symbols('c:8')
    equations = matrix_rows([first, second, third], 3)
    independent = [0,1,2,3,4,5,8,9]
    matrix = equations.jacobian(third)[independent,:].to_DM()
    expected = 4*h**10/(729*(h+1)**4*(2*h-1)**4*(2*h+1)**2*(4*h-1)**2)
    assert sp.factor(matrix.det().as_expr()-expected) == 0
    rhs = -equations.subs(dict.fromkeys(third, 0))[independent,:]
    cubes = (matrix.to_field().inv().to_Matrix()*rhs).applyfunc(sp.factor)
    residual = equations.subs(dict(zip(third, cubes))).applyfunc(sp.factor)
    assert sp.factor(residual[6].diff(s0)+1/(2*h-1)) == 0
    replacement, = sp.solve(list(residual), s0, dict=True)
    cubes = [sp.factor(z.subs(replacement)) for z in cubes]
    assert cubes[0] == -cubes[3] and cubes[1] == -cubes[2]
    assert cubes[5] == 0 and cubes[7] == (2*v)**3


def fifth_row(i, j, multiplier):
    odd = i ^ j
    def term(d, s, offset):
        if odd and not s:
            return sum(FIELD.to_sympy(coefficient(T, 0, offset-t, d, 0)) for t in (0, 1))
        return FIELD.to_sympy(coefficient(T, 0, offset, d, s-odd))

    offset = -1-multiplier
    x, y = 1-2*i, 1-2*j
    diff = 0 if odd else -2
    previous = (
        x*term(0,0,offset+5)-y*term(0,0,offset)
        + y*term(0,0,offset+4)-x*term(0,0,offset+1)
        - diff*(term(1,0,offset+4)-term(1,0,offset))
    )/4
    axis_x, axis_y = term(0,0,offset+5)/5, term(0,0,offset)/5
    label = -term(0,5,offset)/5
    return [previous, axis_x*int(i==0)+axis_y*int(j==1), axis_x*int(i==1)+axis_y*int(j==0),
            label if not odd else 0, label if odd else 0]


def check_fifth():
    h = FIELD.to_sympy(T)
    rows = [fifth_row(0,0,i) for i in range(4)] + [fifth_row(0,1,0)]
    actual = sp.Matrix(rows).to_DM().det().as_expr()
    expected = h**4*(2*h+1)**2/(500*(h+1)**3*(h+2)**2*(2*h-3)**2*(2*h-1)**2)
    assert sp.factor(actual-expected) == 0


if __name__ == '__main__':
    check_cubic()
    check_fifth()
    print('Aligned cubic identities and fifth-weight reflection minor verified over Q(h).')
