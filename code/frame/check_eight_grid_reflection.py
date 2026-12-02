"""Verify the low-weight identities for four parity grids with equal variances."""
import sympy as sp

from check_eight_grid_means import functional
from check_odd_half_moments import FIELD, T, coefficient


def matrix_rows(data, weight, include_full=True):
    cells = [(i, j+2, 4+2*(i ^ j), 5+2*(i ^ j)) for i in (0,1) for j in (0,1)]
    grids = [[(k,) for k in cell] for cell in cells]
    if include_full:
        grids.append([(0,1), (2,3), (4,6), (5,7)])
    values = []
    for i, axes in enumerate(grids):
        rows = [[sum(mom[k] for k in ids) for mom in data] for ids in axes]
        values.extend(functional(rows, weight, a, half=2*T if i == len(cells) else T)
                      for a in range(weight-1))
    return sp.Matrix(values)


def cubes(aligned):
    t, u, v = sp.symbols('t u v')
    if aligned:
        t = sp.Integer(1)
    else:
        u = v = sp.Integer(0)
    h = FIELD.to_sympy(T)
    first = [1,-1,t,-t,-(t+1)*u,(1-t)*u,(t-1)*v,(t+1)*v]
    x, d0, s0, d1, s1 = sp.symbols('x d0 s0 d1 s1')
    y = x+(t**2-1)/(2*h)
    second = [x,x,y,y,d0,s0,d1,s1]
    second_system = matrix_rows([first, second], 2)
    known = sp.solve(second_system, (d0, d1))
    second = [sp.factor(i.subs(known)) for i in second]

    third = sp.symbols('c:8')
    system = matrix_rows([first, second, third], 3)
    M = system.jacobian(third)
    independent = [0,1,2,3,4,5,8,9]
    minor = M[independent,:].to_DM()
    # Use a symbolic minor, including all possible positive integral h here.
    determinant = sp.factor(minor.det().as_expr())
    expected = 4*h**10/(729*(h+1)**4*(2*h-1)**4*(2*h+1)**2*(4*h-1)**2)
    assert sp.factor(determinant-expected) == 0
    rhs = -system.subs(dict.fromkeys(third, 0))
    solution = (minor.to_field().inv().to_Matrix()*rhs[independent,:]).applyfunc(sp.factor)
    residual = (system.subs(dict(zip(third,solution)))).applyfunc(sp.factor)
    replace, = sp.solve(list(residual), s0, dict=True)
    solution = [sp.factor(vv.subs(replace)) for vv in solution]
    assert solution[0] == -solution[1] and solution[2] == -solution[3]
    assert solution[4:] == [z**3 for z in first[4:]]
    if aligned:
        assert solution[0] == solution[2]
    else:
        assert sp.factor((second[4]-second[7]).subs(replace)) == 0
        assert sp.factor((second[5]-second[6]).subs(replace)) == 0


def lifted_minor(r):
    # Index j below is the offset of the x exponent from m.
    rows = []
    for i, (d, s) in enumerate(((1,0), (0,1))):
        for j in range(2-r, 0):
            def term(offset, removed_d=0, removed_s=0):
                return FIELD.to_sympy(coefficient(T, 1, offset-1, 1-d+removed_d, 1-s+removed_s))
            axes = [term(j+r), term(j)]
            labels = [-term(j, r, 0), -term(j, 0, r)]
            rows.append(axes+(labels+[0,0] if i==0 else [0,0]+labels))
    use = [0,1,2,3,4,5] if r==5 else [0,1,2,4,5,6]
    return sp.factor(sp.Matrix(rows)[use,:].to_DM().det().as_expr())


def main():
    cubes(True)
    cubes(False)
    h = FIELD.to_sympy(T)
    for r, expected in (
        (5, 25*h**6*(h+1)**4/(8*(h+2)**2*(2*h-3)**4*(2*h-1)**4*(2*h+1)**2)),
        (7, 49*h**6*(h-1)*(h+1)**4*(2*h-9)/(4*(h+2)*(h+3)**2*(2*h-5)**4*(2*h-3)**4*(2*h-1)**3*(2*h+1)**2))
    ):
        assert sp.factor(lifted_minor(r)-expected) == 0
    print('Both cubic systems and both odd reflection minors verified.')


if __name__ == '__main__':
    main()
