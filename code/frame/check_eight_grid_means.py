"""Verify the cubic first-moment obstruction for four equal even grids."""
import sympy as sp

from check_odd_half_moments import FIELD, T, coefficient


def functional(rows, weight, multiplier_x, half=T):
    series = []
    for index, moments in enumerate(rows):
        sign = 1 if index < 2 else -1
        terms = [sp.Integer(1)]
        for degree in range(1, weight + 1):
            terms.append(sign * sum(
                moments[i-1] * terms[degree-i] for i in range(1, degree+1)
            ) / degree)
        series.append(terms)
    col, row, diff, total = series
    result = 0
    for i in range(weight+1):
        for j in range(weight-i+1):
            for d in range(weight-i-j+1):
                s = weight-i-j-d
                scalar = FIELD.to_sympy(coefficient(half, 0, -1-multiplier_x+i, d, s))
                result += scalar * col[i] * row[j] * diff[d] * total[s]
    return result


def check_cubic():
    t, u, v = sp.symbols('t u v')
    first = [1, -1, t, -t, -(t+1)*u, (1-t)*u, (t-1)*v, (t+1)*v]
    second = sp.symbols('b:8')
    third = sp.symbols('c:8')

    def grid(i, j):
        d = 4 + 2*(i ^ j)
        return [(first[k], second[k], third[k]) for k in (i, j+2, d, d+1)]

    lower = sp.solve([functional(grid(0,j), 2, 0) for j in (0,1)], [second[4], second[6]])
    def contrast(a):
        E = {(i,j): functional(grid(i,j), 3, a) for i in (0,1) for j in (0,1)}
        return E[1,1]-E[0,0]+(-1)**a*(E[0,1]-E[1,0])

    # The third moments and the remaining six free second moments all cancel.
    left = (contrast(1)-t*contrast(0)).subs(lower)
    assert sp.factor(left-2*t*(t-1)*(t+1)*(u-v)*(u+v)) == 0



def check_quartic():
    # In the branch v=-u the four local variances agree unless u=±1.
    t, u = sp.symbols('t u')
    h = FIELD.to_sympy(T)
    P, S = sp.symbols('P S')
    first = (1, -1, t, -t, -(t+1)*u, (1-t)*u, (1-t)*u, -(t+1)*u)
    second = [P, P, P+(t**2-1)/(2*h), P+(t**2-1)/(2*h), *sp.symbols('b4:7'), S]
    third = sp.symbols('c:8')
    fourth = sp.symbols('e:8')

    def equations(colour_grids, weight, moment_rows):
        result = []
        for i, j in colour_grids:
            d = 4+2*(i ^ j)
            sequences = [[row[k] for row in moment_rows] for k in (i, j+2, d, d+1)]
            for a in range(weight-1):
                result.append(functional(sequences, weight, a))
        return result

    cells = [(0,0), (0,1), (1,0), (1,1)]
    second_equations = equations(cells[:2], 2, [first, second])
    lower = sp.solve(second_equations, (second[4], second[6]))
    second = [sp.factor(v.subs(lower)) for v in second]
    # Six cubic equations from the first three local grids, and the two from
    # the full grid, determine all eight third moments after the cubic contrast.
    odd_second = second[5]
    second = [sp.factor(v.subs(odd_second, S-4*t*u**2+4*t-2*t/h)) for v in second]
    moments = [first, second, third]
    cube = equations(cells[:3], 3, moments)
    # Only the contrast between the two odd-colour grids is needed at weight four.
    quartic = equations(cells[1:3], 4, [*moments, fourth])
    difference = quartic[3]-quartic[0]
    # Its dependence on third moments lies in the span of the six local cubic equations.
    C = sp.Matrix(cube).jacobian(third)
    V = sp.Matrix([difference]).jacobian(third)
    multipliers = sp.linsolve((C.T, V.T))
    weights = next(iter(multipliers))
    residual = difference-sum(k*e for k,e in zip(weights, cube))
    assert sp.factor(residual+2*t*u*(t*t-1)*(u*u-1)/h) == 0


if __name__ == '__main__':
    check_cubic()
    check_quartic()
    print('Four-grid cubic and quartic mean obstructions verified over Q(m/2).')
