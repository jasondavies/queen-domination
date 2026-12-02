"""Check the low-degree binomial comparisons for grid reflections over Q(T)."""

from sympy.polys.matrices import DomainMatrix

from check_odd_half_moments import FIELD, T, coefficient


def transpose_coefficients(half, parity, offset, degree):
    """Coefficients of the changes in column, row and difference moments."""
    column = coefficient(half, parity, offset + degree, 0, 0)
    row = coefficient(half, parity, offset, 0, 0)
    difference = -coefficient(half, parity, offset, degree, 0)
    return column, row, difference


def main():
    # Columns of the cubic transpose system are H, L, u, v.
    rows = []
    for offset in (0, -1):
        column, row, difference = transpose_coefficients(T, 0, offset, 3)
        rows.append([column, -row, difference, 0])
    column, row, difference = transpose_coefficients(T, 1, -1, 3)
    rows.append([column - row, 0, 0, difference])
    column, row, difference = transpose_coefficients(2*T, 1, -1, 3)
    rows.append([column - row, column - row, difference, difference])
    assert DomainMatrix.from_list(rows, FIELD).det() == -3*T**2/(2*(2*T-1)**2*(4*T-1))

    # On the odd high square the fifth-degree rows at j=g-2,g-4 have c_j=0.
    rows = []
    for offset in (-2, -4):
        column, row, difference = transpose_coefficients(T, 1, offset, 5)
        assert row == 0
        rows.append([column, difference])
    assert DomainMatrix.from_list(rows, FIELD).det() == -5*T*(T+1)/(2*(2*T-1)*(2*T-3)*(T+2))

    # On the wide rectangle compare f and the shifted c at j=g+1,g-1, for r=3.
    assert coefficient(T, 0, 1, 3, 0)/coefficient(T, 0, -1, 3, 0) == -(T-3)/T
    assert coefficient(T, 0, 4, 0, 0)/coefficient(T, 0, 2, 0, 0) == -(T-1)/(T+2)

    # On the centred even square compare the fifth-degree ratios at the two reversed even indices.
    def ratio(offset):
        return coefficient(T, 0, offset, 5, 0)/coefficient(T, 0, offset, 0, 0)

    assert ratio(-2) - ratio(-4) == 5*(T+1)*(2*T+1)/(4*(T-1)*(2*T-3)*(2*T-1))
    print("Reflection determinants and coefficient ratios verified over Q(T).")


if __name__ == "__main__":
    main()
