"""Check the exceptional progressions in Neuhaus §4.2 for orders 78, 86, 94.

Enumerate just the six residue-class counts of occupied majority diagonals
and the two residue-class counts of empty rows. See paper/neuhaus-mod6-gaps.md.
"""

from functools import cache
from math import comb


@cache
def covers_grid(differences, sums, columns, rows):
    needed = columns + rows - 2
    degree = differences + sums
    if degree != needed:
        return degree > needed
    power = columns - 1
    coefficient = sum((-1)**i * comb(differences, i) * comb(sums, power-i)
                      for i in range(max(0, power-sums), min(power, differences)+1))
    return coefficient == 0


def minimum_three_lines(n):
    majority = (n+2)//4
    minority = majority-1
    columns = majority//2
    max_residue = (n+5)//6
    best = 2*majority+1

    # Each nonempty grid side has at least minority - ceil(n/6) > 4 elements.
    assert minority-max_residue > 4
    for r1 in range(minority-max_residue, max_residue+1):
        for r5 in range(minority-r1, max_residue+1):
            for d3 in range(majority+1):
                for s3 in range(min(majority+1, best-d3)):
                    # After fixing d3 and s3, the difference and sum splits
                    # are independent. Allocate all remaining slots, including
                    # padding unused capacity outside residue class three.
                    dleft = majority-d3
                    agrees_on_differences = any(
                        covers_grid(dleft-d1, s3, columns, r1) and
                        covers_grid(d1, s3, columns, r5) for d1 in range(dleft+1))
                    if not agrees_on_differences:
                        continue
                    sleft = majority-s3
                    agrees_on_sums = any(
                        covers_grid(d3, s1, columns, r5) and
                        covers_grid(d3, sleft-s1, columns, r1) for s1 in range(sleft+1))
                    if agrees_on_sums:
                        best = min(best, d3+s3)
    return best


if __name__ == '__main__':
    for order in (78, 86, 94):
        lower = minimum_three_lines(order)
        upper = (order+2)//3+7
        print(f'Q{order}: required >= {lower}, available <= {upper}')
        if lower <= upper:
            raise RuntimeError(f'Q{order} survives the residue-grid bound')
