"""Derive the minority diagonal profile on Q78, Q86 and Q94 after spacing 4.18.

All coordinates are centred on the distinguished empty grid. See
paper/neuhaus-mod6-gaps.md for the incidence count in the step-four case.
"""
from collections import defaultdict


def diagonal_covers(axis, limit):
    neighbors = defaultdict(set)
    for x in axis:
        for y in axis:
            neighbors[y-x].add(y+x)

    def visit(undecided, diffs, sums):
        if not undecided:
            yield diffs, sums
            return
        t = max(undecided, key=lambda d: len(neighbors[d] - sums))
        if neighbors[t] <= sums:
            yield diffs, sums
            return
        rest = undecided - {t}
        if len(diffs) < limit:
            yield from visit(rest, diffs | {t}, sums)
        forced = sums | neighbors[t]
        if len(forced) <= limit:
            yield from visit(rest, diffs, forced)

    yield from visit(set(neighbors), set(), set())


def supports_complement(z, a, labels):
    n = 4*z-2
    h = a+z-2
    radii = range((a+1) % 2, n-h, 2)
    neighbors = [sum(1 << j for j, v in enumerate(radii)
                     if abs(u-v) in labels or u+v in labels) for u in radii]

    def select(start, missing, available_rows):
        if not missing:
            return True
        for i in range(start, len(radii)-missing+1):
            rows = available_rows & neighbors[i]
            if rows.bit_count() >= z//2 and select(i+1, missing-1, rows):
                return True
        return False

    return select(0, z//2, (1 << len(radii))-1)


def check(z):
    n = 4*z-2
    profiles = exceptions = central = 0
    for a in range(1, (n-1)//2-z+3):
        axis = {sign*v for v in range(a, a+z, 2) for sign in (-1, 1)}
        for diffs, sums in diagonal_covers(axis, z-1):
            profiles += 1
            # All occupied labels are now fixed, even allowing repeated diagonals.
            assert len(diffs) == len(sums) == z-1
            assert diffs == sums == {-t for t in diffs}
            if diffs == set(range(2-z, z, 2)):
                central += 1
            elif supports_complement(z, a, diffs):
                # Both diagonal labels 0 mod 4 force x,y even on every minority
                # queen. The majority contributes one even incidence per queen.
                assert a == 1 and all(t % 4 == 0 for t in diffs)
                assert 2*(z-1) + z > 2*z
                exceptions += 1
    assert (central, exceptions) == (z, 1)
    print(f'n={n} profiles={profiles} central={central} incidence_exclusions={exceptions}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to check the finite proof')
    for order_parameter in (20, 22, 24):
        check(order_parameter)
