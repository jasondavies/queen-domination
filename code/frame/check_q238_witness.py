"""Verify the Q238 half-size witness directly. Add --neighbors to check Q237 and Q239."""

import argparse
import json
from itertools import combinations
from pathlib import Path


INDEPENDENT = Path(__file__).resolve().parents[2] / "data/frame/q238_independent_120.json"
WITNESS = Path(__file__).resolve().parents[2] / "data/frame/q238_119.json"


def check_board(n, queens, expected_size):
    if len(queens) != expected_size or len(set(queens)) != expected_size:
        raise ValueError(f"Q{n} needs {expected_size} distinct witness coordinates")
    if any(type(v) is not int or not 0 <= v < n for queen in queens for v in queen):
        raise ValueError(f"Invalid coordinate on Q{n}")
    for x in range(n):
        for y in range(n):
            if not any(x == a or y == b or abs(x-a) == abs(y-b) for a, b in queens):
                raise ValueError(f"Q{n} has an uncovered square at {(x, y)}")
    print(f"Q{n}: {len(queens)} queens cover all {n*n} squares.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--neighbors", action="store_true")
    args = parser.parse_args()
    data = json.loads(WITNESS.read_text())
    queens = [tuple(point) for point in data["set_col_row"]]
    if (data["n"], data["size"], data["dominating"]) != (238, 119, True):
        raise ValueError("Unexpected Q238 witness metadata")
    check_board(238, queens, 119)

    colors = sorted({(x+y) % 2 for x, y in queens})
    if colors != [0] or colors != data["monochromatic_parity"]:
        raise ValueError("Incorrect witness colour")
    attacks = [(a, b) for a, b in combinations(queens, 2)
               if a[0] == b[0] or a[1] == b[1] or abs(a[0]-b[0]) == abs(a[1]-b[1])]
    if len(attacks) != 1 or data["independent"] is not False:
        raise ValueError("Expected exactly one attacking pair in the Q238 witness")
    print(f"All queens have even square colour. The sole attacking pair is {attacks[0]}.")

    independent_data = json.loads(INDEPENDENT.read_text())
    independent = [tuple(point) for point in independent_data["set_col_row"]]
    if (independent_data["n"], independent_data["size"], independent_data["dominating"],
            independent_data["independent"]) != (238, 120, True, True):
        raise ValueError("Unexpected independent Q238 witness metadata")
    check_board(238, independent, 120)
    if (independent_data["monochromatic_parity"] != [0]
            or any((x+y) % 2 for x, y in independent)):
        raise ValueError("Incorrect independent witness colour")
    for labels in zip(*[(x, y, y-x, x+y) for x, y in independent]):
        if len(set(labels)) != len(independent):
            raise ValueError("Attacking queens in the independent witness")
    print("All 120 queens have even square colour and are pairwise nonattacking.")

    if args.neighbors:
        check_board(237, [(x-1, y-1) for x, y in queens], 119)
        check_board(239, queens + [(238, 238)], 120)


if __name__ == "__main__":
    main()
