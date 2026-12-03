"""Replay the coordinate constructions for even queen domination sequence values.

The default run checks the repository witnesses at 124, 128 and 240, the
post-submission ordinary and independent placements, and four odd predecessors.
To also replay the independent constructions from published placements, supply:

  --neuhaus-dir   phd_thesis_appendix/ from stefanneuhaus/queens-domination-solutions
                  at d0773ff20979af17d78cc2180bf219f96196f278
  --kong-json     data/q221_111_queens.json from YixiangKong/q221-queen-domination
                  at db39360417574c8ff1b3dc39952a7740a35b408f
"""

import argparse
import json
import re
from itertools import product
from pathlib import Path

from check_q238_witness import check_board


DATA = Path(__file__).resolve().parents[2] / "data/frame"


def read_placement(n, size, *, independent=False):
    prefix = "independent_" if independent else ""
    data = json.loads((DATA / f"q{n}_{prefix}{size}.json").read_text())
    if independent and data["independent"] is not True:
        raise ValueError(f"Unexpected independence metadata for Q{n}")
    if (data["n"], data["size"]) != (n, size):
        raise ValueError(f"Unexpected Q{n} witness metadata")
    return [tuple(p) for p in data["set_col_row"]]


def attacks(p, q):
    x, y = p
    a, b = q
    return x == a or y == b or abs(x - a) == abs(y - b)


def holes(interval, queens):
    return {p for p in product(interval, repeat=2)
            if not any(attacks(p, q) for q in queens)}


def check_local():
    q124 = read_placement(124, 63)
    check_board(124, q124, 63)
    seed = [(x - 60, y - 60) for x, y in q124]
    first, second = (62, -38), (32, 62)
    seed.remove(first)
    seed.remove(second)
    missing = holes(range(-60, 64), seed)
    first_covers = {p for p in missing if attacks(p, first)}
    second_covers = {p for p in missing if attacks(p, second)}
    if (len(missing), len(first_covers), len(second_covers)) != (132, 66, 66):
        raise ValueError("Incorrect hole counts in the Q124 construction")
    if first_covers | second_covers != missing:
        raise ValueError("The two added queens leave a hole on Q124")

    q128 = read_placement(128, 65)
    check_board(128, q128, 65)
    spliced = [(x - 64, y - 64) for x, y in q128]
    spliced.remove((13, 15))
    missing = holes(range(-64, 64), spliced)
    difference = {(x, y) for x, y in missing if y - x == 2}
    diagonal_sum = {(x, y) for x, y in missing if x + y == 28}
    if (len(missing), len(difference), len(diagonal_sum)) != (49, 14, 36):
        raise ValueError("Incorrect hole counts in the Q128 construction")
    if difference | diagonal_sum != missing:
        raise ValueError("A Q128 hole lies outside the two specified diagonals")

    for n in (136, 148, 152, 156, 168, 172, 180, 188, 192, 196,
              200, 202, 204, 206, 208, 210, 212, 216, 218, 224,
              226, 228, 230, 232, 234, 236):
        size = n // 2 + 1
        queens = read_placement(n, size)
        check_board(n, queens, size)
        if n in (202, 226, 230, 234):
            queens.remove((n - 1, n - 1))
            check_board(n - 1, queens, size - 1)

    q238 = read_placement(238, 119)
    check_board(240, [*q238, (238, 238), (239, 239)], 121)


def check_independent(n, first, queens):
    shifted = [(x - first, y - first) for x, y in queens]
    check_board(n, shifted, n // 2 + 1)
    for labels in zip(*[(x, y, y - x, y + x) for x, y in shifted]):
        if len(set(labels)) != len(shifted):
            raise ValueError(f"Attacking queens in the Q{n} construction")
    print(f"Q{n}: all four line families have {len(shifted)} distinct labels.")


def check_post_submission_independent():
    # The submitted paper supplies these ten independent upper bounds separately.
    published = {140, 144, 146, 160, 162, 176, 178, 220, 222, 238}
    for n in range(122, 241, 2):
        if n not in published:
            queens = read_placement(n, n // 2 + 1, independent=True)
            check_independent(n, 0, queens)


def neuhaus_placement(directory, number):
    path, = directory.glob(f"appendix_{number:02d}_q*.txt")
    contents = path.read_text()
    order = int(re.search(r"^dim (\d+) \d+", contents, re.MULTILINE)[1])
    half = (order - 1) // 2
    pairs = re.findall(r"^\((\d+),\s*(\d+)\)\s*$", contents, re.MULTILINE)
    # The files give (row, column). The thesis and paper use centred (column, row).
    return [(int(column) - half, int(row) - half) for row, column in pairs]


def check_neuhaus(directory):
    q124 = neuhaus_placement(directory, 8) + [(62, -38), (32, 62)]
    if sorted((x + 60, y + 60) for x, y in q124) != sorted(read_placement(124, 63)):
        raise ValueError("Q124 does not reproduce from Neuhaus placement 8")

    # Each row gives the board order, source placement, interval start and changes.
    for n, number, first, removed, added in (
        (140, 12, -69, [(-70, -70)], [(-69, -69)]),
        (144, 14, -71, [], []),
        (146, 14, -72, [(2, 2)], [(73, 73), (72, -68)]),
        (160, 18, -79, [], []),
        (162, 18, -80, [(14, 14)], [(81, 81), (80, -52)]),
        (176, 23, -87, [], []),
        (178, 23, -88, [(6, 6)], [(89, 89), (88, -76)]),
    ):
        queens = neuhaus_placement(directory, number)
        for point in removed:
            queens.remove(point)
        check_independent(n, first, queens + added)


def check_kong(path):
    queens = [tuple(p) for p in json.loads(path.read_text())["queens"]]
    check_independent(220, -109, queens)
    queens.remove((4, 4))
    queens.append((111, 111))
    missing = holes(range(-110, 112), queens)
    if len(missing) != 20 or any(x + y != 8 for x, y in missing):
        raise ValueError("Incorrect uncovered squares in the Q222 construction")
    check_independent(222, -110, queens + [(92, -84)])


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--neuhaus-dir", type=Path, help="Neuhaus's Appendix B coordinate directory")
    parser.add_argument("--kong-json", type=Path, help="Kong's published Q221 coordinate JSON")
    args = parser.parse_args()
    check_local()
    check_post_submission_independent()
    if args.neuhaus_dir:
        check_neuhaus(args.neuhaus_dir)
    if args.kong_json:
        check_kong(args.kong_json)


if __name__ == "__main__":
    main()
