"""Replay the radius-pair exclusions at Q88, Q104 and Q120. Requires PySAT."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[2] / 'tools'


def require_weight(cnf, pool, weights, target):
    """Add weighted selected bits using full adders, fixing the exact result."""
    columns = defaultdict(list)
    for literal, weight in weights:
        for bit in range(weight.bit_length()):
            if (weight >> bit) & 1:
                columns[bit].append(literal)

    bit = 0
    while bit <= max(columns, default=-1) or target >> bit:
        terms = columns[bit]
        while len(terms) > 1:
            inputs = terms[:3]
            del terms[:len(inputs)]
            digit, carry = pool.id(), pool.id()
            for values in product((0, 1), repeat=len(inputs)):
                condition = [-lit if val else lit for lit, val in zip(inputs, values)]
                total = sum(values)
                cnf.append(condition + [digit if total % 2 else -digit])
                cnf.append(condition + [carry if total >= 2 else -carry])
            terms.append(digit)
            columns[bit+1].append(carry)
        wanted = (target >> bit) & 1
        if terms:
            cnf.append([terms[0] if wanted else -terms[0]])
        elif wanted:
            cnf.append([])
        bit += 1


def formula(n, a, b):
    """a,b are the odd doubled column and row radii, with a >= b."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool

    m, h = n//4, n//8
    gap, end = (a-b)//2, (a+b)//2
    indices = range(gap, end)
    cnf, pool = CNF(), IDPool()
    selected = {p: pool.id(('label', p)) for p in indices}
    cnf.append([selected[gap]])

    def exactly_h(literals):
        cnf.extend(CardEnc.equals(literals, h, vpool=pool, encoding=EncType.totalizer).clauses)

    for parity in (0, 1):
        exactly_h([selected[p] for p in indices if p % 2 == parity])

    xs = {p: a if p == gap else 2*p-b for p in indices}
    ys = {p: 2*p-a for p in indices}
    for axis in (xs, ys):
        by_radius, by_residue = defaultdict(list), [[] for _ in range(4)]
        for p, coordinate in axis.items():
            rad, lit = abs(coordinate), selected[p]
            by_radius[rad].append(lit)
            if rad > n-1:
                cnf.append([-lit])
            for raw in ((n-1-rad)//2, (n-1+rad)//2):
                by_residue[raw % 4].append(lit)
        for literals in by_radius.values():
            cnf.extend([-u, -v] for u, v in combinations(literals, 2))
        for group in by_residue:
            exactly_h(group)

    for p in indices:
        for q in indices:
            options = {abs(xs[p]-ys[q])//2, abs(xs[p]+ys[q])//2}
            if p in options or q in options:
                continue
            cnf.append([-selected[p], -selected[q],
                        *[selected[z] for z in sorted(options) if z in selected]])

    # Both axes use m radii. The physical square-sum identity gives this
    # positive weighted sum, including zero as an index in the equal-span case.
    costs = {p: 4*p*p+xs[p]**2+ys[p]**2 for p in indices}
    base = min(costs.values())
    target = n*(n*n-1)//3-m*base
    divisor = gcd(*(w-base for w in costs.values()))
    if target < 0 or (divisor and target % divisor):
        cnf.append([])
    elif divisor:
        require_weight(cnf, pool, [(selected[p], (costs[p]-base)//divisor) for p in indices],
                       target//divisor)
    elif target:
        cnf.append([])
    return cnf


def replay(case):
    n, a, b = case
    with TemporaryDirectory() as temporary:
        cnf = Path(temporary)/'frame.cnf'
        proof = Path(temporary)/'frame.drat'
        formula(n, a, b).to_file(str(cnf))
        digest = sha256(cnf.read_bytes()).digest()
        solved = subprocess.run([TOOLS/'cadical', '-q', cnf, proof], capture_output=True)
        if solved.returncode != 20:
            raise ValueError(f'Expected UNSAT at {case}, status {solved.returncode}')
        checked = subprocess.run([TOOLS/'drat-trim', cnf, proof, '-w'], capture_output=True)
        if checked.returncode not in (0, 1) or b's VERIFIED' not in checked.stdout.splitlines():
            raise ValueError(f'DRAT verification failed at {case}')
        return digest, proof.stat().st_size


def residue_gaps(h, equal):
    """Possible (a-b)/2 mod 4 from residue counts and the energy mod 32."""
    allowed = set()
    n = 8*h
    for a in range(1, 16, 2):
        for b in ([a] if equal else range(1, 16, 2)):
            gap = (a-b)//2
            for n0 in ([(h+1)//2] if equal else [(h-1)//2, (h+1)//2]):
                counts = [n0, 0, h-n0, 0]
                for r in (0,2):
                    counts[(a-r) % 4] = h-counts[r]
                def axis_counts(top):
                    result = [0]*4
                    for r, number in enumerate(counts):
                        v = 2*r-top
                        for raw in ((n-1-v)//2, (n-1+v)//2):
                            result[raw % 4] += number
                    return result
                columns = axis_counts(b)
                correction = 0
                if not equal:
                    old = 2*gap-b
                    for sign in (-1,1):
                        columns[((n-1+sign*old)//2) % 4] -= 1
                        columns[((n-1+sign*a)//2) % 4] += 1
                    correction = a*a-old*old
                if columns != [h]*4:
                    continue
                energy = correction + sum(c*(4*r*r+(2*r-a)**2+(2*r-b)**2)
                                          for r,c in enumerate(counts))
                if (n*(n*n-1)//3-energy) % 32 == 0:
                    allowed.add(gap % 4)
    return allowed


def check_residues():
    for h in (9,11,13,15):
        assert residue_gaps(h, True) == ({0} if h % 4 == 3 else set())
        assert residue_gaps(h, False) == {0,2}
    print('Residue obstruction verified for every odd h.')



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--orders', nargs='+', type=int, default=(88, 104, 120))
    parser.add_argument('--workers', type=int, default=3)
    parser.add_argument('--residues-only', action='store_true')
    args = parser.parse_args()
    check_residues()
    if args.residues_only:
        return
    for n in args.orders:
        if n < 40 or n % 16 != 8:
            parser.error('expected an order of 8 modulo 16, at least 40')
        radii = range(n//2-1, n, 2)
        cases = [(n, a, b) for a in radii for b in radii if b <= a]
        digest = sha256()
        total_proof_bytes = 0
        with ProcessPoolExecutor(args.workers) as executor:
            for cnf_digest, proof_bytes in executor.map(replay, cases):
                digest.update(cnf_digest)
                total_proof_bytes += proof_bytes
        print(f'Q{n}: {len(cases)} proofs DRAT verified; aggregate CNF SHA-256 {digest.hexdigest()}; '
              f'{total_proof_bytes} proof bytes.', flush=True)


if __name__ == '__main__':
    main()
