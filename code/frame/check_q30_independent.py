"""Check Q30 independent or bichromatic half-size covers with fresh DRAT proofs.

An independent placement has zero deficit in all four directions. If its
empty-line frame is nonsquare, its long span is 2 mod 4 by the odd-k side
identity in paper/even-frame-interpolation.md. Square frames are unrestricted.
Build the pinned tools with scripts/get_tools.sh and run with the repo venv.
Use --bichromatic to allow attacking queens and require both colours. The
interpolation exclusions apply before this additional colour requirement.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from even_census import canonical_surviving_even
from even_enc_opt import build_even_opt
from check_even_frame_interpolation import excluded


TOOLS = Path(__file__).resolve().parents[2] / 'tools'


def allowed_span(case):
    ml, mr, mb, mt = case[:4]
    w, h = 29-ml-mr, 29-mb-mt
    return w == h or max(w, h) % 4 == 2


def mixed_formula(base, formula):
    """Append one positive disjunction over the queen variables of each colour."""
    header, body = formula.split(b'\n', 1)
    p, cnf, variables, count = header.split()
    clauses = []
    for parity in (0, 1):
        literals = [str(base.q[x][y]) for x in range(30) for y in range(30)
                    if (x+y) % 2 == parity]
        clauses.append((' '.join(literals) + ' 0\n').encode())
    return b' '.join((p, cnf, variables, str(int(count)+2).encode())) + b'\n' + body + b''.join(clauses)


def verify(case, data):
    with TemporaryDirectory() as tmp:
        cnf = Path(tmp) / 'case.cnf'
        proof = Path(tmp) / 'case.drat'
        cnf.write_bytes(data)
        solver = subprocess.run([TOOLS/'cadical', '-q', cnf, proof], capture_output=True)
        if solver.returncode != 20:
            raise RuntimeError(f'Expected UNSAT for {case}, solver status {solver.returncode}')
        checker = subprocess.run([TOOLS/'drat-trim', cnf, proof, '-w'], capture_output=True)
        # The pinned drat-trim also emits VERIFIED for a contradiction found
        # during parsing, where its process status is 1.
        if checker.returncode not in (0, 1) or b's VERIFIED' not in checker.stdout.splitlines():
            raise RuntimeError(f'DRAT verification failed for {case}')
        return proof.stat().st_size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--bichromatic', action='store_true')
    args = parser.parse_args()
    roots = canonical_surviving_even(30)
    if args.bichromatic:
        selected = [c for c in roots if not excluded(15, c[4:]) and allowed_span(c)]
        counts = (2070, 366)
    else:
        roots = [c for c in roots if c[4:] == (0, 0, 0, 0)]
        selected = [c for c in roots if allowed_span(c)]
        counts = (625, 161)
    if (len(roots), len(selected)) != counts:
        raise RuntimeError('Unexpected Q30 census counts')
    digest = sha256()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        jobs = []
        for case in selected:
            base, formula, _ = build_even_opt(30, case)
            if args.bichromatic:
                formula = mixed_formula(base, formula)
            digest.update(sha256(formula).digest())
            jobs.append(pool.submit(verify, case, formula))
        total_proof_bytes = sum(job.result() for job in jobs)
    print(f'{len(selected)} frames DRAT verified, {total_proof_bytes} proof bytes.')
    print(f'SHA-256 of concatenated binary CNF digests: {digest.hexdigest()}')


if __name__ == '__main__':
    main()
