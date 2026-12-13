#!/usr/bin/env python3
"""Rebuild of the P^ER lower-bound game of Theorem 17 of the text
for a toy sequential quadratic instance, with the
actual two-member product team, exact transition rows, and z3 as the
one-step oracle  'exists product (p,q) with min_b P(next in Sat Phi_k) >= 1/2'.

Toy questions (variables in [0,1], scaled by K=2 into simplex coordinates
p_u, p_x, slack; q is the copy):
  question 1: exists x: x*x = 1/4                       -> b1 = 1
  question 2: exists u,x: u = b1, x*x = u/2              -> b2 = 1 (irrational witness 1/sqrt2)
  question 3: exists u,x: u = b2, x*x + u = 1/2          -> b3 = 0
  question 4: exists u,x: u = b3, x + u = 1/2, x*u = 0   -> b4 = 1
Formula Phi_0 = atom T0, Phi_{k+1} = not <<C>>^ind_{>=1/2} next Phi_k.
Claim (proof of Theorem 17): s_i^- has truth not b_i for k >= 2i-1, s_i^+ has b_i for k >= 2i.
"""
from fractions import Fraction as F
from itertools import product
import random
import z3

K = 2
D = 3          # coordinates: 0 = u, 1 = x, 2 = slack
U, X = 0, 1
ETA = F(1, 16)


def zero():
    return [[F(0)] * D for _ in range(D)]


def const(c):
    return [[F(c)] * D for _ in range(D)]


def lin(i, a):          # a * (K p_i) * sum q
    M = zero()
    for j in range(D):
        M[i][j] += a * K
    return M


def linq(i, a):         # a * sum p * (K q_i)
    M = zero()
    for j in range(D):
        M[j][i] += a * K
    return M


def prod_(i, j, a):     # a * (K p_i)(K q_j)
    M = zero()
    M[i][j] += a * K * K
    return M


def add(*Ms):
    return [[sum(M[i][j] for M in Ms) for j in range(D)] for i in range(D)]


def neg(M):
    return [[-v for v in r] for r in M]


def eq(M):              # equality h = 0 as two checks h >= 0, -h >= 0
    return [M, neg(M)]


COPY = []
for i in range(D - 1):
    COPY += eq(add(lin(i, F(1)), linq(i, F(-1))))
BOUNDS = []
for i in range(D - 1):  # 0 <= var <= 1 :  1 - var >= 0 (var >= 0 automatic)
    BOUNDS.append(add(const(1), lin(i, F(-1))))

# question i: (list of bilinear g >= 0, earlier register index or None)
QUESTIONS = [
    (eq(add(prod_(X, X, F(1)), const(F(-1, 4)))), None),
    (eq(add(prod_(X, X, F(1)), lin(U, F(-1, 2)))), 0),
    (eq(add(prod_(X, X, F(1)), lin(U, F(1)), const(F(-1, 2)))), 1),
    (eq(add(lin(X, F(1)), lin(U, F(1)), const(F(-1, 2)))) + eq(prod_(X, U, F(1))), 2),
]
EXPECTED = [True, True, False, True]
n = len(QUESTIONS)


def rows_for_question(i):
    """List of opponent checks; each check is a function (a1,a2) -> dict dest->prob."""
    gs, reg = QUESTIONS[i]
    checks = []
    for g in gs + COPY + BOUNDS:
        def r(a1, a2, g=g):
            t = F(1, 2) + ETA * g[a1][a2]
            return {'T0': t, 'F0': 1 - t}
        checks.append(r)
    if reg is not None:
        j = reg
        def le(a1, a2):    # u <= b_j : 1/2 - eta*u + eta*1[s_j^+]
            uval = K if a1 == U else 0
            return {'T0': F(1, 2) - ETA * uval, ('+', j): ETA,
                    'F0': F(1, 2) - ETA + ETA * uval}
        def ge(a1, a2):    # u >= b_j : 1/2 - eta + eta*u + eta*1[s_j^-]
            uval = K if a1 == U else 0
            return {'T0': F(1, 2) - ETA + ETA * uval, ('-', j): ETA,
                    'F0': F(1, 2) - ETA * uval}
        checks += [le, ge]
    return checks


def check_rows():
    rng = random.Random(1)
    for i in range(n):
        for chk in rows_for_question(i):
            for a1, a2 in product(range(D), range(D)):
                row = chk(a1, a2)
                assert all(v >= 0 for v in row.values()) and sum(row.values()) == 1
        # success probability under product (p,q) is 1/2 + eta*g(p,q) for plain checks
        gs, reg = QUESTIONS[i]
        allg = gs + COPY + BOUNDS
        chks = rows_for_question(i)
        for _ in range(20):
            p = [F(rng.randint(1, 9)) for _ in range(D)]; p = [v / sum(p) for v in p]
            q = [F(rng.randint(1, 9)) for _ in range(D)]; q = [v / sum(q) for v in q]
            for g, chk in zip(allg, chks):
                succ = sum(p[a] * q[b] * chk(a, b)['T0'] for a in range(D) for b in range(D))
                gv = sum(p[a] * g[a][b] * q[b] for a in range(D) for b in range(D))
                assert succ == F(1, 2) + ETA * gv
    print("all rows are distributions; success = 1/2 + eta*g(p,q) exactly on random products")


def oracle(i, truth):
    """exists (p,q) in simplex^2 with every check success >= 1/2, given truth of states."""
    P = [z3.Real(f"p{a}") for a in range(D)]
    Q = [z3.Real(f"q{a}") for a in range(D)]
    s = z3.Solver()
    s.add(*[v >= 0 for v in P + Q])
    s.add(z3.Sum(P) == 1, z3.Sum(Q) == 1)
    for chk in rows_for_question(i):
        terms = []
        for a, b in product(range(D), range(D)):
            row = chk(a, b)
            mass = sum(v for dest, v in row.items() if truth[dest])
            if mass:
                terms.append(z3.Q(mass.numerator, mass.denominator) * P[a] * Q[b])
        s.add(z3.Sum(terms) * 2 >= 1 if terms else z3.BoolVal(False))
    r = s.check()
    assert r in (z3.sat, z3.unsat)
    return r == z3.sat


def main():
    check_rows()
    # direct sequential answers
    states = ['T0', 'F0'] + [(sg, i) for i in range(n) for sg in '+-']
    truth = {s: (s == 'T0') for s in states}          # Phi_0
    for k in range(0, 2 * n):
        new = {'T0': not truth['F0'], 'F0': not truth['T0']}   # deterministic swap
        for i in range(n):
            new[('+', i)] = not truth[('-', i)]                # s_i^+ -> s_i^-
            new[('-', i)] = not oracle(i, truth)
        truth = new
        kk = k + 1
        line = []
        for i in range(n):
            if kk >= 2 * (i + 1) - 1:
                assert truth[('-', i)] == (not EXPECTED[i]), (kk, i)
            if kk >= 2 * (i + 1):
                assert truth[('+', i)] == EXPECTED[i], (kk, i)
            line.append(f"s{i+1}+={int(truth[('+', i)])} s{i+1}-={int(truth[('-', i)])}")
        assert truth['T0'] and not truth['F0']
        print(f"Phi_{kk}: " + ", ".join(line))
    print("final answer s_n^+ |= Phi_2n :", truth[('+', n - 1)], "expected", EXPECTED[-1])
    print("PASS clock_check")


if __name__ == "__main__":
    main()
