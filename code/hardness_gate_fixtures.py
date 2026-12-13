#!/usr/bin/env python3
"""Exact gate reduction fixtures for pointwise strict safety at value equality.

Only the Python stdlib is required. This checks fixed rational D/D' instances,
their literal product matrices and a global algebraic feasibility certificate
for these two systems. It is neither a general ETR solver nor a general
game solver. Infinite-run conclusions use the analytic gate proof.
"""

from fractions import Fraction as F
from itertools import product

R = F(2, 5)
SAFETY = 1 - R
EXIT = F(1, 2)
SCALE = F(1, 10)
FEASIBLE = F(1, 4)     # D
INFEASIBLE = F(1, 2)   # D'


def residual(target, bi, dj):
    return (bi - dj, bi - F(1, 2), bi * dj - target)


def row(target, opp, left, right):
    """Literal distribution in order (live, bad, good).
    left in {W, 0, 1}; right in {0, 1}; constraints are (index, sign).
    """
    if opp == "A":
        return (1, 0, 0) if left == "W" else (0, R, 1-R)
    if opp == "B":
        return (0, R, 1-R) if left == "W" else (0, 0, 1)
    if left == "W":
        return (1, 0, 0)
    k, sign = opp
    bad = EXIT * R + SCALE * sign * residual(target, F(left), F(right))[k]
    return (1-EXIT, bad, EXIT-bad)


def mix(target, opp, y, p, q):
    """Team 1 uses W with 1-y and conditional feature-1 probability p.
    Team 2 independently uses feature-1 probability q.
    """
    left = {"W": 1-y, 0: y*(1-p), 1: y*p}
    right = {0: 1-q, 1: q}
    return tuple(sum(left[i] * right[j] * row(target, opp, i, j)[k]
                     for i, j in product(left, right)) for k in range(3))


def hazard_drift(dist):
    live, bad, good = dist
    assert live >= 0 and bad >= 0 and good >= 0 and live + bad + good == 1
    return live * R + bad - R


def check_matrix_encoding():
    constraints = tuple(product(range(3), (-1, 1)))
    for target, opp, i, j in product((FEASIBLE, INFEASIBLE),
                                     ("A", "B") + constraints, ("W", 0, 1), (0, 1)):
        hazard_drift(row(target, opp, i, j))
    grid = (F(0), F(1, 5), F(1, 2), F(2, 3), F(1))
    for target, y, p, q in product((FEASIBLE, INFEASIBLE), grid, grid, grid):
        assert hazard_drift(mix(target, "A", y, p, q)) == 0
        assert hazard_drift(mix(target, "B", y, p, q)) == -R*y
        for k, sign in constraints:
            assert hazard_drift(mix(target, (k, sign), y, p, q)) == (
                SCALE * y * sign * residual(target, p, q)[k])


def check_global_feasibility():
    mid = F(1, 2)
    assert residual(FEASIBLE, mid, mid) == (0, 0, 0)
    # The first two paired inequalities force p=q=1/2 over all reals.
    # D' also has a uniform quantitative violation: if the first two
    # residuals have magnitude <= 1/20, p <= 11/20 and q <= 3/5.
    # Therefore the product residual magnitude is >= 17/100 > 1/20.
    eps = F(1, 20)
    max_pq = (mid + eps) * (mid + 2*eps)
    assert max_pq == F(33, 100) and INFEASIBLE - max_pq == F(17, 100) > eps
    assert residual(INFEASIBLE, mid, mid) == (0, 0, -F(1, 4))
    for y in (F(1, 97), F(1, 3), F(1)):
        assert all(hazard_drift(mix(FEASIBLE, (k, s), y, mid, mid)) == 0
                   for k, s in product(range(3), (-1, 1)))
        assert hazard_drift(mix(INFEASIBLE, (2, -1), y, mid, mid)) == SCALE*y/4


def check_gate_limits():
    # A up to date n, then B: bad prob R*(1-S_n*y_n).
    # Analytic identity, checked with exact fractions for arbitrary prefixes.
    for ys in product((F(0), F(1, 17), F(4, 5), F(1)), repeat=4):
        survive, bad, hits = F(1), F(0), F(0)
        for y in ys:
            assert bad + survive*(1-y)*R == R*(1-survive*y)
            hits += survive*y
            bad += survive*y*R
            survive *= 1-y
            assert hits + survive == 1
    # Feasible infinite honest schedule uses positive y_n with total 1/2;
    # no-B run survives positively and any B used on a live node is slack.
    ys = [F(1, 2**(n+2)) for n in range(20)]
    assert sum(ys) + F(1, 2**(len(ys)+1)) == F(1, 2)
    assert all(y > 0 for y in ys)
    assert SAFETY == F(3, 5)


def check_shared_control():
    # Optional distinction: conditionally on the active gate, a shared
    # lottery (00 or 11 equiprobably) matches both marginals and pq=1/2.
    # Independent marginals (1/2,1/2) would instead give pq=1/4.
    for k, sign in product(range(3), (-1, 1)):
        pred0 = hazard_drift(row(INFEASIBLE, (k, sign), 0, 0))
        pred1 = hazard_drift(row(INFEASIBLE, (k, sign), 1, 1))
        assert (pred0 + pred1) / 2 == 0


def main():
    check_matrix_encoding()
    check_global_feasibility()
    check_gate_limits()
    check_shared_control()
    print("PASS exact literal gated matrices, product activation and m=2/5 identities")
    print("PASS D: active feature equations feasible at p=q=1/2; strict safety >3/5")
    print("PASS D': product equations infeasible; max absolute residual >1/20; strict safety fails")
    print("PASS D' contrast: conditional shared (00,11) lottery satisfies same constraints")
    print("Analytic gate proof for infinite play; exact worked fixtures, not general ETR solver")


if __name__ == "__main__":
    main()
