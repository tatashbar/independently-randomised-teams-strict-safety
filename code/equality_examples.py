#!/usr/bin/env python3
"""Exact check of two IRATL strict-safety equality examples (stdlib only).

Two independent coalition members each choose X or W. A public-state-only
adversary chooses A or B concurrently. All computations use Fraction.
The rank computation quantifies over the full (real) product-mixing domain for
these instances, which reduces exactly to the interval p=Pr(XX) in [0,1].
It is NOT a general real-quantifier-elimination/rank solver.
"""

from fractions import Fraction as F
from itertools import combinations, product

ZERO, ONE = F(0), F(1)
RISK = F(2, 5)
THRESHOLD = ONE - RISK
LIVE = ("s", "f")
TERM = ("bad", "good")
STATES = LIVE + TERM
D = frozenset(TERM)
VALUES = {"s": RISK, "f": RISK, "bad": ONE, "good": ZERO}


def literal_row(state, acts, adversary):
    """Literal four-profile independent-team game."""
    assert len(acts) == 2 and set(acts) <= {"W", "X"}
    both = acts == ("X", "X")
    if adversary == "A" and not both:
        return {state: ONE}
    if adversary == "B" and both and state == "s":
        return {"good": ONE}
    return {"bad": RISK, "good": THRESHOLD}


def mixed_row(state, adversary, w1, w2):
    out = {s: ZERO for s in STATES}
    for a1, a2 in product(("W", "X"), repeat=2):
        prob = (w1 if a1 == "X" else 1 - w1) * (w2 if a2 == "X" else 1 - w2)
        for t, z in literal_row(state, (a1, a2), adversary).items():
            out[t] += prob * z
    assert sum(out.values()) == ONE
    return out


def affine_y(state, adversary, weights):
    """Return constant/body coefficients of E[weights(next)] in p=Pr(XX)."""
    end = [sum(weights[t] * v for t, v in
               literal_row(state, acts, adversary).items())
           for acts in (("W", "W"), ("X", "X"))]
    return end[0], end[1] - end[0]


def affine_set(state, adversary, target):
    return affine_y(state, adversary, {s: F(s in target) for s in STATES})


def eval_line(line, x):
    return line[0] + line[1] * x


def root_on_unit_interval(line):
    a, b = line
    if b:
        x = -a / b
        if ZERO <= x <= ONE:
            return [x]
    return []


def guaranteed_progress(state, Y, U):
    """Compute inf of the best tight Y-preserving progress over all products.

    Piecewise-affine rational arrangement after reducing the actual product
    law to p in [0,1]. Check open-interval infima separately from endpoint
    values, where a new opponent reply may suddenly become tight.
    """
    replies = []
    breaks = {ZERO, ONE}
    for b in ("A", "B"):
        ach = affine_y(state, b, VALUES)
        tight = (ach[0] - VALUES[state], ach[1])
        leak = affine_set(state, b, set(STATES) - set(Y))
        prog = affine_set(state, b, U)
        replies.append((tight, leak, prog))
        breaks.update(root_on_unit_interval(tight))
        breaks.update(root_on_unit_interval(leak))
    for (_, _, (a, b)), (_, _, (c, d)) in combinations(replies, 2):
        breaks.update(root_on_unit_interval((a - c, b - d)))
    grid = sorted(breaks)

    def valid_progress(x):
        if not all(eval_line(tight, x) <= ZERO for tight, _, _ in replies):
            return None
        return [prog for tight, leak, prog in replies
                if eval_line(tight, x) == ZERO and eval_line(leak, x) == ZERO]

    candidates = []
    for x in grid:
        options = valid_progress(x)
        if options is not None:
            candidates.append(max([eval_line(line, x) for line in options], default=ZERO))
    for a, b in zip(grid, grid[1:]):
        options = valid_progress((a + b) / 2)
        if options is not None:
            for x in (a, b):
                candidates.append(max([eval_line(line, x) for line in options], default=ZERO))
    assert candidates
    return min(candidates)


def strict_safety_equality_kernel():
    Y = frozenset(STATES)
    while True:
        U = frozenset()
        while True:
            next_U = D | frozenset(s for s in Y - D
                                   if guaranteed_progress(s, Y, U) > ZERO)
            assert U <= next_U <= Y
            if U == next_U:
                break
            U = next_U
        if Y == U:
            return Y
        Y = U


def failure_by_cutoff(probs, cutoff):
    """A before cutoff; choose B on the first live stage at index cutoff."""
    live, bad = ONE, ZERO
    for p in probs[:cutoff]:
        bad += live * p * RISK
        live *= 1 - p
    return bad + live * (1 - probs[cutoff]) * RISK


def check_probability_identities():
    # The scalar p covers every REAL value in [0,1] via team product (p,1);
    # these exact product-law checks are additional regression samples.
    for s, b, x, y in product(LIVE, ("A", "B"),
                               (ZERO, F(2, 7), ONE), (ZERO, F(3, 8), ONE)):
        row = mixed_row(s, b, x, y)
        for t in STATES:
            assert row[t] == eval_line(affine_set(s, b, {t}), x * y)
    # For arbitrary p_n the expression RISK*(1-S_n*p_n) follows
    # analytically from S_{n+1}=(1-p_n)S_n; these finite prefixes check it.
    alph = (ZERO, F(1, 41), F(2, 3), ONE)
    for seq in product(alph, repeat=4):
        live, weights = ONE, ZERO
        for n, p in enumerate(seq):
            assert failure_by_cutoff(seq, n) == RISK * (1 - live * p)
            weights += live * p
            live *= 1 - p
            assert weights + live == ONE
    # p_n=(2^(-n-1))^2 from actual independent probabilities.
    sched = [F(1, 4**(n + 1)) for n in range(24)]
    live = ONE
    last = ZERO
    for n, p in enumerate(sched):
        assert p > ZERO
        fail = failure_by_cutoff(sched, n)
        assert last < fail < RISK
        last = fail
        live *= 1-p
        assert live >= 1 - F(1, 3)
    # The remaining geometric series is exact for every checked truncation.
    assert sum(sched) + F(1, 3 * 4**len(sched)) == F(1, 3)
    # Finite-controller proof only needs a positive cycle product <1,
    # or a zero-q node where B is tight. Check representative entire cycles.
    for k in range(1, 6):
        for cycle in product((ZERO, F(1, 19), F(2, 5)), repeat=k):
            if ZERO in cycle:
                assert failure_by_cutoff(cycle, cycle.index(ZERO)) == RISK
            else:
                residue = ONE
                for p in cycle:
                    residue *= 1-p
                assert ZERO < residue < ONE
    assert 1 - RISK == THRESHOLD


def main():
    check_probability_identities()
    # At p>0 only A tight in s; progress p->0 has zero inf, though at p=0
    # B tight has full progress. f has full progress via B for every p.
    assert guaranteed_progress("s", frozenset(STATES), D) == ZERO
    assert guaranteed_progress("f", frozenset(STATES), D) == ONE
    W = strict_safety_equality_kernel()
    assert W == D | {"f"}
    # Both value facts follow from opponent A then one-shot B, and all b
    # having E[m(next)]<=m. The printed classification is strict equality.
    print("PASS strict safety >3/5 at s: m=2/5, pointwise yes, infinite public memory")
    print("PASS strict safety >3/5 at f: m=2/5, no; weak >=3/5 yes at both")
    print("PASS exact real-p rank test: W = {bad, f, good}")
    print("Finite-prefix/controller regressions + analytic limit proofs; not general QE")


if __name__ == "__main__":
    main()
