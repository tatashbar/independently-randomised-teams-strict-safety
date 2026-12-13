#!/usr/bin/env python3
"""Rebuild of the safety hardness gadget of Theorem 13 of the text from ETR-INV,
with exact arithmetic.

1. ETR-INV instance -> homogeneous bilinear system p^T G_b q <= 0 over two simplices
   (copies p,q, slack coordinate, paired inequalities for equalities).
2. Check (exactly) that a feasible ETR-INV point gives (p,q) with all g_b <= 0;
   check with z3 (nonlinear real arithmetic) that the bilinear system is
   feasible / infeasible together with the ETR-INV instance.
3. Build the one-live-state game (quiet/active features for member 1,
   features for member 2, replies A, B and one per inequality), check every
   row is a probability distribution, and the exact one-step identities
      drift_A = 0, drift_B = -c*y, drift_b = eta*y*g_b(p,q)
   for the c-potential (live c, bad 1, good 0), at random rational points.
4. Finite-horizon exact opponent best responses against fixed team schedules:
   - always quiet: value c;
   - feasible features, y_n = 2^-(n+2): N-step value < c and -> c (not attained);
   - infeasible instance: any schedule with a positive y_n lets the opponent
     exceed c (exact lower bound with terminal live value 0).
"""
from fractions import Fraction as F
from itertools import product
import random, sys

C = F(2, 5)          # bad probability c, threshold t = 3/5


def etrinv_to_bilinear(n, cons):
    """cons: list of ('one', i) | ('add', i, j, l) | ('inv', i, j); vars in [1/2,2].
    Returns list of matrices G (size (n+1)x(n+1)), constraint g = p^T G q <= 0."""
    K = 2 * n
    d = n + 1
    J = [[F(1)] * d for _ in range(d)]

    def zero():
        return [[F(0)] * d for _ in range(d)]

    def lin_p(coeffs):  # sum_i coeffs[i] * K * p_i * (sum q)
        M = zero()
        for i, a in coeffs.items():
            for j in range(d):
                M[i][j] += a * K
        return M

    def add(A, B, s=1):
        return [[A[i][j] + s * B[i][j] for j in range(d)] for i in range(d)]

    def scal(A, s):
        return [[s * A[i][j] for j in range(d)] for i in range(d)]

    eqs = []
    for c in cons:
        if c[0] == 'one':
            eqs.append(add(lin_p({c[1]: F(1)}), J, -1))
        elif c[0] == 'add':
            _, i, j, l = c
            co = {}
            for v, a in ((i, 1), (j, 1), (l, -1)):
                co[v] = co.get(v, 0) + F(a)
            eqs.append(lin_p(co))
        elif c[0] == 'inv':
            _, i, j = c
            M = zero()
            M[i][j] += K * K
            eqs.append(add(M, J, -1))
    # copy equalities p_i = q_i : p_i * sum q - sum p * q_i
    for i in range(n):
        M = zero()
        for j in range(d):
            M[i][j] += 1
            M[j][i] -= 1
        eqs.append(M)
    G = []
    for M in eqs:
        G.append(M)
        G.append(scal(M, -1))
    for i in range(n):  # bounds 1/2 <= x_i <= 2
        G.append(add(lin_p({i: F(1)}), scal(J, 2), -1))
        G.append(add(scal(J, F(1, 2)), lin_p({i: F(1)}), -1))
    return G, K


def bil(p, G, q):
    return sum(p[i] * G[i][j] * q[j] for i in range(len(p)) for j in range(len(q)))


def gadget(G):
    """Return eta and a function row(reply, a1, a2) -> (live, bad, good).
    a1 in {'W'} U features; a2 in features. Replies 'A','B', or index b."""
    mx = max(abs(x) for M in G for r in M for x in r)
    eta = F(1, 5) / mx        # c/2 + eta*g in [0, 2/5] for |g|<=mx
    def row(r, a1, a2):
        if r == 'A':
            return (F(1), F(0), F(0)) if a1 == 'W' else (F(0), C, 1 - C)
        if r == 'B':
            return (F(0), C, 1 - C) if a1 == 'W' else (F(0), F(0), F(1))
        if a1 == 'W':
            return (F(1), F(0), F(0))
        bad = C / 2 + eta * G[r][a1][a2]
        return (F(1, 2), bad, F(1, 2) - bad)
    return eta, row


def mix(row, r, y, p, q):
    out = [F(0)] * 3
    laws1 = [('W', 1 - y)] + [(i, y * p[i]) for i in range(len(p))]
    for (a1, w1), (a2, w2) in product(laws1, enumerate(q)):
        w = w1 * w2
        if w:
            rr = row(r, a1, a2)
            for k in range(3):
                out[k] += w * rr[k]
    return tuple(out)


def drift(dist):
    live, bad, good = dist
    return live * C + bad - C


def best_response_value(row, replies, sched, N, terminal):
    """Exact N-step opponent maximal bad probability against the team
    schedule sched[n] = (y, p, q); live value at horizon = terminal."""
    V = terminal
    for n in reversed(range(N)):
        y, p, q = sched[n]
        best = None
        for r in replies:
            live, bad, good = mix(row, r, y, p, q)
            v = bad + live * V
            best = v if best is None or v > best else best
        V = best
    return V


def rand_simplex(d, rng):
    w = [F(rng.randint(1, 9)) for _ in range(d)]
    s = sum(w)
    return [x / s for x in w]


def main():
    rng = random.Random(3)
    # feasible: x0 = 1, x0*x1 = 1, x0 + x1 = x2  (x = 1, 1, 2)
    feas = (3, [('one', 0), ('inv', 0, 1), ('add', 0, 1, 2)])
    # infeasible: x0 = 1, x0 + x0 = x1, x1 + x0 = x2 -> x2 = 3 > 2
    infeas = (3, [('one', 0), ('add', 0, 0, 1), ('add', 1, 0, 2)])
    # infeasible only through the product: x0 = 1, x0+x0 = x1, x1*x1 = 1 (x1=2 -> 4 != 1)
    infeas2 = (2, [('one', 0), ('add', 0, 0, 1), ('inv', 1, 1)])

    G, K = etrinv_to_bilinear(*feas)
    x = [F(1), F(1), F(2)]
    p = [xi / K for xi in x] + [1 - sum(x) / K]
    assert all(bil(p, M, p) <= 0 for M in G)
    print("feasible ETR-INV point gives g_b(p,p) <= 0 for all", len(G), "inequalities")

    # z3 check of the bilinear systems
    try:
        import z3
        for name, inst, expect in (("feas", feas, z3.sat), ("infeas", infeas, z3.unsat),
                                   ("infeas2", infeas2, z3.unsat)):
            Gi, Ki = etrinv_to_bilinear(*inst)
            d = inst[0] + 1
            P = [z3.Real(f"p{i}") for i in range(d)]
            Qv = [z3.Real(f"q{i}") for i in range(d)]
            s = z3.Solver()
            s.add(*[v >= 0 for v in P + Qv]); s.add(z3.Sum(P) == 1, z3.Sum(Qv) == 1)
            for M in Gi:
                s.add(z3.Sum([z3.Q(M[i][j].numerator, M[i][j].denominator) * P[i] * Qv[j]
                              for i in range(d) for j in range(d) if M[i][j] != 0]) <= 0)
            res = s.check()
            print(f"z3 bilinear system {name}: {res} (expected {expect})")
            assert res == expect
    except ImportError:
        print("z3 not available: skipped")

    # gadget checks for each instance
    for name, inst in (("feas", feas), ("infeas", infeas), ("infeas2", infeas2)):
        Gi, Ki = etrinv_to_bilinear(*inst)
        d = inst[0] + 1
        eta, row = gadget(Gi)
        replies = ['A', 'B'] + list(range(len(Gi)))
        for r in replies:
            for a1 in ['W'] + list(range(d)):
                for a2 in range(d):
                    rr = row(r, a1, a2)
                    assert all(v >= 0 for v in rr) and sum(rr) == 1, (r, a1, a2, rr)
        for _ in range(30):
            y = F(rng.randint(0, 8), 8)
            pp, qq = rand_simplex(d, rng), rand_simplex(d, rng)
            assert drift(mix(row, 'A', y, pp, qq)) == 0
            assert drift(mix(row, 'B', y, pp, qq)) == -C * y
            for b in range(len(Gi)):
                assert drift(mix(row, b, y, pp, qq)) == eta * y * bil(pp, Gi[b], qq)
        print(f"{name}: all rows are distributions; drift identities exact "
              f"(eta = {eta}, {len(replies)} replies, {d+1}x{d} team actions)")

    # finite-horizon best responses
    Gf, Kf = etrinv_to_bilinear(*feas)
    eta, row = gadget(Gf)
    replies = ['A', 'B'] + list(range(len(Gf)))
    d = 4
    quiet = [(F(0), [F(1, d)] * d, [F(1, d)] * d)] * 40
    v = best_response_value(row, replies, quiet, 40, F(0))
    print("always quiet, 40 steps, terminal 0: opponent value =", v)
    assert v == C
    sched = [(F(1, 2 ** (n + 2)), p, p) for n in range(40)]
    prev = F(0)
    for N in (1, 2, 5, 10, 20, 40):
        v0 = best_response_value(row, replies, sched, N, F(0))
        vc = best_response_value(row, replies, sched, N, C)
        assert v0 < C and vc == C and v0 >= prev
        prev = v0
        print(f"feasible features, y_n=2^-(n+2), N={N}: actual value {float(v0):.12f} < c,"
              f" with terminal c: {vc}")

    for name, inst in (("infeas", infeas), ("infeas2", infeas2)):
        Gi, Ki = etrinv_to_bilinear(*inst)
        d = inst[0] + 1
        eta, row = gadget(Gi)
        replies = ['A', 'B'] + list(range(len(Gi)))
        worst_excess = None
        for trial in range(20):
            pp, qq = rand_simplex(d, rng), rand_simplex(d, rng)
            viol = max(bil(pp, M, qq) for M in Gi)
            assert viol > 0
            first = rng.randint(0, 3)
            sched = [(F(0), pp, qq)] * first + \
                [(F(1, 2 ** (n + 2)), pp, qq) for n in range(40 - first)]
            v0 = best_response_value(row, replies, sched, 40, F(0))
            assert v0 > C, (name, trial, v0)
            ex = v0 - C
            worst_excess = ex if worst_excess is None or ex < worst_excess else worst_excess
        print(f"{name}: 20 random team schedules with a positive y_n: "
              f"opponent exceeds c in 40 steps; smallest excess {float(worst_excess):.3e}")

    # shared randomness control: a correlated joint law on (i,j) makes every g_b linear;
    # for infeas2 the LP over joint laws is feasible? check with z3 (linear)
    try:
        import z3
        for name, inst in (("infeas", infeas), ("infeas2", infeas2)):
            Gi, Ki = etrinv_to_bilinear(*inst)
            d = inst[0] + 1
            Z = [[z3.Real(f"z{i}_{j}") for j in range(d)] for i in range(d)]
            s = z3.Solver()
            s.add(*[Z[i][j] >= 0 for i in range(d) for j in range(d)])
            s.add(z3.Sum([Z[i][j] for i in range(d) for j in range(d)]) == 1)
            for M in Gi:
                s.add(z3.Sum([z3.Q(M[i][j].numerator, M[i][j].denominator) * Z[i][j]
                              for i in range(d) for j in range(d) if M[i][j] != 0]) <= 0)
            print(f"shared-randomness (joint law) relaxation of {name}: {s.check()}")
    except ImportError:
        pass
    print("PASS gate_check")


if __name__ == "__main__":
    main()
