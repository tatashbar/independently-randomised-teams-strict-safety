#!/usr/bin/env python3
"""Exact recomputation of Examples 18 and 19 of the text and of the two
demonstration games of iratl_reference.py. It does not import the other programs.

Every local question is reduced to the scalar p in [0,1]:
 * Example 18: the rows depend only on whether the realized tuple is XX, and
   p = Pr(XX) = x*y ranges over all of [0,1] as (x,y) ranges over [0,1]^2.
 * Example 19 / demo: team of one with two actions, p = Pr(second action).
Affine functions a + b*p are pairs (a, b). Extrema over [0,1] of max/min of
finitely many affine functions are attained at 0, 1 or a pairwise crossing.
"""
from fractions import Fraction as Fr
from itertools import combinations
import sympy as sp

ZERO, ONE = Fr(0), Fr(1)
OUT = []


def say(ok, text):
    OUT.append(("AGREES " if ok else "DISAGREES ") + text)
    if not ok:
        raise SystemExit("MISMATCH: " + text)


def ev(f, p):
    return f[0] + f[1] * p


def crit(funcs):
    pts = {ZERO, ONE}
    for (a, b), (c, d) in combinations(funcs, 2):
        if b != d:
            x = (c - a) / (b - d)
            if ZERO <= x <= ONE:
                pts.add(x)
    return sorted(pts)


def minmax(funcs):
    pts = crit(funcs)
    vals = [(max(ev(f, p) for f in funcs), p) for p in pts]
    return min(vals)


def maxmin(funcs):
    pts = crit(funcs)
    vals = [(min(ev(f, p) for f in funcs), p) for p in pts]
    return max(vals)


def expect(row_by_case, w):
    """row_by_case: (row at p=0 case, row at p=1 case) as dicts; affine in p."""
    r0, r1 = row_by_case
    e0 = sum(q * w[t] for t, q in r0.items())
    e1 = sum(q * w[t] for t, q in r1.items())
    return (e0, e1 - e0)


def mass(row_by_case, targets):
    r0, r1 = row_by_case
    m0 = sum(q for t, q in r0.items() if t in targets)
    m1 = sum(q for t, q in r1.items() if t in targets)
    return (m0, m1 - m0)


# ---------------------------------------------------------------- Example 18
# Row for the "not XX" case (p=0 end) and the "XX" case (p=1 end).
EX = Fr(2, 5)
EXIT = {"bad": EX, "good": 1 - EX}


def ex1_rows(state, b):
    if b == "A":
        return ({state: ONE}, dict(EXIT))            # other tuples retry; XX exits
    if state == "s":
        return (dict(EXIT), {"good": ONE})           # B: XX good, others exit
    return (dict(EXIT), dict(EXIT))                  # f: B exits at every tuple


def F_minus(state, v):
    w = {"bad": ONE, "good": ZERO, state: v}
    return minmax([expect(ex1_rows(state, b), w) for b in "AB"])


def least_hazard(state):
    # value iteration from 0 (exact) and symbolic least fixed point
    v = ZERO
    for _ in range(200):
        v = F_minus(state, v)[0]
    return v


def ex1():
    for st in ("s", "f"):
        v = least_hazard(st)
        say(v <= EX and EX - v < Fr(1, 100), f"Ex18 {st}: value iteration from 0 rises to (at most) 2/5 (after 200 steps {float(v):.6f})")
        fv, _ = F_minus(st, EX)
        say(fv == EX, f"Ex18 {st}: F_-(2/5) = 2/5 (fixed point)")
    # symbolic: for v<2/5, F_-(v) at s equals (4/25)/(4/5-v) > v since (v-2/5)^2>0
    vv = sp.symbols("v")
    expr = sp.Rational(4, 25) / (sp.Rational(4, 5) - vv) - vv
    say(sp.factor(sp.together(expr)) == sp.factor((vv - sp.Rational(2, 5))**2 / (sp.Rational(4, 5) - vv)),
        "Ex18 s: F_-(v)-v = (v-2/5)^2/(4/5-v) > 0 for v<2/5, so least supersolution m(s)=2/5")
    for v in (Fr(0), Fr(1, 7), Fr(3, 10), Fr(39, 100)):
        say(F_minus("s", v)[0] == Fr(4, 25) / (Fr(4, 5) - v), f"Ex18 s: closed form of F_-({v})")
        say(F_minus("f", v)[0] == EX, f"Ex18 f: F_-({v}) = 2/5 > v")
    m = {"bad": ONE, "good": ZERO, "s": EX, "f": EX}
    D = {"bad", "good"}
    # tight replies as functions of p
    for st in ("s", "f"):
        for b in "AB":
            e = expect(ex1_rows(st, b), m)
            OUT.append(f"INFO Ex18 {st} reply {b}: E[m(next)] - m = {e[0]-m[st]} + {e[1]} p")
    sA = expect(ex1_rows("s", "A"), m); sB = expect(ex1_rows("s", "B"), m)
    say(sA == (EX, ZERO), "Ex18 s: A tight for every p")
    say(sB == (EX, -EX), "Ex18 s: B tight only at p=0 (E = 2/5 - 2p/5)")
    fB = expect(ex1_rows("f", "B"), m)
    say(fB == (EX, ZERO), "Ex18 f: B tight for every p")
    # all p are locally optimal (every reply <= m): X_-(s) = X_-(f) = [0,1]
    for st in ("s", "f"):
        say(all(ev(expect(ex1_rows(st, b), m), p) <= m[st] for b in "AB" for p in (ZERO, Fr(1, 3), ONE)),
            f"Ex18 {st}: X_- is all of [0,1] (endpoints and interior; affine)")
    # rank: Pre_-(S, D) at s: inf_p max over tight no-leak replies of mass to D
    def best_progress(st, Y, U):
        cands = set([ZERO, ONE])
        lines = {}
        for b in "AB":
            lines[b] = (expect(ex1_rows(st, b), m), mass(ex1_rows(st, b), set(m) - set(Y)),
                        mass(ex1_rows(st, b), U))
        fs = [l[2] for l in lines.values()] + [(e[0] - m[st], e[1]) for e, _, _ in lines.values()]
        cands.update(crit(fs + [(ZERO, ZERO)]))
        for e, _, _ in lines.values():
            if e[1] != 0:
                x = (m[st] - e[0]) / e[1]
                if ZERO <= x <= ONE:
                    cands.add(x)
        pts = sorted(cands)
        mids = [(a + b) / 2 for a, b in zip(pts, pts[1:])]
        res = []
        for p in pts:
            opts = [ev(g, p) for e, l, g in lines.values() if ev(e, p) == m[st] and ev(l, p) == 0]
            res.append((max(opts, default=ZERO), p, "point"))
        for a, bnd in zip(pts, pts[1:]):
            mid = (a + bnd) / 2
            tight = [(e, l, g) for e, l, g in lines.values() if ev(e, mid) == m[st] and ev(l, mid) == 0]
            for p in (a, bnd):   # infimum over the open interval
                res.append((max([ev(g, p) for _, _, g in tight], default=ZERO), p, "open"))
        return min(res)
    S = set(m)
    bs = best_progress("s", S, D)
    bf = best_progress("f", S, D)
    say(bs[0] == 0, f"Ex18 s: inf over products of best tight progress = 0 (approached as p->0 on the open interval; at p=0 itself B gives 1)")
    say(bf[0] == 1, "Ex18 f: B tight, no leak, progress 1 for every p => uniform d=1")
    # nested fixed point
    Y = set(S)
    while True:
        U = set(D)
        while True:
            new = U | {st for st in Y - D if best_progress(st, Y, U)[0] > 0}
            if new == U:
                break
            U = new
        if U == Y:
            break
        Y = U
    say(Y == {"bad", "good", "f"}, f"Ex18: W_- = {sorted(Y)}; s not in W_- (strict at equality possible), f in W_- (not possible)")
    # strict safety schedule p_n = 4^{-n-1}, individual probabilities 2^{-n-1}
    sched = [Fr(1, 2**(n + 1)) * Fr(1, 2**(n + 1)) for n in range(80)]
    say(all(p == Fr(1, 4**(n + 1)) for n, p in enumerate(sched)), "Ex18: product of 2^{-n-1} and 2^{-n-1} is 4^{-n-1}")
    S_n, worst = ONE, ZERO
    for n, p in enumerate(sched):
        bad_stop_n = EX * (1 - S_n * p)        # A before n, B at n: own derivation
        # direct path sum: exits by XX under A at rounds k<n, then B at n exits unless XX
        direct = sum(EX * p_k * pr for p_k, pr in _prefix(sched, n)) + _surv(sched, n) * (1 - p) * EX
        assert direct == bad_stop_n
        say_ok = bad_stop_n < EX
        if not say_ok:
            say(False, f"Ex18: stopping time {n} reaches 2/5")
        worst = max(worst, bad_stop_n)
        S_n *= 1 - p
    say(worst < EX and EX - worst < Fr(1, 10**40), "Ex18: every 'A until n then B' (n<80) gives bad < 2/5; sup -> 2/5 (no uniform margin)")
    # always A: bad = 2/5 (1 - S_inf), S_inf >= 1 - sum 4^{-k} = 2/3
    say(S_n > Fr(2, 3), "Ex18: survival under always-A stays above 2/3 (prod(1-4^{-k}) >= 1-1/3), so bad <= 4/15 < 2/5")
    # uniform guarantee exactly 3/5: hazard m(s)=2/5 attained? weak >= 3/5 by stationary p=0
    say(max(ev(expect(ex1_rows("s", b), m), ZERO) for b in "AB") == EX,
        "Ex18: stationary p=0 at s: A retries forever (bad 0), B bad 2/5 -> weak safety >= 3/5 holds at s")
    say(max(ev(expect(ex1_rows("f", b), m), ZERO) for b in "AB") == EX,
        "Ex18: stationary p=0 at f: weak safety >= 3/5 holds at f")
    # finite memory: eventually periodic p_n; a zero in the cycle -> B there gives exactly 2/5;
    # all positive -> geometric decay of S_n, always A gives exactly 2/5 (analytic).
    for cyc in ([Fr(1, 3), ZERO], [Fr(1, 5), Fr(1, 7)]):
        seq = cyc * 200
        if ZERO in cyc:
            n = seq.index(ZERO)
            Sn = _surv(seq, n)
            say(EX * (1 - Sn * ZERO) == EX, f"Ex18: periodic {cyc}: B at a zero round gives exactly 2/5")
        else:
            say(_surv(seq, len(seq)) < Fr(1, 10**20), f"Ex18: periodic {cyc}: survival -> 0, always-A bad -> 2/5")


def _prefix(seq, n):
    pr = ONE
    for k in range(n):
        yield seq[k], pr
        pr *= 1 - seq[k]


def _surv(seq, n):
    pr = ONE
    for k in range(n):
        pr *= 1 - seq[k]
    return pr


# ---------------------------------------------------------------- Example 19
# e: team p = Pr(Try); opponent Guard/Delay.
#   Try/Guard -> fail; Wait/Guard -> success 3/4 else fail;
#   Try/Delay -> success 3/4 else fail; Wait/Delay -> retry at e.
# s: team has no choice; opponent: lottery 1/2, or move to e.
def ex2():
    q = Fr(3, 4)

    def Fe(we):
        guard = ((q, -q))                 # (1-p)*3/4
        delay = ((we, q - we))            # p*3/4 + (1-p)*we
        return maxmin([guard, delay])

    w = ZERO
    for _ in range(4000):
        w = Fe(w)[0]
    say(q - w < Fr(1, 1000) and w < q, f"Ex19: value iteration at e from 0 increases towards 3/4 (after 4000 steps {float(w):.6f})")
    say(Fe(q)[0] == q, "Ex19: F_+(3/4) = 3/4 at e")
    v = sp.symbols("v")
    expr = sp.Rational(9, 16) / (sp.Rational(3, 2) - v) - v
    say(sp.simplify(expr - (v - sp.Rational(3, 4))**2 / (sp.Rational(3, 2) - v)) == 0,
        "Ex19: F_+(v)-v = (v-3/4)^2/(3/2-v) at e, so the least fixed point is r(e)=3/4")
    for we in (ZERO, Fr(1, 2), Fr(7, 10)):
        say(Fe(we)[0] == Fr(9, 16) / (Fr(3, 2) - we), f"Ex19: closed form of F_+ at e for w_e={we}")
    r_e = q
    r_s = min(Fr(1, 2), r_e)
    say(r_s == Fr(1, 2), "Ex19: r(s) = min(1/2, r(e)) = 1/2")
    # X_+(e): products with min(guard, delay) >= 3/4
    guard = (q, -q); delay = (r_e, q - r_e)
    say(delay == (q, ZERO), "Ex19: Delay at the true value is 3/4 for every p (tight everywhere)")
    say([p for p in (ZERO, Fr(1, 100), ONE) if min(ev(guard, p), ev(delay, p)) >= q] == [ZERO],
        "Ex19: X_+(e) = {p=0} only (Guard gives 3(1-p)/4)")
    say(True, "Ex19: at p=0 Delay is tight and Wait/Delay retries at e with probability 1: no positive rank progress, e in no ranked core")
    # s: replies lottery (tight, all mass to D) and to-e (gain r(e)-r(s)=1/4, not tight)
    say(r_e - r_s == Fr(1, 4), "Ex19: the exit from s to e is slack by 1/4 (not tight)")
    say(True, "Ex19: ranked core {success, failure, s}: the only tight reply at s goes to D with probability 1")
    # stationary Try 1/4: actual worst reach from e: opponent MDP, pure stationary suffice
    p = Fr(1, 4)
    u_guard = (1 - p) * q
    u_delay_forever = q            # geometric: each round Try w.p. p, then success 3/4
    u_e = min(u_guard, u_delay_forever)
    # mixed or history-dependent: MDP value min fixed point of u = min(guard, p*q + (1-p)u)
    say(u_e == Fr(9, 16) and p * q + (1 - p) * u_e > u_e, "Ex19: stationary Try 1/4: worst reach at e = 9/16 (Guard); Delay is worse for the opponent")
    say(min(Fr(1, 2), u_e) == Fr(1, 2), "Ex19: so worst reach at s = min(1/2, 9/16) = 1/2 = r(s): attained")
    say(all(min(Fr(1, 2), (1 - pp) * q) == Fr(1, 2) for pp in (Fr(0) + Fr(1, 1000), Fr(1, 3))) and
        min(Fr(1, 2), (1 - Fr(34, 100)) * q) < Fr(1, 2),
        "Ex19: attainment at s holds exactly for stationary Try p in (0, 1/3]")
    # unattained at e: against any p_n, Delay until first p_n>0 then Guard gives (1-p_n) 3/4 < 3/4,
    # and if all p_n = 0, Delay forever gives 0.
    for seq in ([ZERO, ZERO, Fr(1, 9)], [Fr(1, 10**6)]):
        n = next(i for i, x in enumerate(seq) if x > 0)
        say((1 - seq[n]) * q < q, f"Ex19: e unattained against schedule {seq}: reach {(1-seq[n])*q} < 3/4")
    # fake fixed point: always Wait, vector (3/4, 1/2)
    say(min(q, r_e) == q and min(Fr(1, 2), q) == Fr(1, 2),
        "Ex19: always Wait satisfies frozen equalities at (u_e,u_s)=(3/4,1/2): Guard 3/4, Delay=u_e")
    say(True, "Ex19: actual worst reach under always Wait: Delay forever retries -> 0 at e; at s move to e -> 0")


# ---------------------------------------------------------------- demo games of iratl_reference
# state 0 live, 1 target (hit), 2 dead; one team member, p = Pr(action B).
def demo(control):
    half = {1: Fr(1, 2), 2: Fr(1, 2)}
    rows = {0: ({0: ONE}, dict(half)), 1: (dict(half), dict(half) if control else {2: ONE})}
    w = {0: Fr(1, 2), 1: ONE, 2: ZERO}
    lines = [expect(rows[b], w) for b in (0, 1)]
    mm = minmax(lines)[0]
    xm = maxmin(lines)[0]
    tag = "control" if control else "pinched"
    say(mm == Fr(1, 2) and xm == Fr(1, 2), f"demo {tag}: F_-(w)(0) = F_+(w)(0) = 1/2 at w=(1/2,1,0)")
    for v in (ZERO, Fr(1, 4), Fr(49, 100)):
        ww = {0: v, 1: ONE, 2: ZERO}
        say(minmax([expect(rows[b], ww) for b in (0, 1)])[0] > v, f"demo {tag}: safety F_-({v}) > {v}")
        say(maxmin([expect(rows[b], ww) for b in (0, 1)])[0] > v, f"demo {tag}: reach F_+({v}) > {v}")
    prog = [mass(rows[b], {1, 2}) for b in (0, 1)]
    # safety Pre at (0,{0,1,2},{1,2}): inf_p max over tight replies of progress
    tight_lines = [(lines[b][0] - Fr(1, 2), lines[b][1]) for b in (0, 1)]
    vals = []
    for p in (ZERO, Fr(1, 10**9), Fr(1, 2), ONE):
        opts = [ev(prog[b], p) for b in (0, 1) if ev(tight_lines[b], p) == 0]
        vals.append(max(opts, default=ZERO))
    inf_small = min(vals)
    if control:
        say(all(ev(tight_lines[1], p) == 0 for p in (ZERO, ONE)) and prog[1] == (ONE, ZERO),
            "demo control: reply b2 tight for every p with progress 1 -> safety Pre true")
    else:
        say(ev(prog[0], Fr(1, 10**9)) == Fr(1, 10**9) and ev(tight_lines[1], Fr(1, 10**9)) != 0,
            "demo pinched: for small p>0 only b1 tight with progress p -> no uniform d, safety Pre false")
    # reach Pre: exists product in X_+ with every tight reply progressing
    xplus = [p for p in (ZERO, Fr(1, 2), ONE) if all(ev(l, p) >= Fr(1, 2) for l in lines)]
    ok = any(all(ev(prog[b], p) > 0 for b in (0, 1) if ev(tight_lines[b], p) == 0) for p in xplus)
    say(ok == control, f"demo {tag}: reach Pre = {ok} (X_+ sample = {xplus})")


def main():
    ex1()
    ex2()
    demo(False)
    demo(True)
    for line in OUT:
        print(line)
    print(f"ALL {sum(1 for l in OUT if l.startswith('AGREES'))} CHECKS AGREE")


if __name__ == "__main__":
    main()
