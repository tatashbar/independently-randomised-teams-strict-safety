"""Exact tools for product-team concurrent reachability games (Section 4 of the text).

Game format (dict):
  live : list of live (non-absorbing) state names
  team : {s: [actions of member 1, actions of member 2, ...]}
  opp  : {s: [opponent actions]}
  P    : {s: {(tuple_of_team_actions, b): {succ: Fraction}}}
Absorbing states: 'T' (target, value 1) and any other name not in live (failure, value 0).
"""
from fractions import Fraction as Q
from itertools import product
import z3

TARGET = 'T'


def tuples(g, s):
    return list(product(*g['team'][s]))


def val(w, t):
    if t == TARGET:
        return 1
    if t in w:
        return w[t]
    return 0


def check_game(g):
    for s in g['live']:
        for a in tuples(g, s):
            for b in g['opp'][s]:
                d = g['P'][s][(a, b)]
                assert sum(d.values()) == 1, (s, a, b, d)


# ---------------------------------------------------------------- exact MDP evaluation
def solve_chain(g, x, resp):
    """Exact reach probabilities of T for stationary team x and deterministic stationary opponent resp.
    x[s] = list of dicts (one per member) action->Fraction."""
    live = g['live']
    # transition matrix restricted to live states, and one-step mass into T
    M = {s: {} for s in live}
    toT = {s: Q(0) for s in live}
    for s in live:
        b = resp[s]
        for a in tuples(g, s):
            pa = Q(1)
            for i, ai in enumerate(a):
                pa *= x[s][i].get(ai, Q(0))
            if pa == 0:
                continue
            for t, p in g['P'][s][(a, b)].items():
                if t == TARGET:
                    toT[s] += pa * p
                elif t in M:
                    M[s][t] = M[s].get(t, Q(0)) + pa * p
    # states that can reach T with positive probability
    good = {s for s in live if toT[s] > 0}
    changed = True
    while changed:
        changed = False
        for s in live:
            if s not in good and any(t in good and p > 0 for t, p in M[s].items()):
                good.add(s)
                changed = True
    gl = [s for s in live if s in good]
    n = len(gl)
    if n == 0:
        return {s: Q(0) for s in live}
    idx = {s: i for i, s in enumerate(gl)}
    A = [[Q(0)] * (n + 1) for _ in range(n)]
    for s in gl:
        i = idx[s]
        A[i][i] += 1
        for t, p in M[s].items():
            if t in idx:
                A[i][idx[t]] -= p
        A[i][n] = toT[s]
    # Gaussian elimination
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [v / pv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [vr - f * vc for vr, vc in zip(A[r], A[c])]
    out = {s: Q(0) for s in live}
    for s in gl:
        out[s] = A[idx[s]][n]
    return out


def worst_reach(g, x):
    """Opponent's minimum reach probability against stationary product x (exact).
    Componentwise minimum over deterministic stationary responses (optimal in finite MDPs)."""
    live = g['live']
    best = None
    arg = None
    for choice in product(*[g['opp'][s] for s in live]):
        resp = dict(zip(live, choice))
        v = solve_chain(g, x, resp)
        if best is None:
            best = dict(v)
            arg = {s: resp for s in live}
        else:
            for s in live:
                if v[s] < best[s]:
                    best[s] = v[s]
                    arg[s] = resp
    return best, arg


# ---------------------------------------------------------------- z3 local checks
def _mk_vars(g, s, support=None, tag='x'):
    """z3 product variables at s. support: list (per member) of sets of actions allowed positive."""
    vs, cons = [], []
    for i, acts in enumerate(g['team'][s]):
        d = {}
        for a in acts:
            v = z3.Real('%s_%s_%d_%s' % (tag, s, i, a))
            d[a] = v
            if support is None:
                cons.append(v >= 0)
            elif a in support[i]:
                cons.append(v > 0)
            else:
                cons.append(v == 0)
        cons.append(z3.Sum(list(d.values())) == 1)
        vs.append(d)
    return vs, cons


def f_expr(g, s, xv, b, w):
    terms = []
    for a in tuples(g, s):
        pa = 1
        for i, ai in enumerate(a):
            pa = pa * xv[i][ai]
        e = sum(Q(p) * Q(val(w, t)) for t, p in g['P'][s][(a, b)].items())
        if e != 0:
            terms.append(pa * z3.RealVal(str(e)))
    if not terms:
        return z3.RealVal(0)
    return z3.Sum(terms)


def local_max_ge(g, s, w, c, strict=False):
    """Is there a product x at s with min_b P_{sxb} w >= c (or > c if strict)?"""
    xv, cons = _mk_vars(g, s)
    sol = z3.Solver()
    sol.add(cons)
    cv = z3.RealVal(str(Q(c)))
    for b in g['opp'][s]:
        e = f_expr(g, s, xv, b, w)
        sol.add(e > cv if strict else e >= cv)
    return sol.check() == z3.sat


def is_fixed_point(g, w):
    """Exact check F_+ w = w on live states (w rational dict)."""
    rep = {}
    for s in g['live']:
        ge = local_max_ge(g, s, w, w[s])
        gt = local_max_ge(g, s, w, w[s], strict=True)
        rep[s] = (ge, not gt)
    return all(a and b for a, b in rep.values()), rep


def is_supersolution(g, w):
    return all(not local_max_ge(g, s, w, w[s], strict=True) for s in g['live'])


def support_patterns(g, s):
    pats = []
    for acts in g['team'][s]:
        subs = []
        n = len(acts)
        for m in range(1, 2 ** n):
            subs.append({acts[i] for i in range(n) if m >> i & 1})
        pats.append(subs)
    return list(product(*pats))


def succ_support(g, s, pat, b):
    sup = set()
    for a in product(*[sorted(p) for p in pat]):
        for t, p in g['P'][s][(a, b)].items():
            if p > 0:
                sup.add(t)
    return sup


def witness(g, s, r, W, lower):
    """Exact search for x in X_+(s) s.t. every r-tight reply has support in W and hits `lower`.
    Absorbing states (not live) count as members of W and of `lower` (rank 0).
    Returns (pattern, model) or None."""
    live = set(g['live'])
    for pat in support_patterns(g, s):
        good = {}
        for b in g['opp'][s]:
            sup = succ_support(g, s, pat, b)
            inW = all((t not in live) or (t in W) for t in sup)
            prog = any((t not in live) or (t in lower) for t in sup)
            good[b] = inW and prog
        xv, cons = _mk_vars(g, s, pat)
        sol = z3.Solver()
        sol.add(cons)
        cv = z3.RealVal(str(Q(r[s])))
        for b in g['opp'][s]:
            e = f_expr(g, s, xv, b, r)
            sol.add(e >= cv if good[b] else e > cv)
        if sol.check() == z3.sat:
            m = sol.model()
            xs = []
            for d in xv:
                xs.append({a: m.eval(v, model_completion=True) for a, v in d.items()})
            return pat, xs
    return None


def rank_test(g, r):
    """Largest ranked core: outer greatest fixed point over W, inner least fixed point (ranks).
    r: exact dict of values on live states. Returns (W, rank dict, witnesses) with W, ranks on live states;
    absorbing states are implicitly in D (rank 0)."""
    live = g['live']
    D = {s for s in live if r[s] == 0}
    W = set(live)
    while True:
        R = set(D)
        rank = {s: 0 for s in D}
        wit = {}
        k = 0
        while True:
            k += 1
            new = {}
            for s in sorted(W - R):
                res = witness(g, s, r, W, R)
                if res is not None:
                    new[s] = res
            if not new:
                break
            for s, res in new.items():
                rank[s] = k
                wit[s] = res
            R |= set(new)
        if R == W:
            return W, rank, wit
        W = R


def z3num_to_fraction(v):
    if z3.is_rational_value(v):
        return Q(v.numerator_as_long(), v.denominator_as_long())
    # algebraic: high precision decimal approximation
    s = v.approx(30).as_decimal(30).rstrip('?')
    return Q(s)


# ---------------------------------------------------------------- numeric value iteration (discovery only)
import numpy as np


def _mats(g, s, w):
    mem = g['team'][s]
    acts = [m if len(m) == 2 else [m[0], m[0]] for m in mem]
    while len(acts) < 2:
        acts.append([None, None])
    Ms = []
    for b in g['opp'][s]:
        M = np.zeros((2, 2))
        for i in range(2):
            for j in range(2):
                a = tuple(x for x in (acts[0][i], acts[1][j]) if x is not None)[:len(mem)]
                M[i, j] = sum(float(p) * float(val(w, t)) for t, p in g['P'][s][(a, b)].items())
        Ms.append(M)
    return Ms


def num_local(g, s, w, n=2001, rounds=6):
    """Numeric max over (alpha, beta) in [0,1]^2 of min_b f_b (members with <=2 actions; 1 or 2 members)."""
    Ms = _mats(g, s, w)
    lo, hi = 0.0, 1.0
    best = (-1.0, None, None)
    for _ in range(rounds):
        al = np.linspace(lo, hi, n)
        c0 = np.array([al * M[0, 1] + (1 - al) * M[1, 1] for M in Ms])  # beta = 0 -> second action of member 2
        c1 = np.array([al * M[0, 0] + (1 - al) * M[1, 0] for M in Ms]) - c0
        cands = [np.zeros_like(al), np.ones_like(al)]
        k = len(Ms)
        for i in range(k):
            for j in range(i + 1, k):
                den = c1[i] - c1[j]
                with np.errstate(divide='ignore', invalid='ignore'):
                    bt = np.where(np.abs(den) > 1e-15, (c0[j] - c0[i]) / den, 0.0)
                cands.append(np.clip(bt, 0, 1))
        bestv = np.full_like(al, -1.0)
        bestb = np.zeros_like(al)
        for bt in cands:
            v = np.min(c0 + c1 * bt, axis=0)
            m = v > bestv
            bestv = np.where(m, v, bestv)
            bestb = np.where(m, bt, bestb)
        i = int(np.argmax(bestv))
        if bestv[i] > best[0]:
            best = (float(bestv[i]), float(al[i]), float(bestb[i]))
        width = (hi - lo) / (n - 1) * 4
        lo, hi = max(0.0, al[i] - width), min(1.0, al[i] + width)
    return best


def num_value(g, iters=3000):
    w = {s: 0.0 for s in g['live']}
    for _ in range(iters):
        w = {s: num_local(g, s, w, n=401, rounds=4)[0] for s in g['live']}
    return w
