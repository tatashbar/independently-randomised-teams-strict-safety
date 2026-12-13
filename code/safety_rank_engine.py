"""The nested rank test of Section 3 of the text (strict safety at the value), in both
orders of the two fixed points. Written from the definitions of the text; it does not
import the other programs.

Game format
  states  : list of state names
  T       : set of target (bad, absorbing) states
  team    : dict s -> list of numbers of actions per team member (2-action members only
            are sampled finely; [] means the team has no choice)
  opp     : dict s -> list of opponent action names
  kern    : function (s, a_tuple, b) -> dict s' -> Fraction
  m       : dict s -> Fraction (the claimed hazard value; checked below)

Local products are sampled on a grid G of probabilities for action 0 of every member;
G contains 0, 1, k/16 and the geometric points 2^-j, 1-2^-j (j <= JMAX), so that
"progress tends to zero" shows up as an infimum of order 2^-JMAX or smaller.
Tightness and the exact-zero leakage test are evaluated in exact rational arithmetic.
The infimum in the predecessor is therefore exact on the grid and only the passage
"inf over the grid -> inf over X_-(s)" is a sampling step (printed).
"""
from fractions import Fraction as Fr
from itertools import product

JMAX = 40
G = sorted(set([Fr(0), Fr(1)] + [Fr(k, 16) for k in range(17)]
               + [Fr(1, 2 ** j) for j in range(1, JMAX + 1)]
               + [1 - Fr(1, 2 ** j) for j in range(1, JMAX + 1)]))


def products_at(game, s):
    """Yield (x, weights) where x is a tuple of member parameters and weights a dict
    a_tuple -> probability (independent product)."""
    sizes = game['team'][s]
    if not sizes:
        yield ((), {(): Fr(1)})
        return
    for x in product(G, repeat=len(sizes)):
        w = {}
        for a in product(*[range(k) for k in sizes]):
            pr = Fr(1)
            for i, ai in enumerate(a):
                assert sizes[i] == 2
                pr *= x[i] if ai == 0 else 1 - x[i]
            if pr:
                w[a] = pr
        yield (x, w)


def dist(game, s, w, b):
    out = {}
    for a, pa in w.items():
        for s2, q in game['kern'](s, a, b).items():
            out[s2] = out.get(s2, 0) + pa * q
    return out


def expect(d, f):
    return sum(q * f[s2] for s2, q in d.items())


def check_m(game):
    """Exact checks: (i) m is a supersolution witnessed by some sampled product;
    (ii) float value iteration from 1_T on the grid (an upper approximation of F_-
    iterates, which converge to m from below only in the limit)."""
    m = game['m']
    rep = []
    for s in game['states']:
        if s in game['T']:
            assert m[s] == 1
            continue
        best = None
        for x, w in products_at(game, s):
            val = max(expect(dist(game, s, w, b), m) for b in game['opp'][s])
            if best is None or val < best[0]:
                best = (val, x)
        rep.append((s, best[0], m[s]))
        assert best[0] <= m[s], (s, best)
    return rep


def value_iteration(game, iters=400):
    v = {s: (1.0 if s in game['T'] else 0.0) for s in game['states']}
    cache = {}
    for s in game['states']:
        if s in game['T']:
            continue
        rows = []
        for x, w in products_at(game, s):
            rows.append([{k: float(q) for k, q in dist(game, s, w, b).items()} for b in game['opp'][s]])
        cache[s] = rows
    for _ in range(iters):
        nv = dict(v)
        for s, rows in cache.items():
            nv[s] = min(max(sum(q * v[k] for k, q in d.items()) for d in row) for row in rows)
        v = nv
    return v


def local_table(game, s):
    """For every sampled x in X_-(s): list of (b, dist) for tight b."""
    m = game['m']
    tab = []
    for x, w in products_at(game, s):
        ds = {b: dist(game, s, w, b) for b in game['opp'][s]}
        vals = {b: expect(d, m) for b, d in ds.items()}
        if all(v <= m[s] for v in vals.values()):
            tab.append((x, [(b, ds[b]) for b in ds if vals[b] == m[s]]))
    return tab


def pre_inf(game, tables, s, Y, U):
    """inf over sampled x in X_-(s) of max over tight b with P(S\\Y)=0 of P(U)."""
    worst = None
    for x, tight in tables[s]:
        best = Fr(0)
        for b, d in tight:
            if any(q > 0 and s2 not in Y for s2, q in d.items()):
                continue
            pu = sum(q for s2, q in d.items() if s2 in U)
            best = max(best, pu)
        if worst is None or best < worst[0]:
            worst = (best, x)
    return worst


EPS = Fr(1, 10 ** 6)


def in_pre(game, tables, s, Y, U):
    w = pre_inf(game, tables, s, Y, U)
    return w[0] > EPS, w


def W_numu(game, tables, D, log=None):
    """The text's order: outer Y decreasing from S, inner U growing from D."""
    S = set(game['states'])
    Y = set(S)
    while True:
        U = set(D)
        while True:
            add = set()
            for s in Y - D - U:
                ok, w = in_pre(game, tables, s, Y, U)
                if log is not None:
                    log.append(('nu-mu', sorted(Y), sorted(U), s, ok, float(w[0])))
                if ok:
                    add.add(s)
            if not add:
                break
            U |= add
        if U == Y:
            return Y
        Y = U


def W_munu(game, tables, D, log=None):
    """The other order: outer U growing from D, inner Y decreasing from S,
    Y = D u U u Pre(Y,U)."""
    S = set(game['states'])
    U = set(D)
    while True:
        Y = set(S)
        while True:
            newY = set(D) | U | {s for s in Y - D if in_pre(game, tables, s, Y, U)[0]}
            if newY == Y:
                break
            Y = newY
        if Y == U:
            return U
        U = Y


def analyse(name, game):
    print('=' * 70)
    print(name)
    rep = check_m(game)
    for s, best, ms in rep:
        print(f'  supersolution check at {s}: min over grid of max_b P m = {best} <= m = {ms}')
    vi = value_iteration(game)
    print('  float value iteration (grid, 400 steps):', {k: round(v, 5) for k, v in vi.items()})
    m = game['m']
    D = set(game['T']) | {s for s in game['states'] if m[s] == 0}
    tables = {s: local_table(game, s) for s in game['states'] if s not in D}
    for s in tables:
        print(f'  |X_-({s}) on grid| = {len(tables[s])}')
    log = []
    w1 = W_numu(game, tables, D, log)
    w2 = W_munu(game, tables, D)
    for row in log:
        print('   ', row)
    print('  D =', sorted(D))
    print('  W_- (text order nu Y . mu U) =', sorted(w1))
    print('  other order (mu U . nu Y)    =', sorted(w2))
    print('  equality: strict safety possible (theorem) at', sorted(set(game['states']) - w1))
    return w1, w2
