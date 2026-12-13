"""Exact computations for Section 4 of the text (reachability at the value).  For each game:
 1. exact candidate value r*; z3 check that r* is a fixed point of F_+ (max over products of min over pure replies);
 2. lower bound r >= r* by exact worst-case reach of explicit stationary products (attaining, or a family -> r*);
    since r is the least supersolution and r* is a (super)solution, r <= r*; hence r = r*;
 3. rank test (largest ranked core: outer greatest fixed point, inner rank iteration), exact via z3 per support pattern;
 4. the stationary policy of the converse proof (rank witnesses on W \\ D, a delta-optimal y elsewhere, delta < g),
    evaluated exactly against the opponent's best deterministic stationary response.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Q
import reach_games as G
import reach_lib as R


def pol(g, probs):
    """probs: {s: [P(first action) for each member]} -> product policy."""
    x = {}
    for s in g['live']:
        mem = g['team'][s]
        ps = probs.get(s, [Q(1)] * len(mem))
        x[s] = []
        for m, p in zip(mem, ps):
            if len(m) == 1:
                x[s].append({m[0]: Q(1)})
            else:
                x[s].append({m[0]: Q(p), m[1]: 1 - Q(p)})
    return x


def fexact(g, s, x, b, w):
    tot = Q(0)
    for a in R.tuples(g, s):
        pa = Q(1)
        for i, ai in enumerate(a):
            pa *= x[s][i].get(ai, Q(0))
        if pa:
            tot += pa * sum(p * Q(R.val(w, t)) for t, p in g['P'][s][(a, b)].items())
    return tot


def run(name, g, rstar, attain_pol, family, note=''):
    print('=' * 70)
    print(name, note)
    R.check_game(g)
    ok, rep = R.is_fixed_point(g, rstar)
    print(' r* =', {s: str(v) for s, v in rstar.items()}, ' fixed point of F_+ (exact):', ok, rep)
    # lower bounds
    if attain_pol is not None:
        u, _ = R.worst_reach(g, attain_pol)
        print(' explicit stationary policy, exact worst reach:', {s: str(v) for s, v in u.items()})
    for k in (4, 16, 64, 256):
        if family is None:
            break
        u, _ = R.worst_reach(g, family(k))
        print('  family k=%d worst reach:' % k, {s: str(v) for s, v in u.items()},
              ' gap to r*:', {s: float(rstar[s] - u[s]) for s in g['live']})
    W, rank, wit = R.rank_test(g, rstar)
    print(' largest ranked core (live states):', sorted(W), ' ranks:', dict(sorted(rank.items())))
    for s, (pat, xs) in wit.items():
        print('   witness at', s, 'support', [sorted(p) for p in pat], 'x =', [{a: str(v) for a, v in d.items()} for d in xs])
    # converse construction
    witx = {}
    for s, (pat, xs) in wit.items():
        witx[s] = [{a: R.z3num_to_fraction(v) for a, v in d.items()} for d in xs]
    D = {s for s in g['live'] if rstar[s] == 0}
    gaps = []
    for s, xs in witx.items():
        xx = {s: xs}
        for b in g['opp'][s]:
            d = fexact(g, s, xx, b, rstar) - rstar[s]
            if d > 0:
                gaps.append(d)
    gmin = min(gaps) if gaps else Q(1)
    print(' g (least positive gap at witness rows) =', gmin)
    if family is not None:
        y = None
        for k in (4, 16, 64, 256, 1024):
            yk = family(k)
            u, _ = R.worst_reach(g, yk)
            delta = max(rstar[s] - u[s] for s in g['live'])
            if delta < gmin:
                y, uy = yk, u
                break
        if y is None:
            print(' no delta-optimal y with delta < g found in family')
            return
    else:
        y = attain_pol
    x = {s: (witx[s] if s in witx else y[s]) for s in g['live']}
    u, resp = R.worst_reach(g, x)
    print(' stitched stationary policy: exact worst reach', {s: str(v) for s, v in u.items()})
    print(' attains r* exactly on the ranked core:', all(u[s] == rstar[s] for s in W))
    print(' states where it attains r*:', sorted(s for s in g['live'] if u[s] == rstar[s]))


H, TQ = Q(1, 2), Q(3, 4)

g = G.ex6('one')
run('Example 19, team of one', g, {'e': TQ, 's': H}, None, lambda k: pol(g, {'e': [Q(1, k)]}))
g = G.ex6('and')
run('Example 19, Try iff both members choose X', g, {'e': TQ, 's': H}, None, lambda k: pol(g, {'e': [Q(1, k), Q(1)]}))
g = G.ex6('or')
run('Example 19, Try iff some member chooses X', g, {'e': TQ, 's': H}, None, lambda k: pol(g, {'e': [Q(1, k), Q(0)]}))
g = G.hide_or_run('one')
run('Hide-or-Run, team of one', g, {'q': Q(1)}, None, lambda k: pol(g, {'q': [1 - Q(1, k)]}),
    note='(Hide first, Run second; family runs with probability 1/k)')
g = G.hide_or_run('and')
run('Hide-or-Run, run iff both run', g, {'q': Q(1)}, None, lambda k: pol(g, {'q': [Q(1, k), Q(1)]}))
g = G.hide_or_run('or')
run('Hide-or-Run, run iff some member runs', g, {'q': Q(1)}, None, lambda k: pol(g, {'q': [Q(1, k), Q(0)]}))
g = G.nested()
run('Nested iteration (state c)', g, {'e': TQ, 's': H, 'c': Q(7, 8)}, None, lambda k: pol(g, {'e': [Q(1, k)]}))
g = G.anti_coord()
run('Anti-coordination (product value 1/6, correlated value 1/2)', g, {'s': Q(1, 6)}, pol(g, {'s': [H, H]}), None)
g = G.two_components()
run('Two isolated optimal products XY / YX', g, {'s': H}, pol(g, {'s': [Q(1), Q(0)]}), None)
g = G.all_optimal()
run('Team irrelevant (opponent MDP), value-0 self-loops', g, {'s': H, 'u': H, 'z': Q(0), 'y': Q(0)},
    pol(g, {}), None)
g = G.progress_through_zero()
run('Progress through a value-0 live state', g, {'s': H, 'z': Q(0)}, pol(g, {'s': [Q(1), Q(0)]}), None)

# ---- the fake fixed point of Example 19 and the role of delta < g
print('=' * 70)
g = G.ex6('one')
wait = pol(g, {'e': [Q(0)]})
formal = {'e': TQ, 's': H}
print('Always Wait at e: frozen Bellman equations at (3/4,1/2):',
      {s: (str(min(fexact(g, s, wait, b, formal) for b in g['opp'][s])), str(formal[s])) for s in g['live']})
u, _ = R.worst_reach(g, wait)
print('Always Wait: actual worst reach', {s: str(v) for s, v in u.items()})
print('Least fixed point of the frozen operator is the actual value (0,0); (3/4,1/2) is a non-least fixed point.')
for p in (Q(1, 4), Q(1, 3), Q(1, 2), Q(3, 4)):
    x = pol(g, {'e': [p]})
    u, _ = R.worst_reach(g, x)
    print(' stationary Try prob %s at e: worst reach' % p, {s: str(v) for s, v in u.items()},
          ' delta =', str(TQ - u['e']), ' g = 1/4 ->', 'attains 1/2 at s' if u['s'] == H else 'fails at s')
