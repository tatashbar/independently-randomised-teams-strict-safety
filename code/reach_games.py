"""Small games for Section 4 of the text (built from the tables of the text; no other program is imported)."""
from fractions import Fraction as Q

H = Q(1, 2)
TQ = Q(3, 4)


def lot(p):
    p = Q(p)
    d = {}
    if p > 0:
        d['T'] = p
    if p < 1:
        d['F'] = 1 - p
    return d


def ex6(team='one'):
    """Example 19 of the text (reachability at the value).
    team='one': one team player with Try/Wait at e.
    team='and': two members, Try happens iff both choose X.
    team='or' : two members, Try happens iff at least one chooses X."""
    g = {'live': ['e', 's'], 'team': {}, 'opp': {}, 'P': {'e': {}, 's': {}}}
    if team == 'one':
        g['team']['e'] = [['Try', 'Wait']]
        tries = {('Try',): True, ('Wait',): False}
    else:
        g['team']['e'] = [['X', 'Y'], ['X', 'Y']]
        tries = {}
        for a in 'XY':
            for b in 'XY':
                tries[(a, b)] = (a == 'X' and b == 'X') if team == 'and' else (a == 'X' or b == 'X')
    g['opp']['e'] = ['Guard', 'Delay']
    for a, tr in tries.items():
        g['P']['e'][(a, 'Guard')] = {'F': Q(1)} if tr else lot(TQ)
        g['P']['e'][(a, 'Delay')] = lot(TQ) if tr else {'e': Q(1)}
    g['team']['s'] = [['*']]
    g['opp']['s'] = ['Lot', 'Go']
    g['P']['s'][(('*',), 'Lot')] = lot(H)
    g['P']['s'][(('*',), 'Go')] = {'e': Q(1)}
    return g


def hide_or_run(team='one'):
    """de Alfaro-Henzinger-Kupferman Hide-or-Run (team wants home = T).
    hide/wait -> stay; hide/throw -> home; run/wait -> home; run/throw -> wet (F).
    team='and': run iff both members run; 'or': run iff some member runs."""
    g = {'live': ['q'], 'team': {}, 'opp': {'q': ['Wait', 'Throw']}, 'P': {'q': {}}}
    if team == 'one':
        g['team']['q'] = [['Hide', 'Run']]
        runs = {('Hide',): False, ('Run',): True}
    else:
        g['team']['q'] = [['R', 'H'], ['R', 'H']]
        runs = {}
        for a in 'RH':
            for b in 'RH':
                runs[(a, b)] = (a == 'R' and b == 'R') if team == 'and' else (a == 'R' or b == 'R')
    for a, rn in runs.items():
        g['P']['q'][(a, 'Wait')] = {'T': Q(1)} if rn else {'q': Q(1)}
        g['P']['q'][(a, 'Throw')] = {'F': Q(1)} if rn else {'T': Q(1)}
    return g


def nested():
    """Example 19 plus a state c with a single opponent reply: 1/2 to e, 1/2 to T.
    r(c) = 1/2 + 3/8 = 7/8; c passes the first inner rank pass (positive progress)
    but its only tight reply leaves the attainable set, so the outer iteration removes it."""
    g = ex6('one')
    g['live'].append('c')
    g['team']['c'] = [['*']]
    g['opp']['c'] = ['Only']
    g['P']['c'] = {(('*',), 'Only'): {'e': H, 'T': H}}
    return g


def anti_coord():
    """Team of two, each X or Y, at state s; opponent L or R.
    XY: L -> lottery 1/2, R -> loop.  YX: L -> loop, R -> lottery 1/2.  XX, YY -> F.
    A correlated team attains 1/2 by mixing XY and YX; a product team cannot even approach it."""
    g = {'live': ['s'], 'team': {'s': [['X', 'Y'], ['X', 'Y']]}, 'opp': {'s': ['L', 'R']}, 'P': {'s': {}}}
    P = g['P']['s']
    P[(('X', 'Y'), 'L')] = lot(H)
    P[(('X', 'Y'), 'R')] = {'s': Q(1)}
    P[(('Y', 'X'), 'L')] = {'s': Q(1)}
    P[(('Y', 'X'), 'R')] = lot(H)
    for a in (('X', 'X'), ('Y', 'Y')):
        P[(a, 'L')] = {'F': Q(1)}
        P[(a, 'R')] = {'F': Q(1)}
    return g


def two_components():
    """Team of two; X_+(s) = {XY, YX} (two isolated product points).
    XY: L, R -> lottery 1/2 (both tight, both progress).
    YX: L -> lottery 1/2, R -> loop (tight, no progress).  XX, YY -> F.
    Value 1/2, attained by stationary XY only; YX is locally optimal but fails."""
    g = {'live': ['s'], 'team': {'s': [['X', 'Y'], ['X', 'Y']]}, 'opp': {'s': ['L', 'R']}, 'P': {'s': {}}}
    P = g['P']['s']
    P[(('X', 'Y'), 'L')] = lot(H)
    P[(('X', 'Y'), 'R')] = lot(H)
    P[(('Y', 'X'), 'L')] = lot(H)
    P[(('Y', 'X'), 'R')] = {'s': Q(1)}
    for a in (('X', 'X'), ('Y', 'Y')):
        P[(a, 'L')] = {'F': Q(1)}
        P[(a, 'R')] = {'F': Q(1)}
    return g


def all_optimal():
    """Every team product is locally optimal (team action irrelevant): an MDP for the opponent.
    s: L -> lottery 1/2, R -> u.   u: L -> lottery 1/2, R -> T 1/2, s 1/2.
    z: everything loops (value 0; every number is a fixed point of F_+ at z).
    y: L -> lottery 1/2, R -> y (self-loop; value 0 although 1/2 is a fixed point)."""
    g = {'live': ['s', 'u', 'z', 'y'], 'team': {}, 'opp': {}, 'P': {'s': {}, 'u': {}, 'z': {}, 'y': {}}}
    for st in g['live']:
        g['team'][st] = [['X', 'Y'], ['X', 'Y']]
        g['opp'][st] = ['L', 'R']
    for a in 'XY':
        for b in 'XY':
            g['P']['s'][((a, b), 'L')] = lot(H)
            g['P']['s'][((a, b), 'R')] = {'u': Q(1)}
            g['P']['u'][((a, b), 'L')] = lot(H)
            g['P']['u'][((a, b), 'R')] = {'T': H, 's': H}
            g['P']['y'][((a, b), 'L')] = lot(H)
            g['P']['y'][((a, b), 'R')] = {'y': Q(1)}
            for o in 'LR':
                g['P']['z'][((a, b), o)] = {'z': Q(1)}
    return g


def progress_through_zero():
    """Rank progress through a value-0 live state.  s (team of two):
    XY: L -> 1/2 T, 1/2 z (z has value 0);  R -> lottery 1/2.  other tuples: L,R -> F with prob 1.
    z loops forever.  r(s) = 1/2, attained by XY; the progress of L is partly into z (rank 0)."""
    g = {'live': ['s', 'z'], 'team': {}, 'opp': {}, 'P': {'s': {}, 'z': {}}}
    g['team']['s'] = [['X', 'Y'], ['X', 'Y']]
    g['opp']['s'] = ['L', 'R']
    for a in 'XY':
        for b in 'XY':
            if (a, b) == ('X', 'Y'):
                g['P']['s'][((a, b), 'L')] = {'T': H, 'z': H}
                g['P']['s'][((a, b), 'R')] = lot(H)
            else:
                g['P']['s'][((a, b), 'L')] = {'F': Q(1)}
                g['P']['s'][((a, b), 'R')] = {'F': Q(1)}
    g['team']['z'] = [['*']]
    g['opp']['z'] = ['*']
    g['P']['z'][(('*',), '*')] = {'z': Q(1)}
    return g
