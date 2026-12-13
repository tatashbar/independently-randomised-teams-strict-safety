"""Small games for the rank test of Section 3. Run: python3 -I -B safety_rank_games.py"""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from safety_rank_engine import analyse

F25, F35 = Fr(2, 5), Fr(3, 5)
EXIT = {'bad': F25, 'good': F35}


def absorbing(s):
    return {s: Fr(1)}


def base(states, T):
    return {'states': states, 'T': set(T)}


# ---------------------------------------------------------------- Example 18
def sec6(variant=False):
    g = base(['s', 'bad', 'good'], ['bad'])
    g['team'] = {'s': [2, 2], 'bad': [], 'good': []}
    g['opp'] = {'s': ['A', 'B'], 'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s != 's':
            return absorbing(s)
        XX = (a == (0, 0))
        if b == 'A':
            return dict(EXIT) if XX else {'s': Fr(1)}
        if variant:
            return dict(EXIT)
        return {'good': Fr(1)} if XX else dict(EXIT)
    g['kern'] = kern
    g['m'] = {'s': F25, 'bad': Fr(1), 'good': Fr(0)}
    return g


# ---------------------------------------------------------------- Hide-or-Run, team of one
def hide_or_run():
    # team = snowball thrower (wants to avoid 'home'); opponent = hider (wants home)
    g = base(['h', 'home', 'wet'], ['home'])
    g['team'] = {'h': [2], 'home': [], 'wet': []}       # action 0 = throw, 1 = wait
    g['opp'] = {'h': ['hide', 'run'], 'home': ['-'], 'wet': ['-']}

    def kern(s, a, b):
        if s != 'h':
            return absorbing(s)
        throw = (a == (0,))
        if b == 'hide':
            return {'home': Fr(1)} if throw else {'h': Fr(1)}
        return {'wet': Fr(1)} if throw else {'home': Fr(1)}
    g['kern'] = kern
    g['m'] = {'h': Fr(1), 'home': Fr(1), 'wet': Fr(0)}
    return g


# ---------------------------------------------------------------- matching-pennies retry (reacher wins a.s.)
def pennies():
    # team one member, 2 actions; opponent 2 actions; mismatch -> bad, match -> retry
    g = base(['s', 'bad', 'good'], ['bad'])
    g['team'] = {'s': [2], 'bad': [], 'good': []}
    g['opp'] = {'s': ['0', '1'], 'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s != 's':
            return absorbing(s)
        return {'s': Fr(1)} if str(a[0]) == b else {'bad': Fr(1)}
    g['kern'] = kern
    g['m'] = {'s': Fr(1), 'bad': Fr(1), 'good': Fr(0)}
    return g


# ---------------------------------------------------------------- E1: exact-zero leakage
def e1(eps=Fr(1, 1000)):
    g = base(['s1', 's2', 'bad', 'good'], ['bad'])
    g['team'] = {'s1': [], 's2': [2, 2], 'bad': [], 'good': []}
    g['opp'] = {'s1': ['R', 'Q'], 's2': ['A', 'B'], 'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s in ('bad', 'good'):
            return absorbing(s)
        if s == 's1':
            if b == 'R':
                return {'s2': eps, 'bad': (1 - eps) * F25, 'good': (1 - eps) * F35}
            return {'bad': Fr(1, 5), 'good': Fr(4, 5)}
        XX = (a == (0, 0))
        if b == 'A':
            return dict(EXIT) if XX else {'s2': Fr(1)}
        return {'good': Fr(1)} if XX else dict(EXIT)
    g['kern'] = kern
    g['m'] = {'s1': F25, 's2': F25, 'bad': Fr(1), 'good': Fr(0)}
    return g


# ---------------------------------------------------------------- E2: order of the iterations
def e2():
    g = base(['s1', 's2', 'bad', 'good'], ['bad'])
    g['team'] = {k: [] for k in g['states']}
    g['opp'] = {'s1': ['R'], 's2': ['R'], 'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s in ('bad', 'good'):
            return absorbing(s)
        if s == 's1':
            return {'bad': Fr(1, 4), 'good': Fr(1, 4), 's2': Fr(1, 2)}
        return {'s1': Fr(1)}
    g['kern'] = kern
    g['m'] = {'s1': Fr(1, 2), 's2': Fr(1, 2), 'bad': Fr(1), 'good': Fr(0)}
    return g


# ---------------------------------------------------------------- E3: Example 18 gadget on a 2-cycle
def e3(exit_at_s2):
    g = base(['s1', 's2', 'bad', 'good'], ['bad'])
    g['team'] = {'s1': [2, 2], 's2': [], 'bad': [], 'good': []}
    g['opp'] = {'s1': ['A', 'B'], 's2': ['back', 'out'] if exit_at_s2 else ['back'],
                'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s in ('bad', 'good'):
            return absorbing(s)
        if s == 's2':
            return {'s1': Fr(1)} if b == 'back' else dict(EXIT)
        XX = (a == (0, 0))
        if b == 'A':
            return dict(EXIT) if XX else {'s2': Fr(1)}
        return {'good': Fr(1)} if XX else dict(EXIT)
    g['kern'] = kern
    g['m'] = {'s1': F25, 's2': F25, 'bad': Fr(1), 'good': Fr(0)}
    return g


# ---------------------------------------------------------------- E4: band that must use an earlier band
def e4():
    """s2 = Example 18 gadget (first band). At s1 the team (two members) chooses p=P(XX);
    reply A: XX -> s2, other tuples retry at s1 (tight, progress to U only via s2);
    reply B: XX -> good, others exit 2/5 bad (tight iff p=0);
    reply C: exit 2/5 bad with prob 1 but only after passing through s2 w.p. 1/2:
             C: s2 w.p. 1/2, exit (2/5 bad) w.p. 1/2 at every tuple  (tight, leaks into s2).
    At Y=S, C gives uniform progress 1/2 -> s1 in A_-(S). After removing s2,
    C leaks into Z={s2}; A has P(S minus Y) = p > 0 or progress 0.  Expected: s1 not in W_-."""
    g = base(['s1', 's2', 'bad', 'good'], ['bad'])
    g['team'] = {'s1': [2, 2], 's2': [2, 2], 'bad': [], 'good': []}
    g['opp'] = {'s1': ['A', 'B', 'C'], 's2': ['A', 'B'], 'bad': ['-'], 'good': ['-']}

    def kern(s, a, b):
        if s in ('bad', 'good'):
            return absorbing(s)
        XX = (a == (0, 0))
        if s == 's2':
            if b == 'A':
                return dict(EXIT) if XX else {'s2': Fr(1)}
            return {'good': Fr(1)} if XX else dict(EXIT)
        if b == 'A':
            return {'s2': Fr(1)} if XX else {'s1': Fr(1)}
        if b == 'B':
            return {'good': Fr(1)} if XX else dict(EXIT)
        return {'s2': Fr(1, 2), 'bad': Fr(1, 5), 'good': Fr(3, 10)}
    g['kern'] = kern
    g['m'] = {'s1': F25, 's2': F25, 'bad': Fr(1), 'good': Fr(0)}
    return g


if __name__ == '__main__':
    which = sys.argv[1:] or ['sec6', 'sec6v', 'hor', 'pennies', 'e1', 'e2', 'e3a', 'e3b', 'e4']
    table = {'sec6': ('Example 18', lambda: sec6(False)),
             'sec6v': ('Example 18, state f (B exits 2/5 at every tuple)', lambda: sec6(True)),
             'hor': ('Hide-or-Run, team of one, t=0', hide_or_run),
             'pennies': ('Matching-pennies retry, team of one, t=0', pennies),
             'e1': ('E1 exact-zero leakage', e1),
             'e2': ('E2 order of the two iterations (team has no choice)', e2),
             'e3a': ('E3a Example 18 gadget on a 2-cycle', lambda: e3(False)),
             'e3b': ('E3b same with an exit reply at s2', lambda: e3(True)),
             'e4': ('E4 band that must use an earlier band', e4)}
    for k in which:
        analyse(*table[k][0:1], table[k][1]())
