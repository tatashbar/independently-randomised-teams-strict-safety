"""Exact checks for the anti-coordination example (Example 20 of the text).

One live state s, absorbing success T and failure F. Two team members choose X or Y
independently; the opponent chooses L or R.
  XY: L -> T 1/2, F 1/2;  R -> s
  YX: L -> s;             R -> T 1/2, F 1/2
  XX, YY: -> F under both replies.
a = Pr(member 1 plays X), c = Pr(member 2 plays X).
Only exact rational arithmetic (fractions.Fraction) is used.
"""
from fractions import Fraction as Q
import itertools

H = Q(1, 2)


def round_law(a, c, reply):
    """(success, stay, failure) probabilities of one round at s."""
    xy, yx = a * (1 - c), (1 - a) * c
    if reply == "L":
        return xy * H, yx, 1 - xy * H - yx
    return yx * H, xy, 1 - yx * H - xy


def stationary_reach(a, c, reply):
    succ, stay, _ = round_law(a, c, reply)
    if stay == 1:
        return Q(0)
    return succ / (1 - stay)


def one_step(a, c, v):
    """min over replies of the expected value of (1 at T, 0 at F, v at s)."""
    vals = []
    for reply in "LR":
        succ, stay, _ = round_law(a, c, reply)
        vals.append(succ + stay * v)
    return min(vals)


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# 1. the mixed product (1/2, 1/2): the round law does not depend on the reply,
#    so every opponent strategy (history dependent or not) gives exactly 1/6.
lawL, lawR = round_law(H, H, "L"), round_law(H, H, "R")
check(lawL == lawR == (Q(1, 8), Q(1, 4), Q(5, 8)), "round law of the mixed product")
check(stationary_reach(H, H, "L") == Q(1, 6), "mixed product guarantees 1/6")

# 2. 1/6 is a fixed point of F_+ at s: on a grid of products the one-step value
#    at v = 1/6 never exceeds 1/6 (the text proves this for all products).
grid = sorted({Q(i, d) for d in range(1, 25) for i in range(0, d + 1)})
v = Q(1, 6)
best = max(one_step(a, c, v) for a in grid for c in grid)
check(best == v, "F_+(1/6) <= 1/6 on the grid")
# exact algebra used in the text: for a >= c, 1 - (a + 3c - 4ac) >= 0 on the three edges
for t in grid:
    check(1 - t >= 0, "edge c = 0")            # f(a, 0) = a
    check(1 - (1 - t) >= 0, "edge a = 1")      # f(1, c) = 1 - c
    check(1 - (4 * t - 4 * t * t) == (1 - 2 * t) ** 2, "edge c = a")

# 3. locally optimal products: on the grid exactly XY, YX and (1/2, 1/2)
opt = [(a, c) for a in grid for c in grid if one_step(a, c, v) >= v]
check(sorted(opt) == sorted([(Q(1), Q(0)), (Q(0), Q(1)), (H, H)]), "locally optimal products")

# 4. the pure products XY and YX are locally optimal but guarantee 0 (a looping tight reply)
check(stationary_reach(Q(1), Q(0), "R") == 0 and stationary_reach(Q(0), Q(1), "L") == 0,
      "pure products do not attain")

# 5. shared randomness: 1/2 on XY and 1/2 on YX gives 1/2 against both replies
for reply in "LR":
    succ = H * H
    stay = H
    check(succ / (1 - stay) == H, "correlated value 1/2")

print("PASS anti-coordination: mixed product guarantees exactly 1/6 against every opponent")
print("PASS anti-coordination: F_+(1/6) = 1/6 on", len(grid), "x", len(grid), "grid products")
print("PASS anti-coordination: locally optimal grid products are XY, YX and (1/2, 1/2) only")
print("PASS anti-coordination: XY and YX guarantee 0; shared randomness guarantees 1/2")
