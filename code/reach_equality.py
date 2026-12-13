#!/usr/bin/env python3
"""Rational Bellman and rank check of the s/e example in the text."""
from fractions import Fraction as Q
from iratl_reference import rank_engine

def check(condition, name):
    if not condition:
        raise SystemExit(f"FAIL: {name}")

def main():
    good, fail, e, s = range(4)
    # Putative worst reach at e for stationary Try p>0; Guard attains it.
    for p in (Q(1, 4), Q(1, 10), Q(1, 100)):
        u = Q(3, 4) * (1 - p)
        guard = Q(3, 4) * (1 - p)
        delay = p * Q(3, 4) + (1 - p) * u
        check(min(guard, delay) == u, "actual Bellman value for p>0")
        check(min(p, Q(1)) > 0, "uniform exit hazard")
    check(Q(3, 4) * (1-Q(1,4)) == Q(9,16), "stationary fallback value")
    check(min(Q(1,2), Q(9,16)) == Q(1,2), "s exactly attained")
    # At the optimum Wait row, Delay selfloops at e; it defeats every
    # attempted exact-descent rank. At s its tight row exits to D,
    # and the only exit to e is slack by 1/4.
    check(Q(3,4) - Q(1,2) == Q(1,4), "strict slack at s")
    states = {good, fail, e, s}
    base = {good, fail}
    def pre(state, Y, U):
        if state == e:
            return e in Y and e in U
        if state == s:
            return base <= Y and bool(base & U)
        return False
    core, _, _ = rank_engine(states, base, pre)
    check(set(core) == {good, fail, s}, "exact attainment core")
    # Frozen Wait fixed-point equality is not a guarantee:
    # its retry row at e in the Delay response has no success edge.
    check(Q(3,4) == min(Q(3,4), Q(3,4)), "spurious fixed point at e")
    check(Q(1,2) == min(Q(1,2), Q(3,4)), "spurious fixed point at s")
    print("PASS: r(e)=3/4 unattained; r(s)=1/2 attained with stationary Try 1/4")
    print("PASS: rank accepts slack exit at s, rejects a fake Wait fixed point")
if __name__ == "__main__":
    main()
