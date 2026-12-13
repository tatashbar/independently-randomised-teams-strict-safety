#!/usr/bin/env python3
"""Rational regression for the signed-register, one-occurrence lower-bound gadget."""
from fractions import Fraction as Q

def feasible(constraints):
    lo, hi = Q(0), Q(1)
    # a*x+b >= 1/2, where each checker has an affine success probability.
    for a, b in constraints:
        if a > 0:
            lo = max(lo, (Q(1,2)-b)/a)
        elif a < 0:
            hi = min(hi, (Q(1,2)-b)/a)
        elif b < Q(1,2):
            return False
    return lo <= hi

def signed_registers():
    # b0: feasible; each later question is "x=0 and x=previous bit?"
    # The intended stabilized answer sequence is True,False,True,False.
    n, eta = 4, Q(1,8)
    T, F = "T", "F"
    signs = {(i, s): False for i in range(n) for s in "+-"}
    signs[T], signs[F] = True, False
    def step(bits):
        y = {T: not bits[F], F: not bits[T]}
        def p(destination):
            return int(bits[destination])
        for i in range(n):
            y[i, "+"] = not bits[i, "-"]
            # Send .5-eta*x to T and rest to F for x<=0.
            checks = [(-eta*(p(T)-p(F)), Q(1,2)*(p(T)+p(F)))]
            if i:
                # x<=b and x>=b, with mass eta to the respective signed flag.
                checks.append((-eta*(p(T)-p(F)),
                               Q(1,2)*p(T)+(Q(1,2)-eta)*p(F)+eta*p((i-1, "+"))))
                checks.append((eta*(p(T)-p(F)),
                               (Q(1,2)-eta)*p(T)+Q(1,2)*p(F)+eta*p((i-1, "-"))))
            y[i, "-"] = not feasible(checks)
        return y
    expected = [True,False,True,False]
    for k in range(1, 2*n+1):
        signs = step(signs)
        if signs[T] is not True or signs[F] is not False:
            raise SystemExit("FAIL: constant states did not stabilize")
        for i, b in enumerate(expected):
            if k >= 2*(i+1)-1 and signs[i, "-"] != (not b):
                raise SystemExit("FAIL: minus register")
            if k >= 2*(i+1) and signs[i, "+"] != b:
                raise SystemExit("FAIL: plus register")
    print("PASS: exact affine checker probabilities and signed-register schedule")
    print("This finite fixture does not implement a general ETR oracle.")

if __name__ == "__main__":
    signed_registers()
