#!/usr/bin/env python3
"""The SMT-LIB generator of iratl_reference.py applied to Examples 18 and 19 of the text
(games entered by hand from the tables of the text), solved with a Z3 shared library.
Argument 1: folder that contains iratl_reference.py. Argument 2: path of the Z3 library."""
import sys
from ctypes import CDLL, c_void_p, c_char_p
from fractions import Fraction

sys.path.insert(0, sys.argv[1])
from iratl_reference import Game, smt_pre, smt_value, smt_stationary  # noqa: E402

z3 = CDLL(sys.argv[2])
z3.Z3_mk_config.restype = c_void_p
z3.Z3_mk_context.argtypes = [c_void_p]
z3.Z3_mk_context.restype = c_void_p
z3.Z3_del_config.argtypes = [c_void_p]
z3.Z3_del_context.argtypes = [c_void_p]
z3.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
z3.Z3_eval_smtlib2_string.restype = c_char_p


def solve(prog):
    cfg = z3.Z3_mk_config()
    ctx = z3.Z3_mk_context(cfg)
    z3.Z3_del_config(cfg)
    try:
        return z3.Z3_eval_smtlib2_string(ctx, ("(set-option :timeout 20000)\n" + prog).encode()).decode().strip()
    finally:
        z3.Z3_del_context(ctx)


def ex1(variant_f):
    # states: 0 live (s or f), 1 bad (target for hazard), 2 good. Team actions 0=Y, 1=X.
    ex = ["0", "2/5", "3/5"]
    retry = ["1", "0", "0"]
    good = ["0", "0", "1"]
    rows = []
    for a1 in (0, 1):
        for a2 in (0, 1):
            xx = a1 == 1 and a2 == 1
            A = ex if xx else retry
            B = (ex if variant_f else good) if xx else ex
            rows.append([A, B])
    return Game.parse({"actions": [[2, 2], [1, 1], [1, 1]], "opponents": [2, 1, 1], "target": [1],
                       "transitions": [rows, [[["0", "1", "0"]]], [[good]]]})


def ex2():
    # states: 0=e, 1=s, 2=success (target), 3=failure. e: team 0=Wait, 1=Try; opp 0=Guard, 1=Delay.
    e_rows = [[["0", "0", "3/4", "1/4"], ["1", "0", "0", "0"]],      # Wait
              [["0", "0", "0", "1"], ["0", "0", "3/4", "1/4"]]]      # Try
    s_rows = [[["0", "0", "1/2", "1/2"], ["1", "0", "0", "0"]]]
    return Game.parse({"actions": [[2], [1], [1], [1]], "opponents": [2, 2, 1, 1], "target": [2],
                       "transitions": [e_rows, s_rows, [[["0", "0", "1", "0"]]], [[["0", "0", "0", "1"]]]]})


def show(label, prog, expected):
    got = solve(prog)
    print(("OK  " if got == expected else "BAD ") + f"{label}: {got} (expected {expected})")


for vf in (False, True):
    G = ex1(vf)
    tag = "f" if vf else "s"
    show(f"Ex18 {tag}: (2/5,1,0) is the least safety supersolution", smt_value(G, "safety", ["2/5", "1", "0"]), "sat")
    show(f"Ex18 {tag}: (1/2,1,0) is NOT least", smt_value(G, "safety", ["1/2", "1", "0"]), "unsat")
    show(f"Ex18 {tag}: safety Pre_-(S,D) at the live state", smt_pre(G, "safety", 0, {0, 1, 2}, {1, 2}, ["2/5", "1", "0"]),
         "sat" if vf else "unsat")
    show(f"Ex18 {tag}: stationary safety >= 3/5", smt_stationary(G, "safety", 0, ">=", Fraction(3, 5)), "sat")
    show(f"Ex18 {tag}: stationary safety > 3/5", smt_stationary(G, "safety", 0, ">", Fraction(3, 5)), "unsat")

G = ex2()
v = ["3/4", "1/2", "1", "0"]
show("Ex19: (3/4,1/2,1,0) is the least reach supersolution", smt_value(G, "reach", v), "sat")
show("Ex19: reach Pre at e with U=D", smt_pre(G, "reach", 0, {0, 1, 2, 3}, {2, 3}, v), "unsat")
show("Ex19: reach Pre at s with U=D", smt_pre(G, "reach", 1, {0, 1, 2, 3}, {2, 3}, v), "sat")
show("Ex19: stationary reach >= 1/2 from s", smt_stationary(G, "reach", 1, ">=", Fraction(1, 2)), "sat")
show("Ex19: stationary reach >= 3/4 from e", smt_stationary(G, "reach", 0, ">=", Fraction(3, 4)), "unsat")
show("Ex19: stationary reach >= 7/10 from e", smt_stationary(G, "reach", 0, ">=", Fraction(7, 10)), "sat")
