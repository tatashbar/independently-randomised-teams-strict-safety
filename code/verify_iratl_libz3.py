#!/usr/bin/env python3
"""Optional execution check for iratl_reference.py via a system libz3.

The main demo has no dependencies. This script needs a system Z3 library
with Z3_eval_smtlib2_string; override it via IRATL_LIBZ3 if necessary.
It tests the finite examples, not a general RCF solving guarantee.
"""
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from fractions import Fraction
import os
from iratl_reference import demo_game, smt_pre, smt_stationary, smt_value

name = os.environ.get("IRATL_LIBZ3") or find_library("z3")
if not name:
    raise SystemExit("optional libz3 shared library is not installed")
z3 = CDLL(name)
z3.Z3_mk_config.restype = c_void_p
z3.Z3_mk_context.argtypes = [c_void_p]
z3.Z3_mk_context.restype = c_void_p
z3.Z3_del_config.argtypes = [c_void_p]
z3.Z3_del_config.restype = None
z3.Z3_del_context.argtypes = [c_void_p]
z3.Z3_del_context.restype = None
z3.Z3_eval_smtlib2_string.argtypes = [c_void_p,c_char_p]
z3.Z3_eval_smtlib2_string.restype = c_char_p

def solve(program):
    cfg=z3.Z3_mk_config()
    ctx=z3.Z3_mk_context(cfg)
    z3.Z3_del_config(cfg)
    try:
        return z3.Z3_eval_smtlib2_string(
            ctx,("(set-option :timeout 5000)\n"+program).encode()
        ).decode().strip()
    finally:
        z3.Z3_del_context(ctx)

def check(label, program, expected):
    found=solve(program)
    if found != expected:
        raise RuntimeError(f"{label}: expected {expected}, got {found}")
    print(f"{label}: {found}")

for ctrl in (False,True):
    G=demo_game(ctrl)
    name="control" if ctrl else "pinched"
    for mode in ("safety","reach"):
        check(f"{name} {mode} least value",smt_value(G,mode,["1/2","1","0"]),"sat")
        for val in (["1/2","1","0"],None):
            label="supplied" if val else "symbolic"
            check(f"{name} {mode} predecessor ({label} value)",
                  smt_pre(G,mode,0,{0,1,2},{1,2},val),
                  "sat" if ctrl else "unsat")
    for mode,op,expected in (("reach",">=","sat" if ctrl else "unsat"),
                             ("safety",">=","sat"),("safety",">","unsat")):
        check(f"{name} stationary {mode} {op} 1/2",
              smt_stationary(G,mode,0,op,Fraction(1,2)),expected)
print("PASS: 18 exact solver checks")
