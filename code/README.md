# Code

Thirteen Python 3 programs (sixteen files with the three modules they import). Six came with the first version of
the text; seven were written separately to check its examples and constructions. No program uses the network or
writes a file; each only prints. The saved output of each program is in `outputs/`, as produced by the commands below
with Python 3.11 on a Windows 11 machine, with LF line endings (on Windows compare with `diff --strip-trailing-cr`).

The statements of the text are established by its proofs; the programs check examples and finite instances.
Run every command from this folder. Several programs check with `assert` statements: do not run them with
`python -O` or with `PYTHONOPTIMIZE` set, since assertions would then be skipped silently (`-I` ignores that
variable). Example numbers refer to the text: Example 18 (strict safety at the value), Example 19 (reachability at
the value, a team of one), Example 20 (anti-coordination); Theorem 13 (strict safety is complete for the existential
theory of the reals) and Theorem 17 (full quantitative IRATL).

Packages: `equality_examples.py`, `reach_equality.py`, `iratl_reference.py`, `hardness_gate_fixtures.py`,
`parity_clock.py`, `safety_rank_engine.py`, `safety_rank_games.py` and `anti_coordination.py` use only the standard
library. `recompute_examples.py` needs `sympy`. `reach_exact_suite.py`, `gate_check.py` and `clock_check.py` need the
Python package `z3-solver` (the saved outputs were made with the version that reports `5.4.1`), and
`reach_exact_suite.py` also `numpy`. `verify_iratl_libz3.py` and `smt_examples.py` need a Z3 shared library; the
saved outputs were made with the `libz3.dll` that is installed inside the `z3-solver` package
(`.../site-packages/z3/lib/libz3.dll`), passed by path. Their results are given as saved outputs.

## Programs of the first version

These six programs are unchanged in every computing line. Words in comments and docstrings were changed (for example
"the paper" became "the text" in one docstring), and one printed line of `equality_examples.py` was reworded so that
it now reads `PASS exact real-p rank test: W = {bad, f, good}` (only the word before the colon changed); its saved
output was regenerated. All other printed lines are
identical to those recorded with the first version. Two of the programs import `iratl_reference.py`; under `-I` the
program's folder is not on the module path, so the commands below put it there with `runpy`. Without `-I`,
`python3 -B reach_equality.py` and `python3 -B verify_iratl_libz3.py` also work from this folder.

### equality_examples.py

Command: `python3 -I -B equality_examples.py` (under a second).

What it checks. On Example 18 (states `s` and `f`, team actions written X/W) it runs the nested test of Section 3
(outer greatest fixed point in Y, inner least fixed point in U) exactly over the whole product domain, reduced exactly
to the scalar p = Pr(XX), and finds W_- = {bad, f, good}. It also checks the identity "A until n, then B gives bad
probability (2/5)(1 - S_n p_n)" on short prefixes, the schedule p_n = 4^{-n-1} for n < 24, and a few periodic
schedules.

What it does not check. The hazard value 2/5 is an input, not computed (a wrong input or a changed game that keeps s
outside W_- would still print PASS). The printed words "pointwise yes", "infinite public memory" and "weak >=3/5 yes"
are not computed; they rest on Theorem 6, Proposition 7 and the analysis of Example 18 in the text. Infinite play is
not simulated. All checks are assertions.

### reach_equality.py

Command: `python3 -I -B -c "import sys, runpy; sys.path.insert(0, '.'); sys.argv = sys.argv[1:]; runpy.run_path(sys.argv[0], run_name='__main__')" reach_equality.py` (under a second).

What it checks. Arithmetic on the numbers of Example 19 (for example min(1/2, 9/16) = 1/2 and that Delay is at
least Guard at three values of the Try probability) and the rank iteration of Section 4 driven by predecessor answers.

What it does not check. The program contains no transition table. The predecessor answers are written by hand into
the program, so the core {success, failure, s} follows from them. The values r(e) = 3/4, r(s) = 1/2, the
non-attainment at e and the actual guarantee 0 of always Wait are not computed (`recompute_examples.py`,
`smt_examples.py` and `reach_exact_suite.py` compute them).

### iratl_reference.py

Commands: `python3 -I -B iratl_reference.py demo` (under a second); `python3 -I -B iratl_reference.py --help`.

What it contains. Input validation for games given in JSON (exact rationals, stochastic rows); the nested rank
iteration of Sections 3 and 4, which takes the answers to the local predecessor questions as inputs (a list of
supplied facts); and generators of SMT-LIB queries for "v is the least supersolution", for the two predecessors and
for stationary thresholds. `demo` runs the rank iteration on two demonstration games with one live state and a team
of ONE player, with the predecessor answer supplied by hand, and checks the generated queries only as strings.

What it does not check. It never decides a predecessor question; changing the demonstration games does not change its
output. The demonstration games are not the examples of the text.

### verify_iratl_libz3.py

Command (with the path of a Z3 shared library in the variable `IRATL_LIBZ3`; without it the program looks for a
system library and stops if there is none): `IRATL_LIBZ3=/path/to/libz3.dll python3 -I -B -c "import sys, runpy; sys.path.insert(0, '.'); sys.argv = sys.argv[1:]; runpy.run_path(sys.argv[0], run_name='__main__')" verify_iratl_libz3.py` (about a second).

What it checks. Eighteen queries generated by `iratl_reference.py`, solved by Z3, on the two demonstration games
(team of one): least values, the first inner step of each predecessor, and stationary thresholds. A timeout would be
reported as an error.

What it does not check. The games of the text; teams of two; the outer iteration. The answers rest on the solver;
no certificates are produced.

### hardness_gate_fixtures.py

Command: `python3 -I -B hardness_gate_fixtures.py` (about 2 seconds).

What it checks. For a toy two-feature system (one feasible, one infeasible instance) the rows of the gadget of
Theorem 13 are distributions, and the one-step drifts of the potential (0 under A, -c y under B, eta y times the
form under a check) hold exactly; the drifts are multilinear, so agreement on the grid used proves them for all
real arguments. It checks the identity for "A until n, then B", the arithmetic of the infeasibility margin, and that a
shared lottery satisfies the checks that products cannot.

What it does not check. The printed words "strict safety > 3/5" and "strict safety fails" rest on the proof of
Theorem 13, not on a computation; the value 2/5 of the gadget, infinite play, the reduction from ETR-INV and its
size are not checked. All checks are assertions.

### parity_clock.py

Command: `python3 -I -B parity_clock.py` (under a second).

What it checks. The timing of the registers in the lower bound of Theorem 17 (the truth of the register states at
levels 2i - 1 and 2i) and the two affine bit-copy checks, on one sequence of four one-variable questions, with a
scalar in place of the team's product.

What it does not check. The arena with two team members, the bilinear reading, the choice of eta, model checking
on a real game, and Lemma 16 (`clock_check.py` treats the product version).

## Programs written to check the text

### recompute_examples.py

Command: `python3 -I -B recompute_examples.py` (about 5 seconds; needs `sympy`).

What it checks. Every number of Examples 18 and 19, exactly: the closed forms of the Bellman operators and the
identities F(v) - v = (v - 2/5)^2/(4/5 - v) and (v - 3/4)^2/(3/2 - v), from which 2/5 and 3/4 are the least
fixed points; tight replies; the rank sets; the bad probability of "A until n, then B" for n < 80 under the schedule
4^{-n-1}; the survival bound; the guarantees of stationary Try probabilities; and the two demonstration games of
`iratl_reference.py`. Each line says AGREES when the computed value equals the value stated in the text.

What it does not check. Three lines of Example 19 are stated, not computed, and are marked by their wording: that e
is in no ranked core, that the core is {success, failure, s}, and that always Wait guarantees 0 (these are computed by
`smt_examples.py` and `reach_exact_suite.py`). Infinite play is analysed in the text.

### smt_examples.py

Command: `python3 -I -B smt_examples.py . /path/to/libz3.dll` (about a second). Argument 1 is the folder that contains
`iratl_reference.py`, argument 2 the Z3 shared library.

What it checks. Sixteen queries generated by `iratl_reference.py` for Examples 18 and 19 (entered by hand from the
tables of the text), solved by Z3: the least safety and reachability supersolutions, the predecessors (Pre_- false at
s and true at f; Pre_+ false at e and true at s), and stationary thresholds.

What it does not check. Only the first inner step of each predecessor; the answers rest on the solver.

### safety_rank_engine.py and safety_rank_games.py

Command: `python3 -I -B safety_rank_games.py` (about 150 seconds; standard library). Optional arguments select games
(`sec6`, `sec6v`, `hor`, `pennies`, `e1`, `e2`, `e3a`, `e3b`, `e4`).

What it checks. The nested test of Section 3 in the order of the text (nu Y . mu U) and in the other order, on
Example 18 (state s, and state f as a separate game whose live state is also named s), Hide-or-Run and a
matching-pennies game with a team of one, the game with exact-zero leakage of Section 3 (E1), the game showing that
the other order is wrong (E2), and three further games (E3a, E3b, E4). Supersolution checks, membership in the
locally optimal set, tightness and the exact-zero leakage test are exact.

What it does not check. Products are sampled on a grid (0, 1, k/16, 2^{-j} and 1 - 2^{-j} for j up to 40), so the
step from "infimum of progress over the grid" to "infimum over all locally optimal products" is a sampling step; the
printed infimum is the evidence. The hazard values are entered and checked as supersolutions on the grid, with a
floating value iteration as a guide.

### reach_exact_suite.py, reach_lib.py and reach_games.py

Command: `python3 -I -B reach_exact_suite.py` (about 5 seconds; needs `z3-solver` and `numpy`).

What it checks. For Example 19 (team of one, and two versions with two members), Hide-or-Run (three versions), a game
that needs the outer iteration, Example 20, a game with two isolated optimal products, an opponent decision process
with value-zero self-loops and a game with progress through a value-zero state: that a candidate value is an exact
fixed point of F_+ (Z3, max over products of min over pure replies) and is reached by exact guarantees of stationary
products, so that it is the value; the largest ranked core, by one Z3 query per support pattern; and the stitched
stationary policy of the proof of Theorem 11, evaluated exactly against the opponent's best deterministic stationary
reply. It also prints the fake fixed point of always Wait in Example 19 and the table of stationary Try probabilities
(1/4, 1/3, 1/2, 3/4) with the resulting guarantees.

What it does not check. History-dependent team policies; the answers of the support-pattern queries rest on Z3.

### gate_check.py

Command: `python3 -I -B gate_check.py` (about 25 seconds; needs `z3-solver`).

What it checks. The reduction of Theorem 13 on three small ETR-INV instances (one feasible, two infeasible, one of
them only through a product): the bilinear system over two simplices is satisfiable exactly for the feasible one
(Z3); the rows of the gadget are distributions and the drift identities hold exactly at random rational points;
finite-horizon exact opponent values (always quiet gives 2/5; the feasible schedule y_n = 2^{-n-2} gives values below
2/5 that increase towards 2/5; on infeasible instances twenty random schedules with a positive activation let the
opponent exceed 2/5 within 40 steps); and that the shared-randomness relaxation is satisfiable for the instance that
is infeasible only through a product. The line for N = 40 prints a decimal rounding of a value below 2/5.

What it does not check. Infinite play and general instances; the argument for them is the proof of Theorem 13.

### clock_check.py

Command: `python3 -I -B clock_check.py` (about 3 seconds; needs `z3-solver`).

What it checks. The lower-bound game of Theorem 17 with an actual two-member product team, for four toy questions
(one with an irrational witness): every row is a distribution, the success probability equals 1/2 + eta times the
bilinear form on random products, and, with Z3 deciding each one-step question, the formulas Phi_k give the register
truths of the proof (levels 2i - 1 and 2i) and the right final answer.

What it does not check. Lemma 16 (the interpreter) and general instances.

### anti_coordination.py

Command: `python3 -I -B anti_coordination.py` (about 6 seconds; standard library).

What it checks. Example 20 exactly: the mixed product (1/2, 1/2) has a one-step law that does not depend on the reply
and guarantees exactly 1/6; at v = 1/6 the one-step value of every product on a grid of 181 x 181 rationals is at most
1/6 (the text proves it for all products; the program also checks the three edge identities used there); the locally
optimal grid products are XY, YX and (1/2, 1/2) only; XY and YX guarantee 0; shared randomness guarantees 1/2.

What it does not check. The bound for products off the grid (proved in the text).
