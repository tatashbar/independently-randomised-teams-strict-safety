# Quantitative Verification of Independently Randomised Teams: A Nested Fixed-Point Test for Strict Safety Thresholds without Shared Randomness

Tohid Atashbar. Version v1.0, 13 December 2026. Not yet peer reviewed.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25139723 (all versions). Version 1.0: https://doi.org/10.5281/zenodo.25139724 .

## What this is

A text in theoretical computer science (`paper/independently_randomised_teams.pdf`, with its LaTeX source
`paper/independently_randomised_teams.tex`) and the programs that check its examples and finite instances, with their
saved outputs.

- `paper/`: the text and its source.
- `code/`: Python programs and `README.md`, which describes every program.
- `code/outputs/`: the saved output of each program.

## The question

A team of players plays a finite concurrent stochastic game against an opponent. The team members agree on a policy
but draw their actions independently, so the team's joint action at each step follows a product distribution; all
players see the sequence of states only. Brice, Henzinger, Montaseri, Shafiee and Thejaswini (CAV 2026, Problem 4)
asked whether such a team can guarantee, with probability greater than a given threshold, that a set of states is
never reached. The limit-sure part of that problem was settled by the same authors (arXiv:2610.13569). This text
treats the threshold part.

## What is in the text

1. Lemma 1. The team's best uniform safety guarantee 1 - m(s) is given by the least solution of a Bellman inequality
   over product distributions and is attained by a stationary product policy; the max-min reachability value is the
   least fixed point of the corresponding operator and is approximated by one stationary product policy (the
   reachability part is essentially Lemma 1 and Theorem 1 of Brice et al.).
2. Theorem 6. Strict safety above t holds if t < 1 - m(s), fails if t > 1 - m(s), and at t = 1 - m(s) holds exactly
   outside a set W_- given by a nested greatest and least fixed point of an opponent predecessor. Proposition 7: no
   team policy with finite public memory gives strict safety at the value, at any state. Corollary 8: if the set of
   locally optimal products is finite at every state outside the target with positive hazard value, strict safety
   at the value is impossible everywhere.
3. Theorem 11. The team attains its max-min reachability value exactly from s if and only if s lies in the largest
   ranked core W_+, and one stationary product policy attains it from all such states; this gives the full picture
   of the non-strict reachability threshold. For a team of one this is Theorem 28 of Bordais, Bouyer and Le Roux
   (CSL 2022).
4. Theorem 13. On explicit rational arenas strict safety is complete for the existential theory of the reals; hardness
   holds with two team members, one live state and threshold 3/5, on instances whose safety value is exactly 3/5.
   Corollary 15: the non-strict safety and reachability thresholds are complete for the same class (the one-shot core
   of this is known).
5. Lemma 16 and Theorem 17. A sequential quadratic feasibility problem is complete for polynomial time with an oracle
   for the existential theory of the reals, and so is model checking full quantitative IRATL; hardness holds with
   three players, a fixed coalition of two, threshold 1/2 and formulas with negation and weak next only.
6. Examples 18 to 20: strict safety at the value without a uniform margin; reachability at the value with a team of
   one; and an anti-coordination game in which the independent team's value is 1/6 and the value with shared
   randomness is 1/2, attained among stationary products only by the mixed product. After Example 18, a game with
   one live state in which strict safety at the value fails for the independent team and holds for a team that
   shares randomness.

## What is known and is used as such

The model, the logic IRATL and Problem 4 are due to Brice, Henzinger, Montaseri, Shafiee and Thejaswini (CAV 2026,
LNCS 16682; arXiv:2603.07094), and the limit-sure part of Problem 4 and the P^NP-completeness of qualitative IRATL to
the same authors (arXiv:2610.13569). For one player against one opponent, in a model where past
actions are observed, strict guarantees at the value ("hyperoptimal strategies") were characterised by Asadi, Brice
and Henzinger (arXiv:2611.39856, 29 November 2026), who also showed that finite memory cannot give them, placed the
problem in the existential theory of the reals, proved it square-root-sum-hard, and solved it in polynomial time with
one non-absorbing state; the text treats the team case, with histories that record states only, and does not claim
that its set W_- coincides with theirs for a team of one. Exact attainment of the
reachability value for one player is Theorem 28 of Bordais, Bouyer and Le Roux (CSL 2022). The hardness of the
non-strict one-shot threshold for two independently randomising team members is due to Hansen (Theory of Computing
Systems, 2019) and to Brice, Henzinger and Thejaswini (Dicey Games, arXiv:2601.18303); the text adds the reduction to
strict safety exactly at the value. The small-parameter lemma is due to Bürgisser and Cucker (2009) and to Schaefer and
Stefankovic (2017) and is quoted. The source problem ETR-INV is due to Abrahamsen, Adamaszek and Miltzow. The
sequential problem follows SNSAT of Laroussinie, Markey and Schnoebelen, and the logic lower bound follows the register
construction of arXiv:2610.13569.

## Limits

- Finite arenas with explicitly tabulated rational transitions; histories of states only; no private observations or
  private memory.
- The exact complexity of the strict reachability threshold problem is not addressed.
- The text does not claim that the set W_- for a team of one coincides with the set of Asadi, Brice and Henzinger,
  which is defined in a model where past actions are observed; this has not been checked.
- Two quoted results (the small-parameter lemma and the completeness of ETR-INV) carry the complexity bounds.
- The programs check examples and finite instances only. The checks share the limits of AI-assisted checking. The
  results have not yet been peer reviewed.

## How to check

Run every command from the folder `code/`; `code/README.md` gives the command, run time and scope of each program.
Do not use `python -O` (several programs check with assertions). The saved outputs are in `code/outputs/`, with LF
line endings; on Windows compare with `diff --strip-trailing-cr`.

- Exact recomputation of Examples 18 and 19: `python3 -I -B recompute_examples.py` (needs `sympy`).
- Example 20: `python3 -I -B anti_coordination.py` (standard library).
- The rank test of Section 3 on small games: `python3 -I -B safety_rank_games.py` (standard library).
- Section 4 on small games: `python3 -I -B reach_exact_suite.py` (needs `z3-solver` and `numpy`).
- The two hardness constructions on toy instances: `python3 -I -B gate_check.py` and `python3 -I -B clock_check.py`
  (need `z3-solver`).
- The six programs of the first version and the solver run on the examples are described in `code/README.md`.

To build the text, run `pdflatex independently_randomised_teams.tex` three times in `paper/`. The reference list is
written out in the source, so no bibliography program is needed.

## How this work was carried out

The modeling work in this paper was carried out by the author with the use of two AI systems, Astra 6.2 (OpenAI)
and Claude Fable 5.2 (Anthropic), inside his own AI modeling tool, Economic Modeling Studio ("The Studio"),
https://github.com/tatashbar/Economic-Modeling-Studio, under the author's direction and step-by-step guidance; the
rank tests, the complexity results, the examples and the first version of the text and programs were obtained mainly
with Astra 6.2; Claude Fable 5.2 checked the proofs, the programs and the credits to earlier work, and made the
corrections that came out of the checks. Before release the text was checked again, part by part, and those
corrections are included. See the section of that name in the text. The author has read the statements of the results and followed the overall structure of the proofs, but has not checked every argument line by line. The line-by-line verification was delegated to a second AI system, Claude Fable 5.2, which checked the arguments separately and corrected them where needed. The
author is responsible for the content and for any errors.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive
Board, or IMF management.

## Licence

Text, saved outputs and documentation: CC BY 4.0. Programs: MIT License. See `LICENSE`.

## How to cite

Atashbar, T. (2026). *Quantitative Verification of Independently Randomised Teams: A Nested Fixed-Point Test for Strict Safety Thresholds without Shared Randomness.* Version 1.0, 13 December 2026. https://doi.org/10.5281/zenodo.25139723 (all versions); https://github.com/tatashbar/independently-randomised-teams-strict-safety.

> This repository is part of the **experiments** I run in [my AI Studio](https://github.com/tatashbar/Economic-Modeling-Studio) using different AI models. I choose each problem, propose an approach, and guide the work step by step. I follow the main reasoning and decide whether to accept it, reject it, or suggest an alternative. I generally review the text and code at a high level, looking more closely when needed. So if you ask me about a specific detail later, I'll probably need to revisit it to refresh my memory. Any errors are mine. The results have not yet been peer reviewed.
