#!/usr/bin/env python3
"""IRATL threshold reference: exact ranks, SMT-LIB emission, exact demo.

This program is not a real-closed-field solver. The rank engine consumes
certified predecessor answers; the demo certificates have separate analytic
proofs in DEMO_PROOF. The "smt" commands emit, but do not solve, formulas.
Rational parameters must be integers or strings such as "5/7", not floats.
"""
import argparse
import itertools
import json
import sys
from dataclasses import dataclass
from fractions import Fraction

def require(ok, message):
    if not ok:
        raise ValueError(message)

def rational(x):
    require(isinstance(x, (str, int)) and not isinstance(x, bool),
            f"not an exact rational: {x!r}")
    return Fraction(x)

def fmt(x):
    x = Fraction(x)
    if x < 0:
        return f"(- {fmt(-x)})"
    return str(x.numerator) if x.denominator == 1 else f"(/ {x.numerator} {x.denominator})"

def app(op, args):
    a = list(args)
    return f"({op} {' '.join(a)})"

def all_of(args):
    a = list(args)
    return "true" if not a else (a[0] if len(a) == 1 else app("and", a))

def any_of(args):
    a = list(args)
    return "false" if not a else (a[0] if len(a) == 1 else app("or", a))

def plus(args):
    a = [x for x in args if x != "0"]
    return "0" if not a else (a[0] if len(a) == 1 else app("+", a))

def times(args):
    a = list(args)
    if "0" in a:
        return "0"
    a = [x for x in a if x != "1"]
    return "1" if not a else (a[0] if len(a) == 1 else app("*", a))

def rel(op,a,b):
    return f"({op} {a} {b})"

def quant(op, variables, body):
    v = list(variables)
    if not v:
        return body
    return f"({op} ({' '.join('('+x+' Real)' for x in v)}) {body})"

@dataclass(frozen=True)
class Game:
    # A[s] lists the number of actions of each independent team member.
    # P[s][joint_index][b][t] is the row, with joint profiles lexicographic.
    A: tuple
    B: tuple
    targets: frozenset
    P: tuple

    @property
    def n(self):
        return len(self.A)

    def joint(self, s):
        return itertools.product(*(range(d) for d in self.A[s]))

    @classmethod
    def parse(cls, data):
        A = tuple(tuple(row) for row in data["actions"])
        B = tuple(data["opponents"])
        targets = frozenset(data["target"])
        P = tuple(tuple(tuple(tuple(rational(q) for q in row) for row in b_rows)
                         for b_rows in by_joint) for by_joint in data["transitions"])
        G = cls(A, B, targets, P)
        require(G.n > 0 and len(A[0]) > 0, "need states and team members")
        require(len(B) == G.n == len(P), "state count mismatch")
        require(targets <= frozenset(range(G.n)), "target index out of range")
        for s in range(G.n):
            require(len(A[s]) == len(A[0]) and all(type(d) is int and d >= 1 for d in A[s]),
                    "bad team action counts")
            require(type(B[s]) is int and B[s] >= 1, "bad opponent action count")
            require(len(P[s]) == sum(1 for _ in G.joint(s)), "bad joint-profile count")
            for b_rows in P[s]:
                require(len(b_rows) == B[s], "bad opponent row count")
                for row in b_rows:
                    require(len(row) == G.n and min(row) >= 0 and sum(row) == 1,
                            "invalid transition row")
        return G

    def variables(self, prefix, s):
        return tuple(tuple(f"{prefix}_{i}_{a}" for a in range(d))
                     for i,d in enumerate(self.A[s]))

    @staticmethod
    def domain(x):
        return all_of([rel(">=", a, "0") for group in x for a in group] +
                      [rel("=", plus(group), "1") for group in x])

    def probability(self, s, x, b, t):
        if s in self.targets:
            return "1" if s == t else "0"
        return plus(times([fmt(self.P[s][k][b][t])] +
                          [x[i][a] for i,a in enumerate(j)])
                    for k,j in enumerate(self.joint(s)))

    def expected(self, s, x, b, vector):
        return plus(times((self.probability(s,x,b,t), vector[t]))
                    for t in range(self.n))

    def prefix(self, vector, mode, prefix):
        require(mode in ("reach","safety"), "unknown mode")
        out = [rel(">=", q, "0") for q in vector]
        out += [rel("<=", q, "1") for q in vector]
        out += [rel("=", vector[t], "1") for t in sorted(self.targets)]
        for s in range(self.n):
            if s in self.targets:
                continue
            x = self.variables(f"{prefix}_{s}", s)
            flat = [a for group in x for a in group]
            scores = [rel("<=", self.expected(s,x,b,vector),vector[s])
                      for b in range(self.B[s])]
            if mode == "safety":
                clause = quant("exists",flat,all_of((self.domain(x),all_of(scores))))
            else:
                clause = quant("forall",flat,
                               rel("=>",self.domain(x),any_of(scores)))
            out.append(clause)
        return all_of(out)

    def least_value(self, v, mode):
        w = [f"candidate_{s}" for s in range(self.n)]
        return all_of([self.prefix(v,mode,"v_policy"),
                       quant("forall",w,rel("=>",
                           self.prefix(w,mode,"w_policy"),
                           all_of(rel("<=",v[s],w[s]) for s in range(self.n))))])

    def predecessor(self, mode, s, Y, U, v):
        require(mode in ("reach","safety"), "unknown mode")
        require(s in Y and U <= Y <= set(range(self.n)), "bad predecessor sets")
        require(s not in self.targets, "target belongs to seed band, not predecessor input")
        x = self.variables("p",s)
        flat = [a for group in x for a in group]
        score = [self.expected(s,x,b,v) for b in range(self.B[s])]
        tight = [rel("=",q,v[s]) for q in score]
        comparison = "<=" if mode == "safety" else ">="
        optimal = all_of(rel(comparison,q,v[s]) for q in score)
        stay = [rel("=",plus(self.probability(s,x,b,t) for t in range(self.n)
                            if t not in Y),"0") for b in range(self.B[s])]
        down = [plus(self.probability(s,x,b,t) for t in sorted(U))
                for b in range(self.B[s])]
        if mode == "safety":
            eligible = all_of((self.domain(x),optimal))
            response = any_of(all_of((tight[b],stay[b],rel(">=",down[b],"delta")))
                              for b in range(self.B[s]))
            return quant("exists",["delta"],all_of((
                rel(">","delta","0"),
                quant("forall",flat,rel("=>",eligible,response)))))
        response = all_of(rel("=>",tight[b],all_of((stay[b],rel(">",down[b],"0"))))
                          for b in range(self.B[s]))
        return quant("exists",flat,all_of((self.domain(x),optimal,response)))

def smt_start(quantified=True):
    return ["; IRATL exact mathematical formula; this script does not solve it.",
            "(set-logic NRA)" if quantified else "(set-logic QF_NRA)"]

def emit(lines):
    return "\n".join([*lines, "(check-sat)"]) + "\n"

def smt_value(G,mode,wanted=None):
    v = [f"v_{s}" for s in range(G.n)]
    out = smt_start()
    out += [f"(declare-const {q} Real)" for q in v]
    out += [f"(assert {G.least_value(v,mode)})"]
    if wanted is not None:
        require(len(wanted)==G.n,"wrong value vector length")
        out += [f"(assert {rel('=',q,fmt(rational(a)))})" for q,a in zip(v,wanted)]
    return emit(out)

def smt_pre(G,mode,s,Y,U,wanted=None,negate=False):
    out = smt_start()
    if wanted is None:
        v = [f"v_{z}" for z in range(G.n)]
        out += [f"(declare-const {q} Real)" for q in v]
        out += [f"(assert {G.least_value(v,mode)})"]
    else:
        # Supplied vector is assumed externally certified, unless additionally
        # checked by the separately emitted smt-value query.
        require(len(wanted)==G.n,"wrong value vector length")
        values=[rational(x) for x in wanted]
        require(all(0<=v<=1 for v in values) and all(values[t]==1 for t in G.targets),
                "illegal supplied value")
        v=[fmt(q) for q in values]
        out.append("; Supplied Bellman value assumed independently certified.")
    query = G.predecessor(mode,s,Y,U,v)
    if negate:
        query = app("not",[query])
    out += [f"(assert {query})"]
    return emit(out)

def smt_stationary(G,mode,root,comparison,threshold):
    """Exact existential stationary team, all adaptive opponents.
    Enumerates opponent pure stationary policies; these suffice in the
    finite MDP against a fixed team. This reference formula can be large.
    """
    require(mode in ("reach","safety") and root in range(G.n),"bad stationary query")
    require(comparison in (">",">="),"comparison must be > or >=")
    v_names = [G.variables(f"mix_{s}",s) for s in range(G.n)]
    out = smt_start(False)
    out.append("; Opponent pure stationary policies enumerated; exact MDP reachability.")
    for x in v_names:
        out += [f"(declare-const {u} Real)" for group in x for u in group]
        out += [f"(assert {G.domain(x)})"]
    options = [range(G.B[s]) if s not in G.targets else range(1) for s in range(G.n)]
    for j,b_vec in enumerate(itertools.product(*options)):
        z = [f"p_{j}_{s}" for s in range(G.n)]
        R = [f"reaches_{j}_{s}" for s in range(G.n)]
        rank = [f"rank_{j}_{s}" for s in range(G.n)]
        for s in range(G.n):
            out += [f"(declare-const {z[s]} Real)", f"(declare-const {R[s]} Bool)",
                    f"(declare-const {rank[s]} Real)",
                    f"(assert {all_of([rel('>=',z[s],'0'),rel('<=',z[s],'1'),rel('>=',rank[s],'0'),rel('<=',rank[s],str(G.n))])})"]
        for s in range(G.n):
            if s in G.targets:
                out += [f"(assert {R[s]})",f"(assert {rel('=',z[s],'1')})"]
                continue
            P = [G.probability(s,v_names[s],b_vec[s],t) for t in range(G.n)]
            witness = []
            for t in range(G.n):
                incoming = all_of((rel(">",P[t],"0"),R[t]))
                out.append(f"(assert {rel('=>',incoming,R[s])})")
                witness.append(all_of((incoming,rel("<",rank[t],rank[s]))))
            # An invented reachable sink/cycle cannot pass strict rank descent.
            out.append(f"(assert {rel('=>',R[s],any_of(witness))})")
            out.append(f"(assert {rel('=>',app('not',[R[s]]),rel('=',z[s],'0'))})")
            out.append(f"(assert {rel('=',z[s],plus(times((P[t],z[t])) for t in range(G.n)))})")
        score=z[root] if mode=="reach" else app("-",["1",z[root]])
        out.append(f"(assert {rel(comparison,score,fmt(threshold))})")
    return emit(out)

def rank_engine(states, seed, oracle):
    """Compute nu Y.mu U[seed union Pre(Y,U)] with exact Boolean oracle.
    Returns winning set, final ranks, and all outer deletions + inner layers.
    """
    states,seed=frozenset(states),frozenset(seed)
    require(seed<=states,"invalid seed")
    Y=states
    stages=[]
    while True:
        U=seed
        rank={s:0 for s in U}
        layers=[tuple(sorted(seed))]
        while True:
            nxt=[]
            for s in sorted(Y-U):
                yes=oracle(s,Y,U)
                require(type(yes) is bool,"oracle must return a certified Boolean")
                if yes:
                    nxt.append(s)
            if not nxt:
                break
            for s in nxt:
                rank[s]=len(layers)
            layers.append(tuple(nxt))
            U=U.union(nxt)
        stages.append({"Y":tuple(sorted(Y)),"layers":tuple(layers),
                       "removed":tuple(sorted(Y-U))})
        if U==Y:
            return U,rank,stages
        Y=U

class Lookup:
    """Apply supplied predecessor facts, not a certificate of those facts."""
    def __init__(self, rows):
        self.table={}
        for row in rows:
            key=(row["s"],frozenset(row["Y"]),frozenset(row["U"]))
            value=row["answer"]
            require(type(value) is bool,"non-Boolean supplied fact")
            require(key not in self.table or self.table[key]==value,"conflicting supplied facts")
            self.table[key]=value

    def __call__(self,s,Y,U):
        key=(s,Y,U)
        lookup = f"({s},{sorted(Y)},{sorted(U)})"
        require(key in self.table, f"missing certified fact {lookup}")
        return self.table[key]

def classify(mode, value, threshold, s, ranks, strict):
    """Use exact Bellman scalar + final W, in the paper's threshold semantics.
    value is hazard m for safety, reach r for reach.
    """
    require(mode in ("safety","reach"),"unknown mode")
    v=value if mode=="reach" else 1-value
    if v>threshold:
        return True
    if v<threshold:
        return False
    if mode=="safety":
        return (s not in ranks) if strict else True
    return False if strict else (s in ranks)

def demo_game(control=False):
    # State s=0, target T=1, dead D=2. Actions A=0,B=1; opponent b1=0,b2=1.
    stay=("1","0","0")
    half=("0","1/2","1/2")
    dead=("0","0","1")
    hit=("0","1","0")
    return Game.parse({"actions":[[2],[1],[1]],"opponents":[2,1,1],"target":[1],
      "transitions":[[[stay,half],[half,half if control else dead]],
                     [[hit]],[[dead]]]})

DEMO_PROOF = """
Pinched demo: w=(1/2,1,0) is both least prefixed vectors. For an
s value w<1/2 (dead-state vector component >=0), any p>0 makes
b1 expectation (1-p)w+p/2>w; p=0 makes b2 expectation >=1/2.
For reach choose small p>0 so b1 expectation>w and b2 expectation
>= (1-p)/2>w. These prove leastness. At equality both objective
ranks start at D={1,2}. Safety b1 tight with decrease probability p;
b2 tight only at p=0. No uniform positive d, since for any d>0 take
0<p<min(1,d). Reach only p=0 is locally optimum and b1 then has no
progress. Both rank sets D. In control b2 always goes half to each
boundary. With p=1 both replies leave immediately, giving both rank
sets all states. This supplies the Boolean oracle facts used by demo.
There is no finite-grid approximation in these particular facts.
"""

def demo():
    seed=frozenset((1,2))
    Y=frozenset((0,1,2))
    for control in (False,True):
        G=demo_game(control)
        oracle=Lookup([{"s":0,"Y":[0,1,2],"U":[1,2],"answer":control}])
        test=rank_engine(Y,seed,oracle)
        W,ranks,_=test
        require(W==(Y if control else seed),"demo rank mismatch")
        for mode in ("safety","reach"):
            query=smt_pre(G,mode,0,set(Y),set(seed),["1/2","1","0"])
            require(query.endswith("(check-sat)\n"),"missing predecessor query")
            q2=smt_value(G,mode,["1/2","1","0"])
            require("(forall" in q2,"missing leastness quantifier")
        q3=smt_stationary(G,"safety",0,">=",Fraction(1,2))
        require(q3.count("(declare-const reaches_")==6,"wrong opponent policy count")
        require("(set-logic QF_NRA)" in q3,"wrong stationary logic")
        # Exact classification at value threshold.
        require(classify("safety",Fraction(1,2),Fraction(1,2),0,ranks,True)
                == (not control),"strict safety classification")
        require(classify("reach",Fraction(1,2),Fraction(1,2),0,ranks,False)
                == control,"weak reach classification")
        print(f"{'control' if control else 'pinched'} W={sorted(W)}, ranks={ranks}")
    print("PASS: exact rank facts for both analytic demos, SMT-LIB generator smoke tests")

def read_json(path):
    with open(path,encoding="utf-8") as file:
        return json.load(file)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command",choices=("demo","proof","rank","smt-value","smt-pre","smt-stationary"))
    ap.add_argument("input",nargs="?",help="JSON with game and query fields")
    ns=ap.parse_args()
    if ns.command=="demo":
        demo(); return
    if ns.command=="proof":
        print(DEMO_PROOF.strip()); return
    if ns.input is None:
        ap.error("this command requires input JSON")
    data=read_json(ns.input)
    if ns.command=="rank":
        W,ranks,trace=rank_engine(data["states"],data["seed"],Lookup(data["facts"]))
        print(json.dumps({"W":sorted(W),"ranks":ranks,"trace":trace},indent=2))
        return
    G=demo_game(data.get("control",False)) if data.get("demo",False) else Game.parse(data["game"])
    if ns.command=="smt-value":
        print(smt_value(G,data["mode"],data.get("value")),end="")
    elif ns.command=="smt-pre":
        print(smt_pre(G,data["mode"],data["s"],set(data["Y"]),set(data["U"]),
                      data.get("value"),data.get("negate",False)),end="")
    else:
        print(smt_stationary(G,data["mode"],data["root"],data["comparison"],
                             rational(data["threshold"])),end="")

if __name__=="__main__":
    main()
