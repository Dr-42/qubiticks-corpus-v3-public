import Challenge_Era0.S03

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 4, generated from Qubiticks/Era0/Strata0_Bitic/BT1b_Flows_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 0 (Bitic) — T.BT.1b — SPEC (definitions, structures, statements).

Numbers and rational shares (D.BT.1.1), acyclic rational flows (D.BT.1.2) and the
statements of T.BT.1.3 (ordered field), T.BT.1.4 (rational shares forced) and
T.BT.1.5 (flow join laws).

Init-only: no Mathlib, no Classical.choice, no proof gaps.  Nothing here is proved:
every condition that is a lemma in the usual development is a *named predicate*
(and therefore a theorem statement) instead of a structure field, so that no
mathematics enters the definitions and the statements can be audited on their own.

BLOCK HEADERS — DEFERRED TO THE PROOF TURN, WITH THE REASON.

The header lines below carry the complete structured block record, written with a
leading "-- ".  Qubiticks/Tools/DumpBlocks.lean parses every line that begins with
"@block", and a block may only go live once every name in its @decl list is a
kernel declaration.  The theorems of this tier cannot be declared yet: in this
toolchain every nontrivial Int lemma (Int.mul_comm, Int.add_comm, Int.mul_add,
Int.lt_trans, Int.mul_pos, Int.eq_of_mul_eq_mul_right) carries propext, and so
does the reduction of any Prop-conditioned "if" or "decide" — a rfl proof of
"if (0 : Fin 6) = 0 then 1 else 0 = 1" already reports [propext].  A proof of
these statements therefore has a non-empty axiom footprint, which the T.* rule of
tools/check_all.sh (empty footprint) rejects, so T.BT.1.3–T.BT.1.5 cannot be proved under
the current policy.  Removing the leading "-- " from these lines promotes the
blocks again once the axiom policy for this tier is settled.

@block D.BT.1.1 | Numbers and Rational Shares | Definition | Math
@type bb(Q) := { (n, d) in ZZ times NN | d > 0 } ; 0, 1, 2, 1/2 : bb(Q) ; Iota : ZZ -> bb(Q) ; approx, <, <= : bb(Q) times bb(Q) -> bb(P) ; +, dot.c, - : bb(Q) times bb(Q) -> bb(Q) ; - : bb(Q) -> bb(Q) ; op("inv") : { a in bb(Q) | a != 0 } -> bb(Q)
@semantics (n_1, d_1) approx (n_2, d_2) := (n_1 d_2 = n_2 d_1) ; (n_1, d_1) < (n_2, d_2) := (n_1 d_2 < n_2 d_1) ; (n_1, d_1) <= (n_2, d_2) := (n_1 d_2 <= n_2 d_1) ; (n_1, d_1) + (n_2, d_2) := (n_1 d_2 + n_2 d_1, d_1 d_2) ; (n_1, d_1) dot.c (n_2, d_2) := (n_1 n_2, d_1 d_2) ; -(n, d) := (-n, d) ; a - b := a + (-b) ; op("inv")(n, d) := (op("sgn")(n) dot.c d, op("abs")(n)) ; 0 := (0, 1) ; 1 := (1, 1) ; 2 := (2, 1) ; 1/2 := (1, 2) ; Iota(z) := (z, 1)
@basis -
@stmt bb(Q) := { (n, d) in ZZ times NN | d > 0 } ; (n_1, d_1) approx (n_2, d_2) <==> n_1 d_2 = n_2 d_1 ; (n_1, d_1) < (n_2, d_2) <==> n_1 d_2 < n_2 d_1 ; (n_1, d_1) + (n_2, d_2) := (n_1 d_2 + n_2 d_1, d_1 d_2) ; (n_1, d_1) dot.c (n_2, d_2) := (n_1 n_2, d_1 d_2) ; op("inv")(n, d) := (op("sgn")(n) dot.c d, op("abs")(n)) ; 1/2 + 1/2 approx 1 ; 2 dot.c 1/2 approx 1 ; 1/2 + (-1/2) approx 0
@math The rational carrier is the constructive quotient of integer pairs with a positive natural denominator: two pairs are equal exactly when the cross-products agree, so no quotient type and no choice principle is needed. Addition, negation and multiplication are the pair formulas with the positive denominators multiplied, and the order is the cross-multiplied strict order. The reciprocal takes an explicit proof that the numerator is nonzero, so division by zero is not merely undefined but untypable.
@phys Shares of a registration flow are counted on the rational line from the outset; the bitic capacity supplies only the two boundary marks of a tick, and the arithmetic of the shares is exact, never measured.
@decl Qubiticks.RatV3
@decl Qubiticks.qZero
@decl Qubiticks.qOne
@decl Qubiticks.qTwo
@decl Qubiticks.qHalf
@decl Qubiticks.qOfInt
@decl Qubiticks.qEq
@decl Qubiticks.qLt
@decl Qubiticks.qLe
@decl Qubiticks.qAdd
@decl Qubiticks.qNeg
@decl Qubiticks.qSub
@decl Qubiticks.qMul
@decl Qubiticks.qInv
@decl Qubiticks.RatV3_two_shares
@decl Qubiticks.RatV3_inv_two
@block D.BT.1.2 | Acyclic Flows and Flow Equivalence | Definition | Math
@type w : [n] times [n] -> bb(Q) ; op("out"), op("in"), partial : ([n] times [n] -> bb(Q)) -> [n] -> bb(Q) ; beta := partial ; op("card") : ([n] times [n] -> bb(Q)) -> NN ; op("disjoint") : ([n] times [n] -> bb(Q)) times ([n] times [n] -> bb(Q)) -> bb(P) ; equiv : ([n] times [n] -> bb(Q)) times ([n] times [n] -> bb(Q)) -> bb(P) ; compose : ([n] times [n] -> bb(Q)) times ([n] times [n] -> bb(Q)) -> ([n] times [n] -> bb(Q)) ; frak(F) : NN -> bb(P) ; op("top"), op("bot"), op("chain") : [6] times [6] -> { 0, 1 } ; frak(D) : bb(Q) -> ([6] times [6] -> bb(Q)) ; frak(P) : [6] times [6] -> bb(Q) ; op("out")_ZZ, op("in")_ZZ : ([6] times [6] -> NN) times [6] -> NN ; beta_ZZ : ([6] times [6] -> NN) times [6] -> ZZ ; frak(D)_ZZ : ([6] times [6] -> NN) -> bb(P)
@semantics op("out")_x(w) := sum_(y in [n]) w(x, y) ; op("in")_x(w) := sum_(y in [n]) w(y, x) ; partial_x(w) := op("out")_x(w) - op("in")_x(w) ; (w_1 equiv w_2) := (forall x in [n] : partial_x(w_1) approx partial_x(w_2)) ; (w_1 compose w_2)(x, y) := w_1(x, y) + w_2(x, y) ; op("card")(w) := |{(x, y) in [n] times [n] | w(x, y) > 0}| ; op("disjoint")(w_1, w_2) := (forall x, y in [n] : not (w_1(x, y) > 0 and w_2(x, y) > 0)) ; frak(F)(n) := { (w, rho, s, t) | rho : [n] -> NN and (forall x, y in [n] : w(x, y) > 0 ==> rho(x) < rho(y)) and s != t and (forall x in [n] : x != s and x != t ==> partial_x(w) approx 0) and partial_s(w) approx 1 and partial_t(w) approx -1 and (forall x, y in [n] : 0 <= w(x, y)) } ; op("out")_ZZ(w, x) := sum_(y in [6]) w(x, y) ; op("in")_ZZ(w, x) := sum_(y in [6]) w(y, x) ; beta_ZZ(w, x) := op("out")_ZZ(w, x) - op("in")_ZZ(w, x) ; op("top")(x, y) := ((x = 0 and y = 1) or (x = 1 and y = 3) or (x = 3 and y = 5)) ; op("bot")(x, y) := ((x = 0 and y = 2) or (x = 2 and y = 4) or (x = 4 and y = 5)) ; op("chain")(x, y) := (op("top")(x, y) or op("bot")(x, y)) ; frak(D)(p) := p dot.c op("top") + (1 - p) dot.c op("bot") ; frak(P) := op("top") ; frak(D)_ZZ(w) := (forall x, y in [6] : w(x, y) != 0 ==> op("chain")(x, y)) and (forall x, y in [6] : op("chain")(x, y) ==> 0 < w(x, y)) and beta_ZZ(w, 0) = 1 and beta_ZZ(w, 5) = -1 and beta_ZZ(w, 1) = 0 and beta_ZZ(w, 2) = 0 and beta_ZZ(w, 3) = 0 and beta_ZZ(w, 4) = 0
@basis D.BT.1.1
@stmt w : [n] times [n] -> bb(Q) ; partial_x(w) := sum_(y in [n]) w(x, y) - sum_(y in [n]) w(y, x) ; (w_1 equiv w_2) <==> (forall x in [n] : partial_x(w_1) approx partial_x(w_2)) ; (w_1 compose w_2)(x, y) := w_1(x, y) + w_2(x, y) ; op("card")(w) := |{(x, y) in [n] times [n] | w(x, y) > 0}| ; op("card")(frak(P)) = 3 ; op("card")(frak(D)(1/2)) = 6
@math A flow on n events is a finite rational weight matrix whose weights are non-negative, whose positive edges strictly increase an explicit rank, and which is balanced at every event other than a distinguished source and sink, where the displacement is +1 and −1. The rank is what makes the flow acyclic: it is a witness of acyclicity, so no search over cycles is needed. Boundary displacement is outflow minus inflow, flow equivalence is pointwise equality of the whole displacement field, and the disjoint join adds two weight matrices.
@phys A single unit of registration enters at the source, is conserved at every interior event, and leaves at the sink; the rank is the direction of time that forbids a return.
@decl Qubiticks.outFlow
@decl Qubiticks.inFlow
@decl Qubiticks.balance
@decl Qubiticks.boundary
@decl Qubiticks.flowEquiv
@decl Qubiticks.edgeCount
@decl Qubiticks.disjointSupport
@decl Qubiticks.flowJoin
@decl Qubiticks.Flow
@decl Qubiticks.topChain
@decl Qubiticks.botChain
@decl Qubiticks.chainEdge
@decl Qubiticks.diamondW
@decl Qubiticks.pathW
@decl Qubiticks.natOut
@decl Qubiticks.natIn
@decl Qubiticks.natBalance
@decl Qubiticks.NatDiamond
@decl Qubiticks.unitW2
@decl Qubiticks.unitFlowTwo
@decl Qubiticks.Flow_two_inhabited
@block T.BT.1.3 | Ordered Field | Theorem | Math
@basis D.BT.1.1
@stmt forall a, b, c in bb(Q) : a + b approx b + a and (a + b) + c approx a + (b + c) and a + 0 approx a and a + (-a) approx 0 and a dot.c b approx b dot.c a and (a dot.c b) dot.c c approx a dot.c (b dot.c c) and a dot.c 1 approx a and a dot.c (b + c) approx a dot.c b + a dot.c c and (a != 0 ==> a dot.c op("inv")(a) approx 1) and 0 != 1 and (a < b ==> a + c < b + c) and (0 <= a and 0 <= b ==> 0 <= a dot.c b) and (a < b and b < c ==> a < c) and (a < b ==> a <= b)
@math The rational shares with the four operations form a commutative ring with unit up to the cross-product equality, the reciprocal is a two-sided inverse for elements with nonzero numerator, and the order is translation invariant with a non-negative product of non-negative factors. Everything is stated pointwise, so the proofs need neither quotient soundness nor function extensionality.
@phys The shares of the bitic flow obey exact field arithmetic: a registration can be split into two parts whose sum is one, and no part of the split can be produced by a rounding.
@proof (n_1, d_1) approx (n_2, d_2) <==> n_1 d_2 = n_2 d_1 ; n_1 d_2 + n_2 d_1 = n_2 d_1 + n_1 d_2 ; d_1 d_2 = d_2 d_1 | [D.BT.1.1]
@proof (n_1 d_2 + n_2 d_1) d_3 + n_3 d_1 d_2 = n_1 d_2 d_3 + (n_2 d_3 + n_3 d_2) d_1 <==> (a + b) + c approx a + (b + c) | [D.BT.1.1]
@proof n_1 dot.c 1 + 0 dot.c d_1 = n_1 and n_1 d_1 + (-n_1) d_1 = 0 <==> a + 0 approx a and a + (-a) approx 0 | [D.BT.1.1]
@proof n_1 n_2 = n_2 n_1 and (n_1 n_2) n_3 = n_1 (n_2 n_3) and n_1 dot.c 1 = n_1 and n_1 (n_2 d_3 + n_3 d_2) = (n_1 n_2) d_3 + (n_1 n_3) d_2 | [D.BT.1.1]
@proof op("inv")(n, d) = (op("sgn")(n) dot.c d, op("abs")(n)) and n dot.c op("sgn")(n) dot.c d = d dot.c op("abs")(n) <==> a dot.c op("inv")(a) approx 1 | [D.BT.1.1]
@proof 0 dot.c 1 != 1 dot.c 1 and (n_1 d_2 < n_2 d_1 ==> n_1 d_2 d_3 + n_3 d_1 d_2 < n_2 d_1 d_3 + n_3 d_1 d_2) <==> (a < b ==> a + c < b + c) | [D.BT.1.1]
@proof (n_1 d_2 d_3 < n_2 d_3 d_1 and n_2 d_3 d_1 < n_3 d_2 d_1 ==> n_1 d_2 d_3 < n_3 d_2 d_1) and (0 <= n_1 and 0 <= n_2 ==> 0 <= n_1 n_2) and (n_1 d_2 < n_2 d_1 ==> n_1 d_2 <= n_2 d_1) | [D.BT.1.1]
@decl Qubiticks.T_BT_1_3_add_comm
@decl Qubiticks.T_BT_1_3_add_assoc
@decl Qubiticks.T_BT_1_3_add_zero
@decl Qubiticks.T_BT_1_3_add_neg
@decl Qubiticks.T_BT_1_3_mul_comm
@decl Qubiticks.T_BT_1_3_mul_assoc
@decl Qubiticks.T_BT_1_3_mul_one
@decl Qubiticks.T_BT_1_3_distrib
@decl Qubiticks.T_BT_1_3_mul_inv
@decl Qubiticks.T_BT_1_3_zero_ne_one
@decl Qubiticks.T_BT_1_3_add_lt
@decl Qubiticks.T_BT_1_3_mul_nonneg
@decl Qubiticks.T_BT_1_3_lt_trans
@decl Qubiticks.T_BT_1_3_le_of_lt
@block T.BT.1.4 | Rational Shares Forced | Theorem | Math
@basis D.BT.1.1, D.BT.1.2
@stmt not exists w : ([6] times [6] -> NN), frak(D)_ZZ(w) ; (0 < p and p < 1 ==> frak(D)(p)(0, 1) approx p and frak(D)(p)(0, 2) approx 1 - p and frak(D)(p)(1, 3) approx p and frak(D)(p)(2, 4) approx 1 - p and frak(D)(p)(3, 5) approx p and frak(D)(p)(4, 5) approx 1 - p) ; (0 < p and p < 1 ==> (forall x in [6] : partial_x(frak(D)(p)) approx partial_x(frak(P))) and partial_0(frak(D)(p)) approx 1 and partial_5(frak(D)(p)) approx -1 and (forall x in [6] : x != 0 and x != 5 ==> partial_x(frak(D)(p)) approx 0)) ; (0 < p and p < 1 ==> op("card")(frak(P)) + 3 = op("card")(frak(D)(p))) ; (0 < p and p < 1 ==> exists G in frak(F)(6) : (forall x, y in [6] : op("w")(G)(x, y) approx frak(D)(p)(x, y)) and op("s")(G) = 0 and op("t")(G) = 5)
@math The six-event diamond splits one unit of displacement into two chains of three edges. No positive natural-number weighting realises it: the source must emit one unit, and its two chain edges are both required to carry a positive count, so two positive naturals would have to sum to one. Every rational split (p, 1−p) with 0 < p < 1 realises it exactly, with the same displacement field as the three-step direct path and with three more positive edges, the ledger difference |L| = 3.
@phys The bitic diary cannot be kept in whole marks: a unit that splits into two chains needs a share strictly between nothing and everything, which is the first genuinely rational number of the corpus.
@proof op("chain")(0, y) <==> y in {1, 2} ; beta_ZZ(w, 0) = 1 and sum_(y in [6]) w(y, 0) = 0 ==> w(0, 1) + w(0, 2) = 1 ; w(0, 1) >= 1 and w(0, 2) >= 1 ==> 2 <= 1 | [D.BT.1.2]
@proof frak(D)(p) := p dot.c op("top") + (1 - p) dot.c op("bot") ; 0 < p and p < 1 ==> frak(D)(p)(0, 1) approx p and frak(D)(p)(0, 2) approx 1 - p | [D.BT.1.1, T.BT.1.3]
@proof op("top")(1, 3) and op("top")(3, 5) and op("bot")(2, 4) and op("bot")(4, 5) ==> partial_1(frak(D)(p)) approx p - p approx 0 and partial_2(frak(D)(p)) approx (1 - p) - (1 - p) approx 0 and partial_3(frak(D)(p)) approx p - p approx 0 and partial_4(frak(D)(p)) approx (1 - p) - (1 - p) approx 0 | [D.BT.1.2, T.BT.1.3]
@proof partial_0(frak(D)(p)) approx p + (1 - p) approx 1 and partial_5(frak(D)(p)) approx 0 - (p + (1 - p)) approx -1 and (forall x in [6] : partial_x(frak(D)(p)) approx partial_x(frak(P))) | [D.BT.1.2, T.BT.1.3]
@proof op("card")(frak(P)) = 3 and (0 < p and p < 1 ==> op("card")(frak(D)(p)) = 6) ==> op("card")(frak(P)) + 3 = op("card")(frak(D)(p)) | [D.BT.1.2, T.BT.1.3]
@proof rho := (0, 1, 1, 2, 2, 3) ; (forall x, y in [6] : frak(D)(p)(x, y) > 0 ==> rho(x) < rho(y)) and partial_0(frak(D)(p)) approx 1 and partial_5(frak(D)(p)) approx -1 ==> frak(D)(p) in frak(F)(6) | [D.BT.1.2]
@decl Qubiticks.T_BT_1_4_noNat
@decl Qubiticks.T_BT_1_4_split
@decl Qubiticks.T_BT_1_4_displacement
@decl Qubiticks.T_BT_1_4_ledger
@decl Qubiticks.T_BT_1_4_realises
@block T.BT.1.5 | Flow Join Laws | Theorem | Math
@basis D.BT.1.1, D.BT.1.2
@stmt forall w_1, w_2, w_1', w_2' : ([n] times [n] -> bb(Q)), forall s, t in [n] : (forall x in [n] : partial_x(w_1 compose w_2) approx partial_x(w_1) + partial_x(w_2)) and ((forall x, y in [n] : 0 <= w_1(x, y)) and (forall x, y in [n] : 0 <= w_2(x, y)) and op("disjoint")(w_1, w_2) ==> op("card")(w_1 compose w_2) = op("card")(w_1) + op("card")(w_2)) and (w_1 equiv w_1' and w_2 equiv w_2' ==> (w_1 compose w_2) equiv (w_1' compose w_2')) and ((forall x in [n] : x != s and x != t ==> beta_x(w_1) approx 0) and (forall x in [n] : x != s and x != t ==> beta_x(w_2) approx 0) ==> (forall x in [n] : x != s and x != t ==> beta_x(w_1 compose w_2) approx 0)) and ((forall x, y in [n] : 0 <= w_1(x, y)) and (forall x, y in [n] : 0 <= w_2(x, y)) ==> (forall x, y in [n] : 0 <= (w_1 compose w_2)(x, y)))
@math Two compatible balanced flows join into one: the displacement field is additive, the number of carrying edges is additive when the two supports are disjoint and both weight matrices are non-negative, balance at interior events is preserved, and the join respects flow equivalence in both arguments. The join is the concrete form of composing two registrations that never write on the same edge.
@phys Registrations that touch disjoint edges may be composed in either order and the totals add exactly, which is what makes the ledger cumulative.
@proof partial_x(w_1 compose w_2) = (sum_(y in [n]) w_1(x, y) + sum_(y in [n]) w_2(x, y)) - (sum_(y in [n]) w_1(y, x) + sum_(y in [n]) w_2(y, x)) = partial_x(w_1) + partial_x(w_2) | [D.BT.1.2]
@proof sum_(y in [n]) (w_1(x, y) + w_2(x, y)) = sum_(y in [n]) w_1(x, y) + sum_(y in [n]) w_2(x, y) and (a + b) + (c + d) = (a + c) + (b + d) | [D.BT.1.1, T.BT.1.3]
@proof 0 <= w_1(x, y) and 0 <= w_2(x, y) and op("disjoint")(w_1, w_2) ==> ((w_1(x, y) + w_2(x, y) > 0) <==> (w_1(x, y) > 0 or w_2(x, y) > 0)) | [D.BT.1.2, T.BT.1.3]
@proof beta := partial ; (forall x in [n] : x != s and x != t ==> beta_x(w_1) approx 0) and (forall x in [n] : x != s and x != t ==> beta_x(w_2) approx 0) ==> (forall x in [n] : x != s and x != t ==> beta_x(w_1 compose w_2) approx 0) | [D.BT.1.2]
@proof 0 <= w_1(x, y) and 0 <= w_2(x, y) ==> 0 <= w_1(x, y) + w_2(x, y) and (w_1 equiv w_1' and w_2 equiv w_2' ==> (w_1 compose w_2) equiv (w_1' compose w_2')) | [T.BT.1.3, D.BT.1.2]
@decl Qubiticks.T_BT_1_5_join_displacement
@decl Qubiticks.T_BT_1_5_join_edges
@decl Qubiticks.T_BT_1_5_join_equiv
@decl Qubiticks.T_BT_1_5_join_balanced
@decl Qubiticks.T_BT_1_5_join_nonneg
-/

namespace Qubiticks

-- ---------------------------------------------------------------------------
-- D.BT.1.1 — numbers and rational shares
-- ---------------------------------------------------------------------------

structure RatV3 where
  num : Int
  den : Nat
  den_pos : 0 < den

def qZero : RatV3 := ⟨0, 1, by decide⟩

def qOne : RatV3 := ⟨1, 1, by decide⟩

def qTwo : RatV3 := ⟨2, 1, by decide⟩

def qHalf : RatV3 := ⟨1, 2, by decide⟩

def qOfInt (z : Int) : RatV3 := ⟨z, 1, by decide⟩

@[reducible] def qEq (a b : RatV3) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

@[reducible] def qLt (a b : RatV3) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

@[reducible] def qLe (a b : RatV3) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qAdd (a b : RatV3) : RatV3 :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : RatV3) : RatV3 := ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : RatV3) : RatV3 := qAdd a (qNeg b)

def qMul (a b : RatV3) : RatV3 :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

-- reciprocal: the nonzero numerator is an explicit argument, so no zero division
def qInv (a : RatV3) (h : a.num ≠ 0) : RatV3 :=
  ⟨(if 0 < a.num then (a.den : Int) else -(a.den : Int)), a.num.natAbs, Int.natAbs_pos.mpr h⟩

-- behavioral checks of the share arithmetic (definitional)
example : qEq (qAdd qHalf qHalf) qOne := by decide

example : qEq (qAdd qHalf (qNeg qHalf)) qZero := by decide

example : qEq (qSub qOne qHalf) qHalf := by decide

example : qEq (qMul qHalf qTwo) qOne := by decide

example : qEq (qMul (qInv qHalf (by decide)) qHalf) qOne := by decide

example : qEq (qMul qZero qHalf) qZero := by decide

example : qLt qZero qHalf := by decide

example : qLt qHalf qOne := by decide

example : qLe qZero qHalf := by decide

example : ¬ qEq qZero qOne := by decide

-- ---------------------------------------------------------------------------
-- T.BT.1.3 — ordered field
-- ---------------------------------------------------------------------------

def T_BT_1_3_add_comm_stmt (a b : RatV3) : Prop := qEq (qAdd a b) (qAdd b a)

def T_BT_1_3_add_assoc_stmt (a b c : RatV3) : Prop :=
  qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c))

def T_BT_1_3_add_zero_stmt (a : RatV3) : Prop := qEq (qAdd a qZero) a

def T_BT_1_3_add_neg_stmt (a : RatV3) : Prop := qEq (qAdd a (qNeg a)) qZero

def T_BT_1_3_mul_comm_stmt (a b : RatV3) : Prop := qEq (qMul a b) (qMul b a)

def T_BT_1_3_mul_assoc_stmt (a b c : RatV3) : Prop :=
  qEq (qMul (qMul a b) c) (qMul a (qMul b c))

def T_BT_1_3_mul_one_stmt (a : RatV3) : Prop := qEq (qMul a qOne) a

def T_BT_1_3_distrib_stmt (a b c : RatV3) : Prop :=
  qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c))

def T_BT_1_3_mul_inv_stmt (a : RatV3) (h : a.num ≠ 0) : Prop :=
  qEq (qMul a (qInv a h)) qOne

def T_BT_1_3_zero_ne_one_stmt : Prop := ¬ qEq qZero qOne

def T_BT_1_3_add_lt_stmt (a b c : RatV3) : Prop := qLt a b → qLt (qAdd a c) (qAdd b c)

def T_BT_1_3_mul_nonneg_stmt (a b : RatV3) : Prop :=
  qLe qZero a → qLe qZero b → qLe qZero (qMul a b)

def T_BT_1_3_lt_trans_stmt (a b c : RatV3) : Prop := qLt a b → qLt b c → qLt a c

def T_BT_1_3_le_of_lt_stmt (a b : RatV3) : Prop := qLt a b → qLe a b

-- ---------------------------------------------------------------------------
-- D.BT.1.2 — acyclic flows and flow equivalence
-- ---------------------------------------------------------------------------

-- outflow and inflow of an event, summed over the finitely many events
def outFlow {n : Nat} (w : Fin n → Fin n → RatV3) (x : Fin n) : RatV3 :=
  ((List.finRange n).map (fun y => w x y)).foldr qAdd qZero

def inFlow {n : Nat} (w : Fin n → Fin n → RatV3) (x : Fin n) : RatV3 :=
  ((List.finRange n).map (fun y => w y x)).foldr qAdd qZero

-- balance at an event: outflow minus inflow
def balance {n : Nat} (w : Fin n → Fin n → RatV3) (x : Fin n) : RatV3 :=
  qSub (outFlow w x) (inFlow w x)

-- boundary displacement ∂_s at the event s
def boundary {n : Nat} (w : Fin n → Fin n → RatV3) (s : Fin n) : RatV3 := balance w s

-- flow equivalence: the displacement field is pointwise equal
@[reducible] def flowEquiv {n : Nat} (w₁ w₂ : Fin n → Fin n → RatV3) : Prop :=
  ∀ x, qEq (boundary w₁ x) (boundary w₂ x)

-- number of edges that carry positive weight
def edgeCount (n : Nat) (w : Fin n → Fin n → RatV3) : Nat :=
  ((List.finRange n).map (fun x =>
    ((List.finRange n).map (fun y => if qLt qZero (w x y) then 1 else 0)).sum)).sum

-- two weight matrices are disjoint when no edge carries positive weight in both
@[reducible] def disjointSupport {n : Nat} (w₁ w₂ : Fin n → Fin n → RatV3) : Prop :=
  ∀ x y, ¬ (qLt qZero (w₁ x y) ∧ qLt qZero (w₂ x y))

-- the disjoint flow join
def flowJoin {n : Nat} (w₁ w₂ : Fin n → Fin n → RatV3) : Fin n → Fin n → RatV3 :=
  fun x y => qAdd (w₁ x y) (w₂ x y)

structure Flow (n : Nat) where
  w : Fin n → Fin n → RatV3
  w_nonneg : ∀ x y, qLe qZero (w x y)
  rank : Fin n → Nat
  acyclic : ∀ x y, qLt qZero (w x y) → rank x < rank y
  source : Fin n
  sink : Fin n
  src_ne_sink : source ≠ sink
  balanced : ∀ x, x ≠ source → x ≠ sink → qEq (balance w x) qZero
  displace_source : qEq (boundary w source) qOne
  displace_sink : qEq (boundary w sink) (qNeg qOne)

-- ---------------------------------------------------------------------------
-- T.BT.1.4 — the six-event diamond and the three-step direct path
--
-- events 0..5 are  s, a, b, c, d, t.  Both chains of the diamond run from the
-- source 0 to the sink 5; the direct path is the upper chain with unit weight.
-- ---------------------------------------------------------------------------

@[reducible] def topChain (x y : Fin 6) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 5)

@[reducible] def botChain (x y : Fin 6) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 5)

@[reducible] def chainEdge (x y : Fin 6) : Prop := topChain x y ∨ botChain x y

-- the diamond carries the split (p, 1 − p), one share per chain
def diamondW (p : RatV3) : Fin 6 → Fin 6 → RatV3 :=
  fun x y => if topChain x y then p else if botChain x y then qSub qOne p else qZero

-- the three-step direct path carries the whole unit on the upper chain
def pathW : Fin 6 → Fin 6 → RatV3 :=
  fun x y => if topChain x y then qOne else qZero

-- behavioral checks of the two weight matrices (definitional)
example : edgeCount 6 pathW = 3 := by decide

example : edgeCount 6 (diamondW qHalf) = 6 := by decide

example : edgeCount 6 (diamondW qZero) = 3 := by decide

-- natural-number weighting of the same six-event support
def natOut (w : Fin 6 → Fin 6 → Nat) (x : Fin 6) : Nat :=
  ((List.finRange 6).map (fun y => w x y)).sum

def natIn (w : Fin 6 → Fin 6 → Nat) (x : Fin 6) : Nat :=
  ((List.finRange 6).map (fun y => w y x)).sum

def natBalance (w : Fin 6 → Fin 6 → Nat) (x : Fin 6) : Int :=
  (natOut w x : Int) - (natIn w x : Int)

-- a natural-number realisation of the diamond: support inside the diamond, positive
-- on it, and the displacement field of one unit from source to sink
@[reducible] def NatDiamond (w : Fin 6 → Fin 6 → Nat) : Prop :=
  (∀ x y, w x y ≠ 0 → chainEdge x y) ∧
  (∀ x y, chainEdge x y → 0 < w x y) ∧
  natBalance w 0 = 1 ∧ natBalance w 5 = -1 ∧
  natBalance w 1 = 0 ∧ natBalance w 2 = 0 ∧ natBalance w 3 = 0 ∧ natBalance w 4 = 0

def T_BT_1_4_noNat_stmt : Prop := ¬ ∃ w : Fin 6 → Fin 6 → Nat, NatDiamond w

def T_BT_1_4_split_stmt (p : RatV3) : Prop :=
  qLt qZero p → qLt p qOne →
    qEq (diamondW p 0 1) p ∧ qEq (diamondW p 0 2) (qSub qOne p) ∧
    qEq (diamondW p 1 3) p ∧ qEq (diamondW p 2 4) (qSub qOne p) ∧
    qEq (diamondW p 3 5) p ∧ qEq (diamondW p 4 5) (qSub qOne p)

def T_BT_1_4_displacement_stmt (p : RatV3) : Prop :=
  qLt qZero p → qLt p qOne →
    (∀ x, qEq (boundary (diamondW p) x) (boundary pathW x)) ∧
    qEq (boundary (diamondW p) 0) qOne ∧ qEq (boundary (diamondW p) 5) (qNeg qOne) ∧
    (∀ x, x ≠ 0 → x ≠ 5 → qEq (boundary (diamondW p) x) qZero)

def T_BT_1_4_ledger_stmt (p : RatV3) : Prop :=
  qLt qZero p → qLt p qOne → edgeCount 6 pathW + 3 = edgeCount 6 (diamondW p)

def T_BT_1_4_realises_stmt (p : RatV3) : Prop :=
  qLt qZero p → qLt p qOne →
    ∃ G : Flow 6, (∀ x y, qEq (G.w x y) (diamondW p x y)) ∧
      G.source = 0 ∧ G.sink = 5

-- ---------------------------------------------------------------------------
-- T.BT.1.5 — flow join laws
-- ---------------------------------------------------------------------------

def T_BT_1_5_join_displacement_stmt (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) : Prop :=
  ∀ x, qEq (boundary (flowJoin w₁ w₂) x) (qAdd (boundary w₁ x) (boundary w₂ x))

def T_BT_1_5_join_edges_stmt (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) : Prop :=
  (∀ x y, qLe qZero (w₁ x y)) → (∀ x y, qLe qZero (w₂ x y)) →
  disjointSupport w₁ w₂ → edgeCount n (flowJoin w₁ w₂) = edgeCount n w₁ + edgeCount n w₂

def T_BT_1_5_join_equiv_stmt (n : Nat) (w₁ w₁' w₂ w₂' : Fin n → Fin n → RatV3) : Prop :=
  flowEquiv w₁ w₁' → flowEquiv w₂ w₂' → flowEquiv (flowJoin w₁ w₂) (flowJoin w₁' w₂')

def T_BT_1_5_join_balanced_stmt (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3)
    (src snk : Fin n) : Prop :=
  (∀ x, x ≠ src → x ≠ snk → qEq (balance w₁ x) qZero) →
  (∀ x, x ≠ src → x ≠ snk → qEq (balance w₂ x) qZero) →
  (∀ x, x ≠ src → x ≠ snk → qEq (balance (flowJoin w₁ w₂) x) qZero)

def T_BT_1_5_join_nonneg_stmt (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) : Prop :=
  (∀ x y, qLe qZero (w₁ x y)) → (∀ x y, qLe qZero (w₂ x y)) →
  (∀ x y, qLe qZero (flowJoin w₁ w₂ x y))

end Qubiticks
