import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 • Stratum 1 (Qubitic) — constructive cut square root.

The lower cut `sqrtCut x` contains a rational q when q < 0, or when q >= 0 and
q^2 belongs to the lower set of x.  This matches the strict lower-cut convention
of the repository.  The main theorems are in QB1_CutSqrt_Proofs.
-/

namespace Qubiticks

namespace QB1CutSqrt

/-- The constructive lower cut of the non-negative square root of x. -/
def sqrtCut (x : Cut) : Cut :=
  ⟨fun q => qLt q qZero ∨ (qLe qZero q ∧ x.L (qMul q q))⟩


/-! ## D. the block cards -/

/-!
@block D.QB.1b.1 | The Constructive Cut Square Root | Definition | Math
@type op("sqrtCut") : bb(R) -> bb(R)
@semantics op("sqrtCut")(x) := { q : q < 0 or (0 <= q and q^2 in x) }
@basis D.BT.2.2, D.BT.1.1
@math The constructive lower cut of the non-negative square root of x consists of the rationals q that are negative, or that are non-negative with their square in the lower set of x. This is the strict lower-cut convention of the Dedekind reals: the cut never stores the square root itself, only the rational squares below it.
@phys The square-root cut is the constructive reading of the positive root used by the tick field of the QB.1 extension (the conformal factor is the root of one minus four times the edge share); the square root is a Dedekind-cut operation, not a measured numerical extraction.
@decl Qubiticks.QB1CutSqrt.sqrtCut

@block T.QB.1b.1 | The Cut Axioms of the Square Root | Theorem | Math
@stmt forall x : bb(R) ; op("isReal")(x) ==> op("respects")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("nonempty")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("downward")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("no_max")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("located")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("bounded")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("isCut")(op("sqrtCut")(x)) ; forall x : bb(R) ; op("isReal")(x) ==> op("isReal")(op("sqrtCut")(x))
@basis D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math For every located real x the square-root cut respects rational equality, is nonempty (it contains minus one), is downward closed, bounded, has no maximum, and is located; hence it is a cut and, with locatedness, is itself a located real. The individual axioms are exactly the five clauses of the cut predicate together with the located clause, so the additive square-root operation lands in the Dedekind reals.
@phys The cut axioms of the square root underwrite the continuous tick field and the conformal lapse of the QB.1 extension; the objects are Dedekind cuts of the rational stratum and no numerical evaluation occurs.
@proof forall x : bb(R) ; op("isReal")(x) ==> op("respects")(op("sqrtCut")(x)) | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@proof forall x : bb(R) ; op("nonempty")(op("sqrtCut")(x)) and forall x : bb(R) ; op("isReal")(x) ==> op("downward")(op("sqrtCut")(x)) | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@proof forall x : bb(R) ; op("isReal")(x) ==> op("no_max")(op("sqrtCut")(x)) and forall x : bb(R) ; op("isReal")(x) ==> op("located")(op("sqrtCut")(x)) | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@proof forall x : bb(R) ; op("isReal")(x) ==> op("bounded")(op("sqrtCut")(x)) and forall x : bb(R) ; op("isReal")(x) ==> op("isCut")(op("sqrtCut")(x)) and forall x : bb(R) ; op("isReal")(x) ==> op("isReal")(op("sqrtCut")(x)) | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@decl Qubiticks.QB1CutSqrt.sqrtCut_respects
@decl Qubiticks.QB1CutSqrt.sqrtCut_nonempty
@decl Qubiticks.QB1CutSqrt.sqrtCut_downward
@decl Qubiticks.QB1CutSqrt.sqrtCut_no_max
@decl Qubiticks.QB1CutSqrt.sqrtCut_located
@decl Qubiticks.QB1CutSqrt.sqrtCut_bounded
@decl Qubiticks.QB1CutSqrt.sqrtCut_isCut
@decl Qubiticks.QB1CutSqrt.sqrtCut_isReal

@block T.QB.1b.2 | Square-Root Order and Algebra Laws | Theorem | Math
@stmt forall x : bb(R) ; 0 <= op("sqrtCut")(x) ; forall x : bb(R) ; op("isReal")(x) and 0 <= x ==> op("sqrtCut")(x)^2 = x ; forall x : bb(R) ; op("isReal")(x) and 0 < x ==> 0 < op("sqrtCut")(x) ; forall x : bb(R) ; x <= 1 ==> op("sqrtCut")(x) <= 1 ; forall x, y : bb(R) ; op("isReal")(x) and op("isReal")(y) and 0 <= x and 0 <= y and x < y ==> op("sqrtCut")(x) < op("sqrtCut")(y) ; forall x, y : bb(R) ; x = y ==> op("sqrtCut")(x) = op("sqrtCut")(y)
@basis D.QB.1b.1, D.BT.2.2, D.BT.1.1
@math The square-root cut is non-negative for every cut, squares back to x on the located non-negative reals, is strictly positive exactly when x is strictly positive, stays at most one when x does, and is strictly increasing on the located non-negative reals. It also respects cut equality. These are the order and algebra laws the tick field uses without ever extracting a numerical root.
@phys The square law omega squared equals one minus four eps, and the strict monotonicity of omega on the matter zone, are the cut-level content of the conformal tick field built on this root; the laws are Dedekind-cut identities and no numerical evaluation occurs.
@proof forall x : bb(R) ; 0 <= op("sqrtCut")(x) | [D.QB.1b.1, D.BT.2.2]
@proof forall x : bb(R) ; op("isReal")(x) and 0 <= x ==> op("sqrtCut")(x)^2 = x | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@proof forall x : bb(R) ; op("isReal")(x) and 0 < x ==> 0 < op("sqrtCut")(x) and forall x : bb(R) ; x <= 1 ==> op("sqrtCut")(x) <= 1 | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@proof forall x, y : bb(R) ; op("isReal")(x) and op("isReal")(y) and 0 <= x and 0 <= y and x < y ==> op("sqrtCut")(x) < op("sqrtCut")(y) and forall x, y : bb(R) ; x = y ==> op("sqrtCut")(x) = op("sqrtCut")(y) | [D.QB.1b.1, D.BT.2.2, D.BT.1.1]
@decl Qubiticks.QB1CutSqrt.sqrtCut_nonneg
@decl Qubiticks.QB1CutSqrt.sqrtCut_sq
@decl Qubiticks.QB1CutSqrt.sqrtCut_pos
@decl Qubiticks.QB1CutSqrt.sqrtCut_le_one
@decl Qubiticks.QB1CutSqrt.sqrtCut_strict_mono
@decl Qubiticks.QB1CutSqrt.sqrtCut_congr
-/

end QB1CutSqrt

end Qubiticks
