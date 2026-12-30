import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Powers

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary Eisenstein ring
Q[z]/(z^2+z+1) over rational-share pairs.  Nothing here is a block.
-/

set_option maxHeartbeats 8000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Rational scaling cancellation -/

/-- Cancelling a rational scaling pair whose product is one. -/
theorem qMul_cancel_scale (c d : RatV3) (h : qEq (qMul c d) qOne) (x : RatV3) :
    qEq (qMul c (qMul d x)) x := by
  have h1 : qEq (qMul c (qMul d x)) (qMul (qMul c d) x) :=
    qEq_symm (qMul_assoc c d x)
  have h2 : qEq (qMul (qMul c d) x) (qMul qOne x) :=
    qEq_congr_mul h (qEq_refl x)
  have h3 : qEq (qMul qOne x) x :=
    qEq_trans (qMul_comm qOne x) (qMul_one x)
  exact qEq_trans h1 (qEq_trans h2 h3)

/-- One half of twice a share is the share. -/
theorem qHalf_two (x : RatV3) : qEq (qMul qHalf (qMul qTwo x)) x :=
  qMul_cancel_scale qHalf qTwo (by decide) x

/-- One third of three times a share is the share. -/
theorem qThird_three (x : RatV3) : qEq (qMul qThird (qMul qThree x)) x :=
  qMul_cancel_scale qThird qThree (by decide) x

/-! ## Eisenstein pair expressions for reflection -/

/-- First component of a product of Eisenstein pairs. -/
@[reducible] def em0 (a0 a1 b0 b1 : RExpr) : RExpr :=
  rrS (rrM a0 b0) (rrM a1 b1)

/-- Second component of a product of Eisenstein pairs. -/
@[reducible] def em1 (a0 a1 b0 b1 : RExpr) : RExpr :=
  rrS (rrA (rrM a0 b1) (rrM a1 b0)) (rrM a1 b1)

/-- Addition of Eisenstein pair expressions. -/
@[reducible] def epAdd (x y : RExpr × RExpr) : RExpr × RExpr :=
  (rrA x.1 y.1, rrA x.2 y.2)

/-- Subtraction of Eisenstein pair expressions. -/
@[reducible] def epSub (x y : RExpr × RExpr) : RExpr × RExpr :=
  (rrS x.1 y.1, rrS x.2 y.2)

/-- Multiplication of Eisenstein pair expressions. -/
@[reducible] def epMul (x y : RExpr × RExpr) : RExpr × RExpr :=
  (em0 x.1 x.2 y.1 y.2, em1 x.1 x.2 y.1 y.2)

/-- Integer scaling of an Eisenstein pair expression. -/
@[reducible] def epScale (k : Int) (x : RExpr × RExpr) : RExpr × RExpr :=
  (rrM (rrC k) x.1, rrM (rrC k) x.2)

/-- The primitive third root as an expression pair. -/
@[reducible] def epZeta : RExpr × RExpr := (rrC 0, rrC 1)

/-- The square of the primitive third root as an expression pair. -/
@[reducible] def epZeta2 : RExpr × RExpr := (rrC (-1), rrC (-1))

/-- Conjugation as an expression pair. -/
@[reducible] def epConj (x : RExpr × RExpr) : RExpr × RExpr :=
  (rrS x.1 x.2, rrS (rrC 0) x.2)

/-! ## The Eisenstein ring -/

/-- The Eisenstein ring Q[z]/(z^2+z+1) as a setoid commutative ring. -/
def eisRing : SetoidRing EisensteinRat where
  eq := eisEq
  refl := fun _ => ⟨qEq_refl _, qEq_refl _⟩
  symm := fun h => ⟨qEq_symm h.1, qEq_symm h.2⟩
  trans := fun h1 h2 => ⟨qEq_trans h1.1 h2.1, qEq_trans h1.2 h2.2⟩
  zero := eisZero
  one := eisOne
  add := eisAdd
  neg := eisNeg
  sub := eisSub
  mul := eisMul
  ofInt := fun k => (qOfInt k, qZero)
  congrAdd := fun h1 h2 => ⟨qEq_congr_add h1.1 h2.1, qEq_congr_add h1.2 h2.2⟩
  congrNeg := fun h => ⟨qEq_congr_neg h.1, qEq_congr_neg h.2⟩
  congrMul := fun h1 h2 =>
    ⟨qEq_congr_sub (qEq_congr_mul h1.1 h2.1) (qEq_congr_mul h1.2 h2.2),
     qEq_congr_sub
       (qEq_congr_add (qEq_congr_mul h1.1 h2.2) (qEq_congr_mul h1.2 h2.1))
       (qEq_congr_mul h1.2 h2.2)⟩
  subDef := fun _ _ => ⟨qEq_refl _, qEq_refl _⟩
  ofIntZero := ⟨by decide, by decide⟩
  ofIntOne := ⟨by decide, by decide⟩
  ofIntAdd := fun a b =>
    ⟨ratRing.ofIntAdd a b, qEq_symm (qAdd_zero qZero)⟩
  ofIntMul := fun a b => by
    let env : Nat → RatV3 := fun i =>
      if i = 0 then qOfInt a else qOfInt b
    have hz : qEq
        (qSub (qMul (qOfInt a) (qOfInt b)) (qMul qZero qZero))
        (qMul (qOfInt a) (qOfInt b)) :=
      qRing_eq env
        (rrS (rrM (rrV 0) (rrV 1)) (rrM (rrC 0) (rrC 0)))
        (rrM (rrV 0) (rrV 1)) (by rfl)
    refine ⟨?_, ?_⟩
    · exact qEq_trans (ratRing.ofIntMul a b) (qEq_symm hz)
    · exact qRing_eq env (rrC 0)
        (rrS (rrA (rrM (rrV 0) (rrC 0)) (rrM (rrC 0) (rrV 1)))
          (rrM (rrC 0) (rrC 0))) (by rfl)
  ofIntNeg := fun a =>
    ⟨ratRing.ofIntNeg a, by
      have h : qEq (qNeg qZero) qZero := by decide
      exact qEq_symm h⟩
  addComm := fun x y => ⟨qAdd_comm x.1 y.1, qAdd_comm x.2 y.2⟩
  addAssoc := fun x y z =>
    ⟨qAdd_assoc x.1 y.1 z.1, qAdd_assoc x.2 y.2 z.2⟩
  addZero := fun x => ⟨qAdd_zero x.1, qAdd_zero x.2⟩
  addNeg := fun x => ⟨qAdd_neg x.1, qAdd_neg x.2⟩
  mulComm := fun x y => by
    let env : Nat → RatV3 := fun i =>
      if i = 0 then x.1 else if i = 1 then x.2
      else if i = 2 then y.1 else y.2
    let XR : RExpr × RExpr := (rrV 0, rrV 1)
    let YR : RExpr × RExpr := (rrV 2, rrV 3)
    exact ⟨qRing_eq env (epMul XR YR).1 (epMul YR XR).1 (by rfl),
      qRing_eq env (epMul XR YR).2 (epMul YR XR).2 (by rfl)⟩
  mulAssoc := fun x y z => by
    let env : Nat → RatV3 := fun i =>
      if i = 0 then x.1 else if i = 1 then x.2
      else if i = 2 then y.1 else if i = 3 then y.2
      else if i = 4 then z.1 else z.2
    let XR : RExpr × RExpr := (rrV 0, rrV 1)
    let YR : RExpr × RExpr := (rrV 2, rrV 3)
    let ZR : RExpr × RExpr := (rrV 4, rrV 5)
    exact ⟨qRing_eq env (epMul (epMul XR YR) ZR).1
        (epMul XR (epMul YR ZR)).1 (by rfl),
      qRing_eq env (epMul (epMul XR YR) ZR).2
        (epMul XR (epMul YR ZR)).2 (by rfl)⟩
  mulOne := fun x => by
    let env : Nat → RatV3 := fun i => if i = 0 then x.1 else x.2
    let XR : RExpr × RExpr := (rrV 0, rrV 1)
    let OneR : RExpr × RExpr := (rrC 1, rrC 0)
    exact ⟨qRing_eq env (epMul XR OneR).1 XR.1 (by rfl),
      qRing_eq env (epMul XR OneR).2 XR.2 (by rfl)⟩
  mulZero := fun x => by
    let env : Nat → RatV3 := fun i => if i = 0 then x.1 else x.2
    let XR : RExpr × RExpr := (rrV 0, rrV 1)
    let ZerR : RExpr × RExpr := (rrC 0, rrC 0)
    exact ⟨qRing_eq env (epMul XR ZerR).1 ZerR.1 (by rfl),
      qRing_eq env (epMul XR ZerR).2 ZerR.2 (by rfl)⟩
  leftDistrib := fun x y z => by
    let env : Nat → RatV3 := fun i =>
      if i = 0 then x.1 else if i = 1 then x.2
      else if i = 2 then y.1 else if i = 3 then y.2
      else if i = 4 then z.1 else z.2
    let XR : RExpr × RExpr := (rrV 0, rrV 1)
    let YR : RExpr × RExpr := (rrV 2, rrV 3)
    let ZR : RExpr × RExpr := (rrV 4, rrV 5)
    exact ⟨qRing_eq env (epMul XR (epAdd YR ZR)).1
        (epAdd (epMul XR YR) (epMul XR ZR)).1 (by rfl),
      qRing_eq env (epMul XR (epAdd YR ZR)).2
        (epAdd (epMul XR YR) (epMul XR ZR)).2 (by rfl)⟩

end IT1

end Qubiticks
