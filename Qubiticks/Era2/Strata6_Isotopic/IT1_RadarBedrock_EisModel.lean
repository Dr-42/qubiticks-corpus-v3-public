import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_EisRing

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary cyclotomic model instances:
the two-point model over the rational shares and the three-point model over
the Eisenstein ring.  Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## The two-point model over the rational shares -/

/-- The rational cyclotomic model with zeta = -1 and n = 2. -/
def ratCyclo2 : CycloModel RatV3 where
  ring := ratRing
  n := 2
  nPos := by decide
  zeta := qNeg qOne
  zetaPowN := by
    change qEq (qMul (qNeg qOne) (qMul (qNeg qOne) qOne)) qOne
    decide
  cancelZeta := by
    intro d hd0 hd2 x h
    have hd1 : d = 1 := by omega
    subst d
    have hf : qEq (qSub qOne (SetoidRing.powNat ratRing (qNeg qOne) 1)) qTwo := by
      decide
    have hx : qEq (qMul qTwo x) qZero := by
      have hc : qEq
          (qMul (qSub qOne (SetoidRing.powNat ratRing (qNeg qOne) 1)) x)
          (qMul qTwo x) := qEq_congr_mul hf (qEq_refl x)
      exact qEq_trans (qEq_symm hc) h
    have hnum := (qEq_zero_iff (qMul qTwo x)).mp hx
    change 2 * x.num = 0 at hnum
    have hxnum : x.num = 0 := by omega
    exact (qEq_zero_iff x).mpr hxnum
  conj := fun x => x
  conjCongr := fun h => h
  conjAdd := fun a b => qEq_refl (qAdd a b)
  conjMul := fun a b => qEq_refl (qMul a b)
  conjZeta := by
    change qEq (qNeg qOne) (qMul (qNeg qOne) qOne)
    decide

/-! ## The three-point model over the Eisenstein ring -/

/-- The primitive third root relation 1 + z + z^2 = 0. -/
theorem eis_zeta_relation :
    eisEq (eisAdd eisOne (eisAdd eisZeta eisZeta2)) eisZero := by
  unfold eisEq
  decide

/-- The third power of the primitive root is one. -/
theorem eis_zeta_pow3 :
    eisEq (SetoidRing.powNat eisRing eisZeta 3) eisOne := by
  unfold eisEq
  decide

/-- Multiplication by 1 - z is injective on the Eisenstein ring. -/
theorem eis_cancel_one_minus_zeta {x : EisensteinRat}
    (h : eisEq (eisMul (qOne, qNeg qOne) x) eisZero) :
    eisEq x eisZero := by
  have h0 := h.1
  have h1 := h.2
  let env : Nat → RatV3 := fun i => if i = 0 then x.1 else x.2
  have hid0 : qEq
      (qSub (qMul qOne x.1) (qMul (qNeg qOne) x.2))
      (qAdd x.1 x.2) :=
    qRing_eq env
      (rrS (rrM (rrC 1) (rrV 0)) (rrM (rrC (-1)) (rrV 1)))
      (rrA (rrV 0) (rrV 1)) (by rfl)
  have hE0 : qEq (qAdd x.1 x.2) qZero :=
    qEq_trans (qEq_symm hid0) h0
  have hid1 : qEq
      (qSub (qAdd (qMul qOne x.2) (qMul (qNeg qOne) x.1))
        (qMul (qNeg qOne) x.2))
      (qAdd (qSub qZero x.1) (qMul qTwo x.2)) :=
    qRing_eq env
      (rrS (rrA (rrM (rrC 1) (rrV 1)) (rrM (rrC (-1)) (rrV 0)))
        (rrM (rrC (-1)) (rrV 1)))
      (rrA (rrS (rrC 0) (rrV 0)) (rrM (rrC 2) (rrV 1))) (by rfl)
  have hE1 : qEq (qAdd (qSub qZero x.1) (qMul qTwo x.2)) qZero :=
    qEq_trans (qEq_symm hid1) h1
  have hcomb : qEq
      (qAdd (qAdd x.1 x.2) (qAdd (qSub qZero x.1) (qMul qTwo x.2))) qZero :=
    qEq_trans (qEq_congr_add hE0 hE1) (qAdd_zero qZero)
  have h3b : qEq (qMul qThree x.2) qZero := by
    have hring : qEq
        (qAdd (qAdd x.1 x.2) (qAdd (qSub qZero x.1) (qMul qTwo x.2)))
        (qMul qThree x.2) :=
      qRing_eq env
        (rrA (rrA (rrV 0) (rrV 1))
          (rrA (rrS (rrC 0) (rrV 0)) (rrM (rrC 2) (rrV 1))))
        (rrM (rrC 3) (rrV 1)) (by rfl)
    exact qEq_trans (qEq_symm hring) hcomb
  have hbnum := (qEq_zero_iff (qMul qThree x.2)).mp h3b
  change 3 * x.2.num = 0 at hbnum
  have hxb : qEq x.2 qZero := (qEq_zero_iff x.2).mpr (by omega)
  have hx : qEq (qAdd x.1 x.2) (qAdd x.1 qZero) :=
    qEq_congr_add (qEq_refl x.1) hxb
  have hxa : qEq x.1 qZero :=
    qEq_trans (qEq_symm (qAdd_zero x.1)) (qEq_trans (qEq_symm hx) hE0)
  exact ⟨hxa, hxb⟩

/-- Multiplication by 1 - z^2 is injective on the Eisenstein ring. -/
theorem eis_cancel_one_minus_zeta2 {x : EisensteinRat}
    (h : eisEq (eisMul (qTwo, qOne) x) eisZero) :
    eisEq x eisZero := by
  have h0 := h.1
  have h1 := h.2
  let env : Nat → RatV3 := fun i => if i = 0 then x.1 else x.2
  have hid1 : qEq
      (qSub (qAdd (qMul qTwo x.2) (qMul qOne x.1)) (qMul qOne x.2))
      (qAdd x.1 x.2) :=
    qRing_eq env
      (rrS (rrA (rrM (rrC 2) (rrV 1)) (rrM (rrC 1) (rrV 0)))
        (rrM (rrC 1) (rrV 1)))
      (rrA (rrV 0) (rrV 1)) (by rfl)
  have hE1 : qEq (qAdd x.1 x.2) qZero :=
    qEq_trans (qEq_symm hid1) h1
  have h0' : qEq
      (qSub (qMul qTwo x.1) (qMul qOne x.2)) qZero := h0
  have hcomb : qEq
      (qAdd (qSub (qMul qTwo x.1) (qMul qOne x.2)) (qAdd x.1 x.2)) qZero :=
    qEq_trans (qEq_congr_add h0' hE1) (qAdd_zero qZero)
  have h3a : qEq (qMul qThree x.1) qZero := by
    have hring : qEq
        (qAdd (qSub (qMul qTwo x.1) (qMul qOne x.2)) (qAdd x.1 x.2))
        (qMul qThree x.1) :=
      qRing_eq env
        (rrA (rrS (rrM (rrC 2) (rrV 0)) (rrM (rrC 1) (rrV 1)))
          (rrA (rrV 0) (rrV 1)))
        (rrM (rrC 3) (rrV 0)) (by rfl)
    exact qEq_trans (qEq_symm hring) hcomb
  have hanum := (qEq_zero_iff (qMul qThree x.1)).mp h3a
  change 3 * x.1.num = 0 at hanum
  have hxa : qEq x.1 qZero := (qEq_zero_iff x.1).mpr (by omega)
  have hx : qEq (qAdd x.1 x.2) (qAdd qZero x.2) :=
    qEq_congr_add hxa (qEq_refl x.2)
  have hxb : qEq x.2 qZero :=
    qEq_trans (qEq_symm (SetoidRing.zeroAdd ratRing x.2))
      (qEq_trans (qEq_symm hx) hE1)
  exact ⟨hxa, hxb⟩

/-- The three-point cyclotomic model over the Eisenstein ring. -/
def eisCyclo3 : CycloModel EisensteinRat where
  ring := eisRing
  n := 3
  nPos := by decide
  zeta := eisZeta
  zetaPowN := eis_zeta_pow3
  cancelZeta := by
    intro d hd0 hd3 x h
    have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with hd1 | hd2
    · subst d
      have hf : eisEq
          (eisSub eisOne (SetoidRing.powNat eisRing eisZeta 1))
          (qOne, qNeg qOne) := by
        unfold eisEq
        decide
      have hcong : eisEq
          (eisMul (eisSub eisOne (SetoidRing.powNat eisRing eisZeta 1)) x)
          (eisMul (qOne, qNeg qOne) x) :=
        eisRing.congrMul hf (eisRing.refl x)
      have h' : eisEq (eisMul (qOne, qNeg qOne) x) eisZero :=
        eisRing.trans (eisRing.symm hcong) h
      exact eis_cancel_one_minus_zeta h'
    · subst d
      have hf : eisEq
          (eisSub eisOne (SetoidRing.powNat eisRing eisZeta 2))
          (qTwo, qOne) := by
        unfold eisEq
        decide
      have hcong : eisEq
          (eisMul (eisSub eisOne (SetoidRing.powNat eisRing eisZeta 2)) x)
          (eisMul (qTwo, qOne) x) :=
        eisRing.congrMul hf (eisRing.refl x)
      have h' : eisEq (eisMul (qTwo, qOne) x) eisZero :=
        eisRing.trans (eisRing.symm hcong) h
      exact eis_cancel_one_minus_zeta2 h'
  conj := eisConj
  conjCongr := fun h =>
    ⟨qEq_congr_sub h.1 h.2, qEq_congr_neg h.2⟩
  conjAdd := fun x y => by
    let env : Nat → RatV3 := fun i =>
      if i = 0 then x.1 else if i = 1 then x.2
      else if i = 2 then y.1 else y.2
    refine ⟨?_, ?_⟩
    · exact qRing_eq env
        (rrS (rrA (rrV 0) (rrV 2)) (rrA (rrV 1) (rrV 3)))
        (rrA (rrS (rrV 0) (rrV 1)) (rrS (rrV 2) (rrV 3))) (by rfl)
    · exact qNeg_add x.2 y.2
  conjMul := fun x y => by
    change eisEq (eisConj (eisMul x y)) (eisMul (eisConj x) (eisConj y))
    let env : Nat → RatV3 := fun i =>
      if i = 0 then x.1 else if i = 1 then x.2
      else if i = 2 then y.1 else y.2
    let a0 := rrV 0
    let a1 := rrV 1
    let b0 := rrV 2
    let b1 := rrV 3
    refine ⟨?_, ?_⟩
    · exact qRing_eq env
        (rrS (em0 a0 a1 b0 b1) (em1 a0 a1 b0 b1))
        (em0 (rrS a0 a1) (RExpr.neg a1) (rrS b0 b1) (RExpr.neg b1))
        (by rfl)
    · exact qRing_eq env
        (RExpr.neg (em1 a0 a1 b0 b1))
        (em1 (rrS a0 a1) (RExpr.neg a1) (rrS b0 b1) (RExpr.neg b1))
        (by rfl)
  conjZeta := by
    change eisEq (eisConj eisZeta)
      (SetoidRing.powNat eisRing eisZeta (3 - 1))
    unfold eisEq
    decide

end IT1

end Qubiticks
