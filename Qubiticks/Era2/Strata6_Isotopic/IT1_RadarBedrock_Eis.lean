import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_EisModel
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Cyclo

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary exact two- and three-point
transform proofs.  Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-- Exact two-point transform: inversion and Parseval with factor two. -/
theorem IT1_dft2_exact : T_IT1_dft2_exact_stmt := by
  intro a b
  let env : Nat → RatV3 := fun i => if i = 0 then a else b
  let AR : RExpr := rrV 0
  let BR : RExpr := rrV 1
  have hsum0 : qEq (qAdd (qAdd a b) (qSub a b)) (qMul qTwo a) :=
    qRing_eq env (rrA (rrA AR BR) (rrS AR BR)) (rrM (rrC 2) AR) (by rfl)
  have hsum1 : qEq (qSub (qAdd a b) (qSub a b)) (qMul qTwo b) :=
    qRing_eq env (rrS (rrA AR BR) (rrS AR BR))
      (rrM (rrC 2) BR) (by rfl)
  constructor
  · refine ⟨?_, ?_⟩
    · exact qEq_trans (qEq_congr_mul (qEq_refl qHalf) hsum0) (qHalf_two a)
    · exact qEq_trans (qEq_congr_mul (qEq_refl qHalf) hsum1) (qHalf_two b)
  · exact qRing_eq env
      (rrA (rrM (rrA AR BR) (rrA AR BR))
        (rrM (rrS AR BR) (rrS AR BR)))
      (rrM (rrC 2) (rrA (rrM AR AR) (rrM BR BR))) (by rfl)

/-- Cancelling an Eisenstein scaling pair whose product is one. -/
theorem eisScaleThird_cancel (s a : EisensteinRat)
    (h : eisEq s (eisScale qThree a)) :
    eisEq (eisScale qThird s) a := by
  rcases h with ⟨h0, h1⟩
  refine ⟨?_, ?_⟩
  · exact qEq_trans (qEq_congr_mul (qEq_refl qThird) h0) (qThird_three a.1)
  · exact qEq_trans (qEq_congr_mul (qEq_refl qThird) h1) (qThird_three a.2)

/-- A three-sample periodic signal of period three. -/
def sig3 (a b c : EisensteinRat) : Nat → EisensteinRat :=
  fun t => if t % 3 = 0 then a else if t % 3 = 1 then b else c

/-- Conjugation respects the Eisenstein equality. -/
theorem eisConj_congr {x y : EisensteinRat} (h : eisEq x y) :
    eisEq (eisConj x) (eisConj y) :=
  ⟨qEq_congr_sub h.1 h.2, qEq_congr_neg h.2⟩

/-- Multiplication by an embedded integer lands in the rational scaling. -/
theorem eisMul_ofInt_scale (k : RatV3) (x : EisensteinRat) :
    eisEq (eisMul (k, qZero) x) (eisScale k x) := by
  let env : Nat → RatV3 := fun i =>
    if i = 0 then k else if i = 1 then x.1 else x.2
  refine ⟨?_, ?_⟩
  · exact qRing_eq env
      (rrS (rrM (rrV 0) (rrV 1)) (rrM (rrC 0) (rrV 2)))
      (rrM (rrV 0) (rrV 1)) (by rfl)
  · exact qRing_eq env
      (rrS (rrA (rrM (rrV 0) (rrV 2)) (rrM (rrC 0) (rrV 1)))
        (rrM (rrC 0) (rrV 2)))
      (rrM (rrV 0) (rrV 2)) (by rfl)

/-- Sum of three terms. -/
theorem sumN_three {α : Type} (R : SetoidRing α) (f : Nat → α) :
    R.eq (sumN R f 3)
      (R.add (R.add (f 0) (f 1)) (f 2)) := by
  unfold sumN
  refine R.trans
    (R.congrAdd
      (R.congrAdd (SetoidRing.zeroAdd R (f 0)) (R.refl (f 1)))
      (R.refl (f 2))) ?_
  exact R.refl _

/-- Expanding the transform of a period-three signal. -/
theorem eis_dft_expand (a b c : EisensteinRat) (j : Nat) :
    eisRing.eq (dft eisCyclo3 (sig3 a b c) j)
      (eisAdd
        (eisAdd
          (eisMul (sig3 a b c 0) (ePos eisCyclo3 (j * 0)))
          (eisMul (sig3 a b c 1) (ePos eisCyclo3 (j * 1))))
        (eisMul (sig3 a b c 2) (ePos eisCyclo3 (j * 2)))) := by
  unfold dft
  exact sumN_three eisRing
    (fun t => eisRing.mul (sig3 a b c t) (ePos eisCyclo3 (j * t)))

/-- The transform values at the three frequencies. -/
theorem eis_dft_values (a b c : EisensteinRat) :
    eisRing.eq (dft eisCyclo3 (sig3 a b c) 0) (dft3 a b c).w0 ∧
    eisRing.eq (dft eisCyclo3 (sig3 a b c) 1) (dft3 a b c).w1 ∧
    eisRing.eq (dft eisCyclo3 (sig3 a b c) 2) (dft3 a b c).w2 := by
  have hm0 : (0 : Nat) % 3 = 0 := by decide
  have hm1 : (1 : Nat) % 3 = 1 := by decide
  have hm2 : (2 : Nat) % 3 = 2 := by decide
  have hf0 : sig3 a b c 0 = a := by unfold sig3; rw [hm0]; simp
  have hf1 : sig3 a b c 1 = b := by unfold sig3; rw [hm1]; simp
  have hf2 : sig3 a b c 2 = c := by unfold sig3; rw [hm2]; simp
  have he0 : eisRing.eq (ePos eisCyclo3 0) eisOne := eisRing.refl eisOne
  have he1 : eisRing.eq (ePos eisCyclo3 1) eisZeta := by
    change eisRing.eq (eisMul eisZeta eisOne) eisZeta
    exact eisRing.mulOne eisZeta
  have he2 : eisRing.eq (ePos eisCyclo3 2) eisZeta2 := by
    change eisRing.eq (eisMul eisZeta (eisMul eisZeta eisOne))
      (eisMul eisZeta eisZeta)
    exact eisRing.congrMul (eisRing.refl eisZeta) (eisRing.mulOne eisZeta)
  have he4 : eisRing.eq (ePos eisCyclo3 4) eisZeta := by
    change eisRing.eq (eisMul eisZeta (SetoidRing.powNat eisRing eisZeta 3))
      eisZeta
    refine eisRing.trans ?_ (eisRing.mulOne eisZeta)
    exact eisRing.congrMul (eisRing.refl eisZeta) eis_zeta_pow3
  let env : Nat → EisensteinRat := fun i =>
    if i = 0 then a else if i = 1 then b else c
  have hring0 : eisRing.eq
      (eisAdd
        (eisAdd (eisMul a eisOne) (eisMul b eisOne))
        (eisMul c eisOne))
      (eisAdd (eisAdd a b) c) := by
    let AR : RExpr := rrV 0
    let BR : RExpr := rrV 1
    let CR : RExpr := rrV 2
    exact ring_eq eisRing env
      (rrA (rrA (rrM AR (rrC 1)) (rrM BR (rrC 1)))
        (rrM CR (rrC 1)))
      (rrA (rrA AR BR) CR) (by rfl)
  have h0 : eisRing.eq (dft eisCyclo3 (sig3 a b c) 0) (dft3 a b c).w0 := by
    have h := eis_dft_expand a b c 0
    refine eisRing.trans h ?_
    rw [hf0, hf1, hf2]
    have hcong : eisRing.eq
        (eisAdd
          (eisAdd (eisMul a (ePos eisCyclo3 (0 * 0)))
            (eisMul b (ePos eisCyclo3 (0 * 1))))
          (eisMul c (ePos eisCyclo3 (0 * 2))))
        (eisAdd
          (eisAdd (eisMul a eisOne) (eisMul b eisOne))
          (eisMul c eisOne)) := by
      have ha := eisRing.congrMul (eisRing.refl a) he0
      have hb := eisRing.congrMul (eisRing.refl b) he0
      have hc := eisRing.congrMul (eisRing.refl c) he0
      exact eisRing.congrAdd (eisRing.congrAdd ha hb) hc
    exact eisRing.trans hcong hring0
  have h1 : eisRing.eq (dft eisCyclo3 (sig3 a b c) 1) (dft3 a b c).w1 := by
    have h := eis_dft_expand a b c 1
    refine eisRing.trans h ?_
    rw [hf0, hf1, hf2]
    have ha : eisRing.eq (eisMul a (ePos eisCyclo3 (1 * 0))) a :=
      eisRing.trans (eisRing.congrMul (eisRing.refl a) he0) (eisRing.mulOne a)
    have hb : eisRing.eq (eisMul b (ePos eisCyclo3 (1 * 1)))
        (eisMul b eisZeta) :=
      eisRing.congrMul (eisRing.refl b) he1
    have hc : eisRing.eq (eisMul c (ePos eisCyclo3 (1 * 2)))
        (eisMul c eisZeta2) :=
      eisRing.congrMul (eisRing.refl c) he2
    exact eisRing.congrAdd (eisRing.congrAdd ha hb) hc
  have h2 : eisRing.eq (dft eisCyclo3 (sig3 a b c) 2) (dft3 a b c).w2 := by
    have h := eis_dft_expand a b c 2
    refine eisRing.trans h ?_
    rw [hf0, hf1, hf2]
    have ha : eisRing.eq (eisMul a (ePos eisCyclo3 (2 * 0))) a :=
      eisRing.trans (eisRing.congrMul (eisRing.refl a) he0) (eisRing.mulOne a)
    have hb : eisRing.eq (eisMul b (ePos eisCyclo3 (2 * 1)))
        (eisMul b eisZeta2) :=
      eisRing.congrMul (eisRing.refl b) he2
    have hc : eisRing.eq (eisMul c (ePos eisCyclo3 (2 * 2)))
        (eisMul c eisZeta) :=
      eisRing.congrMul (eisRing.refl c) he4
    exact eisRing.congrAdd (eisRing.congrAdd ha hb) hc
  exact ⟨h0, h1, h2⟩

/-- The inverse transform values at the three times. -/
theorem eis_invDft_expand (a b c : EisensteinRat) (s : Nat) :
    eisRing.eq (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) s)
      (eisAdd
        (eisAdd
          (eisMul (dft eisCyclo3 (sig3 a b c) 0) (eNeg eisCyclo3 (0 * s)))
          (eisMul (dft eisCyclo3 (sig3 a b c) 1) (eNeg eisCyclo3 (1 * s))))
        (eisMul (dft eisCyclo3 (sig3 a b c) 2) (eNeg eisCyclo3 (2 * s)))) := by
  unfold invDft
  exact sumN_three eisRing
    (fun j => eisRing.mul (dft eisCyclo3 (sig3 a b c) j)
      (eNeg eisCyclo3 (j * s)))

/-- Concrete inverse powers of the primitive root in the three-point model. -/
theorem eis_eNeg_one : eisRing.eq (eNeg eisCyclo3 1) eisZeta2 := by
  change eisEq (eNeg eisCyclo3 1) eisZeta2
  unfold eisEq
  decide

theorem eis_eNeg_two : eisRing.eq (eNeg eisCyclo3 2) eisZeta := by
  change eisEq (eNeg eisCyclo3 2) eisZeta
  unfold eisEq
  decide

theorem eis_eNeg_four : eisRing.eq (eNeg eisCyclo3 4) eisZeta2 := by
  change eisEq (eNeg eisCyclo3 4) eisZeta2
  unfold eisEq
  decide

/-- The inverse transform values in terms of the three-point definitions. -/
theorem eis_invDft_values (a b c : EisensteinRat) :
    eisRing.eq (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 0)
      (eisAdd (eisAdd (dft3 a b c).w0 (dft3 a b c).w1) (dft3 a b c).w2) ∧
    eisRing.eq (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 1)
      (eisAdd
        (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta2))
        (eisMul (dft3 a b c).w2 eisZeta)) ∧
    eisRing.eq (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 2)
      (eisAdd
        (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta))
        (eisMul (dft3 a b c).w2 eisZeta2)) := by
  have hvals := eis_dft_values a b c
  have hd0 := hvals.1
  have hd1 := hvals.2.1
  have hd2 := hvals.2.2
  have henen0 : eisRing.eq (eNeg eisCyclo3 0) eisOne := eisRing.refl eisOne
  constructor
  · have h := eis_invDft_expand a b c 0
    refine eisRing.trans h ?_
    have t0 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 0) (eNeg eisCyclo3 (0 * 0)))
        (dft3 a b c).w0 :=
      eisRing.trans (eisRing.congrMul hd0 henen0) (eisRing.mulOne (dft3 a b c).w0)
    have t1 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 1) (eNeg eisCyclo3 (1 * 0)))
        (dft3 a b c).w1 :=
      eisRing.trans (eisRing.congrMul hd1 henen0) (eisRing.mulOne (dft3 a b c).w1)
    have t2 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 2) (eNeg eisCyclo3 (2 * 0)))
        (dft3 a b c).w2 :=
      eisRing.trans (eisRing.congrMul hd2 henen0) (eisRing.mulOne (dft3 a b c).w2)
    exact eisRing.congrAdd (eisRing.congrAdd t0 t1) t2
  · constructor
    · have h := eis_invDft_expand a b c 1
      refine eisRing.trans h ?_
      have t0 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 0) (eNeg eisCyclo3 (0 * 1)))
          (dft3 a b c).w0 :=
        eisRing.trans (eisRing.congrMul hd0 henen0)
          (eisRing.mulOne (dft3 a b c).w0)
      have t1 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 1) (eNeg eisCyclo3 (1 * 1)))
          (eisMul (dft3 a b c).w1 eisZeta2) :=
        eisRing.congrMul hd1 eis_eNeg_one
      have t2 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 2) (eNeg eisCyclo3 (2 * 1)))
          (eisMul (dft3 a b c).w2 eisZeta) :=
        eisRing.congrMul hd2 eis_eNeg_two
      exact eisRing.congrAdd (eisRing.congrAdd t0 t1) t2
    · have h := eis_invDft_expand a b c 2
      refine eisRing.trans h ?_
      have t0 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 0) (eNeg eisCyclo3 (0 * 2)))
          (dft3 a b c).w0 :=
        eisRing.trans (eisRing.congrMul hd0 henen0)
          (eisRing.mulOne (dft3 a b c).w0)
      have t1 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 1) (eNeg eisCyclo3 (1 * 2)))
          (eisMul (dft3 a b c).w1 eisZeta) :=
        eisRing.congrMul hd1 eis_eNeg_two
      have t2 : eisRing.eq
          (eisMul (dft eisCyclo3 (sig3 a b c) 2) (eNeg eisCyclo3 (2 * 2)))
          (eisMul (dft3 a b c).w2 eisZeta2) :=
        eisRing.congrMul hd2 eis_eNeg_four
      exact eisRing.congrAdd (eisRing.congrAdd t0 t1) t2

/-- The period-three signal is periodic for the three-point model. -/
theorem eis_sig3_periodic (a b c : EisensteinRat) :
    IsPeriodic eisCyclo3 (sig3 a b c) := by
  intro t
  unfold sig3
  change eisRing.eq
    (if (t + 3) % 3 = 0 then a else if (t + 3) % 3 = 1 then b else c)
    (if t % 3 = 0 then a else if t % 3 = 1 then b else c)
  have hmod : (t + 3) % 3 = t % 3 := by omega
  rw [hmod]
  exact eisRing.refl _

/-- Exact three-point transform over the Eisenstein ring: inversion and
Parseval with factor three. -/
theorem IT1_dft3_exact : T_IT1_dft3_exact_stmt := by
  intro a b c
  have hper := eis_sig3_periodic a b c
  have hf0 : sig3 a b c 0 = a := by
    have hm0 : (0 : Nat) % 3 = 0 := by decide
    unfold sig3; rw [hm0]; simp
  have hf1 : sig3 a b c 1 = b := by
    have hm1 : (1 : Nat) % 3 = 1 := by decide
    unfold sig3; rw [hm1]; simp
  have hf2 : sig3 a b c 2 = c := by
    have hm2 : (2 : Nat) % 3 = 2 := by decide
    unfold sig3; rw [hm2]; simp
  have hvals := eis_dft_values a b c
  have hd0 := hvals.1
  have hd1 := hvals.2.1
  have hd2 := hvals.2.2
  have hinvvals := eis_invDft_values a b c
  -- Inversion for the three times, from the general model theorem.
  have e0 : eisRing.eq (eisScale qThree a)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 0) := by
    have h := IT1_cyclo_inversion eisCyclo3 (sig3 a b c) hper 0 (by decide)
    rw [hf0] at h
    change eisRing.eq (eisMul (qThree, qZero) a)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 0) at h
    exact eisRing.trans (eisRing.symm (eisMul_ofInt_scale qThree a)) h
  have e1 : eisRing.eq (eisScale qThree b)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 1) := by
    have h := IT1_cyclo_inversion eisCyclo3 (sig3 a b c) hper 1 (by decide)
    rw [hf1] at h
    change eisRing.eq (eisMul (qThree, qZero) b)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 1) at h
    exact eisRing.trans (eisRing.symm (eisMul_ofInt_scale qThree b)) h
  have e2 : eisRing.eq (eisScale qThree c)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 2) := by
    have h := IT1_cyclo_inversion eisCyclo3 (sig3 a b c) hper 2 (by decide)
    rw [hf2] at h
    change eisRing.eq (eisMul (qThree, qZero) c)
      (invDft eisCyclo3 (dft eisCyclo3 (sig3 a b c)) 2) at h
    exact eisRing.trans (eisRing.symm (eisMul_ofInt_scale qThree c)) h
  have h3a : eisEq
      (eisAdd (eisAdd (dft3 a b c).w0 (dft3 a b c).w1) (dft3 a b c).w2)
      (eisScale qThree a) :=
    eisRing.symm (eisRing.trans e0 hinvvals.1)
  have h3b : eisEq
      (eisAdd (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta2))
        (eisMul (dft3 a b c).w2 eisZeta))
      (eisScale qThree b) :=
    eisRing.symm (eisRing.trans e1 hinvvals.2.1)
  have h3c : eisEq
      (eisAdd (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta))
        (eisMul (dft3 a b c).w2 eisZeta2))
      (eisScale qThree c) :=
    eisRing.symm (eisRing.trans e2 hinvvals.2.2)
  have hinv : eisTripleEq (idft3 (dft3 a b c)) ⟨a, b, c⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · exact eisScaleThird_cancel
        (eisAdd (eisAdd (dft3 a b c).w0 (dft3 a b c).w1) (dft3 a b c).w2) a h3a
    · exact eisScaleThird_cancel
        (eisAdd (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta2))
          (eisMul (dft3 a b c).w2 eisZeta)) b h3b
    · exact eisScaleThird_cancel
        (eisAdd (eisAdd (dft3 a b c).w0 (eisMul (dft3 a b c).w1 eisZeta))
          (eisMul (dft3 a b c).w2 eisZeta2)) c h3c
  -- Parseval via the general three-point model.
  have hcycE : eisRing.eq
      (cycloEnergy eisCyclo3 (dft eisCyclo3 (sig3 a b c)))
      (eisEnergy (dft3 a b c)) := by
    unfold cycloEnergy
    change eisRing.eq
      (sumN eisRing (fun t => eisRing.mul
        (dft eisCyclo3 (sig3 a b c) t)
        (eisConj (dft eisCyclo3 (sig3 a b c) t))) 3)
      (eisEnergy (dft3 a b c))
    refine eisRing.trans (sumN_three eisRing (fun t => eisRing.mul
      (dft eisCyclo3 (sig3 a b c) t)
      (eisConj (dft eisCyclo3 (sig3 a b c) t)))) ?_
    have c0 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 0)
          (eisConj (dft eisCyclo3 (sig3 a b c) 0)))
        (eisMul (dft3 a b c).w0 (eisConj (dft3 a b c).w0)) :=
      eisRing.congrMul hd0 (eisConj_congr hd0)
    have c1 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 1)
          (eisConj (dft eisCyclo3 (sig3 a b c) 1)))
        (eisMul (dft3 a b c).w1 (eisConj (dft3 a b c).w1)) :=
      eisRing.congrMul hd1 (eisConj_congr hd1)
    have c2 : eisRing.eq
        (eisMul (dft eisCyclo3 (sig3 a b c) 2)
          (eisConj (dft eisCyclo3 (sig3 a b c) 2)))
        (eisMul (dft3 a b c).w2 (eisConj (dft3 a b c).w2)) :=
      eisRing.congrMul hd2 (eisConj_congr hd2)
    refine eisRing.trans (eisRing.congrAdd (eisRing.congrAdd c0 c1) c2) ?_
    exact eisRing.addAssoc
      (eisMul (dft3 a b c).w0 (eisConj (dft3 a b c).w0))
      (eisMul (dft3 a b c).w1 (eisConj (dft3 a b c).w1))
      (eisMul (dft3 a b c).w2 (eisConj (dft3 a b c).w2))
  have hcycSig : eisRing.eq (cycloEnergy eisCyclo3 (sig3 a b c))
      (eisSignalEnergy a b c) := by
    unfold cycloEnergy
    change eisRing.eq
      (sumN eisRing (fun t => eisRing.mul (sig3 a b c t)
        (eisConj (sig3 a b c t))) 3)
      (eisSignalEnergy a b c)
    refine eisRing.trans (sumN_three eisRing (fun t => eisRing.mul
      (sig3 a b c t) (eisConj (sig3 a b c t)))) ?_
    rw [hf0, hf1, hf2]
    exact eisRing.addAssoc
      (eisMul a (eisConj a))
      (eisMul b (eisConj b))
      (eisMul c (eisConj c))
  have hpar0 := IT1_cyclo_parseval eisCyclo3 (sig3 a b c) hper
  have hRHS : eisRing.eq
      (eisRing.mul (eisRing.ofInt (Int.ofNat 3))
        (cycloEnergy eisCyclo3 (sig3 a b c)))
      (eisScale qThree (eisSignalEnergy a b c)) := by
    have hstep : eisRing.eq
        (eisRing.mul (eisRing.ofInt (Int.ofNat 3))
          (cycloEnergy eisCyclo3 (sig3 a b c)))
        (eisRing.mul (eisRing.ofInt (Int.ofNat 3))
          (eisSignalEnergy a b c)) :=
      eisRing.congrMul (eisRing.refl (eisRing.ofInt (Int.ofNat 3))) hcycSig
    refine eisRing.trans hstep ?_
    exact eisMul_ofInt_scale qThree (eisSignalEnergy a b c)
  have hpar : eisEq (eisEnergy (dft3 a b c))
      (eisScale qThree (eisSignalEnergy a b c)) :=
    eisRing.trans (eisRing.trans (eisRing.symm hcycE) hpar0) hRHS
  exact ⟨hinv, hpar⟩

end IT1

end Qubiticks
