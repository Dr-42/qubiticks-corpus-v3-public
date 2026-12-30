import Qubiticks.Era2.Strata5_Atomic.AT5_HeliumScreeningAndCusp_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 5 (Atomic) - AT.5 - Helium screening and the `A.1` cusp:
PROOFS.

The universal share identities are certified by the RingKit reflection
`qRing_eq`; the concrete rational and integer witnesses close by kernel
decision.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace AT5

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments -/

private def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-! ## Section 1: the helium screening and virial identities -/

/-- The single Born-width square completion.  The two sides agree as
polynomials in `Z`, `z` and `c = 5/16`, because `5/8 = 2 (5/16)`. -/
private theorem E1p_sq_completion (Z z : RatV3) :
    qEq (E1p Z z)
      (qSub (qMul (qSub z (zStar Z)) (qSub z (zStar Z)))
            (qMul (zStar Z) (zStar Z))) := by
  have h1 : qEq (E1p Z z)
      (qAdd (qSub (qMul z z) (qMul (qMul qTwo Z) z))
        (qMul (qMul qTwo q5_16) z)) := by
    unfold E1p
    have hc : qEq q5_8 (qMul qTwo q5_16) := by decide
    exact qEq_congr_add (qEq_refl _) (qEq_congr_mul hc (qEq_refl z))
  have h2 : qEq
      (qAdd (qSub (qMul z z) (qMul (qMul qTwo Z) z))
        (qMul (qMul qTwo q5_16) z))
      (qSub (qMul (qSub z (zStar Z)) (qSub z (zStar Z)))
            (qMul (zStar Z) (zStar Z))) := by
    unfold zStar
    exact qRing_eq (qenv3 Z z q5_16)
      (RExpr.add
        (RExpr.sub (RExpr.mul (rV 1) (rV 1))
          (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 1)))
        (RExpr.mul (RExpr.mul (rC 2) (rV 2)) (rV 1)))
      (RExpr.sub
        (rSq (RExpr.sub (rV 1) (RExpr.sub (rV 0) (rV 2))))
        (rSq (RExpr.sub (rV 0) (rV 2))))
      rfl
  exact qEq_trans h1 h2

/-- The cleared split-shell Coulomb-exchange factorisation. -/
private theorem jk_factor (a b : RatV3) :
    qEq
      (qSub
        (qMul
          (qMul (qMul a b)
            (qAdd (qAdd (qMul a a) (qMul (qMul (qOfInt 3) a) b)) (qMul b b)))
          (qMul (qAdd a b) (qAdd a b)))
        (qMul (qOfInt 20)
          (qMul (qMul (qMul a a) a) (qMul (qMul b b) b))))
      (qMul
        (qMul (qMul a b) (qMul (qSub a b) (qSub a b)))
        (qAdd (qAdd (qMul a a) (qMul (qMul (qOfInt 7) a) b)) (qMul b b))) := by
  exact qRing_eq (qenv2 a b)
    (RExpr.sub
      (RExpr.mul
        (RExpr.mul (RExpr.mul (rV 0) (rV 1))
          (RExpr.add
            (RExpr.add (RExpr.mul (rV 0) (rV 0))
              (RExpr.mul (RExpr.mul (rC 3) (rV 0)) (rV 1)))
            (RExpr.mul (rV 1) (rV 1))))
        (RExpr.mul (RExpr.add (rV 0) (rV 1)) (RExpr.add (rV 0) (rV 1))))
      (RExpr.mul (rC 20)
        (RExpr.mul (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0))
          (RExpr.mul (RExpr.mul (rV 1) (rV 1)) (rV 1)))))
    (RExpr.mul
      (RExpr.mul (RExpr.mul (rV 0) (rV 1)) (rSq (RExpr.sub (rV 0) (rV 1))))
      (RExpr.add
        (RExpr.add (RExpr.mul (rV 0) (rV 0))
          (RExpr.mul (RExpr.mul (rC 7) (rV 0)) (rV 1)))
        (RExpr.mul (rV 1) (rV 1))))
    rfl

/-- The united-width limit of the Coulomb share. -/
private theorem united_j (a : RatV3) :
    qEq
      (qMul (qOfInt 8)
        (qMul (qMul a a)
          (qAdd (qAdd (qMul a a) (qMul (qOfInt 3) (qMul a a))) (qMul a a))))
      (qMul (qMul (qOfInt 5) a)
        (qMul (qAdd a a) (qMul (qAdd a a) (qAdd a a)))) := by
  exact qRing_eq (qenv1 a)
    (RExpr.mul (rC 8)
      (RExpr.mul (RExpr.mul (rV 0) (rV 0))
        (RExpr.add
          (RExpr.add (RExpr.mul (rV 0) (rV 0))
            (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0))))
          (RExpr.mul (rV 0) (rV 0)))))
    (RExpr.mul (RExpr.mul (rC 5) (rV 0))
      (RExpr.mul (RExpr.add (rV 0) (rV 0))
        (RExpr.mul (RExpr.add (rV 0) (rV 0)) (RExpr.add (rV 0) (rV 0)))))
    rfl

/-- The united-width limit of the exchange share. -/
private theorem united_k (a : RatV3) :
    qEq
      (qMul (qOfInt 8)
        (qMul (qOfInt 20)
          (qMul (qMul (qMul a a) a) (qMul (qMul a a) a))))
      (qMul (qMul (qOfInt 5) a)
        (qMul (qAdd a a)
          (qMul (qAdd a a) (qMul (qAdd a a) (qMul (qAdd a a) (qAdd a a)))))) := by
  exact qRing_eq (qenv1 a)
    (RExpr.mul (rC 8)
      (RExpr.mul (rC 20)
        (RExpr.mul
          (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0))
          (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0)))))
    (RExpr.mul (RExpr.mul (rC 5) (rV 0))
      (RExpr.mul (RExpr.add (rV 0) (rV 0))
        (RExpr.mul (RExpr.add (rV 0) (rV 0))
          (RExpr.mul (RExpr.add (rV 0) (rV 0))
            (RExpr.mul (RExpr.add (rV 0) (rV 0))
              (RExpr.add (rV 0) (rV 0)))))))
    rfl

/-- The universal cleared virial identity. -/
private theorem virial_identity (T V lam : RatV3) :
    qEq
      (qMul (qOfInt 4)
        (qMul T (qAdd (qMul (qMul lam lam) T) (qMul lam V))))
      (qSub
        (qMul (virialA T V lam) (virialA T V lam))
        (qMul V V)) := by
  unfold virialA
  exact qRing_eq (qenv3 T V lam)
    (RExpr.mul (rC 4)
      (RExpr.mul (rV 0)
        (RExpr.add
          (RExpr.mul (RExpr.mul (rV 2) (rV 2)) (rV 0))
          (RExpr.mul (rV 2) (rV 1)))))
    (RExpr.sub
      (rSq (RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 2)) (rC 2)) (rV 1)))
      (RExpr.mul (rV 1) (rV 1)))
    rfl

/-- At a stationary point `2 T lam + V = 0` the virial value is `-V^2`. -/
private theorem virial_value_of_stationary (T V lam : RatV3)
    (h : qEq (virialA T V lam) qZero) :
    qEq
      (qMul (qOfInt 4)
        (qMul T (qAdd (qMul (qMul lam lam) T) (qMul lam V))))
      (qNeg (qMul V V)) := by
  have hid := virial_identity T V lam
  have hsq : qEq (qMul (virialA T V lam) (virialA T V lam)) qZero :=
    qEq_trans (qEq_congr_mul h h) (qMul_zero qZero)
  have hR : qEq
      (qSub (qMul (virialA T V lam) (virialA T V lam)) (qMul V V))
      (qNeg (qMul V V)) := by
    have h1 : qEq
        (qAdd (qMul (virialA T V lam) (virialA T V lam))
          (qNeg (qMul V V)))
        (qAdd qZero (qNeg (qMul V V))) :=
      qEq_congr_add hsq (qEq_refl _)
    exact qEq_trans h1 (qZero_add (qNeg (qMul V V)))
  exact qEq_trans hid hR

/-- At a stationary point `2 T lam + V = 0` the half-virial `2 lam^2 T + lam V`
vanishes. -/
private theorem virial_half_of_stationary (T V lam : RatV3)
    (h : qEq (virialA T V lam) qZero) :
    qEq (qAdd (qMul (qOfInt 2) (qMul (qMul lam lam) T)) (qMul lam V)) qZero := by
  have hlam : qEq (qMul lam (virialA T V lam)) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl lam) h) (qMul_zero lam)
  have hid : qEq
      (qAdd (qMul (qOfInt 2) (qMul (qMul lam lam) T)) (qMul lam V))
      (qMul lam (virialA T V lam)) := by
    unfold virialA
    exact qRing_eq (qenv3 T V lam)
      (RExpr.add
        (RExpr.mul (rC 2) (RExpr.mul (RExpr.mul (rV 2) (rV 2)) (rV 0)))
        (RExpr.mul (rV 2) (rV 1)))
      (RExpr.mul (rV 2)
        (RExpr.add (RExpr.mul (RExpr.mul (rV 0) (rV 2)) (rC 2)) (rV 1)))
      rfl
  exact qEq_trans hid hlam

/-- **`T.AT.5.1`** the helium screening, split-shell and cleared virial
theorem. -/
theorem AT5_helium_screening_split_shell_and_virial :
    AT5_helium_screening_split_shell_and_virial_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z z
    exact E1p_sq_completion Z z
  · intro a b
    exact jk_factor a b
  · intro a
    exact united_j a
  · intro a
    exact united_k a
  · intro T V lam
    exact virial_identity T V lam
  · intro T V lam h
    exact virial_value_of_stationary T V lam h
  · intro T V lam h
    exact virial_half_of_stationary T V lam h
  · decide

/-! ## Section 2: the three-by-three cusp Rayleigh witness -/

/-- **`T.AT.5.2`** the exact `x16`-cleared three-by-three cusp Rayleigh
witness, its Sylvester minors, quadratic-form values, strict energy and
ionization chains, and the virial optimum.  Every conjunct is a closed
integer or rational comparison, so the kernel decides it. -/
theorem AT5_helium_3x3_cusp_rayleigh_witness :
    AT5_helium_3x3_cusp_rayleigh_witness_stmt := by
  unfold AT5_helium_3x3_cusp_rayleigh_witness_stmt
  decide

/-! ## Section 3: the coincidence ratio and the Breit contact -/

/-- **`T.AT.5.3`** the two-observer coincidence ratio, its strict suppression
bracket, and the singlet and triplet Breit contact shares.  Every conjunct is
closed, so the kernel decides it. -/
theorem AT5_two_observer_coincidence_and_breit_contact :
    AT5_two_observer_coincidence_and_breit_contact_stmt := by
  unfold AT5_two_observer_coincidence_and_breit_contact_stmt
  decide
