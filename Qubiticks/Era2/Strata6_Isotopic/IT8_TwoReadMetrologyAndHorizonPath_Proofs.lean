import Qubiticks.Era2.Strata6_Isotopic.IT8_TwoReadMetrologyAndHorizonPath_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 6 (Isotopic) - IT.8 - two-read metrology and the horizon path:
PROOFS.

The finite geometric closures, the AR-Dirac gamma-capture identities and the
reduced-mass shifts are certified by the RingKit reflection `qRing_eq`; the
order bounds of the Diophantine bracket are carried by the share-order
multiplication step; every concrete extinction, eigenvalue, weak-charge and
pair count closes by kernel decision.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT8

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else e

private def qenv6 (a b c d e f : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else if i = 4 then e else f

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-- The `k`-th power of the variable `0` as a ring expression. -/
private def rPowR : Nat → RExpr
  | 0 => rC 1
  | 1 => rV 0
  | k + 2 => RExpr.mul (rV 0) (rPowR (k + 1))

/-- The five-tick geometric sum as a ring expression. -/
private def rGeom5 : RExpr :=
  RExpr.add
    (RExpr.add
      (RExpr.add (RExpr.add (rC 1) (rV 0)) (rPowR 2))
      (rPowR 3))
    (rPowR 4)

/-- The share equality `a = b` is the zero equality of the difference. -/
private theorem qEq_iff_qSub_zero (a b : RatV3) :
    qEq a b ↔ qEq (qSub a b) qZero := by
  constructor
  · intro h
    exact qEq_trans (qEq_congr_sub h (qEq_refl b)) (qSub_self b)
  · intro h
    have h1 : qEq (qAdd (qSub a b) b) (qAdd qZero b) :=
      qEq_congr_add h (qEq_refl b)
    have h2 : qEq (qAdd (qSub a b) b) a := qAdd_sub_cancel a b
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

/-- Multiplication of a share inequality by a positive integer share. -/
private theorem qLt_qMul_qOfInt (q : Int) (hq : 0 < q) (a b : RatV3)
    (h : qLt a b) : qLt (qMul (qOfInt q) a) (qMul (qOfInt q) b) := by
  have h' : a.num * (b.den : Int) < b.num * (a.den : Int) := h
  have hm := Int.mul_lt_mul_of_pos_left h' hq
  have hm2 : (q * a.num) * (b.den : Int) < (q * b.num) * (a.den : Int) := by
    calc (q * a.num) * (b.den : Int) = q * (a.num * (b.den : Int)) := by
          rw [Int.mul_assoc]
      _ < q * (b.num * (a.den : Int)) := hm
      _ = (q * b.num) * (a.den : Int) := by rw [Int.mul_assoc]
  unfold qLt qMul qOfInt
  simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_one, Int.mul_one]
  exact hm2

/-! ## Section 1: the finite horizon path and the K_A alpha valve -/

/-- The five-tick geometric closure `(1 - r) geom5(r) = 1 - r^5`. -/
private theorem geom5_closure (r : RatV3) :
    qEq (qMul (qSub qOne r) (geom5 r))
      (qSub qOne (qMul r (qMul r (qMul r (qMul r r))))) := by
  unfold geom5
  exact qRing_eq (qenv1 r)
    (RExpr.mul (RExpr.sub (rC 1) (rV 0)) rGeom5)
    (RExpr.sub (rC 1) (rPowR 5))
    rfl

/-- The six-tick geometric closure `(1 - r) geom6(r) = 1 - r^6`. -/
private theorem geom6_closure (r : RatV3) :
    qEq (qMul (qSub qOne r) (geom6 r))
      (qSub qOne (qMul r (qMul r (qMul r (qMul r (qMul r r)))))) := by
  unfold geom6
  exact qRing_eq (qenv1 r)
    (RExpr.mul (RExpr.sub (rC 1) (rV 0)) (RExpr.add rGeom5 (rPowR 5)))
    (RExpr.sub (rC 1) (rPowR 6))
    rfl

/-- The cleared alpha-valve Markov link `4 evKA(A) = 4 - A`.  The quarter is
carried as the variable `c`; the reflection proves
`4 (1 - c A) = 4 - (4 c) A`, and `4 c = 1` at `c = 1/4`. -/
private theorem evKA_link (A : RatV3) :
    qEq (qMul (qOfInt 4) (evKA A)) (qSub (qOfInt 4) A) := by
  unfold evKA
  have h1 : qEq (qMul (qOfInt 4) (qSub qOne (qMul q1_4 A)))
      (qSub (qMul (qOfInt 4) qOne) (qMul (qOfInt 4) (qMul q1_4 A))) := by
    exact qRing_eq (qenv2 A q1_4)
      (RExpr.mul (rC 4) (RExpr.sub (rC 1) (RExpr.mul (rV 1) (rV 0))))
      (RExpr.sub (RExpr.mul (rC 4) (rC 1))
        (RExpr.mul (rC 4) (RExpr.mul (rV 1) (rV 0))))
      rfl
  have h2 : qEq
      (qSub (qMul (qOfInt 4) qOne) (qMul (qOfInt 4) (qMul q1_4 A)))
      (qSub (qOfInt 4) (qMul (qMul (qOfInt 4) q1_4) A)) := by
    exact qRing_eq (qenv2 A q1_4)
      (RExpr.sub (RExpr.mul (rC 4) (rC 1))
        (RExpr.mul (rC 4) (RExpr.mul (rV 1) (rV 0))))
      (RExpr.sub (rC 4) (RExpr.mul (RExpr.mul (rC 4) (rV 1)) (rV 0)))
      rfl
  have hc : qEq (qMul (qOfInt 4) q1_4) qOne := by decide
  have h3a : qEq (qMul (qMul (qOfInt 4) q1_4) A) (qMul qOne A) :=
    qEq_congr_mul hc (qEq_refl A)
  have h3b : qEq (qMul qOne A) A :=
    qEq_trans (qMul_comm qOne A) (qMul_one A)
  have h3 : qEq (qMul (qMul (qOfInt 4) q1_4) A) A :=
    qEq_trans h3a h3b
  have h4 : qEq (qSub (qOfInt 4) (qMul (qMul (qOfInt 4) q1_4) A))
      (qSub (qOfInt 4) A) :=
    qEq_congr_sub (qEq_refl (qOfInt 4)) h3
  exact qEq_trans h1 (qEq_trans h2 h4)

/-- **`T.IT.8.1`** the finite horizon path, the ultraviolet extinction and
the `K_A` dead-beat alpha valve. -/
theorem IT8_finite_horizon_path_and_deadbeat_alpha :
    IT8_finite_horizon_path_and_deadbeat_alpha_stmt := by
  unfold IT8_finite_horizon_path_and_deadbeat_alpha_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact geom5_closure r
  · intro r
    exact geom6_closure r
  · intro A
    exact evKA_link A
  · decide

/-! ## Section 2: the two-read nuclear metrology -/

/-- The AR-Dirac gamma-capture shell identity. -/
private theorem gam_shell (Mf Q Egam : RatV3) :
    qEq
      (qSub
        (qSub
          (qMul (qSub (qAdd Mf Q) Egam) (qSub (qAdd Mf Q) Egam))
          (qMul Egam Egam))
        (qMul Mf Mf))
      (qSub
        (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
        (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam)) := by
  exact qRing_eq (qenv3 Mf Q Egam)
    (RExpr.sub
      (RExpr.sub
        (rSq (RExpr.sub (RExpr.add (rV 0) (rV 1)) (rV 2)))
        (rSq (rV 2)))
      (rSq (rV 0)))
    (RExpr.sub
      (RExpr.mul (rV 1) (RExpr.add (RExpr.mul (rC 2) (rV 0)) (rV 1)))
      (RExpr.mul
        (RExpr.mul (rC 2) (RExpr.add (rV 0) (rV 1)))
        (rV 2)))
    rfl

/-- The exact gamma-recoil identity. -/
private theorem gam_recoil_id (Mf Q Egam : RatV3) :
    qEq
      (qMul (qMul (qOfInt 2) (qAdd Mf Q)) (qSub Q Egam))
      (qAdd (qMul Q Q)
        (qSub
          (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
          (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam))) := by
  exact qRing_eq (qenv3 Mf Q Egam)
    (RExpr.mul
      (RExpr.mul (rC 2) (RExpr.add (rV 0) (rV 1)))
      (RExpr.sub (rV 1) (rV 2)))
    (RExpr.add
      (rSq (rV 1))
      (RExpr.sub
        (RExpr.mul (rV 1) (RExpr.add (RExpr.mul (rC 2) (rV 0)) (rV 1)))
        (RExpr.mul
          (RExpr.mul (rC 2) (RExpr.add (rV 0) (rV 1)))
          (rV 2))))
    rfl

/-- The gamma-capture recoil equation implies the recoil value `Q^2`. -/
private theorem gam_recoil_imp (Mf Q Egam : RatV3) (h : gamRecEq Mf Q Egam) :
    qEq (qMul (qMul (qOfInt 2) (qAdd Mf Q)) (qSub Q Egam)) (qMul Q Q) := by
  have hid := gam_recoil_id Mf Q Egam
  have hAB : qEq
      (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
      (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam) := qEq_symm h
  have hX : qEq
      (qSub
        (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
        (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam)) qZero :=
    (qEq_iff_qSub_zero _ _).mp hAB
  have hplus : qEq
      (qAdd (qMul Q Q)
        (qSub
          (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
          (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam)))
      (qAdd (qMul Q Q) qZero) :=
    qEq_congr_add (qEq_refl (qMul Q Q)) hX
  have hzero : qEq (qAdd (qMul Q Q) qZero) (qMul Q Q) := qAdd_zero _
  exact qEq_trans hid (qEq_trans hplus hzero)

/-- The exact leptonic-shell reduced-mass isotope shift. -/
private theorem reduced_mass_shift (M1 M2 me nui nu1 nu2 : RatV3)
    (h1 : optReadEq M1 me nui nu1) (h2 : optReadEq M2 me nui nu2) :
    qEq
      (qMul (qMul (qAdd M1 me) (qAdd M2 me)) (qSub nu2 nu1))
      (qMul (qMul nui me) (qSub M2 M1)) := by
  have hA : qEq
      (qMul (qMul (qAdd M1 me) (qAdd M2 me)) (qSub nu2 nu1))
      (qSub
        (qMul (qAdd M1 me) (qMul (qAdd M2 me) nu2))
        (qMul (qAdd M2 me) (qMul (qAdd M1 me) nu1))) := by
    exact qRing_eq (qenv5 M1 M2 me nu1 nu2)
      (RExpr.mul
        (RExpr.mul (RExpr.add (rV 0) (rV 2)) (RExpr.add (rV 1) (rV 2)))
        (RExpr.sub (rV 4) (rV 3)))
      (RExpr.sub
        (RExpr.mul (RExpr.add (rV 0) (rV 2))
          (RExpr.mul (RExpr.add (rV 1) (rV 2)) (rV 4)))
        (RExpr.mul (RExpr.add (rV 1) (rV 2))
          (RExpr.mul (RExpr.add (rV 0) (rV 2)) (rV 3))))
      rfl
  have hb1 : qEq
      (qMul (qAdd M1 me) (qMul (qAdd M2 me) nu2))
      (qMul (qAdd M1 me) (qMul nui M2)) :=
    qEq_congr_mul (qEq_refl (qAdd M1 me)) h2
  have hb2 : qEq
      (qMul (qAdd M2 me) (qMul (qAdd M1 me) nu1))
      (qMul (qAdd M2 me) (qMul nui M1)) :=
    qEq_congr_mul (qEq_refl (qAdd M2 me)) h1
  have hB : qEq
      (qSub
        (qMul (qAdd M1 me) (qMul (qAdd M2 me) nu2))
        (qMul (qAdd M2 me) (qMul (qAdd M1 me) nu1)))
      (qSub
        (qMul (qAdd M1 me) (qMul nui M2))
        (qMul (qAdd M2 me) (qMul nui M1))) :=
    qEq_congr_sub hb1 hb2
  have hC : qEq
      (qSub
        (qMul (qAdd M1 me) (qMul nui M2))
        (qMul (qAdd M2 me) (qMul nui M1)))
      (qMul (qMul nui me) (qSub M2 M1)) := by
    exact qRing_eq (qenv4 M1 M2 me nui)
      (RExpr.sub
        (RExpr.mul (RExpr.add (rV 0) (rV 2)) (RExpr.mul (rV 3) (rV 1)))
        (RExpr.mul (RExpr.add (rV 1) (rV 2)) (RExpr.mul (rV 3) (rV 0))))
      (RExpr.mul (RExpr.mul (rV 3) (rV 2)) (RExpr.sub (rV 1) (rV 0)))
      rfl
  exact qEq_trans hA (qEq_trans hB hC)

/-- The optical binding imprint of the reduced-mass shift. -/
private theorem optical_binding (M0 B me nui nu1 nu2 : RatV3)
    (h1 : optReadEq M0 me nui nu1)
    (h2 : optReadEq (qSub M0 B) me nui nu2) :
    qEq
      (qMul (qMul (qAdd M0 me) (qAdd (qSub M0 B) me)) (qSub nu2 nu1))
      (qNeg (qMul (qMul nui me) B)) := by
  have hc := reduced_mass_shift M0 (qSub M0 B) me nui nu1 nu2 h1 h2
  have hR : qEq
      (qMul (qMul nui me) (qSub (qSub M0 B) M0))
      (qNeg (qMul (qMul nui me) B)) := by
    exact qRing_eq (qenv4 M0 B me nui)
      (RExpr.mul (RExpr.mul (rV 3) (rV 2))
        (RExpr.sub (RExpr.sub (rV 0) (rV 1)) (rV 0)))
      (RExpr.neg (RExpr.mul (RExpr.mul (rV 3) (rV 2)) (rV 1)))
      rfl
  exact qEq_trans hc hR

/-- The weak-neutral-current nuclear charge is `-N`. -/
private theorem qWeak_eq (Z N : RatV3) : qEq (qWeak Z N) (qNeg N) := by
  unfold qWeak
  have h1 : qEq
      (qMul (qOfInt 2) (qAdd (qMul Z qZero) (qMul N (qNeg qHalf))))
      (qMul (qOfInt 2) (qMul N (qNeg qHalf))) := by
    have hz : qEq (qMul Z qZero) qZero := qMul_zero Z
    have h0 : qEq (qAdd (qMul Z qZero) (qMul N (qNeg qHalf)))
        (qMul N (qNeg qHalf)) :=
      qEq_trans (qEq_congr_add hz (qEq_refl _)) (qZero_add _)
    exact qEq_congr_mul (qEq_refl (qOfInt 2)) h0
  have h2 : qEq
      (qMul (qOfInt 2) (qMul N (qNeg qHalf)))
      (qMul (qMul (qOfInt 2) (qNeg qHalf)) N) := by
    exact qRing_eq (qenv2 N (qNeg qHalf))
      (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 1)))
      (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 0))
      rfl
  have h3 : qEq (qMul (qMul (qOfInt 2) (qNeg qHalf)) N)
      (qMul (qNeg qOne) N) := by
    have hc : qEq (qMul (qOfInt 2) (qNeg qHalf)) (qNeg qOne) := by decide
    exact qEq_congr_mul hc (qEq_refl N)
  have h4 : qEq (qMul (qNeg qOne) N) (qNeg N) := by
    exact qRing_eq (qenv1 N)
      (RExpr.mul (RExpr.neg (rC 1)) (rV 0))
      (RExpr.neg (rV 0))
      rfl
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))

/-- **`T.IT.8.2`** the two-read nuclear metrology: gamma recoil, the
reduced-mass isotope shift, the optical binding imprint, and the
weak-neutral-current charge. -/
theorem IT8_two_read_nuclear_metrology :
    IT8_two_read_nuclear_metrology_stmt := by
  unfold IT8_two_read_nuclear_metrology_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Mf Q Egam
    exact gam_shell Mf Q Egam
  · intro Mf Q Egam
    exact gam_recoil_id Mf Q Egam
  · intro Mf Q Egam h
    exact gam_recoil_imp Mf Q Egam h
  · intro M1 M2 me nui nu1 nu2 h1 h2
    exact reduced_mass_shift M1 M2 me nui nu1 nu2 h1 h2
  · intro M0 B me nui nu1 nu2 h1 h2
    exact optical_binding M0 B me nui nu1 nu2 h1 h2
  · intro Z N
    exact qWeak_eq Z N
  · decide

/-! ## Section 3: the Diophantine bracket and the p <-> n partition -/

/-- The colour-blind `p <-> n` edge partition. -/
private theorem pn_partition (Z N : RatV3) :
    qEq
      (qAdd (qAdd (qMul Z (qSub Z qOne)) (qMul N (qSub N qOne)))
        (qMul (qOfInt 2) (nPn Z N)))
      (qMul (qAdd Z N) (qSub (qAdd Z N) qOne)) := by
  exact qRing_eq (qenv2 Z N)
    (RExpr.add
      (RExpr.add
        (RExpr.mul (rV 0) (RExpr.sub (rV 0) (rC 1)))
        (RExpr.mul (rV 1) (RExpr.sub (rV 1) (rC 1))))
      (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 1))))
    (RExpr.mul
      (RExpr.add (rV 0) (rV 1))
      (RExpr.sub (RExpr.add (rV 0) (rV 1)) (rC 1)))
    rfl

/-- **`T.IT.8.3`** the Diophantine uncertainty bounds across the six cycles
and the colour-blind `p <-> n` edge partition. -/
theorem IT8_hact_incommensurability_and_weak_pn_partition :
    IT8_hact_incommensurability_and_weak_pn_partition_stmt := by
  unfold IT8_hact_incommensurability_and_weak_pn_partition_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro x hl hu
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · exact qLt_trans q1_10 q17_100 x (by decide) hl
    · exact qLt_trans x q18_100 q9_10 hu (by decide)
    · exact qLt_trans q1_10 (qMul (qOfInt 2) q17_100)
        (qMul (qOfInt 2) x) (by decide)
        (qLt_qMul_qOfInt 2 (by decide) q17_100 x hl)
    · exact qLt_trans (qMul (qOfInt 2) x) (qMul (qOfInt 2) q18_100) q9_10
        (qLt_qMul_qOfInt 2 (by decide) x q18_100 hu) (by decide)
    · exact qLt_trans q1_10 (qMul (qOfInt 3) q17_100)
        (qMul (qOfInt 3) x) (by decide)
        (qLt_qMul_qOfInt 3 (by decide) q17_100 x hl)
    · exact qLt_trans (qMul (qOfInt 3) x) (qMul (qOfInt 3) q18_100) q9_10
        (qLt_qMul_qOfInt 3 (by decide) x q18_100 hu) (by decide)
    · exact qLt_trans q1_10 (qMul (qOfInt 4) q17_100)
        (qMul (qOfInt 4) x) (by decide)
        (qLt_qMul_qOfInt 4 (by decide) q17_100 x hl)
    · exact qLt_trans (qMul (qOfInt 4) x) (qMul (qOfInt 4) q18_100) q9_10
        (qLt_qMul_qOfInt 4 (by decide) x q18_100 hu) (by decide)
    · exact qLt_trans q1_10 (qMul (qOfInt 5) q17_100)
        (qMul (qOfInt 5) x) (by decide)
        (qLt_qMul_qOfInt 5 (by decide) q17_100 x hl)
    · exact qLt_congr_left (by decide : qEq (qMul (qOfInt 5) q18_100) q9_10)
        (qLt_qMul_qOfInt 5 (by decide) x q18_100 hu)
    · exact qLt_congr_right
        (by decide : qEq (qMul (qOfInt 6) q17_100) q102_100)
        (qLt_qMul_qOfInt 6 (by decide) q17_100 x hl)
    · exact qLt_congr_left
        (by decide : qEq (qMul (qOfInt 6) q18_100) q108_100)
        (qLt_qMul_qOfInt 6 (by decide) x q18_100 hu)
    · have h6l : qLt q102_100 (qMul (qOfInt 6) x) :=
        qLt_congr_right
          (by decide : qEq (qMul (qOfInt 6) q17_100) q102_100)
          (qLt_qMul_qOfInt 6 (by decide) q17_100 x hl)
      have hsub := qAdd_qLt q102_100 (qMul (qOfInt 6) x) (qNeg qOne) h6l
      exact qLt_congr_right
        (by decide : qEq (qSub q102_100 qOne) q1_50) hsub
    · have h6u : qLt (qMul (qOfInt 6) x) q108_100 :=
        qLt_congr_left
          (by decide : qEq (qMul (qOfInt 6) q18_100) q108_100)
          (qLt_qMul_qOfInt 6 (by decide) x q18_100 hu)
      have hsub := qAdd_qLt (qMul (qOfInt 6) x) q108_100 (qNeg qOne) h6u
      exact qLt_congr_left
        (by decide : qEq (qSub q108_100 qOne) q2_25) hsub
  · intro Z N
    exact pn_partition Z N
  · decide
