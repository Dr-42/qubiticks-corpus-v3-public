import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.0 — COLOUR PROOFS.

The nine-term split of the Hermitian three-by-three algebra: the entries of the
nine-term rational combination, the cancellation coordinates that reconstruct a
Hermitian matrix from its diagonal, and the separation of the coefficients.

The section order is the one the tier needs: the zero ladder and the four reduced
entries, then the nine entries, then the cancellation kit, then the coordinates
with the three diagonal identities, then the split and its independence.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO0

open Qubiticks.QB0

/-! ## The zero ladder -/

theorem u3_zl (x : GaussianRat) : gEq (gAdd gZero x) x := bt3_gAdd_zero_l x

theorem u3_z0 (x : GaussianRat) : gEq (gAdd x gZero) x := bt3_gAdd_zero_r x

theorem u3_zz (x : GaussianRat) : gEq (gAdd gZero (gAdd gZero x)) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero x)) (u3_zl x)

theorem u3_z1 (x : GaussianRat) : gEq (gAdd gZero (gAdd x gZero)) x :=
  bt3_gEq_trans (u3_zl (gAdd x gZero)) (u3_z0 x)

theorem u3_z2 (x : GaussianRat) : gEq (gAdd gZero (gAdd gZero (gAdd x gZero))) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero (gAdd x gZero))) (u3_z1 x)

theorem u3_z3 (x : GaussianRat) :
    gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd x gZero)))) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero (gAdd gZero (gAdd x gZero)))) (u3_z2 x)

theorem u3_z4 (x : GaussianRat) :
    gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero (gAdd x gZero))))) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero (gAdd gZero (gAdd gZero (gAdd x gZero))))) (u3_z3 x)

theorem u3_z5 (x : GaussianRat) :
    gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero (gAdd x gZero)))))) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero (gAdd x gZero))))))
    (u3_z4 x)

theorem u3_z6 (x : GaussianRat) :
    gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero
      (gAdd gZero (gAdd gZero (gAdd x gZero))))))) x :=
  bt3_gEq_trans (u3_zl (gAdd gZero (gAdd gZero (gAdd gZero
    (gAdd gZero (gAdd gZero (gAdd x gZero))))))) (u3_z5 x)

/-! ## The four reduced entries -/

theorem u3_rat_one (x : RatV3) : gEq (gMul (gOfRat x) gOne) (gOfRat x) :=
  bt3_gMul_one_r (gOfRat x)

theorem u3_rat_zero (x : RatV3) : gEq (gMul (gOfRat x) gZero) gZero :=
  bt3_gMul_zero_r (gOfRat x)

theorem u3_rat_negI (x : RatV3) : gEq (gMul (gOfRat x) (gNeg gI)) (qZero, qNeg x) := by
  have h1 : qEq (qSub (qMul x (qNeg qZero)) (qMul qZero (qNeg qOne))) qZero :=
    qEq_trans (qEq_congr_sub (bo0_qMul_negZero_r x) (bo0_qZero_mul_left (qNeg qOne)))
      (qSub_self qZero)
  have h2 : qEq (qAdd (qMul x (qNeg qOne)) (qMul qZero (qNeg qZero))) (qNeg x) :=
    qEq_trans (qEq_congr_add
      (qEq_trans (qb0_qMul_neg_r x qOne) (qEq_congr_neg (qMul_one x)))
      (bo0_qZero_mul_left (qNeg qZero))) (qAdd_zero (qNeg x))
  exact ⟨h1, h2⟩

theorem u3_rat_I (x : RatV3) : gEq (gMul (gOfRat x) gI) (qZero, x) := by
  have h1 : qEq (qSub (qMul x qZero) (qMul qZero qOne)) qZero :=
    qEq_trans (qEq_congr_sub (qMul_zero x) (bo0_qZero_mul_left qOne)) (qSub_self qZero)
  have h2 : qEq (qAdd (qMul x qOne) (qMul qZero qZero)) x :=
    qEq_trans (qEq_congr_add (qMul_one x) (qMul_zero qZero)) (qAdd_zero x)
  exact ⟨h1, h2⟩

theorem u3_rat_negone (x : RatV3) : gEq (gMul (gOfRat x) (gNeg gOne)) (qNeg x, qZero) := by
  have h1 : qEq (qSub (qMul x (qNeg qOne)) (qMul qZero (qNeg qZero))) (qNeg x) :=
    qEq_trans (qEq_congr_sub
      (qEq_trans (qb0_qMul_neg_r x qOne) (qEq_congr_neg (qMul_one x)))
      (bo0_qZero_mul_left (qNeg qZero))) (bo0_qSub_zero (qNeg x))
  have h2 : qEq (qAdd (qMul x (qNeg qZero)) (qMul qZero (qNeg qOne))) qZero :=
    qEq_trans (qEq_congr_add (bo0_qMul_negZero_r x) (bo0_qZero_mul_left (qNeg qOne)))
      (qAdd_zero qZero)
  exact ⟨h1, h2⟩

theorem u3_rat_negtwo (x : RatV3) :
    gEq (gMul (gOfRat x) (gNeg (gOfRat qTwo))) (qNeg (qMul qTwo x), qZero) := by
  have h1 : qEq (qSub (qMul x (qNeg qTwo)) (qMul qZero (qNeg qZero))) (qNeg (qMul qTwo x)) :=
    qEq_trans (qEq_congr_sub
      (qEq_trans (qb0_qMul_neg_r x qTwo) (qEq_congr_neg (qMul_comm x qTwo)))
      (bo0_qZero_mul_left (qNeg qZero))) (bo0_qSub_zero _)
  have h2 : qEq (qAdd (qMul x (qNeg qZero)) (qMul qZero (qNeg qTwo))) qZero :=
    qEq_trans (qEq_congr_add (bo0_qMul_negZero_r x) (bo0_qZero_mul_left (qNeg qTwo)))
      (qAdd_zero qZero)
  exact ⟨h1, h2⟩

/-! ## The entries -/
/-- The (0,0) entry of the nine-term combination. -/
theorem u3Comb_00 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 0 0) (qAdd c0 (qAdd (c 2) (c 7)), qZero) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_one c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_one (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_one (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z4 (gOfRat (c 7))))))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_zz (gAdd (gOfRat (c 2)) (gOfRat (c 7))))) (⟨qEq_refl _, bo0_zz⟩)))

/-- The (1,1) entry of the nine-term combination. -/
theorem u3Comb_11 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 1 1) (qAdd c0 (qAdd (qNeg (c 2)) (c 7)), qZero) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_one c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_negone (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_one (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z4 (gOfRat (c 7))))))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_zz (gAdd (qNeg (c 2), qZero) (gOfRat (c 7))))) (⟨qEq_refl _, bo0_zz⟩)))

/-- The (2,2) entry of the nine-term combination. -/
theorem u3Comb_22 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 2 2) (qSub c0 (qMul qTwo (c 7)), qZero) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_one c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_negtwo (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z6 (qNeg (qMul qTwo (c 7)), qZero)))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_zl (qNeg (qMul qTwo (c 7)), qZero))) (⟨qEq_refl _, bo0_zadd1 qZero⟩)))

/-- The (0,1) entry of the nine-term combination. -/
theorem u3Comb_01 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 0 1) (c 0, qNeg (c 1)) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_one (c 0)) (bt3_gAdd_congr (u3_rat_negI (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z5 gZero))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 0), bo0_zadd1 (qNeg (c 1))⟩))))

/-- The (1,0) entry of the nine-term combination. -/
theorem u3Comb_10 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 1 0) (c 0, c 1) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_one (c 0)) (bt3_gAdd_congr (u3_rat_I (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z5 gZero))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 0), bo0_zadd1 (c 1)⟩))))

/-- The (0,2) entry of the nine-term combination. -/
theorem u3Comb_02 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 0 2) (c 3, qNeg (c 4)) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_one (c 3)) (bt3_gAdd_congr (u3_rat_negI (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z2 gZero)))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 3), bo0_zadd1 (qNeg (c 4))⟩)))))))

/-- The (2,0) entry of the nine-term combination. -/
theorem u3Comb_20 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 2 0) (c 3, c 4) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_one (c 3)) (bt3_gAdd_congr (u3_rat_I (c 4)) (bt3_gAdd_congr (u3_rat_zero (c 5)) (bt3_gAdd_congr (u3_rat_zero (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z2 gZero)))) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 3), bo0_zadd1 (c 4)⟩)))))))

/-- The (1,2) entry of the nine-term combination. -/
theorem u3Comb_12 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 1 2) (c 5, qNeg (c 6)) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_one (c 5)) (bt3_gAdd_congr (u3_rat_negI (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 5), bo0_zadd1 (qNeg (c 6))⟩))))))))

/-- The (2,1) entry of the nine-term combination. -/
theorem u3Comb_21 (c0 : RatV3) (c : Fin 8 -> RatV3) :
    gEq (u3Comb c0 c 2 1) (c 5, c 6) :=
  bt3_gEq_trans (bt3_gAdd_congr (u3_rat_zero c0) (bt3_gAdd_congr (u3_rat_zero (c 0)) (bt3_gAdd_congr (u3_rat_zero (c 1)) (bt3_gAdd_congr (u3_rat_zero (c 2)) (bt3_gAdd_congr (u3_rat_zero (c 3)) (bt3_gAdd_congr (u3_rat_zero (c 4)) (bt3_gAdd_congr (u3_rat_one (c 5)) (bt3_gAdd_congr (u3_rat_I (c 6)) (bt3_gAdd_congr (u3_rat_zero (c 7)) (bt3_gEq_refl gZero)))))))))) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (u3_zl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (u3_z0 _)) (⟨qAdd_zero (c 5), bo0_zadd1 (c 6)⟩))))))))
/-! ## Numeric decisions -/

theorem u3_two_half : qEq (qMul qTwo qHalf) qOne := by decide

theorem u3_three_third : qEq (qMul qThree qThird) qOne := by decide

theorem u3_two_plus_one : qEq (qAdd qTwo qOne) qThree := by decide

theorem u3_one_plus_one : qEq (qAdd qOne qOne) qTwo := by decide

/-! ## The cancellation kit -/

theorem u3_cancel_l (a b : RatV3) : qEq (qAdd (qAdd a b) (qNeg a)) b :=
  qEq_trans (qAdd_comm (qAdd a b) (qNeg a))
    (qEq_trans (qEq_symm (qAdd_assoc (qNeg a) a b))
      (qEq_trans (qEq_congr_add (bo0_neg_add_self a) (qEq_refl b)) (bo0_zadd1 b)))

theorem u3_cancel_r (a b : RatV3) : qEq (qAdd (qAdd a b) (qNeg b)) a :=
  qEq_trans (qEq_congr_add (qAdd_comm a b) (qEq_refl (qNeg b))) (u3_cancel_l b a)

theorem u3_double (a : RatV3) : qEq (qAdd a a) (qMul qTwo a) :=
  qEq_trans (qEq_congr_add (qEq_symm (bo0_qMul_one_l a)) (qEq_symm (bo0_qMul_one_l a)))
    (qEq_trans (qEq_symm (bo0_rdistrib qOne qOne a))
      (qEq_congr_mul u3_one_plus_one (qEq_refl a)))

theorem u3_two_add (a : RatV3) : qEq (qAdd (qMul qTwo a) a) (qMul qThree a) :=
  qEq_trans (qEq_congr_add (qEq_refl (qMul qTwo a)) (qEq_symm (bo0_qMul_one_l a)))
    (qEq_trans (qEq_symm (bo0_rdistrib qTwo qOne a))
      (qEq_congr_mul u3_two_plus_one (qEq_refl a)))

theorem u3_two_neg (a : RatV3) : qEq (qAdd (qNeg a) (qNeg a)) (qNeg (qMul qTwo a)) :=
  qEq_trans (qEq_symm (qNeg_add a a)) (qEq_congr_neg (u3_double a))

theorem u3_two_mul_half (d : RatV3) : qEq (qMul qTwo (qMul qHalf d)) d :=
  qEq_trans (qEq_symm (qMul_assoc qTwo qHalf d))
    (qEq_trans (qEq_congr_mul u3_two_half (qEq_refl d)) (bo0_qMul_one_l d))

theorem u3_three_mul_third (d : RatV3) : qEq (qMul qThree (qMul qThird d)) d :=
  qEq_trans (qEq_symm (qMul_assoc qThree qThird d))
    (qEq_trans (qEq_congr_mul u3_three_third (qEq_refl d)) (bo0_qMul_one_l d))

theorem u3_dsum (p q r : RatV3) : qEq (qAdd (qSub (qSub p q) r) (qAdd q r)) p :=
  qEq_trans (bo0_qAdd_swap4 (qSub p q) (qNeg r) q r)
    (qEq_trans (qEq_congr_add (qAdd_sub_cancel p q) (bo0_neg_add_self r)) (qAdd_zero p))

theorem u3_ddiff (p q r : RatV3) :
    qEq (qAdd (qSub (qSub p q) r) (qAdd q (qNeg r))) (qSub p (qMul qTwo r)) :=
  qEq_trans (bo0_qAdd_swap4 (qSub p q) (qNeg r) q (qNeg r))
    (qEq_congr_add (qAdd_sub_cancel p q) (u3_two_neg r))

theorem u3_sub_sub (p q : RatV3) : qEq (qSub p (qSub p q)) q :=
  qEq_trans (qEq_congr_add (qEq_refl p) (qNeg_add p (qNeg q)))
    (qEq_trans (qEq_congr_add (qEq_refl p)
        (qEq_congr_add (qEq_refl (qNeg p)) (qNeg_neg q)))
      (qEq_trans (qEq_symm (qAdd_assoc p (qNeg p) q))
        (qEq_trans (qEq_congr_add (qAdd_neg p) (qEq_refl q)) (bo0_zadd1 q))))

theorem u3_two_zero {x : RatV3} (h : qEq (qMul qTwo x) qZero) : qEq x qZero := by
  refine (qEq_zero_iff x).mpr ?_
  have h2 : 2 * x.num = 0 := (qEq_zero_iff (qMul qTwo x)).mp h
  omega

theorem u3_self_neg_zero {a : RatV3} (h : qEq a (qNeg a)) : qEq a qZero :=
  u3_two_zero
    (qEq_trans (qEq_symm (u3_double a))
      (qEq_trans (qEq_congr_add (qEq_refl a) h) (qAdd_neg a)))

theorem u3_three_zero {a : RatV3} (h : qEq (qMul qThree a) qZero) : qEq a qZero := by
  refine (qEq_zero_iff a).mpr ?_
  have h2 : 3 * a.num = 0 := (qEq_zero_iff (qMul qThree a)).mp h
  omega

theorem u3_neg_zero {a : RatV3} (h : qEq (qNeg a) qZero) : qEq a qZero := by
  refine (qEq_zero_iff a).mpr ?_
  have h2 : -a.num = 0 := (qEq_zero_iff (qNeg a)).mp h
  omega

theorem u3_zero_of_add {x z : RatV3} (hx : qEq x qZero) (h : qEq (qAdd x z) qZero) :
    qEq z qZero :=
  qEq_trans (qEq_symm (qEq_trans (qAdd_comm x z) (qAdd_zero_of_qEq hx))) h

/-! ## The two diagonal differences -/

theorem u3_diag_diff (c0 x y : RatV3) :
    qEq (qAdd (qAdd c0 (qAdd x y)) (qNeg (qAdd c0 (qAdd (qNeg x) y))))
      (qMul qTwo x) := by
  have hn : qEq (qNeg (qAdd c0 (qAdd (qNeg x) y))) (qAdd (qNeg c0) (qAdd x (qNeg y))) :=
    qEq_trans (qNeg_add c0 (qAdd (qNeg x) y))
      (qEq_congr_add (qEq_refl (qNeg c0))
        (qEq_trans (qNeg_add (qNeg x) y)
          (qEq_congr_add (qNeg_neg x) (qEq_refl (qNeg y)))))
  have hx : qEq (qAdd (qAdd x y) (qAdd x (qNeg y))) (qMul qTwo x) :=
    qEq_trans (bo0_qAdd_swap4 x y x (qNeg y))
      (qEq_trans (qEq_congr_add (u3_double x) (qAdd_neg y)) (qAdd_zero (qMul qTwo x)))
  have hs : qEq (qAdd (qAdd c0 (qAdd x y)) (qAdd (qNeg c0) (qAdd x (qNeg y))))
      (qMul qTwo x) :=
    qEq_trans (bo0_qAdd_swap4 c0 (qAdd x y) (qNeg c0) (qAdd x (qNeg y)))
      (qEq_trans (qEq_congr_add (qAdd_neg c0) hx) (bo0_zadd1 (qMul qTwo x)))
  exact qEq_trans (qEq_congr_add (qEq_refl (qAdd c0 (qAdd x y))) hn) hs

theorem u3_diag_diff2 (c0 x y : RatV3) :
    qEq (qAdd (qAdd c0 (qAdd x y)) (qNeg (qSub c0 (qMul qTwo y))))
      (qAdd x (qMul qThree y)) := by
  have hn : qEq (qNeg (qSub c0 (qMul qTwo y))) (qAdd (qNeg c0) (qMul qTwo y)) :=
    qEq_trans (qNeg_add c0 (qNeg (qMul qTwo y)))
      (qEq_congr_add (qEq_refl (qNeg c0)) (qNeg_neg (qMul qTwo y)))
  have hy : qEq (qAdd y (qMul qTwo y)) (qMul qThree y) :=
    qEq_trans (qAdd_comm y (qMul qTwo y)) (u3_two_add y)
  have hx : qEq (qAdd (qAdd x y) (qMul qTwo y)) (qAdd x (qMul qThree y)) :=
    qEq_trans (qAdd_assoc x y (qMul qTwo y))
      (qEq_congr_add (qEq_refl x) hy)
  have hs : qEq (qAdd (qAdd c0 (qAdd x y)) (qAdd (qNeg c0) (qMul qTwo y)))
      (qAdd x (qMul qThree y)) :=
    qEq_trans (bo0_qAdd_swap4 c0 (qAdd x y) (qNeg c0) (qMul qTwo y))
      (qEq_trans (qEq_congr_add (qAdd_neg c0) hx) (bo0_zadd1 (qAdd x (qMul qThree y))))
  exact qEq_trans (qEq_congr_add (qEq_refl (qAdd c0 (qAdd x y))) hn) hs

/-! ## The coordinates -/

def u3c2 (X : Mat3) : RatV3 := qMul qHalf (qSub (X 0 0).1 (X 1 1).1)

def u3c7 (X : Mat3) : RatV3 :=
  qMul qThird (qSub (qSub (X 0 0).1 (X 2 2).1) (u3c2 X))

def u3c0 (X : Mat3) : RatV3 := qAdd (qMul qTwo (u3c7 X)) (X 2 2).1

def u3coef (X : Mat3) : Fin 8 -> RatV3 := fun a =>
  if a.val = 0 then (X 0 1).1
  else if a.val = 1 then (X 1 0).2
  else if a.val = 2 then u3c2 X
  else if a.val = 3 then (X 0 2).1
  else if a.val = 4 then (X 2 0).2
  else if a.val = 5 then (X 1 2).1
  else if a.val = 6 then (X 2 1).2
  else u3c7 X

theorem u3_diag22 (X : Mat3) :
    qEq (qSub (u3c0 X) (qMul qTwo (u3c7 X))) (X 2 2).1 :=
  u3_cancel_l (qMul qTwo (u3c7 X)) (X 2 2).1

theorem u3_diag00 (X : Mat3) :
    qEq (qAdd (u3c0 X) (qAdd (u3c2 X) (u3c7 X))) (X 0 0).1 := by
  show qEq (qAdd (qAdd (qMul qTwo (u3c7 X)) (X 2 2).1) (qAdd (u3c2 X) (u3c7 X)))
    (X 0 0).1
  refine qEq_trans (qEq_congr_add (qEq_refl _) (qAdd_comm (u3c2 X) (u3c7 X))) ?_
  refine qEq_trans (bo0_qAdd_swap4 (qMul qTwo (u3c7 X)) (X 2 2).1 (u3c7 X) (u3c2 X)) ?_
  refine qEq_trans (qEq_congr_add (u3_two_add (u3c7 X)) (qEq_refl _)) ?_
  refine qEq_trans (qEq_congr_add
    (u3_three_mul_third (qSub (qSub (X 0 0).1 (X 2 2).1) (u3c2 X))) (qEq_refl _)) ?_
  exact u3_dsum (X 0 0).1 (X 2 2).1 (u3c2 X)

theorem u3_diag11 (X : Mat3) :
    qEq (qAdd (u3c0 X) (qAdd (qNeg (u3c2 X)) (u3c7 X))) (X 1 1).1 := by
  show qEq (qAdd (qAdd (qMul qTwo (u3c7 X)) (X 2 2).1)
    (qAdd (qNeg (u3c2 X)) (u3c7 X))) (X 1 1).1
  refine qEq_trans (qEq_congr_add (qEq_refl _) (qAdd_comm (qNeg (u3c2 X)) (u3c7 X))) ?_
  refine qEq_trans (bo0_qAdd_swap4 (qMul qTwo (u3c7 X)) (X 2 2).1 (u3c7 X)
    (qNeg (u3c2 X))) ?_
  refine qEq_trans (qEq_congr_add (u3_two_add (u3c7 X)) (qEq_refl _)) ?_
  refine qEq_trans (qEq_congr_add
    (u3_three_mul_third (qSub (qSub (X 0 0).1 (X 2 2).1) (u3c2 X))) (qEq_refl _)) ?_
  refine qEq_trans (u3_ddiff (X 0 0).1 (X 2 2).1 (u3c2 X)) ?_
  refine qEq_trans (qEq_congr_sub (qEq_refl (X 0 0).1)
    (u3_two_mul_half (qSub (X 0 0).1 (X 1 1).1))) ?_
  exact u3_sub_sub (X 0 0).1 (X 1 1).1

/-! ## The nine entries -/

theorem u3_e00 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 0 0) (u3Comb (u3c0 X) (u3coef X) 0 0) := by
  have h1 : gEq (X 0 0) (qAdd (u3c0 X) (qAdd (u3coef X 2) (u3coef X 7)), qZero) :=
    ⟨qEq_symm (u3_diag00 X), u3_self_neg_zero (hX 0 0).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_00 (u3c0 X) (u3coef X)))

theorem u3_e11 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 1 1) (u3Comb (u3c0 X) (u3coef X) 1 1) := by
  have h1 : gEq (X 1 1) (qAdd (u3c0 X) (qAdd (qNeg (u3coef X 2)) (u3coef X 7)),
      qZero) :=
    ⟨qEq_symm (u3_diag11 X), u3_self_neg_zero (hX 1 1).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_11 (u3c0 X) (u3coef X)))

theorem u3_e22 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 2 2) (u3Comb (u3c0 X) (u3coef X) 2 2) := by
  have h1 : gEq (X 2 2) (qSub (u3c0 X) (qMul qTwo (u3coef X 7)), qZero) :=
    ⟨qEq_symm (u3_diag22 X), u3_self_neg_zero (hX 2 2).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_22 (u3c0 X) (u3coef X)))

theorem u3_e01 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 0 1) (u3Comb (u3c0 X) (u3coef X) 0 1) := by
  have h1 : gEq (X 0 1) ((u3coef X 0), qNeg (u3coef X 1)) :=
    ⟨qEq_refl _, (hX 0 1).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_01 (u3c0 X) (u3coef X)))

theorem u3_e10 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 1 0) (u3Comb (u3c0 X) (u3coef X) 1 0) := by
  have h1 : gEq (X 1 0) ((u3coef X 0), (u3coef X 1)) :=
    ⟨qEq_symm (hX 0 1).1, qEq_refl _⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_10 (u3c0 X) (u3coef X)))

theorem u3_e02 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 0 2) (u3Comb (u3c0 X) (u3coef X) 0 2) := by
  have h1 : gEq (X 0 2) ((u3coef X 3), qNeg (u3coef X 4)) :=
    ⟨qEq_refl _, (hX 0 2).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_02 (u3c0 X) (u3coef X)))

theorem u3_e20 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 2 0) (u3Comb (u3c0 X) (u3coef X) 2 0) := by
  have h1 : gEq (X 2 0) ((u3coef X 3), (u3coef X 4)) :=
    ⟨qEq_symm (hX 0 2).1, qEq_refl _⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_20 (u3c0 X) (u3coef X)))

theorem u3_e12 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 1 2) (u3Comb (u3c0 X) (u3coef X) 1 2) := by
  have h1 : gEq (X 1 2) ((u3coef X 5), qNeg (u3coef X 6)) :=
    ⟨qEq_refl _, (hX 1 2).2⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_12 (u3c0 X) (u3coef X)))

theorem u3_e21 (X : Mat3) (hX : IsHerm3 X) :
    gEq (X 2 1) (u3Comb (u3c0 X) (u3coef X) 2 1) := by
  have h1 : gEq (X 2 1) ((u3coef X 5), (u3coef X 6)) :=
    ⟨qEq_symm (hX 1 2).1, qEq_refl _⟩
  exact bt3_gEq_trans h1 (bt3_gEq_symm (u3Comb_21 (u3c0 X) (u3coef X)))

theorem u3_span_mEq (X : Mat3) (hX : IsHerm3 X) :
    mEq X (u3Comb (u3c0 X) (u3coef X)) := by
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact u3_e00 X hX
  | ⟨0, _⟩, ⟨1, _⟩ => exact u3_e01 X hX
  | ⟨0, _⟩, ⟨2, _⟩ => exact u3_e02 X hX
  | ⟨1, _⟩, ⟨0, _⟩ => exact u3_e10 X hX
  | ⟨1, _⟩, ⟨1, _⟩ => exact u3_e11 X hX
  | ⟨1, _⟩, ⟨2, _⟩ => exact u3_e12 X hX
  | ⟨2, _⟩, ⟨0, _⟩ => exact u3_e20 X hX
  | ⟨2, _⟩, ⟨1, _⟩ => exact u3_e21 X hX
  | ⟨2, _⟩, ⟨2, _⟩ => exact u3_e22 X hX

/-! ## Independence -/

theorem u3_indep (c0 : RatV3) (c : Fin 8 -> RatV3)
    (h : mEq (u3Comb c0 c) (mZero 3)) :
    qEq c0 qZero ∧ ∀ a : Fin 8, qEq (c a) qZero := by
  have hpA : gEq ((c 0), qNeg (c 1)) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (u3Comb_01 c0 c)) (h 0 1)
  have hpB : gEq ((c 3), qNeg (c 4)) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (u3Comb_02 c0 c)) (h 0 2)
  have hpC : gEq ((c 5), qNeg (c 6)) gZero :=
    bt3_gEq_trans (bt3_gEq_symm (u3Comb_12 c0 c)) (h 1 2)
  have hd0 : qEq (qAdd c0 (qAdd (c 2) (c 7))) qZero :=
    (bt3_gEq_trans (bt3_gEq_symm (u3Comb_00 c0 c)) (h 0 0)).1
  have hd1 : qEq (qAdd c0 (qAdd (qNeg (c 2)) (c 7))) qZero :=
    (bt3_gEq_trans (bt3_gEq_symm (u3Comb_11 c0 c)) (h 1 1)).1
  have hd2 : qEq (qSub c0 (qMul qTwo (c 7))) qZero :=
    (bt3_gEq_trans (bt3_gEq_symm (u3Comb_22 c0 c)) (h 2 2)).1
  have hzz : qEq (qAdd qZero qZero) qZero :=
    qEq_trans (qAdd_comm qZero qZero) (qAdd_zero qZero)
  have h2c2 : qEq (qMul qTwo (c 2)) qZero :=
    qEq_trans (qEq_symm (u3_diag_diff c0 (c 2) (c 7)))
      (qEq_trans (qEq_congr_add hd0 (qEq_congr_neg hd1)) hzz)
  have hc2 : qEq (c 2) qZero := u3_two_zero h2c2
  have h3c7x : qEq (qAdd (c 2) (qMul qThree (c 7))) qZero :=
    qEq_trans (qEq_symm (u3_diag_diff2 c0 (c 2) (c 7)))
      (qEq_trans (qEq_congr_add hd0 (qEq_congr_neg hd2)) hzz)
  have hc7 : qEq (c 7) qZero := u3_three_zero (u3_zero_of_add hc2 h3c7x)
  have h2c7 : qEq (qMul qTwo (c 7)) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl qTwo) hc7) (qMul_zero qTwo)
  have hc0 : qEq c0 qZero :=
    qEq_trans (qEq_symm (bo0_qSub_zero c0))
      (qEq_trans (qEq_symm (qEq_congr_sub (qEq_refl c0) h2c7)) hd2)
  refine ⟨hc0, ?_⟩
  intro a
  match a with
  | ⟨0, _⟩ => exact hpA.1
  | ⟨1, _⟩ => exact u3_neg_zero hpA.2
  | ⟨2, _⟩ => exact hc2
  | ⟨3, _⟩ => exact hpB.1
  | ⟨4, _⟩ => exact u3_neg_zero hpB.2
  | ⟨5, _⟩ => exact hpC.1
  | ⟨6, _⟩ => exact u3_neg_zero hpC.2
  | ⟨7, _⟩ => exact hc7

theorem T_BO_0_1_u3_split : T_BO_0_1_u3_split_stmt := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro X hX
    exact ⟨u3c0 X, u3coef X, u3_span_mEq X hX⟩
  · intro c0 c h
    exact u3_indep c0 c h
end BO0

end Qubiticks
