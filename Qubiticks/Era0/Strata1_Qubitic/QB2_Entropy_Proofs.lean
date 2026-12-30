import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Span_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Ext_Antimult

/-!
Era 0 • Strata 1 (Qubitic) — QB.2 — PROOFS.

Every theorem of the capstone tier proved against the locked statements: the
second-order entropy is a sum of exact squares, the thermal step contracts by
the square of the conformal amplitude, the Born bridge is the reciprocity of the
hidden mass and the Born width, and the four reads are the sign of the
conformal factor.  The share identities are crossed through the integers and
closed by the linear decision procedure; the matrix identities are entrywise.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Qubiticks

namespace QB2

open Qubiticks.QB0
open Qubiticks.QB1

/-! ## The share kit — zero, quarters and the unit conformal factor -/

/-- A share that is equal to zero has a vanishing numerator. -/
theorem qb2_num_zero {a : RatV3} (h : qEq a qZero) : a.num = 0 := by
  simpa only [qEq, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] using h

/-- A share with a vanishing numerator is nonnegative. -/
theorem qb2_qLe_zero_of_num_zero {a : RatV3} (h : a.num = 0) : qLe qZero a := by
  rw [qLe_qZero_iff, h]
  exact Int.le_refl 0

/-- A share with a vanishing numerator lies below a quarter. -/
theorem qb2_qLt_quarter_of_num_zero {a : RatV3} (h : a.num = 0) : qLt a qQuarter := by
  have hd := qDen_pos a
  show a.num * (qQuarter.den : Int) < qQuarter.num * (a.den : Int)
  dsimp only [qQuarter]
  rw [h]
  simpa only [Int.zero_mul, Int.one_mul] using hd

/-- A quarter is a positive share and one is above it. -/
theorem qb2_qQuarter_pos : qLt qZero qQuarter := by decide

/-- One is a positive share below a quarter of the line above it. -/
theorem qb2_qOne_pos : qLt qZero qOne := by decide

/-- Four is a positive share. -/
theorem qb2_qFour_pos : qLt qZero qFour := by decide

/-- One eighth is a positive share. -/
theorem qb2_qEighth_pos : qLt qZero qEighth := by decide

/-- Eight lies above one. -/
theorem qb2_qOne_lt_qEight : qLt qOne qEight := by decide

/-- The Newton coupling of two positive shares is positive. -/
theorem qb2_gNewton_pos {h0 l2inv : RatV3} (h0p : qLt qZero h0) (l2p : qLt qZero l2inv) :
    qLt qZero (gNewton h0 l2inv) :=
  qb1_qMul_pos qb2_qQuarter_pos (qb1_qMul_pos (qb1_qMul_pos h0p h0p) l2p)

/-- A quarter of an increase below the quarter is below one. -/
theorem qb2_qFour_mul_lt_one {eps : RatV3} (h : qLt eps qQuarter) : qLt (qMul qFour eps) qOne := by
  have hstep : qLt (qMul qFour eps) (qMul qFour qQuarter) :=
    bt2_qMul_lt_mul_left_pos h qb2_qFour_pos
  have hb : qEq (qMul qFour qQuarter) qOne := by decide
  exact qLt_congr_left hb hstep

/-- A share equal to zero has the unit conformal factor. -/
theorem qb2_omegaSq_zero_of_eq {eps : RatV3} (h : eps.num = 0) : qEq (omegaSq eps) qOne := by
  have he : qEq eps qZero := by
    dsimp only [qEq, qZero]
    rw [h]
    simp
  exact qEq_trans (qb1_omegaSq_congr he) qb1_omegaSq_zero

/-- The conformal factor of an increase below the quarter is positive. -/
theorem qb2_omegaSq_pos {eps : RatV3} (h : qLt eps qQuarter) : qLt qZero (omegaSq eps) :=
  qLt_qZero_qSub (qb2_qFour_mul_lt_one h)

/-- The conformal factor of a positive increase lies below one. -/
theorem qb2_omegaSq_lt_one {eps : RatV3} (h : qLt qZero eps) : qLt (omegaSq eps) qOne :=
  bt2_qSub_lt_self (qb1_qMul_pos qb2_qFour_pos h)

/-- The reality window sits inside the family band. -/
theorem qb2_family_of_reality {eps : RatV3} (hle : qLe qZero eps) (hlt : qLt eps qQuarter) :
    qLe eps qHalf := by
  have hge : (0 : Int) ≤ eps.num := (qLe_qZero_iff eps).mp hle
  have hd := qDen_pos eps
  have hq : eps.num * 4 < (eps.den : Int) := by
    have h := hlt
    dsimp only [qLt, qQuarter] at h
    omega
  dsimp only [qLe, qHalf]
  omega

/-! ## T.QB.2.1 — the two extremes of the pair algebra -/

theorem T_QB_2_1_extremes : T_QB_2_1_extremes_stmt := by
  unfold T_QB_2_1_extremes_stmt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## T.QB.2.2 — the thermal contraction -/

/-- The amplitude of the thermal step on the first unit interval: positive and
below one. -/
theorem qb2_thermC_bounds {gamma : RatV3} (h0 : qLt qZero gamma) (h1 : qLe gamma qOne) :
    qLt qZero (thermC gamma) ∧ qLt (thermC gamma) qOne := by
  have hpos : (0 : Int) < gamma.num := (qLt_qZero_iff gamma).mp h0
  have hd := qDen_pos gamma
  have hle : gamma.num ≤ (gamma.den : Int) := by
    have h := h1
    dsimp only [qLe, qOne] at h
    omega
  constructor
  · dsimp only [qLt, qZero, thermC, qSub, qAdd, qMul, qNeg, qOne, qQuarter, Int.natCast_mul]
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.zero_mul]
    omega
  · dsimp only [qLt, qOne, thermC, qSub, qAdd, qMul, qNeg, qQuarter, Int.natCast_mul]
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
    omega

/-- The thermal defect is positive on the first unit interval. -/
theorem qb2_thermD_pos {gamma : RatV3} (h0 : qLt qZero gamma) (h1 : qLe gamma qOne) :
    qLt qZero (thermD gamma) := by
  have hE : qLt qZero (qMul qEighth gamma) := qb1_qMul_pos qb2_qEighth_pos h0
  have hlt8 : qLt gamma qEight :=
    qLt_of_qLe_of_qLt gamma qOne qEight h1 qb2_qOne_lt_qEight
  exact qb1_qMul_pos hE (qLt_qZero_qSub hlt8)

/-- The contraction is a strict contraction and the defect is positive on the
first unit interval. -/
theorem qb2_thermContract_bounds {gamma : RatV3} (h0 : qLt qZero gamma) (h1 : qLe gamma qOne) :
    qLt qZero (thermContract gamma) ∧ qLt (thermContract gamma) qOne ∧
    qLt qZero (thermD gamma) := by
  have hc := qb2_thermC_bounds h0 h1
  refine ⟨qb1_qMul_pos hc.1 hc.1, ?_, qb2_thermD_pos h0 h1⟩
  have hstep : qLt (qMul (thermC gamma) (thermC gamma)) (qMul (thermC gamma) qOne) :=
    bt2_qMul_lt_mul_left_pos hc.2 hc.1
  exact qLt_trans _ _ _ (qLt_congr_left (qMul_one (thermC gamma)) hstep) hc.2

/-- Every iterate of the contraction is positive and the iterates strictly
decrease. -/
theorem qb2_thermContract_iter {gamma : RatV3} (h0 : qLt qZero gamma) (h1 : qLe gamma qOne) :
    ∀ k : Nat, qLt qZero (qPow (thermContract gamma) k) ∧
      qLt (qPow (thermContract gamma) (k + 1)) (qPow (thermContract gamma) k) := by
  have hb := qb2_thermContract_bounds h0 h1
  have hpos : ∀ k : Nat, qLt qZero (qPow (thermContract gamma) k) := by
    intro k
    induction k with
    | zero => exact qb2_qOne_pos
    | succ n ih => exact qb1_qMul_pos hb.1 ih
  intro k
  refine ⟨hpos k, ?_⟩
  have hstep : qLt (qMul (thermContract gamma) (qPow (thermContract gamma) k))
      (qMul qOne (qPow (thermContract gamma) k)) :=
    bt2_qMul_lt_mul_right_pos hb.2.1 (hpos k)
  exact qLt_congr_left (qEq_trans (qMul_comm qOne (qPow (thermContract gamma) k))
    (qMul_one (qPow (thermContract gamma) k))) hstep

/-- A quarter of a share is half of it. -/
theorem qb2_qQuarter_add (gamma : RatV3) :
    qEq (qMul qHalf gamma) (qAdd (qMul qQuarter gamma) (qMul qQuarter gamma)) := by
  have hq : qEq qHalf (qAdd qQuarter qQuarter) := by decide
  have h1 : qEq (qMul qHalf gamma) (qMul (qAdd qQuarter qQuarter) gamma) :=
    qEq_congr_mul hq (qEq_refl gamma)
  exact qEq_trans h1 (bt2m_qAdd_mul qQuarter qQuarter gamma)

set_option maxHeartbeats 2000000 in
/-- The left side of the contraction identity in the normalized form: the half
defect is a half share out of a sixteenth of the square. -/
theorem qb2_contract_left (gamma : RatV3) :
    qEq (qSub qOne (qMul qHalf (thermD gamma)))
      (qAdd (qSub qOne (qMul qHalf gamma)) (qMul (qMul gamma gamma) qSixteenth)) := by
  show (qSub qOne (qMul qHalf (thermD gamma))).num
      * ((qAdd (qSub qOne (qMul qHalf gamma))
          (qMul (qMul gamma gamma) qSixteenth)).den : Int)
    = (qAdd (qSub qOne (qMul qHalf gamma))
        (qMul (qMul gamma gamma) qSixteenth)).num
      * ((qSub qOne (qMul qHalf (thermD gamma))).den : Int)
  dsimp only [qSub, qAdd, qMul, qNeg, qOne, qHalf, qQuarter, qSixteenth, qEight, qEighth,
    qOfInt, thermD, Int.natCast_mul]
  simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
    Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  omega

set_option maxHeartbeats 2000000 in
/-- The right side of the contraction identity in the same normalized form. -/
theorem qb2_contract_right (gamma : RatV3) :
    qEq (qMul (thermC gamma) (thermC gamma))
      (qAdd (qSub qOne (qAdd (qMul qQuarter gamma) (qMul qQuarter gamma)))
        (qMul (qMul gamma gamma) qSixteenth)) := by
  show (qMul (thermC gamma) (thermC gamma)).num
      * ((qAdd (qSub qOne (qAdd (qMul qQuarter gamma) (qMul qQuarter gamma)))
          (qMul (qMul gamma gamma) qSixteenth)).den : Int)
    = (qAdd (qSub qOne (qAdd (qMul qQuarter gamma) (qMul qQuarter gamma)))
        (qMul (qMul gamma gamma) qSixteenth)).num
      * ((qMul (thermC gamma) (thermC gamma)).den : Int)
  dsimp only [qSub, qAdd, qMul, qNeg, qOne, qHalf, qQuarter, qSixteenth, thermC, Int.natCast_mul]
  simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
    Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  omega

/-- The contraction is the complement of half the thermal defect. -/
theorem qb2_thermD_contract (gamma : RatV3) :
    qEq (qSub qOne (qMul qHalf (thermD gamma))) (thermContract gamma) := by
  have hmid : qEq (qAdd (qSub qOne (qMul qHalf gamma)) (qMul (qMul gamma gamma) qSixteenth))
      (qAdd (qSub qOne (qAdd (qMul qQuarter gamma) (qMul qQuarter gamma)))
        (qMul (qMul gamma gamma) qSixteenth)) :=
    qEq_congr_add (qEq_congr_sub (qEq_refl qOne) (qb2_qQuarter_add gamma))
      (qEq_refl (qMul (qMul gamma gamma) qSixteenth))
  exact qEq_trans (qb2_contract_left gamma) (qEq_trans hmid (qEq_symm (qb2_contract_right gamma)))

/-! ## T.QB.2.2 — the contraction, its iterate and the constants -/

theorem T_QB_2_2_contraction : T_QB_2_2_contraction_stmt := by
  unfold T_QB_2_2_contraction_stmt
  exact ⟨qb2_thermD_contract, fun gamma h0 h1 => qb2_thermContract_bounds h0 h1, by decide⟩

theorem T_QB_2_2_iter : T_QB_2_2_iter_stmt := by
  unfold T_QB_2_2_iter_stmt
  exact fun gamma k h0 h1 => qb2_thermContract_iter h0 h1 k

/-! ## T.QB.2.4 — the four reads and the Koide lock -/

theorem T_QB_2_4_seats : T_QB_2_4_seats_stmt := by
  unfold T_QB_2_4_seats_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro eps h
    have hnum : eps.num = 0 := by
      rcases h with h | h
      · dsimp only [seatDomain] at h
        exact qb2_num_zero h
      · dsimp only [seatDomain] at h
        exact qb2_num_zero h
    exact ⟨⟨qb2_qLe_zero_of_num_zero hnum, qb2_qLt_quarter_of_num_zero hnum⟩,
      qb2_omegaSq_zero_of_eq hnum⟩
  · intro eps h
    dsimp only [seatDomain] at h
    refine ⟨?_, qb2_omegaSq_pos h.2⟩
    dsimp only [seatDomain]
    exact ⟨h.1, qb2_family_of_reality h.1 h.2⟩
  · refine ⟨qThird, ?_, ?_, ?_⟩
    · dsimp only [seatDomain]
      exact ⟨by decide, by decide⟩
    · dsimp only [seatDomain]
      decide
    · decide

theorem T_QB_2_4_koide_lock : T_QB_2_4_koide_lock_stmt := by
  unfold T_QB_2_4_koide_lock_stmt
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## T.QB.2.3 — the admissible split -/

theorem T_QB_2_3_adm_split : T_QB_2_3_adm_split_stmt := by
  unfold T_QB_2_3_adm_split_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps h0 l2inv
    exact qEq_refl (qMul (omegaSq eps) (gNewton h0 l2inv))
  · intro h0 l2inv
    exact qEq_trans (qEq_congr_mul qb1_omegaSq_zero
        (qEq_refl (gNewton h0 l2inv)))
      (qEq_trans (qMul_comm qOne (gNewton h0 l2inv)) (qMul_one (gNewton h0 l2inv)))
  · intro eps m
    exact qEq_congr_mul (qEq_refl (omegaSq eps)) (qAdd_zero (qMul m m))
  · intro eps m pSq hO hP
    have h3 : qLt (qMul m m) (qAdd (qMul m m) pSq) :=
      (qLt_congr (qZero_add (qMul m m)) (qAdd_comm pSq (qMul m m))).mp
        (qAdd_qLt qZero pSq (qMul m m) hP)
    have h4 : qLt (qMul (omegaSq eps) (qMul m m))
        (qMul (omegaSq eps) (qAdd (qMul m m) pSq)) :=
      bt2_qMul_lt_mul_left_pos h3 hO
    exact qLt_congr_right (qEq_congr_mul (qEq_refl (omegaSq eps))
      (qEq_symm (qAdd_zero (qMul m m)))) h4
  · intro eps h0 l2inv h0p l2p ep eq4
    have hO := qb2_omegaSq_pos eq4
    have hG := qb2_gNewton_pos h0p l2p
    have hstep : qLt (qMul (omegaSq eps) (gNewton h0 l2inv)) (qMul qOne (gNewton h0 l2inv)) :=
      bt2_qMul_lt_mul_right_pos (qb2_omegaSq_lt_one ep) hG
    exact ⟨qb1_qMul_pos hO hG,
      qLt_congr_left (qEq_trans (qMul_comm qOne (gNewton h0 l2inv))
        (qMul_one (gNewton h0 l2inv))) hstep⟩
  · intro m
    have hq : qEq qSevenQuarters (qAdd qOne qThreeQuarters) := by decide
    have hsplit : qEq (qMul qSevenQuarters (qMul m m))
        (qAdd (qMul m m) (qMul qThreeQuarters (qMul m m))) := by
      have h1 : qEq (qMul qSevenQuarters (qMul m m))
          (qMul (qAdd qOne qThreeQuarters) (qMul m m)) :=
        qEq_congr_mul hq (qEq_refl (qMul m m))
      have h2 : qEq (qMul (qAdd qOne qThreeQuarters) (qMul m m))
          (qAdd (qMul qOne (qMul m m)) (qMul qThreeQuarters (qMul m m))) :=
        bt2m_qAdd_mul qOne qThreeQuarters (qMul m m)
      have h3 : qEq (qMul qOne (qMul m m)) (qMul m m) :=
        qEq_trans (qMul_comm qOne (qMul m m)) (qMul_one (qMul m m))
      exact qEq_trans h1 (qEq_trans h2 (qEq_congr_add h3 (qEq_refl _)))
    have hL : qEq (qMul (omegaSq qZero) (qAdd (qMul m m) (qMul qThreeQuarters (qMul m m))))
        (qAdd (qMul m m) (qMul qThreeQuarters (qMul m m))) :=
      qEq_trans (qEq_congr_mul qb1_omegaSq_zero (qEq_refl _))
        (qEq_trans (qMul_comm qOne _) (qMul_one _))
    exact qEq_trans hL (qEq_symm hsplit)

/-! ## T.QB.2.1 — the site summation -/

/-- The finite sum of shares is additive under concatenation. -/
theorem qb2_qSum_append (a b : List RatV3) :
    qEq (QB1.qSum (a ++ b)) (qAdd (QB1.qSum a) (QB1.qSum b)) := by
  induction a with
  | nil => exact qEq_symm (qZero_add (QB1.qSum b))
  | cons x xs ih =>
    exact qEq_trans (qEq_congr_add (qEq_refl x) ih)
      (qEq_symm (qAdd_assoc x (QB1.qSum xs) (QB1.qSum b)))

/-- The finite sum of a mapped concatenation is the sum of the two mapped sums. -/
theorem qb2_qSum_append_map {α : Type} (f : α → RatV3) (a b : List α) :
    qEq (QB1.qSum ((a ++ b).map f)) (qAdd (QB1.qSum (a.map f)) (QB1.qSum (b.map f))) := by
  rw [List.map_append]
  exact qb2_qSum_append (a.map f) (b.map f)

/-- The quadratic modular variance is eight times the second-order entropy. -/
theorem qb2_varK2_point (rho : Mat4) : qEq (varK2 rho) (qMul qEight (deltaS2 rho)) := by
  show qEq (qMul (qOfInt 16) (hsNormSq (deltaRho rho)))
    (qMul (qOfInt 8) (qMul qTwo (hsNormSq (deltaRho rho))))
  have h16 : qEq (qOfInt (16 : Int)) (qMul qEight qTwo) := by decide
  have h1 : qEq (qMul (qOfInt 16) (hsNormSq (deltaRho rho)))
      (qMul (qMul qEight qTwo) (hsNormSq (deltaRho rho))) :=
    qEq_congr_mul h16 (qEq_refl (hsNormSq (deltaRho rho)))
  exact qEq_trans h1 (qMul_assoc qEight qTwo (hsNormSq (deltaRho rho)))

theorem T_QB_2_1_site_sum : T_QB_2_1_site_sum_stmt := by
  unfold T_QB_2_1_site_sum_stmt
  refine ⟨qEq_refl qZero, ?_, ?_, ?_⟩
  · intro a b
    show qEq (QB1.qSum ((a ++ b).map deltaS2))
      (qAdd (QB1.qSum (a.map deltaS2)) (QB1.qSum (b.map deltaS2)))
    exact qb2_qSum_append_map deltaS2 a b
  · intro ps
    show qEq (QB1.qSum (ps.map varK2)) (qMul qEight (QB1.qSum (ps.map deltaS2)))
    exact qEq_trans (qb1_qSum_congr varK2 (fun x => qMul qEight (deltaS2 x)) ps
      (fun x _ => qb2_varK2_point x)) (qb1_qSum_map_mul qEight ps deltaS2)
  · intro n rho
    show qEq (QB1.qSum ((List.replicate n rho).map deltaS2))
      (qMul (qOfInt (n : Int)) (deltaS2 rho))
    rw [List.map_replicate]
    exact qb1_tickEps (deltaS2 rho) n

/-! ## The reciprocal-pair kit of the Born bridge -/

/-- A unit pair on the right of a factor is absorbed. -/
theorem qb2_absorb_r (x a ai : RatV3) (h : qEq (qMul a ai) qOne) :
    qEq (qMul (qMul x a) ai) x :=
  qEq_trans (qMul_assoc x a ai) (qEq_trans (qEq_congr_mul (qEq_refl x) h) (qMul_one x))

/-- The middle factor of three is brought to the front. -/
theorem qb2_mul_inner (b c d : RatV3) :
    qEq (qMul b (qMul c d)) (qMul c (qMul b d)) :=
  qEq_trans (qEq_symm (qMul_assoc b c d))
    (qEq_trans (qEq_congr_mul (qMul_comm b c) (qEq_refl d)) (qMul_assoc c b d))

/-- The four factors of a product of two pairs are crossed. -/
theorem qb2_mul4_swap (a b c d : RatV3) :
    qEq (qMul (qMul a b) (qMul c d)) (qMul (qMul a c) (qMul b d)) :=
  qEq_trans (qMul_assoc a b (qMul c d))
    (qEq_trans (qEq_congr_mul (qEq_refl a) (qb2_mul_inner b c d))
      (qEq_symm (qMul_assoc a c (qMul b d))))

/-- A pair of pairs is re-associated into a left-nested quadruple. -/
theorem qb2_mul4_mid (a b c d : RatV3) :
    qEq (qMul (qMul a b) (qMul c d)) (qMul (qMul a (qMul b c)) d) :=
  qEq_trans (qEq_symm (qMul_assoc (qMul a b) c d))
    (qEq_congr_mul (qMul_assoc a b c) (qEq_refl d))

/-- A share scaled by a half is the twice-contracted form of the same share. -/
theorem qb2_scale_half (gamma : RatV3) :
    qEq (qMul qHalf gamma) (qMul qTwo (qMul qQuarter gamma)) := by
  have hq : qEq qHalf (qMul qTwo qQuarter) := by decide
  have h1 : qEq (qMul qHalf gamma) (qMul (qMul qTwo qQuarter) gamma) :=
    qEq_congr_mul hq (qEq_refl gamma)
  exact qEq_trans h1 (qMul_assoc qTwo qQuarter gamma)

/-- The core of the Born bridge: six factors grouping into three reciprocal
pairs collapse onto the remaining two. -/
theorem qb2_born_core (a ai b bi c ci : RatV3)
    (ha : qEq (qMul a ai) qOne) (hb : qEq (qMul b bi) qOne)
    (_hc : qEq (qMul c ci) qOne) :
    qEq (qMul (qMul (qMul a a) b) (qMul (qMul c bi) ai)) (qMul a c) := by
  have hb' : qEq (qMul bi b) qOne := qEq_trans (qMul_comm bi b) hb
  have h1 : qEq (qMul (qMul (qMul a a) b) (qMul (qMul c bi) ai))
      (qMul (qMul (qMul a a) (qMul c bi)) (qMul b ai)) :=
    qb2_mul4_swap (qMul a a) b (qMul c bi) ai
  have h2 : qEq (qMul (qMul (qMul a a) (qMul c bi)) (qMul b ai))
      (qMul (qMul (qMul a c) (qMul a bi)) (qMul b ai)) :=
    qEq_congr_mul (qb2_mul4_swap a a c bi) (qEq_refl (qMul b ai))
  have h3 : qEq (qMul (qMul (qMul a c) (qMul a bi)) (qMul b ai))
      (qMul (qMul a c) (qMul (qMul a bi) (qMul b ai))) :=
    qMul_assoc (qMul a c) (qMul a bi) (qMul b ai)
  have h4 : qEq (qMul (qMul a bi) (qMul b ai)) qOne :=
    qEq_trans (qb2_mul4_mid a bi b ai)
      (qEq_trans (qEq_congr_mul (qEq_congr_mul (qEq_refl a) hb') (qEq_refl ai))
        (qEq_trans (qEq_congr_mul (qMul_one a) (qEq_refl ai)) ha))
  have h5 : qEq (qMul (qMul a c) (qMul (qMul a bi) (qMul b ai)))
      (qMul (qMul a c) qOne) := qEq_congr_mul (qEq_refl (qMul a c)) h4
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h5 (qMul_one (qMul a c)))))

set_option maxHeartbeats 2000000 in
theorem T_QB_2_3_born_duality : T_QB_2_3_born_duality_stmt := by
  unfold T_QB_2_3_born_duality_stmt
  intro h0 h0inv l2 l2inv Einv E hA hB hC
  have hB' : qEq (qMul l2inv l2) qOne := qEq_trans (qMul_comm l2inv l2) hB
  have hY : qEq (qMul l2 (qMul Einv l2inv)) Einv :=
    qEq_trans (qb2_mul_inner l2 Einv l2inv)
      (qEq_trans (qEq_congr_mul (qEq_refl Einv) hB) (qMul_one Einv))
  have hYY : qEq (qMul (qOfInt (E : Int)) (qMul Einv l2inv)) l2inv :=
    qEq_trans (qEq_symm (qMul_assoc (qOfInt (E : Int)) Einv l2inv))
      (qEq_trans (qEq_congr_mul hC (qEq_refl l2inv))
        (qEq_trans (qMul_comm qOne l2inv) (qMul_one l2inv)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · show qEq (qMul (qMul (qMul (qOfInt (E : Int)) l2) h0inv) (qMul h0 (qMul Einv l2inv)))
      qOne
    have hA' : qEq (qMul h0inv h0) qOne := qEq_trans (qMul_comm h0inv h0) hA
    have p1 : qEq (qMul (qMul (qMul (qOfInt (E : Int)) l2) h0inv) (qMul h0 (qMul Einv l2inv)))
        (qMul (qMul (qMul (qOfInt (E : Int)) l2) (qMul h0inv h0)) (qMul Einv l2inv)) :=
      qb2_mul4_mid (qMul (qOfInt (E : Int)) l2) h0inv h0 (qMul Einv l2inv)
    have p2 : qEq (qMul (qMul (qMul (qOfInt (E : Int)) l2) (qMul h0inv h0)) (qMul Einv l2inv))
        (qMul (qMul (qMul (qOfInt (E : Int)) l2) qOne) (qMul Einv l2inv)) :=
      qEq_congr_mul (qEq_congr_mul (qEq_refl _) hA') (qEq_refl (qMul Einv l2inv))
    have p3 : qEq (qMul (qMul (qMul (qOfInt (E : Int)) l2) qOne) (qMul Einv l2inv))
        (qMul (qMul (qOfInt (E : Int)) l2) (qMul Einv l2inv)) :=
      qEq_congr_mul (qMul_one (qMul (qOfInt (E : Int)) l2)) (qEq_refl (qMul Einv l2inv))
    have p4 : qEq (qMul (qMul (qOfInt (E : Int)) l2) (qMul Einv l2inv))
        (qMul (qMul (qOfInt (E : Int)) Einv) (qMul l2 l2inv)) :=
      qb2_mul4_swap (qOfInt (E : Int)) l2 Einv l2inv
    have p5 : qEq (qMul (qMul (qOfInt (E : Int)) Einv) (qMul l2 l2inv)) qOne :=
      qEq_trans (qEq_congr_mul hC hB)
        (qEq_trans (qMul_comm qOne qOne) (qMul_one qOne))
    exact qEq_trans p1 (qEq_trans p2 (qEq_trans p3 (qEq_trans p4 p5)))
  · show qEq (qMul qHalf (qMul h0 (qOfInt (E : Int))))
      (qMul qTwo (qMul (qMul qQuarter (qMul (qMul h0 h0) l2inv))
        (qMul (qMul (qOfInt (E : Int)) l2) h0inv)))
    have c := qb2_born_core h0 h0inv l2inv l2 (qOfInt (E : Int)) Einv hA hB' hC
    have m := qb2_scale_half (qMul (qMul (qMul h0 h0) l2inv)
      (qMul (qMul (qOfInt (E : Int)) l2) h0inv))
    have f : qEq (qMul qTwo (qMul (qMul qQuarter (qMul (qMul h0 h0) l2inv))
          (qMul (qMul (qOfInt (E : Int)) l2) h0inv)))
        (qMul qTwo (qMul qQuarter (qMul (qMul (qMul h0 h0) l2inv)
          (qMul (qMul (qOfInt (E : Int)) l2) h0inv)))) :=
      qEq_congr_mul (qEq_refl qTwo)
        (qMul_assoc qQuarter (qMul (qMul h0 h0) l2inv)
          (qMul (qMul (qOfInt (E : Int)) l2) h0inv))
    exact qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_symm c))
      (qEq_trans m (qEq_symm f))
  · show qEq (qMul (qMul h0 (qMul Einv l2inv)) (qMul qHalf (qMul h0 (qOfInt (E : Int)))))
      (qMul qTwo (qMul qQuarter (qMul (qMul h0 h0) l2inv)))
    have c3 : qEq (qMul (qMul h0 (qOfInt (E : Int))) (qMul h0 (qMul Einv l2inv)))
        (qMul (qMul h0 h0) l2inv) :=
      qEq_trans (qb2_mul4_swap h0 (qOfInt (E : Int)) h0 (qMul Einv l2inv))
        (qEq_congr_mul (qEq_refl (qMul h0 h0)) hYY)
    have e1 : qEq (qMul (qMul h0 (qMul Einv l2inv)) (qMul qHalf (qMul h0 (qOfInt (E : Int)))))
        (qMul qHalf (qMul (qMul h0 (qOfInt (E : Int))) (qMul h0 (qMul Einv l2inv)))) :=
      qEq_trans (qMul_comm _ _)
        (qMul_assoc qHalf (qMul h0 (qOfInt (E : Int))) (qMul h0 (qMul Einv l2inv)))
    have m := qb2_scale_half (qMul (qMul h0 h0) l2inv)
    exact qEq_trans e1 (qEq_trans (qEq_congr_mul (qEq_refl qHalf) c3) m)
  · show qEq (qMul qHalf (qMul h0 (qOfInt (E : Int))))
      (qMul (qMul qHalf (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2))
        (qMul h0 (qMul Einv l2inv)))
    have c4 : qEq (qMul (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2)
          (qMul h0 (qMul Einv l2inv)))
        (qMul h0 (qOfInt (E : Int))) :=
      qEq_trans (qb2_mul4_swap (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2 h0 (qMul Einv l2inv))
        (qEq_trans (qEq_congr_mul (qEq_refl _) hY)
          (qEq_trans (qMul_assoc (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) h0 Einv)
            (qEq_trans (qb2_mul4_swap (qOfInt (E : Int)) (qOfInt (E : Int)) h0 Einv)
              (qEq_trans (qEq_congr_mul (qEq_refl _) hC)
                (qEq_trans (qMul_one (qMul (qOfInt (E : Int)) h0))
                  (qMul_comm (qOfInt (E : Int)) h0))))))
    have f1 : qEq (qMul (qMul qHalf (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2))
          (qMul h0 (qMul Einv l2inv)))
        (qMul qHalf (qMul (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2)
          (qMul h0 (qMul Einv l2inv)))) :=
      qMul_assoc qHalf (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2)
        (qMul h0 (qMul Einv l2inv))
    exact qEq_trans (qEq_congr_mul (qEq_refl qHalf) (qEq_symm c4)) (qEq_symm f1)

/-! ## T.QB.2.3 — the horizon criticality -/

set_option maxHeartbeats 2000000 in
theorem T_QB_2_3_kcrit_cut : T_QB_2_3_kcrit_cut_stmt := by
  unfold T_QB_2_3_kcrit_cut_stmt
  intro E hE
  have hk4 : (4 : Int) ≤ ((E * E : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul hE hE)
  have hr : qLt qZero (qMul qHalf (qOfInt ((E * E : Nat) : Int))) := by
    dsimp only [qLt, qZero, qMul, qHalf, qOfInt, Int.natCast_one]
    simp only [Int.mul_one, Int.one_mul, Int.zero_mul]
    omega
  have h2 : qLe qTwo (qMul qHalf (qOfInt ((E * E : Nat) : Int))) := by
    dsimp only [qLe, qTwo, qMul, qHalf, qOfInt, Int.natCast_one]
    simp only [Int.mul_one, Int.one_mul]
    omega
  have hLb : qLe qZero (bt3Ratio 69 100 (by decide)) := by decide
  have hbl : cLt (ofRat (bt3Ratio 69 100 (by decide))) ln2Cut := T_BT_3_1_ln2_bracket.1
  have hln : IsCut ln2Cut := bt3a_ln2_isReal.1
  have hlnpos : cLt zero ln2Cut :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero)
      (T_BT_2_2_ofRat_isCut (bt3Ratio 69 100 (by decide)))
      (T_BT_2_2_ofRat_lt qZero (bt3Ratio 69 100 (by decide)) (by decide)) hbl
  have hU : qLt qOne (qMul (qMul qHalf (qOfInt ((E * E : Nat) : Int)))
      (bt3Ratio 69 100 (by decide))) :=
    qLt_of_qLt_of_qLe qOne (qMul qTwo (bt3Ratio 69 100 (by decide)))
      (qMul (qMul qHalf (qOfInt ((E * E : Nat) : Int))) (bt3Ratio 69 100 (by decide)))
      (by decide) (bt2m_qLe_mul_right h2 hLb)
  have hp : cLt (ofRat qOne)
      (cMulNonneg (ofRat (qMul qHalf (qOfInt ((E * E : Nat) : Int)))) ln2Cut) :=
    qb1_cMulNonneg_lower (qMul qHalf (qOfInt ((E * E : Nat) : Int)))
      (bt3Ratio 69 100 (by decide)) qOne hr hLb ln2Cut hln hbl hU
  exact qb1_cLt_congr_left T_BT_2_2_ofRat_one
    (qb1_cLt_congr_right
      (fun q => (qb1_cMul_pos_eq (qMul qHalf (qOfInt ((E * E : Nat) : Int))) hr
        ln2Cut hln hlnpos q).symm) hp)

/-! ## The square-sum kit of the Hilbert-Schmidt norm -/

/-- The squared modulus of a Gaussian share, as a rational share. -/
def sqMod (z : GaussianRat) : RatV3 := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

/-- A square of a share is nonnegative. -/
theorem qb2_qMul_self_nonneg (a : RatV3) : qLe qZero (qMul a a) := by
  show qZero.num * ((qMul a a).den : Int) ≤ (qMul a a).num * (qZero.den : Int)
  dsimp only [qZero, qMul]
  simp only [Int.zero_mul, Int.mul_one]
  simpa only [Int.natCast_one, Int.mul_one] using qb1_int_sq_nonneg a.num

/-- The squared modulus of a Gaussian share is nonnegative. -/
theorem qb2_sqMod_nonneg (z : GaussianRat) : qLe qZero (sqMod z) :=
  qAdd_nonneg (qb2_qMul_self_nonneg z.1) (qb2_qMul_self_nonneg z.2)

/-- A sum of nonnegative shares is nonnegative. -/
theorem qb2_qSum_nonneg : ∀ L : List RatV3, (∀ x ∈ L, qLe qZero x) → qLe qZero (QB1.qSum L)
  | [], _ => by decide
  | x :: xs, h => by
    have hx : qLe qZero x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, qLe qZero y := fun y hy => h y (List.mem_cons_of_mem x hy)
    exact qAdd_nonneg hx (qb2_qSum_nonneg xs hxs)

/-- A sum of a nonnegative pair of shares vanishes only with both summands. -/
theorem qb2_qAdd_eq_zero {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b)
    (h : qEq (qAdd a b) qZero) : qEq a qZero := by
  have han : (0 : Int) ≤ a.num := (qLe_qZero_iff a).mp ha
  have hbn : (0 : Int) ≤ b.num := (qLe_qZero_iff b).mp hb
  have ha0 : (0 : Int) < ((a.den : Nat) : Int) := qDen_pos a
  have hb0 : (0 : Int) < ((b.den : Nat) : Int) := qDen_pos b
  have hs : a.num * (b.den : Int) + b.num * (a.den : Int) = 0 := by
    have h' := h
    dsimp only [qEq, qAdd, qZero] at h'
    simp only [Int.natCast_mul, Int.mul_one, Int.zero_mul] at h'
    simpa only [Int.natCast_one, Int.mul_one] using h'
  rw [qEq_zero_iff]
  have : a.num * (b.den : Int) = 0 := by
    have h1 : (0 : Int) ≤ a.num * (b.den : Int) :=
      Int.mul_nonneg han (Int.le_of_lt hb0)
    have h2 : (0 : Int) ≤ b.num * (a.den : Int) :=
      Int.mul_nonneg hbn (Int.le_of_lt ha0)
    omega
  rcases Int.mul_eq_zero.mp this with h' | h'
  · exact h'
  · exact absurd h' (Int.ne_of_gt hb0)

/-- A sum of nonnegative shares vanishes only when every summand does. -/
theorem qb2_qSum_eq_zero : ∀ L : List RatV3, (∀ x ∈ L, qLe qZero x) →
    qEq (QB1.qSum L) qZero → ∀ x ∈ L, qEq x qZero
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: as, h, hz, x, hx => by
    have ha : qLe qZero a := h a List.mem_cons_self
    have has : ∀ y ∈ as, qLe qZero y := fun y hy => h y (List.mem_cons_of_mem a hy)
    have hz' : qEq (qAdd a (QB1.qSum as)) qZero := hz
    rcases List.mem_cons.mp hx with h' | h'
    · rw [h']
      exact qb2_qAdd_eq_zero ha (qb2_qSum_nonneg as has) hz'
    · have hb : qEq a qZero := qb2_qAdd_eq_zero ha (qb2_qSum_nonneg as has) hz'
      have hz2 : qEq (QB1.qSum as) qZero :=
        qEq_trans (qEq_symm (qZero_add (QB1.qSum as)))
          (qEq_trans (qEq_congr_add (qEq_symm hb) (qEq_refl _)) hz)
      exact qb2_qSum_eq_zero as has hz2 x h'

/-- A sum of scaled unit shares is the scaled sum. -/
theorem qb2_gsum_gOfRat : ∀ L : List RatV3,
    gEq (qb1_gsum (L.map gOfRat)) (gOfRat (QB1.qSum L))
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    have hIH := qb2_gsum_gOfRat xs
    exact bt3_gAdd_congr (bt3_gEq_refl (gOfRat x)) hIH

/-- The finite sum of a family of finite sums is the sum of the flattened family. -/
theorem qb2_qSum_of_qSum : ∀ L : List (List RatV3),
    qEq (QB1.qSum (L.map QB1.qSum)) (QB1.qSum L.flatten)
  | [] => qEq_refl qZero
  | l :: ls => by
    have hIH := qb2_qSum_of_qSum ls
    exact qEq_trans (qEq_congr_add (qEq_refl _) hIH)
      (qEq_symm (qb2_qSum_append l ls.flatten))

/-- Real shares are congruent as Gaussian shares. -/
theorem qb2_gOfRat_congr {a b : RatV3} (h : qEq a b) : gEq (gOfRat a) (gOfRat b) :=
  ⟨h, qEq_refl qZero⟩

/-- The transposed entry is the conjugation of the entry. -/
theorem qb2_herm_symm {A : Mat4} (hA : IsHerm4 A) (i k : Fin 4) :
    gEq (A k i) (gConj (A i k)) :=
  bt3_gEq_symm (bt3_gEq_trans (qb0_gConj_congr (hA i k)) (qb0_gConj_conj (A k i)))

/-- The conjugation of a finite sum of Gaussian shares is the sum of the
conjugations. -/
theorem qb2_gsum_conj {α : Type} (f : α → GaussianRat) :
    ∀ L : List α, gEq (gConj (qb1_gsum (L.map f))) (qb1_gsum (L.map (fun x => gConj (f x))))
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    have hIH := qb2_gsum_conj f xs
    exact bt3_gEq_trans (qb0_gConj_add (f x) (qb1_gsum (xs.map f)))
      (bt3_gAdd_congr (bt3_gEq_refl (gConj (f x))) hIH)

/-! ### The squared moduli of the entries of a pair matrix -/

/-- The four rows of squared moduli of the entries of a pair matrix. -/
def sqRows (A : Mat4) : List (List RatV3) :=
  (List.finRange 4).map (fun i => (List.finRange 4).map (fun k => sqMod (A i k)))

/-- The sixteen squared moduli of the entries of a pair matrix. -/
def sqList (A : Mat4) : List RatV3 := (sqRows A).flatten

/-- Equal Gaussian shares are congruent. -/
theorem qb2_gEq_of_eq {a b : GaussianRat} (h : a = b) : gEq a b := by
  rw [h]
  exact ⟨qEq_refl _, qEq_refl _⟩

/-- A mapped family of real shares sums to the real sum of the family. -/
theorem qb2_gsum_gOfRat_map {α : Type} (f : α → RatV3) :
    ∀ L : List α, gEq (qb1_gsum (L.map (fun x => gOfRat (f x))))
      (gOfRat (QB1.qSum (L.map f)))
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    have hIH := qb2_gsum_gOfRat_map f xs
    exact bt3_gAdd_congr (bt3_gEq_refl (gOfRat (f x))) hIH

/-- A row of the squared-moduli table is a nonnegative sum. -/
theorem qb2_sqRow_nonneg (A : Mat4) {l : List RatV3} (hl : l ∈ sqRows A) :
    qLe qZero (QB1.qSum l) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
  exact qb2_qSum_nonneg _
    (fun x hx => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact qb2_sqMod_nonneg (A i k))

/-- Every row sum of the squared-moduli table is a member of the summed table. -/
theorem qb2_sqRow_mem (A : Mat4) (i : Fin 4) :
    QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k)))
      ∈ (sqRows A).map QB1.qSum :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩

/-- The table of squared moduli is a nonnegative sum. -/
theorem qb2_sqList_nonneg (A : Mat4) : qLe qZero (QB1.qSum (sqList A)) := by
  have h1 : qEq (QB1.qSum ((sqRows A).map QB1.qSum)) (QB1.qSum (sqList A)) :=
    qb2_qSum_of_qSum (sqRows A)
  exact (qLe_congr (qEq_refl qZero) h1).mp
    (qb2_qSum_nonneg _ (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact qb2_sqRow_nonneg A hl))

/-- A member of a sum of nonnegative shares is bounded by the sum. -/
theorem qb2_qSum_ge_mem : ∀ L : List RatV3, (∀ x ∈ L, qLe qZero x) →
    ∀ x ∈ L, qLe x (QB1.qSum L)
  | [], _, x, hx => absurd hx (by simp)
  | a :: as, h, x, hx => by
    have ha : qLe qZero a := h a List.mem_cons_self
    have has : ∀ y ∈ as, qLe qZero y := fun y hy => h y (List.mem_cons_of_mem a hy)
    have htop : qLe a (qAdd a (QB1.qSum as)) := by
      have h3 : qLe (qAdd qZero a) (qAdd (QB1.qSum as) a) :=
        qAdd_qLe qZero (QB1.qSum as) a (qb2_qSum_nonneg as has)
      exact (qLe_congr (qZero_add a) (qAdd_comm (QB1.qSum as) a)).mp h3
    have htail : qLe (QB1.qSum as) (qAdd a (QB1.qSum as)) := by
      have h3 : qLe (qAdd qZero (QB1.qSum as)) (qAdd a (QB1.qSum as)) :=
        qAdd_qLe qZero a (QB1.qSum as) ha
      exact (qLe_congr (qZero_add (QB1.qSum as)) (qEq_refl _)).mp h3
    rcases List.mem_cons.mp hx with h' | h'
    · rw [h']
      exact htop
    · exact qLe_trans x (QB1.qSum as) (qAdd a (QB1.qSum as))
        (qb2_qSum_ge_mem as has x h') htail

/-- Two shares that are both below each other are equal. -/
theorem qb2_qEq_of_qLe_both {a b : RatV3} (h1 : qLe a b) (h2 : qLe b a) : qEq a b := by
  have ha := qDen_pos a
  have hb := qDen_pos b
  have h1' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h1
  have h2' : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := h2
  show a.num * (b.den : Int) = b.num * (a.den : Int)
  omega

set_option maxHeartbeats 4000000 in
/-- A table of nonnegative squared moduli that sums to zero has every entry zero. -/
theorem qb2_sqList_eq_zero (A : Mat4) (h : qEq (QB1.qSum (sqList A)) qZero) :
    ∀ (i k : Fin 4), qEq (sqMod (A i k)) qZero := by
  intro i k
  have hsum0 : qLe (QB1.qSum (sqList A)) qZero := by
    have hnum : (QB1.qSum (sqList A)).num = 0 := (qEq_zero_iff _).mp h
    have hd : (qZero.den : Int) = 1 := rfl
    have hn : qZero.num = 0 := rfl
    show (QB1.qSum (sqList A)).num * (qZero.den : Int)
      ≤ qZero.num * ((QB1.qSum (sqList A)).den : Int)
    rw [hnum, hd, hn]
    simp only [Int.zero_mul]
    exact Int.le_refl 0
  have hrow : qLe (QB1.qSum ((List.finRange 4).map (fun k' => sqMod (A i k'))))
      (QB1.qSum (sqList A)) := by
    have h1 : qLe (QB1.qSum ((List.finRange 4).map (fun k' => sqMod (A i k'))))
        (QB1.qSum ((sqRows A).map QB1.qSum)) :=
      qb2_qSum_ge_mem _ (fun x hx => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact qb2_sqRow_nonneg A hl) _ (qb2_sqRow_mem A i)
    have h2 : qEq (QB1.qSum ((sqRows A).map QB1.qSum)) (QB1.qSum (sqList A)) :=
      qb2_qSum_of_qSum (sqRows A)
    exact (qLe_congr (qEq_refl _) h2).mp h1
  have hrow0 : qEq (QB1.qSum ((List.finRange 4).map (fun k' => sqMod (A i k')))) qZero :=
    qb2_qEq_of_qLe_both (qLe_trans _ _ _ hrow hsum0)
      (qb2_sqRow_nonneg A (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  exact qb2_qSum_eq_zero ((List.finRange 4).map (fun k' => sqMod (A i k')))
    (fun x hx => by
      obtain ⟨k', _, rfl⟩ := List.mem_map.mp hx
      exact qb2_sqMod_nonneg (A i k')) hrow0 _
    (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

set_option maxHeartbeats 4000000 in
/-- The trace of the square of a Hermitian matrix is the sum of the squared moduli
of its entries. -/
theorem qb2_trace_sq (A : Mat4) (hA : IsHerm4 A) :
    gEq (tr4 (mMul A A)) (gOfRat (QB1.qSum (sqList A))) := by
  have s0 : gEq (tr4 (mMul A A))
      (qb1_gsum ((List.finRange 4).map (fun i => (mMul A A) i i))) :=
    qb2_gEq_of_eq (qb1_tr4_entry (mMul A A))
  have s1 : gEq (qb1_gsum ((List.finRange 4).map (fun i => (mMul A A) i i)))
      (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (A k i)))))) :=
    qb1_gsum_congr _ _ _ (fun i _ => qb2_gEq_of_eq (qb1_mMul_entry A A i i))
  have s2 : gEq (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (A k i))))))
      (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gOfRat (sqMod (A i k))))))) :=
    qb1_gsum_congr _ _ _ (fun i _ => qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (A i k)) (qb2_herm_symm hA i k))
        (qb1_gMul_conj_self (A i k))))
  have s3 : gEq (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gOfRat (sqMod (A i k)))))))
      (qb1_gsum ((List.finRange 4).map (fun i =>
        gOfRat (QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k))))))) :=
    qb1_gsum_congr _ _ _ (fun i _ =>
      qb2_gsum_gOfRat_map (fun k => sqMod (A i k)) (List.finRange 4))
  have s4 : gEq (qb1_gsum ((List.finRange 4).map (fun i =>
        gOfRat (QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k)))))))
      (gOfRat (QB1.qSum ((List.finRange 4).map (fun i =>
        QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k))))))) :=
    qb2_gsum_gOfRat_map (fun i => QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k))))
      (List.finRange 4)
  have s5 : qEq (QB1.qSum ((List.finRange 4).map (fun i =>
        QB1.qSum ((List.finRange 4).map (fun k => sqMod (A i k))))))
      (QB1.qSum (sqList A)) :=
    qb2_qSum_of_qSum (sqRows A)
  exact bt3_gEq_trans s0 (bt3_gEq_trans s1 (bt3_gEq_trans s2 (bt3_gEq_trans s3
    (bt3_gEq_trans s4 (qb2_gOfRat_congr s5)))))

/-! ### Hermiticity of the deviation and the vanishing of doubled shares -/

/-- The circular state is Hermitian. -/
theorem qb2_herm_rhoCirc : IsHerm4 rho_circ :=
  (hermB_iff rho_circ).mp (by decide)

/-- The conjugation of a Gaussian negation is the negation of the conjugation. -/
theorem qb2_gNeg_congr {x y : GaussianRat} (h : gEq x y) : gEq (gNeg x) (gNeg y) :=
  ⟨qEq_congr_neg h.1, qEq_congr_neg h.2⟩

/-- The difference of Gaussian shares is a congruence. -/
theorem qb2_gSub_congr {x x' y y' : GaussianRat} (h1 : gEq x x') (h2 : gEq y y') :
    gEq (gSub x y) (gSub x' y') :=
  bt3_gAdd_congr h1 (qb2_gNeg_congr h2)

/-- A difference of Hermitian matrices is Hermitian. -/
theorem qb2_herm_sub {A B : Mat4} (hA : IsHerm4 A) (hB : IsHerm4 B) : IsHerm4 (mSub A B) := by
  intro i j
  exact bt3_gEq_symm (bt3_gEq_trans (qb0_gConj_sub (A j i) (B j i))
    (qb2_gSub_congr (bt3_gEq_symm (hA i j)) (bt3_gEq_symm (hB i j))))

/-- The deviation of a Hermitian state is Hermitian. -/
theorem qb2_herm_deltaRho {rho : Mat4} (h : IsHerm4 rho) : IsHerm4 (deltaRho rho) :=
  qb2_herm_sub h qb2_herm_rhoCirc

/-- A Gaussian difference vanishes only when the two shares agree. -/
theorem qb2_gSub_eq_zero_iff {x y : GaussianRat} : gEq (gSub x y) gZero ↔ gEq x y := by
  constructor
  · intro h
    exact bt3_gSub_eq_of_zero x y h
  · intro h
    exact bt3_gEq_trans (bt3_gAdd_congr h (qb2_gNeg_congr (bt3_gEq_refl y)))
      ⟨qAdd_neg y.1, qAdd_neg y.2⟩

/-- A matrix difference vanishes only when the two matrices agree. -/
theorem qb2_mEq_sub_zero_iff (A B : Mat4) : mEq (mSub A B) (mZero 4) ↔ mEq A B :=
  ⟨fun h i j => (qb2_gSub_eq_zero_iff).mp (h i j),
   fun h i j => (qb2_gSub_eq_zero_iff).mpr (h i j)⟩

/-- A doubled share vanishes only when the share does. -/
theorem qb2_qMul_two_eq_zero {x : RatV3} : qEq (qMul qTwo x) qZero ↔ qEq x qZero := by
  constructor
  · intro h
    have hnum : (qMul qTwo x).num = 0 := (qEq_zero_iff _).mp h
    rw [qEq_zero_iff]
    dsimp only [qMul, qTwo] at hnum
    omega
  · intro h
    rw [qEq_zero_iff] at h ⊢
    dsimp only [qMul, qTwo]
    rw [h]
    simp

set_option maxHeartbeats 4000000 in
/-- The squared Hilbert-Schmidt norm is nonnegative and vanishes only at the zero
matrix; the second-order entropy is nonnegative and vanishes only at the circular
state. -/
theorem T_QB_2_1_hs_posdef : T_QB_2_1_hs_posdef_stmt := by
  unfold T_QB_2_1_hs_posdef_stmt
  have hkey : ∀ X : Mat4, IsHerm4 X →
      qEq (hsNormSq X) (QB1.qSum (sqList X)) := fun X hX => (qb2_trace_sq X hX).1
  constructor
  · intro X hX
    have hS := hkey X hX
    constructor
    · exact (qLe_congr (qEq_refl qZero) hS).mpr (qb2_sqList_nonneg X)
    · constructor
      · intro h0
        refine fun i j => ?_
        have hq : qEq (QB1.qSum (sqList X)) qZero := qEq_trans (qEq_symm hS) h0
        exact qb1_sqsum_zero (X i j).1 (X i j).2
          (qb2_sqList_eq_zero X hq i j)
      · intro h0
        have hz : mEq (mMul X X) (mZero 4) :=
          qb1_mEq_trans (qb0_mMul_congr h0 h0) (qb0_mMul_zero_l (mZero 4))
        have htr : gEq (tr4 (mMul X X)) gZero :=
          bt3_gEq_trans (qb1_tr4_congr hz) qb0_mTr_zero
        exact htr.1
  · intro rho hrho
    have hD : IsHerm4 (deltaRho rho) := qb2_herm_deltaRho hrho
    have hS := hkey (deltaRho rho) hD
    have hS0 : qLe qZero (hsNormSq (deltaRho rho)) :=
      (qLe_congr (qEq_refl qZero) hS).mpr (qb2_sqList_nonneg (deltaRho rho))
    constructor
    · exact qMul_nonneg qTwo (hsNormSq (deltaRho rho)) (by decide) hS0
    · constructor
      · intro h0
        have h1 : qEq (hsNormSq (deltaRho rho)) qZero := (qb2_qMul_two_eq_zero).mp h0
        have hq : qEq (QB1.qSum (sqList (deltaRho rho))) qZero :=
          qEq_trans (qEq_symm hS) h1
        have hz : mEq (deltaRho rho) (mZero 4) := fun i j =>
          qb1_sqsum_zero ((deltaRho rho) i j).1 ((deltaRho rho) i j).2
            (qb2_sqList_eq_zero (deltaRho rho) hq i j)
        exact (qb2_mEq_sub_zero_iff rho rho_circ).mp hz
      · intro h0
        have h1 : mEq (deltaRho rho) (mZero 4) :=
          (qb2_mEq_sub_zero_iff rho rho_circ).mpr h0
        have hz : mEq (mMul (deltaRho rho) (deltaRho rho)) (mZero 4) :=
          qb1_mEq_trans (qb0_mMul_congr h1 h1) (qb0_mMul_zero_l (mZero 4))
        have htr : gEq (tr4 (mMul (deltaRho rho) (deltaRho rho))) gZero :=
          bt3_gEq_trans (qb1_tr4_congr hz) qb0_mTr_zero
        exact (qb2_qMul_two_eq_zero).mpr htr.1

/-! ## The matrix kit of the unitary gauge step -/

/-- The finite sum of negated Gaussian shares is the negation of the sum. -/
theorem qb2_gsum_neg {α : Type} (f : α → GaussianRat) :
    ∀ L : List α, gEq (qb1_gsum (L.map (fun x => gNeg (f x))))
      (gNeg (qb1_gsum (L.map f)))
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    have hIH := qb2_gsum_neg f xs
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gNeg (f x))) hIH)
      (bt3_gEq_symm (qb0_gNeg_add (f x) (qb1_gsum (xs.map f))))

/-- A right negation passes through the product. -/
theorem qb2_mMul_neg_r (A B : Mat4) : mEq (mMul A (mNeg B)) (mNeg (mMul A B)) := by
  intro i j
  rw [qb1_mMul_entry A (mNeg B) i j]
  show gEq (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (gNeg (B k j)))))
    (gNeg (mMul A B i j))
  rw [qb1_mMul_entry A B i j]
  exact bt3_gEq_trans
    (qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_neg_r (A i k) (B k j)))
    (qb2_gsum_neg (fun k => gMul (A i k) (B k j)) (List.finRange 4))

/-- A left negation passes through the product. -/
theorem qb2_mMul_neg_l (A B : Mat4) : mEq (mMul (mNeg A) B) (mNeg (mMul A B)) := by
  intro i j
  rw [qb1_mMul_entry (mNeg A) B i j]
  show gEq (qb1_gsum ((List.finRange 4).map (fun k => gMul (gNeg (A i k)) (B k j))))
    (gNeg (mMul A B i j))
  rw [qb1_mMul_entry A B i j]
  exact bt3_gEq_trans
    (qb1_gsum_congr _ _ _ (fun k _ => bt3_gMul_neg_l (A i k) (B k j)))
    (qb2_gsum_neg (fun k => gMul (A i k) (B k j)) (List.finRange 4))

/-- A left difference distributes through the product. -/
theorem qb2_mMul_sub_l (A B C : Mat4) :
    mEq (mMul A (mSub B C)) (mSub (mMul A B) (mMul A C)) := by
  have h2 : mEq (mMul A (mSub B C)) (mAdd (mMul A B) (mMul A (mNeg C))) :=
    qb0_mMul_add_r A B (mNeg C)
  have h3 : mEq (mAdd (mMul A B) (mMul A (mNeg C)))
      (mAdd (mMul A B) (mNeg (mMul A C))) :=
    qb0_mAdd_congr (qb1_mEq_refl (mMul A B)) (qb2_mMul_neg_r A C)
  exact qb1_mEq_trans h2 h3

/-- A right difference distributes through the product. -/
theorem qb2_mMul_sub_r (A B C : Mat4) :
    mEq (mMul (mSub A B) C) (mSub (mMul A C) (mMul B C)) := by
  have h2 : mEq (mMul (mSub A B) C) (mAdd (mMul A C) (mMul (mNeg B) C)) :=
    qb0_mMul_add_l A (mNeg B) C
  have h3 : mEq (mAdd (mMul A C) (mMul (mNeg B) C))
      (mAdd (mMul A C) (mNeg (mMul B C))) :=
    qb0_mAdd_congr (qb1_mEq_refl (mMul A C)) (qb2_mMul_neg_l B C)
  exact qb1_mEq_trans h2 h3

/-- The squared Hilbert-Schmidt norm is a congruence of matrix equality. -/
theorem qb2_hsNormSq_congr {A B : Mat4} (h : mEq A B) : qEq (hsNormSq A) (hsNormSq B) :=
  (qb1_tr4_congr (qb0_mMul_congr h h)).1

set_option maxHeartbeats 4000000 in
/-- The second-order entropy is invariant under a unitary gauge step. -/
theorem T_QB_2_1_unitary_inv : T_QB_2_1_unitary_inv_stmt := by
  unfold T_QB_2_1_unitary_inv_stmt
  intro U rho hU hrho
  -- the circular state is a unitary invariant
  have hcirc : mEq (mMul (mMul U rho_circ) (dagger U)) rho_circ := by
    have c1 : mEq (mMul (mMul U rho_circ) (dagger U))
        (mMul (mScale gQuarter (mMul U I4)) (dagger U)) :=
      qb0_mMul_congr (qb0_mMul_scale_m_r gQuarter U I4) (qb1_mEq_refl (dagger U))
    have c2 : mEq (mMul (mScale gQuarter (mMul U I4)) (dagger U))
        (mMul (mScale gQuarter U) (dagger U)) :=
      qb0_mMul_congr (qb0_mScale_congr (bt3_gEq_refl gQuarter) (qb0_mMul_I4_r U))
        (qb1_mEq_refl (dagger U))
    have c3 : mEq (mMul (mScale gQuarter U) (dagger U))
        (mScale gQuarter (mMul U (dagger U))) :=
      qb0_mMul_scale_m_l gQuarter U (dagger U)
    have c4 : mEq (mScale gQuarter (mMul U (dagger U))) (mScale gQuarter I4) :=
      qb0_mScale_congr (bt3_gEq_refl gQuarter) hU.2
    exact qb1_mEq_trans c1 (qb1_mEq_trans c2 (qb1_mEq_trans c3 c4))
  -- the deviation of the gauge step is the gauge step of the deviation
  have hD' : mEq (deltaRho (gaugeStep U U rho)) (mMul (mMul U (deltaRho rho)) (dagger U)) := by
    have d1 : mEq (deltaRho (gaugeStep U U rho))
        (mSub (mMul (mMul U rho) (dagger U)) (mMul (mMul U rho_circ) (dagger U))) :=
      qb0_mSub_congr (qb1_mEq_refl _) (qb1_mEq_symm hcirc)
    have d2 : mEq (mSub (mMul (mMul U rho) (dagger U)) (mMul (mMul U rho_circ) (dagger U)))
        (mMul (mSub (mMul U rho) (mMul U rho_circ)) (dagger U)) :=
      qb1_mEq_symm (qb2_mMul_sub_r (mMul U rho) (mMul U rho_circ) (dagger U))
    have d3 : mEq (mMul (mSub (mMul U rho) (mMul U rho_circ)) (dagger U))
        (mMul (mMul U (mSub rho rho_circ)) (dagger U)) :=
      qb0_mMul_congr (qb1_mEq_symm (qb2_mMul_sub_l U rho rho_circ)) (qb1_mEq_refl (dagger U))
    exact qb1_mEq_trans d1 (qb1_mEq_trans d2 d3)
  -- the squared deviation of the gauge step has the trace of the squared deviation
  have hsq : mEq (mMul (mMul (mMul U (deltaRho rho)) (dagger U))
        (mMul (mMul U (deltaRho rho)) (dagger U)))
      (mMul (mMul U (mMul (deltaRho rho) (deltaRho rho))) (dagger U)) := by
    have s1 : mEq (mMul (mMul (mMul U (deltaRho rho)) (dagger U))
        (mMul (mMul U (deltaRho rho)) (dagger U)))
        (mMul (mMul U (deltaRho rho))
          (mMul (dagger U) (mMul (mMul U (deltaRho rho)) (dagger U)))) :=
      qb1_mMul_assoc (mMul U (deltaRho rho)) (dagger U)
        (mMul (mMul U (deltaRho rho)) (dagger U))
    have s2 : mEq (mMul (dagger U) (mMul (mMul U (deltaRho rho)) (dagger U)))
        (mMul (deltaRho rho) (dagger U)) := by
      have t1 : mEq (mMul (dagger U) (mMul (mMul U (deltaRho rho)) (dagger U)))
          (mMul (mMul (dagger U) (mMul U (deltaRho rho))) (dagger U)) :=
        qb1_mEq_symm (qb1_mMul_assoc (dagger U) (mMul U (deltaRho rho)) (dagger U))
      have t2 : mEq (mMul (dagger U) (mMul U (deltaRho rho)))
          (mMul (mMul (dagger U) U) (deltaRho rho)) :=
        qb1_mEq_symm (qb1_mMul_assoc (dagger U) U (deltaRho rho))
      have t3 : mEq (mMul (mMul (dagger U) U) (deltaRho rho))
          (mMul I4 (deltaRho rho)) :=
        qb0_mMul_congr hU.1 (qb1_mEq_refl (deltaRho rho))
      have t4 : mEq (mMul I4 (deltaRho rho)) (deltaRho rho) := qb0_mMul_I4_l _
      have u1 : mEq (mMul (dagger U) (mMul (mMul U (deltaRho rho)) (dagger U)))
          (mMul (deltaRho rho) (dagger U)) :=
        qb1_mEq_trans t1 (qb1_mEq_trans (qb0_mMul_congr t2 (qb1_mEq_refl (dagger U)))
          (qb1_mEq_trans (qb0_mMul_congr t3 (qb1_mEq_refl (dagger U)))
            (qb0_mMul_congr t4 (qb1_mEq_refl (dagger U)))))
      exact u1
    have s3 : mEq (mMul (mMul U (deltaRho rho)) (mMul (deltaRho rho) (dagger U)))
        (mMul (mMul (mMul U (deltaRho rho)) (deltaRho rho)) (dagger U)) :=
      qb1_mEq_symm (qb1_mMul_assoc (mMul U (deltaRho rho)) (deltaRho rho) (dagger U))
    have s4 : mEq (mMul (mMul (mMul U (deltaRho rho)) (deltaRho rho)) (dagger U))
        (mMul (mMul U (mMul (deltaRho rho) (deltaRho rho))) (dagger U)) :=
      qb0_mMul_congr (qb1_mMul_assoc U (deltaRho rho) (deltaRho rho))
        (qb1_mEq_refl (dagger U))
    exact qb1_mEq_trans s1 (qb1_mEq_trans
      (qb0_mMul_congr (qb1_mEq_refl (mMul U (deltaRho rho))) s2)
      (qb1_mEq_trans s3 s4))
  -- assemble
  have htr1 : gEq (tr4 (mMul (deltaRho (gaugeStep U U rho)) (deltaRho (gaugeStep U U rho))))
      (tr4 (mMul (mMul (mMul U (deltaRho rho)) (dagger U))
        (mMul (mMul U (deltaRho rho)) (dagger U)))) :=
    qb1_tr4_congr (qb0_mMul_congr hD' hD')
  have htr2 : gEq (tr4 (mMul (mMul (mMul U (deltaRho rho)) (dagger U))
        (mMul (mMul U (deltaRho rho)) (dagger U))))
      (tr4 (mMul (mMul U (mMul (deltaRho rho) (deltaRho rho))) (dagger U))) :=
    qb1_tr4_congr hsq
  have htr3 : gEq (tr4 (mMul (mMul U (mMul (deltaRho rho) (deltaRho rho))) (dagger U)))
      (tr4 (mMul (deltaRho rho) (deltaRho rho))) :=
    qb1_wilson_conj U (mMul (deltaRho rho) (deltaRho rho)) hU
  have hfin : qEq (hsNormSq (deltaRho (gaugeStep U U rho)))
      (hsNormSq (deltaRho rho)) :=
    (bt3_gEq_trans htr1 (bt3_gEq_trans htr2 htr3)).1
  exact qEq_congr_mul (qEq_refl qTwo) hfin

/-! ## T.QB.2.2 — the traceless quadratic correction and the sector -/

/-- The conjugation fixes the real Gaussian shares. -/
theorem qb2_gConj_gOfRat (c : RatV3) : gEq (gConj (gOfRat c)) (gOfRat c) :=
  ⟨qEq_refl _, by
    show qEq (qNeg qZero) qZero
    decide⟩

/-- The product of two real Gaussian shares is the real product. -/
theorem qb2_gMul_gOfRat (a b : RatV3) : gEq (gMul (gOfRat a) (gOfRat b)) (gOfRat (qMul a b)) := by
  refine ⟨?_, ?_⟩
  · show qEq (qSub (qMul a b) (qMul qZero qZero)) (qMul a b)
    have hy : qEq (qMul qZero qZero) qZero :=
      qEq_trans (qMul_comm qZero qZero) (qMul_zero qZero)
    exact qEq_trans (qEq_congr_add (qEq_refl _) (qEq_congr_neg hy)) (qAdd_zero _)
  · show qEq (qAdd (qMul a qZero) (qMul qZero b)) qZero
    exact qEq_trans (qEq_congr_add (qMul_zero a) (qEq_refl _))
      (qEq_trans (qZero_add _) (qEq_trans (qMul_comm qZero b) (qMul_zero b)))

/-- A real Gaussian share vanishes only when the share does. -/
theorem qb2_gEq_gOfRat_zero {a : RatV3} : gEq (gOfRat a) gZero ↔ qEq a qZero :=
  ⟨fun h => h.1, fun h => ⟨h, qEq_refl qZero⟩⟩

/-- Real scaling preserves hermiticity. -/
theorem qb2_herm_scale_real (c : RatV3) {A : Mat4} (hA : IsHerm4 A) :
    IsHerm4 (mScale (gOfRat c) A) := by
  intro i j
  exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gOfRat c)) (hA i j))
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_symm (qb2_gConj_gOfRat c)) (bt3_gEq_refl _))
      (bt3_gEq_symm (qb0_gConj_mul (gOfRat c) (A j i))))

/-- The identity matrix is Hermitian. -/
theorem qb2_herm_E0 : IsHerm4 E0 := (hermB_iff E0).mp (by decide)

/-- The square of a Hermitian matrix is Hermitian. -/
theorem qb2_herm_sq {A : Mat4} (hA : IsHerm4 A) : IsHerm4 (mMul A A) := by
  intro i j
  rw [qb1_mMul_entry A A i j]
  show gEq (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (A k j))))
    (gConj (mMul A A j i))
  rw [qb1_mMul_entry A A j i]
  exact bt3_gEq_trans
    (qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gEq_symm (bt3_gEq_trans (qb0_gConj_mul (A j k) (A k i))
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_symm (qb2_herm_symm hA j k))
          (bt3_gEq_symm (qb2_herm_symm hA k i)))
          (bt3_gMul_comm_l (A k j) (A i k))))))
    (bt3_gEq_symm (qb2_gsum_conj (fun k => gMul (A j k) (A k i)) (List.finRange 4)))

/-- The trace of a negated matrix is the negation of the trace. -/
theorem qb2_mTr_neg (A : Mat4) : gEq (mTr (mNeg A)) (gNeg (mTr A)) := by
  show gEq (tr4 (mNeg A)) (gNeg (tr4 A))
  rw [qb1_tr4_entry (mNeg A), qb1_tr4_entry A]
  exact qb2_gsum_neg (fun i => A i i) (List.finRange 4)

/-- The trace of the identity matrix. -/
theorem qb2_tr_E0 : gEq (tr4 E0) (gOfRat (qOfInt (4 : Int))) := by decide

/-- The trace of a matrix difference. -/
theorem qb2_mTr_sub (A B : Mat4) : gEq (mTr (mSub A B)) (gAdd (mTr A) (gNeg (mTr B))) :=
  bt3_gEq_trans (qb0_mTr_add A (mNeg B))
    (bt3_gAdd_congr (bt3_gEq_refl (mTr A)) (qb2_mTr_neg B))

/-- The trace of the square of a Hermitian matrix is the real part of the squared
Hilbert-Schmidt norm. -/
theorem qb2_trace_sq_real (A : Mat4) (hA : IsHerm4 A) :
    gEq (tr4 (mMul A A)) (gOfRat (hsNormSq A)) :=
  bt3_gEq_trans (qb2_trace_sq A hA)
    (qb2_gOfRat_congr (qEq_symm (qb2_trace_sq A hA).1))

/-- The unit scale is the identity of the matrix algebra. -/
theorem qb2_mScale_one (X : Mat4) : mEq (mScale (gOfRat qOne) X) X := by
  intro i j
  exact bt3_gMul_one_l (X i j)

/-- The swap conjugation reverses a negation. -/
theorem qb2_Sop_neg (A : Mat4) : mEq (S_op (mNeg A)) (mNeg (S_op A)) :=
  qb1_mEq_trans (qb0_mMul_congr (qb2_mMul_neg_r S_mat A) (qb1_mEq_refl S_mat))
    (qb2_mMul_neg_l (mMul S_mat A) S_mat)

/-- The twist conjugation reverses a negation. -/
theorem qb2_Top_neg (A : Mat4) : mEq (T_op (mNeg A)) (mNeg (T_op A)) :=
  qb1_mEq_trans (qb0_mMul_congr (qb2_mMul_neg_r qTwist4 (mTranspose A)) (qb1_mEq_refl qTwist4))
    (qb2_mMul_neg_l (mMul qTwist4 (mTranspose A)) qTwist4)

/-- The swap conjugation preserves a difference. -/
theorem qb2_Sop_sub (A B : Mat4) : mEq (S_op (mSub A B)) (mSub (S_op A) (S_op B)) :=
  qb1_mEq_trans (qb0_S_op_add A (mNeg B))
    (qb0_mAdd_congr (qb1_mEq_refl (S_op A)) (qb2_Sop_neg B))

/-- The twist conjugation preserves a difference. -/
theorem qb2_Top_sub (A B : Mat4) : mEq (T_op (mSub A B)) (mSub (T_op A) (T_op B)) :=
  qb1_mEq_trans (qb0_T_op_add A (mNeg B))
    (qb0_mAdd_congr (qb1_mEq_refl (T_op A)) (qb2_Top_neg B))

/-- The swap conjugation is multiplicative. -/
theorem qb2_Sop_mul (A B : Mat4) : mEq (S_op (mMul A B)) (mMul (S_op A) (S_op B)) := by
  have hS : mEq (mMul S_mat S_mat) I4 := T_BT_3_3_S_sq
  have u1 : mEq (mMul (mMul S_mat S_mat) B) (mMul I4 B) :=
    qb0_mMul_congr hS (qb1_mEq_refl B)
  have u2 : mEq (mMul (mMul S_mat S_mat) B) B :=
    qb1_mEq_trans u1 (qb0_mMul_I4_l B)
  have u3 : mEq (mMul (mMul S_mat S_mat) B) (mMul S_mat (mMul S_mat B)) :=
    qb1_mMul_assoc S_mat S_mat B
  have hB : mEq B (mMul S_mat (mMul S_mat B)) :=
    qb1_mEq_trans (qb1_mEq_symm u2) u3
  have t1 : mEq (S_op (mMul A B)) (mMul (mMul (mMul S_mat A) B) S_mat) :=
    qb0_mMul_congr (qb1_mEq_symm (qb1_mMul_assoc S_mat A B)) (qb1_mEq_refl S_mat)
  have t2 : mEq (mMul (mMul (mMul S_mat A) B) S_mat)
      (mMul (mMul (mMul S_mat A) (mMul S_mat (mMul S_mat B))) S_mat) :=
    qb0_mMul_congr (qb0_mMul_congr (qb1_mEq_refl (mMul S_mat A)) hB)
      (qb1_mEq_refl S_mat)
  have v1 : mEq (mMul (mMul (mMul S_mat A) S_mat) (mMul (mMul S_mat B) S_mat))
      (mMul (mMul S_mat A) (mMul S_mat (mMul (mMul S_mat B) S_mat))) :=
    qb1_mMul_assoc (mMul S_mat A) S_mat (mMul (mMul S_mat B) S_mat)
  have v2 : mEq (mMul (mMul S_mat A) (mMul S_mat (mMul (mMul S_mat B) S_mat)))
      (mMul (mMul S_mat A) (mMul (mMul S_mat (mMul S_mat B)) S_mat)) :=
    qb0_mMul_congr (qb1_mEq_refl (mMul S_mat A))
      (qb1_mEq_symm (qb1_mMul_assoc S_mat (mMul S_mat B) S_mat))
  have v3 : mEq (mMul (mMul S_mat A) (mMul (mMul S_mat (mMul S_mat B)) S_mat))
      (mMul (mMul (mMul S_mat A) (mMul S_mat (mMul S_mat B))) S_mat) :=
    qb1_mEq_symm (qb1_mMul_assoc (mMul S_mat A) (mMul S_mat (mMul S_mat B)) S_mat)
  have t3 : mEq (mMul (mMul (mMul S_mat A) (mMul S_mat (mMul S_mat B))) S_mat)
      (mMul (mMul (mMul S_mat A) S_mat) (mMul (mMul S_mat B) S_mat)) :=
    qb1_mEq_symm (qb1_mEq_trans v1 (qb1_mEq_trans v2 v3))
  exact qb1_mEq_trans t1 (qb1_mEq_trans t2 t3)

/-- The swap conjugation fixes the identity matrix. -/
theorem qb2_Sop_E0 : mEq (S_op E0) E0 := (mEqB_iff (S_op E0) E0).mp (by decide)

/-- The twist conjugation fixes the identity matrix. -/
theorem qb2_Top_E0 : mEq (T_op E0) E0 := (mEqB_iff (T_op E0) E0).mp (by decide)

/-- The twist conjugation squares in the product order. -/
theorem qb2_Top_sq (d : Mat4) : mEq (T_op (mMul d d)) (mMul (T_op d) (T_op d)) :=
  T_BT_3_3_Top_antimult d d

/-- The quadratic correction of a Hermitian matrix is Hermitian and traceless. -/
theorem qb2_quad_traceless (d : Mat4) (hd : IsHerm4 d) :
    IsHerm4 (quadTraceless d) ∧ gEq (tr4 (quadTraceless d)) gZero := by
  have hc : qEq (qMul (qMul qQuarter (hsNormSq d)) (qOfInt (4 : Int))) (hsNormSq d) := by
    have h4 : qEq (qMul qQuarter (qOfInt (4 : Int))) qOne := by decide
    have hcomm : qEq (qMul (qMul qQuarter (hsNormSq d)) (qOfInt (4 : Int)))
        (qMul (qMul (hsNormSq d) qQuarter) (qOfInt (4 : Int))) :=
      qEq_congr_mul (qMul_comm qQuarter (hsNormSq d)) (qEq_refl _)
    exact qEq_trans hcomm
      (qEq_trans (qMul_assoc (hsNormSq d) qQuarter (qOfInt (4 : Int)))
        (qEq_trans (qEq_congr_mul (qEq_refl (hsNormSq d)) h4) (qMul_one (hsNormSq d))))
  constructor
  · exact qb2_herm_sub (qb2_herm_sq hd)
      (qb2_herm_scale_real (qMul qQuarter (hsNormSq d)) qb2_herm_E0)
  · have ht := qb2_trace_sq_real d hd
    have htr : gEq (tr4 (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0))
        (gOfRat (hsNormSq d)) :=
      bt3_gEq_trans (qb0_mTr_scale (gOfRat (qMul qQuarter (hsNormSq d))) E0)
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) qb2_tr_E0)
          (bt3_gEq_trans (qb2_gMul_gOfRat _ _) (qb2_gOfRat_congr hc)))
    exact bt3_gEq_trans
      (qb2_mTr_sub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0))
      (bt3_gEq_trans (bt3_gAdd_congr ht (bt3_gNeg_congr htr))
        ⟨qAdd_neg (hsNormSq d), qAdd_neg qZero⟩)

set_option maxHeartbeats 4000000 in
/-- The correction is Hermitian and traceless, the second-order step preserves both,
and a sector direction squares into the even-even sector. -/
theorem T_QB_2_2_quad_sector : T_QB_2_2_quad_sector_stmt := by
  unfold T_QB_2_2_quad_sector_stmt
  refine ⟨fun d hd => qb2_quad_traceless d hd, ?_, ?_⟩
  · intro gamma d hd
    constructor
    · exact qb2_herm_sub (qb2_herm_scale_real (thermC gamma) hd)
        (qb2_herm_scale_real (thermD gamma) (qb2_quad_traceless d hd).1)
    · intro htr
      have h1 : gEq (tr4 (mScale (gOfRat (thermC gamma)) d))
          (gMul (gOfRat (thermC gamma)) (tr4 d)) := qb0_mTr_scale _ d
      have h4 : gEq (tr4 (mScale (gOfRat (thermC gamma)) d)) gZero :=
        bt3_gEq_trans h1
          (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) htr) (bt3_gMul_zero_r _))
      have h2 : gEq (tr4 (mScale (gOfRat (thermD gamma)) (quadTraceless d)))
          (gMul (gOfRat (thermD gamma)) (tr4 (quadTraceless d))) := qb0_mTr_scale _ _
      have h3 : gEq (tr4 (mScale (gOfRat (thermD gamma)) (quadTraceless d))) gZero :=
        bt3_gEq_trans h2
          (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (qb2_quad_traceless d hd).2)
            (bt3_gMul_zero_r _))
      exact bt3_gEq_trans
        (qb2_mTr_sub (mScale (gOfRat (thermC gamma)) d)
          (mScale (gOfRat (thermD gamma)) (quadTraceless d)))
        (bt3_gEq_trans (bt3_gAdd_congr h4 (bt3_gNeg_congr h3))
          ⟨qAdd_neg qZero, qAdd_neg qZero⟩)
  · intro s t d hs ht hsec
    obtain ⟨hd, hS, hT⟩ := hsec
    have hs2 : qEq (qMul s s) qOne := by
      rcases hs with h | h
      · exact qEq_trans (qEq_congr_mul h h) (by decide)
      · exact qEq_trans (qEq_congr_mul h h) (by decide)
    have ht2 : qEq (qMul t t) qOne := by
      rcases ht with h | h
      · exact qEq_trans (qEq_congr_mul h h) (by decide)
      · exact qEq_trans (qEq_congr_mul h h) (by decide)
    have hsigS : gEq (gMul (gOfRat s) (gOfRat s)) (gOfRat qOne) :=
      bt3_gEq_trans (qb2_gMul_gOfRat s s) (qb2_gOfRat_congr hs2)
    have hsigT : gEq (gMul (gOfRat t) (gOfRat t)) (gOfRat qOne) :=
      bt3_gEq_trans (qb2_gMul_gOfRat t t) (qb2_gOfRat_congr ht2)
    have hSq : mEq (S_op (mMul d d)) (mMul d d) :=
      qb1_mEq_trans (qb2_Sop_mul d d)
        (qb1_mEq_trans (qb0_mMul_congr hS hS)
          (qb1_mEq_trans (qb0_mMul_scale_scale (gOfRat s) (gOfRat s) d d)
            (qb1_mEq_trans (qb0_mScale_congr hsigS (qb1_mEq_refl _))
              (qb2_mScale_one (mMul d d)))))
    have hTq : mEq (T_op (mMul d d)) (mMul d d) :=
      qb1_mEq_trans (qb2_Top_sq d)
        (qb1_mEq_trans (qb0_mMul_congr hT hT)
          (qb1_mEq_trans (qb0_mMul_scale_scale (gOfRat t) (gOfRat t) d d)
            (qb1_mEq_trans (qb0_mScale_congr hsigT (qb1_mEq_refl _))
              (qb2_mScale_one (mMul d d)))))
    constructor
    · exact ⟨qb2_herm_sq hd, qb1_mEq_trans hSq (qb1_mEq_symm (qb2_mScale_one (mMul d d))),
        qb1_mEq_trans hTq (qb1_mEq_symm (qb2_mScale_one (mMul d d)))⟩
    · have e1 : mEq (S_op (quadTraceless d))
          (mSub (S_op (mMul d d)) (S_op (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0))) :=
        qb2_Sop_sub _ _
      have e2 : mEq (mSub (S_op (mMul d d)) (S_op (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0)))
          (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) (S_op E0))) :=
        qb0_mSub_congr hSq (qb0_S_op_scale _ _)
      have e3 : mEq (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) (S_op E0)))
          (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0)) :=
        qb0_mSub_congr (qb1_mEq_refl _) (qb0_mScale_congr (bt3_gEq_refl _) qb2_Sop_E0)
      have f1 : mEq (T_op (quadTraceless d))
          (mSub (T_op (mMul d d)) (T_op (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0))) :=
        qb2_Top_sub _ _
      have f2 : mEq (mSub (T_op (mMul d d)) (T_op (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0)))
          (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) (T_op E0))) :=
        qb0_mSub_congr hTq (qb0_T_op_scale _ _)
      have f3 : mEq (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) (T_op E0)))
          (mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0)) :=
        qb0_mSub_congr (qb1_mEq_refl _) (qb0_mScale_congr (bt3_gEq_refl _) qb2_Top_E0)
      refine ⟨(qb2_quad_traceless d hd).1, ?_, ?_⟩
      · exact qb1_mEq_trans e1 (qb1_mEq_trans e2 (qb1_mEq_trans e3
          (qb1_mEq_symm (qb2_mScale_one (quadTraceless d)))))
      · exact qb1_mEq_trans f1 (qb1_mEq_trans f2 (qb1_mEq_trans f3
          (qb1_mEq_symm (qb2_mScale_one (quadTraceless d)))))

/-- The real part of a real multiple is the multiple of the real part. -/
theorem qb2_gRe_gMul_real (c : RatV3) (z : GaussianRat) :
    qEq (gRe (gMul (gOfRat c) z)) (qMul c (gRe z)) := by
  show qEq (qSub (qMul c z.1) (qMul qZero z.2)) (qMul c z.1)
  have h1 : qEq (qMul qZero z.2) qZero := qEq_trans (qMul_comm qZero z.2) (qMul_zero z.2)
  have h2 : qEq (qNeg (qMul qZero z.2)) qZero :=
    qEq_trans (qEq_congr_neg h1) (by decide : qEq (qNeg qZero) qZero)
  exact qEq_trans (qEq_congr_add (qEq_refl _) h2) (qAdd_zero _)

/-- The deviation of the circular state plus an increment is the increment. -/
theorem qb2_deltaRho_add (S : Mat4) : mEq (deltaRho (mAdd rho_circ S)) S := by
  intro i j
  have hz : gEq (gAdd (rho_circ i j) (gNeg (rho_circ i j))) gZero :=
    ⟨qAdd_neg (rho_circ i j).1, qAdd_neg (rho_circ i j).2⟩
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l (rho_circ i j) (S i j))
      (bt3_gEq_refl (gNeg (rho_circ i j))))
    (bt3_gEq_trans (bt3_gAdd_assoc_l (S i j) (rho_circ i j) (gNeg (rho_circ i j)))
      (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (S i j)) hz)
        (bt3_gAdd_zero_r (S i j))))

/-- The indexed term of the Pauli-15 table. -/
def pauliTerm (r : Fin 15 -> RatV3) (k l : Fin 15) : RatV3 :=
  qMul (qMul (r k) (r l))
    (qMul qFour (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l))))

/-- Gaussian equality is transitive. -/
theorem qb2_gEq_trans {a b c : GaussianRat} (h1 : gEq a b) (h2 : gEq b c) : gEq a c :=
  ⟨qEq_trans h1.1 h2.1, qEq_trans h1.2 h2.2⟩

/-- A matrix sum distributes on the left of a product. -/
theorem qb2_mSum_mul_l (B : Mat4) : ∀ L : List Mat4,
    mEq (mMul (mSum 4 L) B) (mSum 4 (L.map (fun A => mMul A B)))
  | [] => qb0_mMul_zero_l B
  | A :: rest => by
    have hIH := qb2_mSum_mul_l B rest
    exact fun i j => qb2_gEq_trans ((qb0_mMul_add_l A (mSum 4 rest) B) i j)
      (bt3_gAdd_congr (bt3_gEq_refl _) (hIH i j))

/-- A matrix sum distributes on the right of a product. -/
theorem qb2_mSum_mul_r (B : Mat4) : ∀ L : List Mat4,
    mEq (mMul B (mSum 4 L)) (mSum 4 (L.map (fun A => mMul B A)))
  | [] => qb0_mMul_zero_r B
  | A :: rest => by
    have hIH := qb2_mSum_mul_r B rest
    exact fun i j => qb2_gEq_trans ((qb0_mMul_add_r B A (mSum 4 rest)) i j)
      (bt3_gAdd_congr (bt3_gEq_refl _) (hIH i j))

/-- The trace of a matrix sum is the sum of the traces. -/
theorem qb2_mTr_mSum : ∀ L : List Mat4,
    gEq (mTr (mSum 4 L)) (qb1_gsum (L.map mTr))
  | [] => bt3_gEq_refl gZero
  | A :: rest => by
    have hIH := qb2_mTr_mSum rest
    exact qb2_gEq_trans (qb0_mTr_add A (mSum 4 rest))
      (bt3_gAdd_congr (bt3_gEq_refl (mTr A)) hIH)

/-- A finite sum of vanishing shares vanishes. -/
theorem qb2_qSum_zero_of : ∀ L : List RatV3, (∀ x ∈ L, qEq x qZero) →
    qEq (QB1.qSum L) qZero
  | [], _ => qEq_refl qZero
  | a :: as, h => by
    have ha : qEq a qZero := h a List.mem_cons_self
    have has : ∀ y ∈ as, qEq y qZero := fun y hy => h y (List.mem_cons_of_mem a hy)
    exact qEq_trans (qEq_congr_add ha (qb2_qSum_zero_of as has))
      (qEq_trans (qZero_add _) (qEq_refl _))

/-- A finite sum whose only nonzero term sits at one index is that term. -/
theorem qb2_qSum_single {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f : α → RatV3) (k : α)
    (hk : k ∈ L) (hz : ∀ l ∈ L, l ≠ k → qEq (f l) qZero) :
    qEq (QB1.qSum (L.map f)) (f k) := by
  induction L with
  | nil => exact absurd hk (by simp)
  | cons x xs ih =>
    obtain ⟨hxnot, hndTail⟩ := List.nodup_cons.mp hnd
    by_cases hkx : k = x
    · subst hkx
      have hrest : qEq (QB1.qSum (xs.map f)) qZero :=
        qb2_qSum_zero_of _ (fun y hy => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
          exact hz l (List.mem_cons_of_mem k hl) (fun h => hxnot (h ▸ hl)))
      exact qEq_trans (qEq_congr_add (qEq_refl _) hrest) (qAdd_zero _)
    · have hkxs : k ∈ xs := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h hkx
        · exact h
      have hx0 : qEq (f x) qZero := hz x List.mem_cons_self (fun h => hkx h.symm)
      have hzx : ∀ l ∈ xs, l ≠ k → qEq (f l) qZero :=
        fun l hl => hz l (List.mem_cons_of_mem x hl)
      exact qEq_trans (qEq_congr_add hx0 (ih hndTail hkxs hzx))
        (qEq_trans (qZero_add _) (qEq_refl _))

/-- The Pauli index pair is injective. -/
theorem qb2_pauli_pair_inj {k l : Fin 15} (h1 : pauliMu k = pauliMu l)
    (h2 : pauliNu k = pauliNu l) : k = l := by
  have e1 : (k.val + 1) / 4 = (l.val + 1) / 4 := by
    have h := congrArg Fin.val h1
    simpa only [pauliMu] using h
  have e2 : (k.val + 1) % 4 = (l.val + 1) % 4 := by
    have h := congrArg Fin.val h2
    simpa only [pauliNu] using h
  have d1 : 4 * ((k.val + 1) / 4) + (k.val + 1) % 4 = k.val + 1 := Nat.div_add_mod (k.val + 1) 4
  have d2 : 4 * ((l.val + 1) / 4) + (l.val + 1) % 4 = l.val + 1 := Nat.div_add_mod (l.val + 1) 4
  exact Fin.ext (by omega)

/-- The Pauli-15 directions are trace orthogonal. -/
theorem qb2_pauli_orth15 (k l : Fin 15) :
    gEq (tr4 (mMul (pauliP k) (pauliP l)))
      (gOfRat (qMul (qMul qFour (dlt (pauliMu k) (pauliMu l))) (dlt (pauliNu k) (pauliNu l)))) :=
  T_BT_3_3_pauli_trace_orth (pauliMu k) (pauliNu k) (pauliMu l) (pauliNu l)

/-- The row of the Pauli-15 table collapses onto four copies of the diagonal. -/
theorem qb2_pauli_row (r : Fin 15 -> RatV3) (k : Fin 15) :
    qEq (QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l)))
      (qMul qFour (qMul (r k) (r k))) := by
  refine qEq_trans (qb2_qSum_single (List.finRange 15) (List.nodup_finRange 15)
    (fun l => pauliTerm r k l) k (List.mem_finRange k) ?_) ?_
  · intro l _ hne
    have hpair : ¬ (pauliMu k = pauliMu l ∧ pauliNu k = pauliNu l) :=
      fun h => hne (qb2_pauli_pair_inj h.1 h.2).symm
    have hz : qEq (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l))) qZero := by
      by_cases h1 : pauliMu k = pauliMu l
      · have h2 : pauliNu k ≠ pauliNu l := fun h2 => hpair ⟨h1, h2⟩
        have hz2 : qEq (dlt (pauliNu k) (pauliNu l)) qZero := by
          dsimp only [dlt]
          rw [ite_eq_right h2]
        exact qEq_trans (qEq_congr_mul (qEq_refl _) hz2) (qMul_zero _)
      · have hz1 : qEq (dlt (pauliMu k) (pauliMu l)) qZero := by
          dsimp only [dlt]
          rw [ite_eq_right h1]
        exact qEq_trans (qEq_congr_mul hz1 (qEq_refl _))
          (qEq_trans (qMul_comm qZero _) (qMul_zero _))
    exact qEq_trans (qEq_congr_mul (qEq_refl _) (qEq_congr_mul (qEq_refl _) hz))
      (qEq_trans (qEq_congr_mul (qEq_refl _) (qMul_zero _)) (qMul_zero _))
  · show qEq (pauliTerm r k k) (qMul qFour (qMul (r k) (r k)))
    have hd : qEq (qMul (dlt (pauliMu k) (pauliMu k)) (dlt (pauliNu k) (pauliNu k))) qOne := by
      dsimp only [dlt]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      decide
    have h1 : qEq (pauliTerm r k k)
        (qMul (qMul (r k) (r k)) (qMul qFour qOne)) :=
      qEq_congr_mul (qEq_refl _) (qEq_congr_mul (qEq_refl _) hd)
    exact qEq_trans h1
      (qEq_trans (qEq_congr_mul (qEq_refl _) (qMul_one qFour)) (qMul_comm _ _))

/-- Two successive maps of a Gaussian sum compose. -/
theorem qb2_gsum_map_map {α β : Type} (g : β → GaussianRat) (f : α → β) :
    ∀ l : List α, gEq (qb1_gsum ((l.map f).map g)) (qb1_gsum (l.map (fun x => g (f x))))
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    have hIH := qb2_gsum_map_map g f xs
    exact bt3_gAdd_congr (bt3_gEq_refl (g (f x))) hIH

/-- Two successive maps of a share sum compose. -/
theorem qb2_qSum_map_map {α β : Type} (g : β → RatV3) (f : α → β) :
    ∀ l : List α, qEq (QB1.qSum ((l.map f).map g)) (QB1.qSum (l.map (fun x => g (f x))))
  | [] => qEq_refl qZero
  | x :: xs => by
    have hIH := qb2_qSum_map_map g f xs
    exact qEq_congr_add (qEq_refl (g (f x))) hIH

/-- The term of the Pauli-15 table is the trace of a product of two directions. -/
theorem qb2_pauli_entry (r : Fin 15 -> RatV3) (k l : Fin 15) :
    gEq (mTr (mMul (mScale (gOfRat (r k)) (pauliP k)) (mScale (gOfRat (r l)) (pauliP l))))
      (gOfRat (pauliTerm r k l)) := by
  have h1 : gEq (mTr (mMul (mScale (gOfRat (r k)) (pauliP k)) (mScale (gOfRat (r l)) (pauliP l))))
      (gMul (gMul (gOfRat (r k)) (gOfRat (r l))) (tr4 (mMul (pauliP k) (pauliP l)))) :=
    qb2_gEq_trans
      (qb1_tr4_congr (qb0_mMul_scale_scale (gOfRat (r k)) (gOfRat (r l)) (pauliP k) (pauliP l)))
      (qb0_mTr_scale (gMul (gOfRat (r k)) (gOfRat (r l))) (mMul (pauliP k) (pauliP l)))
  have h2 : gEq (tr4 (mMul (pauliP k) (pauliP l)))
      (gOfRat (qMul qFour (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l))))) :=
    qb2_gEq_trans (qb2_pauli_orth15 k l)
      (qb2_gOfRat_congr (qMul_assoc qFour (dlt (pauliMu k) (pauliMu l))
        (dlt (pauliNu k) (pauliNu l))))
  have h3 : gEq (gMul (gMul (gOfRat (r k)) (gOfRat (r l))) (tr4 (mMul (pauliP k) (pauliP l))))
      (gMul (gOfRat (qMul (r k) (r l)))
        (gOfRat (qMul qFour (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l)))))) :=
    bt3_gMul_congr (qb2_gMul_gOfRat (r k) (r l)) h2
  have h4 : gEq (gMul (gOfRat (qMul (r k) (r l)))
        (gOfRat (qMul qFour (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l))))))
      (gOfRat (pauliTerm r k l)) :=
    qb2_gMul_gOfRat (qMul (r k) (r l))
      (qMul qFour (qMul (dlt (pauliMu k) (pauliMu l)) (dlt (pauliNu k) (pauliNu l))))
  have h5 : gEq (gMul (gMul (gOfRat (r k)) (gOfRat (r l)))
        (tr4 (mMul (pauliP k) (pauliP l)))) (gOfRat (pauliTerm r k l)) :=
    qb2_gEq_trans h3 h4
  exact qb2_gEq_trans h1 h5

set_option maxHeartbeats 4000000 in
/-- The trace of the square of a Pauli-15 combination is four copies of the squared
coefficient norm. -/
theorem qb2_pauli_trace (r : Fin 15 -> RatV3) :
    gEq (tr4 (mMul
        (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
        (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))))
      (gOfRat (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k)))))) := by
  have s1 : gEq (tr4 (mMul
        (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
        (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))))
      (qb1_gsum ((List.finRange 15).map (fun k =>
        mTr (mMul (mScale (gOfRat (r k)) (pauliP k))
          (mSum 4 ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k')))))))) :=
    qb2_gEq_trans
      (qb1_tr4_congr (qb2_mSum_mul_l _ ((List.finRange 15).map
        (fun k => mScale (gOfRat (r k)) (pauliP k)))))
      (qb2_gEq_trans
        (qb2_mTr_mSum ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k)) |> List.map (fun A =>
            mMul A (mSum 4 ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k')))))))
        (qb2_gsum_map_map (fun A => mTr (mMul A
          (mSum 4 ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k'))))))
          (fun k => mScale (gOfRat (r k)) (pauliP k)) (List.finRange 15)))
  have s2 : gEq (qb1_gsum ((List.finRange 15).map (fun k =>
        mTr (mMul (mScale (gOfRat (r k)) (pauliP k))
          (mSum 4 ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k'))))))))
      (qb1_gsum ((List.finRange 15).map (fun k =>
        qb1_gsum ((List.finRange 15).map (fun l => mTr (mMul
          (mScale (gOfRat (r k)) (pauliP k)) (mScale (gOfRat (r l)) (pauliP l)))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      qb2_gEq_trans
        (qb1_tr4_congr (qb2_mSum_mul_r (mScale (gOfRat (r k)) (pauliP k))
          ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k')))))
        (qb2_gEq_trans
          (qb2_mTr_mSum ((List.finRange 15).map (fun k' => mScale (gOfRat (r k')) (pauliP k'))
            |> List.map (fun A => mMul (mScale (gOfRat (r k)) (pauliP k)) A)))
          (qb2_gsum_map_map (fun A => mTr (mMul (mScale (gOfRat (r k)) (pauliP k)) A))
            (fun l => mScale (gOfRat (r l)) (pauliP l)) (List.finRange 15))))
  have s3 : gEq (qb1_gsum ((List.finRange 15).map (fun k =>
        qb1_gsum ((List.finRange 15).map (fun l => mTr (mMul
          (mScale (gOfRat (r k)) (pauliP k)) (mScale (gOfRat (r l)) (pauliP l))))))))
      (qb1_gsum ((List.finRange 15).map (fun k =>
        qb1_gsum ((List.finRange 15).map (fun l => gOfRat (pauliTerm r k l)))))) :=
    qb1_gsum_congr _ _ _ (fun k _ => qb1_gsum_congr _ _ _
      (fun l _ => qb2_pauli_entry r k l))
  have s4 : gEq (qb1_gsum ((List.finRange 15).map (fun k =>
        qb1_gsum ((List.finRange 15).map (fun l => gOfRat (pauliTerm r k l))))))
      (qb1_gsum ((List.finRange 15).map (fun k =>
        gOfRat (QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l)))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      qb2_gsum_gOfRat_map (fun l => pauliTerm r k l) (List.finRange 15))
  have s5 : gEq (qb1_gsum ((List.finRange 15).map (fun k =>
        gOfRat (QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l))))))
      (gOfRat (QB1.qSum ((List.finRange 15).map (fun k =>
        QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l)))))) :=
    qb2_gsum_gOfRat_map (fun k => QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l)))
      (List.finRange 15)
  have s6 : qEq (QB1.qSum ((List.finRange 15).map (fun k =>
        QB1.qSum ((List.finRange 15).map (fun l => pauliTerm r k l)))))
      (QB1.qSum ((List.finRange 15).map (fun k => qMul qFour (qMul (r k) (r k))))) :=
    qb1_qSum_congr _ _ _ (fun k _ => qb2_pauli_row r k)
  have s7 : qEq (QB1.qSum ((List.finRange 15).map (fun k => qMul qFour (qMul (r k) (r k)))))
      (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) :=
    qb1_qSum_map_mul qFour (List.finRange 15) (fun k => qMul (r k) (r k))
  have u1 := qb2_gEq_trans s1 s2
  have u2 := qb2_gEq_trans u1 s3
  have u3 := qb2_gEq_trans u2 s4
  have u4 := qb2_gEq_trans u3 s5
  exact qb2_gEq_trans u4 (qb2_gOfRat_congr (qEq_trans s6 s7))

set_option maxHeartbeats 4000000 in
/-- The Pauli-15 trace law: the squared norm of a Pauli combination is a quarter of
the squared coefficient vector, its entropy is half of it, and the quadratic
variance is eight times the entropy. -/
theorem T_QB_2_1_pauli_norm : T_QB_2_1_pauli_norm_stmt := by
  unfold T_QB_2_1_pauli_norm_stmt
  refine ⟨?_, fun rho => qb2_varK2_point rho⟩
  intro r
  have htrace : gEq (tr4 (mMul (mScale gQuarter (mSum 4 ((List.finRange 15).map
        (fun k => mScale (gOfRat (r k)) (pauliP k)))))
        (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k)))))))
      (gOfRat (qMul (qMul qQuarter qQuarter)
        (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))) := by
    have e1 : gEq (tr4 (mMul (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k)))))
          (mScale gQuarter (mSum 4 ((List.finRange 15).map
            (fun k => mScale (gOfRat (r k)) (pauliP k)))))))
        (gMul (gMul gQuarter gQuarter) (tr4 (mMul
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))))) :=
      qb2_gEq_trans
        (qb1_tr4_congr (qb0_mMul_scale_scale gQuarter gQuarter
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))))
        (qb0_mTr_scale (gMul gQuarter gQuarter) (mMul
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))))
    have e2 : gEq (gMul (gMul gQuarter gQuarter) (tr4 (mMul
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))
          (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k)))))))
        (gMul (gMul gQuarter gQuarter)
          (gOfRat (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))) :=
      bt3_gMul_congr (bt3_gEq_refl _) (qb2_pauli_trace r)
    have e3 : gEq (gMul (gMul gQuarter gQuarter)
          (gOfRat (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k)))))))
        (gMul (gOfRat (qMul qQuarter qQuarter))
          (gOfRat (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))) :=
      bt3_gMul_congr (qb2_gMul_gOfRat qQuarter qQuarter) (bt3_gEq_refl _)
    have e4 : gEq (gMul (gOfRat (qMul qQuarter qQuarter))
          (gOfRat (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k)))))))
        (gOfRat (qMul (qMul qQuarter qQuarter)
          (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))) :=
      qb2_gMul_gOfRat _ _
    have u1 := qb2_gEq_trans e1 e2
    have u2 := qb2_gEq_trans u1 e3
    exact qb2_gEq_trans u2 e4
  constructor
  · have h1 : qEq (hsNormSq (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k))))))
        (qMul (qMul qQuarter qQuarter)
          (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k)))))) :=
      htrace.1
    have h2 : qEq (qMul (qMul qQuarter qQuarter)
          (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))
        (qMul qQuarter (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) := by
      have h4 : qEq (qMul (qMul qQuarter qQuarter) qFour) qQuarter := by decide
      exact qEq_trans
        (qEq_symm (qMul_assoc (qMul qQuarter qQuarter) qFour
          (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))
        (qEq_congr_mul h4 (qEq_refl _))
    exact qEq_trans h1 h2
  · have h3 : mEq (deltaRho (mAdd rho_circ (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k)))))))
        (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k))))) :=
      qb2_deltaRho_add _
    have h4 : qEq (hsNormSq (deltaRho (mAdd rho_circ (mScale gQuarter (mSum 4 ((List.finRange 15).map
          (fun k => mScale (gOfRat (r k)) (pauliP k))))))))
        (qMul qQuarter (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) := by
      have h5 : qEq (hsNormSq (mScale gQuarter (mSum 4 ((List.finRange 15).map
            (fun k => mScale (gOfRat (r k)) (pauliP k))))))
          (qMul qQuarter (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) := by
        have h6 : qEq (qMul (qMul qQuarter qQuarter)
            (qMul qFour (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))
            (qMul qQuarter (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) := by
          have h7 : qEq (qMul (qMul qQuarter qQuarter) qFour) qQuarter := by decide
          exact qEq_trans
            (qEq_symm (qMul_assoc (qMul qQuarter qQuarter) qFour
              (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))))
            (qEq_congr_mul h7 (qEq_refl _))
        exact qEq_trans htrace.1 h6
      exact qEq_trans (qb2_hsNormSq_congr h3) h5
    have h6 : qEq (qMul qTwo (qMul qQuarter (QB1.qSum ((List.finRange 15).map
          (fun k => qMul (r k) (r k))))))
        (qMul qHalf (QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k))))) := by
      have h7 : qEq (qMul qTwo qQuarter) qHalf := by decide
      exact qEq_trans (qEq_symm (qMul_assoc qTwo qQuarter _))
        (qEq_congr_mul h7 (qEq_refl _))
    exact qEq_trans (qEq_congr_mul (qEq_refl qTwo) h4) h6

end QB2
end Qubiticks




