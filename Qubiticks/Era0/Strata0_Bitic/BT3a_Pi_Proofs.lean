import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_LipUncond_Proofs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

/-!
T.BT.3.2 (tier BT.3a) - the first half of the pi bracket.

* btl10_sin_lower : sin u >= u / 3 on the half open window (0, 2].
* btl10_cos_strict : the rational cosine strictly decreases on [0, 2].
* btl10_piHalf_isCut : the cut conditions for the half turn.
* btl10_piHalf_located : locatedness of the half turn.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
(1) The sine lower bound.  sinSum 1 u = u - u^3/6, which is at least u/3 as soon
as u^2 <= 4; sinRatCut u contains every share below its first odd truncation.
--------------------------------------------------------------------------- -/

/-- The share one third. -/
def btl10C3 : RatV3 := bt3Ratio 1 3 (by decide)

theorem btl10_c3_nonneg : qLe qZero btl10C3 := by decide

theorem btl10_c3_pos : qLt qZero btl10C3 := by decide

/-- The first sine truncation is the sum of its two terms. -/
theorem btl10_sinSum_one_unfold (t : RatV3) :
    qEq (sinSum 1 t) (qAdd (bt3SinTerm 0 t) (bt3SinTerm 1 t)) := rfl

/-- sinSum 1 theta = theta - theta^3 / 6. -/
theorem btl10_sinSum_one (t : RatV3) :
    qEq (sinSum 1 t) (qSub t (qMul (qMul t (qMul t t)) btsqC6)) :=
  bt2_qEq_trans (btl10_sinSum_one_unfold t)
    (btl6_add_congr (btsq_sinSum_zero t) (btsq_sinTerm_one_eq t))

/-- The square of a non-negative share bounded by two is bounded by four. -/
theorem btl10_sq_le_four (u : RatV3) (hu : qLe qZero u) (hu2 : qLe u (qOfInt (2 : Int))) :
    qLe (qMul u u) (qOfInt (4 : Int)) := by
  have h2 : qLe qZero (qOfInt (2 : Int)) := by decide
  have h := bt2m_k_mul_le_mul hu hu2 hu hu2
  have he : qEq (qMul (qOfInt (2 : Int)) (qOfInt (2 : Int))) (qOfInt (4 : Int)) := by decide
  exact bt2_qLe_trans h (bt2m_qLe_of_qEq he)

/-- u^3/6 is at most (2/3) u on the window: u^3 <= 4 u. -/
theorem btl10_cubic_le (u : RatV3) (hu : qLe qZero u) (hu2 : qLe u (qOfInt (2 : Int))) :
    qLe (qMul (qMul u (qMul u u)) btsqC6) (qMul u (qMul (qOfInt (4 : Int)) btsqC6)) := by
  have h4 : qLe qZero (qOfInt (4 : Int)) := by decide
  have hu4 : qLe (qMul u u) (qOfInt (4 : Int)) := btl10_sq_le_four u hu hu2
  have hA : qLe (qMul u (qMul u u)) (qMul u (qOfInt (4 : Int))) :=
    bt2m_qLe_mul_left hu4 hu
  have hB : qLe (qMul (qMul u (qMul u u)) btsqC6) (qMul (qMul u (qOfInt (4 : Int))) btsqC6) :=
    bt2m_qLe_mul_right hA btsqC6_nonneg
  have hC : qEq (qMul (qMul u (qOfInt (4 : Int))) btsqC6)
      (qMul u (qMul (qOfInt (4 : Int)) btsqC6)) :=
    bt2_qMul_assoc u (qOfInt (4 : Int)) btsqC6
  exact bt2_qLe_trans hB (bt2m_qLe_of_qEq hC)

/-- u/3 + u^3/6 <= u on the window. -/
theorem btl10_lin_cubic_add (u : RatV3) (hu : qLe qZero u) (hu2 : qLe u (qOfInt (2 : Int))) :
    qLe (qAdd (qMul btl10C3 u) (qMul (qMul u (qMul u u)) btsqC6)) u := by
  have h4 : qLe qZero (qOfInt (4 : Int)) := by decide
  have hT := btl10_cubic_le u hu hu2
  have hA : qLe (qAdd (qMul btl10C3 u) (qMul (qMul u (qMul u u)) btsqC6))
      (qAdd (qMul btl10C3 u) (qMul u (qMul (qOfInt (4 : Int)) btsqC6))) :=
    bt2m_qLe_add_left hT
  have hcomm : qEq (qMul btl10C3 u) (qMul u btl10C3) := bt2_qMul_comm btl10C3 u
  have hB : qEq (qAdd (qMul btl10C3 u) (qMul u (qMul (qOfInt (4 : Int)) btsqC6)))
      (qAdd (qMul u btl10C3) (qMul u (qMul (qOfInt (4 : Int)) btsqC6))) :=
    bt2_qAdd_congr_left hcomm
  have hC : qEq (qAdd (qMul u btl10C3) (qMul u (qMul (qOfInt (4 : Int)) btsqC6)))
      (qMul u (qAdd btl10C3 (qMul (qOfInt (4 : Int)) btsqC6))) :=
    bt2_qEq_symm (bt2_qMul_distrib u btl10C3 (qMul (qOfInt (4 : Int)) btsqC6))
  have hcoef : qEq (qAdd btl10C3 (qMul (qOfInt (4 : Int)) btsqC6)) qOne := by decide
  have hD : qEq (qMul u (qAdd btl10C3 (qMul (qOfInt (4 : Int)) btsqC6))) (qMul u qOne) :=
    bt2_qMul_congr_right hcoef
  have hE : qEq (qMul u qOne) u := bt2_qMul_one u
  have hYZ : qEq (qAdd (qMul btl10C3 u) (qMul u (qMul (qOfInt (4 : Int)) btsqC6)))
      (qMul u (qAdd btl10C3 (qMul (qOfInt (4 : Int)) btsqC6))) := bt2_qEq_trans hB hC
  have hYW : qEq (qAdd (qMul btl10C3 u) (qMul u (qMul (qOfInt (4 : Int)) btsqC6))) u :=
    bt2_qEq_trans hYZ (bt2_qEq_trans hD hE)
  exact bt2m_qLe_congr (bt2n_qEq_refl _) hYW hA

/-- sinSum 1 u >= u/3 on the window [0, 2]. -/
theorem btl10_sinSum_one_ge (u : RatV3) (hu : qLe qZero u)
    (hu2 : qLe u (qOfInt (2 : Int))) :
    qLe (qMul btl10C3 u) (sinSum 1 u) := by
  have hA := btl10_lin_cubic_add u hu hu2
  have hB : qLe (qMul btl10C3 u) (qSub u (qMul (qMul u (qMul u u)) btsqC6)) :=
    bt2n_qLe_sub_of_add_right (qMul btl10C3 u) (qMul (qMul u (qMul u u)) btsqC6) u hA
  exact bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qEq_symm (btl10_sinSum_one u)) hB

/-- **The sine lower bound**: sin u >= u/3 on (0, 2]. -/
theorem btl10_sin_lower (u : RatV3) (hu : qLt qZero u) (hu2 : qLe u (qOfInt (2 : Int))) :
    cLe (ofRat (qMul btl10C3 u)) (sinRatCut u) := by
  have hu0 : qLe qZero u := bt2m_qLe_of_lt hu
  have hle : qLe (qMul btl10C3 u) (sinSum 1 u) := btl10_sinSum_one_ge u hu0 hu2
  have h1 : cLe (ofRat (qMul btl10C3 u)) (ofRat (sinSum 1 u)) := T_BT_2_2_ofRat_le _ _ hle
  have h2 : cLe (ofRat (sinSum 1 u)) (sinRatCut u) :=
    btsq_sinRatCut_ge_of_pos u (sinSum 1 u) hu0 (bt2n_qLe_refl _)
  exact btl_cLe_trans _ _ _ h1 h2

/-! ---------------------------------------------------------------------------
(2) The strict decrease of the rational cosine on the interval from zero to two.
The midpoint identity gives cos a = cos b + 2 sin m sin e with m = (a+b)/2 and
e = (b-a)/2, and both sine factors are at least one third of their argument.
--------------------------------------------------------------------------- -/

/-- A coefficient below one multiplies the step by at most the step. -/
theorem btl10_mul_le_self (c δ : RatV3) (hc : qLe c qOne) (hd : qLe qZero δ) :
    qLe (qMul c δ) δ := by
  have h : qLe (qMul c δ) (qMul qOne δ) := bt2m_qLe_mul_right hc hd
  have he : qEq (qMul qOne δ) δ := bt2_qEq_trans (bt2_qMul_comm qOne δ) (bt2_qMul_one δ)
  exact bt2_qLe_trans h (bt2m_qLe_of_qEq he)

/-- **The bracket-centre gap.**  If the two coefficients are at most one and the step is
small compared with their product, then twice the bracket product of the two shifted
coefficients exceeds four times the product-bracket error. -/
theorem btl10_gap (c3m c3e δ P : RatV3) (hP : qEq P (qMul c3m c3e))
    (hδ0 : qLt qZero δ) (hm1 : qLe c3m qOne) (he1 : qLe c3e qOne)
    (hPδ : qLt (qMul (qOfInt (8192 : Int)) δ) P) :
    qLt qZero
      (qSub (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ)))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) := by
  have hδ0le : qLe qZero δ := bt2m_qLe_of_lt hδ0
  have h8192 : qLt qZero (qMul (qOfInt (8192 : Int)) δ) :=
    bt2n_qMul_pos (qOfInt (8192 : Int)) δ (by decide) hδ0
  have hone : qEq (qMul (qOfInt (1 : Int)) δ) δ :=
    bt2_qEq_trans (bt2_qMul_comm (qOfInt (1 : Int)) δ)
      (bt2_qEq_trans (bt2_qMul_congr_right (by decide : qEq (qOfInt (1 : Int)) qOne))
        (bt2_qMul_one δ))
  have hδ8192 : qLe δ (qMul (qOfInt (8192 : Int)) δ) :=
    bt2m_qLe_congr hone (bt2n_qEq_refl _)
      (btl6_mul_mono 1 8192 δ hδ0le (by decide))
  have hPpos : qLt qZero P := bt2_qLt_trans h8192 hPδ
  -- the product expands, and its square term can be dropped
  have hE1 : qEq (qMul (qSub c3m δ) (qSub c3e δ))
      (qAdd P (qAdd (qNeg (qMul c3m δ))
        (qAdd (qNeg (qMul δ c3e)) (qMul δ δ)))) :=
    bt2_qEq_trans (bt2m_qSub_mul c3m δ c3e δ)
      (bt2_qAdd_congr_left (bt2n_qEq_symm P (qMul c3m c3e) hP))
  have hE2 : qLe (qSub (qSub P (qMul c3m δ)) (qMul δ c3e))
      (qMul (qSub c3m δ) (qSub c3e δ)) := by
    have hδδ : qLe qZero (qMul δ δ) := bt2m_qLe_mul_nonneg hδ0le hδ0le
    have hZ1 : qLe (qAdd (qAdd P (qNeg (qMul c3m δ))) (qNeg (qMul δ c3e)))
        (qAdd P (qAdd (qNeg (qMul c3m δ))
          (qAdd (qNeg (qMul δ c3e)) (qMul δ δ)))) :=
      bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qAdd_assoc P (qNeg (qMul c3m δ)) (qNeg (qMul δ c3e))))
        (bt2m_qLe_add_left (bt2m_qLe_add_left
          (bt2m_qLe_self_add (a := qNeg (qMul δ c3e)) hδδ)))
    exact bt2m_qLe_congr (bt2n_qEq_refl _) (bt2_qEq_symm hE1) hZ1
  -- each cross term is at most one step
  have hA : qLe (qMul c3m δ) δ := btl10_mul_le_self c3m δ hm1 hδ0le
  have hB : qLe (qMul δ c3e) δ := by
    have h := btl10_mul_le_self c3e δ he1 hδ0le
    exact bt2m_qLe_congr (bt2_qMul_comm c3e δ)
      (bt2n_qEq_refl _) h
  have hE3 : qLe (qSub (qSub P δ) δ) (qSub (qSub P (qMul c3m δ)) (qMul δ c3e)) :=
    bt2_qLe_trans
      (bt2m_qLe_add_right (bt2n_qLe_sub_of_le P (qMul c3m δ) δ hA))
      (bt2n_qLe_sub_of_le (qSub P (qMul c3m δ)) (qMul δ c3e) δ hB)
  have hS : qLe (qSub (qSub P δ) δ) (qMul (qSub c3m δ) (qSub c3e δ)) :=
    bt2_qLe_trans hE3 hE2
  -- doubling
  have hDbl : qLe (qAdd (qSub (qSub P δ) δ) (qSub (qSub P δ) δ))
      (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ))) :=
    bt2m_v_qLe_add2 hS hS
  have hDbl2 : qLe (qSub (qAdd P P) (qAdd (qAdd δ δ) (qAdd δ δ)))
      (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ))) := by
    have hrw : qEq (qAdd (qSub (qSub P δ) δ) (qSub (qSub P δ) δ))
        (qSub (qAdd P P) (qAdd (qAdd δ δ) (qAdd δ δ))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact bt2m_qLe_congr hrw (bt2n_qEq_refl _) hDbl
  -- four steps plus four product errors stay below the doubled product
  have h4d : qLe (qAdd (qAdd δ δ) (qAdd δ δ)) (qMul (qOfInt (4096 : Int)) δ) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bt2n_four_mul δ))
      (btl6_mul_mono 4 4096 δ hδ0le (by decide))
  have h4e : qLe (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))
      (qMul (qOfInt (4096 : Int)) δ) := by
    have hrw : qEq (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))
        (qAdd (qAdd (bt6Eta δ) (bt6Eta δ)) (qAdd (bt6Eta δ) (bt6Eta δ))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact bt2m_qLe_congr (bt2n_qEq_symm _ _ hrw) (bt2n_qEq_refl _)
      (bt2m_qLe_of_qEq (btl6_eta_four δ))
  have hsum4 : qLe
      (qAdd (qAdd (qAdd δ δ) (qAdd δ δ))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))
      (qMul (qOfInt (8192 : Int)) δ) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 h4d h4e)
      (bt2m_qLe_of_qEq (btl6_mul_add 4096 4096 δ))
  have h4sum : qLt
      (qAdd (qAdd (qAdd δ δ) (qAdd δ δ))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))
      (qAdd P P) :=
    bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hsum4 hPδ)
      (bt2n_qLe_add_nonneg_left P P (bt2m_qLe_of_lt hPpos))
  have hstep1 : qLt qZero
      (qSub (qAdd P P)
        (qAdd (qAdd (qAdd δ δ) (qAdd δ δ))
          (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))) :=
    bt2_qSub_pos h4sum
  have hstep : qLt qZero
      (qSub (qSub (qAdd P P) (qAdd (qAdd δ δ) (qAdd δ δ)))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) := by
    have hrw : qEq (qSub (qSub (qAdd P P) (qAdd (qAdd δ δ) (qAdd δ δ)))
          (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))
        (qSub (qAdd P P)
          (qAdd (qAdd (qAdd δ δ) (qAdd δ δ))
            (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact (bt2_qLt_congr_right (bt2_qEq_symm hrw)).mp hstep1
  have hfin : qLe
      (qSub (qSub (qAdd P P) (qAdd (qAdd δ δ) (qAdd δ δ)))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))
      (qSub (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ)))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) :=
    bt2m_qLe_add_right hDbl2
  exact bt2_qLt_of_lt_le hstep hfin

/-- **The strict decrease of the rational cosine.**  On the interval from zero to two the
cosine drops by a definite positive rational amount: the midpoint identity writes the
drop as twice the product of two sines, and each sine is at least a third of its
argument. -/
theorem btl10_cos_strict (a b : RatV3) (ha : qLe qZero a)
    (hb : qLe b (qOfInt (2 : Int))) (hab : qLt a b) :
    ∃ d : RatV3, qLt qZero d ∧ cLe (cAdd (cosRatCut b) (ofRat d)) (cosRatCut a) := by
  have habLe : qLe a b := bt2m_qLe_of_lt hab
  have hb4 : qLe b (qOfInt (4 : Int)) := bt2_qLe_trans hb (by decide)
  have ha4 : qLe (qNeg (qOfInt (4 : Int))) a :=
    bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) ha
  let m := qMul qHalf (qAdd a b)
  let e := qMul qHalf (qSub b a)
  have hme : qEq (qAdd m e) b := btl6_mid_add a b
  have hms : qEq (qAdd m (qNeg e)) a := btl6_mid_sub a b
  have hma : qLe a m := btl6_x_le_mid a b habLe
  have hmb : qLe m b := btl6_mid_le_y a b habLe
  have hm0 : qLe qZero m := bt2_qLe_trans ha hma
  have he0 : qLe qZero e := btl6_half_nonneg (qSub b a) (bt2m_qLe_zero_sub habLe)
  have he4 : qLe e (qOfInt (4 : Int)) := btl6_half_gap_le_four a b ha4 hb4
  have hm4 : qLe m (qOfInt (4 : Int)) := bt2_qLe_trans hmb hb4
  have hmneg : qLe (qNeg (qOfInt (4 : Int))) m :=
    bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) hm0
  have heneg : qLe (qNeg (qOfInt (4 : Int))) e :=
    bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) he0
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen a ha4 (bt2_qLe_trans habLe hb4)
  have hmp : qEq (qNeg (qOfInt (4 : Int))) (qOfInt (-4 : Int)) := by decide
  have ha4n : qLe (qOfInt (-4 : Int)) a :=
    bt2m_qLe_congr hmp (bt2n_qEq_refl _) ha4
  have h16b : qLe (qMul b b) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen b (bt2_qLe_trans ha4n habLe) hb4
  have h16m : qLe (qMul m m) (qOfInt (16 : Int)) := btl_sq_le_sixteen m hmneg hm4
  have h16e : qLe (qMul e e) (qOfInt (16 : Int)) := btl_sq_le_sixteen e heneg he4
  have h16ne : qLe (qMul (qNeg e) (qNeg e)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2m_qMul_neg_neg e e)) (bt2n_qEq_refl _) h16e
  have h16me : qLe (qMul (qAdd m e) (qAdd m e)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr
      (bt2n_qEq_symm _ _
        (bt2_qEq_trans (bt2_qMul_congr_left hme) (bt2_qMul_congr_right hme)))
      (bt2n_qEq_refl _) h16b
  have h16ms : qLe (qMul (qAdd m (qNeg e)) (qAdd m (qNeg e))) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr
      (bt2n_qEq_symm _ _
        (bt2_qEq_trans (bt2_qMul_congr_left hms) (bt2_qMul_congr_right hms)))
      (bt2n_qEq_refl _) h16a
  -- the two midpoints are positive
  have hbpos : qLt qZero b := bt2n_qLt_of_qLe_of_qLt qZero a b ha hab
  have habpos : qLt qZero (qAdd a b) :=
    bt2_qLt_of_lt_le hbpos (bt2n_qLe_add_nonneg_left (a := a) (b := b) ha)
  have hmpos : qLt qZero m := (bt2_qLt_zero_half (qAdd a b)).mpr habpos
  have hepos : qLt qZero e := (bt2_qLt_zero_half (qSub b a)).mpr (bt2_qSub_pos hab)
  have hm2 : qLe m (qOfInt (2 : Int)) := bt2_qLe_trans hmb hb
  have he1r : qLe e qOne := by
    have h1 : qLe (qSub b a) b := bt2n_qSub_self_le b a ha
    have h2 : qLe (qMul qHalf (qSub b a)) (qMul qHalf b) := btl6_half_mono h1
    have h3 : qLe (qMul qHalf b) (qMul qHalf (qOfInt (2 : Int))) := btl6_half_mono hb
    have h4 : qLe (qMul qHalf (qOfInt (2 : Int))) qOne :=
      bt2m_qLe_of_qEq (by decide : qEq (qMul qHalf (qOfInt (2 : Int))) qOne)
    exact bt2_qLe_trans h2 (bt2_qLe_trans h3 h4)
  have he2 : qLe e (qOfInt (2 : Int)) :=
    bt2_qLe_trans he1r (by decide : qLe qOne (qOfInt (2 : Int)))
  -- the shifted coefficients
  let c3m := qMul btl10C3 m
  let c3e := qMul btl10C3 e
  let P := qMul c3m c3e
  have hc3mpos : qLt qZero c3m := bt2n_qMul_pos btl10C3 m btl10_c3_pos hmpos
  have hc3epos : qLt qZero c3e := bt2n_qMul_pos btl10C3 e btl10_c3_pos hepos
  have hPpos : qLt qZero P := bt2n_qMul_pos c3m c3e hc3mpos hc3epos
  have hc3m1 : qLe c3m qOne := by
    have h := bt2m_qLe_mul_left hm2 btl10_c3_nonneg
    have h2 : qLe (qMul btl10C3 (qOfInt (2 : Int))) qOne := by decide
    exact bt2_qLe_trans h h2
  have hc3e1 : qLe c3e qOne := by
    have h : qLe (qMul btl10C3 e) (qMul btl10C3 qOne) := bt2m_qLe_mul_left he1r btl10_c3_nonneg
    have h2 : qLe (qMul btl10C3 qOne) qOne :=
      bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qMul_one btl10C3)) (by decide : qLe btl10C3 qOne)
    exact bt2_qLe_trans h h2
  obtain ⟨δ, hδ0, hδ1, hPδ⟩ :=
    bt2n_small_delta_lt_one (C := qOfInt (8192 : Int)) (eps := P) (by decide) hPpos
  -- brackets of the four factor cuts
  obtain ⟨x1, M1, hM1a, hM1b, hM1c, hM1d, hCmL, hCmU⟩ :=
    bt2n_bracket_data (cosRatCut m) (btsr_cos_isReal m h16m) δ hδ0
  obtain ⟨x2, M2, hM2a, hM2b, hM2c, hM2d, hSmL, hSmU⟩ :=
    bt2n_bracket_data (sinRatCut m) (btsr_sin_isReal_pos m hm0 h16m) δ hδ0
  obtain ⟨x3, M3, hM3a, hM3b, hM3c, hM3d, hCeL, hCeU⟩ :=
    bt2n_bracket_data (cosRatCut e) (btsr_cos_isReal e h16e) δ hδ0
  obtain ⟨x4, M4, hM4a, hM4b, hM4c, hM4d, hSeL, hSeU⟩ :=
    bt2n_bracket_data (sinRatCut e) (btsr_sin_isReal_pos e he0 h16e) δ hδ0
  -- the centres lie inside the product bound
  have hc1 := btl6_center_lt (cosRatCut m) x1 δ hCmL hCmU (btl7_cos_le_one m h16m)
    (btl7_cos_ge_neg_one m h16m) hδ0 hδ1
  have hc2 := btl6_center_lt (sinRatCut m) x2 δ hSmL hSmU (btl7_sin_le_one m h16m)
    (btl7_sin_ge_neg_one m h16m) hδ0 hδ1
  have hc3 := btl6_center_lt (cosRatCut e) x3 δ hCeL hCeU (btl7_cos_le_one e h16e)
    (btl7_cos_ge_neg_one e h16e) hδ0 hδ1
  have hc4 := btl6_center_lt (sinRatCut e) x4 δ hSeL hSeU (btl7_sin_le_one e h16e)
    (btl7_sin_ge_neg_one e h16e) hδ0 hδ1
  -- product brackets
  have hP1 := btl6_prod_bracket (cosRatCut m) (cosRatCut e) (btsr_cos_isReal m h16m).1
    (btsr_cos_isReal e h16e).1 x1 x3 δ hCmL hCmU hCeL hCeU hδ0 hδ1 hc1.1 hc1.2 hc3.1 hc3.2
  have hP2 := btl6_prod_bracket (sinRatCut m) (sinRatCut e) (btsr_sin_isReal_pos m hm0 h16m).1
    (btsr_sin_isReal_pos e he0 h16e).1 x2 x4 δ hSmL hSmU hSeL hSeU hδ0 hδ1 hc2.1 hc2.2
    hc4.1 hc4.2
  -- the upper bracket of cos b
  have h1 := btl6_expRat_add m e h16m h16e h16me
  have hCb : cEq (cosRatCut b)
      (cSub (cMul (cosRatCut m) (cosRatCut e)) (cMul (sinRatCut m) (sinRatCut e))) :=
    bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (btlr_cosRatCut_respects hme)) h1.1
  have hnegP2 := cNeg_bracket hP2.1 hP2.2
  have hsumY := cAdd_bracket hP1.1 hP1.2 hnegP2.1 hnegP2.2
  have hUraw : cLe (cosRatCut b)
      (ofRat (qAdd (qAdd (qMul x1 x3) (bt6Eta δ))
        (qNeg (qSub (qMul x2 x4) (bt6Eta δ))))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hCb) hsumY.2
  have hUeq : qEq
      (qAdd (qAdd (qMul x1 x3) (bt6Eta δ)) (qNeg (qSub (qMul x2 x4) (bt6Eta δ))))
      (qAdd (qSub (qMul x1 x3) (qMul x2 x4)) (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  let U := qAdd (qSub (qMul x1 x3) (qMul x2 x4)) (qAdd (bt6Eta δ) (bt6Eta δ))
  have hU : cLe (cosRatCut b) (ofRat U) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_ofRat_of_qEq _ _ hUeq) hUraw
  -- the lower bracket of cos a
  have hSe_neg : cEq (sinRatCut (qNeg e)) (cNeg (sinRatCut e)) := btl_sinRatCut_neg e h16e
  have h2 := btl6_expRat_add m (qNeg e) h16m h16ne h16ms
  have hCmneg : cEq (cMul (cosRatCut m) (cosRatCut (qNeg e)))
      (cMul (cosRatCut m) (cosRatCut e)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg e)
  have h2step : cEq
      (cSub (cMul (cosRatCut m) (cosRatCut (qNeg e)))
        (cMul (sinRatCut m) (sinRatCut (qNeg e))))
      (cSub (cMul (cosRatCut m) (cosRatCut e))
        (cMul (sinRatCut m) (sinRatCut (qNeg e)))) :=
    bt2n_cAdd_congr (cMul (cosRatCut m) (cosRatCut (qNeg e)))
      (cMul (cosRatCut m) (cosRatCut e))
      (cNeg (cMul (sinRatCut m) (sinRatCut (qNeg e))))
      (cNeg (cMul (sinRatCut m) (sinRatCut (qNeg e)))) hCmneg (bt2n_cEq_refl _)
  have h2expr : cEq (cosRatCut (qAdd m (qNeg e)))
      (cSub (cMul (cosRatCut m) (cosRatCut e))
        (cMul (sinRatCut m) (sinRatCut (qNeg e)))) :=
    bt2n_cEq_trans _ _ _ h2.1 h2step
  have hCa : cEq (cosRatCut a)
      (cSub (cMul (cosRatCut m) (cosRatCut e))
        (cMul (sinRatCut m) (sinRatCut (qNeg e)))) :=
    bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (btlr_cosRatCut_respects hms)) h2expr
  have hQ2eq : cEq (cMul (sinRatCut m) (sinRatCut (qNeg e)))
      (cMul (sinRatCut m) (cNeg (sinRatCut e))) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) hSe_neg
  have hSdneg := btl6_neg_bracket (sinRatCut e) x4 δ hSeL hSeU
  have hy4lt : qLt (qNeg (qAdd x4 δ)) (qOfInt (128 : Int)) := by
    have hsum : qEq (qNeg (qAdd x4 δ)) (qAdd (qNeg x4) (qNeg δ)) := bt2m_qNeg_add x4 δ
    have hnegx4 : qLt (qNeg x4) (qOfInt (128 : Int)) :=
      (bt2_qLt_congr_right (bt2_qNeg_neg (qOfInt (128 : Int)))).mp (bt2_qNeg_lt_neg hc4.2)
    have hnegd : qLt (qNeg δ) qZero := btl6_neg_one_le δ hδ0
    have h1 : qLt (qAdd (qNeg x4) (qNeg δ)) (qAdd (qOfInt (128 : Int)) qZero) :=
      bt2_qAdd_lt_add hnegx4 hnegd
    have h2 : qLt (qAdd (qNeg x4) (qNeg δ)) (qOfInt (128 : Int)) :=
      bt2m_qLt_of_le_lt (bt2m_qLe_of_qEq (bt2n_qEq_refl _))
        (bt2_qLt_of_lt_le h1 (bt2m_qLe_of_qEq (bt2_qAdd_zero (qOfInt (128 : Int)))))
    exact (bt2_qLt_congr_left hsum).mpr h2
  have hy4gt : qLt (qNeg (qOfInt (128 : Int))) (qNeg (qAdd x4 δ)) := by
    have hsum : qEq (qNeg (qAdd x4 δ)) (qAdd (qNeg x4) (qNeg δ)) := bt2m_qNeg_add x4 δ
    have hx4le : qLe x4 qOne :=
      cLe_ofRat_imp_qLe (btl_cLe_trans _ _ _ hSeL (btl7_sin_le_one e h16e))
    have hx4four : qLe x4 (qOfInt (4 : Int)) :=
      bt2_qLe_trans hx4le (by decide : qLe qOne (qOfInt (4 : Int)))
    have hA : qLe (qNeg (qOfInt (4 : Int))) (qNeg x4) := bt2_qLe_neg hx4four
    have hB : qLe (qNeg qOne) (qNeg δ) := bt2_qLe_of_lt (bt2_qNeg_lt_neg hδ1)
    have hle : qLe (qAdd (qNeg (qOfInt (4 : Int))) (qNeg qOne)) (qAdd (qNeg x4) (qNeg δ)) :=
      bt2m_v_qLe_add2 hA hB
    have h3 : qLt (qNeg (qOfInt (128 : Int))) (qAdd (qNeg (qOfInt (4 : Int))) (qNeg qOne)) :=
      by decide
    have h1 : qLt (qNeg (qOfInt (128 : Int))) (qAdd (qNeg x4) (qNeg δ)) :=
      bt2_qLt_of_lt_le h3 hle
    exact (bt2_qLt_congr_right (bt2n_qEq_symm _ _ hsum)).mp h1
  have hQ2 := btl6_prod_bracket (sinRatCut m) (cNeg (sinRatCut e))
    (btsr_sin_isReal_pos m hm0 h16m).1 (T_BT_2_2_cNeg_isCut (sinRatCut e) (btsr_sin_isReal_pos e he0 h16e).1)
    x2 (qNeg (qAdd x4 δ)) δ hSmL hSmU hSdneg.1 hSdneg.2 hδ0 hδ1 hc2.1 hc2.2 hy4lt hy4gt
  have hQ2' : cLe (ofRat (qSub (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ)))
      (cMul (sinRatCut m) (sinRatCut (qNeg e))) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hQ2eq) hQ2.1
  have hQ2'' : cLe (cMul (sinRatCut m) (sinRatCut (qNeg e)))
      (ofRat (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))) :=
    bt2_cLe_of_cEq (bt2n_cEq_symm _ _ hQ2eq) hQ2.2
  have hnegQ2 := cNeg_bracket hQ2' hQ2''
  have hsumX := cAdd_bracket hP1.1 hP1.2 hnegQ2.1 hnegQ2.2
  have hLraw : cLe
      (ofRat (qAdd (qSub (qMul x1 x3) (bt6Eta δ))
        (qNeg (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))))) (cosRatCut a) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hCa) hsumX.1
  have hLeq : qEq
      (qAdd (qSub (qMul x1 x3) (bt6Eta δ))
        (qNeg (qAdd (qMul x2 (qNeg (qAdd x4 δ))) (bt6Eta δ))))
      (qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ))) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  let L := qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
    (qAdd (bt6Eta δ) (bt6Eta δ))
  have hL : cLe (ofRat L) (cosRatCut a) :=
    bt2_cLe_of_cEq (bt2n_cEq_ofRat_of_qEq _ _ hLeq) hLraw
  -- the gap between the two bracket centres
  have hx2lo : qLe (qSub c3m δ) x2 := by
    have hcomp : cLe (ofRat c3m) (ofRat (qAdd x2 δ)) :=
      btl_cLe_trans _ _ _ (btl10_sin_lower m hmpos hm2) hSmU
    have hq : qLe c3m (qAdd x2 δ) := cLe_ofRat_imp_qLe hcomp
    have hrw : qEq (qAdd (qAdd x2 δ) (qNeg δ)) x2 := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact bt2m_qLe_congr (bt2n_qEq_refl _) hrw (bt2m_qLe_add_right hq)
  have hx4lo : qLe (qSub c3e δ) x4 := by
    have hcomp : cLe (ofRat c3e) (ofRat (qAdd x4 δ)) :=
      btl_cLe_trans _ _ _ (btl10_sin_lower e hepos he2) hSeU
    have hq : qLe c3e (qAdd x4 δ) := cLe_ofRat_imp_qLe hcomp
    have hrw : qEq (qAdd (qAdd x4 δ) (qNeg δ)) x4 := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
        Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact bt2m_qLe_congr (bt2n_qEq_refl _) hrw (bt2m_qLe_add_right hq)
  have hδ0le : qLe qZero δ := bt2m_qLe_of_lt hδ0
  have hA0 : qLe qZero (qSub c3m δ) := by
    have hlt : qLt δ c3m := by
      have h8192 : qLt qZero (qMul (qOfInt (8192 : Int)) δ) :=
        bt2n_qMul_pos (qOfInt (8192 : Int)) δ (by decide) hδ0
      have hone : qEq (qMul (qOfInt (1 : Int)) δ) δ :=
        bt2_qEq_trans (bt2_qMul_comm (qOfInt (1 : Int)) δ)
          (bt2_qEq_trans (bt2_qMul_congr_right (by decide : qEq (qOfInt (1 : Int)) qOne))
            (bt2_qMul_one δ))
      have hδ8192 : qLe δ (qMul (qOfInt (8192 : Int)) δ) :=
        bt2m_qLe_congr hone (bt2n_qEq_refl _)
          (btl6_mul_mono 1 8192 δ hδ0le (by decide))
      have hPE : qEq P (qMul c3m c3e) := bt2n_qEq_refl _
      have hPc : qLe P c3m :=
        bt2m_qLe_congr (bt2_qEq_trans (bt2_qMul_comm c3e c3m) hPE) (bt2n_qEq_refl _)
          (btl10_mul_le_self c3e c3m hc3e1 (bt2m_qLe_of_lt hc3mpos))
      exact bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hδ8192 hPδ) hPc
    exact bt2m_qLe_of_lt (bt2_qSub_pos hlt)
  have hB0 : qLe qZero (qSub c3e δ) := by
    have hlt : qLt δ c3e := by
      have h8192 : qLt qZero (qMul (qOfInt (8192 : Int)) δ) :=
        bt2n_qMul_pos (qOfInt (8192 : Int)) δ (by decide) hδ0
      have hone : qEq (qMul (qOfInt (1 : Int)) δ) δ :=
        bt2_qEq_trans (bt2_qMul_comm (qOfInt (1 : Int)) δ)
          (bt2_qEq_trans (bt2_qMul_congr_right (by decide : qEq (qOfInt (1 : Int)) qOne))
            (bt2_qMul_one δ))
      have hδ8192 : qLe δ (qMul (qOfInt (8192 : Int)) δ) :=
        bt2m_qLe_congr hone (bt2n_qEq_refl _)
          (btl6_mul_mono 1 8192 δ hδ0le (by decide))
      have hPc : qLe P c3e :=
        btl10_mul_le_self c3m c3e hc3m1 (bt2m_qLe_of_lt hc3epos)
      exact bt2_qLt_of_lt_le (bt2m_qLt_of_le_lt hδ8192 hPδ) hPc
    exact bt2m_qLe_of_lt (bt2_qSub_pos hlt)
  have hgap := btl10_gap c3m c3e δ P (bt2n_qEq_refl _) hδ0 hc3m1 hc3e1 hPδ
  have hSx : qLe (qMul (qSub c3m δ) (qSub c3e δ)) (qMul x2 x4) :=
    bt2m_k_mul_le_mul hA0 hx2lo hB0 hx4lo
  have h2S : qLe (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ)))
      (qAdd (qMul x2 x4) (qMul x2 x4)) := bt2m_v_qLe_add2 hSx hSx
  have hRle : qLe
      (qSub (qAdd (qMul (qSub c3m δ) (qSub c3e δ)) (qMul (qSub c3m δ) (qSub c3e δ)))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ)))))
      (qSub (qAdd (qMul x2 x4) (qMul x2 x4))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) :=
    bt2m_qLe_add_right h2S
  have hRpos : qLt qZero
      (qSub (qAdd (qMul x2 x4) (qMul x2 x4))
        (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) :=
    bt2_qLt_of_lt_le hgap hRle
  -- the difference of the two bracket centres is positive
  have hLU : qLt qZero (qSub L U) := by
    have hq2e : qEq (qMul x2 (qNeg (qAdd x4 δ))) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))) :=
      bt2_qEq_trans (bt2m_qMul_neg_right x2 (qAdd x4 δ))
        (bt2m_qNeg_congr (bt2_qMul_distrib x2 x4 δ))
    have hstep1 : qEq (qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
          (qAdd (bt6Eta δ) (bt6Eta δ)))
        (qSub (qSub (qMul x1 x3) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))))
          (qAdd (bt6Eta δ) (bt6Eta δ))) :=
      bt2n_qSub_congr_left (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
        (qSub (qMul x1 x3) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ))
        (bt2n_qSub_congr_right (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ)))
          (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))) hq2e)
    have hstep2 : qEq (qSub L U)
        (qSub (qSub (qSub (qMul x1 x3) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))))
            (qAdd (bt6Eta δ) (bt6Eta δ))) U) := by
      exact bt2n_qSub_congr_left (qSub (qSub (qMul x1 x3) (qMul x2 (qNeg (qAdd x4 δ))))
        (qAdd (bt6Eta δ) (bt6Eta δ)))
        (qSub (qSub (qMul x1 x3) (qNeg (qAdd (qMul x2 x4) (qMul x2 δ))))
          (qAdd (bt6Eta δ) (bt6Eta δ))) U hstep1
    have hstep3 : qEq (qSub L U)
        (qSub (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ))
          (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) :=
      bt2_qEq_trans hstep2 (by
        simp only [qEq, qAdd, qSub, qNeg, U, L, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
          Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega)
    have hx2nn : qLe qZero x2 := bt2_qLe_trans hA0 hx2lo
    have hx2d : qLe qZero (qMul x2 δ) := bt2m_qLe_mul_nonneg hx2nn hδ0le
    have hmore : qLe (qAdd (qMul x2 x4) (qMul x2 x4))
        (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ)) :=
      bt2m_qLe_self_add hx2d
    have hRbig : qLt qZero
        (qSub (qAdd (qAdd (qMul x2 x4) (qMul x2 x4)) (qMul x2 δ))
          (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (qAdd (bt6Eta δ) (bt6Eta δ))))) :=
      bt2_qLt_of_lt_le hRpos (bt2m_qLe_add_right hmore)
    exact (bt2_qLt_congr_right (bt2n_qEq_symm _ _ hstep3)).mp hRbig
  refine ⟨qMul qHalf (qSub L U), (bt2_qLt_zero_half (qSub L U)).mpr hLU, ?_⟩
  have hUl : qLt (qAdd U (qMul qHalf (qSub L U))) L :=
    (bt2_qLt_congr_right (bt2_qAdd_sub_self U L)).mp
      (bt2_qLt_add_left (bt2_qHalf_lt_self hLU))
  have hUl' : qLe (qAdd U (qMul qHalf (qSub L U))) L := bt2m_qLe_of_lt hUl
  have hs1 : cLe (cAdd (cosRatCut b) (ofRat (qMul qHalf (qSub L U))))
      (cAdd (ofRat U) (ofRat (qMul qHalf (qSub L U)))) :=
    bt2_cAdd_mono_le hU (fun q hq => hq)
  have hs2 : cLe (cAdd (ofRat U) (ofRat (qMul qHalf (qSub L U))))
      (ofRat (qAdd U (qMul qHalf (qSub L U)))) :=
    fun q hq => ((T_BT_2_2_ofRat_add U (qMul qHalf (qSub L U))) q).mpr hq
  have hs3 : cLe (ofRat (qAdd U (qMul qHalf (qSub L U)))) (ofRat L) :=
    T_BT_2_2_ofRat_le (qAdd U (qMul qHalf (qSub L U))) L hUl'
  exact btl_cLe_trans _ _ _ hs1 (btl_cLe_trans _ _ _ hs2 (btl_cLe_trans _ _ _ hs3 hL))

/-! ---------------------------------------------------------------------------
(3) The half turn is a cut.
--------------------------------------------------------------------------- -/

theorem btl10_piHalf_respects : respects piHalfCut := by
  intro p q heq
  have hpq : qLe p q := bt2n_qEq_qLe p q heq
  have hqp : qLe q p := bt2n_qEq_qLe q p (bt2n_qEq_symm p q heq)
  constructor
  · intro hp
    rcases hp with hp | ⟨hp2, hall⟩
    · exact Or.inl (bt2_qLe_trans hqp hp)
    · refine Or.inr ⟨bt2m_qLt_of_le_lt hqp hp2, ?_⟩
      intro r hr0 hrq
      exact hall r hr0 (bt2_qLe_trans hrq hqp)
  · intro hq
    rcases hq with hq | ⟨hq2, hall⟩
    · exact Or.inl (bt2_qLe_trans hpq hq)
    · refine Or.inr ⟨bt2m_qLt_of_le_lt hpq hq2, ?_⟩
      intro r hr0 hrp
      exact hall r hr0 (bt2_qLe_trans hrp hpq)

theorem btl10_piHalf_nonempty : nonempty piHalfCut :=
  ⟨qZero, Or.inl (bt2n_qLe_refl qZero)⟩

theorem btl10_piHalf_bounded : bounded piHalfCut :=
  ⟨qTwo, fun r hr => by
    rcases hr with h | ⟨h2, _⟩
    · exact bt2m_qLt_of_le_lt h (by decide : qLt qZero qTwo)
    · exact h2⟩

theorem btl10_piHalf_downward : downward piHalfCut := by
  intro q r hq hrq
  rcases hq with hq | ⟨hq2, hall⟩
  · exact Or.inl (bt2_qLe_trans (bt2m_qLe_of_lt hrq) hq)
  · exact Or.inr ⟨bt2_qLt_trans hrq hq2,
      fun r' hr0 hrp => hall r' hr0 (bt2_qLe_trans hrp (bt2m_qLe_of_lt hrq))⟩

/-- cos is positive at the origin. -/
theorem btl10_cos_zero_pos : cutPos (cosRatCut qZero) :=
  ⟨ofRat (cosSum 1 qZero), ⟨⟨0, rfl⟩, by decide⟩⟩

/-- **The step above a positive point.**  If the cosine is positive at a non-negative
share q and the step b is smaller than a member of the cosine cut at q, then every share
in the window up to q + b has positive cosine. -/
theorem btl10_pihalf_step (q b cc : RatV3)
    (h16q : qLe (qMul q q) (qOfInt (16 : Int)))
    (hall : ∀ r, qLt qZero r → qLe r q → cutPos (cosRatCut r))
    (hcc : (cosRatCut q).L cc) (hb : qLt b cc) (hb2 : qLe (qAdd q b) qTwo) :
    ∀ r', qLt qZero r' → qLe r' (qAdd q b) → cutPos (cosRatCut r') := by
  intro r' hr0 hrle
  by_cases hr : qLt r' q
  · exact hall r' hr0 (bt2m_qLe_of_lt hr)
  · have hqr : qLe q r' := bt2n_qLe_of_not_qLt r' q hr
    have hr2 : qLe r' qTwo := bt2_qLe_trans hrle hb2
    have h16r : qLe (qMul r' r') (qOfInt (16 : Int)) :=
      btl_sq_le_sixteen r'
        (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) (bt2m_qLe_of_lt hr0))
        (bt2_qLe_trans hr2 (by decide : qLe qTwo (qOfInt (4 : Int))))
    have hmem : (cosRatCut r').L (qSub cc (qSub r' q)) :=
      (btl2_cos_lip_up btl8_lip_cos) q r' hqr h16q h16r cc hcc
    have hdiff : qLe (qSub r' q) b := bt2m_qLe_sub_of_add hrle
    have hlt : qLt (qSub r' q) cc := bt2m_qLt_of_le_lt hdiff hb
    exact btl_cosRatCut_down hmem (bt2_qSub_pos hlt)

theorem btl10_piHalf_no_max : no_max piHalfCut := by
  intro q hq
  by_cases hneg : qLt q qZero
  · obtain ⟨r, hqr, hr0⟩ := bt2n_qLt_dense q qZero hneg
    exact ⟨r, Or.inl (bt2m_qLe_of_lt hr0), hqr⟩
  · have hqge : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hneg
    by_cases hpos : qLt qZero q
    · -- the positive branch: move up to q + (1/4) c, where c is a positive member
      have hq2 : qLt q qTwo := by
        rcases hq with h | ⟨h2, _⟩
        · exact absurd h (fun hle => bt2m_not_qLt_of_qLe hle hpos)
        · exact h2
      have hall : ∀ r, qLt qZero r → qLe r q → cutPos (cosRatCut r) := by
        rcases hq with h | ⟨_, hall⟩
        · exact absurd h (fun hle => bt2m_not_qLt_of_qLe hle hpos)
        · exact hall
      have hq4 : qLe q (qOfInt (4 : Int)) :=
        bt2_qLe_trans (bt2m_qLe_of_lt hq2) (by decide : qLe qTwo (qOfInt (4 : Int)))
      have h16q : qLe (qMul q q) (qOfInt (16 : Int)) :=
        btl_sq_le_sixteen q
          (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) hqge) hq4
      have hposq : cutPos (cosRatCut q) := hall q hpos (bt2n_qLe_refl q)
      obtain ⟨c, hcmem, hcpos0⟩ := bspx_no_max_cosRatCut q h16q qZero hposq
      have hcc : (cosRatCut q).L (qMul qHalf c) :=
        btl_cosRatCut_down hcmem (bt2_qHalf_lt_self hcpos0)
      have hcpos : qLt qZero (qMul qHalf c) := (bt2_qLt_zero_half c).mpr hcpos0
      have hb4 : qLt (qMul qHalf (qMul qHalf c)) (qMul qHalf c) := bt2_qHalf_lt_self hcpos
      have hq4pos : qLt qZero (qMul qHalf (qMul qHalf c)) :=
        (bt2_qLt_zero_half (qMul qHalf c)).mpr hcpos
      by_cases hstep : qLt (qAdd q (qMul qHalf (qMul qHalf c))) qTwo
      · refine ⟨qAdd q (qMul qHalf (qMul qHalf c)), Or.inr ⟨hstep, ?_⟩, ?_⟩
        · exact btl10_pihalf_step q (qMul qHalf (qMul qHalf c)) (qMul qHalf c)
            h16q hall hcc hb4 (bt2m_qLe_of_lt hstep)
        · exact bt2n_qLt_qAdd_of_pos q (qMul qHalf (qMul qHalf c)) hq4pos
      · -- the step overflows two: use the midpoint to two instead
        have h2le : qLe qTwo (qAdd q (qMul qHalf (qMul qHalf c))) :=
          bt2n_qLe_of_not_qLt _ _ hstep
        have hgap : qLe (qSub qTwo q) (qMul qHalf (qMul qHalf c)) := bt2m_qLe_sub_of_add h2le
        have hgap2 : qLt (qMul qHalf (qSub qTwo q)) (qMul qHalf c) := by
          have h1 : qLe (qMul qHalf (qSub qTwo q)) (qMul qHalf (qMul qHalf (qMul qHalf c))) :=
            btl6_half_mono hgap
          have h2 : qLt (qMul qHalf (qMul qHalf (qMul qHalf c))) (qMul qHalf c) :=
            bt2_qLt_trans (bt2_qHalf_lt_self hq4pos) hb4
          exact bt2m_qLt_of_le_lt h1 h2
        have hxpos : qLt qZero (qMul qHalf (qSub qTwo q)) :=
          (bt2_qLt_zero_half (qSub qTwo q)).mpr (bt2_qSub_pos hq2)
        have he : qEq (qAdd q (qMul qHalf (qSub qTwo q))) (qMul qHalf (qAdd q qTwo)) :=
          bt2m_add_half_gap q qTwo
        have hqlt : qLt q (qMul qHalf (qAdd q qTwo)) :=
          bt2_qLt_of_lt_le (bt2n_qLt_qAdd_of_pos q _ hxpos) (bt2m_qLe_of_qEq he)
        have hxhalf : qLt (qMul qHalf (qSub qTwo q)) (qSub qTwo q) :=
          bt2_qHalf_lt_self (bt2_qSub_pos hq2)
        have hr2lt : qLt (qMul qHalf (qAdd q qTwo)) qTwo :=
          bt2m_qLt_of_le_lt (bt2m_qLe_of_qEq (bt2_qEq_symm he))
            ((bt2_qLt_add_sub_iff (a := q) (x := qMul qHalf (qSub qTwo q)) (b := qTwo)).mpr
              hxhalf)
        have hshift : qEq (qSub (qMul qHalf (qAdd q qTwo)) q) (qMul qHalf (qSub qTwo q)) := by
          refine bt2_qEq_trans (bt2n_qSub_congr_left (qMul qHalf (qAdd q qTwo))
            (qAdd q (qMul qHalf (qSub qTwo q))) q ?_) ?_
          · exact bt2_qEq_symm he
          · simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
              Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
              Int.mul_left_comm]
            omega
        have hbound : qLt (qSub (qMul qHalf (qAdd q qTwo)) q) (qMul qHalf c) :=
          (bt2_qLt_congr_left (bt2_qEq_symm hshift)).mp hgap2
        have hstepall := btl10_pihalf_step q (qSub (qMul qHalf (qAdd q qTwo)) q)
          (qMul qHalf c) h16q hall hcc hbound
          (bt2m_qLe_congr (bt2_qEq_symm (bt2_qAdd_sub_self q (qMul qHalf (qAdd q qTwo))))
            (bt2n_qEq_refl _) (bt2m_qLe_of_lt hr2lt))
        refine ⟨qMul qHalf (qAdd q qTwo), Or.inr ⟨hr2lt, ?_⟩, hqlt⟩
        intro r' hr0' hrle'
        exact hstepall r' hr0'
          (bt2m_qLe_congr (bt2n_qEq_refl _)
            (bt2_qEq_symm (bt2_qAdd_sub_self q (qMul qHalf (qAdd q qTwo)))) hrle')
    · -- the zero branch: the quarter is the next element
      have hqeq : qEq q qZero := bt2_qLt_trichotomy hneg hpos
      have hzmem : (cosRatCut qZero).L (qMul qHalf qOne) :=
        ⟨ofRat (cosSum 1 qZero), ⟨⟨0, rfl⟩, by decide⟩⟩
      have hzero16 : qLe (qMul qZero qZero) (qOfInt (16 : Int)) := by decide
      refine ⟨bt3Ratio 1 4 (by decide), Or.inr ⟨by decide, ?_⟩, ?_⟩
      · intro r hr0 hrle
        have h16r : qLe (qMul r r) (qOfInt (16 : Int)) :=
          btl_sq_le_sixteen r
            (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero) (bt2m_qLe_of_lt hr0))
            (bt2_qLe_trans hrle (by decide : qLe (bt3Ratio 1 4 (by decide)) (qOfInt (4 : Int))))
        have hmem : (cosRatCut r).L (qSub (qMul qHalf qOne) (qSub r qZero)) :=
          (btl2_cos_lip_up btl8_lip_cos) qZero r (bt2m_qLe_of_lt hr0) hzero16 h16r
            (qMul qHalf qOne) hzmem
        have hstep : qLt qZero (qSub (qMul qHalf qOne) (qSub r qZero)) := by
          have h1 : qLe (qSub r qZero) r := bt2n_qSub_self_le r qZero (bt2n_qLe_refl qZero)
          have h2 : qLt (bt3Ratio 1 4 (by decide)) (qMul qHalf qOne) := by decide
          have h3 : qLt (qSub r qZero) (qMul qHalf qOne) :=
            bt2m_qLt_of_le_lt h1
              (bt2m_qLt_of_le_lt hrle (by decide : qLt (bt3Ratio 1 4 (by decide)) (qMul qHalf qOne)))
          exact bt2_qSub_pos h3
        exact btl_cosRatCut_down hmem hstep
      · exact (bt2_qLt_congr_left hqeq).mpr (by decide : qLt qZero (bt3Ratio 1 4 (by decide)))
theorem btl10_piHalf_isCut : IsCut piHalfCut :=
  ⟨btl10_piHalf_respects, btl10_piHalf_nonempty, btl10_piHalf_bounded,
    btl10_piHalf_downward, btl10_piHalf_no_max⟩

/-! ---------------------------------------------------------------------------
(4) The half turn is located: the strict decrease splits the two cases at a
midpoint between the two shares.
--------------------------------------------------------------------------- -/

/-- Zero is a member of the sum of a cut containing zero and a positive rational cut. -/
theorem btl10_add_pos_mem {A : Cut} {dd : RatV3} (hd : qLt qZero dd) (h : A.L qZero) :
    (cAdd A (ofRat dd)).L qZero :=
  ⟨qZero, qMul qHalf dd, h, bt2_qHalf_lt_self hd,
    (bt2_qLt_congr_right (bt2_qEq_trans (bt2_qAdd_comm qZero (qMul qHalf dd))
      (bt2_qAdd_zero (qMul qHalf dd)))).mpr ((bt2_qLt_zero_half dd).mpr hd)⟩

theorem btl10_piHalf_located : Located piHalfCut := by
  intro p q hpq
  by_cases hq0 : qLe q qZero
  · exact Or.inl (Or.inl (bt2_qLe_trans (bt2m_qLe_of_lt hpq) hq0))
  · by_cases hq2 : qLt q qTwo
    · by_cases hp0 : qLe p qZero
      · exact Or.inl (Or.inl hp0)
      · have hpz : qLt qZero p := by
          simp only [qLe, qLt] at hp0 ⊢
          omega
        have hp2 : qLe p qTwo := bt2m_qLe_of_lt (bt2_qLt_trans hpq hq2)
        have hp16 : qLe (qMul p p) (qOfInt (16 : Int)) :=
          btl_sq_le_sixteen p
            (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero)
              (bt2m_qLe_of_lt hpz))
            (bt2_qLe_trans hp2 (by decide : qLe qTwo (qOfInt (4 : Int))))
        -- the midpoint strictly between p and q
        have hmid : qEq (qAdd p (qMul qHalf (qSub q p))) (qMul qHalf (qAdd p q)) :=
          bt2m_add_half_gap p q
        have hyx : qLt qZero (qMul qHalf (qSub q p)) :=
          (bt2_qLt_zero_half (qSub q p)).mpr (bt2_qSub_pos hpq)
        have hxgap : qLt (qMul qHalf (qSub q p)) (qSub q p) := bt2_qHalf_lt_self (bt2_qSub_pos hpq)
        have hpm : qLt p (qMul qHalf (qAdd p q)) :=
          (bt2_qLt_congr_right hmid).mp (bt2n_qLt_qAdd_of_pos p _ hyx)
        have hmq : qLt (qMul qHalf (qAdd p q)) q := by
          have h1 : qLt (qAdd p (qMul qHalf (qSub q p))) q :=
            (bt2_qLt_add_sub_iff (a := p) (x := qMul qHalf (qSub q p)) (b := q)).mpr hxgap
          exact (bt2_qLt_congr_left hmid).mp h1
        have hm2 : qLe (qMul qHalf (qAdd p q)) qTwo :=
          bt2m_qLe_of_lt (bt2_qLt_trans hmq hq2)
        have hm16 : qLe (qMul (qMul qHalf (qAdd p q)) (qMul qHalf (qAdd p q))) (qOfInt (16 : Int)) :=
          btl_sq_le_sixteen (qMul qHalf (qAdd p q))
            (bt2_qLe_trans (by decide : qLe (qNeg (qOfInt (4 : Int))) qZero)
              (bt2m_qLe_of_lt (bt2_qLt_trans hpz hpm)))
            (bt2_qLe_trans hm2 (by decide : qLe qTwo (qOfInt (4 : Int))))
        obtain ⟨d, hd0, hincl⟩ := btl10_cos_strict p (qMul qHalf (qAdd p q))
          (bt2m_qLe_of_lt hpz) hm2 hpm
        have hdn : qLt (qNeg d) qZero := btl6_neg_one_le d hd0
        rcases (btsr_cos_isReal (qMul qHalf (qAdd p q)) hm16).2 (qNeg d) qZero hdn with
          hmem | hnot
        · -- a member of the cosine cut at the midpoint gives zero at p
          have hpos : (cosRatCut p).L qZero := by
            obtain ⟨x, hxm, hxd⟩ := bspx_no_max_cosRatCut (qMul qHalf (qAdd p q)) hm16
              (qNeg d) hmem
            have hnx : qLt (qNeg x) d :=
              bt2_qLt_of_lt_le (bt2_qNeg_lt_neg hxd) (bt2m_qLe_of_qEq (bt2_qNeg_neg d))
            have hy1 : qLt (qMul qHalf (qAdd (qNeg x) d)) d := by
              have h2 : qLt (qAdd (qNeg x) d) (qAdd d d) := bt2_qLt_add_right hnx
              have h3 : qLt (qMul qHalf (qAdd (qNeg x) d)) (qMul qHalf (qAdd d d)) :=
                bt2_qMul_lt_mul_left_pos h2 (by decide : qLt qZero qHalf)
              exact bt2_qLt_of_lt_le h3 (bt2m_qLe_of_qEq (bt2m_qq_half d))
            have hy2 : qLt qZero (qAdd x (qMul qHalf (qAdd (qNeg x) d))) := by
              have h1 : qLt qZero (qAdd x d) := by
                have h := bt2_qLt_add_right (c := d) hxd
                have hz : qEq (qAdd (qNeg d) d) qZero :=
                  bt2_qEq_trans (bt2_qAdd_comm (qNeg d) d) (bt2_qAdd_neg d)
                exact (bt2_qLt_congr_left hz).mp h
              have h2 : qLt qZero (qMul qHalf (qAdd x d)) :=
                (bt2_qLt_zero_half (qAdd x d)).mpr h1
              have he : qEq (qAdd x (qMul qHalf (qAdd (qNeg x) d)))
                  (qMul qHalf (qAdd x d)) :=
                bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qMul_congr_right
                  (bt2_qAdd_comm (qNeg x) d))) (bt2m_add_half_gap x d)
              exact (bt2_qLt_congr_right he).mpr h2
            exact hincl qZero ⟨x, qMul qHalf (qAdd (qNeg x) d), hxm, hy1, hy2⟩
          refine Or.inl (Or.inr ⟨bt2_qLt_trans hpq hq2, ?_⟩)
          intro r hr0 hrp
          by_cases hr : qLt r p
          · obtain ⟨d', hd0', hincl'⟩ := btl10_cos_strict r p (bt2m_qLe_of_lt hr0) hp2 hr
            exact hincl' qZero (btl10_add_pos_mem hd0' hpos)
          · have hpr : qLe p r := bt2n_qLe_of_not_qLt r p hr
            have hge : qEq r p := bt2_qLt_trichotomy hr (fun hlt => bt2m_not_qLt_of_qLe hrp hlt)
            exact (btlr_cosRatCut_respects hge qZero).mpr hpos
        · -- otherwise the midpoint itself is a witness against q
          refine Or.inr ?_
          intro hLq
          rcases hLq with h | ⟨_, hall⟩
          · exact hq0 h
          · exact hnot (hall (qMul qHalf (qAdd p q)) (bt2_qLt_trans hpz hpm)
              (bt2m_qLe_of_lt hmq))
    · -- q is at least two, so it is not below the half turn
      refine Or.inr ?_
      intro hLq
      rcases hLq with h | ⟨h2, _⟩
      · exact hq0 h
      · exact hq2 h2

end Qubiticks
