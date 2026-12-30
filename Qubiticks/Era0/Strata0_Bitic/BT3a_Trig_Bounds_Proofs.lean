import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_NormSq_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Circle_Proofs

set_option linter.unusedSimpArgs false

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: the four exact bounds  |sin| <= 1,  |cos| <= 1
on the share window  |a|^2 <= 16,  from the phase-addition identity (taken as a hypothesis,
exactly as in btl2_normSq_one).

Closed here:

* btl4_sin_sq_le_one    sin^2 a <= 1.  From cos^2 a + sin^2 a = 1 together with the
  non-negativity of the cosine square: the sum of the sine square with a cut holding every
  negative share is contained in the unit cut, so the sine square alone is.
* btl4_sin_le_one       sin a <= 1.  Pointwise: a member of the sine cut above one would have
  a strict upper neighbour inside the cut, hence lie in the positive part, and (above one) in
  the square; the square is at most one.
* btl4_sin_ge_neg_one   -1 <= sin a.  Parity at -a turns sin(-a) = -sin a into the inclusion
  -sin a <= 1, and negation reverses the cut order; double negation returns sin a.
* btl4_cos_ge_neg_one   -1 <= cos a.  The halved argument u = a/2 gives
  cos a = cos^2 u - sin^2 u; with sin^2 u <= 1 the difference contains every share below -1.

The cut-level lemmas used are all green in the library; nothing is reproved.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
Rational bookkeeping: the quarter of a share, and the halved argument.
--------------------------------------------------------------------------- -/

/-- (a/2) * (a/2) = (1/4) * (a * a). -/
theorem btl4_half_sq (a : RatV3) :
    qEq (qMul (qMul qHalf a) (qMul qHalf a)) (qMul (qMul qHalf qHalf) (qMul a a)) := by
  simp only [qEq, qMul, qHalf, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- A quarter of sixteen is at most four. -/
theorem btl4_quarter_sixteen :
    qLe (qMul (qMul qHalf qHalf) (qOfInt (16 : Int))) (qOfInt (4 : Int)) := by decide

/-- The halved square is bounded by a quarter of the square. -/
theorem btl4_half_sq_le (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    qLe (qMul (qMul qHalf a) (qMul qHalf a)) (qOfInt (4 : Int)) := by
  have h1 : qLe (qMul (qMul qHalf qHalf) (qMul a a))
      (qMul (qMul qHalf qHalf) (qOfInt (16 : Int))) :=
    bt2m_qLe_mul_left h16 (by decide : qLe qZero (qMul qHalf qHalf))
  exact bt2_qLe_trans
    (bt2m_qLe_congr (bt2_qEq_symm (btl4_half_sq a)) (bt2n_qEq_refl _) h1)
    btl4_quarter_sixteen

/-- **A square of the halved argument stays in the window.** -/
theorem btl4_half_win (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    qLe (qMul (qMul qHalf a) (qMul qHalf a)) (qOfInt (16 : Int)) :=
  bt2_qLe_trans (btl4_half_sq_le a h16) (by decide : qLe (qOfInt (4 : Int)) (qOfInt (16 : Int)))

/-! ---------------------------------------------------------------------------
(1) the sine square is at most one.
--------------------------------------------------------------------------- -/

/-- **sin^2 a <= 1 on the window.**  The norm-square identity writes the unit cut as the sum
of the two squares; the cosine square holds every negative share, so the sine square is
contained in the sum, hence in the unit cut. -/
theorem btl4_sin_sq_le_one
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (cMul (sinRatCut a) (sinRatCut a)) (ofRat qOne) := by
  have hS : IsReal (sinRatCut a) := by
    by_cases hge : qLe qZero a
    · exact btsr_sin_isReal_pos a hge h16
    · exact btsr_sin_isReal_neg a (btsq_qLt_of_not_qLe hge) h16
  have hsa : IsCut (sinRatCut a) := hS.1
  have hnorm : cEq (cAdd (cMul (sinRatCut a) (sinRatCut a))
      (cMul (cosRatCut a) (cosRatCut a))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_comm _ _) (btl2_normSq_one hadd a h16)
  exact btl2_cLe_one_of_cAdd_le_one _ _ (bt2_cMul_no_max _ _ hsa hsa)
    (btl2_ofRat_zero_le_cMul_self (cosRatCut a)) (bt2m_cLe_of_cEq hnorm)

/-! ---------------------------------------------------------------------------
(2) the sine is at most one.
--------------------------------------------------------------------------- -/

/-- **sin a <= 1 on the window.**  Pointwise: a member above one has a strict upper neighbour
inside the sine cut, hence lies in the positive part and (being above one) in the square of
the cut, which is at most one. -/
theorem btl4_sin_le_one
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (sinRatCut a) (ofRat qOne) := by
  have hX : cLe (cMul (sinRatCut a) (sinRatCut a)) (ofRat qOne) :=
    btl4_sin_sq_le_one hadd a h16
  intro q hq
  by_cases hlt : qLt q qOne
  · exact hlt
  · exfalso
    have hq1 : qLe qOne q := bt2n_qLe_of_not_qLt q qOne hlt
    have hgen : ∀ t : RatV3, qLt q t → (∀ r, qLt r t → (sinRatCut a).L r) → False := by
      intro t hqt hbelow
      obtain ⟨p, hqp, hpt⟩ := bt2n_qLt_dense q t hqt
      have hp1 : qLt qOne p := bt2n_qLt_of_qLe_of_qLt qOne q p hq1 hqp
      have hp0 : qLt qZero p := bt2n_qLt_trans qZero qOne p bt2n_qZero_lt_qOne hp1
      obtain ⟨r, hpr, hrt⟩ := bt2n_qLt_dense p t hpt
      have hra : (sinRatCut a).L r := hbelow r hrt
      have hr0 : qLt qZero r := bt2n_qLt_trans qZero p r hp0 hpr
      have hpp : (cPosPart (sinRatCut a)).L p := Or.inl ⟨r, hra, hr0, hpr⟩
      have hmem : (cMul (sinRatCut a) (sinRatCut a)).L p :=
        btl2_cMul_self_mem_of_pos hpp hp0 (btl2_lt_mul_self hp1)
      exact absurd (hX p hmem) (bt2n_qLt_asymm qOne p hp1)
    by_cases hge : qLe qZero a
    · rw [btsr_sinRatCut_pos a hge] at hq
      obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
      exact hgen (sinSum (2 * n + 1) a) hqc (fun r hr => by
        rw [btsr_sinRatCut_pos a hge]
        exact ⟨ofRat (sinSum (2 * n + 1) a), ⟨⟨n, rfl⟩, hr⟩⟩)
    · rw [btsr_sinRatCut_neg a hge] at hq
      obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
      exact hgen (sinSum (2 * n) a) hqc (fun r hr => by
        rw [btsr_sinRatCut_neg a hge]
        exact ⟨ofRat (sinSum (2 * n) a), ⟨⟨n, rfl⟩, hr⟩⟩)

/-! ---------------------------------------------------------------------------
(3) the sine is at least minus one.
--------------------------------------------------------------------------- -/

/-- **-1 <= sin a on the window.**  Parity at -a gives -sin a <= 1; negation reverses the
order of lower sets and double negation returns the sine cut (it is located). -/
theorem btl4_sin_ge_neg_one
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (ofRat (qNeg qOne)) (sinRatCut a) := by
  have h16n : qLe (qMul (qNeg a) (qNeg a)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2m_qMul_neg_neg a a)) (bt2n_qEq_refl _) h16
  have hS : IsReal (sinRatCut a) := by
    by_cases hge : qLe qZero a
    · exact btsr_sin_isReal_pos a hge h16
    · exact btsr_sin_isReal_neg a (btsq_qLt_of_not_qLe hge) h16
  have h1 : cLe (sinRatCut (qNeg a)) (ofRat qOne) := btl4_sin_le_one hadd (qNeg a) h16n
  have hpar : cEq (sinRatCut (qNeg a)) (cNeg (sinRatCut a)) := btl_sinRatCut_neg a h16
  have h2 : cLe (cNeg (sinRatCut a)) (ofRat qOne) :=
    btl_cLe_trans _ _ _ (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hpar)) h1
  have h3 : cLe (cNeg (ofRat qOne)) (cNeg (cNeg (sinRatCut a))) := bt2m_cNeg_anti h2
  have h4 : cEq (cNeg (cNeg (sinRatCut a))) (sinRatCut a) := bt2n_cNeg_cNeg _ hS
  have h5 : cLe (cNeg (ofRat qOne)) (sinRatCut a) :=
    btl_cLe_trans _ _ _ h3 (bt2m_cLe_of_cEq h4)
  have h6 : cEq (ofRat (qNeg qOne)) (cNeg (ofRat qOne)) :=
    bt2n_cEq_symm _ _ (bt2n_cNeg_ofRat qOne)
  exact btl_cLe_trans _ _ _ (bt2m_cLe_of_cEq h6) h5

/-! ---------------------------------------------------------------------------
(4) the cosine is at least minus one.
--------------------------------------------------------------------------- -/

/-- The abstract step: if X holds every negative share and Y is contained in the unit cut,
then X - Y holds every share below minus one.  (All the rational bookkeeping is delegated to
the two density lemmas, so no share identity is needed.) -/
theorem btl4_neg_one_le_cSub {X Y : Cut} (hX : cLe (ofRat qZero) X)
    (hY : cLe Y (ofRat qOne)) : cLe (ofRat (qNeg qOne)) (cSub X Y) := by
  intro q hq
  have hnegOne : qEq (qNeg (qNeg qOne)) qOne := bt2_qNeg_neg qOne
  have ht : qLt (qAdd q qOne) qZero := by
    have h1 : qLt (qAdd q qOne) (qAdd (qNeg qOne) qOne) :=
      bt2n_qAdd_lt_mono_right q (qNeg qOne) qOne hq
    have h2 : qEq (qAdd (qNeg qOne) qOne) qZero := btl3_qAdd_neg_self qOne
    exact (bt2_qLt_congr_right (a := qAdd q qOne) (b := qAdd (qNeg qOne) qOne)
      (c := qZero) h2).mp h1
  obtain ⟨x, hx1, hx2⟩ := bt2n_qLt_dense (qAdd q qOne) qZero ht
  have hxmem : X.L x := hX x hx2
  have h0 : qLt (qSub q (qNeg qOne)) x :=
    (bt2n_qLt_congr_left (qSub q (qNeg qOne)) (qAdd q qOne) x
      (bt2n_qEq_qAdd_congr q q (qNeg (qNeg qOne)) qOne (bt2n_qEq_refl q) hnegOne)).mpr hx1
  have h1 : qLt q (qAdd (qNeg qOne) x) := (bt2_qLt_sub_iff).mp h0
  have h2 : qLt q (qAdd x (qNeg qOne)) :=
    (bt2_qLt_congr_right (a := q) (b := qAdd (qNeg qOne) x) (c := qAdd x (qNeg qOne))
      (bt2_qAdd_comm (qNeg qOne) x)).mp h1
  have hqx : qLt (qSub q x) (qNeg qOne) := (bt2_qLt_sub_iff).mpr h2
  obtain ⟨y, hy1, hy2⟩ := bt2n_qLt_dense (qSub q x) (qNeg qOne) hqx
  refine ⟨x, y, hxmem, ⟨qOne, (fun s hs => hY s hs), hy2⟩, ?_⟩
  have h3 : qLt (qAdd x (qSub q x)) (qAdd x y) := bt2_qLt_add_left hy1
  have he : qEq (qAdd x (qSub q x)) q :=
    bt2_qEq_trans (bt2_qAdd_comm x (qSub q x)) (bt2n_qAdd_qSub_cancel q x)
  exact (bt2n_qLt_congr_left (qAdd x (qSub q x)) q (qAdd x y) he).mp h3

/-- **-1 <= cos a on the window.**  The halved argument u = a/2 gives cos a = cos^2 u - sin^2 u
by the addition identity at the pair (u, u); the sine square of the halved argument is at most
one and the cosine square holds every negative share, so the difference holds every share
below minus one. -/
theorem btl4_cos_ge_neg_one
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cLe (ofRat (qNeg qOne)) (cosRatCut a) := by
  have hu16 : qLe (qMul (qMul qHalf a) (qMul qHalf a)) (qOfInt (16 : Int)) :=
    btl4_half_win a h16
  have huu : qEq (qAdd (qMul qHalf a) (qMul qHalf a)) a := btl2_half_add_half a
  have hsq : qEq (qMul (qAdd (qMul qHalf a) (qMul qHalf a)) (qAdd (qMul qHalf a) (qMul qHalf a)))
      (qMul a a) :=
    bt2n_qEq_trans _ _ _
      (bt2_qMul_congr_left (a := qAdd (qMul qHalf a) (qMul qHalf a)) (a' := a)
        (b := qAdd (qMul qHalf a) (qMul qHalf a)) huu)
      (bt2_qMul_congr_right (a := a) (b := qAdd (qMul qHalf a) (qMul qHalf a)) (b' := a) huu)
  have h2u16 : qLe (qMul (qAdd (qMul qHalf a) (qMul qHalf a))
      (qAdd (qMul qHalf a) (qMul qHalf a))) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ hsq) (bt2n_qEq_refl _) h16
  have hdouble := (hadd (qMul qHalf a) (qMul qHalf a) hu16 hu16 h2u16).1
  have hcos : cEq (cosRatCut a)
      (cSub (cMul (cosRatCut (qMul qHalf a)) (cosRatCut (qMul qHalf a)))
        (cMul (sinRatCut (qMul qHalf a)) (sinRatCut (qMul qHalf a)))) :=
    bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (btlr_cosRatCut_respects huu)) hdouble
  have hsu : cLe (cMul (sinRatCut (qMul qHalf a)) (sinRatCut (qMul qHalf a))) (ofRat qOne) :=
    btl4_sin_sq_le_one hadd (qMul qHalf a) hu16
  have hcu : cLe (ofRat qZero)
      (cMul (cosRatCut (qMul qHalf a)) (cosRatCut (qMul qHalf a))) :=
    btl2_ofRat_zero_le_cMul_self (cosRatCut (qMul qHalf a))
  exact btl_cLe_trans _ _ _
    (btl4_neg_one_le_cSub (X := cMul (cosRatCut (qMul qHalf a)) (cosRatCut (qMul qHalf a)))
      (Y := cMul (sinRatCut (qMul qHalf a)) (sinRatCut (qMul qHalf a))) hcu hsu)
    (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hcos))

end Qubiticks
