import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_ProdId_Proofs

set_option linter.unusedSimpArgs false

/-!
T.BT.3.2 — the unit circle, at the rational level.

Two inputs are taken as hypotheses and are NOT proved here:

* `hadd` : the cut-level phase exponential is additive at rational pairs that stay
  inside the window (`|x|^2 <= 16`, `|y|^2 <= 16`, `|x + y|^2 <= 16`);
* `hlip` / `hlipup` : the two halves of the sine / cosine Lipschitz bound in the
  window, already Prop-valued definitions of `BT3a_Trig_Lift_Proofs` (they are not
  needed by the rational-level statement below; they are needed by the cut-level one).

Closed here:

* `btl3_cNeg_cMul_cNeg_self` : for a located cut S, `-(S * (-S)) = S * S`.  This is the
  ingredient the briefed route to the rational statement needs and which the library
  does not have: `bt2n_cMul_cNeg_cNeg` negates BOTH factors.  It is proved from the
  rational bracket machinery (`bt2n_cEq_of_bracket_near`, `cMul_near_ofRat`,
  `bt2n_bracket_data_at`), with the width `K = 8*((M+M)*d) + M*d` dominated by the
  a-priori constant `C = 8*(M1+M1) + M1` times `d`.
* `btl2_normSq_one` : `|expRat a|^2 = 1` for every share a with `|a|^2 <= 16`.

NOT closed here: the cut-level statement `btl2_unit_circle` / `T_BT_3_2_unit_circle_stmt`.
The route and its three concrete obstructions are recorded in the section
"what the cut-level statement still needs" at the end of this file.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
Rational identities: polynomial identities in numerator and denominator, closed by
the library's standard share normal form.
--------------------------------------------------------------------------- -/

theorem btl3_qMul_add_right (x y z : RatV3) :
    qEq (qMul x (qAdd y z)) (qAdd (qMul x y) (qMul x z)) := by
  simp only [qEq, qMul, qAdd, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem btl3_qMul_neg_right (x z : RatV3) : qEq (qMul x (qNeg z)) (qNeg (qMul x z)) := by
  simp only [qEq, qMul, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem btl3_qNeg_neg_add (P e : RatV3) :
    qEq (qNeg (qAdd (qNeg P) e)) (qSub P e) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl3_qSub_add_cancel_right (z X e : RatV3) :
    qEq (qSub (qAdd z X) (qAdd e X)) (qSub z e) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl3_qAdd_regroup (z e X D : RatV3) :
    qEq (qAdd z (qAdd e (qAdd X D))) (qAdd (qAdd z X) (qAdd e D)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl3_qAdd_neg_self (D : RatV3) : qEq (qAdd (qNeg D) D) qZero := by
  simp only [qEq, qAdd, qNeg, qZero, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-! ---------------------------------------------------------------------------
The bracket bound of a located cut is positive, and it is dominated by the
a-priori bound built from the two witnesses (this is how the width `K` below is
made proportional to the chosen `d` with a constant that does not depend on `d`).
--------------------------------------------------------------------------- -/

theorem btl3_bracket_M_pos (d x0 Mb : RatV3) (hd : qLt qZero d) :
    qLt qZero (bt2n_bracket_M d x0 Mb) := by
  have hlin := bt2n_bracket_M_lin d x0 Mb
  have hb : qLe qZero (qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs Mb)) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 (bt2m_qLe_of_lt bt2m_qOne_pos) (bt2m_yabs_nonneg x0))
      (bt2m_yabs_nonneg Mb)
  have h1 : qLt qZero (qAdd d (qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs Mb))) :=
    bt2n_qLt_of_qLt_of_qLe qZero d _ hd (bt2m_qLe_self_add hb)
  exact (bt2_qLt_congr_right hlin).mpr h1

theorem btl3_bracket_M_le (d x0 Mb : RatV3) (hd : qLe d qOne) :
    qLe (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M qOne x0 Mb) := by
  have h1 := bt2n_bracket_M_lin d x0 Mb
  have h2 := bt2n_bracket_M_lin qOne x0 Mb
  have h3 : qLe (qAdd d (qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs Mb)))
      (qAdd qOne (qAdd (qAdd qOne (bt2m_yabs x0)) (bt2m_yabs Mb))) :=
    bt2m_qLe_add_right hd
  exact bt2m_qLe_congr (bt2n_qEq_symm _ _ h1) (bt2n_qEq_symm _ _ h2) h3

/-! The two comparisons of a bracket centre with the bracket bound. -/

theorem btl3_gap_le (x d M : RatV3) (hx : qLt x M) (hd : qLt qZero d) :
    qLe (qMul x d) (qMul M d) :=
  bt2m_qLe_mul_right (bt2m_qLe_of_lt hx) (bt2m_qLe_of_lt hd)

theorem btl3_gap_ge (x d M : RatV3) (hx : qLt (qNeg M) x) (hd : qLt qZero d) :
    qLe (qNeg (qMul M d)) (qMul x d) := by
  have h1 : qLe (qMul (qNeg M) d) (qMul x d) :=
    bt2m_qLe_mul_right (bt2m_qLe_of_lt hx) (bt2m_qLe_of_lt hd)
  exact bt2m_qLe_congr (bt2n_qMul_neg_left M d) (bt2n_qEq_refl _) h1

/-! The two sandwich steps: a bracket around `z0 + X` of width `e + D` sits inside a
bracket around `z0` of width `e` as soon as `X` is dominated by `D`. -/

theorem btl3_low_step (z0 X e D : RatV3) (h : qLe X D) :
    qLe (qSub (qAdd z0 X) (qAdd e D)) (qSub z0 e) := by
  have h1 : qLe (qSub (qAdd z0 X) (qAdd e D)) (qSub (qAdd z0 X) (qAdd e X)) :=
    bt2n_qLe_sub_of_le (qAdd z0 X) (qAdd e X) (qAdd e D) (bt2m_qLe_add_left h)
  exact bt2_qLe_trans h1 (bt2m_qLe_of_qEq (btl3_qSub_add_cancel_right z0 X e))

theorem btl3_up_step (z0 X e D : RatV3) (h : qLe (qNeg D) X) :
    qLe (qAdd z0 e) (qAdd (qAdd z0 X) (qAdd e D)) := by
  have h0 : qLe qZero (qAdd X D) :=
    bt2m_qLe_congr (btl3_qAdd_neg_self D) (bt2n_qEq_refl _) (bt2m_qLe_add_right h)
  have h1 : qLe (qAdd z0 e) (qAdd z0 (qAdd e (qAdd X D))) :=
    bt2m_qLe_add_left (bt2m_qLe_self_add h0)
  exact bt2_qLe_trans h1 (bt2m_qLe_of_qEq (btl3_qAdd_regroup z0 e X D))

/-! ---------------------------------------------------------------------------
The one-sided sign law for a located cut: -(S * (-S)) = S * S.

Both sides are bracketed inside one and the same rational interval of width
K = 8*((M+M)*d) + M*d, where `d` is the width of a bracket of S at centre `x` and
`M` dominates `|x|`; the shared centre is `x*x + x*d`.  The width is dominated by
`C*d` for the a-priori constant `C = 8*(M1+M1) + M1`, `M1` the bracket bound built
from the two witnesses of S, so the library's small-delta choice closes the pair.
--------------------------------------------------------------------------- -/

theorem btl3_cNeg_cMul_cNeg_self (S : Cut) (hS : IsReal S) :
    cEq (cNeg (cMul S (cNeg S))) (cMul S S) := by
  have hcut : IsCut S := hS.1
  have hnc : IsCut (cNeg S) := T_BT_2_2_cNeg_isCut S hcut
  refine bt2n_cEq_of_bracket_near (bt2n_no_max_cNeg _) (bt2_cMul_no_max S S hcut hcut) ?_
  intro eps heps
  obtain ⟨x0, hx0⟩ := hcut.2.1
  obtain ⟨Mb, hMbu⟩ := hcut.2.2.1
  have hM1pos : qLt qZero (bt2n_bracket_M qOne x0 Mb) :=
    btl3_bracket_M_pos qOne x0 Mb bt2m_qOne_pos
  have hCpos : qLt qZero (qAdd (qMul (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)))
      (bt2n_bracket_M qOne x0 Mb)) :=
    bt2m_add_pos
      (bt2m_qLe_mul_nonneg (by decide : qLe qZero (qOfInt (8 : Int)))
        (bt2m_v_qLe_add2 (bt2m_qLe_of_lt hM1pos) (bt2m_qLe_of_lt hM1pos)))
      hM1pos
  obtain ⟨d, hd0, hd1, hdC⟩ := bt2n_small_delta_lt_one hCpos heps
  have hd0le : qLe qZero d := bt2m_qLe_of_lt hd0
  obtain ⟨x, hM0, hdM, hxM, hxM', hxa, hax⟩ :=
    bt2n_bracket_data_at S hS d x0 Mb hx0 hMbu hd0
  have hM0le : qLe qZero (bt2n_bracket_M d x0 Mb) := bt2m_qLe_of_lt hM0
  have hMM : qLt (bt2n_bracket_M d x0 Mb)
      (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2n_qAdd_self_lt _ _ hM0
  have hMG0 : qLt qZero (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2_qLt_trans hM0 hMM
  have hdMG : qLt d (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2_qLt_trans hdM hMM
  have hxMG : qLt x (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2n_qLt_of_qLt_of_qLe x _ _ hxM (bt2m_qLe_of_lt hMM)
  have hxMG' : qLt (qNeg (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb))) x :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMM) hxM'
  have hxd : qLt (qAdd x d) (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2_qAdd_lt_add hxM hdM
  have hnyx : qLt (qNeg x) (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2n_qLt_of_qLt_of_qLe (qNeg x) _ _
      ((bt2_qLt_congr_right (bt2_qNeg_neg (bt2n_bracket_M d x0 Mb))).mp (bt2_qNeg_lt_neg hxM'))
      (bt2m_qLe_of_lt hMM)
  have hyMG : qLt (qNeg (qAdd x d)) (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) :=
    bt2_qLt_trans (bt2_qNeg_lt_neg (btl2_self_lt_add x d hd0)) hnyx
  have hyMG' :
      qLt (qNeg (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb))) (qNeg (qAdd x d)) :=
    bt2_qNeg_lt_neg hxd
  have hnb := cNeg_bracket hxa hax
  have hyb : cLe (ofRat (qNeg (qAdd x d))) (cNeg S) := hnb.1
  have hby : cLe (cNeg S) (ofRat (qAdd (qNeg (qAdd x d)) d)) :=
    bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ (bt2m_ofRat_congr (bt2n_qNeg_add_add x d))) hnb.2
  have hbrSS := cMul_near_ofRat S S hcut hcut x x d
    (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb))
    hxa hax hxa hax hd0 hdMG hMG0 hxMG hxMG' hxMG hxMG'
  have hbrSN := cMul_near_ofRat S (cNeg S) hcut hnc x (qNeg (qAdd x d)) d
    (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb))
    hxa hax hyb hby hd0 hdMG hMG0 hxMG hxMG' hyMG hyMG'
  have hneg := cNeg_bracket hbrSN.1 hbrSN.2
  -- the shared centre and the shared width, decided in advance
  let e8 : RatV3 := qMul (qOfInt (8 : Int))
    (qMul (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) d)
  let z0 : RatV3 := qMul x x
  let X : RatV3 := qMul x d
  let D : RatV3 := qMul (bt2n_bracket_M d x0 Mb) d
  let z : RatV3 := qAdd z0 X
  let K : RatV3 := qAdd e8 D
  have hfP : qEq (qMul x (qAdd x d)) z := btl3_qMul_add_right x x d
  have hfN : qEq (qMul x (qNeg (qAdd x d))) (qNeg (qMul x (qAdd x d))) :=
    btl3_qMul_neg_right x (qAdd x d)
  have hfL : qEq (qNeg (qAdd (qMul x (qNeg (qAdd x d))) e8)) (qSub z e8) := by
    have h2 : qEq (qAdd (qMul x (qNeg (qAdd x d))) e8)
        (qAdd (qNeg (qMul x (qAdd x d))) e8) :=
      bt2n_qEq_qAdd_congr _ _ _ _ hfN (bt2n_qEq_refl _)
    have h3 : qEq (qNeg (qAdd (qNeg (qMul x (qAdd x d))) e8)) (qSub (qMul x (qAdd x d)) e8) :=
      btl3_qNeg_neg_add (qMul x (qAdd x d)) e8
    have h4 : qEq (qSub (qMul x (qAdd x d)) e8) (qSub z e8) :=
      btl2_qSub_congr_left hfP
    exact bt2_qEq_trans (bt2m_qNeg_congr h2) (bt2_qEq_trans h3 h4)
  have hfU : qEq (qNeg (qSub (qMul x (qNeg (qAdd x d))) e8)) (qAdd z e8) := by
    have h1 : qEq (qNeg (qSub (qMul x (qNeg (qAdd x d))) e8))
        (qAdd (qNeg (qMul x (qNeg (qAdd x d)))) e8) :=
      bt2n_qNeg_sub (qMul x (qNeg (qAdd x d))) e8
    have h2 : qEq (qNeg (qMul x (qNeg (qAdd x d)))) (qMul x (qAdd x d)) :=
      bt2_qEq_trans (bt2m_qNeg_congr hfN) (bt2_qNeg_neg (qMul x (qAdd x d)))
    have h3 : qEq (qAdd (qNeg (qMul x (qNeg (qAdd x d)))) e8)
        (qAdd (qMul x (qAdd x d)) e8) :=
      bt2n_qEq_qAdd_congr _ _ _ _ h2 (bt2n_qEq_refl _)
    have h4 : qEq (qAdd (qMul x (qAdd x d)) e8) (qAdd z e8) :=
      bt2n_qEq_qAdd_congr _ _ _ _ hfP (bt2n_qEq_refl _)
    exact bt2_qEq_trans h1 (bt2_qEq_trans h3 h4)
  have hLbr : cLe (ofRat (qSub z e8)) (cNeg (cMul S (cNeg S))) :=
    bt2_cLe_of_cEq (bt2m_ofRat_congr hfL) hneg.1
  have hUbr : cLe (cNeg (cMul S (cNeg S))) (ofRat (qAdd z e8)) :=
    bt2_cLe_of_cEq_right (bt2m_ofRat_congr hfU) hneg.2
  have hD0le : qLe qZero D := bt2m_qLe_mul_nonneg hM0le hd0le
  have hKle : qLe e8 K := bt2m_qLe_self_add hD0le
  have hAK : cLe (ofRat (qSub z K)) (cNeg (cMul S (cNeg S))) ∧
      cLe (cNeg (cMul S (cNeg S))) (ofRat (qAdd z K)) :=
    bt2n_cLe_of_sandwich hLbr hUbr
      (bt2n_qLe_sub_of_le z e8 K hKle) (bt2m_qLe_add_left hKle)
  have hg2 : qLe X D := btl3_gap_le x d _ hxM hd0
  have hg1 : qLe (qNeg D) X := btl3_gap_ge x d _ hxM' hd0
  have hBK : cLe (ofRat (qSub z K)) (cMul S S) ∧ cLe (cMul S S) (ofRat (qAdd z K)) :=
    bt2n_cLe_of_sandwich hbrSS.1 hbrSS.2 (btl3_low_step z0 X e8 D hg2)
      (btl3_up_step z0 X e8 D hg1)
  -- the width is dominated by the a-priori constant times d
  have hMle1 : qLe (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M qOne x0 Mb) :=
    btl3_bracket_M_le d x0 Mb (bt2m_qLe_of_lt hd1)
  have hstep1 : qLe (qMul (qAdd (bt2n_bracket_M d x0 Mb) (bt2n_bracket_M d x0 Mb)) d)
      (qMul (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)) d) :=
    bt2m_qLe_mul_right (bt2m_v_qLe_add2 hMle1 hMle1) hd0le
  have hstep2 : qLe e8 (qMul (qOfInt (8 : Int))
      (qMul (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)) d)) :=
    bt2m_qLe_mul_left hstep1 (by decide : qLe qZero (qOfInt (8 : Int)))
  have hstep3 : qLe (qMul (qOfInt (8 : Int))
      (qMul (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)) d))
      (qMul (qMul (qOfInt (8 : Int))
        (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb))) d) :=
    bt2m_qLe_of_qEq (bt2n_mul_assoc3 (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)) d)
  have hstep4 : qLe D (qMul (bt2n_bracket_M qOne x0 Mb) d) :=
    bt2m_qLe_mul_right hMle1 hd0le
  have hstepE : qLe e8 (qMul (qMul (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb))) d) :=
    bt2_qLe_trans hstep2 hstep3
  have hstep5 : qLe K (qAdd (qMul (qMul (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb))) d)
      (qMul (bt2n_bracket_M qOne x0 Mb) d)) :=
    bt2m_v_qLe_add2 hstepE hstep4
  have hstep6 : qEq (qAdd (qMul (qMul (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb))) d)
      (qMul (bt2n_bracket_M qOne x0 Mb) d)) (qMul (qAdd (qMul (qOfInt (8 : Int))
      (qAdd (bt2n_bracket_M qOne x0 Mb) (bt2n_bracket_M qOne x0 Mb)))
      (bt2n_bracket_M qOne x0 Mb)) d) :=
    bt2n_qEq_symm _ _ (bt2m_qAdd_mul _ _ d)
  have hKeps : qLt K eps := bt2m_qLt_of_le_lt
    (bt2_qLe_trans hstep5 (bt2m_qLe_of_qEq hstep6)) hdC
  have hKsmall : qLe K eps := bt2m_qLe_of_lt hKeps
  have hA' := bt2n_cLe_squeeze hKsmall hAK.1 hAK.2
  have hB' := bt2n_cLe_squeeze hKsmall hBK.1 hBK.2
  exact ⟨z, hA'.1, hA'.2, hB'.1, hB'.2⟩


/-! ---------------------------------------------------------------------------
(1) the unit circle at the rational level: |expRat a|^2 = 1 for |a|^2 <= 16.

The real part of `expRat a * expRat (-a)` is `cos a * cos (-a) - sin a * sin (-a)`.
Parity turns the second factor of each product into the first one, and the one-sided
sign law `btl3_cNeg_cMul_cNeg_self` turns the difference back into the sum
`cos a * cos a + sin a * sin a`, which is exactly `normSq`.  The product itself is
`cpxOne`, by `hadd` at the pair `(a, -a)` together with `T_BT_3_2_origin_rat`
and the respect lemmas of the two rational cuts.
--------------------------------------------------------------------------- -/

theorem btl2_normSq_one
    (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
      qLe (qMul y y) (qOfInt (16 : Int)) →
        qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
          cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    cEq (normSq (expRat a)) (ofRat qOne) := by
  have h16n : qLe (qMul (qNeg a) (qNeg a)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2m_qMul_neg_neg a a)) (bt2n_qEq_refl _) h16
  have hzero : qEq (qAdd a (qNeg a)) qZero := bt2n_qAdd_neg a
  have hzsq : qEq (qMul (qAdd a (qNeg a)) (qAdd a (qNeg a))) qZero :=
    bt2_qEq_trans (bt2_qMul_congr_left (a := qAdd a (qNeg a)) (a' := qZero)
      (b := qAdd a (qNeg a)) hzero) (bt2m_qMul_zero_left (qAdd a (qNeg a)))
  have h16s : qLe (qMul (qAdd a (qNeg a)) (qAdd a (qNeg a))) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2n_qEq_symm _ _ hzsq) (bt2n_qEq_refl _)
      (by decide : qLe qZero (qOfInt (16 : Int)))
  have hprod := hadd a (qNeg a) h16 h16n h16s
  have hzero' : cpxEq (expRat (qAdd a (qNeg a))) (expRat qZero) :=
    ⟨btlr_cosRatCut_respects hzero, btlr_sinRatCut_respects hzero⟩
  have hone : cpxEq (cpxMul (expRat a) (expRat (qNeg a))) cpxOne :=
    bt2n_cpxEq_trans (bt2n_cpxEq_symm hprod) (bt2n_cpxEq_trans hzero' T_BT_3_2_origin_rat)
  have hSr : IsReal (sinRatCut a) := by
    by_cases hge : qLe qZero a
    · exact btsr_sin_isReal_pos a hge h16
    · exact btsr_sin_isReal_neg a (btsq_qLt_of_not_qLe hge) h16
  have h1 : cEq (cMul (cosRatCut a) (cosRatCut (qNeg a))) (cMul (cosRatCut a) (cosRatCut a)) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg a)
  have h2 : cEq (cMul (sinRatCut a) (sinRatCut (qNeg a)))
      (cMul (sinRatCut a) (cNeg (sinRatCut a))) :=
    bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_sinRatCut_neg a h16)
  have h3 : cEq (cNeg (cMul (sinRatCut a) (sinRatCut (qNeg a))))
      (cMul (sinRatCut a) (sinRatCut a)) :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ h2)
      (btl3_cNeg_cMul_cNeg_self (sinRatCut a) hSr)
  have h4 : cEq (cSub (cMul (cosRatCut a) (cosRatCut (qNeg a)))
      (cMul (sinRatCut a) (sinRatCut (qNeg a))))
      (cAdd (cMul (cosRatCut a) (cosRatCut a)) (cMul (sinRatCut a) (sinRatCut a))) :=
    bt2n_cAdd_congr _ _ _ _ h1 h3
  exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ h4) hone.1


/-! ---------------------------------------------------------------------------
What the cut-level statement still needs.

The intended route is `cEq_of_near` (`bt2n_cEq_of_bracket_near`) between
`normSq (expI theta) = cosCut theta * cosCut theta + sinCut theta * sinCut theta` and
`ofRat qOne`: for each `eps`, bracket both cut-level trigonometric cuts at a rational
pair `(x1, x2)` of width `d`, show both sides lie within one width `K <= eps` of the
same centre `x1*x1 + x2*x2`, and take the Pythagorean gap into the same width.

Measured obstructions, in the order in which they block:

1. NO `IsCut (cosCut theta)`, `IsCut (sinCut theta)`.  `cMul_near_ofRat` (and
   `bt2_cMul_no_max`, needed by `cEq_of_near`) demand an `IsCut` argument for each
   factor; the library proves only `btl_no_max_cosCut` / `btl_no_max_sinCut` and no
   respects / nonempty / bounded / downward / located statement for either cut-level
   trigonometric cut.  (The `IsCut` arguments of `cMul_near_ofRat` are unused in its
   proof, but a term of that type must still be produced.)  This is the same gap the
   memory note "the general cMul locatedness brick" records for T.BT.3.2.
2. NO Archimedean choice of the truncation index.  The usable brackets of the two
   cut-level cuts are the inclusion lemmas `btl_cosCut_ge` / `btl_cosCut_le` and
   `btl_sinCut_ge_pos` / `btl_sinCut_le_pos` / `btl_sinCut_ge_neg` / `btl_sinCut_le_neg`:
   at a bracket `a <= theta <= b` of the window they give
   `ofRat (cosSum (2n+1) a - (b-a)) <= cosCut theta <= ofRat (cosSum (2n+2) a + (b-a))`
   and the sine analogue.  The centres are therefore Taylor truncations at `a`, and
   `|x1^2 + x2^2 - 1| <= eps` must be bought by making the truncation gap small: the
   library has explicit term bounds (`btsr_cosTerm_even_eq`, `btsr_E_le_major`,
   `bsp_cos_err_bound`, `bsp_sin_err_bound`) but no `exists n, |cosTerm n a| <= d`
   selection for a VARIABLE share `a` with `|a|^2 <= 16` (`bt3a_two_inv_lt_of` handles
   only the unit fraction side).
3. NO window clipping of the bracket of `theta`.  The inclusion lemmas require
   `-4 <= a <= b <= 4` on the CHOSEN bracket, while `bt2n_bracket_data_at` returns
   `|x| < M`, `d < M` and nothing about the position of `x` relative to `+-4`.
   A three-way case split on the position of `x` (using `cLt (ofRat (-4)) theta` for a
   member `>= -4`, and `ofRat 4` as an upper bound, since `theta < ofRat 4`) is
   needed to produce `a, b` inside the window with `b - a <= 3d`.
--------------------------------------------------------------------------- -/

end Qubiticks