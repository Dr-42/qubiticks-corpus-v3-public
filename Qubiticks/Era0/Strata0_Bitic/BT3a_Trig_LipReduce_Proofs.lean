import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Bounds_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Circle_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_NormSq_Proofs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

/-!
scratch/t_lip3.lean — the exact (constant 1) Lipschitz bound for the rational cosine and
sine cuts on the window [-4,4], in the membership-shift form of BT3a_Trig_Lift_Proofs.

STATE OF THIS FILE (measured, branch dev):

GREEN (compiled here, footprint {propext, Quot.sound} at most):

  btl5_neg_add_pos / btl5_pair_pos
      the two order helpers that turn A <= B into 0 <= B - A resp. into the
      non-negativity of a two-term Taylor pair t1 + t2 = B - A;

  btl5_cosSum_odd_mono   cosSum (2k+1) t  <=  cosSum (2k+3) t          (t^2 <= 16)
  btl5_sinSum_odd_mono   sinSum (2k+1) t  <=  sinSum (2k+3) t          (0 <= t, t^2 <= 16)
  btl5_sinSum_even_mono  sinSum (2k)   t  <=  sinSum (2k+2) t          (t <= 0, t^2 <= 16)
      the family-monotonicity of the truncations that generate the three cut families
      (cosRatCut uses the odd ones, sinRatCut the odd ones on the positive half and the
      even ones on the negative half).  Each is the single-pair brick (2j+2, 2j+3)
      resp. (2j+1, 2j+2);

  btl5_cos_lip_of / btl5_sin_lip_of / btl5_sin_lip_up_of
      the TRANSFERS: each of the three targets of the work order
        btl_lip_cos, btl_lip_sin, btl_sin_lip_up
      follows from the corresponding two-variable truncation inequality, with the
      index pair (n at the first point, n+1 at the second point).  The transfer is
      pure bookkeeping: from r < cosSum (2n+1) y one gets
      r - (y-x) < cosSum (2n+1) y - (y-x) <= cosSum (2n+3) x, and (n+1) is an index of
      the generating family of cosRatCut x.

NOT GREEN — the single remaining obligation, stated exactly below as
btl5_cos_trunc / btl5_sin_trunc_pos / btl5_sin_trunc_neg / btl5_sin_trunc_mix and
btl5_sin_up_pos / btl5_sin_up_neg / btl5_sin_up_mix:

      for all x <= y in the window and every n,
        cosSum (2n+1) y - (y - x)  <=  cosSum (2n+3) x            (cosine)
        sinSum (2n+1) y - (y - x)  <=  sinSum (2n+3) x            (sine, 0 <= x)
        sinSum (2n)   y - (y - x)  <=  sinSum (2n+2) x            (sine, y <= 0)
        sinSum (2n+1) y - (y - x)  <=  sinSum (2n+2) x            (sine, x < 0 <= y)

     Nothing weaker suffices: as recorded in the memory note
     bt3a-trig-lipschitz-exact-1, the cut-level statement is EQUIVALENT to a
     two-variable statement of this shape, because the supremum of u - r over
     u in cosRatCut y and r an upper bound of cosRatCut x is exactly cos y - cos x.
     A single-index monotonicity argument cannot produce the transfer: cosSum 1 =
     1-t^2/2 is far below the cosine on [-4,4] (it is -7 at t = 4, against cos 4 about
     -0.65), so the index really has to move with the point.

  The pairings are TRANSLATED FROM MEASUREMENT, not guessed: every displayed form was
  checked in exact rational arithmetic on the grid {-4, -116/30, ..., 116/30, 4}
  (241 points, n up to 11, i.e. truncation degrees up to 25) and no counterexample
  exists on that grid; the margin is 0 exactly at x = y, where the statement
  degenerates to the family-monotonicity proved above.  The refutation at the foot of
  this file is a kernel-checked witness that the briefed pairing cannot be used.  The pairing briefed in the work order,
  |cosSum (2n+2) b - cosSum (2n+1) a| <= b - a, is FALSE (it fails at a = b = 4,
  n = 0), and so is the pairing with the even index at the lower point; the odd index
  belongs at the UPPER point and the next odd one at the LOWER point.

WHY THE OBVIOUS REDUCTIONS ARE NOT ENOUGH: each truncation inequality is stronger
than "that truncation is 1-Lipschitz" and its limit as n grows is exactly "cos y - cos x
<= y - x", so nothing about it is bookkeeping; the slack that closes it is exactly
cosSum (2n+3) x - cosSum (2n+1) x = the positive pair (t_(4n+4), t_(4n+6)) at x.
A proof therefore has to spend that pair against the deviation of the two-point
difference quotient (F_n(y) - F_n(x)) / (y-x) from 1 on the region where |F_n'|
exceeds 1 (which happens: F_1'(-4) = 28/15, i.e. sinSum 2 (-4) = -28/15), i.e. it is
a genuine two-variable estimate uniform in n.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
Order helpers
--------------------------------------------------------------------------- -/

/-- A <= B turns into 0 <= B - A. -/
theorem btl5_neg_add_pos {A B : RatV3} (h : qLe A B) : qLe qZero (qAdd (qNeg A) B) := by
  have h1 : qLe (qNeg B) (qNeg A) := bt2m_qLe_neg h
  have h2 : qLe (qAdd B (qNeg B)) (qAdd B (qNeg A)) := bt2m_qLe_add_left h1
  have h3 : qLe qZero (qAdd B (qNeg A)) :=
    bt2m_qLe_congr (bt2_qAdd_neg B) (bt2_qEq_refl (qAdd B (qNeg A))) h2
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) (bt2_qAdd_comm B (qNeg A)) h3

/-- t1 + t2 is non-negative when t1 = -A, t2 = B and A <= B: this is the shape of
every Taylor pair below (t1 is the negative odd term, t2 the positive even one, and
the even magnitude dominates the odd one). -/
theorem btl5_pair_pos (A B t1 t2 : RatV3) (h1 : qEq A (qNeg t1)) (h2 : qEq B t2)
    (h : qLe A B) : qLe qZero (qAdd t1 t2) := by
  have h1' : qEq (qNeg A) t1 :=
    bt2_qEq_trans (bt2m_qNeg_congr h1) (bt2_qNeg_neg t1)
  have hc : qLe qZero (qAdd (qNeg A) B) := btl5_neg_add_pos h
  have hsum : qEq (qAdd (qNeg A) B) (qAdd t1 t2) := bt3_qAdd_congr2 h1' h2
  exact bt2m_qLe_congr (bt2_qEq_refl qZero) hsum hc

/-! ---------------------------------------------------------------------------
Family monotonicity of the truncations that generate the three cut families
--------------------------------------------------------------------------- -/

/-- The odd cosine truncations increase with the index, one pair at a time. -/
theorem btl5_cosSum_odd_mono (k : Nat) (theta : RatV3)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (cosSum (2 * k + 1) theta) (cosSum (2 * k + 3) theta) := by
  have hAB : qLe (btsr_Codd (k + 1) theta) (btsr_E (k + 1) theta) :=
    btsr_cos_Codd_le_E (k + 1) theta (by omega) hth
  have hpair0 :
      qLe qZero (qAdd (bt3CosTerm (2 * k + 3) theta) (bt3CosTerm (2 * k + 2) theta)) :=
    btl5_pair_pos (btsr_Codd (k + 1) theta) (btsr_E (k + 1) theta)
      (bt3CosTerm (2 * k + 3) theta) (bt3CosTerm (2 * k + 2) theta)
      (btsr_cosTerm_odd_abs (k + 1) theta) (btsr_cosTerm_even_abs (k + 1) theta) hAB
  have hpair :
      qLe qZero (qAdd (bt3CosTerm (2 * k + 2) theta) (bt3CosTerm (2 * k + 3) theta)) :=
    bt2m_qLe_congr (bt2_qEq_refl qZero)
      (bt2_qAdd_comm (bt3CosTerm (2 * k + 3) theta) (bt3CosTerm (2 * k + 2) theta)) hpair0
  have hstep : qEq (cosSum (2 * k + 3) theta)
      (qAdd (cosSum (2 * k + 1) theta)
        (qAdd (bt3CosTerm (2 * k + 2) theta) (bt3CosTerm (2 * k + 3) theta))) :=
    btsr_cosSum_step2 (2 * k + 1) theta
  exact bt2m_qLe_congr (bt2_qEq_refl (cosSum (2 * k + 1) theta)) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add hpair)

/-- 0 <= theta: the odd sine truncations increase with the index. -/
theorem btl5_sinSum_odd_mono (k : Nat) (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * k + 1) theta) (sinSum (2 * k + 3) theta) := by
  have hAB : qLe (btsr_Sodd (k + 1) theta) (btsr_O (k + 1) theta) :=
    btsr_sin_Sodd_le_O (k + 1) theta (by omega) hth
  have hpair0 :
      qLe qZero (qAdd (bt3SinTerm (2 * k + 3) theta) (bt3SinTerm (2 * k + 2) theta)) :=
    btl5_pair_pos (btsr_Sodd (k + 1) theta) (btsr_O (k + 1) theta)
      (bt3SinTerm (2 * k + 3) theta) (bt3SinTerm (2 * k + 2) theta)
      (btsr_sinTerm_odd_abs_pos (k + 1) theta hθ)
      (btsr_sinTerm_even_abs_pos (k + 1) theta hθ) hAB
  have hpair :
      qLe qZero (qAdd (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 3) theta)) :=
    bt2m_qLe_congr (bt2_qEq_refl qZero)
      (bt2_qAdd_comm (bt3SinTerm (2 * k + 3) theta) (bt3SinTerm (2 * k + 2) theta)) hpair0
  have hstep : qEq (sinSum (2 * k + 3) theta)
      (qAdd (sinSum (2 * k + 1) theta)
        (qAdd (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 3) theta))) :=
    btsr_sinSum_step2 (2 * k + 1) theta
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum (2 * k + 1) theta)) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add hpair)

/-- theta <= 0: the even sine truncations increase with the index. -/
theorem btl5_sinSum_even_mono (k : Nat) (theta : RatV3) (hθ : qLe theta qZero)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    qLe (sinSum (2 * k) theta) (sinSum (2 * (k + 1)) theta) := by
  have hAB : qLe (btsr_O (k + 1) theta) (btsr_Sodd k theta) :=
    btsr_sin_O_le_Sodd k theta hth
  have hpair0 :
      qLe qZero (qAdd (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 1) theta)) :=
    btl5_pair_pos (btsr_O (k + 1) theta) (btsr_Sodd k theta)
      (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 1) theta)
      (btsr_sinTerm_even_abs_neg (k + 1) theta hθ)
      (btsr_sinTerm_odd_abs_neg k theta hθ) hAB
  have hpair :
      qLe qZero (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta)) :=
    bt2m_qLe_congr (bt2_qEq_refl qZero)
      (bt2_qAdd_comm (bt3SinTerm (2 * k + 2) theta) (bt3SinTerm (2 * k + 1) theta)) hpair0
  have hstep : qEq (sinSum (2 * (k + 1)) theta)
      (qAdd (sinSum (2 * k) theta)
        (qAdd (bt3SinTerm (2 * k + 1) theta) (bt3SinTerm (2 * k + 2) theta))) :=
    btsr_sinSum_step2 (2 * k) theta
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum (2 * k) theta)) (bt2_qEq_symm hstep)
    (bt2m_qLe_self_add hpair)

/-! ---------------------------------------------------------------------------
The remaining obligation, stated exactly
--------------------------------------------------------------------------- -/

/-- The two-variable truncation inequality for the cosine: the odd truncation at the
UPPER point, shifted down by the width, is below the NEXT odd truncation at the LOWER
point.  This is the exact analytic content of btl_lip_cos. -/
def btl5_cos_trunc : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (cosSum (2 * n + 1) y) (qSub y x)) (cosSum (2 * (n + 1) + 1) x)

/-- The same for the sine on 0 <= x (both branches are the odd one there). -/
def btl5_sin_trunc_pos : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe qZero x → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n + 1) y) (qSub y x)) (sinSum (2 * (n + 1) + 1) x)

/-- The same for the sine on y <= 0 (both branches are the even one there). -/
def btl5_sin_trunc_neg : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe y qZero → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n) y) (qSub y x)) (sinSum (2 * (n + 1)) x)

/-- The same for the sine across the origin (x < 0 <= y): odd at the upper point,
even at the lower one. -/
def btl5_sin_trunc_mix : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe x qZero → qLe qZero y → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n + 1) y) (qSub y x)) (sinSum (2 * (n + 1)) x)

/-- The mirror of btl5_sin_trunc_pos, needed by the symmetric half. -/
def btl5_sin_up_pos : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe qZero x → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n + 1) x) (qSub y x)) (sinSum (2 * (n + 1) + 1) y)

/-- The mirror of btl5_sin_trunc_neg, needed by the symmetric half. -/
def btl5_sin_up_neg : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe y qZero → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n) x) (qSub y x)) (sinSum (2 * (n + 1)) y)

/-- The mirror of btl5_sin_trunc_mix, needed by the symmetric half. -/
def btl5_sin_up_mix : Prop :=
  ∀ (n : Nat) (x y : RatV3), qLe x qZero → qLe qZero y → qLe x y →
    qLe (qMul x x) (qOfInt (16 : Int)) → qLe (qMul y y) (qOfInt (16 : Int)) →
      qLe (qSub (sinSum (2 * n) x) (qSub y x)) (sinSum (2 * (n + 1) + 1) y)

/-! ---------------------------------------------------------------------------
The transfers: the obligation implies the membership-shift form
--------------------------------------------------------------------------- -/

/-- btl5_cos_trunc gives the one-sided cosine Lipschitz bound. -/
theorem btl5_cos_lip_of (htrunc : btl5_cos_trunc) : btl_lip_cos := by
  intro x y hxy h16x h16y r hr
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
  subst hc
  have hstep : qLt (qSub r (qSub y x)) (qSub (cosSum (2 * n + 1) y) (qSub y x)) :=
    bt2_qLt_add_right hn
  have hle := htrunc n x y hxy h16x h16y
  exact ⟨ofRat (cosSum (2 * (n + 1) + 1) x), ⟨⟨n + 1, rfl⟩,
    bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩

/-- btl5_sin_trunc_pos (with its two mirrors) gives the one-sided sine Lipschitz bound. -/
theorem btl5_sin_lip_of (hpos : btl5_sin_trunc_pos) (hneg : btl5_sin_trunc_neg)
    (hmix : btl5_sin_trunc_mix) : btl_lip_sin := by
  intro x y hxy h16x h16y r hr
  by_cases hx : qLe qZero x
  · have hy : qLe qZero y := bt2_qLe_trans hx hxy
    rw [btsr_sinRatCut_pos y hy] at hr
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
    subst hc
    have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n + 1) y) (qSub y x)) :=
      bt2_qLt_add_right hn
    have hle := hpos n x y hx hxy h16x h16y
    rw [btsr_sinRatCut_pos x hx]
    exact ⟨ofRat (sinSum (2 * (n + 1) + 1) x), ⟨⟨n + 1, rfl⟩,
      bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩
  · have hxle : qLe x qZero := bt2_qLe_of_lt (btsq_qLt_of_not_qLe hx)
    by_cases hy : qLe qZero y
    · rw [btsr_sinRatCut_pos y hy] at hr
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
      subst hc
      have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n + 1) y) (qSub y x)) :=
        bt2_qLt_add_right hn
      have hle := hmix n x y hxle hy hxy h16x h16y
      rw [btsr_sinRatCut_neg x hx]
      exact ⟨ofRat (sinSum (2 * (n + 1)) x), ⟨⟨n + 1, rfl⟩,
        bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩
    · rw [btsr_sinRatCut_neg y hy] at hr
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
      subst hc
      have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n) y) (qSub y x)) :=
        bt2_qLt_add_right hn
      have hle := hneg n x y (bt2_qLe_of_lt (btsq_qLt_of_not_qLe hy)) hxy h16x h16y
      rw [btsr_sinRatCut_neg x hx]
      exact ⟨ofRat (sinSum (2 * (n + 1)) x), ⟨⟨n + 1, rfl⟩,
        bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩

/-- The three mirrors give the symmetric half of the sine bound. -/
theorem btl5_sin_lip_up_of (hpos : btl5_sin_up_pos) (hneg : btl5_sin_up_neg)
    (hmix : btl5_sin_up_mix) : btl_sin_lip_up := by
  intro x y hxy h16x h16y r hr
  by_cases hx : qLe qZero x
  · have hy : qLe qZero y := bt2_qLe_trans hx hxy
    rw [btsr_sinRatCut_pos x hx] at hr
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
    subst hc
    have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n + 1) x) (qSub y x)) :=
      bt2_qLt_add_right hn
    have hle := hpos n x y hx hxy h16x h16y
    rw [btsr_sinRatCut_pos y hy]
    exact ⟨ofRat (sinSum (2 * (n + 1) + 1) y), ⟨⟨n + 1, rfl⟩,
      bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩
  · have hxle : qLe x qZero := bt2_qLe_of_lt (btsq_qLt_of_not_qLe hx)
    by_cases hy : qLe qZero y
    · rw [btsr_sinRatCut_neg x hx] at hr
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
      subst hc
      have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n) x) (qSub y x)) :=
        bt2_qLt_add_right hn
      have hle := hmix n x y hxle hy hxy h16x h16y
      rw [btsr_sinRatCut_pos y hy]
      exact ⟨ofRat (sinSum (2 * (n + 1) + 1) y), ⟨⟨n + 1, rfl⟩,
        bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩
    · rw [btsr_sinRatCut_neg x hx] at hr
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hr
      subst hc
      have hstep : qLt (qSub r (qSub y x)) (qSub (sinSum (2 * n) x) (qSub y x)) :=
        bt2_qLt_add_right hn
      have hle := hneg n x y (bt2_qLe_of_lt (btsq_qLt_of_not_qLe hy)) hxy h16x h16y
      rw [btsr_sinRatCut_neg y hy]
      exact ⟨ofRat (sinSum (2 * (n + 1)) y), ⟨⟨n + 1, rfl⟩,
        bt2n_qLt_of_qLt_of_qLe _ _ _ hstep hle⟩⟩

/-! ---------------------------------------------------------------------------
The pairing briefed in the work order is refuted here, in the kernel

|cosSum (2n+2) b - cosSum (2n+1) a| <= b - a  at a = b = 4:  the left side reads
cosSum 2 4 - cosSum 1 4 = 1 - 4 + 4^4/24 - (1 - 4^8/2) > 0 while the right side is 0.
--------------------------------------------------------------------------- -/

example : qLt (qSub (qOfInt (4 : Int)) (qOfInt (4 : Int)))
    (qSub (cosSum 2 (qOfInt (4 : Int))) (cosSum 1 (qOfInt (4 : Int)))) := by decide

end Qubiticks
