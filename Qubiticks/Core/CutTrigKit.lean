import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Pi_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Circle_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Located_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Uncond2_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
# CutTrigKit — the constructive cut-trig library over the T.BT.3.2 material

Reusable Stratum-0 support module (mapped to Stratum 0 in the percolation DAG,
matching Core/RingKit).  This module re-states the committed cut-level and
rational trigonometric material of the BT.3a pi and piHalf proofs under the
uniform names of the cut-trig API: the exact pi-over-two cosine and sine, the
sine-square closure, the rational sine lower bound and the cosine strict
decrease on the working window, and the coarse pi brackets 314/100 and
315/100.  Every theorem is a theorem with the committed BT.3a proofs (alias
composition); nothing imports Mathlib and the axiom footprint stays inside
{propext, Quot.sound}.

The cut-level unit circle, the addition formulas and the exact pi-over-four,
pi-over-six and pi-over-three values sit on the T.BT.3.2 unit-circle and
homomorphism statements, whose proof layer is next (MODEL.md Section 74).
-/

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace CutTrigKit

open Qubiticks

theorem cosCut_piHalf_eq_zero : cEq (cosCut piHalfCut) zero :=
  Qubiticks.btl12_cos_eq

theorem cosCut_piHalf_sq : cEq (cMul (cosCut piHalfCut) (cosCut piHalfCut)) zero :=
  Qubiticks.btl12_cos_mul_self

theorem sinCut_piHalf_sq : cEq (cMul (sinCut piHalfCut) (sinCut piHalfCut)) one :=
  Qubiticks.btl12_sin_sq

theorem sinCut_piHalf_pos : cLt zero (sinCut piHalfCut) :=
  Qubiticks.btl12_sin_pos

theorem sinRatCut_lower_1 (u : RatV3) (hu : qLt qZero u) (hu2 : qLe u qTwo) :
    cLe (ofRat (qMul btl10C3 u)) (sinRatCut u) :=
  Qubiticks.btl10_sin_lower u hu hu2

theorem cosRatCut_strict_lower (a b : RatV3) (ha : qLe qZero a)
    (hb : qLe b qTwo) (hab : qLt a b) :
    ∃ d : RatV3, qLt qZero d ∧ cLe (cAdd (cosRatCut b) (ofRat d)) (cosRatCut a) :=
  Qubiticks.btl10_cos_strict a b ha hb hab

theorem pi_lower_314 : cLt (ofRat ⟨314, 100, by decide⟩) piCut :=
  Qubiticks.btl11_pi_lower

theorem pi_upper_315 : cLt piCut (ofRat ⟨315, 100, by decide⟩) :=
  Qubiticks.btl11_pi_upper


/-! ## B. the core cut-trig laws (T.BT.3.2 export) -/

/-- The cut-level unit circle: on win 4 the squared modulus of the phase
exponential is one, cos^2 + sin^2 is one. -/
theorem cosCut_sq_add_sinCut_sq (theta : Cut)
    (h : InWindow (bt3Ratio 4 1 (by decide)) theta) :
    cEq (cAdd (cMul (cosCut theta) (cosCut theta))
        (cMul (sinCut theta) (sinCut theta))) (ofRat qOne) :=
  T_BT_3_2_unit_circle theta h

/-- The cosine addition formula: on win 2 the cosine of a sum is
cos cos - sin sin. -/
theorem cosCut_add (theta phi : Cut)
    (hT : InWindow (bt3Ratio 2 1 (by decide)) theta)
    (hP : InWindow (bt3Ratio 2 1 (by decide)) phi) :
    cEq (cosCut (cAdd theta phi))
      (cSub (cMul (cosCut theta) (cosCut phi))
        (cMul (sinCut theta) (sinCut phi))) :=
  (T_BT_3_2_hom theta phi hT hP).1

/-- The sine addition formula: on win 2 the sine of a sum is
cos sin + sin cos. -/
theorem sinCut_add (theta phi : Cut)
    (hT : InWindow (bt3Ratio 2 1 (by decide)) theta)
    (hP : InWindow (bt3Ratio 2 1 (by decide)) phi) :
    cEq (sinCut (cAdd theta phi))
      (cAdd (cMul (cosCut theta) (sinCut phi))
        (cMul (sinCut theta) (cosCut phi))) :=
  (T_BT_3_2_hom theta phi hT hP).2

/-- The cosine double-angle formula: on win 2, cos (theta + theta) is cos^2 - sin^2. -/
theorem cosCut_double (theta : Cut)
    (h : InWindow (bt3Ratio 2 1 (by decide)) theta) :
    cEq (cosCut (cAdd theta theta))
      (cSub (cMul (cosCut theta) (cosCut theta))
        (cMul (sinCut theta) (sinCut theta))) :=
  cosCut_add theta theta h h

/-- The sine double-angle formula: on win 2,
sin (theta + theta) is 2 sin theta cos theta, the doubled product written as the
sum of the two equal terms (the cut product has no general scalar-distributivity
law, so the "2 times" is carried by the repeated sum). -/
theorem sinCut_double (theta : Cut)
    (h : InWindow (bt3Ratio 2 1 (by decide)) theta) :
    cEq (sinCut (cAdd theta theta))
      (cAdd (cMul (sinCut theta) (cosCut theta))
        (cMul (sinCut theta) (cosCut theta))) := by
  have h1 : cEq (sinCut (cAdd theta theta))
      (cAdd (cMul (cosCut theta) (sinCut theta))
        (cMul (sinCut theta) (cosCut theta))) := sinCut_add theta theta h h
  have h2 : cEq (cMul (cosCut theta) (sinCut theta))
      (cMul (sinCut theta) (cosCut theta)) := T_BT_2_2_cMul_comm (cosCut theta) (sinCut theta)
  exact bt2n_cEq_trans _ _ _ h1 (bt2n_cAdd_congr _ _ _ _ h2 (bt2_cEq_refl _))


/-! ## C. the square-order bricks (grade-school cut analysis)

These are the order bricks the cut-level special angles need: for a non-negative cut
the four-quadrant product collapses to the non-negative product of its positive part,
so the square is monotone on the non-negative cuts, and a cut whose square lies below
one lies below one. -/

/-- A non-negative cut is its own positive part. -/
theorem cPosPart_eq_of_nonneg (a : Cut) (hcut : IsCut a) (h0 : cLe zero a) :
    cEq (cPosPart a) a := by
  have hnm : no_max a := hcut.2.2.2.2
  have hdown : downward a := hcut.2.2.2.1
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · exact hdown x q hx hqx
    · exact h0 q hq0
  · intro hq
    by_cases hq0 : qLt q qZero
    · exact Or.inr hq0
    · left
      have hqge : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hq0
      obtain ⟨x, hx, hqx⟩ := hnm q hq
      exact ⟨x, hx, bt2n_qLt_of_qLe_of_qLt qZero q x hqge hqx, hqx⟩

/-- The positive part of the negation of a non-negative cut is zero. -/
theorem cPosPart_cNeg_eq_zero (a : Cut) (h0 : cLe zero a) :
    cEq (cPosPart (cNeg a)) zero := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hq0)
    · obtain ⟨r, hup, hxr⟩ := hx
      have hnx0 : qLt (qNeg x) qZero :=
        (bt2_qLt_congr_right bt2n_qNeg_qZero).mpr (bt2n_qNeg_lt qZero x hx0)
      have hmem : a.L (qNeg x) := h0 (qNeg x) hnx0
      have h1 : qLt (qNeg x) r := hup (qNeg x) hmem
      have h2 : qLt r (qNeg x) := (bt2n_qNeg_lt_iff r x).mpr hxr
      exact absurd h1 (bt2n_qLt_asymm r (qNeg x) h2)
    · exact hq0
  · intro hq
    exact Or.inr hq

/-- For a non-negative cut the square is the non-negative-quadrant product of the
positive part with itself: the other three quadrants vanish. -/
theorem cMul_self_eq_nonneg (a : Cut) (h0 : cLe zero a) :
    cEq (cMul a a) (cMulNonneg (cPosPart a) (cPosPart a)) := by
  have hpn : cEq (cPosPart (cNeg a)) zero := cPosPart_cNeg_eq_zero a h0
  have hB : cEq (cMulNonneg (cPosPart a) (cPosPart (cNeg a))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpn)
      (bt2n_cMulNonneg_zero_right _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpn (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpn hpn)
      (bt2n_cMulNonneg_zero_left _)
  have hz0 : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have hNB : cEq (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hB) bt2n_cNeg_zero
  have hNC : cEq (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hC) bt2n_cNeg_zero
  have hCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNC hD) hz0
  have hBCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a))))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNB hCD) hz0
  have hquad : cEq (cMul a a)
      (cAdd (cMulNonneg (cPosPart a) (cPosPart a))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))))) :=
    bt2n_cMul_quad a a _ _ _ _
      (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
  refine bt2n_cEq_trans _ _ _ hquad ?_
  refine bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hBCD) ?_
  exact bt2n_cAdd_zero_right (cMulNonneg (cPosPart a) (cPosPart a))
    (bt2n_downward_cMulNonneg _ _) (bt2n_no_max_cMulNonneg _ _)

/-- **The square is monotone on the non-negative cuts.** -/
theorem cLe_cMul_self {a b : Cut} (h0a : cLe zero a) (h0b : cLe zero b) (hab : cLe a b) :
    cLe (cMul a a) (cMul b b) := by
  have h1 : cLe (cMul a a) (cMulNonneg (cPosPart a) (cPosPart a)) :=
    bt2m_cLe_of_cEq (cMul_self_eq_nonneg a h0a)
  have h2 : cLe (cMulNonneg (cPosPart a) (cPosPart a))
      (cMulNonneg (cPosPart b) (cPosPart b)) :=
    bt2m_cMulNonneg_mono (bt2m_cPosPart_mono hab) (bt2m_cPosPart_mono hab)
  have h3 : cLe (cMulNonneg (cPosPart b) (cPosPart b)) (cMul b b) :=
    bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ (cMul_self_eq_nonneg b h0b))
  exact btl2_cLe_trans h1 (btl2_cLe_trans h2 h3)

/-- A cut whose square lies below one lies below one. -/
theorem cLe_one_of_cMul_self_le_one (a : Cut) (hcut : IsCut a)
    (hcam : cLe (cMul a a) (ofRat qOne)) : cLe a (ofRat qOne) := by
  have hnm : no_max a := hcut.2.2.2.2
  intro q hq
  by_cases hlt : qLt q qOne
  · exact hlt
  · exfalso
    have hq1 : qLe qOne q := bt2n_qLe_of_not_qLt q qOne hlt
    obtain ⟨r, hr, hqr⟩ := hnm q hq
    have hr1 : qLt qOne r := bt2n_qLt_of_qLe_of_qLt qOne q r hq1 hqr
    have hr0 : qLt qZero r := bt2n_qLt_trans qZero qOne r bt2n_qZero_lt_qOne hr1
    obtain ⟨s, hs, hrs⟩ := hnm r hr
    have hs0 : qLt qZero s := bt2n_qLt_trans qZero r s hr0 hrs
    have hcp : (cPosPart a).L r := Or.inl ⟨s, hs, hs0, hrs⟩
    have hrr : qLt r (qMul r r) := btl2_lt_mul_self hr1
    have hmem : (cMul a a).L r := btl2_cMul_self_mem_of_pos hcp hr0 hrr
    exact absurd (hcam r hmem) (bt2n_qLt_asymm qOne r hr1)


/-- A positive cut is non-negative, in the lower-set sense. -/
theorem cLe_zero_of_cLt_zero (a : Cut) (h0 : cLe zero a) : cLe zero a := h0

/-- **A square below one is below its own base.**  For a non-negative cut below one,
every member of the square is a member of the cut: the positive-quadrant product
`x * y` of two members stays below the member `x` because the other factor is below one. -/
theorem cLe_cMul_self_self (a : Cut) (hcut : IsCut a) (h0 : cLe zero a)
    (hle1 : cLe a (ofRat qOne)) : cLe (cMul a a) a := by
  have hdown : downward a := hcut.2.2.2.1
  have hnonneg := cMul_self_eq_nonneg a h0
  have hbase : cLe (cMulNonneg (cPosPart a) (cPosPart a)) a := by
    intro p hp
    rcases hp with hp0 | ⟨x, y, hx, hy, hx0, hy0, hpxy⟩
    · exact h0 p hp0
    · rcases hx with ⟨x', hx', -, hxx'⟩ | hxneg
      · rcases hy with ⟨y', hy', -, hyy'⟩ | hyneg
        · have hax : a.L x := hdown x' x hx' hxx'
          have hay : a.L y := hdown y' y hy' hyy'
          have hy1 : qLt y qOne := hle1 y hay
          have hmul : qLe (qMul x y) (qMul x qOne) :=
            bt2m_qLe_mul_left (a := y) (b := qOne) (c := x)
              (bt2m_qLe_of_lt hy1) (bt2m_qLe_of_lt hx0)
          have hxq : qEq (qMul x qOne) x := bt2_qMul_one x
          have hle_x : qLe (qMul x y) x :=
            bt2m_qLe_congr (bt2n_qEq_refl (qMul x y)) hxq hmul
          exact hdown x p hax (bt2n_qLt_of_qLt_of_qLe p (qMul x y) x hpxy hle_x)
        · exact absurd hy0 (bt2n_qLt_asymm y qZero hyneg)
      · exact absurd hx0 (bt2n_qLt_asymm x qZero hxneg)
  have h1 : cLe (cMul a a) (cMulNonneg (cPosPart a) (cPosPart a)) := bt2m_cLe_of_cEq hnonneg
  exact btl2_cLe_trans h1 hbase

/-- **`sin (pi/2)` is one.**  The square is one and the sine is positive, so the sine is
pinned between one and one: the upper bound is `a^2 <= 1 => a <= 1`, and the lower bound
is `a^2 <= a` at `a <= 1` together with the square itself being one. -/
theorem sinCut_piHalf_eq_one : cEq (sinCut piHalfCut) (ofRat qOne) := by
  have hcut : IsCut (sinCut piHalfCut) := btl5_sinCut_isCut piHalfCut btl12_piHalf_win4
  have hdown : downward (sinCut piHalfCut) := btl5_sinCut_downward piHalfCut
  obtain ⟨q0, hq0, hnq⟩ := sinCut_piHalf_pos
  have hq0ge : qLe qZero q0 := bt2n_qLe_of_not_qLt q0 qZero hnq
  have h0 : cLe zero (sinCut piHalfCut) := by
    intro q hq
    exact hdown q0 q hq0 (bt2n_qLt_of_qLt_of_qLe q qZero q0 hq hq0ge)
  have hsq : cEq (cMul (sinCut piHalfCut) (sinCut piHalfCut)) (ofRat qOne) := sinCut_piHalf_sq
  have hle1 : cLe (sinCut piHalfCut) (ofRat qOne) :=
    cLe_one_of_cMul_self_le_one _ hcut (bt2m_cLe_of_cEq hsq)
  have hsqle : cLe (cMul (sinCut piHalfCut) (sinCut piHalfCut)) (sinCut piHalfCut) :=
    cLe_cMul_self_self _ hcut h0 hle1
  intro q
  exact ⟨fun hq => hle1 q hq, fun hq => hsqle q ((hsq q).mpr hq)⟩

/-- The cut-level cosine and sine respect cut equality of their arguments.  Both are
defined through a bracketing pair `(a, b)` with `a` below the argument and `b` above it,
and cut equality preserves exactly those two facts. -/
theorem cosCut_congr {theta phi : Cut} (h : cEq theta phi) :
    cEq (cosCut theta) (cosCut phi) := by
  have hup : ∀ b, upper theta b ↔ upper phi b := by
    intro b
    constructor
    · intro hb s hs
      exact hb s ((h s).mpr hs)
    · intro hb s hs
      exact hb s ((h s).mp hs)
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, hLa, hub, hmem⟩
    exact ⟨a, b, ha, hb, (h a).mp hLa, (hup b).mp hub, hmem⟩
  · rintro ⟨a, b, ha, hb, hLa, hub, hmem⟩
    exact ⟨a, b, ha, hb, (h a).mpr hLa, (hup b).mpr hub, hmem⟩

/-- The cut-level sine respects cut equality of its argument. -/
theorem sinCut_congr {theta phi : Cut} (h : cEq theta phi) :
    cEq (sinCut theta) (sinCut phi) := by
  have hup : ∀ b, upper theta b ↔ upper phi b := by
    intro b
    constructor
    · intro hb s hs
      exact hb s ((h s).mpr hs)
    · intro hb s hs
      exact hb s ((h s).mp hs)
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, hLa, hub, hmem⟩
    exact ⟨a, b, ha, hb, (h a).mp hLa, (hup b).mp hub, hmem⟩
  · rintro ⟨a, b, ha, hb, hLa, hub, hmem⟩
    exact ⟨a, b, ha, hb, (h a).mpr hLa, (hup b).mpr hub, hmem⟩

/-- A positive rational scalar times a non-negative cut is the non-negative-quadrant
product: for `p > 0` the positive part of `ofRat p` is `ofRat p` itself and the positive
part of its negation is zero, so three of the four quadrants vanish. -/
theorem cMul_ofRat_eq_nonneg {p : RatV3} (hp : qLt qZero p) {b : Cut}
    (h0 : cLe zero b) :
    cEq (cMul (ofRat p) b) (cMulNonneg (ofRat p) (cPosPart b)) := by
  have hpp : cEq (cPosPart (ofRat p)) (ofRat p) := bt2m_cPosPart_ofRat_pos hp
  have hpneg : ¬ qLt qZero (qNeg p) := by
    intro hlt
    have h1 : qLt p (qNeg qZero) := (bt2n_qNeg_lt_iff p qZero).mpr hlt
    have h2 : qLt p qZero :=
      (bt2_qLt_congr_right bt2n_qNeg_qZero).mp h1
    exact bt2n_qLt_asymm qZero p hp h2
  have hqe : qEq (bt2m_posPart (qNeg p)) qZero := by
    rw [bt2m_posPart_neg hpneg]
  have hnp0 : cEq (cPosPart (cNeg (ofRat p))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2m_cPosPart_cNeg_ofRat p)
      (bt2n_cEq_trans _ _ _
        (bt2m_ofRat_congr hqe)
        T_BT_2_2_ofRat_zero)
  have hnb : cEq (cPosPart (cNeg b)) zero := cPosPart_cNeg_eq_zero b h0
  have hz : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have hB : cEq (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hnb)
      (bt2n_cMulNonneg_zero_right _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b)) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hnp0 (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hnp0 hnb)
      (bt2n_cMulNonneg_zero_left _)
  have hNB : cEq (cNeg (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg b)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hB) bt2n_cNeg_zero
  have hNC : cEq (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hC) bt2n_cNeg_zero
  have hCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b)))
      (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg b)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNC hD) hz
  have hBCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg b))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b)))
        (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg b))))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNB hCD) hz
  have hquad : cEq (cMul (ofRat p) b)
      (cAdd (cMulNonneg (cPosPart (ofRat p)) (cPosPart b))
        (cAdd (cNeg (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg b))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b)))
            (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg b)))))) :=
    bt2n_cMul_quad (ofRat p) b _ _ _ _
      (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
  have hstep : cEq (cAdd (cMulNonneg (cPosPart (ofRat p)) (cPosPart b))
      (cAdd (cNeg (cMulNonneg (cPosPart (ofRat p)) (cPosPart (cNeg b))))
        (cAdd (cNeg (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart b)))
          (cMulNonneg (cPosPart (cNeg (ofRat p))) (cPosPart (cNeg b))))))
      (cAdd (cMulNonneg (cPosPart (ofRat p)) (cPosPart b)) zero) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hBCD
  refine bt2n_cEq_trans _ _ _ hquad ?_
  refine bt2n_cEq_trans _ _ _ hstep ?_
  refine bt2n_cEq_trans _ _ _
    (bt2n_cAdd_zero_right (cMulNonneg (cPosPart (ofRat p)) (cPosPart b))
      (bt2n_downward_cMulNonneg _ _) (bt2n_no_max_cMulNonneg _ _)) ?_
  exact bt2n_cMulNonneg_congr _ _ _ _ hpp (bt2n_cEq_refl _)

/-! ## D. the exact cut-level special angles

The three angle cuts are positive rational multiples of the half turn and of the full
turn; each lies strictly inside the open window, so section B applies. -/

/-- The quarter turn, `pi/4`, as the half turn halved. -/
def piQuarter : Cut := cMul (ofRat qHalf) piHalfCut

/-- The third of a turn, `pi/3`, as the full turn thirded. -/
def piThird : Cut := cMul (ofRat qThird) piCut

/-- The sixth of a turn, `pi/6`, as the half turn thirded. -/
def piSixth : Cut := cMul (ofRat qThird) piHalfCut


/-! ## F. the transfer kit: locatedness closures and the rational-between transfer

The four items here are the plumbing the special-angle and double-angle theorems
consume: the locatedness closures for the affine and multiplicative cut
operations (a located cut scaled by a positive rational, negated, or added to a
located cut is located), the realness of the three special angles and of their
shifts by rational deltas, and the between-transfer lemmas that pin cosCut and
sinCut at a bounded located argument between the two rational-level boundary
values. -/

/-- A non-negative cut puts everything below minus two: the -2 window side of
every non-negative angle. -/
theorem cLt_neg2_of_nonneg {X : Cut} (h0 : cLe zero X) :
    cLt (ofRat (qNeg (qOfInt (2 : Int)))) X := by
  refine ⟨qNeg qOne, ?_, ?_⟩
  · have hneg : (ofRat qZero).L (qNeg qOne) := by decide
    exact h0 (qNeg qOne) hneg
  · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (qOfInt (2 : Int))))

/-- The half turn is bounded above by two. -/
theorem piHalf_upper_two : cLe piHalfCut (ofRat qTwo) := by
  intro q hq
  have hq' : qLt q (bt3Ratio 11 7 (by decide)) := btl11_piHalf_upper q hq
  exact bt2n_qLt_of_qLt_of_qLe q (bt3Ratio 11 7 (by decide)) qTwo hq'
    (by decide : qLe (bt3Ratio 11 7 (by decide)) qTwo)

/-- The half turn is non-negative. -/
theorem piHalf_nonneg : cLe zero piHalfCut := by
  have hdown : downward piHalfCut := btl10_piHalf_isCut.2.2.2.1
  intro q hq
  have hq' : qLt q btl12Y :=
    bt2n_qLt_of_qLt_of_qLe q qZero btl12Y hq (bt2m_qLe_of_lt btl12Y_pos)
  exact hdown btl12Y q btl12Y_mem hq'

/-- The rational cosine is antitone on the working window. -/
theorem cosRatCut_decreasing {a b : RatV3} (ha : qLe qZero a) (hb : qLe b qTwo)
    (hab : qLe a b) : cLe (cosRatCut b) (cosRatCut a) := by
  rcases bt2n_qLt_trichotomy a b with hab_lt | sheq | hba
  · obtain ⟨d, hd0, hbd⟩ := btl10_cos_strict a b ha hb hab_lt
    have hleft : cLe (cosRatCut b) (cAdd (cosRatCut b) (ofRat d)) := by
      refine btl2_cLe_cAdd_left (cosRatCut b) (ofRat d) ?_ ?_
      · have hb0 : qLe qZero b := bt2_qLe_trans ha hab
        have hb16 : qLe (qMul b b) (qOfInt (16 : Int)) :=
          btl_sq_le_sixteen b (bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) hb0)
            (bt2_qLe_trans hb (by decide : qLe qTwo (qOfInt (4 : Int))))
        exact bspx_no_max_cosRatCut b hb16
      · intro q hq
        exact bt2n_qLt_of_qLt_of_qLe q qZero d hq (bt2m_qLe_of_lt hd0)
    exact btl2_cLe_trans hleft hbd
  · apply bt2m_cLe_of_cEq
    exact btlr_cosRatCut_respects (bt2n_qEq_symm _ _ sheq)
  · exfalso
    exact bt2m_not_qLt_of_qLe hab hba

/-- The rational cut at a share is located. -/
theorem ofRat_located (r : RatV3) : Located (ofRat r) := by
  intro p q hpq
  by_cases hpr : qLt p r
  · exact Or.inl hpr
  · right
    intro hqr
    exact hpr (bt2n_qLt_of_qLt_of_qLe p q r hpq (bt2m_qLe_of_lt hqr))

/-- The rational cut at a share is a real cut. -/
theorem isReal_ofRat (r : RatV3) : IsReal (ofRat r) :=
  ⟨T_BT_2_2_ofRat_isCut r, ofRat_located r⟩

/-- From an element below a cut and an upper bound above it: the cut is pinned
between the two rational cuts (the near form, at a possibly wider width d <= eps). -/
theorem near_to_bracket {C : Cut} (hdown : downward C) {z d eps : RatV3}
    (hde : qLe d eps) (hm : C.L (qSub z d)) (hu : upper C (qAdd z d)) :
    cLe (ofRat (qSub z eps)) C ∧ cLe C (ofRat (qAdd z eps)) := by
  constructor
  · intro r hr
    have hnegle : qLe (qNeg eps) (qNeg d) := bt2m_qLe_neg hde
    have h1 : qLe (qSub z eps) (qSub z d) :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_refl _)
        (by
          change qLe (qAdd z (qNeg eps)) (qAdd z (qNeg d))
          exact bt2m_qLe_add_left hnegle)
    exact hdown (qSub z d) r hm (bt2n_qLt_of_qLt_of_qLe r (qSub z eps) (qSub z d) hr h1)
  · intro s hs
    have h1 : qLe (qAdd z d) (qAdd z eps) := bt2m_qLe_add_left hde
    exact bt2n_qLt_of_qLt_of_qLe s (qAdd z d) (qAdd z eps) (hu s hs) h1


/-! ### F1. the locatedness closures: negation, sum, positive rational scaling -/

/-- The negation of a located cut is located. -/
theorem cNeg_located (a : Cut) (ha : IsReal a) : Located (cNeg a) := by
  refine btl9_near_located (cNeg a) ?_
  intro eps heps
  let h := qMul qHalf eps
  have hh : qLt qZero h := btl2_half_pos heps
  obtain ⟨x, M, hM0, hdM, hxM, hxMlo, hxa, hax⟩ := bt2n_bracket_data a ha h hh
  have hna : bt2n_near a x h := by
    constructor
    · exact hxa (qSub x h) (bt2_qSub_lt_self hh)
    · intro s hs
      exact hax s hs
  have hnneg : bt2n_near (cNeg a) (qNeg x) (qAdd h h) := bt2n_near_cNeg hh hna
  have hle : qLe (qAdd h h) eps := bt2m_qLe_of_qEq (btl2_half_add_half eps)
  have hdown : downward (cNeg a) := (T_BT_2_2_cNeg_isCut a ha.1).2.2.2.1
  refine ⟨qNeg x, ?_⟩
  exact near_to_bracket (C := cNeg a) hdown hle hnneg.1 hnneg.2

/-- The sum of two located cuts is located. -/
theorem cAdd_located (a b : Cut) (ha : IsReal a) (hb : IsReal b) : Located (cAdd a b) := by
  refine btl9_near_located (cAdd a b) ?_
  intro eps heps
  let h := qMul qHalf eps
  have hh : qLt qZero h := btl2_half_pos heps
  obtain ⟨xa, Ma, hMa0, hdMa, hxaMa, hxaMa', hxa, haxa⟩ := bt2n_bracket_data a ha h hh
  obtain ⟨xb, Mb, hMb0, hdMb, hxbMb, hxbMb', hxb, hbxb⟩ := bt2n_bracket_data b hb h hh
  have hna : bt2n_near a xa h := by
    constructor
    · exact hxa (qSub xa h) (bt2_qSub_lt_self hh)
    · intro s hs
      exact haxa s hs
  have hnb : bt2n_near b xb h := by
    constructor
    · exact hxb (qSub xb h) (bt2_qSub_lt_self hh)
    · intro s hs
      exact hbxb s hs
  have hnmA : no_max a := ha.1.2.2.2.2
  have hnmB : no_max b := hb.1.2.2.2.2
  have hnsum : bt2n_near (cAdd a b) (qAdd xa xb) (qAdd h h) :=
    bt2n_near_cAdd hnmA hnmB hh hh hna hnb
  have hle : qLe (qAdd h h) eps := bt2m_qLe_of_qEq (btl2_half_add_half eps)
  have hdown : downward (cAdd a b) := (T_BT_2_2_cAdd_isCut a b ha.1 hb.1).2.2.2.1
  refine ⟨qAdd xa xb, ?_⟩
  exact near_to_bracket (C := cAdd a b) hdown hle hnsum.1 hnsum.2

/-- A positive rational scalar times a located cut is located. The bracket bound
bt2n_bracket_M d x Mb = d + (1 + |x| + |Mb|) is linear in d, so the 8 M d width of
the product sandwich is absorbed by the Archimedean step with a d-free bound. -/
theorem cMul_ofRat_located {p : RatV3} (_hp : qLt qZero p) {b : Cut} (hb : IsReal b) :
    Located (cMul (ofRat p) b) := by
  let a : Cut := ofRat p
  have hR : IsReal a := isReal_ofRat p
  obtain ⟨x0b, hx0b⟩ := hb.1.2.1
  obtain ⟨Mb0, hMb0⟩ := hb.1.2.2.1
  let Ca := qAdd (qAdd qOne (bt2m_yabs (qSub p qOne))) (bt2m_yabs (qAdd p qOne))
  let Cb := qAdd (qAdd qOne (bt2m_yabs x0b)) (bt2m_yabs Mb0)
  let UB0 := qAdd (qAdd qOne Ca) (qAdd (qAdd qOne Cb) qOne)
  have hA : qLe qZero (bt2m_yabs (qSub p qOne)) := bt2m_yabs_nonneg _
  have hB : qLe qZero (bt2m_yabs (qAdd p qOne)) := bt2m_yabs_nonneg _
  have hC1 : qLe qZero (bt2m_yabs x0b) := bt2m_yabs_nonneg _
  have hC2 : qLe qZero (bt2m_yabs Mb0) := bt2m_yabs_nonneg _
  have hCa1 : qLe qOne Ca := by
    have h1 : qLe qOne (qAdd qOne (bt2m_yabs (qSub p qOne))) :=
      bt2m_qLe_self_add (a := qOne) (d := bt2m_yabs (qSub p qOne)) hA
    have h2 : qLe (qAdd qOne (bt2m_yabs (qSub p qOne))) Ca :=
      bt2m_qLe_self_add (a := qAdd qOne (bt2m_yabs (qSub p qOne))) (d := bt2m_yabs (qAdd p qOne)) hB
    exact bt2_qLe_trans h1 h2
  have hCb1 : qLe qOne Cb := by
    have h1 : qLe qOne (qAdd qOne (bt2m_yabs x0b)) :=
      bt2m_qLe_self_add (a := qOne) (d := bt2m_yabs x0b) hC1
    have h2 : qLe (qAdd qOne (bt2m_yabs x0b)) Cb :=
      bt2m_qLe_self_add (a := qAdd qOne (bt2m_yabs x0b)) (d := bt2m_yabs Mb0) hC2
    exact bt2_qLe_trans h1 h2
  have hCa1pos : qLt qZero Ca := bt2n_qLt_of_qLt_of_qLe qZero qOne Ca (by decide : qLt qZero qOne) hCa1
  have hCb1pos : qLt qZero Cb := bt2n_qLt_of_qLt_of_qLe qZero qOne Cb (by decide : qLt qZero qOne) hCb1
  have hA1pos : qLt qZero (qAdd qOne Ca) := by
    have hlt : qLt qOne (qAdd qOne Ca) := bt2n_qAdd_self_lt qOne Ca hCa1pos
    exact bt2n_qLt_trans qZero qOne (qAdd qOne Ca) (by decide : qLt qZero qOne) hlt
  have hA2pos : qLt qZero (qAdd (qAdd qOne Cb) qOne) := by
    have hbase : qLt qZero (qAdd qOne Cb) := by
      have hltb : qLt qOne (qAdd qOne Cb) := bt2n_qAdd_self_lt qOne Cb hCb1pos
      exact bt2n_qLt_trans qZero qOne (qAdd qOne Cb) (by decide : qLt qZero qOne) hltb
    have hlt : qLt (qAdd qOne Cb) (qAdd (qAdd qOne Cb) qOne) :=
      bt2n_qAdd_self_lt (qAdd qOne Cb) qOne (by decide : qLt qZero qOne)
    exact bt2n_qLt_trans qZero (qAdd qOne Cb) (qAdd (qAdd qOne Cb) qOne) hbase hlt
  have hUB0pos : qLt qZero UB0 := by
    have hlt : qLt (qAdd qOne Ca) UB0 :=
      bt2n_qAdd_self_lt (qAdd qOne Ca) (qAdd (qAdd qOne Cb) qOne) hA2pos
    exact bt2n_qLt_trans qZero (qAdd qOne Ca) UB0 hA1pos hlt
  have hC1pos : qLt qZero (qMul (qOfInt (8 : Int)) UB0) := by
    have h0 : qLt (qMul (qOfInt (8 : Int)) qZero) (qMul (qOfInt (8 : Int)) UB0) :=
      bt2_qMul_lt_mul_left_pos (a := qZero) (b := UB0) (c := qOfInt (8 : Int)) hUB0pos
        (by decide : qLt qZero (qOfInt (8 : Int)))
    exact (bt2_qLt_congr_left (bt2_qEq_symm (bt2m_qMul_zero_right (qOfInt (8 : Int))))).mp h0
  refine btl9_near_located (cMul a b) ?_
  intro eps heps
  obtain ⟨d, hd0, hd1, hCd⟩ := bt2n_small_delta_lt_one hC1pos heps
  have hpx0 : a.L (qSub p qOne) := by
    show qLt (qSub p qOne) p
    exact bt2_qSub_lt_self (y := p) (e := qOne) (by decide : qLt qZero qOne)
  have hpM : upper a (qAdd p qOne) := by
    intro s hs
    exact bt2n_qLt_of_qLt_of_qLe s p (qAdd p qOne) hs
      (bt2m_qLe_of_lt (bt2n_qAdd_self_lt p qOne (by decide : qLt qZero qOne)))
  let Ma := bt2n_bracket_M d (qSub p qOne) (qAdd p qOne)
  let Mb := bt2n_bracket_M d x0b Mb0
  obtain ⟨x, hMa0, hdMa, hxMa, hxMa', hxa, hax⟩ :=
    bt2n_bracket_data_at a hR d (qSub p qOne) (qAdd p qOne) hpx0 hpM hd0
  obtain ⟨y, hMb0b, hdMb, hyMb, hyMb', hyb, hby⟩ := bt2n_bracket_data_at b hb d x0b Mb0 hx0b hMb0 hd0
  let M := qAdd Ma (qAdd Mb qOne)
  have hMa0' : qLe qZero Ma := bt2m_qLe_of_lt hMa0
  have hMb0' : qLe qZero Mb := bt2m_qLe_of_lt hMb0b
  have hMbD : qLt Mb (qAdd Mb qOne) := bt2n_qAdd_self_lt Mb qOne (by decide : qLt qZero qOne)
  have hD : qLt qZero (qAdd Mb qOne) := bt2m_qLt_of_le_lt hMb0' hMbD
  have hstep : qLe (qAdd Mb qOne) (qAdd Ma (qAdd Mb qOne)) :=
    bt2n_qLe_add_nonneg_left Ma (qAdd Mb qOne) hMa0'
  have hMaM : qLt Ma (qAdd Ma (qAdd Mb qOne)) := bt2n_qAdd_self_lt Ma (qAdd Mb qOne) hD
  have hMbM : qLt Mb (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hMbD hstep
  have hMpos : qLt qZero (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hD hstep
  have hdM : qLt d (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hdMa (bt2m_qLe_of_lt hMaM)
  have hxM : qLt x (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hxMa (bt2m_qLe_of_lt hMaM)
  have hxM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) x :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMaM) hxMa'
  have hyM : qLt y (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hyMb (bt2m_qLe_of_lt hMbM)
  have hyM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) y :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMbM) hyMb'
  have hres := cMul_near_ofRat a b hR.1 hb.1 x y d (qAdd Ma (qAdd Mb qOne))
    hxa hax hyb hby hd0 hdM hMpos hxM hxM' hyM hyM'
  -- the width 8 M d is absorbed by C1 d < eps:  M <= UB0, and 8 (UB0 d) = C1 d
  have hMa_le : qLe Ma (qAdd d Ca) :=
    bt2m_qLe_of_qEq (bt2n_bracket_M_lin d (qSub p qOne) (qAdd p qOne))
  have hMb_le : qLe Mb (qAdd d Cb) :=
    bt2m_qLe_of_qEq (bt2n_bracket_M_lin d x0b Mb0)
  have hd01 : qLe d qOne := bt2m_qLe_of_lt hd1
  have hMa_le' : qLe Ma (qAdd qOne Ca) :=
    bt2_qLe_trans hMa_le (bt2m_qLe_add_right (a := d) (b := qOne) (c := Ca) hd01)
  have hMb_le' : qLe Mb (qAdd qOne Cb) :=
    bt2_qLe_trans hMb_le (bt2m_qLe_add_right (a := d) (b := qOne) (c := Cb) hd01)
  have h1 : qLe (qAdd Mb qOne) (qAdd (qAdd qOne Cb) qOne) :=
    bt2m_qLe_add_right (a := Mb) (b := qAdd qOne Cb) (c := qOne) hMb_le'
  have hMle : qLe (qAdd Ma (qAdd Mb qOne)) UB0 :=
    bt2_qLe_trans (bt2m_qLe_add_right (a := Ma) (b := qAdd qOne Ca) (c := qAdd Mb qOne) hMa_le')
      (bt2m_qLe_add_left (a := qAdd Mb qOne) (b := qAdd (qAdd qOne Cb) qOne)
        (c := qAdd qOne Ca) h1)
  have hd0le : qLe qZero d := bt2m_qLe_of_lt hd0
  have h1w : qLe (qMul (qAdd Ma (qAdd Mb qOne)) d) (qMul UB0 d) :=
    bt2m_qLe_mul_right hMle hd0le
  have h2w : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))
      (qMul (qOfInt (8 : Int)) (qMul UB0 d)) :=
    bt2m_qLe_mul_left (a := qMul (qAdd Ma (qAdd Mb qOne)) d) (b := qMul UB0 d)
      (c := qOfInt (8 : Int)) h1w (by decide : qLe qZero (qOfInt (8 : Int)))
  have h3w : qEq (qMul (qOfInt (8 : Int)) (qMul UB0 d)) (qMul (qMul (qOfInt (8 : Int)) UB0) d) :=
    bt2n_qEq_symm _ _ (bt2_qMul_assoc (qOfInt (8 : Int)) UB0 d)
  have hwle : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) (qMul (qMul (qOfInt (8 : Int)) UB0) d) :=
    bt2_qLe_trans h2w (bt2m_qLe_of_qEq h3w)
  have hw : qLt (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) eps :=
    bt2m_qLt_of_le_lt hwle hCd
  have hwle2 : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) eps :=
    bt2m_qLe_of_lt hw
  let z := qMul x y
  have hzi : cLe (ofRat (qSub z eps)) (cMul a b) := by
    intro r hr
    have hneg : qLe (qNeg eps) (qNeg (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      bt2m_qLe_neg hwle2
    have h1 : qLe (qSub z eps) (qSub z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_refl _)
        (by
          change qLe (qAdd z (qNeg eps))
            (qAdd z (qNeg (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))))
          exact bt2m_qLe_add_left hneg)
    exact hres.1 r (bt2n_qLt_of_qLt_of_qLe r (qSub z eps)
      (qSub z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) hr h1)
  have hzu : cLe (cMul a b) (ofRat (qAdd z eps)) := by
    intro s hs
    have h1 : qLt s (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      hres.2 s hs
    have h2 : qLe (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) (qAdd z eps) :=
      bt2m_qLe_add_left (a := qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) (b := eps) (c := z) hwle2
    exact bt2n_qLt_of_qLt_of_qLe s
      (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)))
      (qAdd z eps) h1 h2
  refine ⟨z, hzi, hzu⟩

/-- A positive rational scalar times a real cut is real. -/
theorem cMul_ofRat_isReal {p : RatV3} (hp : qLt qZero p) {b : Cut} (hb : IsReal b) :
    IsReal (cMul (ofRat p) b) :=
  ⟨T_BT_2_2_cMul_isCut (ofRat p) b (T_BT_2_2_ofRat_isCut p) hb.1, cMul_ofRat_located hp hb⟩

/-! ### F2. the special angles are real cuts; monotone scalar bounds -/

/-- An upper bound of the second factor bounds the non-negative-product scaling. -/
theorem upper_cAdd {a b : Cut} {u v : RatV3} (hu : upper a u) (hv : upper b v) :
    upper (cAdd a b) (qAdd u v) := by
  intro s hs
  rcases hs with ⟨x, y, hx, hy, hsxy⟩
  exact bt2_qLt_trans hsxy (bt2_qAdd_lt_add (hu x hx) (hv y hy))

/-! A non-negative cut stays non-negative under scaling by a positive rational. -/
theorem cMul_ofRat_nonneg {p : RatV3} (hp : qLt qZero p) {x : Cut}
    (hcut : IsCut x) (h0 : cLe zero x) : cLe zero (cMul (ofRat p) x) := by
  have href : cEq (cMul (ofRat p) x) (cMulNonneg (ofRat p) (cPosPart x)) :=
    cMul_ofRat_eq_nonneg hp h0
  have hpp : cEq (cPosPart x) x := cPosPart_eq_of_nonneg x hcut h0
  have hred : cEq (cMul (ofRat p) x) (cMulNonneg (ofRat p) x) :=
    bt2n_cEq_trans _ _ _ href (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpp)
  intro q hq
  exact (hred q).mpr (Or.inl hq)

/-- A positive rational times a non-negative cut is bounded by the scaled upper bound
of the factor, strictly for every element: q < x1 * x2 < p * u <= T. -/
theorem cMul_ofRat_upper {p : RatV3} (hp : qLt qZero p) {x : Cut}
    (hcut : IsCut x) (h0 : cLe zero x) {u T : RatV3} (hup : upper x u)
    (hu0 : qLt qZero u) (h : qLe (qMul p u) T) :
    cLe (cMul (ofRat p) x) (ofRat T) := by
  have href : cEq (cMul (ofRat p) x) (cMulNonneg (ofRat p) (cPosPart x)) :=
    cMul_ofRat_eq_nonneg hp h0
  have hpp : cEq (cPosPart x) x := cPosPart_eq_of_nonneg x hcut h0
  have hred : cEq (cMul (ofRat p) x) (cMulNonneg (ofRat p) x) :=
    bt2n_cEq_trans _ _ _ href (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpp)
  have hP0 : qLt (qMul u qZero) (qMul u p) :=
    bt2_qMul_lt_mul_left_pos (a := qZero) (b := p) (c := u) hp hu0
  have hP1 : qLt qZero (qMul u p) :=
    (bt2_qLt_congr_left (bt2m_qMul_zero_right u)).mp hP0
  have hP : qLt qZero (qMul p u) :=
    (bt2_qLt_congr_right (bt2_qMul_comm u p)).mp hP1
  have hTpos : qLt qZero T := bt2n_qLt_of_qLt_of_qLe qZero (qMul p u) T hP h
  intro q hq
  have hq' : (cMulNonneg (ofRat p) x).L q := (hred q).mp hq
  rcases hq' with hq0 | ⟨x1, x2, hx1, hx2, hx10, hx20, hqx⟩
  · exact bt2n_qLt_trans q qZero T hq0 hTpos
  · have hx2u : qLt x2 u := hup x2 hx2
    have h1 : qLt (qMul x1 x2) (qMul p x2) := bt2_qMul_lt_mul_right_pos hx1 hx20
    have h2 : qLt (qMul p x2) (qMul p u) := bt2_qMul_lt_mul_left_pos (a := x2) (b := u) (c := p) hx2u hp
    have h3 : qLt q (qMul p u) := bt2_qLt_trans hqx (bt2_qLt_trans h1 h2)
    exact bt2n_qLt_of_qLt_of_qLe q (qMul p u) T h3 h

/-- From an upper bound strictly below a rational: the cut sits strictly below it. -/
theorem cLt_of_cLe_lt {X : Cut} {u v : RatV3} (hu : qLt u v) (hX : cLe X (ofRat u)) :
    cLt X (ofRat v) := by
  refine ⟨u, ?_, ?_⟩
  · exact hu
  · intro hm
    exact bt2n_qLt_irrefl u (hX u hm)

/-! The three special angles are real, as are their rational-shift differences. -/

theorem piQuarter_isReal : IsReal piQuarter :=
  cMul_ofRat_isReal (by decide : qLt qZero qHalf) btl12_piHalf_isReal

theorem piSixth_isReal : IsReal piSixth :=
  cMul_ofRat_isReal (by decide : qLt qZero qThird) btl12_piHalf_isReal

theorem piThird_isReal : IsReal piThird :=
  cMul_ofRat_isReal (by decide : qLt qZero qThird) btl11_piCut_isReal

theorem piSixth_sub_delta_isReal (d : RatV3) : IsReal (cSub piSixth (ofRat d)) := by
  have hneg : IsReal (cNeg (ofRat d)) :=
    ⟨T_BT_2_2_cNeg_isCut (ofRat d) (T_BT_2_2_ofRat_isCut d), cNeg_located (ofRat d) (isReal_ofRat d)⟩
  change IsReal (cAdd piSixth (cNeg (ofRat d)))
  exact ⟨T_BT_2_2_cAdd_isCut piSixth (cNeg (ofRat d)) piSixth_isReal.1 hneg.1,
    cAdd_located piSixth (cNeg (ofRat d)) piSixth_isReal hneg⟩

theorem piThird_sub_delta_isReal (d : RatV3) : IsReal (cSub piThird (ofRat d)) := by
  have hneg : IsReal (cNeg (ofRat d)) :=
    ⟨T_BT_2_2_cNeg_isCut (ofRat d) (T_BT_2_2_ofRat_isCut d), cNeg_located (ofRat d) (isReal_ofRat d)⟩
  change IsReal (cAdd piThird (cNeg (ofRat d)))
  exact ⟨T_BT_2_2_cAdd_isCut piThird (cNeg (ofRat d)) piThird_isReal.1 hneg.1,
    cAdd_located piThird (cNeg (ofRat d)) piThird_isReal hneg⟩

/-! ### F3. the window memberships of the special angles -/

theorem piQuarter_nonneg : cLe zero piQuarter :=
  cMul_ofRat_nonneg (by decide : qLt qZero qHalf) btl10_piHalf_isCut piHalf_nonneg

theorem piQuarter_upper_11_14 : cLe piQuarter (ofRat (bt3Ratio 11 14 (by decide))) :=
  cMul_ofRat_upper (by decide : qLt qZero qHalf) btl10_piHalf_isCut piHalf_nonneg
    btl11_piHalf_upper (by decide : qLt qZero (bt3Ratio 11 7 (by decide)))
    (by decide : qLe (qMul qHalf (bt3Ratio 11 7 (by decide))) (bt3Ratio 11 14 (by decide)))

theorem piQuarter_win2 : InWindow (bt3Ratio 2 1 (by decide)) piQuarter := by
  refine ⟨piQuarter_isReal, ?_, ?_⟩
  · refine ⟨qNeg qOne, ?_, ?_⟩
    · exact piQuarter_nonneg (qNeg qOne) (by decide : (ofRat qZero).L (qNeg qOne))
    · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (bt3Ratio 2 1 (by decide))))
  · exact cLt_of_cLe_lt (by decide : qLt (bt3Ratio 11 14 (by decide)) (bt3Ratio 2 1 (by decide)))
      piQuarter_upper_11_14

theorem piQuarter_win4 : InWindow (bt3Ratio 4 1 (by decide)) piQuarter := by
  refine ⟨piQuarter_isReal, ?_, ?_⟩
  · refine ⟨qNeg qOne, ?_, ?_⟩
    · exact piQuarter_nonneg (qNeg qOne) (by decide : (ofRat qZero).L (qNeg qOne))
    · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (bt3Ratio 4 1 (by decide))))
  · exact cLt_of_cLe_lt (by decide : qLt (bt3Ratio 11 14 (by decide)) (bt3Ratio 4 1 (by decide)))
      piQuarter_upper_11_14

theorem piSixth_nonneg : cLe zero piSixth :=
  cMul_ofRat_nonneg (by decide : qLt qZero qThird) btl10_piHalf_isCut piHalf_nonneg

theorem piSixth_upper_11_21 : cLe piSixth (ofRat (bt3Ratio 11 21 (by decide))) :=
  cMul_ofRat_upper (by decide : qLt qZero qThird) btl10_piHalf_isCut piHalf_nonneg
    btl11_piHalf_upper (by decide : qLt qZero (bt3Ratio 11 7 (by decide)))
    (by decide : qLe (qMul qThird (bt3Ratio 11 7 (by decide))) (bt3Ratio 11 21 (by decide)))

theorem piSixth_win2 : InWindow (bt3Ratio 2 1 (by decide)) piSixth := by
  refine ⟨piSixth_isReal, ?_, ?_⟩
  · refine ⟨qNeg qOne, ?_, ?_⟩
    · exact piSixth_nonneg (qNeg qOne) (by decide : (ofRat qZero).L (qNeg qOne))
    · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (bt3Ratio 2 1 (by decide))))
  · exact cLt_of_cLe_lt (by decide : qLt (bt3Ratio 11 21 (by decide)) (bt3Ratio 2 1 (by decide)))
      piSixth_upper_11_21

theorem piCut_nonneg : cLe zero piCut := by
  have hZ : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have hmono : cLe (cAdd zero zero) (cAdd piHalfCut piHalfCut) :=
    bt2m_cAdd_mono piHalf_nonneg piHalf_nonneg
  exact btl2_cLe_trans (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hZ)) hmono

theorem piThird_nonneg : cLe zero piThird :=
  cMul_ofRat_nonneg (by decide : qLt qZero qThird) btl11_piCut_isReal.1 piCut_nonneg

theorem piThird_upper_22_21 : cLe piThird (ofRat (bt3Ratio 22 21 (by decide))) := by
  have hupc : upper piCut (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide))) :=
    upper_cAdd btl11_piHalf_upper btl11_piHalf_upper
  exact cMul_ofRat_upper (by decide : qLt qZero qThird) btl11_piCut_isReal.1 piCut_nonneg hupc
    (by decide : qLt qZero (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide))))
    (by decide : qLe (qMul qThird (qAdd (bt3Ratio 11 7 (by decide)) (bt3Ratio 11 7 (by decide)))) (bt3Ratio 22 21 (by decide)))

theorem piThird_win2 : InWindow (bt3Ratio 2 1 (by decide)) piThird := by
  refine ⟨piThird_isReal, ?_, ?_⟩
  · refine ⟨qNeg qOne, ?_, ?_⟩
    · exact piThird_nonneg (qNeg qOne) (by decide : (ofRat qZero).L (qNeg qOne))
    · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (bt3Ratio 2 1 (by decide))))
  · exact cLt_of_cLe_lt (by decide : qLt (bt3Ratio 22 21 (by decide)) (bt3Ratio 2 1 (by decide)))
      piThird_upper_22_21

/-! ### F4. the pi-over-four sum and the double angle -/

/-- The quarter turn reduces to the non-negative product: its three negative quadrants vanish. -/
theorem piQuarter_eq_cMulNonneg : cEq piQuarter (cMulNonneg (ofRat qHalf) piHalfCut) := by
  have href : cEq (cMul (ofRat qHalf) piHalfCut) (cMulNonneg (ofRat qHalf) (cPosPart piHalfCut)) :=
    cMul_ofRat_eq_nonneg (by decide : qLt qZero qHalf) piHalf_nonneg
  have hpp : cEq (cPosPart piHalfCut) piHalfCut :=
    cPosPart_eq_of_nonneg piHalfCut btl10_piHalf_isCut piHalf_nonneg
  exact bt2n_cEq_trans _ _ _ href
    (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpp)

/-- The quarter turn is strictly positive. -/
theorem piQuarter_pos : cLt zero piQuarter := by
  have hnm : no_max piHalfCut := btl10_piHalf_isCut.2.2.2.2
  obtain ⟨x, hxmem, hbx⟩ := hnm btl12Y btl12Y_mem
  let w := qMul qHalf btl12Y
  refine ⟨w, ?_, ?_⟩
  · have hx0 : qLt qZero x := bt2_qLt_trans btl12Y_pos hbx
    have hwlt : qLt w (qMul qHalf x) := by
      unfold w
      exact bt2_qMul_lt_mul_left_pos (a := btl12Y) (b := x) (c := qHalf) hbx
        (by decide : qLt qZero qHalf)
    have hwpos : qLe qZero w := bt2m_qLe_of_lt (by decide : qLt qZero w)
    obtain ⟨t2, z2, ht2, hz2, ht20, hz20, hwz⟩ := bt2m_density hwpos hx0 hwlt
    exact (piQuarter_eq_cMulNonneg w).mpr (Or.inr ⟨t2, z2, ht2,
      (btl10_piHalf_isCut.2.2.2.1 x z2 hxmem hz2), ht20, hz20, hwz⟩)
  · exact (by decide : ¬ qLt w qZero)

/-! 0 < 2 m follows from 0 < m: the inverse of the multiplication by two. -/
theorem qLt_zero_of_mul_two {m : RatV3} (h : qLt qZero (qMul (qOfInt (2 : Int)) m)) :
    qLt qZero m := by
  rcases bt2n_qLt_trichotomy m qZero with hm | heq | hz
  · exfalso
    have h1 : qLt (qMul (qOfInt (2 : Int)) m) qZero := by
      have h0 : qLt (qMul (qOfInt (2 : Int)) m) (qMul (qOfInt (2 : Int)) qZero) :=
        bt2_qMul_lt_mul_left_pos (a := m) (b := qZero) (c := qOfInt (2 : Int)) hm
          (by decide : qLt qZero (qOfInt (2 : Int)))
      exact (bt2_qLt_congr_right (bt2m_qMul_zero_right (qOfInt (2 : Int)))).mp h0
    exact bt2n_qLt_asymm (qMul (qOfInt (2 : Int)) m) qZero h1 h
  · exfalso
    have h1a : qEq (qMul (qOfInt (2 : Int)) m) (qMul (qOfInt (2 : Int)) qZero) :=
      bt2_qMul_congr_right (a := qOfInt (2 : Int)) heq
    have h1 : qEq (qMul (qOfInt (2 : Int)) m) qZero :=
      bt2n_qEq_trans _ _ _ h1a (bt2m_qMul_zero_right (qOfInt (2 : Int)))
    exact bt2m_not_qLt_of_qLe (bt2m_qLe_of_qEq h1) h
  · exact hz

/-- A positive cut doubled is the rational two times the cut. -/
theorem cAdd_self_eq_mul_two (a : Cut) (ha : IsCut a) (hpos : cLt zero a) :
    cEq (cAdd a a) (cMul (ofRat qTwo) a) := by
  obtain ⟨p0, hp0, hnp0⟩ := hpos
  have hp0nn : qLe qZero p0 := bt2n_qLe_of_not_qLt p0 qZero hnp0
  have hdown : downward a := ha.2.2.2.1
  have hnm : no_max a := ha.2.2.2.2
  have hq0p0 : qLe qZero (qAdd p0 p0) := by
    have h1 : qLe (qAdd qZero qZero) (qAdd p0 p0) :=
      bt2_qLe_trans (bt2m_qLe_add_right (a := qZero) (b := p0) (c := qZero) hp0nn)
        (bt2m_qLe_add_left (a := qZero) (b := p0) (c := p0) hp0nn)
    exact bt2m_qLe_congr (by decide : qEq (qAdd qZero qZero) qZero) (bt2n_qEq_refl _) h1
  have hz0a : cLe zero a := by
    intro q hq
    exact hdown p0 q hp0 (bt2n_qLt_of_qLt_of_qLe q qZero p0 hq hp0nn)
  have hred : cEq (cMul (ofRat qTwo) a) (cMulNonneg (ofRat qTwo) a) :=
    bt2n_cEq_trans _ _ _ (cMul_ofRat_eq_nonneg (by decide : qLt qZero qTwo) hz0a)
      (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) (cPosPart_eq_of_nonneg a ha hz0a))
  have hmain : cEq (cAdd a a) (cMulNonneg (ofRat qTwo) a) := by
    intro q
    constructor
    · rintro ⟨x, y, hx, hy, hq⟩
      by_cases hqneg : qLt q qZero
      · exact Or.inl hqneg
      · have hqnn : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hqneg
        by_cases hxy : qLe x y
        · have hb : qLt q (qAdd y y) :=
            bt2n_qLt_of_qLt_of_qLe q (qAdd x y) (qAdd y y) hq
              (bt2m_qLe_add_right (a := x) (b := y) (c := y) hxy)
          have hq2m : qLt q (qMul (qOfInt (2 : Int)) y) :=
            bt2n_qLt_of_qLt_of_qLe q (qAdd y y) (qMul (qOfInt (2 : Int)) y) hb
              (bt2m_qLe_of_qEq (bt2n_add_self y))
          have hypos : qLt qZero y := qLt_zero_of_mul_two
            (bt2n_qLt_of_qLe_of_qLt qZero q (qMul (qOfInt (2 : Int)) y) hqnn hq2m)
          obtain ⟨t, z, ht, hzy, ht0, hz0, hqz⟩ := bt2m_density hqnn hypos hq2m
          exact Or.inr ⟨t, z, ht, hdown y z hy hzy, ht0, hz0, hqz⟩
        · have hyx : qLt y x := btsq_qLt_of_not_qLe hxy
          have hb : qLt q (qAdd x x) :=
            bt2n_qLt_of_qLt_of_qLe q (qAdd x y) (qAdd x x) hq
              (bt2m_qLe_add_left (a := y) (b := x) (c := x) (bt2m_qLe_of_lt hyx))
          have hq2m : qLt q (qMul (qOfInt (2 : Int)) x) :=
            bt2n_qLt_of_qLt_of_qLe q (qAdd x x) (qMul (qOfInt (2 : Int)) x) hb
              (bt2m_qLe_of_qEq (bt2n_add_self x))
          have hxpos : qLt qZero x := qLt_zero_of_mul_two
            (bt2n_qLt_of_qLe_of_qLt qZero q (qMul (qOfInt (2 : Int)) x) hqnn hq2m)
          obtain ⟨t, z, ht, hzx, ht0, hz0, hqz⟩ := bt2m_density hqnn hxpos hq2m
          exact Or.inr ⟨t, z, ht, hdown x z hx hzx, ht0, hz0, hqz⟩
    · rintro (hneg | ⟨t, y, ht, hy, ht0, hy0, hqty⟩)
      · exact ⟨p0, p0, hp0, hp0, bt2n_qLt_of_qLt_of_qLe q qZero (qAdd p0 p0) hneg hq0p0⟩
      · obtain ⟨m, hm, hym⟩ := hnm y hy
        have h2y : qLt (qMul (qOfInt (2 : Int)) y) (qMul (qOfInt (2 : Int)) m) :=
          bt2_qMul_lt_mul_left_pos (a := y) (b := m) (c := qOfInt (2 : Int)) hym
            (by decide : qLt qZero (qOfInt (2 : Int)))
        have hty : qLt (qMul t y) (qMul (qOfInt (2 : Int)) y) :=
          bt2_qMul_lt_mul_right_pos ht hy0
        have hchain : qLt q (qMul (qOfInt (2 : Int)) m) :=
          bt2_qLt_trans hqty (bt2_qLt_trans hty h2y)
        have hsum : qLt q (qAdd m m) :=
          bt2n_qLt_of_qLt_of_qLe q (qMul (qOfInt (2 : Int)) m) (qAdd m m) hchain
            (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ (bt2n_add_self m)))
        exact ⟨m, m, hm, hm, hsum⟩
  exact bt2n_cEq_trans _ _ _ hmain (bt2n_cEq_symm _ _ hred)

/-- pi/4 + pi/4 is pi/2: the half-turn doubles to itself. -/
theorem piQuarter_add_self : cEq (cAdd piQuarter piQuarter) piHalfCut := by
  have htwoR : IsReal (ofRat qTwo) := isReal_ofRat qTwo
  have hhalfR : IsReal (ofRat qHalf) := isReal_ofRat qHalf
  have hpiR : IsReal piHalfCut := btl12_piHalf_isReal
  have hself : cEq (cAdd piQuarter piQuarter) (cMul (ofRat qTwo) piQuarter) :=
    cAdd_self_eq_mul_two piQuarter (T_BT_2_2_cMul_isCut (ofRat qHalf) piHalfCut
      (T_BT_2_2_ofRat_isCut qHalf) btl10_piHalf_isCut) piQuarter_pos
  have hstep1 : cEq (cMul (ofRat qTwo) piQuarter)
      (cMul (ofRat qTwo) (cMul (ofRat qHalf) piHalfCut)) :=
    bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) (bt2n_cEq_refl _)
  have hstep2 : cEq (cMul (ofRat qTwo) (cMul (ofRat qHalf) piHalfCut))
      (cMul (cMul (ofRat qTwo) (ofRat qHalf)) piHalfCut) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cMul_assoc (ofRat qTwo) (ofRat qHalf) piHalfCut htwoR hhalfR hpiR)
  have hstep3 : cEq (cMul (cMul (ofRat qTwo) (ofRat qHalf)) piHalfCut)
      (cMul (ofRat (qMul qTwo qHalf)) piHalfCut) :=
    bt2n_cMul_congr _ _ _ _
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_mul qTwo qHalf)) (bt2_cEq_refl _)
  have hstep4 : cEq (cMul (ofRat (qMul qTwo qHalf)) piHalfCut)
      (cMul (ofRat qOne) piHalfCut) :=
    bt2n_cMul_congr _ _ _ _ (bt2m_ofRat_congr (by decide : qEq (qMul qTwo qHalf) qOne))
      (bt2_cEq_refl _)
  have hstep5 : cEq (cMul (ofRat qOne) piHalfCut) (cMul one piHalfCut) :=
    bt2n_cMul_congr _ _ _ _ T_BT_2_2_ofRat_one (bt2_cEq_refl _)
  have hstep6 : cEq (cMul one piHalfCut) piHalfCut :=
    bt2n_cEq_trans _ _ _ (T_BT_2_2_cMul_comm one piHalfCut) (T_BT_2_2_cMul_one piHalfCut hpiR)
  have hchain : cEq (cMul (ofRat qTwo) piQuarter) piHalfCut :=
    bt2n_cEq_trans _ _ _ hstep1 (bt2n_cEq_trans _ _ _ hstep2 (bt2n_cEq_trans _ _ _ hstep3
      (bt2n_cEq_trans _ _ _ hstep4 (bt2n_cEq_trans _ _ _ hstep5 hstep6))))
  exact bt2n_cEq_trans _ _ _ hself hchain

/-! ### F5. the transfer input lemmas -/

/-- A cut bracketed by positive rationals below two is real and sits in window 4. -/
theorem bracketed_win4 (theta : Cut) (hreal : IsReal theta) (lo hi : RatV3)
    (hlo0 : qLt qZero lo) (hhi2 : qLe hi qTwo)
    (hlo : cLe (ofRat lo) theta) (hhi : cLe theta (ofRat hi)) :
    InWindow (bt3Ratio 4 1 (by decide)) theta := by
  refine ⟨hreal, ?_, ?_⟩
  · have h0 : cLe zero theta := by
      intro q hq
      have hql : qLt q lo := bt2n_qLt_trans q qZero lo hq hlo0
      exact hlo q hql
    refine ⟨qNeg qOne, ?_, ?_⟩
    · exact h0 (qNeg qOne) (by decide : (ofRat qZero).L (qNeg qOne))
    · exact (by decide : ¬ qLt (qNeg qOne) (qNeg (bt3Ratio 4 1 (by decide))))
  · have h2 : cLe theta (ofRat qTwo) := btl2_cLe_trans hhi (btl2_ofRat_le hhi2)
    exact cLt_of_cLe_lt (by decide : qLt qTwo (bt3Ratio 4 1 (by decide))) h2

/-! ## G. the product locatedness: cMul of two located cuts is located -/

/-- The product of two located cuts is located.  The product bracket supplies one
uniform bound M dominating both centres and the width, and M is linear in d
(M <= C + d), so d is chosen tiny by bt2n_small_delta_lt_one to absorb the
product error 8 M d below eps. -/
theorem cMul_located {a b : Cut} (ha : IsReal a) (hb : IsReal b) : Located (cMul a b) := by
  obtain ⟨x0a, hx0a⟩ := ha.1.2.1
  obtain ⟨Mba, hMba⟩ := ha.1.2.2.1
  obtain ⟨x0b, hx0b⟩ := hb.1.2.1
  obtain ⟨Mbb, hMbb⟩ := hb.1.2.2.1
  let Ca := qAdd (qAdd qOne (bt2m_yabs x0a)) (bt2m_yabs Mba)
  let Cb := qAdd (qAdd qOne (bt2m_yabs x0b)) (bt2m_yabs Mbb)
  let UB0 := qAdd (qAdd qOne Ca) (qAdd (qAdd qOne Cb) qOne)
  have hA : qLe qZero (bt2m_yabs x0a) := bt2m_yabs_nonneg _
  have hB : qLe qZero (bt2m_yabs Mba) := bt2m_yabs_nonneg _
  have hC1 : qLe qZero (bt2m_yabs x0b) := bt2m_yabs_nonneg _
  have hC2 : qLe qZero (bt2m_yabs Mbb) := bt2m_yabs_nonneg _
  have hCa1 : qLe qOne Ca := by
    have h1 : qLe qOne (qAdd qOne (bt2m_yabs x0a)) :=
      bt2m_qLe_self_add (a := qOne) (d := bt2m_yabs x0a) hA
    have h2 : qLe (qAdd qOne (bt2m_yabs x0a)) Ca :=
      bt2m_qLe_self_add (a := qAdd qOne (bt2m_yabs x0a)) (d := bt2m_yabs Mba) hB
    exact bt2_qLe_trans h1 h2
  have hCb1 : qLe qOne Cb := by
    have h1 : qLe qOne (qAdd qOne (bt2m_yabs x0b)) :=
      bt2m_qLe_self_add (a := qOne) (d := bt2m_yabs x0b) hC1
    have h2 : qLe (qAdd qOne (bt2m_yabs x0b)) Cb :=
      bt2m_qLe_self_add (a := qAdd qOne (bt2m_yabs x0b)) (d := bt2m_yabs Mbb) hC2
    exact bt2_qLe_trans h1 h2
  have hCa1pos : qLt qZero Ca :=
    bt2n_qLt_of_qLt_of_qLe qZero qOne Ca (by decide : qLt qZero qOne) hCa1
  have hCb1pos : qLt qZero Cb :=
    bt2n_qLt_of_qLt_of_qLe qZero qOne Cb (by decide : qLt qZero qOne) hCb1
  have hA1pos : qLt qZero (qAdd qOne Ca) := by
    have hlt : qLt qOne (qAdd qOne Ca) := bt2n_qAdd_self_lt qOne Ca hCa1pos
    exact bt2n_qLt_trans qZero qOne (qAdd qOne Ca) (by decide : qLt qZero qOne) hlt
  have hA2pos : qLt qZero (qAdd (qAdd qOne Cb) qOne) := by
    have hbase : qLt qZero (qAdd qOne Cb) := by
      have hltb : qLt qOne (qAdd qOne Cb) := bt2n_qAdd_self_lt qOne Cb hCb1pos
      exact bt2n_qLt_trans qZero qOne (qAdd qOne Cb) (by decide : qLt qZero qOne) hltb
    have hlt : qLt (qAdd qOne Cb) (qAdd (qAdd qOne Cb) qOne) :=
      bt2n_qAdd_self_lt (qAdd qOne Cb) qOne (by decide : qLt qZero qOne)
    exact bt2n_qLt_trans qZero (qAdd qOne Cb) (qAdd (qAdd qOne Cb) qOne) hbase hlt
  have hUB0pos : qLt qZero UB0 := by
    have hlt : qLt (qAdd qOne Ca) UB0 :=
      bt2n_qAdd_self_lt (qAdd qOne Ca) (qAdd (qAdd qOne Cb) qOne) hA2pos
    exact bt2n_qLt_trans qZero (qAdd qOne Ca) UB0 hA1pos hlt
  have hC1pos : qLt qZero (qMul (qOfInt (8 : Int)) UB0) := by
    have h0 : qLt (qMul (qOfInt (8 : Int)) qZero) (qMul (qOfInt (8 : Int)) UB0) :=
      bt2_qMul_lt_mul_left_pos (a := qZero) (b := UB0) (c := qOfInt (8 : Int)) hUB0pos
        (by decide : qLt qZero (qOfInt (8 : Int)))
    exact (bt2_qLt_congr_left (bt2m_qMul_zero_right (qOfInt (8 : Int)))).mp h0
  refine btl9_near_located (cMul a b) ?_
  intro eps heps
  obtain ⟨d, hd0, hd1, hCd⟩ := bt2n_small_delta_lt_one hC1pos heps
  let Ma := bt2n_bracket_M d x0a Mba
  let Mb := bt2n_bracket_M d x0b Mbb
  obtain ⟨xa, hMax, hdMax, hxMax, hxMax', hxa, hax⟩ :=
    bt2n_bracket_data_at a ha d x0a Mba hx0a hMba hd0
  obtain ⟨yb, hMby, hdMy, hybMb, hybMb', hyb, hby⟩ :=
    bt2n_bracket_data_at b hb d x0b Mbb hx0b hMbb hd0
  let M := qAdd Ma (qAdd Mb qOne)
  have hMbD : qLt Mb (qAdd Mb qOne) := bt2n_qAdd_self_lt Mb qOne (by decide : qLt qZero qOne)
  have hD : qLt qZero (qAdd Mb qOne) := bt2m_qLt_of_le_lt (bt2m_qLe_of_lt hMby) hMbD
  have hstep : qLe (qAdd Mb qOne) (qAdd Ma (qAdd Mb qOne)) :=
    bt2n_qLe_add_nonneg_left Ma (qAdd Mb qOne) (bt2m_qLe_of_lt hMax)
  have hMaM : qLt Ma (qAdd Ma (qAdd Mb qOne)) := bt2n_qAdd_self_lt Ma (qAdd Mb qOne) hD
  have hMbM : qLt Mb (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hMbD hstep
  have hMpos : qLt qZero (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hD hstep
  have hdM : qLt d (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hdMax (bt2m_qLe_of_lt hMaM)
  have hxM : qLt xa (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hxMax (bt2m_qLe_of_lt hMaM)
  have hxM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) xa :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMaM) hxMax'
  have hyM : qLt yb (qAdd Ma (qAdd Mb qOne)) := bt2_qLt_of_lt_le hybMb (bt2m_qLe_of_lt hMbM)
  have hyM' : qLt (qNeg (qAdd Ma (qAdd Mb qOne))) yb :=
    bt2_qLt_trans (bt2_qNeg_lt_neg hMbM) hybMb'
  have hres := cMul_near_ofRat a b ha.1 hb.1 xa yb d (qAdd Ma (qAdd Mb qOne))
    hxa hax hyb hby hd0 hdM hMpos hxM hxM' hyM hyM'
  -- the width 8 M d is absorbed by 8 UB0 d < eps:  M <= UB0, and M is linear in d
  have hMa_le : qLe Ma (qAdd d Ca) :=
    bt2m_qLe_of_qEq (bt2n_bracket_M_lin d x0a Mba)
  have hMb_le : qLe Mb (qAdd d Cb) :=
    bt2m_qLe_of_qEq (bt2n_bracket_M_lin d x0b Mbb)
  have hd01 : qLe d qOne := bt2m_qLe_of_lt hd1
  have hMa_le' : qLe Ma (qAdd qOne Ca) :=
    bt2_qLe_trans hMa_le (bt2m_qLe_add_right (a := d) (b := qOne) (c := Ca) hd01)
  have hMb_le' : qLe Mb (qAdd qOne Cb) :=
    bt2_qLe_trans hMb_le (bt2m_qLe_add_right (a := d) (b := qOne) (c := Cb) hd01)
  have h1 : qLe (qAdd Mb qOne) (qAdd (qAdd qOne Cb) qOne) :=
    bt2m_qLe_add_right (a := Mb) (b := qAdd qOne Cb) (c := qOne) hMb_le'
  have hMle : qLe (qAdd Ma (qAdd Mb qOne)) UB0 :=
    bt2_qLe_trans (bt2m_qLe_add_right (a := Ma) (b := qAdd qOne Ca) (c := qAdd Mb qOne) hMa_le')
      (bt2m_qLe_add_left (a := qAdd Mb qOne) (b := qAdd (qAdd qOne Cb) qOne)
        (c := qAdd qOne Ca) h1)
  have hd0le : qLe qZero d := bt2m_qLe_of_lt hd0
  have h1w : qLe (qMul (qAdd Ma (qAdd Mb qOne)) d) (qMul UB0 d) :=
    bt2m_qLe_mul_right hMle hd0le
  have h2w : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))
      (qMul (qOfInt (8 : Int)) (qMul UB0 d)) :=
    bt2m_qLe_mul_left (a := qMul (qAdd Ma (qAdd Mb qOne)) d) (b := qMul UB0 d)
      (c := qOfInt (8 : Int)) h1w (by decide : qLe qZero (qOfInt (8 : Int)))
  have h3w : qEq (qMul (qOfInt (8 : Int)) (qMul UB0 d)) (qMul (qMul (qOfInt (8 : Int)) UB0) d) :=
    bt2n_qEq_symm _ _ (bt2_qMul_assoc (qOfInt (8 : Int)) UB0 d)
  have hwle : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))
      (qMul (qMul (qOfInt (8 : Int)) UB0) d) :=
    bt2_qLe_trans h2w (bt2m_qLe_of_qEq h3w)
  have hw : qLt (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) eps :=
    bt2m_qLt_of_le_lt hwle hCd
  have hwle2 : qLe (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)) eps :=
    bt2m_qLe_of_lt hw
  let z := qMul xa yb
  have hzi : cLe (ofRat (qSub z eps)) (cMul a b) := by
    intro r hr
    have hneg : qLe (qNeg eps)
        (qNeg (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      bt2m_qLe_neg hwle2
    have h1' : qLe (qSub z eps)
        (qSub z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      bt2m_qLe_congr (bt2n_qEq_refl _) (bt2n_qEq_refl _)
        (by
          change qLe (qAdd z (qNeg eps))
            (qAdd z (qNeg (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))))
          exact bt2m_qLe_add_left hneg)
    exact hres.1 r (bt2n_qLt_of_qLt_of_qLe r (qSub z eps)
      (qSub z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) hr h1')
  have hzu : cLe (cMul a b) (ofRat (qAdd z eps)) := by
    intro s hs
    have h1' : qLt s (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) :=
      hres.2 s hs
    have h2' : qLe (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))) (qAdd z eps) :=
      bt2m_qLe_add_left (a := qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d))
        (b := eps) (c := z) hwle2
    exact bt2n_qLt_of_qLt_of_qLe s
      (qAdd z (qMul (qOfInt (8 : Int)) (qMul (qAdd Ma (qAdd Mb qOne)) d)))
      (qAdd z eps) h1' h2'
  refine ⟨z, hzi, hzu⟩

/-- A product of two real cuts is real. -/
theorem cMul_isReal {a b : Cut} (ha : IsReal a) (hb : IsReal b) : IsReal (cMul a b) :=
  ⟨T_BT_2_2_cMul_isCut a b ha.1 hb.1, cMul_located ha hb⟩

/-! ## H. two cos^2(pi/4) = 1 -/

/-- **Twice the square of the cut-level cosine at the quarter turn is one.**  From the
double angle, cos(pi/4 + pi/4) = cos(pi/2) = 0 gives cos^2 - sin^2 = 0, and the unit
circle gives cos^2 + sin^2 = 1.  Adding the two identities after cut-ring normalization
yields cos^2 + cos^2 = 1, and since cos(pi/4) is positive, the doubled sum is the
rational-two product. -/
theorem cosCut_piQuarter_sq :
    cEq (cMul (ofRat qTwo) (cMul (cosCut piQuarter) (cosCut piQuarter))) (ofRat qOne) := by
  -- the realness inputs
  have hIsRealc : IsReal (cosCut piQuarter) := btl9_cosCut_isReal piQuarter piQuarter_win4
  have hIsReals : IsReal (sinCut piQuarter) :=
    btl9_sinCut_isReal piQuarter piQuarter_win4 btl8_lip_sin btl8_sin_lip_up
  have hIsRealA : IsReal (cMul (cosCut piQuarter) (cosCut piQuarter)) :=
    cMul_isReal hIsRealc hIsRealc
  have hIsRealB : IsReal (cMul (sinCut piQuarter) (sinCut piQuarter)) :=
    cMul_isReal hIsReals hIsReals
  have hcutc : IsCut (cosCut piQuarter) := hIsRealc.1
  -- cos(pi/4) > 0: zero is a member of the quarter turn (bracket (0, 11/14) of it)
  have hL0 : piQuarter.L qZero := by
    obtain ⟨w, hw, hnw⟩ := piQuarter_pos
    rcases bt2n_qLt_trichotomy qZero w with hlt | heq | hgt
    · exact piQuarter_isReal.1.2.2.2.1 w qZero hw hlt
    · exact (piQuarter_isReal.1.1 qZero w heq).mpr hw
    · exact absurd hgt hnw
  have hge : cLe (ofRat (bt3Ratio 3 14 (by decide))) (cosCut piQuarter) := by
    have h1 := btl_cosCut_ge piQuarter qZero (bt3Ratio 11 14 (by decide)) hL0
      piQuarter_upper_11_14
      (by decide : qLe (qOfInt (-4 : Int)) qZero)
      (by decide : qLe (bt3Ratio 11 14 (by decide)) (qOfInt (4 : Int))) 0
    have hcos1 : qEq (cosSum (2 * 0 + 1) qZero) qOne := by decide
    have hEq : qEq (qSub (cosSum (2 * 0 + 1) qZero)
        (qSub (bt3Ratio 11 14 (by decide)) qZero)) (bt3Ratio 3 14 (by decide)) := by
      have h1' : qEq (qSub (cosSum (2 * 0 + 1) qZero)
          (qSub (bt3Ratio 11 14 (by decide)) qZero))
          (qSub qOne (qSub (bt3Ratio 11 14 (by decide)) qZero)) := btl2_qSub_congr_left hcos1
      have h2' : qEq (qSub qOne (qSub (bt3Ratio 11 14 (by decide)) qZero))
          (bt3Ratio 3 14 (by decide)) := by decide
      exact bt2_qEq_trans h1' h2'
    exact btl2_cLe_trans (btl2_ofRat_le (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ hEq))) h1
  have hcpos : cLt zero (cosCut piQuarter) :=
    ⟨qZero, hge qZero (by decide : (ofRat (bt3Ratio 3 14 (by decide))).L qZero),
      by decide⟩
  -- zero is a member of the squared cosine (positive-part reduction + no_max)
  have hce0 : cLe zero (cosCut piQuarter) := by
    obtain ⟨w, hw, hnw⟩ := hcpos
    have hwnn : qLe qZero w := bt2n_qLe_of_not_qLt w qZero hnw
    intro q hq
    have hqw : qLt q w := bt2n_qLt_of_qLt_of_qLe q qZero w hq hwnn
    exact hcutc.2.2.2.1 w q hw hqw
  have hcpos2 : cLt zero (cMul (cosCut piQuarter) (cosCut piQuarter)) := by
    have hred : cEq (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMulNonneg (cosCut piQuarter) (cosCut piQuarter)) := by
      have h1 := cMul_self_eq_nonneg (cosCut piQuarter) hce0
      have h2 : cEq (cPosPart (cosCut piQuarter)) (cosCut piQuarter) :=
        cPosPart_eq_of_nonneg (cosCut piQuarter) hcutc hce0
      exact bt2n_cEq_trans _ _ _ h1 (bt2n_cMulNonneg_congr _ _ _ _ h2 h2)
    obtain ⟨w, hw, hnw⟩ := hcpos
    obtain ⟨m, hm, hwm⟩ := hcutc.2.2.2.2 w hw
    have hm0 : qLt qZero m := by
      rcases bt2n_qLt_trichotomy qZero m with hlt | heq | hgt
      · exact hlt
      · exfalso
        exact hnw (bt2n_qLt_of_qLt_of_qLe w m qZero hwm (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ heq)))
      · exfalso
        exact hnw (bt2n_qLt_trans w m qZero hwm hgt)
    have hmem : (cMulNonneg (cosCut piQuarter) (cosCut piQuarter)).L qZero :=
      Or.inr ⟨m, m, hm, hm, hm0, hm0, bt2n_qMul_pos m m hm0 hm0⟩
    exact ⟨qZero, (hred qZero).mpr hmem, by decide⟩
  -- the two identities: cos(q+q) = 0 = cos^2 - sin^2 and cos^2 + sin^2 = 1
  have hnmA : no_max (cMul (cosCut piQuarter) (cosCut piQuarter)) := hIsRealA.1.2.2.2.2
  have hnmB : no_max (cMul (sinCut piQuarter) (sinCut piQuarter)) := hIsRealB.1.2.2.2.2
  have hstep1 : cEq (cosCut (cAdd piQuarter piQuarter)) zero :=
    bt2n_cEq_trans _ _ _ (cosCut_congr piQuarter_add_self) cosCut_piHalf_eq_zero
  have hstep2 : cEq (cosCut (cAdd piQuarter piQuarter))
      (cSub (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (sinCut piQuarter) (sinCut piQuarter))) :=
    cosCut_double piQuarter piQuarter_win2
  have h3 : cEq (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
      (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hstep2) hstep1
  have h4 : cEq (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
      (cMul (sinCut piQuarter) (sinCut piQuarter))) (ofRat qOne) :=
    cosCut_sq_add_sinCut_sq piQuarter piQuarter_win4
  -- ring normalization: (A + B) + (A + (-B)) = (A + A) + (B + (-B))
  have e1 : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (sinCut piQuarter) (sinCut piQuarter)))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
            (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))) :=
    bt2n_cAdd_assoc _ _ _ hnmB hnmA
  have e2a : cEq (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
        (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cMul (cosCut piQuarter) (cosCut piQuarter)))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))) :=
    bt2n_cEq_symm _ _ (bt2n_cAdd_assoc _ _ _ hnmA hnmB)
  have e2b : cEq (cAdd (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cMul (cosCut piQuarter) (cosCut piQuarter)))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))
      (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (sinCut piQuarter) (sinCut piQuarter)))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cAdd_comm _ _) (bt2n_cEq_refl _)
  have e2c : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (sinCut piQuarter) (sinCut piQuarter)))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))) :=
    bt2n_cAdd_assoc _ _ _ hnmB hnmA
  have e2 : cEq (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
        (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))) :=
    bt2n_cEq_trans _ _ _ e2a (bt2n_cEq_trans _ _ _ e2b e2c)
  have e3 : cEq (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
            (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
            (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))) :=
    bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) e2
  have e4 : cEq (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
            (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))))
      (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (cosCut piQuarter) (cosCut piQuarter)))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))) :=
    bt2n_cEq_symm _ _ (bt2n_cAdd_assoc _ _ _ hnmA hnmA)
  have hE : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (sinCut piQuarter) (sinCut piQuarter)))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (cosCut piQuarter) (cosCut piQuarter)))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))) :=
    bt2n_cEq_trans _ _ _ e1 (bt2n_cEq_trans _ _ _ e3 e4)
  -- B + (-B) = 0 and (A + A) + 0 = A + A
  have hnegB : cEq (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
      (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))) zero :=
    T_BT_2_2_cAdd_neg _ hIsRealB
  have hIsRealAA : IsReal (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
      (cMul (cosCut piQuarter) (cosCut piQuarter))) :=
    ⟨T_BT_2_2_cAdd_isCut _ _ hIsRealA.1 hIsRealA.1,
      cAdd_located _ _ hIsRealA hIsRealA⟩
  have hF : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (cosCut piQuarter) (cosCut piQuarter)))
        (cAdd (cMul (sinCut piQuarter) (sinCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (cosCut piQuarter) (cosCut piQuarter))) :=
    bt2n_cEq_trans _ _ _
      (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hnegB)
      (bt2n_cAdd_zero_right _ hIsRealAA.1.2.2.2.1 hIsRealAA.1.2.2.2.2)
  have hE2 : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (sinCut piQuarter) (sinCut piQuarter)))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (cosCut piQuarter) (cosCut piQuarter))) :=
    bt2n_cEq_trans _ _ _ hE hF
  -- and the same left side equals 1 + 0 = 1
  have hL : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cMul (sinCut piQuarter) (sinCut piQuarter)))
      (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
        (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter))))) (ofRat qOne) := by
    have hcon : cEq (cAdd (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cMul (sinCut piQuarter) (sinCut piQuarter)))
        (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
          (cNeg (cMul (sinCut piQuarter) (sinCut piQuarter)))))
        (cAdd (ofRat qOne) zero) :=
      bt2n_cAdd_congr _ _ _ _ h4 h3
    have hz : cEq (cAdd (ofRat qOne) zero) (ofRat qOne) :=
      bt2n_cAdd_zero_right (ofRat qOne)
        ((T_BT_2_2_ofRat_isCut qOne).2.2.2.1) ((T_BT_2_2_ofRat_isCut qOne).2.2.2.2)
    exact bt2n_cEq_trans _ _ _ hcon hz
  have hAA : cEq (cAdd (cMul (cosCut piQuarter) (cosCut piQuarter))
      (cMul (cosCut piQuarter) (cosCut piQuarter))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hE2) hL
  exact bt2n_cEq_trans _ _ _
    (bt2n_cEq_symm _ _ (cAdd_self_eq_mul_two (cMul (cosCut piQuarter) (cosCut piQuarter))
      (T_BT_2_2_cMul_isCut _ _ hIsRealc.1 hIsRealc.1) hcpos2)) hAA

/-! ## I. the rational-bound transfer: agreement of cosCut with cosRatCut -/

/-- Membership in a rational cosine cut descends along the rational order. -/
theorem ctk_cosRatCut_down_of_le {r q w : RatV3} (hw : (cosRatCut r).L w)
    (hqw : qLe q w) : (cosRatCut r).L q := by
  rcases bt2n_qLt_trichotomy q w with hlt | heq | hgt
  · exact btl_cosRatCut_down hw hlt
  · exact btl_cSup_mem_transport heq hw
  · exact False.elim (bt2m_not_qLt_of_qLe hqw hgt)

/-- **Agreement, upper direction:** the cut cosine at a rational share in (0, 2] lies
below the rational cosine cut there.  The 1-Lipschitz upper inclusion of the lift
shifts the bracket witness `q + (b - a)` of `cosRatCut a` down by `r - a` onto the
share `q + (b - r)`, which dominates `q` because `r <= b`. -/
theorem ctk_cosCut_ofRat_le {r : RatV3} (hr0 : qLt qZero r) (hr2 : qLe r qTwo) :
    cLe (cosCut (ofRat r)) (cosRatCut r) := by
  intro q hq
  obtain ⟨a, b, hwa, hwb, ha, hb, hmem⟩ := hq
  have har : qLt a r := ha
  have hbr : qLe r b :=
    bt2_qLe_of_not_lt (fun hlt => absurd (hb b hlt) (bt2n_qLt_irrefl b))
  have hab : qLt a b := bt2n_qLt_of_qLt_of_qLe a r b har hbr
  have ha4 : qLe a (qOfInt (4 : Int)) :=
    bt2_qLe_trans (bt2m_qLe_of_lt hab)
      (bt2_qLe_trans hwb (by decide : qLe (bt3Ratio 4 1 (by decide)) (qOfInt (4 : Int))))
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16r : qLe (qMul r r) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen r
      (bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero)
        (bt2m_qLe_of_lt hr0))
      (bt2_qLe_trans hr2 (by decide : qLe qTwo (qOfInt (4 : Int))))
  have hstep : (cosRatCut r).L (qSub (qAdd q (qSub b a)) (qSub r a)) :=
    btl2_cos_lip_up btl8_lip_cos a r (bt2m_qLe_of_lt har) h16a h16r
      (qAdd q (qSub b a)) hmem
  have hId : qEq (qSub (qAdd q (qSub b a)) (qSub r a)) (qAdd q (qSub b r)) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hbr0 : qLe qZero (qSub b r) := by
    refine bt2n_qLe_of_not_qLt (qSub b r) qZero (fun hneg => ?_)
    have h2 : qLt (qAdd (qSub b r) r) (qAdd qZero r) := bt2_qLt_add_right hneg
    have h3 : qEq (qAdd (qSub b r) r) b := bt2n_qAdd_qSub_cancel b r
    have h4 : qEq (qAdd qZero r) r :=
      bt2_qEq_trans (bt2_qAdd_comm qZero r) (bt2_qAdd_zero r)
    have h5 : qLt b r := (bt2_qLt_congr_right h4).mp ((bt2_qLt_congr_left h3).mp h2)
    exact False.elim (bt2m_not_qLt_of_qLe hbr h5)
  have hW : (cosRatCut r).L (qAdd q (qSub b r)) :=
    btl_cSup_mem_transport (bt2n_qEq_symm _ _ hId) hstep
  exact ctk_cosRatCut_down_of_le hW
    (bt2m_qLe_self_add (a := q) (d := qSub b r) hbr0)

/-- **Agreement, lower direction:** the rational cosine cut at a share in (0, 2] lies
below the cut cosine there.  Given a member `q < cosSum (2n+1) r` of `cosRatCut r`, the
gap `g = cosSum (2n+1) r - q` supplies a shift `δ <= min(g/4, r/2)`: the midpoint
`q + g/2` lies in `cosRatCut r`, hence in `cosRatCut (r - δ)` by antitonicity, and
`q + δ < q + g/2` places `q + δ` in `cosRatCut (r - δ)` too.  The pair `(r - δ, r)` is
then a bracket of `ofRat r` witnessing `q ∈ cosCut (ofRat r)`. -/
theorem ctk_cosCut_ge_ofRat {r : RatV3} (hr0 : qLt qZero r) (hr2 : qLe r qTwo) :
    cLe (cosRatCut r) (cosCut (ofRat r)) := by
  intro q hq
  obtain ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩ := hq
  -- hq : qLt q (cosSum (2 * n + 1) r)
  let g := qSub (cosSum (2 * n + 1) r) q
  have hg : qLt qZero g := bt2_qSub_pos hq
  have hg2 : qLt qZero (qMul qHalf g) := btl2_half_pos hg
  have hr2' : qLt qZero (qMul qHalf r) := btl2_half_pos hr0
  have hrhalf : qLe (qMul qHalf r) r := by
    have h1 : qLe (qAdd (qMul qHalf r) qZero) (qAdd (qMul qHalf r) (qMul qHalf r)) :=
      bt2m_qLe_add_left (c := qMul qHalf r) (bt2m_qLe_of_lt hr2')
    exact bt2m_qLe_congr (bt2_qAdd_zero (qMul qHalf r)) (btl2_half_add_half r) h1
  -- the shift δ <= min(g/2, r/2): positive, at most r, and below g
  have hdelta : ∃ δ : RatV3, qLt qZero δ ∧ qLe δ r ∧ qLt δ g := by
    by_cases hmin : qLt (qMul qHalf g) (qMul qHalf r)
    · exact ⟨qMul qHalf g, hg2, bt2_qLe_trans (bt2m_qLe_of_lt hmin) hrhalf,
        btl2_half_lt_self hg⟩
    · exact ⟨qMul qHalf r, hr2', hrhalf,
        bt2m_qLt_of_le_lt (bt2_qLe_of_not_lt hmin) (btl2_half_lt_self hg)⟩
  obtain ⟨δ, hδ0, hδr, hδg⟩ := hdelta
  -- r - δ >= 0 (contrapositive of δ <= r)
  have hrδ0 : qLe qZero (qSub r δ) := by
    refine bt2n_qLe_of_not_qLt (qSub r δ) qZero (fun hneg => ?_)
    have h2 : qLt (qAdd (qSub r δ) δ) (qAdd qZero δ) := bt2_qLt_add_right hneg
    have h3 : qEq (qAdd (qSub r δ) δ) r := bt2n_qAdd_qSub_cancel r δ
    have h4 : qEq (qAdd qZero δ) δ :=
      bt2_qEq_trans (bt2_qAdd_comm qZero δ) (bt2_qAdd_zero δ)
    have h5 : qLt r δ := (bt2_qLt_congr_right h4).mp ((bt2_qLt_congr_left h3).mp h2)
    exact bt2m_not_qLt_of_qLe hδr h5
  -- q + δ < cosSum (2n+1) r, since δ < g = cosSum - q
  have hqδS : qLt (qAdd q δ) (cosSum (2 * n + 1) r) := by
    have h1 : qLt (qAdd q δ) (qAdd q g) := bt2_qLt_add_left hδg
    have h2 : qEq (qAdd q g) (cosSum (2 * n + 1) r) :=
      bt2n_qAdd_qSub_cancel_left (cosSum (2 * n + 1) r) q
    exact (bt2_qLt_congr_right h2).mp h1
  have hv1 : (cosRatCut r).L (qAdd q δ) :=
    ⟨ofRat (cosSum (2 * n + 1) r), ⟨⟨n, rfl⟩, hqδS⟩⟩
  -- it moves down to cosRatCut (r - δ) by antitonicity of cosRatCut
  have hlerr : qLe (qSub r δ) r := by
    have h1 : qLe (qSub r δ) (qAdd (qSub r δ) δ) :=
      bt2m_qLe_self_add (a := qSub r δ) (d := δ) (bt2m_qLe_of_lt hδ0)
    exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2n_qAdd_qSub_cancel r δ) h1
  have hanti : cLe (cosRatCut r) (cosRatCut (qSub r δ)) :=
    cosRatCut_decreasing hrδ0 hr2 hlerr
  have hmemδ : (cosRatCut (qSub r δ)).L (qAdd q δ) := hanti _ hv1
  -- r - (r - δ) = δ
  have hred : qEq (qSub r (qSub r δ)) δ := by
    have e0 : qEq (qSub r (qSub r δ)) (qAdd r (qNeg (qSub r δ))) := bt2_qEq_refl _
    have e1 : qEq (qNeg (qSub r δ)) (qSub δ r) := bt2_qEq_symm (bt2_qSub_neg r δ)
    have e2 : qEq (qAdd r (qNeg (qSub r δ))) (qAdd r (qSub δ r)) :=
      bt2_qAdd_congr_right e1
    have e3 : qEq (qAdd r (qSub δ r)) (qAdd r (qAdd δ (qNeg r))) := bt2_qEq_refl _
    have e4 : qEq (qAdd r (qAdd δ (qNeg r))) (qAdd (qAdd r δ) (qNeg r)) :=
      bt2_qEq_symm (bt2_qAdd_assoc r δ (qNeg r))
    have e5 : qEq (qAdd (qAdd r δ) (qNeg r)) (qAdd (qAdd δ r) (qNeg r)) :=
      bt2_qAdd_congr_left (bt2_qAdd_comm r δ)
    have e6 : qEq (qAdd (qAdd δ r) (qNeg r)) (qAdd δ (qAdd r (qNeg r))) :=
      bt2_qAdd_assoc δ r (qNeg r)
    have e7 : qEq (qAdd δ (qAdd r (qNeg r))) (qAdd δ qZero) :=
      bt2_qAdd_congr_right (bt2_qAdd_neg r)
    have e8 : qEq (qAdd δ qZero) δ := bt2_qAdd_zero δ
    exact bt2_qEq_trans e0 (bt2_qEq_trans e2 (bt2_qEq_trans e3
      (bt2_qEq_trans e4 (bt2_qEq_trans e5 (bt2_qEq_trans e6 (bt2_qEq_trans e7 e8))))))
  have hmemδ' : (cosRatCut (qSub r δ)).L (qAdd q (qSub r (qSub r δ))) :=
    btl_cSup_mem_transport (bt2_qAdd_congr_right hred) hmemδ
  exact ⟨qSub r δ, r,
    bt2_qLe_trans (by decide : qLe (bt3Ratio (-4) 1 (by decide)) qZero) hrδ0,
    bt2_qLe_trans hr2 (by decide : qLe qTwo (bt3Ratio 4 1 (by decide))),
    bt2_qSub_lt_self hδ0,
    fun s hs => hs,
    hmemδ'⟩

/-! ## J. the weak cut-antitone of cosCut -/

/-- **Weak cut-antitone of the cut cosine.**  If `A <= B` with both real, `A` bounded
below by a positive share `lo` and `B` above by `hi <= 2`, then `cosCut B <= cosCut A`.
The proof transports a bracket witness of `cosCut B` onto a bracket of `A`: bracket `A`
narrowly by `(x, r)`; if `a' <= x` the old bracket `(a', b')` is already `A`'s, and if
`x < a'` the antitonicity of `cosRatCut` on `[0, 2]` plus downward closure carry the
witness across.  Every case split is on decidable rational comparisons. -/
theorem ctk_cosCut_anti {A B : Cut} (hA : IsReal A) (_hB : IsReal B)
    (hAB : cLe A B) (lo hi : RatV3) (hlo0 : qLt qZero lo) (hhi2 : qLe hi qTwo)
    (hAlo : cLe (ofRat lo) A) (hBhi : cLe B (ofRat hi)) : cLe (cosCut B) (cosCut A) := by
  -- lo <= hi, from ofRat lo <= A <= B <= ofRat hi
  have lohi : qLe lo hi := by
    refine bt2_qLe_of_not_lt (fun hlt => ?_)
    have hthi : A.L hi := hAlo hi hlt
    have hbhi : B.L hi := hAB hi hthi
    have hhilt : (ofRat hi).L hi := hBhi hi hbhi
    exact bt2n_qLt_irrefl hi hhilt
  have hlo2 : qLe lo qTwo := bt2_qLe_trans lohi hhi2
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have ha2 : qLt a' hi := hBhi a' ha'
  have hab' : qLt a' b' := hb' a' ha'
  have hposb'a' : qLt qZero (qSub b' a') := bt2_qSub_pos hab'
  have hhalf : qLe (qMul qHalf (qSub b' a')) (qSub b' a') := by
    have h1 : qLe (qAdd (qMul qHalf (qSub b' a')) qZero)
        (qAdd (qMul qHalf (qSub b' a')) (qMul qHalf (qSub b' a'))) :=
      bt2m_qLe_add_left (c := qMul qHalf (qSub b' a'))
        (bt2m_qLe_of_lt (btl2_half_pos hposb'a'))
    exact bt2m_qLe_congr (bt2_qAdd_zero (qMul qHalf (qSub b' a')))
      (btl2_half_add_half (qSub b' a')) h1
  have hlo2half : qLe (qMul qHalf lo) qOne := by
    have h1 : qLe (qMul qHalf lo) (qMul qHalf qTwo) :=
      bt2m_qLe_mul_left hlo2 (bt2m_qLe_of_lt (by decide : qLt qZero qHalf))
    have h2 : qEq (qMul qHalf qTwo) qOne := by decide
    exact bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
  -- the bracket width e <= min(lo/2, (b' - a')/2), positive
  have hdelta : ∃ e : RatV3, qLt qZero e ∧ qLe e (qMul qHalf lo)
      ∧ qLe e (qSub b' a') := by
    by_cases hmin : qLt (qMul qHalf (qSub b' a')) (qMul qHalf lo)
    · exact ⟨qMul qHalf (qSub b' a'), btl2_half_pos hposb'a',
        bt2m_qLe_of_lt hmin, hhalf⟩
    · have hle : qLe (qMul qHalf lo) (qMul qHalf (qSub b' a')) := bt2_qLe_of_not_lt hmin
      exact ⟨qMul qHalf lo, btl2_half_pos hlo0,
        bt2m_qLe_of_qEq (bt2_qEq_refl _), bt2_qLe_trans hle hhalf⟩
  obtain ⟨e, he0, hele, hehab'⟩ := hdelta
  obtain ⟨x, r, hxA, hrx, hgap⟩ := bt2n_upper_close A hA e he0
  -- r < x + e
  have hrxe : qLt r (qAdd x e) := by
    have h1 : qLt (qAdd (qSub r x) x) (qAdd e x) := bt2_qLt_add_right (c := x) hgap
    have h2 : qEq (qAdd (qSub r x) x) r := bt2n_qAdd_qSub_cancel r x
    have h3 : qEq (qAdd e x) (qAdd x e) := bt2_qAdd_comm e x
    exact (bt2_qLt_congr_left h2).mp ((bt2_qLt_congr_right h3).mp h1)
  rcases bt2n_qLt_trichotomy x a' with hlt | heq | hgt
  · -- case x < a': use the bracket (x, r) of A
    have hx0 : qLt qZero x := by
      by_cases hx : qLt qZero x
      · exact hx
      · exfalso
        have hxle : qLe x qZero := bt2_qLe_of_not_lt hx
        have hlo2A : A.L (qMul qHalf lo) := hAlo (qMul qHalf lo) (btl2_half_lt_self hlo0)
        have hlo2r : qLt (qMul qHalf lo) r := hrx (qMul qHalf lo) hlo2A
        have hlo2xe : qLt (qMul qHalf lo) (qAdd x e) := bt2_qLt_trans hlo2r hrxe
        have hxee : qLe (qAdd x e) (qAdd x (qMul qHalf lo)) :=
          bt2m_qLe_add_left (c := x) hele
        have hlo2xl : qLt (qMul qHalf lo) (qAdd x (qMul qHalf lo)) :=
          bt2_qLt_of_lt_le hlo2xe hxee
        have h1 : qLe (qAdd x (qMul qHalf lo)) (qAdd qZero (qMul qHalf lo)) :=
          bt2m_qLe_add_right (c := qMul qHalf lo) hxle
        have h2 : qEq (qAdd qZero (qMul qHalf lo)) (qMul qHalf lo) :=
          bt2_qEq_trans (bt2_qAdd_comm qZero (qMul qHalf lo))
            (bt2_qAdd_zero (qMul qHalf lo))
        have h3 : qLe (qAdd x (qMul qHalf lo)) (qMul qHalf lo) :=
          bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
        exact bt2n_qLt_irrefl (qMul qHalf lo)
          (bt2_qLt_of_lt_le hlo2xl h3)
    have ha2' : qLe a' qTwo := bt2m_qLe_of_lt (bt2_qLt_of_lt_le ha2 hhi2)
    have hanti : cLe (cosRatCut a') (cosRatCut x) :=
      cosRatCut_decreasing (bt2m_qLe_of_lt hx0) ha2' (bt2m_qLe_of_lt hlt)
    have hgap' : qLt (qSub r x) (qSub b' a') := bt2_qLt_of_lt_le hgap hehab'
    have hqadd : qLt (qAdd q (qSub r x)) (qAdd q (qSub b' a')) := bt2_qLt_add_left hgap'
    have hmx : (cosRatCut x).L (qAdd q (qSub b' a')) := hanti _ hmem
    have hmemx : (cosRatCut x).L (qAdd q (qSub r x)) := btl_cosRatCut_down hmx hqadd
    have hxm4 : qLe (bt3Ratio (-4) 1 (by decide)) x := by
      exact bt2_qLe_trans (by decide : qLe (bt3Ratio (-4) 1 (by decide)) qZero)
        (bt2m_qLe_of_lt hx0)
    have hx2 : qLt x (qOfInt (2 : Int)) := by
      exact bt2_qLt_of_lt_le (bt2_qLt_trans hlt ha2) hhi2
    have he2 : qLt e (qOfInt (2 : Int)) := by
      have h1 : qLe e qOne := bt2_qLe_trans hele hlo2half
      exact bt2m_qLt_of_le_lt h1 (by decide : qLt qOne (qOfInt (2 : Int)))
    have hxe4 : qLt (qAdd x e) (qOfInt (4 : Int)) := by
      have h1 : qLt (qAdd x e) (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) :=
        bt2_qAdd_lt_add hx2 he2
      have h2 : qEq (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) (qOfInt (4 : Int)) := by decide
      exact (bt2_qLt_congr_right h2).mp h1
    have hr4 : qLe r (bt3Ratio 4 1 (by decide)) := by
      have h1 : qLt r (qOfInt (4 : Int)) := bt2_qLt_trans hrxe hxe4
      have h2 : qEq (qOfInt (4 : Int)) (bt3Ratio 4 1 (by decide)) := by decide
      exact bt2m_qLe_of_lt ((bt2_qLt_congr_right h2).mp h1)
    exact ⟨x, r, hxm4, hr4, hxA, hrx, hmemx⟩
  · -- case x = a': the bracket (a', b') is already A's
    have haA : A.L a' := (hA.1.1 x a' heq).mp hxA
    have upperA : upper A b' := fun s hs => hb' s (hAB s hs)
    exact ⟨a', b', hwa', hwb', haA, upperA, hmem⟩
  · -- case a' < x: the bracket (a', b') is already A's
    have haA : A.L a' := hA.1.2.2.2.1 x a' hxA hgt
    have upperA : upper A b' := fun s hs => hb' s (hAB s hs)
    exact ⟨a', b', hwa', hwb', haA, upperA, hmem⟩

/-! ## K. the rational-bound transfer for the cut cosine -/

/-- **The cut-level cosine between two rational bounds.**  If the located real theta is
bracketed by `ofRat lo <= theta <= ofRat hi` with `0 < lo` and `hi <= 2`, then the cut
cosine of theta lies between the rational-level boundary values:
`cosRatCut hi <= cosCut theta <= cosRatCut lo`.  The lower bound is the agreement lemma
at `hi` followed by the weak antitone; the upper bound is the weak antitone followed by
the agreement lemma at `lo`. -/
theorem cosCut_between_of_rat_bounds (theta : Cut) (hreal : IsReal theta)
    (lo hi : RatV3) (hlo0 : qLt qZero lo) (hhi2 : qLe hi qTwo)
    (hlo : cLe (ofRat lo) theta) (hhi : cLe theta (ofRat hi)) :
    cLe (cosRatCut hi) (cosCut theta) /\ cLe (cosCut theta) (cosRatCut lo) := by
  have hlohi : qLe lo hi := by
    refine bt2_qLe_of_not_lt (fun hlt => ?_)
    have hthi : theta.L hi := hlo hi hlt
    have hhilt : (ofRat hi).L hi := hhi hi hthi
    exact bt2n_qLt_irrefl hi hhilt
  have hlo2 : qLe lo qTwo := bt2_qLe_trans hlohi hhi2
  have hhi0 : qLt qZero hi := bt2n_qLt_of_qLt_of_qLe qZero lo hi hlo0 hlohi
  refine ⟨?_, ?_⟩
  · have h1 : cLe (cosRatCut hi) (cosCut (ofRat hi)) := ctk_cosCut_ge_ofRat hhi0 hhi2
    have h2 : cLe (cosCut (ofRat hi)) (cosCut theta) :=
      ctk_cosCut_anti hreal (isReal_ofRat hi) hhi lo hi hlo0 hhi2 hlo (fun q hq => hq)
    exact btl2_cLe_trans h1 h2
  · have h1 : cLe (cosCut theta) (cosCut (ofRat lo)) :=
      ctk_cosCut_anti (isReal_ofRat lo) hreal hlo lo hi hlo0 hhi2 (fun q hq => hq) hhi
    have h2 : cLe (cosCut (ofRat lo)) (cosRatCut lo) := ctk_cosCut_ofRat_le hlo0 hlo2
    exact btl2_cLe_trans h1 h2

/-! ## L. piThird rational brackets and the cSub-ofRat transfer -/

/-- `cLt` implies `cLe` for cuts: a witness of `B` above `A`'s cut point forces every
member of `A` (which lies below that witness) to lie in `B`. -/
theorem ctk_cLe_of_cLt {A B : Cut} (hA : IsCut A) (hB : IsCut B) (h : cLt A B) :
    cLe A B := by
  obtain ⟨w, hwB, hnwA⟩ := h
  have hdownA : downward A := hA.2.2.2.1
  have hdownB : downward B := hB.2.2.2.1
  intro q hqA
  rcases bt2n_qLt_trichotomy q w with hqw | heq | hww
  · exact hdownB w q hwB hqw
  · exact (hB.1 q w heq).mpr hwB
  · exact absurd (hdownA q w hqA hww) hnwA

/-- pi/3 is below 21/20. -/
theorem piThird_upper_21_20 : cLe piThird (ofRat (bt3Ratio 21 20 (by decide))) :=
  btl2_cLe_trans piThird_upper_22_21
    (btl2_ofRat_le (by decide : qLe (bt3Ratio 22 21 (by decide)) (bt3Ratio 21 20 (by decide))))

/-- **pi/3 is above 157/150.**  Since 157/150 = (1/3)·(314/100) and 314/100 < pi, the
rational cut `ofRat(157/150) = cMul (ofRat (1/3)) (ofRat (314/100))` is bounded by
`cMul (ofRat (1/3)) piCut = piThird` by monotonicity of the positive-scalar product in
its second argument. -/
theorem piThird_lower_157_150 :
    cLe (ofRat (bt3Ratio 157 150 (by decide))) piThird := by
  have h314 : cLe (ofRat (bt3Ratio 314 100 (by decide))) piCut := by
    have hraw : cLe (ofRat ⟨314, 100, by decide⟩) piCut :=
      ctk_cLe_of_cLt (T_BT_2_2_ofRat_isCut ⟨314, 100, by decide⟩) btl11_piCut_isReal.1
        pi_lower_314
    have hq : qEq (bt3Ratio 314 100 (by decide)) ⟨314, 100, by decide⟩ := by decide
    exact btl2_cLe_trans (bt2m_cLe_of_cEq (bt2m_ofRat_congr hq)) hraw
  have hmul : cEq (ofRat (bt3Ratio 157 150 (by decide)))
      (cMul (ofRat qThird) (ofRat (bt3Ratio 314 100 (by decide)))) := by
    have hq : qEq (bt3Ratio 157 150 (by decide))
        (qMul qThird (bt3Ratio 314 100 (by decide))) := by decide
    have h1 : cEq (ofRat (bt3Ratio 157 150 (by decide)))
        (ofRat (qMul qThird (bt3Ratio 314 100 (by decide)))) := bt2m_ofRat_congr hq
    have h2 : cEq (ofRat (qMul qThird (bt3Ratio 314 100 (by decide))))
        (cMul (ofRat qThird) (ofRat (bt3Ratio 314 100 (by decide)))) :=
      T_BT_2_2_ofRat_mul qThird (bt3Ratio 314 100 (by decide))
    exact bt2n_cEq_trans _ _ _ h1 h2
  have hmono : cLe (cMul (ofRat qThird) (ofRat (bt3Ratio 314 100 (by decide))))
      (cMul (ofRat qThird) piCut) := by
    have hcp : cLe (cPosPart (ofRat (bt3Ratio 314 100 (by decide)))) (cPosPart piCut) :=
      bt2m_cPosPart_mono h314
    have hA : cEq (cMul (ofRat qThird) (ofRat (bt3Ratio 314 100 (by decide))))
        (cMulNonneg (ofRat qThird) (cPosPart (ofRat (bt3Ratio 314 100 (by decide))))) :=
      cMul_ofRat_eq_nonneg (by decide : qLt qZero qThird)
        (btl2_ofRat_le (by decide : qLe qZero (bt3Ratio 314 100 (by decide))))
    have hB : cEq (cMul (ofRat qThird) piCut)
        (cMulNonneg (ofRat qThird) (cPosPart piCut)) :=
      cMul_ofRat_eq_nonneg (by decide : qLt qZero qThird) piCut_nonneg
    have hmn : cLe (cMulNonneg (ofRat qThird) (cPosPart (ofRat (bt3Ratio 314 100 (by decide)))))
        (cMulNonneg (ofRat qThird) (cPosPart piCut)) :=
      bt2m_cMulNonneg_mono (fun q hq => hq) hcp
    exact btl2_cLe_trans
      (btl2_cLe_trans (bt2m_cLe_of_cEq hA) hmn)
      (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hB))
  exact btl2_cLe_trans (bt2m_cLe_of_cEq hmul) hmono

/-- Subtracting a rational share preserves the upper bound: `Y <= ofRat hi` gives
`Y - ofRat d <= ofRat (hi - d)`. -/
theorem cSub_ofRat_le {Y : Cut} {hi d : RatV3} (h : cLe Y (ofRat hi)) :
    cLe (cSub Y (ofRat d)) (ofRat (qSub hi d)) := by
  have h1 : cLe (cSub Y (ofRat d)) (cAdd (ofRat hi) (cNeg (ofRat d))) :=
    bt2m_cAdd_mono h (fun q hq => hq)
  have h2 : cEq (cAdd (ofRat hi) (cNeg (ofRat d))) (ofRat (qSub hi d)) := by
    have hn : cEq (cNeg (ofRat d)) (ofRat (qNeg d)) := bt2n_cNeg_ofRat d
    have ha : cEq (cAdd (ofRat hi) (cNeg (ofRat d))) (cAdd (ofRat hi) (ofRat (qNeg d))) :=
      bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hn
    have hb : cEq (cAdd (ofRat hi) (ofRat (qNeg d))) (ofRat (qAdd hi (qNeg d))) :=
      bt2n_cEq_symm _ _ (T_BT_2_2_ofRat_add hi (qNeg d))
    have h4 : qEq (qAdd hi (qNeg d)) (qSub hi d) := bt2_qEq_refl _
    exact bt2n_cEq_trans _ _ _ ha (bt2n_cEq_trans _ _ _ hb (bt2m_ofRat_congr h4))
  exact btl2_cLe_trans h1 (bt2m_cLe_of_cEq h2)

/-- Adding back: `ofRat lo <= Y` gives `ofRat (lo - d) <= Y - ofRat d`. -/
theorem ofRat_le_cSub {Y : Cut} {lo d : RatV3} (h : cLe (ofRat lo) Y) :
    cLe (ofRat (qSub lo d)) (cSub Y (ofRat d)) := by
  have h1 : cLe (cAdd (ofRat lo) (cNeg (ofRat d))) (cSub Y (ofRat d)) :=
    bt2m_cAdd_mono h (fun q hq => hq)
  have h2 : cEq (ofRat (qSub lo d)) (cAdd (ofRat lo) (cNeg (ofRat d))) := by
    have hn : cEq (cNeg (ofRat d)) (ofRat (qNeg d)) := bt2n_cNeg_ofRat d
    have ha : cEq (cAdd (ofRat lo) (cNeg (ofRat d))) (cAdd (ofRat lo) (ofRat (qNeg d))) :=
      bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hn
    have hb : cEq (ofRat (qAdd lo (qNeg d))) (cAdd (ofRat lo) (ofRat (qNeg d))) :=
      T_BT_2_2_ofRat_add lo (qNeg d)
    have h4 : qEq (qSub lo d) (qAdd lo (qNeg d)) := bt2_qEq_refl _
    exact bt2n_cEq_trans _ _ _ (bt2m_ofRat_congr h4)
      (bt2n_cEq_trans _ _ _ hb (bt2n_cEq_symm _ _ ha))
  exact btl2_cLe_trans (bt2m_cLe_of_cEq h2) h1

/-- pi/6 is below 21/40. -/
theorem piSixth_upper_21_40 : cLe piSixth (ofRat (bt3Ratio 21 40 (by decide))) :=
  btl2_cLe_trans piSixth_upper_11_21
    (btl2_ofRat_le (by decide : qLe (bt3Ratio 11 21 (by decide)) (bt3Ratio 21 40 (by decide))))

/-- **pi/6 is above 157/300.**  Since 157/300 = (1/3)·(157/100) and 157/100 is a member
of `piHalfCut` (`btl12Y_mem`), the downward closure gives `ofRat(157/100) <= piHalfCut`;
monotonicity of `cMul (ofRat (1/3)) ·` then lifts this to `ofRat(157/300) <= piSixth`. -/
theorem piSixth_lower_157_300 :
    cLe (ofRat (bt3Ratio 157 300 (by decide))) piSixth := by
  have h157 : cLe (ofRat (bt3Ratio 157 100 (by decide))) piHalfCut := by
    intro q hq
    exact btl10_piHalf_isCut.2.2.2.1 (bt3Ratio 157 100 (by decide)) q btl12Y_mem hq
  have hmul : cEq (ofRat (bt3Ratio 157 300 (by decide)))
      (cMul (ofRat qThird) (ofRat (bt3Ratio 157 100 (by decide)))) := by
    have hq : qEq (bt3Ratio 157 300 (by decide))
        (qMul qThird (bt3Ratio 157 100 (by decide))) := by decide
    have h1 : cEq (ofRat (bt3Ratio 157 300 (by decide)))
        (ofRat (qMul qThird (bt3Ratio 157 100 (by decide)))) := bt2m_ofRat_congr hq
    have h2 : cEq (ofRat (qMul qThird (bt3Ratio 157 100 (by decide))))
        (cMul (ofRat qThird) (ofRat (bt3Ratio 157 100 (by decide)))) :=
      T_BT_2_2_ofRat_mul qThird (bt3Ratio 157 100 (by decide))
    exact bt2n_cEq_trans _ _ _ h1 h2
  have hmono : cLe (cMul (ofRat qThird) (ofRat (bt3Ratio 157 100 (by decide))))
      (cMul (ofRat qThird) piHalfCut) := by
    have hcp : cLe (cPosPart (ofRat (bt3Ratio 157 100 (by decide)))) (cPosPart piHalfCut) :=
      bt2m_cPosPart_mono h157
    have hA : cEq (cMul (ofRat qThird) (ofRat (bt3Ratio 157 100 (by decide))))
        (cMulNonneg (ofRat qThird) (cPosPart (ofRat (bt3Ratio 157 100 (by decide))))) :=
      cMul_ofRat_eq_nonneg (by decide : qLt qZero qThird)
        (btl2_ofRat_le (by decide : qLe qZero (bt3Ratio 157 100 (by decide))))
    have hB : cEq (cMul (ofRat qThird) piHalfCut)
        (cMulNonneg (ofRat qThird) (cPosPart piHalfCut)) :=
      cMul_ofRat_eq_nonneg (by decide : qLt qZero qThird) piHalf_nonneg
    have hmn : cLe (cMulNonneg (ofRat qThird) (cPosPart (ofRat (bt3Ratio 157 100 (by decide)))))
        (cMulNonneg (ofRat qThird) (cPosPart piHalfCut)) :=
      bt2m_cMulNonneg_mono (fun q hq => hq) hcp
    exact btl2_cLe_trans
      (btl2_cLe_trans (bt2m_cLe_of_cEq hA) hmn)
      (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hB))
  exact btl2_cLe_trans (bt2m_cLe_of_cEq hmul) hmono

/-- **The product of two non-negative cuts is non-negative.**  The four-quadrant product
collapses: for `a, b >= 0` the positive parts are themselves and the three negative
quadrants vanish, leaving `cMulNonneg (cPosPart a) (cPosPart b)`, which contains every
negative share. (Hypotheses must be non-negativity, not merely `IsReal`: a product of
two real cuts can be negative.) -/
theorem ctk_cMul_nonneg {a b : Cut} (ha : cLe zero a) (hb : cLe zero b) :
    cLe zero (cMul a b) := by
  have hpnA : cEq (cPosPart (cNeg a)) zero := cPosPart_cNeg_eq_zero a ha
  have hpnB : cEq (cPosPart (cNeg b)) zero := cPosPart_cNeg_eq_zero b hb
  have hB : cEq (cMulNonneg (cPosPart a) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ (bt2n_cEq_refl _) hpnB)
      (bt2n_cMulNonneg_zero_right _)
  have hC : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpnA (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hD : cEq (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpnA hpnB)
      (bt2n_cMulNonneg_zero_left _)
  have hz0 : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have hNB : cEq (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hB) bt2n_cNeg_zero
  have hNC : cEq (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hC) bt2n_cNeg_zero
  have hCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
      (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNC hD) hz0
  have hBCD : cEq (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b))))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hNB hCD) hz0
  have hquad : cEq (cMul a b)
      (cAdd (cMulNonneg (cPosPart a) (cPosPart b))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))))) :=
    bt2n_cMul_quad a b _ _ _ _
      (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
  have hred : cEq (cMul a b) (cMulNonneg (cPosPart a) (cPosPart b)) :=
    bt2n_cEq_trans _ _ _ hquad
      (bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hBCD)
        (bt2n_cAdd_zero_right (cMulNonneg (cPosPart a) (cPosPart b))
          (bt2n_downward_cMulNonneg _ _) (bt2n_no_max_cMulNonneg _ _)))
  have hnz : cLe zero (cMulNonneg (cPosPart a) (cPosPart b)) := by
    intro q hq
    exact Or.inl hq
  exact btl2_cLe_trans hnz (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hred))

/-- For a non-negative left factor the four-quadrant product collapses to the two
quadrants carrying `cPosPart C`: the quadrants with `cPosPart (cNeg C) = zero` vanish. -/
theorem ctk_cMul_reduce_left {C X : Cut} (hC : cLe zero C) :
    cEq (cMul C X)
      (cAdd (cMulNonneg (cPosPart C) (cPosPart X))
        (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg X))))) := by
  have hpnC : cEq (cPosPart (cNeg C)) zero := cPosPart_cNeg_eq_zero C hC
  have hC' : cEq (cMulNonneg (cPosPart (cNeg C)) (cPosPart X)) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpnC (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hD' : cEq (cMulNonneg (cPosPart (cNeg C)) (cPosPart (cNeg X))) zero :=
    bt2n_cEq_trans _ _ _
      (bt2n_cMulNonneg_congr _ _ _ _ hpnC (bt2n_cEq_refl _))
      (bt2n_cMulNonneg_zero_left _)
  have hz0 : cEq (cAdd zero zero) zero :=
    bt2n_cAdd_zero_right zero bt2n_downward_zero bt2n_no_max_zero
  have hnC' : cEq (cNeg (cMulNonneg (cPosPart (cNeg C)) (cPosPart X))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cNeg_congr _ _ hC') bt2n_cNeg_zero
  have hCD' : cEq (cAdd (cNeg (cMulNonneg (cPosPart (cNeg C)) (cPosPart X)))
      (cMulNonneg (cPosPart (cNeg C)) (cPosPart (cNeg X)))) zero :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ hnC' hD') hz0
  have hmid : cEq (cAdd (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg X))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg C)) (cPosPart X)))
        (cMulNonneg (cPosPart (cNeg C)) (cPosPart (cNeg X)))))
      (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg X)))) :=
    bt2n_cEq_trans _ _ _ (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hCD')
      (bt2n_cAdd_zero_right (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg X))))
        (bt2n_downward_cNeg _) (bt2n_no_max_cNeg _))
  have hquad : cEq (cMul C X)
      (cAdd (cMulNonneg (cPosPart C) (cPosPart X))
        (cAdd (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg X))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg C)) (cPosPart X)))
            (cMulNonneg (cPosPart (cNeg C)) (cPosPart (cNeg X)))))) :=
    bt2n_cMul_quad C X _ _ _ _
      (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
  exact bt2n_cEq_trans _ _ _ hquad
    (bt2n_cAdd_congr _ _ _ _ (bt2n_cEq_refl _) hmid)

/-- **Multiplication by a non-negative cut on the left is monotone.** -/
theorem ctk_cMul_mono_right {C A B : Cut} (hC : cLe zero C) (hAB : cLe A B) :
    cLe (cMul C A) (cMul C B) := by
  have hredA : cEq (cMul C A)
      (cAdd (cMulNonneg (cPosPart C) (cPosPart A))
        (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg A))))) := ctk_cMul_reduce_left hC
  have hredB : cEq (cMul C B)
      (cAdd (cMulNonneg (cPosPart C) (cPosPart B))
        (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg B))))) := ctk_cMul_reduce_left hC
  have hpos : cLe (cMulNonneg (cPosPart C) (cPosPart A)) (cMulNonneg (cPosPart C) (cPosPart B)) :=
    bt2m_cMulNonneg_mono (fun q hq => hq) (bt2m_cPosPart_mono hAB)
  have hnegA : cLe (cPosPart (cNeg B)) (cPosPart (cNeg A)) :=
    bt2m_cPosPart_mono (bt2m_cNeg_anti hAB)
  have hneg : cLe (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg A))))
      (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg B)))) :=
    bt2m_cNeg_anti (bt2m_cMulNonneg_mono (fun q hq => hq) hnegA)
  have hadd : cLe (cAdd (cMulNonneg (cPosPart C) (cPosPart A))
      (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg A)))))
      (cAdd (cMulNonneg (cPosPart C) (cPosPart B))
        (cNeg (cMulNonneg (cPosPart C) (cPosPart (cNeg B))))) :=
    bt2m_cAdd_mono hpos hneg
  exact btl2_cLe_trans (bt2m_cLe_of_cEq hredA)
    (btl2_cLe_trans hadd (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hredB)))

/-- **The rational sine cut is increasing on `[0, 3/2]`.**  Midpoint `m = (a+b)/2`,
`e = (b-a)/2` (so `b = m+e`, `a = m-e`); the addition law at the cut level
(`btl6_expRat_add`, imaginary component) gives `sinRatCut b = cosRatCut m·sinRatCut e +
sinRatCut m·cosRatCut e` and `sinRatCut a = sinRatCut m·cosRatCut e − cosRatCut m·sinRatCut e`.
Since `cosRatCut m ≥ 0` on `[0,3/2]` (cosine positivity) and `sinRatCut e ≥ 0` for `e ≥ 0`
(`btl10_sin_lower`), `cMul`-right-monotonicity gives the bridge, and `cAdd`-monotonicity
yields `sinRatCut a ≤ sinRatCut b`.  The `a = b` case is reflexive. -/
theorem sinRatCut_increasing {a b : RatV3} (ha : qLe qZero a)
    (hb : qLe b (bt3Ratio 3 2 (by decide))) (hab : qLe a b) : cLe (sinRatCut a) (sinRatCut b) := by
  rcases bt2n_qLt_trichotomy a b with hal | heq | hba
  · -- a < b: the midpoint argument
    have hb4 : qLe b (qOfInt (4 : Int)) := bt2_qLe_trans hb (by decide : qLe (bt3Ratio 3 2 (by decide)) (qOfInt (4 : Int)))
    have ha4 : qLe (qOfInt (-4 : Int)) a := bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) ha
    let m := qMul qHalf (qAdd a b)
    let e := qMul qHalf (qSub b a)
    have hme : qEq (qAdd m e) b := btl6_mid_add a b
    have hms : qEq (qAdd m (qNeg e)) a := btl6_mid_sub a b
    have hma : qLe a m := btl6_x_le_mid a b hab
    have hmb : qLe m b := btl6_mid_le_y a b hab
    have hm0 : qLe qZero m := bt2_qLe_trans ha hma
    have he0 : qLe qZero e := btl6_half_nonneg (qSub b a) (bt2m_qLe_zero_sub hab)
    have he0pos : qLt qZero e := btl2_half_pos (bt2_qSub_pos hal)
    have he4 : qLe e (qOfInt (4 : Int)) := btl6_half_gap_le_four a b ha4 hb4
    have hm4 : qLe m (qOfInt (4 : Int)) := bt2_qLe_trans hmb hb4
    have hmneg : qLe (qOfInt (-4 : Int)) m := bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) hm0
    have heneg : qLe (qOfInt (-4 : Int)) e := bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) he0
    have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a ha4 (bt2_qLe_trans hab hb4)
    have h16b : qLe (qMul b b) (qOfInt (16 : Int)) := btl_sq_le_sixteen b (bt2_qLe_trans ha4 hab) hb4
    have h16m : qLe (qMul m m) (qOfInt (16 : Int)) := btl_sq_le_sixteen m hmneg hm4
    have h16e : qLe (qMul e e) (qOfInt (16 : Int)) := btl_sq_le_sixteen e heneg he4
    have h16ne : qLe (qMul (qNeg e) (qNeg e)) (qOfInt (16 : Int)) :=
      bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2m_qMul_neg_neg e e)) (bt2n_qEq_refl _) h16e
    have h16me : qLe (qMul (qAdd m e) (qAdd m e)) (qOfInt (16 : Int)) :=
      bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2_qEq_trans (bt2_qMul_congr_left hme) (bt2_qMul_congr_right hme))) (bt2n_qEq_refl _) h16b
    have h16ms : qLe (qMul (qAdd m (qNeg e)) (qAdd m (qNeg e))) (qOfInt (16 : Int)) :=
      bt2m_qLe_congr (bt2n_qEq_symm _ _ (bt2_qEq_trans (bt2_qMul_congr_left hms) (bt2_qMul_congr_right hms))) (bt2n_qEq_refl _) h16a
    have h1 := btl6_expRat_add m e h16m h16e h16me
    have h2 := btl6_expRat_add m (qNeg e) h16m h16ne h16ms
    have hSb : cEq (sinRatCut b)
        (cAdd (cMul (cosRatCut m) (sinRatCut e)) (cMul (sinRatCut m) (cosRatCut e))) :=
      bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (btlr_sinRatCut_respects hme)) h1.2
    have hSa : cEq (sinRatCut a)
        (cAdd (cMul (cosRatCut m) (cNeg (sinRatCut e))) (cMul (sinRatCut m) (cosRatCut e))) := by
      have hrw : cEq (cAdd (cMul (cosRatCut m) (sinRatCut (qNeg e))) (cMul (sinRatCut m) (cosRatCut (qNeg e))))
          (cAdd (cMul (cosRatCut m) (cNeg (sinRatCut e))) (cMul (sinRatCut m) (cosRatCut e))) :=
        bt2n_cAdd_congr _ _ _ _
          (bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_sinRatCut_neg e h16e))
          (bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (btl_cosRatCut_neg e))
      exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ (btlr_sinRatCut_respects hms))
        (bt2n_cEq_trans _ _ _ h2.2 hrw)
    have hcosM : cLe zero (cosRatCut m) := by
      have hmpos : qLt qZero m := by
        have hb0 : qLt qZero b := bt2m_qLt_of_le_lt ha hal
        have hbab : qLe b (qAdd a b) :=
          bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qAdd_comm b a) (bt2m_qLe_self_add ha)
        exact btl2_half_pos (bt2_qLt_of_lt_le hb0 hbab)
      have hmX : qLe m btl11X :=
        bt2_qLe_trans hmb (bt2_qLe_trans hb (by decide : qLe (bt3Ratio 3 2 (by decide)) btl11X))
      have hcp : cutPos (cosRatCut m) :=
        btl11_pos_down btl11X (by decide : qLt qZero btl11X) (by decide : qLe btl11X qTwo) btl11X_cos m hmpos hmX
      have hdown : downward (cosRatCut m) := (btsr_cos_isReal m h16m).1.2.2.2.1
      intro q hq
      exact hdown qZero q hcp hq
    have hsinE : cLe zero (sinRatCut e) := by
      have he2 : qLe e (qOfInt (2 : Int)) := by
        have hba : qLe (qSub b a) (qOfInt (4 : Int)) := by
          have hna : qLe (qNeg a) qZero := bt2m_qLe_congr (bt2_qEq_refl _) bt2n_qNeg_qZero (bt2m_qLe_neg ha)
          have hadd : qLe (qAdd b (qNeg a)) (qAdd b qZero) := bt2m_qLe_add_left (c := b) hna
          have hbo : qEq (qAdd b qZero) b := bt2_qAdd_zero b
          have hsub : qEq (qSub b a) (qAdd b (qNeg a)) := bt2_qEq_refl _
          exact bt2_qLe_trans (bt2_qLe_trans (bt2m_qLe_of_qEq hsub) hadd)
            (bt2_qLe_trans (bt2m_qLe_of_qEq hbo) hb4)
        have hhalf : qLe (qMul qHalf (qSub b a)) (qMul qHalf (qOfInt (4 : Int))) :=
          bt2m_qLe_mul_left hba (bt2m_qLe_of_lt (by decide : qLt qZero qHalf))
        have h42 : qLe (qMul qHalf (qOfInt (4 : Int))) (qOfInt (2 : Int)) :=
          bt2m_qLe_of_qEq (by decide : qEq (qMul qHalf (qOfInt (4 : Int))) (qOfInt (2 : Int)))
        exact bt2_qLe_trans hhalf h42
      have hC3 : qLt qZero (qMul btl10C3 e) := bt2n_qMul_pos btl10C3 e btl10_c3_pos he0pos
      have h0 : cLe zero (ofRat (qMul btl10C3 e)) := btl2_ofRat_le (bt2m_qLe_of_lt hC3)
      exact btl2_cLe_trans h0 (btl10_sin_lower e he0pos he2)
    -- bridge cMul (cosRatCut m) (cNeg (sinRatCut e)) ≤ cMul (cosRatCut m) (sinRatCut e)
    have hnegle : cLe (cNeg (sinRatCut e)) (sinRatCut e) :=
      btl2_cLe_trans (btl2_cLe_trans (bt2m_cNeg_anti hsinE) (bt2m_cLe_of_cEq bt2n_cNeg_zero)) hsinE
    have hpmul : cLe (cMul (cosRatCut m) (cNeg (sinRatCut e))) (cMul (cosRatCut m) (sinRatCut e)) :=
      ctk_cMul_mono_right hcosM hnegle
    have hbridge : cLe (cAdd (cMul (cosRatCut m) (cNeg (sinRatCut e))) (cMul (sinRatCut m) (cosRatCut e)))
        (cAdd (cMul (cosRatCut m) (sinRatCut e)) (cMul (sinRatCut m) (cosRatCut e))) :=
      bt2m_cAdd_mono hpmul (fun q hq => hq)
    exact btl2_cLe_trans (bt2m_cLe_of_cEq hSa)
      (btl2_cLe_trans hbridge (bt2m_cLe_of_cEq (bt2n_cEq_symm _ _ hSb)))
  · exact bt2m_cLe_of_cEq (btlr_sinRatCut_respects heq)
  · exfalso
    exact bt2m_not_qLt_of_qLe hab hba


/-! ## M. distributivity for located cuts, the complement identity, the sine cut lower bound

The cut product has no general distributivity law (the note on `sinCut_double`), but the
located real cuts that the trigonometric values produce do satisfy the right-distributivity
instance, provable by bracket squeezing: bracket the three factors one-sidedly at a small
width via `bt2n_local_setup_in`, bracket the sum by density, push both sides through the
product-bracket lemma `cMul_near_ofRat` (product error `8 M d`), and close with
`bt2m_cEq_of_bracket`.  The complement identity `sin theta = cos (pi/2 - theta)` then
follows from the addition formulas by pure cut-ring algebra, and the sine cut lower bound
for `piSixth - delta` falls out of `cosCut_between_of_rat_bounds` at
`phi = piThird + delta`. -/

/-- **`(z/2) + (z/2) = z`.**  The half-share double, used to keep the product-bracket
widths linear in the small delta. -/
theorem ctk_qHalf_add_half (z : RatV3) :
    qEq (qAdd (qMul qHalf z) (qMul qHalf z)) z := by
  have e1 : qEq (qAdd (qMul qHalf z) (qMul qHalf z))
      (qMul (qOfInt (2 : Int)) (qMul qHalf z)) := by
    exact bt2n_add_self (qMul qHalf z)
  have e2 : qEq (qMul (qOfInt (2 : Int)) (qMul qHalf z))
      (qMul (qMul (qOfInt (2 : Int)) qHalf) z) := by
    exact bt2n_qEq_symm _ _ (bt2_qMul_assoc (qOfInt (2 : Int)) qHalf z)
  have e3 : qEq (qMul (qOfInt (2 : Int)) qHalf) qOne := by decide
  have e4 : qEq (qMul (qMul (qOfInt (2 : Int)) qHalf) z) (qMul qOne z) := by
    exact qEq_congr_mul e3 (bt2_qEq_refl z)
  have e5 : qEq (qMul qOne z) z := bt2_qEq_trans (bt2_qMul_comm qOne z) (bt2_qMul_one z)
  exact bt2_qEq_trans e1 (bt2_qEq_trans e2 (bt2_qEq_trans e4 e5))

/-- **(le, lt) transitivity** for the rational order: `a <= b` and `b < c` give `a < c`. -/
theorem ctk_qLt_of_qLe_of_lt {a b c : RatV3} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  rcases bt2n_qLt_trichotomy a b with hl | he | hg
  · exact bt2_qLt_trans hl h2
  · exact (bt2_qLt_congr_left he).mpr h2
  · exact absurd hg (bt2m_not_qLt_of_qLe h1)

/-- From `cLe (ofRat u) X` and `qLt v u`: `cLt (ofRat v) X`.  The witness is `v` itself,
which lies in `X` because `X` contains everything below `u`. -/
theorem ctk_cLt_ofRat_of_cLe {X : Cut} {u v : RatV3} (hv : qLt v u)
    (hle : cLe (ofRat u) X) : cLt (ofRat v) X := by
  refine ⟨v, ?_, ?_⟩
  · show X.L v
    exact hle v hv
  · intro hlt
    have h : qLt v v := hlt
    exact bt2n_qLt_irrefl v h

/-- **One-sided bracket transfer for the cut sum.**  If `X` sits in `[x, x + d]` and `Y`
in `[y, y + e]` as rational brackets, then `X + Y` sits in `[x + y, x + y + d + e]`.  The
upper inclusion is pointwise; the lower inclusion is the density step: every `q < x + y`
strictly exceeds `(x - h) + (y - h)` for `h = (x + y - q)/4`, and both summands are cut
members because each bracket contains everything below its centre. -/
theorem ctk_cAdd_ofRat_bracket {X Y : Cut} {x y d e : RatV3}
    (hxlo : cLe (ofRat x) X) (hxhi : cLe X (ofRat (qAdd x d)))
    (hylo : cLe (ofRat y) Y) (hyhi : cLe Y (ofRat (qAdd y e))) :
    cLe (ofRat (qAdd x y)) (cAdd X Y) ∧
    cLe (cAdd X Y) (ofRat (qAdd (qAdd x y) (qAdd d e))) := by
  constructor
  · intro q hq
    have hpx : qLt (qSub q y) x := by
      have h1 : qLt q (qAdd y x) := (bt2_qLt_congr_right (bt2_qAdd_comm x y)).mp hq
      exact (bt2_qLt_sub_iff).mpr h1
    obtain ⟨p, hp1, hp2⟩ := bt2_qLt_mid hpx
    have hpX : X.L p := hxlo p hp2
    have hpy : qLt (qSub q p) y := by
      have h1 : qLt q (qAdd p y) := by
        have h2 : qLt (qAdd (qSub q y) y) (qAdd p y) := bt2_qLt_add_right hp1
        have h3 : qEq (qAdd (qSub q y) y) q := bt2n_qAdd_qSub_cancel q y
        exact (bt2_qLt_congr_left h3).mp h2
      exact (bt2_qLt_sub_iff).mpr h1
    obtain ⟨r, hr1, hr2⟩ := bt2_qLt_mid hpy
    have hrY : Y.L r := hylo r hr2
    refine ⟨p, r, hpX, hrY, ?_⟩
    have h1 : qLt (qAdd (qSub q p) p) (qAdd r p) := bt2_qLt_add_right hr1
    have h2 : qEq (qAdd (qSub q p) p) q := bt2n_qAdd_qSub_cancel q p
    have h3 : qEq (qAdd r p) (qAdd p r) := bt2_qAdd_comm r p
    exact (bt2_qLt_congr_right h3).mp ((bt2_qLt_congr_left h2).mp h1)
  · intro s hs
    rcases hs with ⟨p, r, hp, hr, hs'⟩
    have hp' : qLt p (qAdd x d) := hxhi p hp
    have hr' : qLt r (qAdd y e) := hyhi r hr
    have h1 : qLt (qAdd p r) (qAdd (qAdd x d) (qAdd y e)) := bt2_qAdd_lt_add hp' hr'
    have h2 : qEq (qAdd (qAdd x d) (qAdd y e)) (qAdd (qAdd x y) (qAdd d e)) := by
      have s1 : qEq (qAdd (qAdd x d) (qAdd y e)) (qAdd (qAdd (qAdd x d) y) e) := by
        exact bt2n_qEq_symm _ _ (bt2_qAdd_assoc (qAdd x d) y e)
      have s2 : qEq (qAdd (qAdd (qAdd x d) y) e) (qAdd (qAdd x (qAdd d y)) e) := by
        exact bt2_qAdd_congr_left (bt2_qAdd_assoc x d y)
      have s3 : qEq (qAdd (qAdd x (qAdd d y)) e) (qAdd (qAdd x (qAdd y d)) e) := by
        exact bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2_qAdd_comm d y))
      have s4 : qEq (qAdd (qAdd x (qAdd y d)) e) (qAdd (qAdd (qAdd x y) d) e) := by
        exact bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2_qAdd_assoc x y d))
      have s5 : qEq (qAdd (qAdd (qAdd x y) d) e) (qAdd (qAdd x y) (qAdd d e)) := by
        exact bt2_qAdd_assoc (qAdd x y) d e
      exact bt2_qEq_trans s1 (bt2_qEq_trans s2 (bt2_qEq_trans s3 (bt2_qEq_trans s4 s5)))
    exact bt2_qLt_trans hs'
      (bt2n_qLt_of_qLt_of_qLe (qAdd p r) (qAdd (qAdd x d) (qAdd y e))
        (qAdd (qAdd x y) (qAdd d e)) h1 (bt2m_qLe_of_qEq h2))

/-- **`cSub P Q = zero` implies `P = Q`** for real cuts: add `Q` to both sides and
reassociate. -/
theorem ctk_cEq_of_cSub_zero {P Q : Cut} (hP : IsReal P) (hQ : IsReal Q)
    (h : cEq (cSub P Q) zero) : cEq P Q := by
  have hPc : IsCut P := hP.1
  have hQc : IsCut Q := hQ.1
  have hnmP : no_max P := hPc.2.2.2.2
  have hnmQ : no_max Q := hQc.2.2.2.2
  have hnmNQ : no_max (cNeg Q) := (T_BT_2_2_cNeg_isCut Q hQc).2.2.2.2
  have hnmNQ : no_max (cNeg Q) := (T_BT_2_2_cNeg_isCut Q hQc).2.2.2.2
  -- (P + (-Q)) + Q = P  (reassociate, cancel, zero)
  have hL : cEq (cAdd (cAdd P (cNeg Q)) Q) P := by
    have a1 : cEq (cAdd (cAdd P (cNeg Q)) Q) (cAdd P (cAdd (cNeg Q) Q)) :=
      bt2n_cAdd_assoc P (cNeg Q) Q hnmNQ hnmP
    have a2 : cEq (cAdd (cNeg Q) Q) zero := by
      have c1 : cEq (cAdd (cNeg Q) Q) (cAdd Q (cNeg Q)) := T_BT_2_2_cAdd_comm (cNeg Q) Q
      exact bt2n_cEq_trans _ _ _ c1 (T_BT_2_2_cAdd_neg Q hQ)
    have a3 : cEq (cAdd P (cAdd (cNeg Q) Q)) (cAdd P zero) :=
      bt2n_cAdd_congr _ _ _ _ (bt2_cEq_refl _) a2
    have a4 : cEq (cAdd P zero) P := T_BT_2_2_cAdd_zero P hPc
    exact bt2n_cEq_trans _ _ _ a1 (bt2n_cEq_trans _ _ _ a3 a4)
  -- (P + (-Q)) + Q = 0 + Q = Q  (congruence on h, zero-add)
  have hR : cEq (cAdd (cAdd P (cNeg Q)) Q) Q := by
    have b1 : cEq (cAdd (cAdd P (cNeg Q)) Q) (cAdd zero Q) := by
      show cEq (cAdd (cSub P Q) Q) (cAdd zero Q)
      exact bt2n_cAdd_congr _ _ _ _ h (bt2_cEq_refl _)
    have b2 : cEq (cAdd zero Q) (cAdd Q zero) := T_BT_2_2_cAdd_comm zero Q
    have b3 : cEq (cAdd Q zero) Q := T_BT_2_2_cAdd_zero Q hQc
    exact bt2n_cEq_trans _ _ _ b1 (bt2n_cEq_trans _ _ _ b2 b3)
  exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hL) hR

/-- **Window 2 implies window 4.** -/
theorem ctk_win2_to_win4 {theta : Cut} (h : InWindow (bt3Ratio 2 1 (by decide)) theta) :
    InWindow (bt3Ratio 4 1 (by decide)) theta := by
  refine ⟨h.1, ?_, ?_⟩
  · obtain ⟨w, hw, hnw⟩ := h.2.1
    refine ⟨w, hw, ?_⟩
    intro hlt
    have h1 : qLt w (bt3Ratio (-2) 1 (by decide)) := by
      have h2 : qLt w (bt3Ratio (-4) 1 (by decide)) := hlt
      exact bt2n_qLt_of_qLt_of_qLe w (bt3Ratio (-4) 1 (by decide))
        (bt3Ratio (-2) 1 (by decide)) h2
        (by decide : qLe (bt3Ratio (-4) 1 (by decide)) (bt3Ratio (-2) 1 (by decide)))
    exact hnw h1
  · exact cLt_of_cLe_lt (by decide : qLt (bt3Ratio 2 1 (by decide)) (bt3Ratio 4 1 (by decide)))
      (ctk_cLe_of_cLt h.1.1 (T_BT_2_2_ofRat_isCut (bt3Ratio 2 1 (by decide))) h.2.2)
/-- **`(a - e) + (b - e) = (a + b) - (e + e)`.**  The abelian regrouping used to merge
two product-bracket errors into one. -/
theorem ctk_qSub_add_qSub {a b e : RatV3} :
    qEq (qAdd (qSub a e) (qSub b e)) (qSub (qAdd a b) (qAdd e e)) := by
  have s0 : qEq (qAdd (qSub a e) (qSub b e))
      (qAdd (qAdd a (qNeg e)) (qAdd b (qNeg e))) := bt2_qEq_refl _
  have s1 : qEq (qAdd (qAdd a (qNeg e)) (qAdd b (qNeg e)))
      (qAdd (qAdd (qAdd a (qNeg e)) b) (qNeg e)) := by
    exact bt2n_qEq_symm _ _ (bt2_qAdd_assoc (qAdd a (qNeg e)) b (qNeg e))
  have s2 : qEq (qAdd (qAdd (qAdd a (qNeg e)) b) (qNeg e))
      (qAdd (qAdd a (qAdd (qNeg e) b)) (qNeg e)) := by
    exact bt2_qAdd_congr_left (bt2_qAdd_assoc a (qNeg e) b)
  have s3 : qEq (qAdd (qAdd a (qAdd (qNeg e) b)) (qNeg e))
      (qAdd (qAdd a (qAdd b (qNeg e))) (qNeg e)) := by
    exact bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2_qAdd_comm (qNeg e) b))
  have s4 : qEq (qAdd (qAdd a (qAdd b (qNeg e))) (qNeg e))
      (qAdd (qAdd (qAdd a b) (qNeg e)) (qNeg e)) := by
    exact bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2_qAdd_assoc a b (qNeg e)))
  have s5 : qEq (qAdd (qAdd (qAdd a b) (qNeg e)) (qNeg e))
      (qAdd (qAdd a b) (qAdd (qNeg e) (qNeg e))) := by
    exact bt2_qAdd_assoc (qAdd a b) (qNeg e) (qNeg e)
  have s6 : qEq (qAdd (qAdd a b) (qAdd (qNeg e) (qNeg e)))
      (qAdd (qAdd a b) (qNeg (qAdd e e))) := by
    exact bt2_qAdd_congr_right (bt2n_qEq_symm _ _ (bt2n_qNeg_qAdd e e))
  have s7 : qEq (qAdd (qAdd a b) (qNeg (qAdd e e)))
      (qSub (qAdd a b) (qAdd e e)) := bt2_qEq_refl _
  exact bt2_qEq_trans s0 (bt2_qEq_trans s1 (bt2_qEq_trans s2
    (bt2_qEq_trans s3 (bt2_qEq_trans s4 (bt2_qEq_trans s5 (bt2_qEq_trans s6 s7))))))

/-- **`(a + e) + (b + e) = (a + b) + (e + e)`.**  The additive mirror of
`ctk_qSub_add_qSub`. -/
theorem ctk_qAdd_add_qAdd {a b e : RatV3} :
    qEq (qAdd (qAdd a e) (qAdd b e)) (qAdd (qAdd a b) (qAdd e e)) := by
  have t0 : qEq (qAdd (qAdd a e) (qAdd b e)) (qAdd (qAdd (qAdd a e) b) e) := by
    exact bt2n_qEq_symm _ _ (bt2_qAdd_assoc (qAdd a e) b e)
  have t1 : qEq (qAdd (qAdd (qAdd a e) b) e) (qAdd (qAdd a (qAdd e b)) e) := by
    exact bt2_qAdd_congr_left (bt2_qAdd_assoc a e b)
  have t2 : qEq (qAdd (qAdd a (qAdd e b)) e) (qAdd (qAdd a (qAdd b e)) e) := by
    exact bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2_qAdd_comm e b))
  have t3 : qEq (qAdd (qAdd a (qAdd b e)) e) (qAdd (qAdd (qAdd a b) e) e) := by
    exact bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2_qAdd_assoc a b e))
  have t4 : qEq (qAdd (qAdd (qAdd a b) e) e) (qAdd (qAdd a b) (qAdd e e)) := by
    exact bt2_qAdd_assoc (qAdd a b) e e
  exact bt2_qEq_trans t0 (bt2_qEq_trans t1 (bt2_qEq_trans t2
    (bt2_qEq_trans t3 t4)))

/-- **`(C + K) - (C - K) = K + K`.**  The bracket width of the symmetric squeeze. -/
theorem ctk_qSub_add_sub {C K : RatV3} :
    qEq (qSub (qAdd C K) (qSub C K)) (qAdd K K) := by
  have s1 : qEq (qSub (qAdd C K) (qSub C K))
      (qAdd (qAdd C K) (qNeg (qAdd C (qNeg K)))) := bt2_qEq_refl _
  have s2 : qEq (qNeg (qAdd C (qNeg K))) (qAdd (qNeg C) K) := by
    have t1 : qEq (qNeg (qAdd C (qNeg K))) (qAdd (qNeg C) (qNeg (qNeg K))) := by
      exact bt2n_qNeg_qAdd C (qNeg K)
    have t2 : qEq (qNeg (qNeg K)) K := bt2_qNeg_neg K
    exact bt2_qEq_trans t1 (bt2_qAdd_congr_right t2)
  have s3 : qEq (qAdd (qAdd C K) (qNeg (qAdd C (qNeg K))))
      (qAdd (qAdd C K) (qAdd (qNeg C) K)) := by
    exact bt2_qAdd_congr_right s2
  have s4 : qEq (qAdd (qAdd C K) (qAdd (qNeg C) K))
      (qAdd (qAdd (qAdd C K) (qNeg C)) K) := by
    exact bt2n_qEq_symm _ _ (bt2_qAdd_assoc (qAdd C K) (qNeg C) K)
  have s5 : qEq (qAdd (qAdd (qAdd C K) (qNeg C)) K)
      (qAdd (qAdd C (qAdd K (qNeg C))) K) := by
    exact bt2_qAdd_congr_left (bt2_qAdd_assoc C K (qNeg C))
  have s6 : qEq (qAdd (qAdd C (qAdd K (qNeg C))) K) (qAdd K K) := by
    have u1 : qEq (qAdd (qAdd C (qAdd K (qNeg C))) K)
        (qAdd (qAdd C (qAdd (qNeg C) K)) K) := by
      exact bt2_qAdd_congr_left (bt2_qAdd_congr_right (bt2_qAdd_comm K (qNeg C)))
    have u2 : qEq (qAdd (qAdd C (qAdd (qNeg C) K)) K)
        (qAdd (qAdd (qAdd C (qNeg C)) K) K) := by
      exact bt2_qAdd_congr_left (bt2n_qEq_symm _ _ (bt2_qAdd_assoc C (qNeg C) K))
    have u3 : qEq (qAdd (qAdd (qAdd C (qNeg C)) K) K) (qAdd (qAdd qZero K) K) := by
      exact bt2_qAdd_congr_left (bt2_qAdd_congr_left (bt2_qAdd_neg C))
    have u4 : qEq (qAdd (qAdd qZero K) K) (qAdd K K) := by
      exact bt2_qAdd_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero K) (bt2_qAdd_zero K))
    exact bt2_qEq_trans u1 (bt2_qEq_trans u2 (bt2_qEq_trans u3 u4))
  exact bt2_qEq_trans s1 (bt2_qEq_trans s3 (bt2_qEq_trans s4
    (bt2_qEq_trans s5 s6)))

/-- **Doubling: `(n·y) + (n·y) = (2n)·y`.**  The constant bookkeeping for the error
budget. -/
theorem ctk_qAdd_qMul_qMul {n : Int} {y : RatV3} :
    qEq (qAdd (qMul (qOfInt n) y) (qMul (qOfInt n) y))
      (qMul (qOfInt (2 * n)) y) := by
  have z1 : qEq (qAdd (qMul (qOfInt n) y) (qMul (qOfInt n) y))
      (qMul (qOfInt (2 : Int)) (qMul (qOfInt n) y)) := by
    exact bt2n_add_self (qMul (qOfInt n) y)
  have z2 : qEq (qMul (qOfInt (2 : Int)) (qMul (qOfInt n) y))
      (qMul (qMul (qOfInt (2 : Int)) (qOfInt n)) y) := by
    exact bt2n_qEq_symm _ _ (bt2_qMul_assoc (qOfInt (2 : Int)) (qOfInt n) y)
  have z3 : qEq (qMul (qMul (qOfInt (2 : Int)) (qOfInt n)) y)
      (qMul (qOfInt (2 * n)) y) := by
    exact bt2_qEq_refl _
  exact bt2_qEq_trans z1 (bt2_qEq_trans z2 z3)

/-- **`3·B = B + B + B`.**  Used to bound the doubled setup constant. -/
theorem ctk_three_mul {B : RatV3} :
    qEq (qAdd (qAdd B B) B) (qMul (qOfInt (3 : Int)) B) := by
  have e1 : qEq (qMul (qOfInt (3 : Int)) B)
      (qMul (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int))) B) := by
    exact qEq_congr_mul (by decide : qEq (qOfInt (3 : Int))
      (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int)))) (bt2_qEq_refl B)
  have e2 : qEq (qMul (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int))) B)
      (qAdd (qMul (qOfInt (2 : Int)) B) (qMul (qOfInt (1 : Int)) B)) := by
    have r1 : qEq (qMul (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int))) B)
        (qMul B (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int)))) := by
      exact bt2_qMul_comm (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int))) B
    have r2 : qEq (qMul B (qAdd (qOfInt (2 : Int)) (qOfInt (1 : Int))))
        (qAdd (qMul B (qOfInt (2 : Int))) (qMul B (qOfInt (1 : Int)))) := by
      exact qMul_distrib B (qOfInt (2 : Int)) (qOfInt (1 : Int))
    have r3 : qEq (qAdd (qMul B (qOfInt (2 : Int))) (qMul B (qOfInt (1 : Int))))
        (qAdd (qMul (qOfInt (2 : Int)) B) (qMul (qOfInt (1 : Int)) B)) := by
      have s1 : qEq (qAdd (qMul B (qOfInt (2 : Int))) (qMul B (qOfInt (1 : Int))))
          (qAdd (qMul (qOfInt (2 : Int)) B) (qMul B (qOfInt (1 : Int)))) := by
        exact bt2_qAdd_congr_left (bt2_qMul_comm B (qOfInt (2 : Int)))
      have s2 : qEq (qAdd (qMul (qOfInt (2 : Int)) B) (qMul B (qOfInt (1 : Int))))
          (qAdd (qMul (qOfInt (2 : Int)) B) (qMul (qOfInt (1 : Int)) B)) := by
        exact bt2_qAdd_congr_right (bt2_qMul_comm B (qOfInt (1 : Int)))
      exact bt2_qEq_trans s1 s2
    exact bt2_qEq_trans r1 (bt2_qEq_trans r2 r3)
  have e3 : qEq (qMul (qOfInt (1 : Int)) B) B := by
    exact bt2_qEq_trans (qEq_congr_mul (by decide : qEq (qOfInt (1 : Int)) qOne)
      (bt2_qEq_refl B)) (bt2_qEq_trans (bt2_qMul_comm qOne B) (bt2_qMul_one B))
  have e4 : qEq (qMul (qOfInt (2 : Int)) B) (qAdd B B) := by
    exact bt2n_qEq_symm _ _ (bt2n_add_self B)
  have e5 : qEq (qAdd (qMul (qOfInt (2 : Int)) B) (qMul (qOfInt (1 : Int)) B))
      (qAdd (qAdd B B) B) := by
    exact bt2_qEq_trans (bt2_qAdd_congr_left e4) (bt2_qAdd_congr_right e3)
  exact bt2_qEq_symm (bt2_qEq_trans e1 (bt2_qEq_trans e2 e5))
/-- **`A + E = (A - E) + (E + E)`.**  Re-centering identity for the product brackets: 
the upper inclusion of `cMul X Z` restated with the shifted centre. -/
theorem ctk_qAdd_A_eq {A E : RatV3} :
    qEq (qAdd A E) (qAdd (qSub A E) (qAdd E E)) := by
  have i1 : qEq (qAdd (qAdd A (qNeg E)) (qAdd E E))
      (qAdd A (qAdd (qNeg E) (qAdd E E))) := by
    exact bt2_qAdd_assoc A (qNeg E) (qAdd E E)
  have i2 : qEq (qAdd (qNeg E) (qAdd E E)) (qAdd (qAdd (qNeg E) E) E) := by
    exact bt2n_qEq_symm _ _ (bt2_qAdd_assoc (qNeg E) E E)
  have i3 : qEq (qAdd (qNeg E) E) qZero := by
    exact bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_comm E (qNeg E))) (bt2_qAdd_neg E)
  have i4 : qEq (qAdd (qAdd (qNeg E) E) E) (qAdd qZero E) := by
    exact bt2_qAdd_congr_left i3
  have i5 : qEq (qAdd qZero E) E := by
    exact bt2_qEq_trans (bt2_qAdd_comm qZero E) (bt2_qAdd_zero E)
  have i6 : qEq (qAdd (qAdd (qNeg E) E) E) E := by
    exact bt2_qEq_trans i4 i5
  have i6' : qEq (qAdd (qNeg E) (qAdd E E)) E := by
    exact bt2_qEq_trans i2 i6
  have i7 : qEq (qAdd A (qAdd (qNeg E) (qAdd E E))) (qAdd A E) := by
    exact bt2_qAdd_congr_right i6'
  have i8 : qEq (qAdd (qAdd A (qNeg E)) (qAdd E E)) (qAdd A E) := by
    exact bt2_qEq_trans i1 i7
  show qEq (qAdd A E) (qAdd (qSub A E) (qAdd E E))
  exact bt2_qEq_symm i8
/-- **Right distributivity of the cut product over the cut sum, for located cuts.**
`(X + Y) · Z = X·Z + Y·Z`.  The proof brackets `X`, `Y`, `Z` one-sidedly at width
`delta/2` via `bt2n_local_setup_in`, brackets `X + Y` at `[x + y, x + y + delta]` by
`ctk_cAdd_ofRat_bracket`, pushes the left side through `cMul_near_ofRat` with the
doubled bound `2M + 1`, pushes the two right-side products through with `M`, and
squeezes: the common rational bracket `[C - K, C + K]`, `K = eL + (E + E)` with
`eL, E + E <= 32 B delta`, has width `2K <= 128 B delta`, which
`bt2n_small_delta_lt_one` makes smaller than any prescribed eps. -/
theorem ctk_cMul_cAdd_right_distrib (X Y Z : Cut) (hX : IsReal X) (hY : IsReal Y)
    (hZ : IsReal Z) :
    cEq (cMul (cAdd X Y) Z) (cAdd (cMul X Z) (cMul Y Z)) := by
  have hnmL : no_max (cMul (cAdd X Y) Z) := by
    exact T_BT_2_2_cMul_no_max (cAdd X Y) Z (T_BT_2_2_cAdd_isCut X Y hX.1 hY.1) hZ.1
  have hnmR : no_max (cAdd (cMul X Z) (cMul Y Z)) := by
    exact T_BT_2_2_cAdd_no_max (cMul X Z) (cMul Y Z)
      (T_BT_2_2_cMul_no_max X Z hX.1 hZ.1) (T_BT_2_2_cMul_no_max Y Z hY.1 hZ.1)
  refine bt2m_cEq_of_bracket hnmL hnmR ?_
  intro eps heps
  obtain ⟨x0X, hx0X⟩ := hX.1.2.1
  obtain ⟨M0X, hM0X⟩ := hX.1.2.2.1
  obtain ⟨x0Y, hx0Y⟩ := hY.1.2.1
  obtain ⟨M0Y, hM0Y⟩ := hY.1.2.2.1
  obtain ⟨x0Z, hx0Z⟩ := hZ.1.2.1
  obtain ⟨M0Z, hM0Z⟩ := hZ.1.2.2.1
  let Zs : RatV3 := qAdd (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0X) (bt2m_yabs M0X))
      (bt2m_yabs x0Y)) (bt2m_yabs M0Y)) (bt2m_yabs x0Z)) (bt2m_yabs M0Z)
  let B : RatV3 := qAdd Zs (qAdd qOne qOne)
  have hZs0 : qLe qZero Zs := by
    have hs1 : qLe qZero (qAdd (bt2m_yabs x0X) (bt2m_yabs M0X)) := by
      exact bt2m_v_qLe_add2 (bt2m_yabs_nonneg x0X) (bt2m_yabs_nonneg M0X)
    have hs2 : qLe qZero (qAdd (qAdd (bt2m_yabs x0X) (bt2m_yabs M0X)) (bt2m_yabs x0Y)) := by
      exact bt2m_v_qLe_add2 hs1 (bt2m_yabs_nonneg x0Y)
    have hs3 : qLe qZero (qAdd (qAdd (qAdd (bt2m_yabs x0X) (bt2m_yabs M0X))
        (bt2m_yabs x0Y)) (bt2m_yabs M0Y)) := by
      exact bt2m_v_qLe_add2 hs2 (bt2m_yabs_nonneg M0Y)
    have hs4 : qLe qZero (qAdd (qAdd (qAdd (qAdd (bt2m_yabs x0X) (bt2m_yabs M0X))
        (bt2m_yabs x0Y)) (bt2m_yabs M0Y)) (bt2m_yabs x0Z)) := by
      exact bt2m_v_qLe_add2 hs3 (bt2m_yabs_nonneg x0Z)
    show qLe qZero Zs
    exact bt2m_v_qLe_add2 hs4 (bt2m_yabs_nonneg M0Z)
  have hB0 : qLt qZero B := by
    have t1 : qLt qZero (qAdd qOne qOne) := by decide
    have t2a : qLe (qAdd qOne qOne) (qAdd (qAdd qOne qOne) Zs) := by
      exact bt2m_qLe_self_add (a := qAdd qOne qOne) (d := Zs) hZs0
    have t2c : qLe (qAdd (qAdd qOne qOne) Zs) B := by
      show qLe (qAdd (qAdd qOne qOne) Zs) (qAdd Zs (qAdd qOne qOne))
      exact bt2m_qLe_of_qEq (bt2_qAdd_comm (qAdd qOne qOne) Zs)
    show qLt qZero B
    exact bt2n_qLt_of_qLt_of_qLe qZero (qAdd qOne qOne) B t1 (bt2_qLe_trans t2a t2c)
  let C1 : RatV3 := qMul (qOfInt (128 : Int)) B
  have hC10 : qLt qZero C1 := by
    exact bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (128 : Int))) hB0
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := bt2n_small_delta_lt_one hC10 heps
  let δ₂ : RatV3 := qMul qHalf δ
  have hδ₂0 : qLt qZero δ₂ := btl2_half_pos hδ0
  have hδ₂δ : qLt δ₂ δ := btl2_half_lt_self hδ0
  have hδ₂1 : qLt δ₂ qOne := bt2_qLt_trans hδ₂δ hδ1
  obtain ⟨M, x, y, z, hMle, hM0, hM1, hδM, hxnM, hxM, hynM, hyM, hznM, hzM,
    hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩ := by
    exact bt2n_local_setup_in X Y Z hX hY hZ x0X M0X x0Y M0Y x0Z M0Z δ₂
      hx0X hM0X hx0Y hM0Y hx0Z hM0Z hδ₂0 hδ₂1
  have hMB : qLe M B := hMle
  have h1B : qLe qOne B := by
    have t1 : qLe qOne (qAdd qOne Zs) := bt2m_qLe_self_add (a := qOne) (d := Zs) hZs0
    have t4 : qLe (qAdd qOne Zs) (qAdd Zs qOne) := by
      exact bt2m_qLe_of_qEq (bt2_qAdd_comm qOne Zs)
    have t3 : qLe (qAdd Zs qOne) B := by
      show qLe (qAdd Zs qOne) (qAdd Zs (qAdd qOne qOne))
      exact bt2m_qLe_add_left (c := Zs) (by decide : qLe qOne (qAdd qOne qOne))
    show qLe qOne B
    exact bt2_qLe_trans (bt2_qLe_trans t1 t4) t3
  have hM₂3B : qLe (qAdd (qAdd M M) qOne) (qMul (qOfInt (3 : Int)) B) := by
    have t1 : qLe (qAdd M M) (qAdd B B) := by
      have t1a : qLe (qAdd M M) (qAdd B M) := bt2m_qLe_add_right hMB
      have t1b : qLe (qAdd B M) (qAdd B B) := bt2m_qLe_add_left hMB
      exact bt2_qLe_trans t1a t1b
    have t2 : qLe (qAdd (qAdd M M) qOne) (qAdd (qAdd B B) qOne) := bt2m_qLe_add_right t1
    have t3 : qLe (qAdd (qAdd B B) qOne) (qAdd (qAdd B B) B) := bt2m_qLe_add_left h1B
    have t4 : qLe (qAdd (qAdd B B) B) (qMul (qOfInt (3 : Int)) B) := by
      exact bt2m_qLe_of_qEq (ctk_three_mul (B := B))
    show qLe (qAdd (qAdd M M) qOne) (qMul (qOfInt (3 : Int)) B)
    exact bt2_qLe_trans t2 (bt2_qLe_trans t3 t4)
  let M₂ : RatV3 := qAdd (qAdd M M) qOne
  have hMM : qLt M M₂ := by
    have t1 : qLt M (qAdd M M) := bt2n_qAdd_self_lt M M hM0
    have t2 : qLt (qAdd M M) M₂ := by
      exact bt2n_qAdd_self_lt (qAdd M M) qOne (by decide : qLt qZero qOne)
    exact bt2_qLt_trans t1 t2
  have hM₂0 : qLt qZero M₂ := by
    have t1 : qLt qZero (qAdd M M) := bt2_qAdd_lt_add hM0 hM0
    exact bt2_qLt_trans t1 (bt2n_qAdd_self_lt (qAdd M M) qOne
      (by decide : qLt qZero qOne))
  have hδ₂₂δ : qEq (qAdd δ₂ δ₂) δ := ctk_qHalf_add_half δ
  have hδ₂₂M₂ : qLt (qAdd δ₂ δ₂) M₂ := by
    have t3 : qLt (qAdd δ₂ δ₂) (qAdd M M) := bt2_qAdd_lt_add hδM hδM
    have t4 : qLt (qAdd M M) M₂ := by
      exact bt2n_qAdd_self_lt (qAdd M M) qOne (by decide : qLt qZero qOne)
    exact bt2_qLt_trans t3 t4
  have hcxM₂ : qLt (qAdd x y) M₂ := by
    have t1 : qLt (qAdd x y) (qAdd M M) := bt2_qAdd_lt_add hxM hyM
    exact bt2_qLt_trans t1
      (bt2n_qAdd_self_lt (qAdd M M) qOne (by decide : qLt qZero qOne))
  have hcxnM₂ : qLt (qNeg M₂) (qAdd x y) := by
    have t1 : qLt (qAdd (qNeg M) (qNeg M)) (qAdd x y) := bt2_qAdd_lt_add hxnM hynM
    have t2 : qEq (qAdd (qNeg M) (qNeg M)) (qNeg (qAdd M M)) := by
      exact bt2n_qEq_symm _ _ (bt2n_qNeg_qAdd M M)
    have t3 : qLt (qNeg (qAdd M M)) (qAdd x y) := (bt2_qLt_congr_left t2).mp t1
    have t4 : qLt (qNeg M₂) (qNeg (qAdd M M)) := by
      exact bt2_qNeg_lt_neg
        (bt2n_qAdd_self_lt (qAdd M M) qOne (by decide : qLt qZero qOne))
    exact bt2_qLt_trans t4 t3
  have hzM₂ : qLt z M₂ := bt2_qLt_trans hzM hMM
  have hznM₂ : qLt (qNeg M₂) z := bt2_qLt_trans (bt2_qNeg_lt_neg hMM) hznM
  have hsum := ctk_cAdd_ofRat_bracket hxlo hxhi hylo hyhi
  have hsum1 := hsum.1
  have hsum2 := hsum.2
  have hzhi2 : cLe Z (ofRat (qAdd z (qAdd δ₂ δ₂))) := by
    have w1 : qLe δ₂ (qAdd δ₂ δ₂) := by
      exact bt2m_qLe_of_lt (bt2n_qAdd_self_lt δ₂ δ₂ hδ₂0)
    have w2 : qLe (qAdd z δ₂) (qAdd z (qAdd δ₂ δ₂)) := bt2m_qLe_add_left (c := z) w1
    exact btl2_cLe_trans hzhi (btl2_ofRat_le w2)
  have hLprod := cMul_near_ofRat (cAdd X Y) Z
    (T_BT_2_2_cAdd_isCut X Y hX.1 hY.1) hZ.1
    (qAdd x y) z (qAdd δ₂ δ₂) M₂ hsum1 hsum2 hzlo hzhi2
    (bt2_qAdd_lt_add hδ₂0 hδ₂0) hδ₂₂M₂ hM₂0 hcxM₂ hcxnM₂ hzM₂ hznM₂
  have hXZ := cMul_near_ofRat X Z hX.1 hZ.1 x z δ₂ M hxlo hxhi hzlo hzhi
    hδ₂0 hδM hM0 hxM hxnM hzM hznM
  have hYZ := cMul_near_ofRat Y Z hY.1 hZ.1 y z δ₂ M hylo hyhi hzlo hzhi
    hδ₂0 hδM hM0 hyM hynM hzM hznM
  let eL : RatV3 := qMul (qOfInt (8 : Int)) (qMul M₂ (qAdd δ₂ δ₂))
  let E : RatV3 := qMul (qOfInt (8 : Int)) (qMul M δ₂)
  let W : RatV3 := qMul (qOfInt (32 : Int)) (qMul B δ)
  let C : RatV3 := qAdd (qMul x z) (qMul y z)
  let K : RatV3 := qAdd eL (qAdd E E)
  let L : RatV3 := qSub C K
  let U : RatV3 := qAdd C K
  have hxhi' : cLe (cMul X Z) (ofRat (qAdd (qSub (qMul x z) E) (qAdd E E))) := by
    exact btl2_cLe_trans hXZ.2
      (btl2_ofRat_le (bt2m_qLe_of_qEq (ctk_qAdd_A_eq (A := qMul x z) (E := E))))
  have hyhi' : cLe (cMul Y Z) (ofRat (qAdd (qSub (qMul y z) E) (qAdd E E))) := by
    exact btl2_cLe_trans hYZ.2
      (btl2_ofRat_le (bt2m_qLe_of_qEq (ctk_qAdd_A_eq (A := qMul y z) (E := E))))
  have hRsum := ctk_cAdd_ofRat_bracket hXZ.1 hxhi' hYZ.1 hyhi'
  have hRu : cLe (cAdd (cMul X Z) (cMul Y Z))
      (ofRat (qAdd (qAdd (qMul x z) E) (qAdd (qMul y z) E))) := by
    intro s hs
    rcases hs with ⟨p, r, hp, hr, hs'⟩
    have hp' : qLt p (qAdd (qMul x z) E) := hXZ.2 p hp
    have hr' : qLt r (qAdd (qMul y z) E) := hYZ.2 r hr
    exact bt2_qLt_trans hs' (bt2_qAdd_lt_add hp' hr')
  have hCent : qEq (qMul (qAdd x y) z) C := by
    have c1 : qEq (qMul (qAdd x y) z) (qMul z (qAdd x y)) := bt2_qMul_comm (qAdd x y) z
    have c2 : qEq (qMul z (qAdd x y)) (qAdd (qMul z x) (qMul z y)) := qMul_distrib z x y
    have c3 : qEq (qAdd (qMul z x) (qMul z y)) (qAdd (qMul x z) (qMul y z)) := by
      have c3a : qEq (qAdd (qMul z x) (qMul z y)) (qAdd (qMul x z) (qMul z y)) := by
        exact bt2_qAdd_congr_left (bt2_qMul_comm z x)
      have c3b : qEq (qAdd (qMul x z) (qMul z y)) (qAdd (qMul x z) (qMul y z)) := by
        exact bt2_qAdd_congr_right (bt2_qMul_comm z y)
      exact bt2_qEq_trans c3a c3b
    show qEq (qMul (qAdd x y) z) C
    exact bt2_qEq_trans c1 (bt2_qEq_trans c2 c3)
  have hEpos : qLt qZero E := by
    show qLt qZero (qMul (qOfInt (8 : Int)) (qMul M δ₂))
    exact bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
      (bt2_qLt_zero_mul hM0 hδ₂0)
  have hEE0 : qLe qZero (qAdd E E) := bt2m_v_qLe_add2 (bt2m_qLe_of_lt hEpos)
    (bt2m_qLe_of_lt hEpos)
  have hqLeeK : qLe eL K := by
    show qLe eL (qAdd eL (qAdd E E))
    exact bt2m_qLe_self_add (a := eL) (d := qAdd E E) hEE0
  have hEposL : qLt qZero eL := by
    show qLt qZero (qMul (qOfInt (8 : Int)) (qMul M₂ (qAdd δ₂ δ₂)))
    exact bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
      (bt2_qLt_zero_mul hM₂0 (bt2_qAdd_lt_add hδ₂0 hδ₂0))
  have hqEqEK : qLe (qAdd E E) K := by
    have t1 : qLe (qAdd E E) (qAdd (qAdd E E) eL) := by
      exact bt2m_qLe_self_add (a := qAdd E E) (d := eL) (bt2m_qLe_of_lt hEposL)
    have t2 : qEq (qAdd (qAdd E E) eL) (qAdd eL (qAdd E E)) := by
      exact bt2_qAdd_comm (qAdd E E) eL
    show qLe (qAdd E E) (qAdd eL (qAdd E E))
    exact bt2_qLe_trans t1 (bt2m_qLe_of_qEq t2)
  have heLW : qLe eL W := by
    have u1 : qEq (qMul M₂ (qAdd δ₂ δ₂)) (qMul M₂ δ) := by
      have v1 : qEq (qMul M₂ (qAdd δ₂ δ₂)) (qMul (qAdd δ₂ δ₂) M₂) := by
        exact bt2_qMul_comm M₂ (qAdd δ₂ δ₂)
      have v2 : qEq (qMul (qAdd δ₂ δ₂) M₂) (qMul δ M₂) := by
        exact qEq_congr_mul hδ₂₂δ (bt2_qEq_refl M₂)
      have v3 : qEq (qMul δ M₂) (qMul M₂ δ) := bt2_qMul_comm δ M₂
      exact bt2_qEq_trans v1 (bt2_qEq_trans v2 v3)
    have u2 : qEq eL (qMul (qOfInt (8 : Int)) (qMul M₂ δ)) := by
      exact qEq_congr_mul (bt2_qEq_refl _) u1
    have u3 : qLe (qMul M₂ δ) (qMul (qMul (qOfInt (3 : Int)) B) δ) := by
      exact bt2m_qLe_mul_right hM₂3B (bt2m_qLe_of_lt hδ0)
    have u4 : qLe (qMul (qOfInt (8 : Int)) (qMul M₂ δ))
        (qMul (qOfInt (8 : Int)) (qMul (qMul (qOfInt (3 : Int)) B) δ)) := by
      exact bt2m_qLe_mul_left u3 (by decide : qLe qZero (qOfInt (8 : Int)))
    have u5 : qEq (qMul (qOfInt (8 : Int)) (qMul (qMul (qOfInt (3 : Int)) B) δ))
        (qMul (qOfInt (24 : Int)) (qMul B δ)) := by
      have w1 : qEq (qMul (qOfInt (8 : Int)) (qMul (qMul (qOfInt (3 : Int)) B) δ))
          (qMul (qMul (qOfInt (8 : Int)) (qMul (qOfInt (3 : Int)) B)) δ) := by
        exact bt2n_qEq_symm _ _
          (bt2_qMul_assoc (qOfInt (8 : Int)) (qMul (qOfInt (3 : Int)) B) δ)
      have w2 : qEq (qMul (qMul (qOfInt (8 : Int)) (qMul (qOfInt (3 : Int)) B)) δ)
          (qMul (qMul (qOfInt (24 : Int)) B) δ) := by
        have a1 : qEq (qMul (qOfInt (8 : Int)) (qMul (qOfInt (3 : Int)) B))
            (qMul (qMul (qOfInt (8 : Int)) (qOfInt (3 : Int))) B) := by
          exact bt2_qEq_symm (bt2_qMul_assoc (qOfInt (8 : Int)) (qOfInt (3 : Int)) B)
        have a2 : qEq (qMul (qMul (qOfInt (8 : Int)) (qOfInt (3 : Int))) B)
            (qMul (qOfInt (24 : Int)) B) := by
          exact qEq_congr_mul (by decide : qEq (qMul (qOfInt (8 : Int))
            (qOfInt (3 : Int))) (qOfInt (24 : Int))) (bt2_qEq_refl B)
        exact qEq_congr_mul (bt2_qEq_trans a1 a2) (bt2_qEq_refl δ)
      have w3 : qEq (qMul (qMul (qOfInt (24 : Int)) B) δ)
          (qMul (qOfInt (24 : Int)) (qMul B δ)) := bt2_qMul_assoc (qOfInt (24 : Int)) B δ
      exact bt2_qEq_trans w1 (bt2_qEq_trans w2 w3)
    have u6 : qLe (qMul (qOfInt (24 : Int)) (qMul B δ)) W := by
      show qLe (qMul (qOfInt (24 : Int)) (qMul B δ))
        (qMul (qOfInt (32 : Int)) (qMul B δ))
      exact bt2m_qLe_mul_right (by decide : qLe (qOfInt (24 : Int)) (qOfInt (32 : Int)))
        (bt2m_qLe_of_lt (bt2_qLt_zero_mul hB0 hδ0))
    show qLe eL W
    exact bt2_qLe_trans (bt2m_qLe_of_qEq u2)
      (bt2_qLe_trans u4 (bt2_qLe_trans (bt2m_qLe_of_qEq u5) u6))
  have hEEW : qLe (qAdd E E) W := by
    have v1 : qEq (qAdd E E) (qMul (qOfInt (2 : Int)) (qMul (qOfInt (8 : Int)) (qMul M δ₂))) := by
      exact bt2n_add_self (qMul (qOfInt (8 : Int)) (qMul M δ₂))
    have v3 : qEq (qMul (qOfInt (2 : Int)) (qMul (qOfInt (8 : Int)) (qMul M δ₂)))
        (qMul (qMul (qOfInt (2 : Int)) (qOfInt (8 : Int))) (qMul M δ₂)) := by
      exact bt2n_qEq_symm _ _
        (bt2_qMul_assoc (qOfInt (2 : Int)) (qOfInt (8 : Int)) (qMul M δ₂))
    have v4 : qEq (qMul (qMul (qOfInt (2 : Int)) (qOfInt (8 : Int))) (qMul M δ₂))
        (qMul (qOfInt (16 : Int)) (qMul M δ₂)) := by
      exact qEq_congr_mul (by decide : qEq (qMul (qOfInt (2 : Int)) (qOfInt (8 : Int)))
        (qOfInt (16 : Int))) (bt2_qEq_refl _)
    have v5 : qLe (qMul M δ₂) (qMul M δ) := by
      exact bt2m_qLe_mul_left (bt2m_qLe_of_lt hδ₂δ) (bt2m_qLe_of_lt hM0)
    have v6 : qLe (qMul (qOfInt (16 : Int)) (qMul M δ₂))
        (qMul (qOfInt (16 : Int)) (qMul M δ)) := by
      exact bt2m_qLe_mul_left v5 (by decide : qLe qZero (qOfInt (16 : Int)))
    have v7 : qLe (qMul M δ) (qMul B δ) := bt2m_qLe_mul_right hMB (bt2m_qLe_of_lt hδ0)
    have v8 : qLe (qMul (qOfInt (16 : Int)) (qMul M δ))
        (qMul (qOfInt (16 : Int)) (qMul B δ)) := by
      exact bt2m_qLe_mul_left v7 (by decide : qLe qZero (qOfInt (16 : Int)))
    have v9 : qLe (qMul (qOfInt (16 : Int)) (qMul B δ)) W := by
      show qLe (qMul (qOfInt (16 : Int)) (qMul B δ))
        (qMul (qOfInt (32 : Int)) (qMul B δ))
      exact bt2m_qLe_mul_right (by decide : qLe (qOfInt (16 : Int)) (qOfInt (32 : Int)))
        (bt2m_qLe_of_lt (bt2_qLt_zero_mul hB0 hδ0))
    show qLe (qAdd E E) W
    exact bt2_qLe_trans (bt2m_qLe_of_qEq v1)
      (bt2_qLe_trans (bt2m_qLe_of_qEq v3)
        (bt2_qLe_trans (bt2m_qLe_of_qEq v4)
          (bt2_qLe_trans v6 (bt2_qLe_trans v8 v9))))
  have hLU : qLt (qSub U L) eps := by
    have t1 : qEq (qSub U L) (qAdd K K) := ctk_qSub_add_sub (C := C) (K := K)
    have t2 : qLe K (qMul (qOfInt (64 : Int)) (qMul B δ)) := by
      have k1 : qLe eL (qMul (qOfInt (32 : Int)) (qMul B δ)) := heLW
      have k2 : qLe (qAdd E E) (qMul (qOfInt (32 : Int)) (qMul B δ)) := hEEW
      have k3 : qLe (qAdd eL (qAdd E E))
          (qAdd (qMul (qOfInt (32 : Int)) (qMul B δ))
            (qMul (qOfInt (32 : Int)) (qMul B δ))) := bt2m_v_qLe_add2 k1 k2
      have k4 : qEq (qAdd (qMul (qOfInt (32 : Int)) (qMul B δ))
          (qMul (qOfInt (32 : Int)) (qMul B δ)))
          (qMul (qOfInt (64 : Int)) (qMul B δ)) := by
        exact ctk_qAdd_qMul_qMul (n := (32 : Int)) (y := qMul B δ)
      show qLe K (qMul (qOfInt (64 : Int)) (qMul B δ))
      exact bt2_qLe_trans k3 (bt2m_qLe_of_qEq k4)
    have t3 : qLe (qAdd K K) (qMul (qOfInt (128 : Int)) (qMul B δ)) := by
      have t3a : qLe (qAdd K K) (qAdd (qMul (qOfInt (64 : Int)) (qMul B δ))
          (qMul (qOfInt (64 : Int)) (qMul B δ))) := bt2m_v_qLe_add2 t2 t2
      have t3b : qEq (qAdd (qMul (qOfInt (64 : Int)) (qMul B δ))
          (qMul (qOfInt (64 : Int)) (qMul B δ)))
          (qMul (qOfInt (128 : Int)) (qMul B δ)) := by
        exact ctk_qAdd_qMul_qMul (n := (64 : Int)) (y := qMul B δ)
      show qLe (qAdd K K) (qMul (qOfInt (128 : Int)) (qMul B δ))
      exact bt2_qLe_trans t3a (bt2m_qLe_of_qEq t3b)
    have t4 : qEq (qMul (qOfInt (128 : Int)) (qMul B δ)) (qMul C1 δ) := by
      show qEq (qMul (qOfInt (128 : Int)) (qMul B δ))
        (qMul (qMul (qOfInt (128 : Int)) B) δ)
      exact bt2_qEq_symm (bt2_qMul_assoc (qOfInt (128 : Int)) B δ)
    have t5 : qLe (qSub U L) (qMul C1 δ) := by
      exact bt2_qLe_trans (bt2m_qLe_of_qEq t1)
        (bt2_qLe_trans t3 (bt2m_qLe_of_qEq t4))
    exact bt2m_qLt_of_le_lt t5 hCδ
  have hc1 : cLe (ofRat L) (cMul (cAdd X Y) Z) := by
    have s1 : qLe (qSub C K) (qSub C eL) := by
      show qLe (qAdd C (qNeg K)) (qAdd C (qNeg eL))
      exact bt2m_qLe_add_left (bt2_qLe_neg hqLeeK)
    have s2 : qLe (qSub C eL) (qSub (qMul (qAdd x y) z) eL) := by
      have t : qEq (qAdd C (qNeg eL)) (qAdd (qMul (qAdd x y) z) (qNeg eL)) := by
        exact bt2_qAdd_congr_left (bt2n_qEq_symm _ _ hCent)
      show qLe (qAdd C (qNeg eL)) (qAdd (qMul (qAdd x y) z) (qNeg eL))
      exact bt2m_qLe_of_qEq t
    show cLe (ofRat L) (cMul (cAdd X Y) Z)
    exact btl2_cLe_trans (btl2_ofRat_le (bt2_qLe_trans s1 s2)) hLprod.1
  have hc2 : cLe (cMul (cAdd X Y) Z) (ofRat U) := by
    have s1 : qLe (qAdd (qMul (qAdd x y) z) eL) (qAdd C eL) := by
      have t : qEq (qAdd (qMul (qAdd x y) z) eL) (qAdd C eL) := bt2_qAdd_congr_left hCent
      show qLe (qAdd (qMul (qAdd x y) z) eL) (qAdd C eL)
      exact bt2m_qLe_of_qEq t
    have s2 : qLe (qAdd C eL) (qAdd C K) := bt2m_qLe_add_left hqLeeK
    show cLe (cMul (cAdd X Y) Z) (ofRat U)
    exact btl2_cLe_trans hLprod.2 (btl2_ofRat_le (bt2_qLe_trans s1 s2))
  have hc3 : cLe (ofRat L) (cAdd (cMul X Z) (cMul Y Z)) := by
    have s1 : qEq (qAdd (qSub (qMul x z) E) (qSub (qMul y z) E))
        (qSub C (qAdd E E)) := by
      have t1 : qEq (qAdd (qSub (qMul x z) E) (qSub (qMul y z) E))
          (qSub (qAdd (qMul x z) (qMul y z)) (qAdd E E)) := by
        exact ctk_qSub_add_qSub (a := qMul x z) (b := qMul y z) (e := E)
      show qEq (qAdd (qSub (qMul x z) E) (qSub (qMul y z) E)) (qSub C (qAdd E E))
      exact t1
    have s2 : qLe (qSub C K) (qSub C (qAdd E E)) := by
      show qLe (qAdd C (qNeg K)) (qAdd C (qNeg (qAdd E E)))
      exact bt2m_qLe_add_left (bt2_qLe_neg hqEqEK)
    show cLe (ofRat L) (cAdd (cMul X Z) (cMul Y Z))
    exact btl2_cLe_trans (btl2_ofRat_le
      (bt2_qLe_trans s2 (bt2m_qLe_of_qEq (bt2n_qEq_symm _ _ s1)))) hRsum.1
  have hc4 : cLe (cAdd (cMul X Z) (cMul Y Z)) (ofRat U) := by
    have s1 : qEq (qAdd (qAdd (qMul x z) E) (qAdd (qMul y z) E))
        (qAdd C (qAdd E E)) := by
      have t1 : qEq (qAdd (qAdd (qMul x z) E) (qAdd (qMul y z) E))
          (qAdd (qAdd (qMul x z) (qMul y z)) (qAdd E E)) := by
        exact ctk_qAdd_add_qAdd (a := qMul x z) (b := qMul y z) (e := E)
      show qEq (qAdd (qAdd (qMul x z) E) (qAdd (qMul y z) E)) (qAdd C (qAdd E E))
      exact t1
    have s2 : qLe (qAdd C (qAdd E E)) (qAdd C K) := bt2m_qLe_add_left hqEqEK
    show cLe (cAdd (cMul X Z) (cMul Y Z)) (ofRat U)
    exact btl2_cLe_trans hRu (btl2_ofRat_le (bt2_qLe_trans (bt2m_qLe_of_qEq s1) s2))
  exact ⟨L, U, hLU, hc1, hc2, hc3, hc4⟩

/-- **Scalar distributivity:** `p · (X + Y) = p·X + p·Y` for located cuts, from right
distributivity and commutativity. -/
theorem ctk_cMul_ofRat_cAdd (p : RatV3) {X Y : Cut} (hX : IsReal X) (hY : IsReal Y) :
    cEq (cMul (ofRat p) (cAdd X Y))
      (cAdd (cMul (ofRat p) X) (cMul (ofRat p) Y)) := by
  have h1 : cEq (cMul (cAdd X Y) (ofRat p))
      (cAdd (cMul X (ofRat p)) (cMul Y (ofRat p))) := by
    exact ctk_cMul_cAdd_right_distrib X Y (ofRat p) hX hY (isReal_ofRat p)
  have h2 : cEq (cMul (ofRat p) (cAdd X Y)) (cMul (cAdd X Y) (ofRat p)) := by
    exact T_BT_2_2_cMul_comm (ofRat p) (cAdd X Y)
  have h3 : cEq (cAdd (cMul X (ofRat p)) (cMul Y (ofRat p)))
      (cAdd (cMul (ofRat p) X) (cMul (ofRat p) Y)) := by
    exact bt2n_cAdd_congr _ _ _ _ (T_BT_2_2_cMul_comm X (ofRat p))
      (T_BT_2_2_cMul_comm Y (ofRat p))
  exact bt2n_cEq_trans _ _ _ h2 (bt2n_cEq_trans _ _ _ h1 h3)

/-- **pi/6 + pi/3 = pi/2** at the cut level: the two third-products merge through
scalar distributivity, and one third + one third + one third = one. -/
theorem piSixth_add_piThird : cEq (cAdd piSixth piThird) piHalfCut := by
  have hH : IsReal piHalfCut := btl12_piHalf_isReal
  show cEq (cAdd (cMul (ofRat qThird) piHalfCut)
      (cMul (ofRat qThird) (cAdd piHalfCut piHalfCut))) piHalfCut
  have hA : cEq (cMul (ofRat qThird) (cAdd piHalfCut piHalfCut))
      (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut)) := by
    exact ctk_cMul_ofRat_cAdd qThird hH hH
  have hB : cEq (cAdd (cMul (ofRat qThird) piHalfCut)
      (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut)))
      (cAdd (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut))
        (cMul (ofRat qThird) piHalfCut)) := by
    exact T_BT_2_2_cAdd_comm (cMul (ofRat qThird) piHalfCut)
      (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut))
  have hC : cEq (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut))
      (cMul (ofRat (qAdd qThird qThird)) piHalfCut) := by
    have t : cEq (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
        (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut)) := by
      have h1 : cEq (ofRat (qAdd qThird qThird))
          (cAdd (ofRat qThird) (ofRat qThird)) := T_BT_2_2_ofRat_add qThird qThird
      have h2 : cEq (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
          (cMul (cAdd (ofRat qThird) (ofRat qThird)) piHalfCut) := by
        exact bt2n_cMul_congr _ _ _ _ h1 (bt2_cEq_refl _)
      have h3 : cEq (cMul (cAdd (ofRat qThird) (ofRat qThird)) piHalfCut)
          (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut)) := by
        exact ctk_cMul_cAdd_right_distrib (ofRat qThird) (ofRat qThird) piHalfCut
          (isReal_ofRat qThird) (isReal_ofRat qThird) hH
      exact bt2n_cEq_trans _ _ _ h2 h3
    exact bt2n_cEq_symm _ _ t
  have hD : cEq (cAdd (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
      (cMul (ofRat qThird) piHalfCut))
      (cMul (ofRat (qAdd (qAdd qThird qThird) qThird)) piHalfCut) := by
    have t : cEq (cMul (ofRat (qAdd (qAdd qThird qThird) qThird)) piHalfCut)
        (cAdd (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
          (cMul (ofRat qThird) piHalfCut)) := by
      have h1 : cEq (ofRat (qAdd (qAdd qThird qThird) qThird))
          (cAdd (ofRat (qAdd qThird qThird)) (ofRat qThird)) := by
        exact T_BT_2_2_ofRat_add (qAdd qThird qThird) qThird
      have h2 : cEq (cMul (ofRat (qAdd (qAdd qThird qThird) qThird)) piHalfCut)
          (cMul (cAdd (ofRat (qAdd qThird qThird)) (ofRat qThird)) piHalfCut) := by
        exact bt2n_cMul_congr _ _ _ _ h1 (bt2_cEq_refl _)
      have h3 : cEq (cMul (cAdd (ofRat (qAdd qThird qThird)) (ofRat qThird)) piHalfCut)
          (cAdd (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
            (cMul (ofRat qThird) piHalfCut)) := by
        exact ctk_cMul_cAdd_right_distrib (ofRat (qAdd qThird qThird)) (ofRat qThird)
          piHalfCut (isReal_ofRat (qAdd qThird qThird)) (isReal_ofRat qThird) hH
      exact bt2n_cEq_trans _ _ _ h2 h3
    exact bt2n_cEq_symm _ _ t
  have hE : qEq (qAdd (qAdd qThird qThird) qThird) qOne := by decide
  have hF : cEq (cMul (ofRat (qAdd (qAdd qThird qThird) qThird)) piHalfCut)
      (cMul (ofRat qOne) piHalfCut) := by
    exact bt2n_cMul_congr _ _ _ _ (bt2m_ofRat_congr hE) (bt2_cEq_refl _)
  have hG : cEq (cMul (ofRat qOne) piHalfCut) (cMul one piHalfCut) := by
    exact bt2n_cMul_congr _ _ _ _ T_BT_2_2_ofRat_one (bt2_cEq_refl _)
  have hH2 : cEq (cMul one piHalfCut) piHalfCut := by
    exact bt2n_cEq_trans _ _ _ (T_BT_2_2_cMul_comm one piHalfCut)
      (T_BT_2_2_cMul_one piHalfCut hH)
  have st1 : cEq (cAdd (cMul (ofRat qThird) piHalfCut)
      (cMul (ofRat qThird) (cAdd piHalfCut piHalfCut)))
      (cAdd (cMul (ofRat qThird) piHalfCut)
        (cAdd (cMul (ofRat qThird) piHalfCut) (cMul (ofRat qThird) piHalfCut))) := by
    exact bt2n_cAdd_congr _ _ _ _ (bt2_cEq_refl _) hA
  have st3 : cEq (cAdd (cAdd (cMul (ofRat qThird) piHalfCut)
        (cMul (ofRat qThird) piHalfCut)) (cMul (ofRat qThird) piHalfCut))
      (cAdd (cMul (ofRat (qAdd qThird qThird)) piHalfCut)
        (cMul (ofRat qThird) piHalfCut)) := by
    exact bt2n_cAdd_congr _ _ _ _ hC (bt2_cEq_refl _)
  exact bt2n_cEq_trans _ _ _ st1
    (bt2n_cEq_trans _ _ _ hB
      (bt2n_cEq_trans _ _ _ st3
        (bt2n_cEq_trans _ _ _ hD
          (bt2n_cEq_trans _ _ _ hF (bt2n_cEq_trans _ _ _ hG hH2)))))

/-- **The complement identity.**  If theta and phi lie in the open window of radius two
and theta + phi = pi/2, then sinCut theta = cosCut phi.  Pure cut-ring algebra on the
four standard identities: the cosine addition at (theta, phi) transported by the
congruence and `cosCut_piHalf_eq_zero` gives cos θ cos φ = sin θ sin φ; the sine
addition with `sinCut_piHalf_eq_one` gives cos θ sin φ + sin θ cos φ = 1; and the two
win-4 unit circles.  Then, writing A = cos θ, B = sin θ, C = cos φ, D = sin φ:
C = (A² + B²)·C = A·(A·C) + B·(B·C) = A·(B·D) + B·(B·C) = B·(A·D) + B·(B·C)
= B·(A·D + B·C) = B·1 = B, where the two expansions are right distributivity for
located cuts (`ctk_cMul_cAdd_right_distrib`) and reassociation. -/
theorem sinCut_eq_cosCut_complement (theta phi : Cut)
    (hT : InWindow (bt3Ratio 2 1 (by decide)) theta)
    (hP : InWindow (bt3Ratio 2 1 (by decide)) phi)
    (hadd : cEq (cAdd theta phi) piHalfCut) :
    cEq (sinCut theta) (cosCut phi) := by
  have hT4 : InWindow (bt3Ratio 4 1 (by decide)) theta := ctk_win2_to_win4 hT
  have hP4 : InWindow (bt3Ratio 4 1 (by decide)) phi := ctk_win2_to_win4 hP
  have hAc : IsReal (cosCut theta) := btl9_cosCut_isReal theta hT4
  have hBs : IsReal (sinCut theta) := by
    exact btl9_sinCut_isReal theta hT4 btl8_lip_sin btl8_sin_lip_up
  have hCc : IsReal (cosCut phi) := btl9_cosCut_isReal phi hP4
  have hDs : IsReal (sinCut phi) := by
    exact btl9_sinCut_isReal phi hP4 btl8_lip_sin btl8_sin_lip_up
  have hE1 : cEq (cMul (cosCut theta) (cosCut phi))
      (cMul (sinCut theta) (sinCut phi)) := by
    have h1 : cEq (cosCut (cAdd theta phi))
        (cSub (cMul (cosCut theta) (cosCut phi))
          (cMul (sinCut theta) (sinCut phi))) := cosCut_add theta phi hT hP
    have h2 : cEq (cosCut (cAdd theta phi)) (cosCut piHalfCut) := cosCut_congr hadd
    have h3 : cEq zero (cSub (cMul (cosCut theta) (cosCut phi))
        (cMul (sinCut theta) (sinCut phi))) := by
      exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ cosCut_piHalf_eq_zero)
        (bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ h2) h1)
    exact ctk_cEq_of_cSub_zero (cMul_isReal hAc hCc) (cMul_isReal hBs hDs)
      (bt2n_cEq_symm _ _ h3)
  have hE2 : cEq (cAdd (cMul (cosCut theta) (sinCut phi))
      (cMul (sinCut theta) (cosCut phi))) (ofRat qOne) := by
    have h1 : cEq (sinCut (cAdd theta phi))
        (cAdd (cMul (cosCut theta) (sinCut phi))
          (cMul (sinCut theta) (cosCut phi))) := sinCut_add theta phi hT hP
    have h2 : cEq (sinCut (cAdd theta phi)) (sinCut piHalfCut) := sinCut_congr hadd
    have h3 : cEq (sinCut piHalfCut) (ofRat qOne) := sinCut_piHalf_eq_one
    exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ h1)
      (bt2n_cEq_trans _ _ _ h2 h3)
  have hE3 : cEq (cAdd (cMul (cosCut theta) (cosCut theta))
      (cMul (sinCut theta) (sinCut theta))) (ofRat qOne) := by
    exact cosCut_sq_add_sinCut_sq theta hT4
  have hL1 : cEq (cMul (cAdd (cMul (cosCut theta) (cosCut theta))
        (cMul (sinCut theta) (sinCut theta))) (cosCut phi))
      (cMul (ofRat qOne) (cosCut phi)) := by
    exact bt2n_cMul_congr _ _ _ _ hE3 (bt2_cEq_refl _)
  have hL2 : cEq (cMul (ofRat qOne) (cosCut phi)) (cosCut phi) := by
    exact bt2n_cEq_trans _ _ _
      (bt2n_cMul_congr _ _ _ _ T_BT_2_2_ofRat_one (bt2_cEq_refl _))
      (bt2n_cEq_trans _ _ _ (T_BT_2_2_cMul_comm one (cosCut phi))
        (T_BT_2_2_cMul_one (cosCut phi) hCc))
  have hLC : cEq (cMul (cAdd (cMul (cosCut theta) (cosCut theta))
        (cMul (sinCut theta) (sinCut theta))) (cosCut phi)) (cosCut phi) := by
    exact bt2n_cEq_trans _ _ _ hL1 hL2
  have hR1 : cEq (cMul (cAdd (cMul (cosCut theta) (cosCut theta))
        (cMul (sinCut theta) (sinCut theta))) (cosCut phi))
      (cAdd (cMul (cMul (cosCut theta) (cosCut theta)) (cosCut phi))
        (cMul (cMul (sinCut theta) (sinCut theta)) (cosCut phi))) := by
    exact ctk_cMul_cAdd_right_distrib (cMul (cosCut theta) (cosCut theta))
      (cMul (sinCut theta) (sinCut theta)) (cosCut phi)
      (cMul_isReal hAc hAc) (cMul_isReal hBs hBs) hCc
  have hS1 : cEq (cMul (cMul (cosCut theta) (cosCut theta)) (cosCut phi))
      (cMul (cosCut theta) (cMul (cosCut theta) (cosCut phi))) := by
    exact T_BT_2_2_cMul_assoc (cosCut theta) (cosCut theta) (cosCut phi) hAc hAc hCc
  have hS2 : cEq (cMul (cosCut theta) (cMul (cosCut theta) (cosCut phi)))
      (cMul (cosCut theta) (cMul (sinCut theta) (sinCut phi))) := by
    exact bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) hE1
  have hS3 : cEq (cMul (cosCut theta) (cMul (sinCut theta) (sinCut phi)))
      (cMul (cMul (cosCut theta) (sinCut theta)) (sinCut phi)) := by
    exact bt2n_cEq_symm _ _
      (T_BT_2_2_cMul_assoc (cosCut theta) (sinCut theta) (sinCut phi) hAc hBs hDs)
  have hS4 : cEq (cMul (cMul (cosCut theta) (sinCut theta)) (sinCut phi))
      (cMul (cMul (sinCut theta) (cosCut theta)) (sinCut phi)) := by
    exact bt2n_cMul_congr _ _ _ _
      (T_BT_2_2_cMul_comm (cosCut theta) (sinCut theta)) (bt2_cEq_refl _)
  have hS5 : cEq (cMul (cMul (sinCut theta) (cosCut theta)) (sinCut phi))
      (cMul (sinCut theta) (cMul (cosCut theta) (sinCut phi))) := by
    exact T_BT_2_2_cMul_assoc (sinCut theta) (cosCut theta) (sinCut phi) hBs hAc hDs
  have hSum1 : cEq (cMul (cMul (cosCut theta) (cosCut theta)) (cosCut phi))
      (cMul (sinCut theta) (cMul (cosCut theta) (sinCut phi))) := by
    exact bt2n_cEq_trans _ _ _ hS1
      (bt2n_cEq_trans _ _ _ hS2
        (bt2n_cEq_trans _ _ _ hS3 (bt2n_cEq_trans _ _ _ hS4 hS5)))
  have hSum2 : cEq (cMul (cMul (sinCut theta) (sinCut theta)) (cosCut phi))
      (cMul (sinCut theta) (cMul (sinCut theta) (cosCut phi))) := by
    exact T_BT_2_2_cMul_assoc (sinCut theta) (sinCut theta) (cosCut phi) hBs hBs hCc
  have hMerge : cEq (cAdd (cMul (sinCut theta) (cMul (cosCut theta) (sinCut phi)))
      (cMul (sinCut theta) (cMul (sinCut theta) (cosCut phi))))
      (cMul (sinCut theta)
        (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi)))) := by
    have hL : cEq (cMul (sinCut theta)
        (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi))))
        (cMul (cAdd (cMul (cosCut theta) (sinCut phi))
          (cMul (sinCut theta) (cosCut phi))) (sinCut theta)) := by
      exact T_BT_2_2_cMul_comm (sinCut theta)
        (cAdd (cMul (cosCut theta) (sinCut phi))
          (cMul (sinCut theta) (cosCut phi)))
    have hR : cEq (cMul (cAdd (cMul (cosCut theta) (sinCut phi))
          (cMul (sinCut theta) (cosCut phi))) (sinCut theta))
        (cAdd (cMul (cMul (cosCut theta) (sinCut phi)) (sinCut theta))
          (cMul (cMul (sinCut theta) (cosCut phi)) (sinCut theta))) := by
      exact ctk_cMul_cAdd_right_distrib (cMul (cosCut theta) (sinCut phi))
        (cMul (sinCut theta) (cosCut phi)) (sinCut theta)
        (cMul_isReal hAc hDs) (cMul_isReal hBs hCc) hBs
    have hRp : cEq (cAdd (cMul (cMul (cosCut theta) (sinCut phi)) (sinCut theta))
          (cMul (cMul (sinCut theta) (cosCut phi)) (sinCut theta)))
        (cAdd (cMul (sinCut theta) (cMul (cosCut theta) (sinCut phi)))
          (cMul (sinCut theta) (cMul (sinCut theta) (cosCut phi)))) := by
      exact bt2n_cAdd_congr _ _ _ _
        (T_BT_2_2_cMul_comm (cMul (cosCut theta) (sinCut phi)) (sinCut theta))
        (T_BT_2_2_cMul_comm (cMul (sinCut theta) (cosCut phi)) (sinCut theta))
    exact bt2n_cEq_symm _ _ (bt2n_cEq_trans _ _ _ hL (bt2n_cEq_trans _ _ _ hR hRp))
  have hE2c : cEq (cMul (sinCut theta)
        (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi))))
      (cMul (sinCut theta) (ofRat qOne)) := by
    exact bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) hE2
  have hE2d : cEq (cMul (sinCut theta) (ofRat qOne)) (sinCut theta) := by
    exact bt2n_cEq_trans _ _ _
      (bt2n_cMul_congr (sinCut theta) (sinCut theta) (ofRat qOne) one
        (bt2_cEq_refl _) T_BT_2_2_ofRat_one)
      (T_BT_2_2_cMul_one (sinCut theta) hBs)
  have hBig : cEq (cosCut phi) (sinCut theta) := by
    have t1 : cEq (cosCut phi)
        (cMul (cAdd (cMul (cosCut theta) (cosCut theta))
          (cMul (sinCut theta) (sinCut theta))) (cosCut phi)) := by
      exact bt2n_cEq_symm _ _ hLC
    have t3 : cEq (cAdd (cMul (cMul (cosCut theta) (cosCut theta)) (cosCut phi))
          (cMul (cMul (sinCut theta) (sinCut theta)) (cosCut phi)))
        (cAdd (cMul (sinCut theta) (cMul (cosCut theta) (sinCut phi)))
          (cMul (sinCut theta) (cMul (sinCut theta) (cosCut phi)))) := by
      exact bt2n_cAdd_congr _ _ _ _ hSum1 hSum2
    exact bt2n_cEq_trans _ _ _ t1 (bt2n_cEq_trans _ _ _ hR1
      (bt2n_cEq_trans _ _ _ t3 (bt2n_cEq_trans _ _ _ hMerge
        (bt2n_cEq_trans _ _ _ hE2c hE2d))))
  exact bt2n_cEq_symm _ _ hBig

/-- **The sine cut lower bound for pi/6 - delta.**  Instantiating the complement
identity at theta = pi/6 - delta and phi = pi/3 + delta (their sum is the half turn,
the rational shifts cancelling), the complement becomes cosCut (pi/3 + delta), and
`cosCut_between_of_rat_bounds` at phi brackets it below by cosRatCut (21/20 + delta),
whose third-order cosine sum `btsr_cos_low 1` is the rational lower endpoint. -/
theorem sinCut_piSixth_sub_lower {d : RatV3} (hd0 : qLe qZero d)
    (hdb : qLt (qAdd (bt3Ratio 21 20 (by decide)) d) qTwo) :
    cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d)))
      (sinCut (cSub piSixth (ofRat d))) := by
  have hphiReal : IsReal (cAdd piThird (ofRat d)) := by
    exact ⟨T_BT_2_2_cAdd_isCut piThird (ofRat d) piThird_isReal.1
      (T_BT_2_2_ofRat_isCut d),
      cAdd_located piThird (ofRat d) piThird_isReal (isReal_ofRat d)⟩
  have hphiWin : InWindow (bt3Ratio 2 1 (by decide)) (cAdd piThird (ofRat d)) := by
    refine ⟨hphiReal, ?_, ?_⟩
    · have t1 : qLt qZero (bt3Ratio 157 150 (by decide)) := by decide
      have t2 : qLe (bt3Ratio 157 150 (by decide))
          (qAdd (bt3Ratio 157 150 (by decide)) d) := by
        exact bt2m_qLe_self_add (a := bt3Ratio 157 150 (by decide)) (d := d) hd0
      have t3 : qLt qZero (qAdd (bt3Ratio 157 150 (by decide)) d) := by
        exact bt2n_qLt_of_qLt_of_qLe qZero (bt3Ratio 157 150 (by decide))
          (qAdd (bt3Ratio 157 150 (by decide)) d) t1 t2
      have t4 : qLt (qNeg (bt3Ratio 2 1 (by decide))) qZero := by decide
      have hlow : qLt (qNeg (bt3Ratio 2 1 (by decide)))
          (qAdd (bt3Ratio 157 150 (by decide)) d) := bt2_qLt_trans t4 t3
      have t5 : cLe (cAdd (ofRat (bt3Ratio 157 150 (by decide))) (ofRat d))
          (cAdd piThird (ofRat d)) := by
        exact bt2m_cAdd_mono piThird_lower_157_150 (fun q hq => hq)
      have t6 : cEq (ofRat (qAdd (bt3Ratio 157 150 (by decide)) d))
          (cAdd (ofRat (bt3Ratio 157 150 (by decide))) (ofRat d)) := by
        exact T_BT_2_2_ofRat_add (bt3Ratio 157 150 (by decide)) d
      exact ctk_cLt_ofRat_of_cLe hlow (bt2_cLe_of_cEq (bt2n_cEq_symm _ _ t6) t5)
    · have t1 : cLe (cAdd piThird (ofRat d))
        (cAdd (ofRat (bt3Ratio 21 20 (by decide))) (ofRat d)) := by
        exact bt2m_cAdd_mono piThird_upper_21_20 (fun q hq => hq)
      have t2 : cEq (cAdd (ofRat (bt3Ratio 21 20 (by decide))) (ofRat d))
          (ofRat (qAdd (bt3Ratio 21 20 (by decide)) d)) := by
        exact bt2n_cEq_symm _ _ (T_BT_2_2_ofRat_add (bt3Ratio 21 20 (by decide)) d)
      exact cLt_of_cLe_lt hdb
        (btl2_cLe_trans t1 (bt2m_cLe_of_cEq t2))
  have hthetaWin : InWindow (bt3Ratio 2 1 (by decide)) (cSub piSixth (ofRat d)) := by
    refine ⟨piSixth_sub_delta_isReal d, ?_, ?_⟩
    · have hdlt : qLt d (bt3Ratio 19 20 (by decide)) := by
        have h1 : qLt (qAdd d (bt3Ratio 21 20 (by decide))) qTwo := by
          exact (bt2_qLt_congr_left (bt2_qAdd_comm (bt3Ratio 21 20 (by decide)) d)).mp hdb
        have h2 : qEq (qSub qTwo (bt3Ratio 21 20 (by decide)))
            (bt3Ratio 19 20 (by decide)) := by decide
        exact (bt2_qLt_congr_right h2).mp ((bt2_qLt_sub_right_iff).mpr h1)
      have h1 : qLt (qSub (bt3Ratio 157 300 (by decide)) (bt3Ratio 19 20 (by decide)))
          (qSub (bt3Ratio 157 300 (by decide)) d) := by
        have hneg : qLt (qNeg (bt3Ratio 19 20 (by decide))) (qNeg d) := by
          exact bt2_qNeg_lt_neg hdlt
        have t : qLt (qAdd (bt3Ratio 157 300 (by decide))
            (qNeg (bt3Ratio 19 20 (by decide))))
            (qAdd (bt3Ratio 157 300 (by decide)) (qNeg d)) := bt2_qLt_add_left hneg
        have e1 : qEq (qSub (bt3Ratio 157 300 (by decide)) (bt3Ratio 19 20 (by decide)))
            (qAdd (bt3Ratio 157 300 (by decide)) (qNeg (bt3Ratio 19 20 (by decide)))) := by
          exact bt2_qEq_refl _
        have e2 : qEq (qAdd (bt3Ratio 157 300 (by decide)) (qNeg d))
            (qSub (bt3Ratio 157 300 (by decide)) d) := bt2_qEq_refl _
        exact (bt2_qLt_congr_right e2).mp ((bt2_qLt_congr_left e1).mpr t)
      have h2 : qLt (qNeg (bt3Ratio 2 1 (by decide)))
          (qSub (bt3Ratio 157 300 (by decide)) (bt3Ratio 19 20 (by decide))) := by decide
      exact ctk_cLt_ofRat_of_cLe (bt2_qLt_trans h2 h1)
        (ofRat_le_cSub (Y := piSixth) (lo := bt3Ratio 157 300 (by decide)) (d := d)
          piSixth_lower_157_300)
    · have t1 : qLe (qSub (bt3Ratio 21 40 (by decide)) d)
        (bt3Ratio 21 40 (by decide)) := by
        have h1 : qLe (qNeg d) qZero := by
          have hn : qLe (qNeg d) (qNeg qZero) := bt2_qLe_neg hd0
          show qLe (qNeg d) qZero
          exact hn
        have t : qEq (qSub (bt3Ratio 21 40 (by decide)) d)
            (qAdd (bt3Ratio 21 40 (by decide)) (qNeg d)) := bt2_qEq_refl _
        have t2 : qLe (qAdd (bt3Ratio 21 40 (by decide)) (qNeg d))
            (qAdd (bt3Ratio 21 40 (by decide)) qZero) := bt2m_qLe_add_left h1
        have t3 : qEq (qAdd (bt3Ratio 21 40 (by decide)) qZero)
            (bt3Ratio 21 40 (by decide)) := by
          exact bt2_qAdd_zero (bt3Ratio 21 40 (by decide))
        show qLe (qSub (bt3Ratio 21 40 (by decide)) d) (bt3Ratio 21 40 (by decide))
        exact bt2_qLe_trans (bt2m_qLe_of_qEq t)
          (bt2_qLe_trans t2 (bt2m_qLe_of_qEq t3))
      exact cLt_of_cLe_lt (ctk_qLt_of_qLe_of_lt t1
        (by decide : qLt (bt3Ratio 21 40 (by decide)) qTwo))
        (cSub_ofRat_le (Y := piSixth) (hi := bt3Ratio 21 40 (by decide)) (d := d)
          piSixth_upper_21_40)
  have hsum : cEq (cAdd (cSub piSixth (ofRat d)) (cAdd piThird (ofRat d)))
      piHalfCut := by
    have nmxN : no_max (cNeg (ofRat d)) := by
      exact (T_BT_2_2_cNeg_isCut (ofRat d) (T_BT_2_2_ofRat_isCut d)).2.2.2.2
    have nmxP : no_max piSixth := piSixth_isReal.1.2.2.2.2
    have nmxT : no_max piThird := piThird_isReal.1.2.2.2.2
    have nmxD : no_max (ofRat d) := (T_BT_2_2_ofRat_isCut d).2.2.2.2
    have nmPN : no_max (cAdd piSixth (cNeg (ofRat d))) := by
      exact T_BT_2_2_cAdd_no_max piSixth (cNeg (ofRat d)) nmxP nmxN
    have nmPT : no_max (cAdd piSixth piThird) := by
      exact T_BT_2_2_cAdd_no_max piSixth piThird nmxP nmxT
    have st1 : cEq (cAdd (cAdd piSixth (cNeg (ofRat d))) (cAdd piThird (ofRat d)))
        (cAdd (cAdd (cAdd piSixth (cNeg (ofRat d))) piThird) (ofRat d)) := by
      exact bt2n_cEq_symm _ _
        (bt2n_cAdd_assoc (cAdd piSixth (cNeg (ofRat d))) piThird (ofRat d) nmxT nmPN)
    have st2 : cEq (cAdd (cAdd (cAdd piSixth (cNeg (ofRat d))) piThird) (ofRat d))
        (cAdd (cAdd piSixth (cAdd (cNeg (ofRat d)) piThird)) (ofRat d)) := by
      exact bt2n_cAdd_congr _ _ _ _
        (bt2n_cAdd_assoc piSixth (cNeg (ofRat d)) piThird nmxN nmxP)
        (bt2_cEq_refl _)
    have st3 : cEq (cAdd (cAdd piSixth (cAdd (cNeg (ofRat d)) piThird)) (ofRat d))
        (cAdd (cAdd piSixth (cAdd piThird (cNeg (ofRat d)))) (ofRat d)) := by
      exact bt2n_cAdd_congr _ _ _ _
        (bt2n_cAdd_congr _ _ _ _ (bt2_cEq_refl piSixth)
          (bt2n_cAdd_comm (cNeg (ofRat d)) piThird))
        (bt2_cEq_refl _)
    have st4 : cEq (cAdd (cAdd piSixth (cAdd piThird (cNeg (ofRat d)))) (ofRat d))
        (cAdd (cAdd (cAdd piSixth piThird) (cNeg (ofRat d))) (ofRat d)) := by
      exact bt2n_cAdd_congr _ _ _ _
        (bt2n_cEq_symm _ _
          (bt2n_cAdd_assoc piSixth piThird (cNeg (ofRat d)) nmxT nmxP))
        (bt2_cEq_refl _)
    have st5 : cEq (cAdd (cAdd (cAdd piSixth piThird) (cNeg (ofRat d))) (ofRat d))
        (cAdd (cAdd piSixth piThird) (cAdd (cNeg (ofRat d)) (ofRat d))) := by
      exact bt2n_cAdd_assoc (cAdd piSixth piThird) (cNeg (ofRat d)) (ofRat d)
        nmxN nmPT
    have st6 : cEq (cAdd (cNeg (ofRat d)) (ofRat d)) zero := by
      have t1 : cEq (cAdd (cNeg (ofRat d)) (ofRat d))
          (cAdd (ofRat d) (cNeg (ofRat d))) := bt2n_cAdd_comm (cNeg (ofRat d)) (ofRat d)
      exact bt2n_cEq_trans _ _ _ t1 (T_BT_2_2_cAdd_neg (ofRat d) (isReal_ofRat d))
    have st7 : cEq (cAdd (cAdd piSixth piThird) (cAdd (cNeg (ofRat d)) (ofRat d)))
        (cAdd (cAdd piSixth piThird) zero) := by
      exact bt2n_cAdd_congr _ _ _ _ (bt2_cEq_refl _) st6
    have st8 : cEq (cAdd (cAdd piSixth piThird) zero)
        (cAdd piSixth piThird) := by
      exact T_BT_2_2_cAdd_zero (cAdd piSixth piThird)
        (T_BT_2_2_cAdd_isCut piSixth piThird piSixth_isReal.1 piThird_isReal.1)
    exact bt2n_cEq_trans _ _ _ st1
      (bt2n_cEq_trans _ _ _ st2
        (bt2n_cEq_trans _ _ _ st3
          (bt2n_cEq_trans _ _ _ st4
            (bt2n_cEq_trans _ _ _ st5
              (bt2n_cEq_trans _ _ _ st7
                (bt2n_cEq_trans _ _ _ st8 piSixth_add_piThird))))))
  have hcomp : cEq (sinCut (cSub piSixth (ofRat d)))
      (cosCut (cAdd piThird (ofRat d))) := by
    exact sinCut_eq_cosCut_complement (cSub piSixth (ofRat d)) (cAdd piThird (ofRat d))
      hthetaWin hphiWin hsum
  have htr := cosCut_between_of_rat_bounds (cAdd piThird (ofRat d)) hphiReal
    (qAdd (bt3Ratio 157 150 (by decide)) d) (qAdd (bt3Ratio 21 20 (by decide)) d)
    (by
      have t1 : qLt qZero (bt3Ratio 157 150 (by decide)) := by decide
      have t2 : qLe (bt3Ratio 157 150 (by decide))
          (qAdd (bt3Ratio 157 150 (by decide)) d) := by
        exact bt2m_qLe_self_add (a := bt3Ratio 157 150 (by decide)) (d := d) hd0
      exact bt2n_qLt_of_qLt_of_qLe qZero (bt3Ratio 157 150 (by decide))
        (qAdd (bt3Ratio 157 150 (by decide)) d) t1 t2)
    (bt2m_qLe_of_lt hdb)
    (by
      have t5 : cLe (cAdd (ofRat (bt3Ratio 157 150 (by decide))) (ofRat d))
          (cAdd piThird (ofRat d)) := by
        exact bt2m_cAdd_mono piThird_lower_157_150 (fun q hq => hq)
      have t6 : cEq (ofRat (qAdd (bt3Ratio 157 150 (by decide)) d))
          (cAdd (ofRat (bt3Ratio 157 150 (by decide))) (ofRat d)) := by
        exact T_BT_2_2_ofRat_add (bt3Ratio 157 150 (by decide)) d
      exact bt2_cLe_of_cEq (bt2n_cEq_symm _ _ t6) t5)
    (by
      have t1 : cLe (cAdd piThird (ofRat d))
          (cAdd (ofRat (bt3Ratio 21 20 (by decide))) (ofRat d)) := by
        exact bt2m_cAdd_mono piThird_upper_21_20 (fun q hq => hq)
      have t2 : cEq (cAdd (ofRat (bt3Ratio 21 20 (by decide))) (ofRat d))
          (ofRat (qAdd (bt3Ratio 21 20 (by decide)) d)) := by
        exact bt2n_cEq_symm _ _ (T_BT_2_2_ofRat_add (bt3Ratio 21 20 (by decide)) d)
      exact btl2_cLe_trans t1 (bt2m_cLe_of_cEq t2))
  have hlow : cLe (ofRat (cosSum 3 (qAdd (bt3Ratio 21 20 (by decide)) d)))
      (cosRatCut (qAdd (bt3Ratio 21 20 (by decide)) d)) := by
    exact btsr_cos_low 1 (qAdd (bt3Ratio 21 20 (by decide)) d)
  have htr' : cLe (cosRatCut (qAdd (bt3Ratio 21 20 (by decide)) d))
      (sinCut (cSub piSixth (ofRat d))) := by
    exact bt2_cLe_of_cEq_right (bt2n_cEq_symm _ _ hcomp) htr.1
  exact btl2_cLe_trans hlow htr'
end CutTrigKit
