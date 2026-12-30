import Qubiticks.Era1.Strata3_Leptonic.LP0_Radar_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Proofs
import Qubiticks.Era1.Strata2_Bosonic.BO2_Carrier_Proofs

/-!
Era 1 • Strata 3 (Leptonic) — LP.0 — PROOFS.

All eight theorems of the leptonic radar draft: the information cap and region
masks, the two-leg radar resolvent and window economy, the unique causal
round-trip order, the exact four-point cyclotomic transform with Parseval
energy, the three read classes and the lepton spacetime polygon floor.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace LP0

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.QB2
open Qubiticks.BO0
open Qubiticks.BO1
open Qubiticks.BO2
open Qubiticks.RingKit

/-! ## Reflective ring expression builders -/

/-- A variable of the reflective ring language. -/
@[reducible] def rV (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i

/-- An integer constant of the reflective ring language. -/
@[reducible] def rC (k : Int) : RingKit.RExpr := RingKit.RExpr.const k

/-- Addition of the reflective ring language. -/
@[reducible] def rA (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b

/-- Subtraction of the reflective ring language. -/
@[reducible] def rS (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.sub a b

/-- Negation of the reflective ring language. -/
@[reducible] def rN (a : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.neg a

/-- Multiplication of the reflective ring language. -/
@[reducible] def rM (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

/-! ## Four-way case split on the four-point index -/

/-- A property checked at the four residues holds at every four-point index. -/
theorem lp0_fin4_all (P : Fin 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ t : Fin 4, P t := by
  intro t
  refine Fin.cases h0 (fun t1 => ?_) t
  refine Fin.cases h1 (fun t2 => ?_) t1
  refine Fin.cases h2 (fun t3 => ?_) t2
  exact Fin.cases h3 (fun t4 => Fin.elim0 t4) t3

/-! ## Rational share helpers -/

/-- A nonzero left factor of a unit product has nonzero numerator. -/
theorem lp0_num_ne_zero_of_mul_eq_one {a b : RatV3} (h : qEq (qMul a b) qOne) :
    a.num ≠ 0 := by
  intro h0
  have hnum : (qMul a b).num = 0 := by
    show a.num * b.num = 0
    rw [h0]
    exact Int.zero_mul b.num
  have hz : qEq (qMul a b) qZero := (qEq_zero_iff (qMul a b)).mpr hnum
  have h10 : qEq qOne qZero := qEq_trans (qEq_symm h) hz
  exact zero_ne_one (qEq_symm h10)

/-- A product with a nonzero-numerator left factor vanishes only if the right factor does. -/
theorem lp0_eq_zero_of_mul_eq_zero {a b : RatV3} (h : qEq (qMul a b) qZero)
    (hne : a.num ≠ 0) : qEq b qZero := by
  have hinv : qEq (qMul a (qInv a hne)) qOne := bt2m_qMul_inv a hne
  have h2 : qEq (qMul (qInv a hne) (qMul a b)) b :=
    qEq_trans (qEq_symm (qMul_assoc (qInv a hne) a b))
      (qEq_trans (qEq_congr_mul
          (qEq_trans (qMul_comm (qInv a hne) a) hinv) (qEq_refl b))
        (qEq_trans (qMul_comm qOne b) (qMul_one b)))
  refine qEq_trans (qEq_symm h2) ?_
  exact qEq_trans (qEq_congr_mul (qEq_refl (qInv a hne)) h)
    (qMul_zero (qInv a hne))

/-- Multiplying an inverse relation on the right by a factor cancels it. -/
theorem lp0_mul_inv_one (c a inv : RatV3) (h : qEq (qMul a inv) qOne) :
    qEq (qMul (qMul c a) inv) c :=
  qEq_trans (qMul_assoc c a inv)
    (qEq_trans (qEq_congr_mul (qEq_refl c) h) (qMul_one c))

/-- One half of twice a share is the share. -/
theorem lp0_half_two (x : RatV3) : qEq (qMul qHalf (qMul qTwo x)) x := by
  refine qEq_trans (qEq_symm (qMul_assoc qHalf qTwo x)) ?_
  refine qEq_trans (qEq_congr_mul (by decide : qEq (qMul qHalf qTwo) qOne)
    (qEq_refl x)) ?_
  exact qEq_trans (qMul_comm qOne x) (qMul_one x)

/-- A quarter of four times a share is the share. -/
theorem lp0_q_quarter_four (x : RatV3) : qEq (qMul qQuarter (qMul x qFour)) x := by
  refine qEq_trans (qRing_eq (fun i => if i = 0 then qQuarter else
      if i = 1 then x else qFour)
      (rM (rV 0) (rM (rV 1) (rV 2)))
      (rM (rM (rV 0) (rV 2)) (rV 1)) rfl) ?_
  refine qEq_trans (qEq_congr_mul
    (by decide : qEq (qMul qQuarter qFour) qOne) (qEq_refl x)) ?_
  exact qEq_trans (qMul_comm qOne x) (qMul_one x)

/-- A Gaussian quarter of four times a Gaussian share is the share. -/
theorem lp0_g_quarter_four (z : GaussianRat) :
    gEq (gMul gQuarter (gMul z (gOfRat qFour))) z := by
  have h1 : gEq (gMul gQuarter (gMul z (gOfRat qFour)))
      (gMul (gMul gQuarter (gOfRat qFour)) z) := by
    exact gRing_eq (fun i => if i = 0 then gQuarter else
      if i = 1 then z else gOfRat qFour)
      (rM (rV 0) (rM (rV 1) (rV 2)))
      (rM (rM (rV 0) (rV 2)) (rV 1)) rfl
  have h2 : gEq (gMul gQuarter (gOfRat qFour)) (gOne) := by
    have hm : gEq (gMul (gOfRat qQuarter) (gOfRat qFour)) (gOfRat (qMul qQuarter qFour)) :=
      qb2_gMul_gOfRat qQuarter qFour
    have hq : qEq (qMul qQuarter qFour) qOne := by decide
    exact bt3_gEq_trans hm (bt3_gEq_trans (qb2_gOfRat_congr hq) (bt3_gEq_refl gOne))
  exact bt3_gEq_trans h1
    (bt3_gEq_trans (bt3_gMul_congr h2 (bt3_gEq_refl z))
      (bt3_gMul_one_l z))

/-! ## T.LP.0.1 — the information split and region masks -/

theorem T_LP_0_1_info_split : T_LP_0_1_info_split_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dh dtau
    unfold infoBudget
    exact ⟨Nat.min_le_left dh (4 * dtau), Nat.min_le_right dh (4 * dtau)⟩
  · intro eVis eTot hev
    unfold hiddenBits
    omega
  · intro deg hdeg
    unfold singleVertexHidden
    omega
  · intro dh hdh
    unfold chargeSteps spinSteps
    omega
  · intro N hN
    unfold boundaryAlgExcess
    exact Nat.sub_add_cancel (Nat.le_mul_self N)

theorem T_LP_0_1_region_masks : T_LP_0_1_region_masks_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hasEM hasS
    cases hasEM <;> cases hasS <;> unfold validRegionDim regionMaskDim <;> decide
  · unfold regionMaskDim
    decide
  · unfold regionMaskDim
    decide
  · intro hasEM
    cases hasEM <;> unfold colorlessMaskDim regionMaskDim <;> decide

/-! ## T.LP.0.2 — the radar resolvent and the window economy -/

/-- The difference of two squares factors into the two radar legs. -/
theorem lp0_radar_factor (om s : RatV3) :
    qEq (qSub (qMul om om) (qMul s s))
      (qMul (qSub om s) (qAdd om s)) :=
  qRing_eq (fun i => if i = 0 then om else s)
    (rS (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1)))
    (rM (rS (rV 0) (rV 1)) (rA (rV 0) (rV 1))) rfl

/-- The two-leg round trip settles the round-trip resolvent identity. -/
theorem lp0_radar_round_raw (om s ell invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (qAdd (qMul ell invMinus) (qMul ell invPlus)))
        (qMul qTwo (qMul ell om)) := by
  have hfac := lp0_radar_factor om s
  have h1 : qEq (qMul (qSub (qMul om om) (qMul s s))
          (qAdd (qMul ell invMinus) (qMul ell invPlus)))
        (qMul (qMul (qSub om s) (qAdd om s))
          (qAdd (qMul ell invMinus) (qMul ell invPlus))) :=
    qEq_congr_mul hfac (qEq_refl _)
  have h2 : qEq (qMul (qMul (qSub om s) (qAdd om s))
          (qAdd (qMul ell invMinus) (qMul ell invPlus)))
        (qMul (qAdd (qMul (qMul (qAdd om s) (qSub om s)) invMinus)
                    (qMul (qMul (qSub om s) (qAdd om s)) invPlus)) ell) :=
    qRing_eq (fun i =>
      if i = 0 then qSub om s else
      if i = 1 then qAdd om s else
      if i = 2 then ell else
      if i = 3 then invMinus else invPlus)
      (rM (rM (rV 0) (rV 1)) (rA (rM (rV 2) (rV 3)) (rM (rV 2) (rV 4))))
      (rM (rA (rM (rM (rV 1) (rV 0)) (rV 3))
              (rM (rM (rV 0) (rV 1)) (rV 4))) (rV 2)) rfl
  have hm := lp0_mul_inv_one (qAdd om s) (qSub om s) invMinus hMinus
  have hp := lp0_mul_inv_one (qSub om s) (qAdd om s) invPlus hPlus
  have h3 : qEq (qMul (qAdd (qMul (qMul (qAdd om s) (qSub om s)) invMinus)
                    (qMul (qMul (qSub om s) (qAdd om s)) invPlus)) ell)
        (qMul (qAdd (qAdd om s) (qSub om s)) ell) :=
    qEq_congr_mul (qEq_congr_add hm hp) (qEq_refl ell)
  have h4 : qEq (qMul (qAdd (qAdd om s) (qSub om s)) ell)
        (qMul (qOfInt 2) (qMul ell om)) :=
    qRing_eq (fun i => if i = 0 then om else if i = 1 then s else ell)
      (rM (rA (rA (rV 0) (rV 1)) (rS (rV 0) (rV 1))) (rV 2))
      (rM (rC 2) (rM (rV 2) (rV 0))) rfl
  have h5 : qEq (qMul (qOfInt 2) (qMul ell om)) (qMul qTwo (qMul ell om)) :=
    qEq_congr_mul (by decide : qEq (qOfInt 2) qTwo) (qEq_refl _)
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h4 h5)))

/-- The two-leg difference settles the shift resolvent identity. -/
theorem lp0_radar_shift_raw (om s ell invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (qSub (qMul ell invMinus) (qMul ell invPlus)))
        (qMul qTwo (qMul ell s)) := by
  have hfac := lp0_radar_factor om s
  have h1 : qEq (qMul (qSub (qMul om om) (qMul s s))
          (qSub (qMul ell invMinus) (qMul ell invPlus)))
        (qMul (qMul (qSub om s) (qAdd om s))
          (qSub (qMul ell invMinus) (qMul ell invPlus))) :=
    qEq_congr_mul hfac (qEq_refl _)
  have h2 : qEq (qMul (qMul (qSub om s) (qAdd om s))
          (qSub (qMul ell invMinus) (qMul ell invPlus)))
        (qMul (qSub (qMul (qMul (qAdd om s) (qSub om s)) invMinus)
                    (qMul (qMul (qSub om s) (qAdd om s)) invPlus)) ell) :=
    qRing_eq (fun i =>
      if i = 0 then qSub om s else
      if i = 1 then qAdd om s else
      if i = 2 then ell else
      if i = 3 then invMinus else invPlus)
      (rM (rM (rV 0) (rV 1)) (rS (rM (rV 2) (rV 3)) (rM (rV 2) (rV 4))))
      (rM (rS (rM (rM (rV 1) (rV 0)) (rV 3))
              (rM (rM (rV 0) (rV 1)) (rV 4))) (rV 2)) rfl
  have hm := lp0_mul_inv_one (qAdd om s) (qSub om s) invMinus hMinus
  have hp := lp0_mul_inv_one (qSub om s) (qAdd om s) invPlus hPlus
  have h3 : qEq (qMul (qSub (qMul (qMul (qAdd om s) (qSub om s)) invMinus)
                    (qMul (qMul (qSub om s) (qAdd om s)) invPlus)) ell)
        (qMul (qSub (qAdd om s) (qSub om s)) ell) :=
    qEq_congr_mul (qEq_congr_sub hm hp) (qEq_refl ell)
  have h4 : qEq (qMul (qSub (qAdd om s) (qSub om s)) ell)
        (qMul (qOfInt 2) (qMul ell s)) :=
    qRing_eq (fun i => if i = 0 then om else if i = 1 then s else ell)
      (rM (rS (rA (rV 0) (rV 1)) (rS (rV 0) (rV 1))) (rV 2))
      (rM (rC 2) (rM (rV 2) (rV 1))) rfl
  have h5 : qEq (qMul (qOfInt 2) (qMul ell s)) (qMul qTwo (qMul ell s)) :=
    qEq_congr_mul (by decide : qEq (qOfInt 2) qTwo) (qEq_refl _)
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h4 h5)))

/-- The round-trip resolvent identity in the radar read names. -/
theorem lp0_radar_roundTrip (om s ell invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarRoundTrip ell invMinus invPlus))
        (qMul qTwo (qMul ell om)) :=
  lp0_radar_round_raw om s ell invMinus invPlus hMinus hPlus

/-- The lapse read satisfies the lapse resolvent identity. -/
theorem lp0_radar_lapse (om s ell invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarLapseRead ell invMinus invPlus))
        (qMul ell om) := by
  let D := qSub (qMul om om) (qMul s s)
  let R := radarRoundTrip ell invMinus invPlus
  have hcomm : qEq (qMul D (qMul qHalf R)) (qMul qHalf (qMul D R)) :=
    qRing_eq (fun i => if i = 0 then D else if i = 1 then qHalf else R)
      (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) rfl
  have hraw : qEq (qMul D R) (qMul qTwo (qMul ell om)) :=
    lp0_radar_roundTrip om s ell invMinus invPlus hMinus hPlus
  have h1 : qEq (qMul qHalf (qMul D R)) (qMul qHalf (qMul qTwo (qMul ell om))) :=
    qEq_congr_mul (qEq_refl qHalf) hraw
  exact qEq_trans hcomm (qEq_trans h1 (lp0_half_two (qMul ell om)))

/-- The shift read satisfies the shift resolvent identity. -/
theorem lp0_radar_shift (om s ell invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (radarShiftRead ell invMinus invPlus))
        (qMul ell s) := by
  let D := qSub (qMul om om) (qMul s s)
  let F := qSub (radarLegPlus ell invMinus) (radarLegMinus ell invPlus)
  have hcomm : qEq (qMul D (qMul qHalf F)) (qMul qHalf (qMul D F)) :=
    qRing_eq (fun i => if i = 0 then D else if i = 1 then qHalf else F)
      (rM (rV 0) (rM (rV 1) (rV 2))) (rM (rV 1) (rM (rV 0) (rV 2))) rfl
  have hraw : qEq (qMul D F) (qMul qTwo (qMul ell s)) :=
    lp0_radar_shift_raw om s ell invMinus invPlus hMinus hPlus
  have h1 : qEq (qMul qHalf (qMul D F)) (qMul qHalf (qMul qTwo (qMul ell s))) :=
    qEq_congr_mul (qEq_refl qHalf) hraw
  exact qEq_trans hcomm (qEq_trans h1 (lp0_half_two (qMul ell s)))

/-- The product of the squared difference and the two inverses is the unit. -/
theorem lp0_radar_D_inv (om s invMinus invPlus : RatV3)
    (hMinus : qEq (qMul (qSub om s) invMinus) qOne)
    (hPlus : qEq (qMul (qAdd om s) invPlus) qOne) :
    qEq (qMul (qSub (qMul om om) (qMul s s))
          (qMul invMinus invPlus)) qOne := by
  have hfac := lp0_radar_factor om s
  have h1 : qEq (qMul (qSub (qMul om om) (qMul s s))
          (qMul invMinus invPlus))
        (qMul (qMul (qSub om s) (qAdd om s)) (qMul invMinus invPlus)) :=
    qEq_congr_mul hfac (qEq_refl _)
  have h2 : qEq (qMul (qMul (qSub om s) (qAdd om s)) (qMul invMinus invPlus))
        (qMul (qMul (qSub om s) invMinus) (qMul (qAdd om s) invPlus)) :=
    qRing_eq (fun i => if i = 0 then qSub om s else
      if i = 1 then qAdd om s else
      if i = 2 then invMinus else invPlus)
      (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3)))
      (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3))) rfl
  have h3 : qEq (qMul (qMul (qSub om s) invMinus)
          (qMul (qAdd om s) invPlus)) (qMul qOne qOne) :=
    qEq_congr_mul hMinus hPlus
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qMul_one qOne)))

theorem T_LP_0_2_radar_resolvent : T_LP_0_2_radar_resolvent_stmt := by
  intro ell om s invMinus invPlus hMinus hPlus
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lp0_radar_roundTrip om s ell invMinus invPlus hMinus hPlus
  · exact lp0_radar_lapse om s ell invMinus invPlus hMinus hPlus
  · exact lp0_radar_shift om s ell invMinus invPlus hMinus hPlus
  · intro hell
    constructor
    · intro hshift
      have hDS := lp0_radar_shift om s ell invMinus invPlus hMinus hPlus
      have hDshift0 : qEq (qMul (qSub (qMul om om) (qMul s s))
            (radarShiftRead ell invMinus invPlus)) qZero :=
        qEq_trans (qEq_congr_mul
            (qEq_refl (qSub (qMul om om) (qMul s s))) hshift)
          (qMul_zero (qSub (qMul om om) (qMul s s)))
      have hells0 : qEq (qMul ell s) qZero :=
        qEq_trans (qEq_symm hDS) hDshift0
      exact lp0_eq_zero_of_mul_eq_zero hells0 (bt2m_qNe_of_pos hell)
    · intro hs
      have hDS := lp0_radar_shift om s ell invMinus invPlus hMinus hPlus
      have hells0 : qEq (qMul ell s) qZero :=
        qEq_trans (qEq_congr_mul (qEq_refl ell) hs) (qMul_zero ell)
      have hDshift0 : qEq (qMul (qSub (qMul om om) (qMul s s))
            (radarShiftRead ell invMinus invPlus)) qZero :=
        qEq_trans hDS hells0
      have hDinv := lp0_radar_D_inv om s invMinus invPlus hMinus hPlus
      have hne : (qSub (qMul om om) (qMul s s)).num ≠ 0 :=
        lp0_num_ne_zero_of_mul_eq_one hDinv
      exact lp0_eq_zero_of_mul_eq_zero hDshift0 hne

theorem lp0_window_iff (n k : Nat) : k ≤ n - k ↔ 2 * k ≤ n := by
  constructor
  · intro h
    have hkn : k ≤ n := Nat.le_trans h (Nat.sub_le n k)
    have h1 : k + k ≤ (n - k) + k := Nat.add_le_add_right h k
    rw [Nat.sub_add_cancel hkn] at h1
    rw [Nat.two_mul]
    exact h1
  · intro h
    have h2 : k + k ≤ n := by
      rw [Nat.two_mul] at h
      exact h
    exact Nat.le_sub_of_add_le h2

theorem T_LP_0_2_window_economy : T_LP_0_2_window_economy_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k
    unfold minRadarWindow
    exact lp0_window_iff n k
  · intro k
    unfold minRadarWindow
    have h := (lp0_window_iff (2 * k) k).mpr (Nat.le_refl (2 * k))
    exact h
  · intro k n hn hle
    unfold minRadarWindow at hn
    have h2k := (lp0_window_iff n k).mp hle
    exact (Nat.lt_irrefl (2 * k)) (Nat.lt_of_le_of_lt h2k hn)

/-! ## T.LP.0.3 — the unique causal round-trip order -/

/-- Consecutive events in a causal schedule are strictly ordered. -/
theorem lp0_causal_step {n : Nat} {pos : Fin (2 * n) → Fin (2 * n)}
    (h : IsCausalSchedule n pos) :
    ∀ k : Nat, (hk : k + 1 < 2 * n) →
      (pos ⟨k, by omega⟩).val < (pos ⟨k + 1, by omega⟩).val := by
  intro k hk
  have hmodlt : k % 2 < 2 := Nat.mod_lt k (by decide : 0 < 2)
  have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hm | hm
  · have hk_eq : k = 2 * (k / 2) := by omega
    have hj : k / 2 < n := by omega
    have hcl := h.1 ⟨k / 2, hj⟩
    have e1 : (⟨k, by omega⟩ : Fin (2 * n)) = ⟨2 * (k / 2), by omega⟩ :=
      Fin.ext (show k = 2 * (k / 2) by omega)
    have e2 : (⟨k + 1, hk⟩ : Fin (2 * n)) = ⟨2 * (k / 2) + 1, by omega⟩ :=
      Fin.ext (show k + 1 = 2 * (k / 2) + 1 by omega)
    rw [e1, e2]
    exact hcl
  · have hk_eq : k = 2 * (k / 2) + 1 := by omega
    have hj : k / 2 + 1 < n := by omega
    have hcl := h.2 (k / 2) hj
    have e1 : (⟨k, by omega⟩ : Fin (2 * n)) = ⟨2 * (k / 2) + 1, by omega⟩ :=
      Fin.ext (show k = 2 * (k / 2) + 1 by omega)
    have e2 : (⟨k + 1, hk⟩ : Fin (2 * n)) = ⟨2 * (k / 2 + 1), by omega⟩ :=
      Fin.ext (show k + 1 = 2 * (k / 2 + 1) by omega)
    rw [e1, e2]
    exact hcl

/-- The causal lower bound on every event position. -/
theorem lp0_causal_lower {n : Nat} {pos : Fin (2 * n) → Fin (2 * n)}
    (hstep : ∀ k : Nat, (hk : k + 1 < 2 * n) →
      (pos ⟨k, by omega⟩).val < (pos ⟨k + 1, by omega⟩).val) :
    ∀ k : Nat, (hk : k < 2 * n) → k ≤ (pos ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact Nat.zero_le _
  | succ k ih =>
      intro hk
      have hkprev : k < 2 * n := by omega
      have hik := ih hkprev
      have hstepk := hstep k hk
      omega

/-- The causal upper bound on every event position. -/
theorem lp0_causal_upper {n : Nat} {pos : Fin (2 * n) → Fin (2 * n)}
    (hn : 0 < n)
    (hstep : ∀ k : Nat, (hk : k + 1 < 2 * n) →
      (pos ⟨k, by omega⟩).val < (pos ⟨k + 1, by omega⟩).val) :
    ∀ d : Nat, (hd : d ≤ 2 * n - 1) →
      (pos ⟨2 * n - 1 - d, by omega⟩).val ≤ 2 * n - 1 - d := by
  intro d
  induction d with
  | zero =>
      intro hd
      have hlt := (pos ⟨2 * n - 1, by omega⟩).isLt
      omega
  | succ d ih =>
      intro hd
      have hdprev : d ≤ 2 * n - 1 := by omega
      have hprev := ih hdprev
      have hklt : (2 * n - 1 - (d + 1)) + 1 < 2 * n := by omega
      have hstepk := hstep (2 * n - 1 - (d + 1)) hklt
      have hposEq : (pos ⟨2 * n - 1 - d, by omega⟩).val =
          (pos ⟨2 * n - 1 - (d + 1) + 1, by omega⟩).val :=
        congrArg (fun x : Fin (2 * n) => (pos x).val)
          (Fin.ext (by omega : 2 * n - 1 - d = 2 * n - 1 - (d + 1) + 1))
      have hprev' : (pos ⟨2 * n - 1 - (d + 1) + 1, by omega⟩).val ≤
          2 * n - 1 - (d + 1) + 1 := by
        calc (pos ⟨2 * n - 1 - (d + 1) + 1, by omega⟩).val
            = (pos ⟨2 * n - 1 - d, by omega⟩).val := hposEq.symm
          _ ≤ 2 * n - 1 - d := hprev
          _ = 2 * n - 1 - (d + 1) + 1 := by omega
      omega

/-- Monotonicity over an interval from consecutive steps. -/
theorem lp0_causal_le {n : Nat} {pos : Fin (2 * n) → Fin (2 * n)}
    (hstep : ∀ k : Nat, (hk : k + 1 < 2 * n) →
      (pos ⟨k, by omega⟩).val < (pos ⟨k + 1, by omega⟩).val) :
    ∀ b : Nat, (hb : b < 2 * n) → ∀ a : Nat, (ha : a < 2 * n) → a ≤ b →
      (pos ⟨a, ha⟩).val ≤ (pos ⟨b, hb⟩).val := by
  intro b
  induction b with
  | zero =>
      intro hb a ha hab
      have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.le_refl _
  | succ b ih =>
      intro hb a ha hab
      by_cases habeq : a = b + 1
      · subst habeq
        exact Nat.le_refl _
      · have hab' : a ≤ b := by omega
        have hbprev : b < 2 * n := by omega
        have hprev := ih hbprev a ha hab'
        have hstepb := hstep b hb
        have hle : (pos ⟨b, by omega⟩).val ≤ (pos ⟨b + 1, hb⟩).val :=
          Nat.le_of_lt hstepb
        exact Nat.le_trans hprev hle

theorem T_LP_0_3_causal_order : T_LP_0_3_causal_order_stmt := by
  intro n pos hs
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.elim0 a
    · intro a b hab
      exact Fin.elim0 a
    · intro k
      exact Fin.elim0 k
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hstep := lp0_causal_step hs
    have hlow := lp0_causal_lower hstep
    have hup := lp0_causal_upper hnpos hstep
    have hfix : ∀ k : Fin (2 * n), pos k = k := by
      intro k
      have hlowk : k.val ≤ (pos k).val := hlow k.val k.isLt
      have hupk : (pos k).val ≤ k.val := by
        have hd : 2 * n - 1 - k.val ≤ 2 * n - 1 := by omega
        have h := hup (2 * n - 1 - k.val) hd
        have hposEq : (pos ⟨2 * n - 1 - (2 * n - 1 - k.val), by omega⟩).val =
            (pos k).val :=
          congrArg (fun x : Fin (2 * n) => (pos x).val)
            (Fin.ext (by omega : 2 * n - 1 - (2 * n - 1 - k.val) = k.val))
        calc (pos k).val
            = (pos ⟨2 * n - 1 - (2 * n - 1 - k.val), by omega⟩).val := hposEq.symm
          _ ≤ 2 * n - 1 - (2 * n - 1 - k.val) := h
          _ = k.val := by omega
      exact Fin.ext (Nat.le_antisymm hupk hlowk)
    have hstrict : IsStrictMonoFin pos := by
      intro a b hab
      have hstepa := hstep a.val (by omega : a.val + 1 < 2 * n)
      have hmono := lp0_causal_le hstep b.val b.isLt (a.val + 1)
        (by omega : a.val + 1 < 2 * n) (by omega : a.val + 1 ≤ b.val)
      exact Nat.lt_of_lt_of_le hstepa hmono
    have hbij : IsBijectionPos n pos := by
      intro a b hab
      calc a = pos a := (hfix a).symm
        _ = pos b := hab
        _ = b := hfix b
    exact ⟨hstrict, hbij, hfix⟩

/-! ## T.LP.0.4 — the three read classes and the polygon floor -/

theorem T_LP_0_4_three_reads : T_LP_0_4_three_reads_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro r
    cases r <;> decide
  · intro n hn
    have hDm : ∀ m : Nat, BO2.inRung m .Dm = true ↔ 4 ≤ m :=
      (BO2.T_BO_2_1_rung_activation).2.2.1
    refine ⟨?_, ?_⟩
    · cases hb : BO2.inRung n .Dm with
      | false => rfl
      | true =>
          have h4 := (hDm n).mp hb
          omega
    · intro p
      exact ((BO1.T_BO_1_1_adm_cutoff).1 n hn p).2

/-- Every map from four points to three values has a collision. -/
theorem lp0_fin3_pigeon (f : Nat → Fin 3) :
    ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧ f a = f b := by
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  by_cases h24 : f 2 = f 4
  · exact ⟨2, 4, by omega, by omega, by omega, h24⟩
  by_cases h25 : f 2 = f 5
  · exact ⟨2, 5, by omega, by omega, by omega, h25⟩
  by_cases h34 : f 3 = f 4
  · exact ⟨3, 4, by omega, by omega, by omega, h34⟩
  by_cases h35 : f 3 = f 5
  · exact ⟨3, 5, by omega, by omega, by omega, h35⟩
  by_cases h45 : f 4 = f 5
  · exact ⟨4, 5, by omega, by omega, by omega, h45⟩
  exfalso
  have v23 : (f 2).val ≠ (f 3).val := fun h => h23 (Fin.ext h)
  have v24 : (f 2).val ≠ (f 4).val := fun h => h24 (Fin.ext h)
  have v25 : (f 2).val ≠ (f 5).val := fun h => h25 (Fin.ext h)
  have v34 : (f 3).val ≠ (f 4).val := fun h => h34 (Fin.ext h)
  have v35 : (f 3).val ≠ (f 5).val := fun h => h35 (Fin.ext h)
  have v45 : (f 4).val ≠ (f 5).val := fun h => h45 (Fin.ext h)
  have b2 := (f 2).isLt
  have b3 := (f 3).isLt
  have b4 := (f 4).isLt
  have b5 := (f 5).isLt
  omega

/-- Every map from three points to two values has a collision. -/
theorem lp0_bool_pigeon (f : Nat → Bool) :
    ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧ f a = f b := by
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  by_cases h24 : f 2 = f 4
  · exact ⟨2, 4, by omega, by omega, by omega, h24⟩
  by_cases h34 : f 3 = f 4
  · exact ⟨3, 4, by omega, by omega, by omega, h34⟩
  exfalso
  cases h2 : f 2 with
  | false =>
      cases h3 : f 3 with
      | false => exact h23 (h2.trans h3.symm)
      | true =>
          cases h4 : f 4 with
          | false => exact h24 (h2.trans h4.symm)
          | true => exact h34 (h3.trans h4.symm)
  | true =>
      cases h3 : f 3 with
      | true => exact h23 (h2.trans h3.symm)
      | false =>
          cases h4 : f 4 with
          | true => exact h24 (h2.trans h4.symm)
          | false => exact h34 (h3.trans h4.symm)

theorem T_LP_0_4_polygon_floor : T_LP_0_4_polygon_floor_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro L hL
    unfold polyEint polyDirEdges polyBetti1
    refine ⟨rfl, rfl, ?_⟩
    omega
  · exact lp0_fin3_pigeon
  · exact lp0_bool_pigeon

/-! ## T.LP.0.3 — the exact four-point cyclotomic transform -/

/-- The four-term Gaussian sum expands into its addition chain. -/
theorem lp0_gsumF4_expand (f : Fin 4 → GaussianRat) :
    gsumF4 f = gAdd (f 0) (gAdd (f 1) (gAdd (f 2) (gAdd (f 3) gZero))) := rfl

/-- A pointwise Gaussian identity lifts to the four-term sum. -/
theorem lp0_gsumF4_congr (f g : Fin 4 → GaussianRat)
    (h : ∀ a : Fin 4, gEq (f a) (g a)) : gEq (gsumF4 f) (gsumF4 g) :=
  QB1.qb1_gsum_congr f g (List.finRange 4) (fun a _ => h a)

/-- A common left Gaussian factor passes through the four-term sum. -/
theorem lp0_gsumF4_distrib_left (c : GaussianRat) (f : Fin 4 → GaussianRat) :
    gEq (gsumF4 (fun a => gMul c (f a))) (gMul c (gsumF4 f)) :=
  QB1.qb1_gsum_distrib_left c f (List.finRange 4)

/-- A common right Gaussian factor passes through the four-term sum. -/
theorem lp0_gsumF4_distrib_right (c : GaussianRat) (f : Fin 4 → GaussianRat) :
    gEq (gsumF4 (fun a => gMul (f a) c)) (gMul (gsumF4 f) c) :=
  QB1.qb1_gsum_distrib_right c f (List.finRange 4)

/-- The double four-term sum exchanges its two indices. -/
theorem lp0_gsumF4_swap (f : Fin 4 → Fin 4 → GaussianRat) :
    gEq (gsumF4 (fun a => gsumF4 (fun b => f a b)))
        (gsumF4 (fun b => gsumF4 (fun a => f a b))) :=
  QB1.qb1_gsum_swap (List.finRange 4) f (List.finRange 4)

/-- The pointwise sum lifts to the four-term sum. -/
theorem lp0_gsumF4_map_add (f g : Fin 4 → GaussianRat) :
    gEq (gsumF4 (fun a => gAdd (f a) (g a)))
        (gAdd (gsumF4 f) (gsumF4 g)) :=
  QB1.qb1_gsum_map_add f g (List.finRange 4)

/-- Conjugation passes through the four-term sum. -/
theorem lp0_gsumF4_conj (f : Fin 4 → GaussianRat) :
    gEq (gConj (gsumF4 f)) (gsumF4 (fun a => gConj (f a))) :=
  qb0_foldr_conj (List.finRange 4) f

/-- The product of two four-term sums is their double sum. -/
theorem lp0_gsumF4_mul (f g : Fin 4 → GaussianRat) :
    gEq (gMul (gsumF4 f) (gsumF4 g))
      (gsumF4 (fun a => gsumF4 (fun b => gMul (f a) (g b)))) := by
  refine bt3_gEq_trans
    (bt3_gEq_symm (lp0_gsumF4_distrib_right (gsumF4 g) f)) ?_
  exact lp0_gsumF4_congr _ _
    (fun a => bt3_gEq_symm (lp0_gsumF4_distrib_left (f a) g))

/-- A conditional with exchanged equality sides. -/
theorem lp0_if_eq_symm (A B : GaussianRat) (s t : Fin 4) :
    (if t = s then A else B) = (if s = t then A else B) := by
  by_cases h : s = t
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

/-- The four-point orthogonality sum. -/
theorem lp0_dft_orth_base :
    ∀ j k : Fin 4,
      gEq (gsumF4 (fun t => gMul (zeta4Pow (j.val * t.val))
        (zeta4InvPow (k.val * t.val))))
        (if j = k then gOfRat qFour else gZero) := by
  have hB : ∀ j k : Fin 4,
      gEqB (gsumF4 (fun t => gMul (zeta4Pow (j.val * t.val))
        (zeta4InvPow (k.val * t.val))))
        (if j = k then gOfRat qFour else gZero) = true := by decide
  intro j k
  exact (QB0.gEqB_iff _ _).mp (hB j k)

/-- The conjugate-indexed orthogonality sum. -/
theorem lp0_dft_orth (t s : Fin 4) :
    gEq (gsumF4 (fun j => gMul (zeta4InvPow (j.val * s.val))
      (zeta4Pow (j.val * t.val))))
      (if t = s then gOfRat qFour else gZero) := by
  have hpoint : ∀ j : Fin 4,
      gEq (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))
        (gMul (zeta4Pow (t.val * j.val)) (zeta4InvPow (s.val * j.val))) := by
    intro j
    refine bt3_gEq_trans (bt3_gMul_comm_l _ _) ?_
    rw [Nat.mul_comm j.val t.val, Nat.mul_comm j.val s.val]
    exact bt3_gEq_refl _
  exact bt3_gEq_trans (lp0_gsumF4_congr _ _ hpoint) (lp0_dft_orth_base t s)

/-- A single tagged term in a four-term sum collapses to four times the term. -/
theorem lp0_dft_collapse (V : Fin 4 → GaussianRat) (t : Fin 4) :
    gEq (gsumF4 (fun s => gMul (V s)
      (if s = t then gOfRat qFour else gZero)))
      (gMul (V t) (gOfRat qFour)) := by
  refine lp0_fin4_all (fun t => gEq (gsumF4 (fun s => gMul (V s)
      (if s = t then gOfRat qFour else gZero)))
      (gMul (V t) (gOfRat qFour))) ?_ ?_ ?_ ?_ t
  · rw [lp0_gsumF4_expand]
    rw [ite_eq_left (rfl : (0 : Fin 4) = 0)]
    rw [ite_eq_right (by decide : ¬ ((1 : Fin 4) = 0))]
    rw [ite_eq_right (by decide : ¬ ((2 : Fin 4) = 0))]
    rw [ite_eq_right (by decide : ¬ ((3 : Fin 4) = 0))]
    exact gRing_eq (fun i => if i = 0 then V 0 else
        if i = 1 then V 1 else if i = 2 then V 2 else V 3)
      (rA (rM (rV 0) (rC 4))
        (rA (rM (rV 1) (rC 0))
          (rA (rM (rV 2) (rC 0))
            (rA (rM (rV 3) (rC 0)) (rC 0)))))
      (rM (rV 0) (rC 4)) rfl
  · rw [lp0_gsumF4_expand]
    rw [ite_eq_right (by decide : ¬ ((0 : Fin 4) = 1))]
    rw [ite_eq_left (rfl : (1 : Fin 4) = 1)]
    rw [ite_eq_right (by decide : ¬ ((2 : Fin 4) = 1))]
    rw [ite_eq_right (by decide : ¬ ((3 : Fin 4) = 1))]
    exact gRing_eq (fun i => if i = 0 then V 0 else
        if i = 1 then V 1 else if i = 2 then V 2 else V 3)
      (rA (rM (rV 0) (rC 0))
        (rA (rM (rV 1) (rC 4))
          (rA (rM (rV 2) (rC 0))
            (rA (rM (rV 3) (rC 0)) (rC 0)))))
      (rM (rV 1) (rC 4)) rfl
  · rw [lp0_gsumF4_expand]
    rw [ite_eq_right (by decide : ¬ ((0 : Fin 4) = 2))]
    rw [ite_eq_right (by decide : ¬ ((1 : Fin 4) = 2))]
    rw [ite_eq_left (rfl : (2 : Fin 4) = 2)]
    rw [ite_eq_right (by decide : ¬ ((3 : Fin 4) = 2))]
    exact gRing_eq (fun i => if i = 0 then V 0 else
        if i = 1 then V 1 else if i = 2 then V 2 else V 3)
      (rA (rM (rV 0) (rC 0))
        (rA (rM (rV 1) (rC 0))
          (rA (rM (rV 2) (rC 4))
            (rA (rM (rV 3) (rC 0)) (rC 0)))))
      (rM (rV 2) (rC 4)) rfl
  · rw [lp0_gsumF4_expand]
    rw [ite_eq_right (by decide : ¬ ((0 : Fin 4) = 3))]
    rw [ite_eq_right (by decide : ¬ ((1 : Fin 4) = 3))]
    rw [ite_eq_right (by decide : ¬ ((2 : Fin 4) = 3))]
    rw [ite_eq_left (rfl : (3 : Fin 4) = 3)]
    exact gRing_eq (fun i => if i = 0 then V 0 else
        if i = 1 then V 1 else if i = 2 then V 2 else V 3)
      (rA (rM (rV 0) (rC 0))
        (rA (rM (rV 1) (rC 0))
          (rA (rM (rV 2) (rC 0))
            (rA (rM (rV 3) (rC 4)) (rC 0)))))
      (rM (rV 3) (rC 4)) rfl


/-- The inverse transform of the forward transform expands into the coefficient sum. -/
theorem lp0_idft_dft_expand (W : Fin 4 → GaussianRat) (t : Fin 4) :
    gEq (idft4 (dft4 W) t)
      (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (gsumF4 (fun j => gMul (zeta4InvPow (j.val * s.val))
          (zeta4Pow (j.val * t.val))))))) := by
  have hterm : ∀ j : Fin 4,
      gEq (gMul (dft4 W j) (zeta4Pow (j.val * t.val)))
        (gMul gQuarter (gsumF4 (fun s => gMul (W s)
          (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))) := by
    intro j
    have h1 : gEq (gMul (dft4 W j) (zeta4Pow (j.val * t.val)))
        (gMul gQuarter (gMul
          (gsumF4 (fun s => gMul (W s) (zeta4InvPow (j.val * s.val))))
          (zeta4Pow (j.val * t.val)))) :=
      bt3_gMul_assoc_l gQuarter
        (gsumF4 (fun s => gMul (W s) (zeta4InvPow (j.val * s.val))))
        (zeta4Pow (j.val * t.val))
    have h2 : gEq (gMul
          (gsumF4 (fun s => gMul (W s) (zeta4InvPow (j.val * s.val))))
          (zeta4Pow (j.val * t.val)))
        (gsumF4 (fun s => gMul (gMul (W s) (zeta4InvPow (j.val * s.val)))
          (zeta4Pow (j.val * t.val)))) :=
      bt3_gEq_symm (lp0_gsumF4_distrib_right (zeta4Pow (j.val * t.val))
        (fun s => gMul (W s) (zeta4InvPow (j.val * s.val))))
    have h3 : gEq (gsumF4 (fun s => gMul (gMul (W s) (zeta4InvPow (j.val * s.val)))
          (zeta4Pow (j.val * t.val))))
        (gsumF4 (fun s => gMul (W s)
          (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))) :=
      lp0_gsumF4_congr _ _ (fun s =>
        bt3_gMul_assoc_l (W s) (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))
    have h4 : gEq (gMul gQuarter (gMul
          (gsumF4 (fun s => gMul (W s) (zeta4InvPow (j.val * s.val))))
          (zeta4Pow (j.val * t.val))))
        (gMul gQuarter (gsumF4 (fun s => gMul (W s)
          (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))) :=
      bt3_gMul_congr (bt3_gEq_refl gQuarter) (bt3_gEq_trans h2 h3)
    exact bt3_gEq_trans h1 h4
  have hsum : gEq (gsumF4 (fun j => gMul (dft4 W j) (zeta4Pow (j.val * t.val))))
      (gsumF4 (fun j => gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))))) :=
    lp0_gsumF4_congr _ _ hterm
  have hfact : gEq (gsumF4 (fun j => gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))))
      (gMul gQuarter (gsumF4 (fun j => gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))))) :=
    lp0_gsumF4_distrib_left gQuarter
      (fun j => gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))
  have hswap : gEq (gsumF4 (fun j => gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))))
      (gsumF4 (fun s => gsumF4 (fun j => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))) :=
    lp0_gsumF4_swap (fun j s => gMul (W s)
      (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))
  have hinner : gEq (gsumF4 (fun s => gsumF4 (fun j => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))))
      (gsumF4 (fun s => gMul (W s) (gsumF4 (fun j =>
        gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))) :=
    lp0_gsumF4_congr _ _ (fun s =>
      lp0_gsumF4_distrib_left (W s)
        (fun j => gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))
  have hpre : gEq (gsumF4 (fun j => gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val)))))))
      (gMul gQuarter (gsumF4 (fun s => gMul (W s) (gsumF4 (fun j =>
        gMul (zeta4InvPow (j.val * s.val)) (zeta4Pow (j.val * t.val))))))) :=
    bt3_gEq_trans hfact
      (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gQuarter) hswap)
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gQuarter) hinner)
          (bt3_gEq_refl _)))
  exact bt3_gEq_trans hsum hpre

/-- The inverse of the forward four-point transform is the identity on the signal. -/
theorem lp0_idft_dft (W : Fin 4 → GaussianRat) (t : Fin 4) :
    gEq (idft4 (dft4 W) t) (W t) := by
  have hexp := lp0_idft_dft_expand W t
  have hcoe : gEq (gsumF4 (fun s => gMul (W s)
        (gsumF4 (fun j => gMul (zeta4InvPow (j.val * s.val))
          (zeta4Pow (j.val * t.val))))))
      (gsumF4 (fun s => gMul (W s)
        (if t = s then gOfRat qFour else gZero))) := by
    refine lp0_gsumF4_congr _ _ ?_
    intro s
    exact bt3_gMul_congr (bt3_gEq_refl (W s)) (lp0_dft_orth t s)
  have hcoe2 : gEq (gsumF4 (fun s => gMul (W s)
        (if t = s then gOfRat qFour else gZero)))
      (gsumF4 (fun s => gMul (W s)
        (if s = t then gOfRat qFour else gZero))) := by
    refine lp0_gsumF4_congr _ _ ?_
    intro s
    have heq : (if t = s then gOfRat qFour else gZero) =
        (if s = t then gOfRat qFour else gZero) := lp0_if_eq_symm _ _ s t
    rw [heq]
    exact bt3_gEq_refl _
  have hcol := lp0_dft_collapse W t
  have hA : gEq (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (gsumF4 (fun j => gMul (zeta4InvPow (j.val * s.val))
          (zeta4Pow (j.val * t.val)))))))
      (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (if t = s then gOfRat qFour else gZero)))) :=
    bt3_gMul_congr (bt3_gEq_refl gQuarter) hcoe
  have hB : gEq (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (if t = s then gOfRat qFour else gZero))))
      (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (if s = t then gOfRat qFour else gZero)))) :=
    bt3_gMul_congr (bt3_gEq_refl gQuarter) hcoe2
  have hC : gEq (gMul gQuarter (gsumF4 (fun s => gMul (W s)
        (if s = t then gOfRat qFour else gZero))))
      (gMul gQuarter (gMul (W t) (gOfRat qFour))) :=
    bt3_gMul_congr (bt3_gEq_refl gQuarter) hcol
  exact bt3_gEq_trans hexp (bt3_gEq_trans hA (bt3_gEq_trans hB
    (bt3_gEq_trans hC (lp0_g_quarter_four (W t)))))


/-- Conjugation fixes the real quarter scalar. -/
theorem lp0_conj_gQuarter : gEq (gConj gQuarter) gQuarter :=
  qb2_gConj_gOfRat qQuarter

/-- Conjugation of the inverse cyclotomic power is the forward power. -/
theorem lp0_conj_zetaInv (k : Nat) :
    gEq (gConj (zeta4InvPow k)) (zeta4Pow k) :=
  qb0_gConj_conj (zeta4Pow k)

/-- The real component of a four-term Gaussian sum is the sum of components. -/
theorem lp0_gsumF4_re (f : Fin 4 → GaussianRat) :
    qEq (BO0.qsumF4 (fun t => (f t).1)) (gsumF4 f).1 := rfl

/-- The squared Gaussian norm is the real component of the conjugate product. -/
theorem lp0_normSq_re (z : GaussianRat) :
    qEq (gNormSq z) (gMul z (gConj z)).1 :=
  qb1_normSq_conj z

/-- The four-point energy is the real component of the conjugate self-sum. -/
theorem lp0_energy_re (W : Fin 4 → GaussianRat) :
    qEq (energy4 W)
      (gsumF4 (fun t => gMul (W t) (gConj (W t)))).1 := by
  refine qEq_trans (BO0.bo0_qsumF4_congr
    (fun t => gNormSq (W t))
    (fun t => (gMul (W t) (gConj (W t))).1) ?_) ?_
  · intro t
    exact lp0_normSq_re (W t)
  · exact lp0_gsumF4_re (fun t => gMul (W t) (gConj (W t)))

/-- The real component of a real rational multiple of a Gaussian share. -/
theorem lp0_g_re_mul_const_rat (c : RatV3) (z : GaussianRat) :
    qEq (gMul (gOfRat c) z).1 (qMul c z.1) := by
  show qEq (qSub (qMul c z.1) (qMul qZero z.2)) (qMul c z.1)
  exact qRing_eq (fun i => if i = 0 then c else if i = 1 then z.1 else z.2)
    (rS (rM (rV 0) (rV 1)) (rM (rC 0) (rV 2)))
    (rM (rV 0) (rV 1)) rfl

/-- Conjugation of the forward transform. -/
theorem lp0_conj_dft (W : Fin 4 → GaussianRat) (j : Fin 4) :
    gEq (gConj (dft4 W j))
      (gMul gQuarter (gsumF4 (fun s => gMul (gConj (W s))
        (zeta4Pow (j.val * s.val))))) := by
  have hconjS : gEq
      (gConj (gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val)))))
      (gsumF4 (fun s => gMul (gConj (W s)) (zeta4Pow (j.val * s.val)))) := by
    refine bt3_gEq_trans
      (lp0_gsumF4_conj (fun t => gMul (W t) (zeta4InvPow (j.val * t.val)))) ?_
    refine lp0_gsumF4_congr _ _ (fun s => ?_)
    refine bt3_gEq_trans (qb0_gConj_mul (W s) (zeta4InvPow (j.val * s.val))) ?_
    exact bt3_gMul_congr (bt3_gEq_refl (gConj (W s)))
      (lp0_conj_zetaInv (j.val * s.val))
  refine bt3_gEq_trans (qb0_gConj_mul gQuarter
    (gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val))))) ?_
  exact bt3_gMul_congr lp0_conj_gQuarter hconjS

/-- Gaussian Parseval: the conjugate self-sum of a signal is four times that of
its forward transform. -/
theorem lp0_parseval_gauss (W : Fin 4 → GaussianRat) :
    gEq (gsumF4 (fun t => gMul (W t) (gConj (W t))))
      (gMul (gOfRat qFour)
        (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j))))) := by
  have hWhatConj : ∀ j : Fin 4,
      gEq (gMul (dft4 W j) (gConj (dft4 W j)))
        (gMul (gMul gQuarter gQuarter)
          (gMul (gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val))))
            (gsumF4 (fun s => gMul (gConj (W s)) (zeta4Pow (j.val * s.val)))))) := by
    intro j
    have hprod : gEq (gMul (dft4 W j) (gConj (dft4 W j)))
        (gMul (gMul gQuarter (gsumF4 (fun t => gMul (W t)
          (zeta4InvPow (j.val * t.val)))))
          (gMul gQuarter (gsumF4 (fun s => gMul (gConj (W s))
            (zeta4Pow (j.val * s.val)))))) :=
      bt3_gMul_congr (bt3_gEq_refl (dft4 W j)) (lp0_conj_dft W j)
    exact bt3_gEq_trans hprod
      (gRing_eq (fun i => if i = 0 then gQuarter else
        if i = 1 then gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val)))
        else gsumF4 (fun s => gMul (gConj (W s)) (zeta4Pow (j.val * s.val))))
        (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 2)))
        (rM (rM (rV 0) (rV 0)) (rM (rV 1) (rV 2))) rfl)
  have hST : ∀ j : Fin 4,
      gEq (gMul (gsumF4 (fun t => gMul (W t) (zeta4InvPow (j.val * t.val))))
          (gsumF4 (fun s => gMul (gConj (W s)) (zeta4Pow (j.val * s.val)))))
        (gsumF4 (fun t => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))) := by
    intro j
    refine bt3_gEq_trans (lp0_gsumF4_mul
      (fun t => gMul (W t) (zeta4InvPow (j.val * t.val)))
      (fun s => gMul (gConj (W s)) (zeta4Pow (j.val * s.val)))) ?_
    refine lp0_gsumF4_congr _ _ (fun t => lp0_gsumF4_congr _ _ (fun s => ?_))
    exact gRing_eq (fun i => if i = 0 then W t else
        if i = 1 then gConj (W s) else
        if i = 2 then zeta4InvPow (j.val * t.val) else zeta4Pow (j.val * s.val))
      (rM (rM (rV 0) (rV 2)) (rM (rV 1) (rV 3)))
      (rM (rM (rV 0) (rV 1)) (rM (rV 2) (rV 3))) rfl
  have hZ1 : gEq (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j))))
      (gsumF4 (fun j => gMul (gMul gQuarter gQuarter)
        (gsumF4 (fun t => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))))) := by
    refine lp0_gsumF4_congr _ _ (fun j => ?_)
    exact bt3_gEq_trans (hWhatConj j)
      (bt3_gMul_congr (bt3_gEq_refl (gMul gQuarter gQuarter)) (hST j))
  have hZ2 : gEq (gsumF4 (fun j => gMul (gMul gQuarter gQuarter)
        (gsumF4 (fun t => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val))))))))
      (gMul (gMul gQuarter gQuarter) (gsumF4 (fun j => gsumF4 (fun t => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))))) :=
    lp0_gsumF4_distrib_left (gMul gQuarter gQuarter)
      (fun j => gsumF4 (fun t => gsumF4 (fun s =>
        gMul (gMul (W t) (gConj (W s)))
          (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val))))))
  have hswap1 : gEq (gsumF4 (fun j => gsumF4 (fun t => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))))
      (gsumF4 (fun t => gsumF4 (fun j => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val))))))) :=
    lp0_gsumF4_swap (fun j t => gsumF4 (fun s =>
      gMul (gMul (W t) (gConj (W s)))
        (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))
  have hswap2 : gEq (gsumF4 (fun t => gsumF4 (fun j => gsumF4 (fun s =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))))
      (gsumF4 (fun t => gsumF4 (fun s => gsumF4 (fun j =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val))))))) :=
    lp0_gsumF4_congr _ _ (fun t => lp0_gsumF4_swap (fun j s =>
      gMul (gMul (W t) (gConj (W s)))
        (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))
  have hfac : gEq (gsumF4 (fun t => gsumF4 (fun s => gsumF4 (fun j =>
          gMul (gMul (W t) (gConj (W s)))
            (gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))))
      (gsumF4 (fun t => gsumF4 (fun s => gMul (gMul (W t) (gConj (W s)))
          (gsumF4 (fun j => gMul (zeta4InvPow (j.val * t.val))
            (zeta4Pow (j.val * s.val))))))) :=
    lp0_gsumF4_congr _ _ (fun t => lp0_gsumF4_congr _ _ (fun s =>
      lp0_gsumF4_distrib_left (gMul (W t) (gConj (W s)))
        (fun j => gMul (zeta4InvPow (j.val * t.val)) (zeta4Pow (j.val * s.val)))))
  have horth : gEq (gsumF4 (fun t => gsumF4 (fun s => gMul (gMul (W t) (gConj (W s)))
          (gsumF4 (fun j => gMul (zeta4InvPow (j.val * t.val))
            (zeta4Pow (j.val * s.val)))))))
      (gsumF4 (fun t => gsumF4 (fun s => gMul (gMul (W t) (gConj (W s)))
          (if s = t then gOfRat qFour else gZero)))) :=
    lp0_gsumF4_congr _ _ (fun t => lp0_gsumF4_congr _ _ (fun s =>
      bt3_gMul_congr (bt3_gEq_refl (gMul (W t) (gConj (W s))))
        (lp0_dft_orth s t)))
  have hcol : gEq (gsumF4 (fun t => gsumF4 (fun s => gMul (gMul (W t) (gConj (W s)))
          (if s = t then gOfRat qFour else gZero))))
      (gsumF4 (fun t => gMul (gMul (W t) (gConj (W t))) (gOfRat qFour))) :=
    lp0_gsumF4_congr _ _ (fun t =>
      lp0_dft_collapse (fun s => gMul (W t) (gConj (W s))) t)
  have hright : gEq (gsumF4 (fun t => gMul (gMul (W t) (gConj (W t))) (gOfRat qFour)))
      (gMul (gsumF4 (fun t => gMul (W t) (gConj (W t)))) (gOfRat qFour)) :=
    lp0_gsumF4_distrib_right (gOfRat qFour)
      (fun t => gMul (W t) (gConj (W t)))
  have hZchain : gEq (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j))))
      (gMul (gMul gQuarter gQuarter)
        (gMul (gsumF4 (fun t => gMul (W t) (gConj (W t)))) (gOfRat qFour))) := by
    refine bt3_gEq_trans hZ1 (bt3_gEq_trans hZ2 ?_)
    refine bt3_gMul_congr (bt3_gEq_refl (gMul gQuarter gQuarter)) ?_
    refine bt3_gEq_trans hswap1 (bt3_gEq_trans hswap2 (bt3_gEq_trans hfac
      (bt3_gEq_trans horth (bt3_gEq_trans hcol hright))))
  have hQrewrite : gEq (gMul (gOfRat qFour) (gMul (gMul gQuarter gQuarter)
        (gMul (gsumF4 (fun t => gMul (W t) (gConj (W t)))) (gOfRat qFour))))
      (gMul (gMul (gOfRat qFour) (gMul (gMul gQuarter gQuarter) (gOfRat qFour)))
        (gsumF4 (fun t => gMul (W t) (gConj (W t))))) :=
    gRing_eq (fun i => if i = 0 then gOfRat qFour else
        if i = 1 then gMul gQuarter gQuarter else
        if i = 2 then gsumF4 (fun t => gMul (W t) (gConj (W t))) else gOfRat qFour)
      (rM (rV 0) (rM (rV 1) (rM (rV 2) (rV 3))))
      (rM (rM (rV 0) (rM (rV 1) (rV 3))) (rV 2)) rfl
  have hconst : gEq (gMul (gOfRat qFour)
        (gMul (gMul gQuarter gQuarter) (gOfRat qFour))) gOne := by
    have hq : gEq (gMul gQuarter gQuarter) (gOfRat (qMul qQuarter qQuarter)) :=
      qb2_gMul_gOfRat qQuarter qQuarter
    have h1 : gEq (gMul (gOfRat qFour)
          (gMul (gMul gQuarter gQuarter) (gOfRat qFour)))
        (gMul (gOfRat qFour)
          (gMul (gOfRat (qMul qQuarter qQuarter)) (gOfRat qFour))) :=
      bt3_gMul_congr (bt3_gEq_refl (gOfRat qFour))
        (bt3_gMul_congr hq (bt3_gEq_refl (gOfRat qFour)))
    have h3 : gEq (gMul (gOfRat qFour)
          (gMul (gOfRat (qMul qQuarter qQuarter)) (gOfRat qFour)))
        (gMul (gOfRat qFour)
          (gOfRat (qMul (qMul qQuarter qQuarter) qFour))) :=
      bt3_gMul_congr (bt3_gEq_refl (gOfRat qFour))
        (qb2_gMul_gOfRat (qMul qQuarter qQuarter) qFour)
    have h4 : gEq (gMul (gOfRat qFour)
          (gOfRat (qMul (qMul qQuarter qQuarter) qFour)))
        (gOfRat (qMul qFour (qMul (qMul qQuarter qQuarter) qFour))) :=
      qb2_gMul_gOfRat qFour (qMul (qMul qQuarter qQuarter) qFour)
    have hqeq : qEq (qMul qFour (qMul (qMul qQuarter qQuarter) qFour)) qOne := by
      decide
    have h5 : gEq (gOfRat (qMul qFour (qMul (qMul qQuarter qQuarter) qFour)))
        (gOfRat qOne) := qb2_gOfRat_congr hqeq
    exact bt3_gEq_trans h1 (bt3_gEq_trans h3
      (bt3_gEq_trans h4 (bt3_gEq_trans h5 (bt3_gEq_refl gOne))))
  have hProof : gEq (gMul (gOfRat qFour)
        (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j)))))
      (gsumF4 (fun t => gMul (W t) (gConj (W t)))) := by
    refine bt3_gEq_trans
      (bt3_gMul_congr (bt3_gEq_refl (gOfRat qFour)) hZchain) ?_
    refine bt3_gEq_trans hQrewrite ?_
    refine bt3_gEq_trans (bt3_gMul_congr hconst
      (bt3_gEq_refl (gsumF4 (fun t => gMul (W t) (gConj (W t)))))) ?_
    exact bt3_gMul_one_l (gsumF4 (fun t => gMul (W t) (gConj (W t))))
  exact bt3_gEq_symm hProof

/-- The four-point Parseval energy identity. -/
theorem lp0_parseval (W : Fin 4 → GaussianRat) :
    qEq (energy4 W) (qMul qFour (energy4 (dft4 W))) := by
  have hG := lp0_parseval_gauss W
  have hG1 : qEq (gsumF4 (fun t => gMul (W t) (gConj (W t)))).1
      (gMul (gOfRat qFour)
        (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j))))).1 := hG.1
  have hR := lp0_g_re_mul_const_rat qFour
    (gsumF4 (fun j => gMul (dft4 W j) (gConj (dft4 W j))))
  have hE := lp0_energy_re W
  have hEd := lp0_energy_re (dft4 W)
  refine qEq_trans hE ?_
  refine qEq_trans hG1 ?_
  refine qEq_trans hR ?_
  exact qEq_symm (qEq_congr_mul (qEq_refl qFour) hEd)

theorem T_LP_0_3_dft4_exact : T_LP_0_3_dft4_exact_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (QB0.gEqB_iff _ _).mp (by decide)
  · exact lp0_dft_orth_base
  · exact lp0_idft_dft
  · exact lp0_parseval

end LP0

end Qubiticks
