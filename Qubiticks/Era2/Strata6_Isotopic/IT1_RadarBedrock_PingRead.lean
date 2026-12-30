import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Cyclo
import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_EisRing

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary receiver-relativity,
kinematic-ping and trivalent-star proofs.  Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Receiver relativity: counting and indistinguishability -/

/-- Reading the four digits of the base-three code. -/
theorem ternaryDigit_zero (k : Fin 81) :
    ternaryDigit k 0 =
      ⟨(k.val / 27) % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  unfold ternaryDigit
  simp

theorem ternaryDigit_one (k : Fin 81) :
    ternaryDigit k 1 =
      ⟨(k.val / 9) % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  unfold ternaryDigit
  simp

theorem ternaryDigit_two (k : Fin 81) :
    ternaryDigit k 2 =
      ⟨(k.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  unfold ternaryDigit
  simp

theorem ternaryDigit_three (k : Fin 81) :
    ternaryDigit k 3 =
      ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  unfold ternaryDigit
  have hv : (3 : Fin 4).val = 3 := by decide
  simp [hv]

/-- The encoding and decoding of ternary reads are mutually inverse. -/
theorem IT1_read_count : T_IT1_read_count_stmt := by
  constructor
  · intro r
    funext i
    apply Fin.ext
    have h0 : (r 0).val < 3 := (r 0).isLt
    have h1 : (r 1).val < 3 := (r 1).isLt
    have h2 : (r 2).val < 3 := (r 2).isLt
    have h3 : (r 3).val < 3 := (r 3).isLt
    have hi : i.val < 4 := i.isLt
    by_cases hi0 : i.val = 0
    · have hie : i = 0 := Fin.ext hi0
      rw [hie]
      unfold ternaryReadDec
      rw [ternaryDigit_zero]
      unfold ternaryReadEnc
      change ((((r 0).val * 27 + (r 1).val * 9 + (r 2).val * 3 + (r 3).val) / 27) % 3)
        = (r 0).val
      omega
    · by_cases hi1 : i.val = 1
      · have hie : i = 1 := Fin.ext hi1
        rw [hie]
        unfold ternaryReadDec
        rw [ternaryDigit_one]
        unfold ternaryReadEnc
        change ((((r 0).val * 27 + (r 1).val * 9 + (r 2).val * 3 + (r 3).val) / 9) % 3)
          = (r 1).val
        omega
      · by_cases hi2 : i.val = 2
        · have hie : i = 2 := Fin.ext hi2
          rw [hie]
          unfold ternaryReadDec
          rw [ternaryDigit_two]
          unfold ternaryReadEnc
          change ((((r 0).val * 27 + (r 1).val * 9 + (r 2).val * 3 + (r 3).val) / 3) % 3)
            = (r 2).val
          omega
        · have hi3 : i.val = 3 := by omega
          have hie : i = 3 := Fin.ext hi3
          rw [hie]
          unfold ternaryReadDec
          rw [ternaryDigit_three]
          unfold ternaryReadEnc
          change (((r 0).val * 27 + (r 1).val * 9 + (r 2).val * 3 + (r 3).val) % 3)
            = (r 3).val
          omega
  · constructor
    · intro k
      apply Fin.ext
      unfold ternaryReadEnc ternaryReadDec
      change (ternaryDigit k 0).val * 27 + (ternaryDigit k 1).val * 9
        + (ternaryDigit k 2).val * 3 + (ternaryDigit k 3).val = k.val
      have hd0 : (ternaryDigit k 0).val = (k.val / 27) % 3 := by
        rw [ternaryDigit_zero]
      have hd1 : (ternaryDigit k 1).val = (k.val / 9) % 3 := by
        rw [ternaryDigit_one]
      have hd2 : (ternaryDigit k 2).val = (k.val / 3) % 3 := by
        rw [ternaryDigit_two]
      have hd3 : (ternaryDigit k 3).val = k.val % 3 := by
        rw [ternaryDigit_three]
      rw [hd0, hd1, hd2, hd3]
      have hk : k.val < 81 := k.isLt
      omega
    · decide

/-- Equal boundary signatures are read identically by every ternary read. -/
theorem IT1_read_relativity : T_IT1_read_relativity_stmt := by
  intro sigPhoton sigGluon hEq r
  constructor
  · rw [hEq]
  · unfold ReadDistinguishes
    rw [hEq]
    intro h
    exact h rfl

/-! ## Kinematic pings -/

/-- Velocity vanishes exactly when the two-ping shift does. -/
theorem IT1_ping_kinematics : T_IT1_ping_kinematics_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      have hnum := (qEq_zero_iff (velRead p)).mp h
      unfold velRead qMul qHalf at hnum
      change 1 * (velShift p).num = 0 at hnum
      have hz : (velShift p).num = 0 := by omega
      exact (qEq_zero_iff (velShift p)).mpr hz
    · intro h
      have hzero : qEq (qMul qHalf (velShift p)) qZero :=
        qEq_trans (qEq_congr_mul (qEq_refl qHalf) h) (qMul_zero qHalf)
      exact hzero
  · intro p
    refine ⟨qEq_refl _, ?_, ?_⟩
    · let env : Nat → RatV3 := fun i =>
        if i = 0 then p.xMinus else if i = 1 then p.xMid else p.xPlus
      have h := qRing_eq env
        (rrA (rrS (rrV 2) (rrV 1)) (rrS (rrV 0) (rrV 1)))
        (rrS (rrA (rrV 2) (rrV 0)) (rrM (rrC 2) (rrV 1))) (by rfl)
      exact h
    · let env : Nat → RatV3 := fun i =>
        if i = 0 then p.xMinus else if i = 1 then p.xMid else p.xPlus
      have h := qRing_eq env
        (rrA (rrS (rrV 2) (rrV 1)) (rrS (rrV 0) (rrV 1)))
        (rrA (rrS (rrV 0) (rrV 1)) (rrS (rrV 2) (rrV 1))) (by rfl)
      exact h
  · intro p
    exact qEq_refl p.x

/-! ## Trivalent boundary star tuning and interior regrouping -/

/-- Two-step arm telescoping: subdividing an arm preserves its flux. -/
theorem armFlux_telescope (b t m : RatV3) :
    qEq (qAdd (armFlux b t) (armFlux t m)) (armFlux b m) := by
  let env : Nat → RatV3 := fun i =>
    if i = 0 then qHalf else if i = 1 then b else if i = 2 then t else m
  unfold armFlux BO0.vFlux
  exact qRing_eq env
    (rrA (rrM (rrV 0) (rrS (rrV 1) (rrV 2)))
      (rrM (rrV 0) (rrS (rrV 2) (rrV 3))))
    (rrM (rrV 0) (rrS (rrV 1) (rrV 3))) (by rfl)

/-- The tuned trivalent star flux vanishes. -/
theorem starFlux_tuned_zero (b0 b1 b2 : RatV3) :
    qEq (starFlux b0 b1 b2 (tunedInterior b0 b1 b2)) qZero := by
  let S : RatV3 := qAdd b0 (qAdd b1 b2)
  let env : Nat → RatV3 := fun i =>
    if i = 0 then qHalf else if i = 1 then b0
    else if i = 2 then b1 else if i = 3 then b2
    else if i = 4 then qThree else qThird
  -- starFlux unfolds to qHalf * ((b0 - m) + ((b1 - m) + (b2 - m)))
  have hstar : qEq (starFlux b0 b1 b2 (tunedInterior b0 b1 b2))
      (qMul qHalf (qSub S (qMul qThree (tunedInterior b0 b1 b2)))) := by
    unfold starFlux armFlux BO0.vFlux tunedInterior
    exact qRing_eq env
      (rrA (rrM (rrV 0) (rrS (rrV 1) (rrM (rrV 5) (rrA (rrV 1) (rrA (rrV 2) (rrV 3))))))
        (rrA (rrM (rrV 0) (rrS (rrV 2) (rrM (rrV 5) (rrA (rrV 1) (rrA (rrV 2) (rrV 3))))))
          (rrM (rrV 0) (rrS (rrV 3) (rrM (rrV 5) (rrA (rrV 1) (rrA (rrV 2) (rrV 3))))))))
      (rrM (rrV 0) (rrS (rrA (rrV 1) (rrA (rrV 2) (rrV 3)))
        (rrM (rrC 3) (rrM (rrV 5) (rrA (rrV 1) (rrA (rrV 2) (rrV 3))))))) (by rfl)
  have hthree : qEq (qMul qThree (tunedInterior b0 b1 b2)) S := by
    unfold tunedInterior
    exact qMul_cancel_scale qThree qThird (by decide) S
  have hzero : qEq (qSub S (qMul qThree (tunedInterior b0 b1 b2))) qZero := by
    refine qEq_trans (qEq_congr_sub (qEq_refl S) hthree) ?_
    let env2 : Nat → RatV3 := fun i => if i = 0 then S else qZero
    exact qRing_eq env2 (rrS (rrV 0) (rrV 0)) (rrC 0) (by rfl)
  refine qEq_trans hstar ?_
  exact qEq_trans (qEq_congr_mul (qEq_refl qHalf) hzero) (qMul_zero qHalf)

/-- Subdividing one arm leaves the star flux unchanged. -/
theorem starFlux_subdivide (b0 b1 b2 interior t : RatV3) :
    qEq (starFluxSubdiv b0 b1 b2 interior t)
      (starFlux b0 b1 b2 interior) := by
  unfold starFluxSubdiv starFlux subdivArm
  exact qEq_congr_add (armFlux_telescope b0 t interior) (qEq_refl _)

/-- The star flux is associative in its three arms. -/
theorem starFlux_assoc (b0 b1 b2 interior : RatV3) :
    qEq (starFlux b0 b1 b2 interior)
      (qAdd (qAdd (armFlux b0 interior) (armFlux b1 interior))
        (armFlux b2 interior)) := by
  unfold starFlux
  exact qEq_symm (qAdd_assoc (armFlux b0 interior) (armFlux b1 interior)
    (armFlux b2 interior))

/-- Boundary triple tuning and interior regrouping on the trivalent star. -/
theorem IT1_graph_tuning : T_IT1_graph_tuning_stmt := by
  exact ⟨starFlux_tuned_zero, starFlux_subdivide, starFlux_assoc⟩

end IT1

end Qubiticks