import Qubiticks.Era0.Strata1_Qubitic.QB0_FramesExt_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 4: the arithmetic of the split.

Everything in T.QB.0.4 except the twist orbit is a statement about shares, so each
one unfolds the share constructors to their integer cross products and closes with
the linear decision procedure.

The one statement that would be quadratic is the exclusive half window: it compares
one minus eps with eps, and both sides carry the denominator eps.den.  Rather than
cancel that denominator, the proof adds eps to both sides and uses the group laws
of the share line, which are already available and carry no division at all.
-/

namespace Qubiticks

namespace QB0

/-! ### The vector shares of the three reference states -/

theorem qb0_gRe_pV_PiR : qEq (gRe (pV (mScale gThird PiR))) qZero := T_BT_3_3_pV_PiR.1

theorem qb0_gRe_pV_PiV : qEq (gRe (pV PiV)) qOne := T_BT_3_3_pV_PiV.1

theorem qb0_gRe_pV_rho_circ : qEq (gRe (pV rho_circ)) qQuarter := T_BT_3_3_pV_rho_circ.1

/-! ### The two share identities behind the half window -/

/-- One minus eps plus eps is one: the share group laws, no division. -/
theorem qb0_sub_one_add (eps : RatV3) : qEq (qAdd (qSub qOne eps) eps) qOne :=
  qEq_trans (qAdd_assoc qOne (qNeg eps) eps)
    (qEq_trans (qEq_congr_add (qEq_refl qOne)
      (qEq_trans (qAdd_comm (qNeg eps) eps) (qAdd_neg eps)))
      (qAdd_zero qOne))

/-- A half plus a half is one. -/
theorem qb0_half_add_half : qEq (qAdd qHalf qHalf) qOne := by decide

/-! ### The half window is exclusive

If one minus eps is at most eps then eps is at least a half, so eps below a half
excludes it.  The proof is the ordered group argument: add eps and a half to the
inequality one minus eps at most eps, and the two halves collapse to one. -/

theorem qb0_half_excl (eps : RatV3) (h1 : qLe (qSub qOne eps) eps) (h2 : qLt eps qHalf) :
    False := by
  have hA : qLt (qSub qOne eps) qHalf := qLt_of_qLe_of_qLt (qSub qOne eps) eps qHalf h1 h2
  have hB : qLt (qAdd (qSub qOne eps) eps) (qAdd qHalf eps) := qAdd_qLt _ _ eps hA
  have hC : qLt (qAdd eps qHalf) (qAdd qHalf qHalf) := qAdd_qLt eps qHalf qHalf h2
  have hB' : qLt qOne (qAdd eps qHalf) :=
    (qLt_congr (qb0_sub_one_add eps) (qAdd_comm qHalf eps)).mp hB
  have hC' : qLt (qAdd eps qHalf) qOne :=
    (qLt_congr (qEq_refl _) qb0_half_add_half).mp hC
  exact absurd (qLt_trans qOne (qAdd eps qHalf) qOne hB' hC') (qLt_irrefl qOne)

/-! ### The identity direction is not a rational multiple of the signature direction

The two diagonal entries of the identity direction are one and the three diagonal
entries of the signature direction are one, so a rational multiple that reproduced
the identity direction would have to be zero there.  One entry against the other
is a share contradiction between two literals. -/

theorem qb0_E0_00 : gEq (E0 0 0) gOne := by decide

theorem qb0_E0_11 : gEq (E0 1 1) gOne := by decide

theorem qb0_Sigma_00 : gEq (Sigma_op 0 0) gOne := by decide

theorem qb0_Sigma_11 : gEq (Sigma_op 1 1) (gNeg gOne) := by decide

/-- One is not minus one on the share line. -/
theorem qb0_one_ne_neg_one : ¬ qEq qOne (qNeg qOne) := by decide

/-- The identity direction is not a rational multiple of the signature direction.

The signature direction carries plus one in the first diagonal entry and minus one
in the second, while the identity direction carries plus one in both.  A single
rational multiplier would therefore have to be plus one and minus one at once. -/
theorem T_QB_0_2_E0_ne_Sigma : T_QB_0_2_E0_ne_Sigma_stmt := by
  rintro ⟨c, hne, h⟩
  have hm0 : gEq ((mScale (gOfRat c) Sigma_op) 0 0) (gMul (gOfRat c) gOne) := by
    show gEq (gMul (gOfRat c) (Sigma_op 0 0)) (gMul (gOfRat c) gOne)
    exact bt3_gMul_congr (bt3_gEq_refl (gOfRat c)) qb0_Sigma_00
  have hm1 : gEq ((mScale (gOfRat c) Sigma_op) 1 1) (gMul (gOfRat c) (gNeg gOne)) := by
    show gEq (gMul (gOfRat c) (Sigma_op 1 1)) (gMul (gOfRat c) (gNeg gOne))
    exact bt3_gMul_congr (bt3_gEq_refl (gOfRat c)) qb0_Sigma_11
  have h0 : gEq gOne (gMul (gOfRat c) gOne) :=
    bt3_gEq_trans (bt3_gEq_symm qb0_E0_00) (bt3_gEq_trans (h 0 0) hm0)
  have h1 : gEq gOne (gMul (gOfRat c) (gNeg gOne)) :=
    bt3_gEq_trans (bt3_gEq_symm qb0_E0_11) (bt3_gEq_trans (h 1 1) hm1)
  have cq : qEq qOne c := qEq_trans h0.1 (bt3_gMul_one_r (gOfRat c)).1
  have cn : qEq qOne (qNeg c) := qEq_trans h1.1 (bt3_gMul_neg_one_r (gOfRat c)).1
  exact qb0_one_ne_neg_one
    (qEq_symm (qEq_trans (qEq_trans (qEq_congr_neg cn) (qNeg_neg c)) (qEq_symm cq)))

/-! ### The phase indicators -/

/-- The pair phase is the bit zero exactly on the low window. -/
theorem pairPhase_isZero (eps : RatV3) (rho : Mat4) :
    pairPhase eps rho = A2.zero ↔ qLeB (gRe (pV rho)) eps = true := by
  unfold pairPhase
  cases hb : qLeB (gRe (pV rho)) eps
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The pair phase is the bit one exactly off the low window. -/
theorem pairPhase_isOne (eps : RatV3) (rho : Mat4) :
    pairPhase eps rho = A2.one ↔ qLeB (gRe (pV rho)) eps = false := by
  unfold pairPhase
  cases hb : qLeB (gRe (pV rho)) eps
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ### T.QB.0.4 — the split, the window and the phase -/

/-- The two extremes of the window are attained. -/
theorem T_QB_0_4_extremes : T_QB_0_4_extremes_stmt := by
  unfold T_QB_0_4_extremes_stmt IsRealPair
  intro eps h0 h1
  constructor
  · exact Or.inl ((qLe_congr qb0_gRe_pV_PiR (qEq_refl eps)).mpr h0)
  · refine Or.inr ((qLe_congr (qEq_refl (qSub qOne eps)) qb0_gRe_pV_PiV).mpr ?_)
    show qLe (qSub qOne eps) qOne
    dsimp only [qLe, qSub, qAdd, qNeg, qOne, qZero] at h0 ⊢
    rw [Nat.one_mul]
    omega

/-- The circular state is virtual exactly below the quarter threshold. -/
theorem T_QB_0_4_threshold : T_QB_0_4_threshold_stmt := by
  unfold T_QB_0_4_threshold_stmt IsVirtualPair IsRealPair
  intro eps h0 h1
  constructor
  · intro hv
    have hnle : ¬ qLe qQuarter eps := by
      intro hge
      exact hv (Or.inl ((qLe_congr qb0_gRe_pV_rho_circ (qEq_refl eps)).mpr hge))
    show qLt eps qQuarter
    dsimp only [qLe, qLt, qQuarter] at hnle ⊢
    omega
  · intro hlt hrv
    rcases hrv with hA | hB
    · have hge : qLe qQuarter eps := (qLe_congr qb0_gRe_pV_rho_circ (qEq_refl eps)).mp hA
      dsimp only [qLe, qLt, qQuarter] at hge hlt
      omega
    · have hge : qLe (qSub qOne eps) qQuarter :=
        (qLe_congr (qEq_refl (qSub qOne eps)) qb0_gRe_pV_rho_circ).mp hB
      dsimp only [qLe, qLt, qSub, qAdd, qNeg, qOne, qQuarter] at hge hlt
      rw [Nat.one_mul] at hge
      omega

/-- Below the quarter threshold the two windows are separated by the whole
interval between them. -/
theorem T_QB_0_4_window : T_QB_0_4_window_stmt := by
  unfold T_QB_0_4_window_stmt
  intro eps hlt
  constructor
  · dsimp only [qLt, qHalf, qQuarter] at hlt ⊢
    omega
  · show qLt qHalf (qSub qOne eps)
    dsimp only [qLt, qSub, qAdd, qNeg, qHalf, qQuarter, qOne] at hlt ⊢
    rw [Nat.one_mul]
    omega

/-- The pair phase takes exactly the two shares zero and one, and it is zero
exactly on the low window. -/
theorem T_QB_0_4_phase : T_QB_0_4_phase_stmt := by
  unfold T_QB_0_4_phase_stmt
  constructor
  · intro eps h0 hlt
    have hPiR : qLeB (gRe (pV (mScale gThird PiR))) eps = true :=
      (qLeB_iff _ _).mpr ((qLe_congr qb0_gRe_pV_PiR (qEq_refl eps)).mpr h0)
    have hPiV : qLeB (gRe (pV PiV)) eps = false := by
      cases hb : qLeB (gRe (pV PiV)) eps
      · rfl
      · exfalso
        have hge : qLe qOne eps :=
          (qLe_congr qb0_gRe_pV_PiV (qEq_refl eps)).mp ((qLeB_iff _ _).mp hb)
        dsimp only [qLe, qLt, qOne, qQuarter] at hge hlt
        omega
    have e1 : pairPhase eps (mScale gThird PiR) = A2.zero := (pairPhase_isZero eps _).mpr hPiR
    have e2 : A2.sigma (pairPhase eps (mScale gThird PiR)) = 1 := by rw [e1]; rfl
    have e3 : pairPhase eps PiV = A2.one := (pairPhase_isOne eps _).mpr hPiV
    have e4 : A2.sigma (pairPhase eps PiV) = -1 := by rw [e3]; rfl
    exact ⟨e1, e2, e3, e4⟩
  · intro eps rho hlt hreal
    constructor
    · constructor
      · intro hz
        exact (qLeB_iff _ _).mp ((pairPhase_isZero eps rho).mp hz)
      · intro hx
        exact (pairPhase_isZero eps rho).mpr ((qLeB_iff _ _).mpr hx)
    · constructor
      · intro ho
        have hnf : qLeB (gRe (pV rho)) eps = false := (pairPhase_isOne eps rho).mp ho
        have hnq : ¬ qLe (gRe (pV rho)) eps := by
          intro hq
          have htrue : qLeB (gRe (pV rho)) eps = true := (qLeB_iff _ _).mpr hq
          rw [htrue] at hnf
          exact absurd hnf (by decide)
        rcases hreal with hA | hB
        · exact absurd hA hnq
        · exact hB
      · intro hB
        have hnf : qLeB (gRe (pV rho)) eps = false := by
          cases hb : qLeB (gRe (pV rho)) eps
          · rfl
          · exfalso
            exact qb0_half_excl eps (qLe_trans _ _ _ hB ((qLeB_iff _ _).mp hb)) hlt
        exact (pairPhase_isOne eps rho).mpr hnf

/-- The degree ceiling and the pair-sharing overflow. -/
theorem T_QB_0_4_ceiling : T_QB_0_4_ceiling_stmt := by
  unfold T_QB_0_4_ceiling_stmt
  constructor
  · intro n
    show D_tau n ≤ 16 ↔ n ≤ 3
    exact T_BT_1_2_iff n
  · intro d h2 h4
    have h5 : 5 ≤ 2 * d + 1 := by omega
    have hpow : 32 ≤ 2 ^ (2 * d + 1) := by
      have hp := pow2_mono h5
      simpa using hp
    unfold O D_tau
    omega

end QB0

end Qubiticks
