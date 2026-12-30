import Qubiticks.Era1.Strata3_Leptonic.LP4b_CutCeilings_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.4b — PROOFS: the cut positivity ceilings.

The three tilt arguments are rational shares, so `cosRatCut a` is already exact and
the committed truncation family brackets it by two rationals.  Squaring preserves the
bracket because both endpoints are positive, and the ceiling itself is then an
integer-cleared inequality between rationals.  The reactor bracket lives entirely at
the rational level.

Nothing here decides the sign of a cut-level proposition: the only cut reasoning is
`cMul` collapsed onto `cMulNonneg` on the non-negative quadrant, and the
non-negativity of `cosRatCut a` is inherited from its lower bracketing share.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace LP4b

open Qubiticks
open Qubiticks.QB1CutOrder

/-! ## A. the truncation endpoints are positive -/

theorem cosLo_l_pos : qLt qZero (cosLo xL) := by
  unfold cosLo xL cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem cosHi_l_pos : qLt qZero (cosHi xL) := by
  unfold cosHi xL cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem cosLo_d_pos : qLt qZero (cosLo xD) := by
  unfold cosLo xD cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem cosHi_d_pos : qLt qZero (cosHi xD) := by
  unfold cosHi xD cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem cosLo_u_pos : qLt qZero (cosLo xU) := by
  unfold cosLo xU cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem cosHi_u_pos : qLt qZero (cosHi xU) := by
  unfold cosHi xU cosSum bt3CosTerm bt3AltSign bt3ThetaSqPow bt3InvFact
  decide

theorem xL_sq_le : qLe (qMul xL xL) (qOfInt (16 : Int)) := by
  unfold xL; decide

theorem xD_sq_le : qLe (qMul xD xD) (qOfInt (16 : Int)) := by
  unfold xD; decide

theorem xU_sq_le : qLe (qMul xU xU) (qOfInt (16 : Int)) := by
  unfold xU; decide

/-! ## B. the square bracket transport -/

/-- The cosine cut at a rational argument is non-negative whenever its lower
truncation is positive. -/
theorem cosRatCut_nonneg (a : RatV3) (hp : qLt qZero (cosLo a)) :
    cLe zero (cosRatCut a) := by
  have hlo : cLe (ofRat (cosLo a)) (cosRatCut a) := btsr_cos_low 1 a
  intro q hq
  unfold cosLo at hp
  exact hlo q (bt2_qLt_trans hq hp)

/-- The square of the cosine cut is bounded below by the square of the lower
truncation, and above by the square of the upper truncation. -/
theorem cosSq_bracket (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int)))
    (hp : qLt qZero (cosLo a)) (hq : qLt qZero (cosHi a)) :
    cLe (ofRat (qMul (cosLo a) (cosLo a))) (cosSq a) ∧
    cLe (cosSq a) (ofRat (qMul (cosHi a) (cosHi a))) := by
  have hre : IsReal (cosRatCut a) := btsr_cos_isReal a h16
  have hnn : cLe zero (cosRatCut a) := cosRatCut_nonneg a hp
  have hquad : cEq (cMul (cosRatCut a) (cosRatCut a))
      (cMulNonneg (cosRatCut a) (cosRatCut a)) :=
    qco_cMul_eq_cMulNonneg hre hre hnn hnn
  have hlo : cLe (ofRat (cosLo a)) (cosRatCut a) := btsr_cos_low 1 a
  have hhi : cLe (cosRatCut a) (ofRat (cosHi a)) := btsr_cos_high 1 a h16
  have hp0 : qLe qZero (cosLo a) := bt2m_qLe_of_lt hp
  have hq0 : qLe qZero (cosHi a) := bt2m_qLe_of_lt hq
  constructor
  · have h1 : cLe (cMulNonneg (ofRat (cosLo a)) (ofRat (cosLo a)))
        (cMulNonneg (cosRatCut a) (cosRatCut a)) := bt2m_cMulNonneg_mono hlo hlo
    have h2 : cEq (cMulNonneg (ofRat (cosLo a)) (ofRat (cosLo a)))
        (ofRat (qMul (cosLo a) (cosLo a))) := bt2m_cMulNonneg_ofRat hp0 hp0
    intro r hr
    exact (hquad r).mpr (h1 r ((h2 r).mpr hr))
  · have h1 : cLe (cMulNonneg (cosRatCut a) (cosRatCut a))
        (cMulNonneg (ofRat (cosHi a)) (ofRat (cosHi a))) := bt2m_cMulNonneg_mono hhi hhi
    have h2 : cEq (cMulNonneg (ofRat (cosHi a)) (ofRat (cosHi a)))
        (ofRat (qMul (cosHi a) (cosHi a))) := bt2m_cMulNonneg_ofRat hq0 hq0
    intro r hr
    exact (h2 r).mp (h1 r ((hquad r).mp hr))

/-! ## C. the ceilings -/

theorem LP4b_tilt_l_ceiling : LP4b_tilt_l_ceiling_stmt := by
  obtain ⟨hlo, hhi⟩ := cosSq_bracket xL xL_sq_le cosLo_l_pos cosHi_l_pos
  refine ⟨hlo, hhi, ?_, ?_⟩
  · simp only [cosHi, cosLo, xL, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide
  · simp only [cosHi, cosLo, xL, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide

theorem LP4b_tilt_d_ceiling : LP4b_tilt_d_ceiling_stmt := by
  obtain ⟨hlo, hhi⟩ := cosSq_bracket xD xD_sq_le cosLo_d_pos cosHi_d_pos
  refine ⟨hlo, hhi, ?_, ?_⟩
  · simp only [cosHi, cosLo, xD, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide
  · simp only [cosHi, cosLo, xD, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide

theorem LP4b_tilt_u_ceiling : LP4b_tilt_u_ceiling_stmt := by
  obtain ⟨hlo, hhi⟩ := cosSq_bracket xU xU_sq_le cosLo_u_pos cosHi_u_pos
  refine ⟨hlo, hhi, ?_, ?_⟩
  · simp only [cosHi, cosLo, xU, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide
  · simp only [cosHi, cosLo, xU, cosSum, bt3CosTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide

theorem LP4b_reactor_bracket : LP4b_reactor_bracket_stmt := by
  refine ⟨?_, ?_⟩
  · simp only [sinHalfSqLo, xR, sinSum, bt3SinTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide
  · simp only [sinHalfSqHi, xR, sinSum, bt3SinTerm, bt3AltSign, bt3ThetaSqPow, bt3InvFact]
    decide

end LP4b

end Qubiticks
