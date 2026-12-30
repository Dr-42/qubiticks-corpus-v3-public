import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec

/-!
Era 0 - Stratum 1 (Qubitic) - QB.14 - high-precision certificates: PROOFS.

Every assertion is a concrete integer cross-multiplication decided by the
kernel, or a committed `BT3a` cut lift (`btsr_cos_low` / `btsr_cos_high`).
Zero Mathlib, zero `qInv`, zero `Classical.choice`.
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB14

open Qubiticks

/-- The theta_e, theaLo window square bound for the cut lift. -/
private theorem theaLo_sq_le :
    qLe (qMul theaLo theaLo) (qOfInt (16 : Int)) := by decide

/-- The theta_e, theaHi window square bound for the cut lift. -/
private theorem theaHi_sq_le :
    qLe (qMul theaHi theaHi) (qOfInt (16 : Int)) := by decide

/-- The up lower tripod angle square bound. -/
private theorem au1Lo_sq_le :
    qLe (qMul au1Lo au1Lo) (qOfInt (16 : Int)) := by decide

/-- The up upper tripod angle square bound. -/
private theorem au1Hi_sq_le :
    qLe (qMul au1Hi au1Hi) (qOfInt (16 : Int)) := by decide

/-- The charm lower tripod angle square bound. -/
private theorem au2Lo_sq_le :
    qLe (qMul au2Lo au2Lo) (qOfInt (16 : Int)) := by decide

/-- The charm upper tripod angle square bound. -/
private theorem au2Hi_sq_le :
    qLe (qMul au2Hi au2Hi) (qOfInt (16 : Int)) := by decide

/-- **`T.QB.14.1`** Machin pi, artanh logs and the cleared inverse-alpha. -/
theorem QB14_machin_pi_and_artanh_logs :
    QB14_machin_pi_and_artanh_logs_stmt := by
  unfold QB14_machin_pi_and_artanh_logs_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- **`T.QB.14.2`** the electron epsilon and dressed inverse-alpha. -/
theorem QB14_eps_e_and_dressed_inv_alpha :
    QB14_eps_e_and_dressed_inv_alpha_stmt := by
  unfold QB14_eps_e_and_dressed_inv_alpha_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact btsr_cos_low 2 theaHi
  · exact btsr_cos_high 2 theaLo theaLo_sq_le

/-- **`T.QB.14.3`** sqrt three and the LP6 tripod roots. -/
theorem QB14_sqrt3_and_tripod_root_certificates :
    QB14_sqrt3_and_tripod_root_certificates_stmt := by
  unfold QB14_sqrt3_and_tripod_root_certificates_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact btsr_cos_low 2 au1Hi
  · exact btsr_cos_high 2 au1Lo au1Lo_sq_le
  · exact btsr_cos_low 2 au2Hi
  · exact btsr_cos_high 2 au2Lo au2Lo_sq_le

end QB14

end Qubiticks
