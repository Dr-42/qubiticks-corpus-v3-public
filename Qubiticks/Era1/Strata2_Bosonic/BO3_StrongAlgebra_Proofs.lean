import Qubiticks.Era1.Strata2_Bosonic.BO3_StrongAlgebra_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO3_StrongAlgebra_CurvatureSplit_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.3 — PROOFS.

All finite identities below are closed decisions over the exact Q(sqrt3) pair
arithmetic of the specification.  The closed matrix identities are proved in the
kernel; the f and d tables are extended directly from the probe values, so their
symmetry and probe checks reduce immediately.  The insertions into the 8 by 8
adjoint sums use the zero-aware branch of the arithmetic, which keeps the closed
denominators in the small 2 and 3 factors and avoids expansion of empty products.
The statements not proved here remain as ..._stmt propositions in the spec.
-/

namespace Qubiticks.BO3

open Qubiticks

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Q(sqrt3) arithmetic sanity -/

theorem q3_sqrt3_sq : q3Eq (q3Mul q3Sqrt3 q3Sqrt3) q3Three := by decide

theorem q3_sqrt3_conj :
    q3Eq (q3Mul (q3Add q3One q3Sqrt3) (q3Sub q3One q3Sqrt3)) (q3OfInt (-2)) := by
  decide

theorem q3_half_half : q3Eq (q3Mul q3Half q3Two) q3One := by decide

/-! ## Structure constants: symmetry and probe values -/

theorem T_BO_3_0_f_antisymm : T_BO_3_0_f_antisymm_stmt := by
  constructor <;> decide

theorem T_BO_3_0_d_symm : T_BO_3_0_d_symm_stmt := by
  constructor <;> decide

theorem T_BO_3_0_f_probes : T_BO_3_0_f_probes_stmt := by decide

theorem T_BO_3_0_d_probes : T_BO_3_0_d_probes_stmt := by decide

/-! ## Fundamental commutator and quadratic Casimirs -/

theorem T_BO_3_1_fundamental_comm : T_BO_3_1_fundamental_comm_stmt := by decide

theorem T_BO_3_1_C2_3 : T_BO_3_1_C2_3_stmt := by decide

theorem T_BO_3_1_C2_8 : T_BO_3_1_C2_8_stmt := by decide

theorem T_BO_3_1_C3_3 : T_BO_3_1_C3_3_stmt := by decide

/-! ## Root and Cartan split and the f contraction -/

theorem T_BO_3_2_root_offdiag : T_BO_3_2_root_offdiag_stmt := by decide

theorem T_BO_3_2_cartan_diag : T_BO_3_2_cartan_diag_stmt := by decide

theorem T_BO_3_2_cartan_comm : T_BO_3_2_cartan_comm_stmt := by
  constructor <;> decide

theorem T_BO_3_2_layer1_gluon : T_BO_3_2_layer1_gluon_stmt := by decide

theorem T_BO_3_2_f2 : T_BO_3_2_f2_stmt := by decide

theorem T_BO_3_2_f2_split : T_BO_3_2_f2_split_stmt := by
  constructor
  · decide
  constructor <;> decide

theorem T_BO_3_2_C2_split : T_BO_3_2_C2_split_stmt := by
  constructor <;> decide

/-! ## Hadronic singlets: baryon and meson -/

theorem T_BO_3_3_baryon_01 : T_BO_3_3_baryon_01_stmt := by
  constructor
  · decide
  constructor <;> decide

theorem T_BO_3_3_baryon_02 : T_BO_3_3_baryon_02_stmt := by
  constructor
  · decide
  constructor <;> decide

theorem T_BO_3_3_baryon_12 : T_BO_3_3_baryon_12_stmt := by
  constructor
  · decide
  constructor <;> decide

theorem T_BO_3_3_baryon_total : T_BO_3_3_baryon_total_stmt := by decide

theorem T_BO_3_3_meson_pair : T_BO_3_3_meson_pair_stmt := by decide

theorem T_BO_3_3_ratio_pair : T_BO_3_3_ratio_pair_stmt := by decide

theorem T_BO_3_3_ratio_total : T_BO_3_3_ratio_total_stmt := by decide

end Qubiticks.BO3
