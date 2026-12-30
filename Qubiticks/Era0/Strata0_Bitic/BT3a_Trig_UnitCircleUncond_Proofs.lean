import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_UnitCircle_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Uncond2_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: T_BT_3_2_unit_circle and T_BT_3_2_hom, discharged.

The two assemblies take the sine Lipschitz halves as hypotheses; they are theorems of the library now,
so both cut-level statements hold with no hypotheses left.
-/

namespace Qubiticks

/-- T.BT.3.2 (2): the phase exponential has unit norm square on the window. -/
theorem T_BT_3_2_unit_circle (theta : Cut) : T_BT_3_2_unit_circle_stmt theta :=
  btl11_unit_circle btl8_lip_sin btl8_sin_lip_up theta

/-- T.BT.3.2 (3): on the smaller window the phase exponential is additive. -/
theorem T_BT_3_2_hom (theta phi : Cut) : T_BT_3_2_hom_stmt theta phi :=
  btl11_hom btl8_lip_sin btl8_sin_lip_up theta phi

end Qubiticks
