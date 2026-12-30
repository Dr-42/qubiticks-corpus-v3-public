import Qubiticks.Era1.Strata2_Bosonic.BO11_LorentzHelixAndCarrierResolvents_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.11 — PROOFS.

The Lorentz helix, the spectral split and the checkpoint traces are closed
integer, rational or natural-number identities; each closes by one closed
`decide` over the opened definitions.  The four universal resolvent and recoil
identities are polynomial consequences of their definitions; each is proved
division-free through the RingKit reflection `qRing_eq`, never dividing by a
symbolic share.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace BO11

open Qubiticks
open Qubiticks.RingKit

/-! ## A. the F_core Lorentz helix -/

/-- The `F_core` Lorentz helix: the addition to `S_core - D_diag`, the exact
`so(3,1)` invariance, the symmetric companion, the fourth powers, the two
invariant planes and the generation-one protection. -/
theorem BO11_fcore_so31_lorentz_helix :
    BO11_fcore_so31_lorentz_helix_stmt := by
  unfold BO11_fcore_so31_lorentz_helix_stmt
  unfold so31X so31Y so31I vb1 vb2 vr1 vr2 so31Dot
  unfold BO9.f0 BO9.f1 BO9.f2 BO9.f3 BO9.SCore BO9.DDiag
  unfold BO9.mul4 BO9.tr4T BO9.mv4 BO9.cm4
  decide

/-! ## B. the universal 25D to 26D resolvent and recoil -/

/-- The cleared full `25D -> 26D` luminous resolvent identity for every share
`g`. -/
theorem bo11_res26_full (g : RatV3) : res26FullEq g := by
  unfold res26FullEq
  exact qRing_eq (fun _ => g)
    (RExpr.add
      (RExpr.add
        (RExpr.add
          (RExpr.neg (RExpr.mul (RExpr.const 12)
            (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
              (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 25))
                (RExpr.add (RExpr.var 0) (RExpr.const 26))))))
          (RExpr.mul (RExpr.const 13)
            (RExpr.mul (RExpr.var 0)
              (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 25))
                (RExpr.add (RExpr.var 0) (RExpr.const 26))))))
        (RExpr.neg (RExpr.mul (RExpr.const 13)
          (RExpr.mul (RExpr.var 0)
            (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
              (RExpr.add (RExpr.var 0) (RExpr.const 26)))))))
      (RExpr.mul (RExpr.const 12)
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
            (RExpr.add (RExpr.var 0) (RExpr.const 25))))))
    (RExpr.neg (RExpr.const 7800)) rfl

/-- The cleared finite `25D -> 26D` radiative resolvent identity for every share
`g`. -/
theorem bo11_res26_finite (g : RatV3) : res26FiniteEq g := by
  unfold res26FiniteEq
  exact qRing_eq (fun _ => g)
    (RExpr.add
      (RExpr.sub
        (RExpr.mul (RExpr.const 13)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 25))
            (RExpr.add (RExpr.var 0) (RExpr.const 26))))
        (RExpr.mul (RExpr.const 13)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
            (RExpr.add (RExpr.var 0) (RExpr.const 26)))))
      (RExpr.mul (RExpr.const 12)
        (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 1))
          (RExpr.add (RExpr.var 0) (RExpr.const 25)))))
    (RExpr.mul (RExpr.const 12)
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.const 52) (RExpr.var 0)))
        (RExpr.const 701))) rfl

/-- The cleared full `D+` gateway recoil identity for every share `g`. -/
theorem bo11_recoil_full (g : RatV3) : recoilFullEq g := by
  unfold recoilFullEq
  exact qRing_eq (fun _ => g)
    (RExpr.add
      (RExpr.add
        (RExpr.neg (RExpr.mul
          (RExpr.add (RExpr.var 0) (RExpr.const 25))
          (RExpr.add (RExpr.var 0) (RExpr.const 26))))
        (RExpr.mul (RExpr.const 625)
          (RExpr.mul (RExpr.var 0)
            (RExpr.add (RExpr.var 0) (RExpr.const 25)))))
      (RExpr.neg (RExpr.mul (RExpr.const 624)
        (RExpr.mul (RExpr.var 0)
          (RExpr.add (RExpr.var 0) (RExpr.const 26))))))
    (RExpr.neg (RExpr.mul (RExpr.const 650)
      (RExpr.add (RExpr.var 0) (RExpr.const 1)))) rfl

/-- The cleared finite `D+` gateway recoil identity for every share `g`. -/
theorem bo11_recoil_finite (g : RatV3) : recoilFiniteEq g := by
  unfold recoilFiniteEq
  exact qRing_eq (fun _ => g)
    (RExpr.sub
      (RExpr.mul (RExpr.const 625)
        (RExpr.add (RExpr.var 0) (RExpr.const 25)))
      (RExpr.mul (RExpr.const 624)
        (RExpr.add (RExpr.var 0) (RExpr.const 26))))
    (RExpr.sub (RExpr.var 0) (RExpr.const 599)) rfl

/-- The `25D -> 26D` spectral split and the universal resolvent. -/
theorem BO11_25d_to_26d_universal_resolvent :
    BO11_25d_to_26d_universal_resolvent_stmt := by
  unfold BO11_25d_to_26d_universal_resolvent_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro g
    exact bo11_res26_full g
  · intro g
    exact bo11_res26_finite g
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro g
    exact bo11_recoil_full g
  · intro g
    exact bo11_recoil_finite g

/-! ## C. the universal QCD distance-two twin -/

/-- The cleared full `G_17 -> G_25` QCD twin resolvent identity for every share
`g`. -/
theorem bo11_qcd_full (g : RatV3) : qcdFullEq g := by
  unfold qcdFullEq
  exact qRing_eq (fun _ => g)
    (RExpr.add
      (RExpr.add
        (RExpr.add
          (RExpr.neg (RExpr.mul (RExpr.const 72)
            (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 16))
              (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 17))
                (RExpr.add (RExpr.var 0) (RExpr.const 25))))))
          (RExpr.mul (RExpr.const 3400)
            (RExpr.mul (RExpr.var 0)
              (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 17))
                (RExpr.add (RExpr.var 0) (RExpr.const 25))))))
        (RExpr.mul (RExpr.const 272)
          (RExpr.mul (RExpr.var 0)
            (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 16))
              (RExpr.add (RExpr.var 0) (RExpr.const 17))))))
      (RExpr.neg (RExpr.mul (RExpr.const 3600)
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 16))
            (RExpr.add (RExpr.var 0) (RExpr.const 25)))))))
    (RExpr.neg (RExpr.const 489600)) rfl

/-- The cleared finite `G_17 -> G_25` QCD twin radiative shift for every share
`g`. -/
theorem bo11_qcd_finite (g : RatV3) : qcdFiniteEq g := by
  unfold qcdFiniteEq
  exact qRing_eq (fun _ => g)
    (RExpr.add
      (RExpr.add
        (RExpr.mul (RExpr.const 3400)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 17))
            (RExpr.add (RExpr.var 0) (RExpr.const 25))))
        (RExpr.mul (RExpr.const 272)
          (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 16))
            (RExpr.add (RExpr.var 0) (RExpr.const 17)))))
      (RExpr.neg (RExpr.mul (RExpr.const 3600)
        (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.const 16))
          (RExpr.add (RExpr.var 0) (RExpr.const 25))))))
    (RExpr.mul (RExpr.const 72)
      (RExpr.add
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.const 58) (RExpr.var 0)))
        (RExpr.const 1097))) rfl

/-- The universal QCD twin resolvent and the seven-checkpoint trace census. -/
theorem BO11_qcd_twin_resolvent_and_checkpoint_traces :
    BO11_qcd_twin_resolvent_and_checkpoint_traces_stmt := by
  unfold BO11_qcd_twin_resolvent_and_checkpoint_traces_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact bo11_qcd_full g
  · intro g
    exact bo11_qcd_finite g
  · decide

end BO11

end Qubiticks
