import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.7 — PROOFS.

The carrier-graph eigensystem is closed one node at a time, so no decision
procedure ever quantifies over a finite type; the polynomial optima close by the
reflective normaliser on integer coefficients.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace Qubiticks

namespace BO7

open Qubiticks
open Qubiticks.RingKit

theorem bo7_deg_match : degMatch := by
  unfold degMatch sum26 all26 adj cls cdeg degOf
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_zero : isEig 0 vOne := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vOne
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_lum : isEig 1 vLum := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vLum
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_em : isEig 16 vEm := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vEm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_s24 : isEig 24 vS24 := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vS24
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_f25 : isEig 25 vF25 := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vF25
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_mix25 : isEig 25 vMix25 := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vMix25
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bo7_eig_dp : isEig 26 vDp := by
  unfold isEig lap sum26 all26 adj cls cdeg degOf vDp
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem BO7_coset_bipartite_isospectral : BO7_coset_bipartite_isospectral_stmt := by
  unfold BO7_coset_bipartite_isospectral_stmt
  decide

theorem BO7_d4_janus_torus_and_born_square :
    BO7_d4_janus_torus_and_born_square_stmt := by
  unfold BO7_d4_janus_torus_and_born_square_stmt
  decide

theorem BO7_hydrogen_upper_cliff_tight : BO7_hydrogen_upper_cliff_tight_stmt := by
  unfold BO7_hydrogen_upper_cliff_tight_stmt
  decide

theorem BO7_thermodynamic_radiative_optima :
    BO7_thermodynamic_radiative_optima_stmt := by
  unfold BO7_thermodynamic_radiative_optima_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine qRing_eq (fun _ => x)
      (RExpr.sub (RExpr.const 1)
        (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0)
          (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))
                (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.const 1))) rfl
  · intro x
    refine qRing_eq (fun _ => x)
      (RExpr.sub (RExpr.const 4)
        (RExpr.mul (RExpr.const 27)
          (RExpr.mul (RExpr.var 0)
            (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0))
                       (RExpr.sub (RExpr.const 1) (RExpr.var 0))))))
      (RExpr.mul
        (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.const 1))
                  (RExpr.sub (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.const 1)))
        (RExpr.sub (RExpr.const 4) (RExpr.mul (RExpr.const 3) (RExpr.var 0)))) rfl
  · intro x
    refine qRing_eq (fun _ => x)
      (RExpr.sub (RExpr.const 27)
        (RExpr.mul (RExpr.const 256)
          (RExpr.mul (RExpr.var 0)
            (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0))
              (RExpr.mul (RExpr.sub (RExpr.const 1) (RExpr.var 0))
                         (RExpr.sub (RExpr.const 1) (RExpr.var 0)))))))
      (RExpr.mul
        (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 1))
                  (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 1)))
        (RExpr.add
          (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 5))
                    (RExpr.sub (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (RExpr.const 5)))
          (RExpr.const 2))) rfl

end BO7

end Qubiticks
