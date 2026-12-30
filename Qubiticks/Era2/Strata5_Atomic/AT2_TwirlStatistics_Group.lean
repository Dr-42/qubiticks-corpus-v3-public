import Qubiticks.Era2.Strata5_Atomic.AT2_TwirlStatistics_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - auxiliary proof file: the 24-element
binary tetrahedral group 2T.

The finite identities are decided on the Bool test layer and carried back to
the Prop layer with QB0.mEqB_iff.  Nothing here mentions a symbolic variable.
-/

set_option maxHeartbeats 8000000

namespace Qubiticks

namespace AT2

theorem twoT_length : twoTList.length = 24 := by decide

theorem twoT_distinct_check :
    (List.finRange 24).all
      (fun i => (List.finRange 24).all
        (fun j => (decide (i.val = j.val)) || !(QB0.mEqB (twoTVal i) (twoTVal j)))) = true := by
  decide

theorem twoT_distinct : ∀ i j : Fin 24, mEq (twoTVal i) (twoTVal j) -> i = j := by
  intro i j hij
  have hb : QB0.mEqB (twoTVal i) (twoTVal j) = true := (QB0.mEqB_iff _ _).mpr hij
  have hi : (List.finRange 24).all
      (fun j => (decide (i.val = j.val)) || !(QB0.mEqB (twoTVal i) (twoTVal j))) = true :=
    (List.all_eq_true.mp twoT_distinct_check) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  have hbeq : (decide (i.val = j.val)) = true := by
    rw [hb] at hj
    rcases Bool.or_eq_true_iff.mp hj with h | h
    · exact h
    · exact absurd h (by decide)
  exact Fin.ext (of_decide_eq_true hbeq)

theorem twoT_unitary_check :
    (List.finRange 24).all
      (fun k => QB0.mEqB (mMul (dagger (twoTVal k)) (twoTVal k)) I2) = true := by
  decide

theorem twoT_unitary_aux : ∀ k : Fin 24,
    mEq (mMul (dagger (twoTVal k)) (twoTVal k)) I2 := by
  intro k
  exact (QB0.mEqB_iff _ _).mp
    ((List.all_eq_true.mp twoT_unitary_check) k (List.mem_finRange k))

theorem twoT_closure_check :
    (List.finRange 24).all
      (fun i => (List.finRange 24).all
        (fun j => isProdIdx i j (mulIdx i j))) = true := by
  decide

theorem twoT_mulIdx_eq : ∀ i j : Fin 24,
    mEq (mMul (twoTVal i) (twoTVal j)) (twoTVal (mulIdx i j)) := by
  intro i j
  have hi : (List.finRange 24).all
      (fun j => isProdIdx i j (mulIdx i j)) = true :=
    (List.all_eq_true.mp twoT_closure_check) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact (QB0.mEqB_iff _ _).mp hj

theorem twoT_closed : twoT_closed_stmt :=
  fun i j => ⟨mulIdx i j, twoT_mulIdx_eq i j⟩

theorem tensorSq_unitary_check :
    (List.finRange 24).all
      (fun k => QB0.mEqB
        (mMul (dagger (tensorSq (twoTVal k))) (tensorSq (twoTVal k))) I4) = true := by
  decide

theorem tensorSq_unitary : tensorSq_unitary_stmt := by
  intro k
  exact (QB0.mEqB_iff _ _).mp
    ((List.all_eq_true.mp tensorSq_unitary_check) k (List.mem_finRange k))

theorem twoT_card : twoT_card_stmt :=
  ⟨twoT_length, twoT_distinct⟩

theorem twoT_unitary_thm : twoT_unitary_stmt := twoT_unitary_aux

end AT2

end Qubiticks
