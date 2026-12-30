import Qubiticks.Era1.Strata4_Hadronic.HD4_QuarkFloorAndGoldstone_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 4 (Hadronic) — HD.4 — PROOFS.

The bottom capacity, the unified shifts, the beta values and the pole
counts are closed integer, rational or natural-number identities; each
closes by one closed `decide` over the opened definitions.  The GMO
identities and the constituent spin averages are polynomial identities
over the exact rational shares, proved division-free through the
RingKit reflection `qRing_eq`; the vanishing-leakage implication is a
congruence chain over `qAdd`, `qMul` and the zero laws.  No decision
procedure branches on a proposition anywhere in the terms.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace HD4

open Qubiticks
open Qubiticks.RingKit

/-! ## A. the reflection environments -/

/-- The GMO reflection environment: 0 ↦ e_u, 1 ↦ e_d, 2 ↦ e_s,
3 ↦ M, 4 ↦ w_1, 5 ↦ w_2. -/
def qenvG (eu ed es M w1 w2 : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then eu else if i = 1 then ed else if i = 2 then es
    else if i = 3 then M else if i = 4 then w1 else w2

/-- The spin-average reflection environment: 0 ↦ m_qB, 1 ↦ m_qM,
2 ↦ a_M, and every further slot ↦ a_B(m_qB) = m_qB/8. -/
def qenvS (mqB mqM aM : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then mqB else if i = 1 then mqM else if i = 2 then aM
    else (aB mqB)

/-! ## B. the bottom capacity and the unified shifts -/

theorem HD4_bottom_capacity_and_unified_shifts :
    HD4_bottom_capacity_and_unified_shifts_stmt := by
  unfold HD4_bottom_capacity_and_unified_shifts_stmt unifiedShiftCleared
  decide

/-! ## C. the chiral leakage and the GMO rule -/

theorem hd4_gmo_bare (eu ed es M : RatV3) :
    qEq (qSub (qMul (qOfInt 2) (qAdd (mKp eu es M) (mK0 ed es M)))
          (mPi eu ed M))
        (mEta eu ed es M) := by
  unfold mKp mK0 mPi mEta
  exact qRing_eq (qenvG eu ed es M qZero qZero)
    (RExpr.sub
      (RExpr.mul (RExpr.const 2)
        (RExpr.add
          (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
          (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 2)) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))))
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))
    (RExpr.mul (RExpr.const 4)
      (RExpr.mul (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.const 4) (RExpr.var 2)))
        (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
    rfl

theorem hd4_gmo_diff (eu ed es M : RatV3) :
    qEq (qSub (mK0 ed es M) (mKp eu es M))
        (qMul (qOfInt 4) (qMul (qSub ed eu) (qMul M M))) := by
  unfold mK0 mKp
  exact qRing_eq (qenvG eu ed es M qZero qZero)
    (RExpr.sub
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 2)) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))
    (RExpr.mul (RExpr.const 4)
      (RExpr.mul (RExpr.sub (RExpr.var 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
    rfl

theorem hd4_gmo_vanishing (eu ed es M : RatV3)
    (heu : qEq eu qZero) (hed : qEq ed qZero) : qEq (mPi eu ed M) qZero := by
  have hsum : qEq (qAdd eu ed) qZero :=
    qEq_trans (qEq_trans (qEq_congr_add heu (qEq_refl ed)) (qZero_add ed)) hed
  unfold mPi
  have h1 : qEq (qMul (qAdd eu ed) (qMul M M)) qZero :=
    qEq_trans (qEq_congr_mul hsum (qEq_refl (qMul M M)))
      (qEq_trans (qMul_comm qZero (qMul M M)) (qMul_zero (qMul M M)))
  exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) h1)
    (qEq_trans (qMul_comm qZero (qOfInt 4)) (qMul_zero (qOfInt 4)))

theorem hd4_gmo_gen (eu ed es M w1 w2 : RatV3) :
    qEq (qSub (qMul (qOfInt 2)
          (qAdd (mKp (qMul eu w2) (qMul es w1) M)
            (mK0 (qMul ed w2) (qMul es w1) M)))
          (mPi (qMul eu w2) (qMul ed w2) M))
        (mEta (qMul eu w2) (qMul ed w2) (qMul es w1) M) := by
  unfold mKp mK0 mPi mEta
  exact qRing_eq (qenvG eu ed es M w1 w2)
    (RExpr.sub
      (RExpr.mul (RExpr.const 2)
        (RExpr.add
          (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 5)) (RExpr.mul (RExpr.var 2) (RExpr.var 4))) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
          (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 5)) (RExpr.mul (RExpr.var 2) (RExpr.var 4))) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))))
      (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 5)) (RExpr.mul (RExpr.var 1) (RExpr.var 5))) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))
    (RExpr.mul (RExpr.const 4)
      (RExpr.mul
        (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 5)) (RExpr.mul (RExpr.var 1) (RExpr.var 5)))
          (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 2) (RExpr.var 4))))
        (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
    rfl

theorem HD4_chiral_leakage_goldstone_and_gmo :
    HD4_chiral_leakage_goldstone_and_gmo_stmt := by
  unfold HD4_chiral_leakage_goldstone_and_gmo_stmt
  refine ⟨fun eu ed es M => hd4_gmo_bare eu ed es M,
    fun eu ed es M => hd4_gmo_diff eu ed es M,
    fun eu ed es M heu hed => hd4_gmo_vanishing eu ed es M heu hed,
    fun eu ed es M w1 w2 => hd4_gmo_gen eu ed es M w1 w2⟩

/-! ## D. the constituent spin averages, the beta and the poles -/

/-- The reflection over a single spin share. -/
def qenvA (a : RatV3) : Nat → RatV3 := fun _ => a

/-- `8 · a_B = m_{qB}`, the cleared definition of the spin-average
coupling `a_B = m_{qB}/8`. -/
theorem hd4_aB_eighth (m : RatV3) : qEq (qMul (qOfInt 8) (aB m)) m := by
  unfold aB
  let r8 : RatV3 := ⟨1, 8, by decide⟩
  have h8r : qEq (qMul (qOfInt 8) r8) qOne := by decide
  have t1 : qEq (qMul (qOfInt 8) (qMul m r8)) (qMul (qMul (qOfInt 8) m) r8) :=
    qEq_symm (qMul_assoc (qOfInt 8) m r8)
  have t2 : qEq (qMul (qMul (qOfInt 8) m) r8) (qMul (qMul m (qOfInt 8)) r8) :=
    qEq_congr_mul (qMul_comm (qOfInt 8) m) (qEq_refl r8)
  have t3 : qEq (qMul (qMul m (qOfInt 8)) r8) (qMul m (qMul (qOfInt 8) r8)) :=
    qMul_assoc m (qOfInt 8) r8
  have t4 : qEq (qMul m (qMul (qOfInt 8) r8)) (qMul m qOne) :=
    qEq_congr_mul (qEq_refl m) h8r
  exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 (qMul_one m))))

theorem hd4_spin_5m (mqB : RatV3) :
    qEq (qMul (qOfInt 5) (mDel mqB)) (qMul (qOfInt 7) (mN mqB)) := by
  have ha : qEq (qMul (qOfInt 8) (aB mqB)) mqB := hd4_aB_eighth mqB
  unfold mDel mN
  have h1 : qEq (qMul (qOfInt 5) (qAdd (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB))))
      (qMul (qOfInt 5) (qAdd (qMul (qOfInt 3) (qMul (qOfInt 8) (aB mqB))) (qMul (qOfInt 4) (aB mqB)))) :=
    qEq_congr_mul (qEq_refl (qOfInt 5))
      (qEq_congr_add (qEq_congr_mul (qEq_refl (qOfInt 3)) (qEq_symm ha)) (qEq_refl (qMul (qOfInt 4) (aB mqB))))
  have h2 : qEq (qMul (qOfInt 5) (qAdd (qMul (qOfInt 3) (qMul (qOfInt 8) (aB mqB))) (qMul (qOfInt 4) (aB mqB))))
      (qMul (qOfInt 140) (aB mqB)) := by
    exact qRing_eq (qenvA (aB mqB))
      (RExpr.mul (RExpr.const 5)
        (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.const 8) (RExpr.var 0)))
          (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      (RExpr.mul (RExpr.const 140) (RExpr.var 0)) rfl
  have g1 : qEq (qMul (qOfInt 7) (qSub (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB))))
      (qMul (qOfInt 7) (qSub (qMul (qOfInt 3) (qMul (qOfInt 8) (aB mqB))) (qMul (qOfInt 4) (aB mqB)))) :=
    qEq_congr_mul (qEq_refl (qOfInt 7))
      (qEq_congr_sub (qEq_congr_mul (qEq_refl (qOfInt 3)) (qEq_symm ha)) (qEq_refl (qMul (qOfInt 4) (aB mqB))))
  have g2 : qEq (qMul (qOfInt 7) (qSub (qMul (qOfInt 3) (qMul (qOfInt 8) (aB mqB))) (qMul (qOfInt 4) (aB mqB))))
      (qMul (qOfInt 140) (aB mqB)) := by
    exact qRing_eq (qenvA (aB mqB))
      (RExpr.mul (RExpr.const 7)
        (RExpr.sub (RExpr.mul (RExpr.const 3) (RExpr.mul (RExpr.const 8) (RExpr.var 0)))
          (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      (RExpr.mul (RExpr.const 140) (RExpr.var 0)) rfl
  exact qEq_trans (qEq_trans h1 h2) (qEq_symm (qEq_trans g1 g2))

theorem hd4_spin_dnm (mqB : RatV3) : qEq (qSub (mDel mqB) (mN mqB)) mqB := by
  have ha : qEq (qMul (qOfInt 8) (aB mqB)) mqB := hd4_aB_eighth mqB
  unfold mDel mN
  have h1 : qEq (qSub (qAdd (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB)))
      (qSub (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB))))
      (qMul (qOfInt 8) (aB mqB)) := by
    exact qRing_eq (fun i => if i = 0 then mqB else aB mqB)
      (RExpr.sub
        (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.mul (RExpr.const 4) (RExpr.var 1)))
        (RExpr.sub (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.mul (RExpr.const 4) (RExpr.var 1))))
      (RExpr.mul (RExpr.const 8) (RExpr.var 1)) rfl
  exact qEq_trans h1 ha

theorem hd4_spin_sum (mqB : RatV3) :
    qEq (qAdd (mDel mqB) (mN mqB)) (qMul (qOfInt 6) mqB) := by
  unfold mDel mN
  exact qRing_eq (fun i => if i = 0 then mqB else aB mqB)
    (RExpr.add
      (RExpr.add (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.mul (RExpr.const 4) (RExpr.var 1)))
      (RExpr.sub (RExpr.mul (RExpr.const 3) (RExpr.var 0)) (RExpr.mul (RExpr.const 4) (RExpr.var 1))))
    (RExpr.mul (RExpr.const 6) (RExpr.var 0)) rfl

theorem hd4_spin_mqm (mqM aM : RatV3) :
    qEq (qAdd (qMul (qOfInt 3) (qAdd (qMul (qOfInt 2) mqM) aM))
          (qSub (qMul (qOfInt 2) mqM) (qMul (qOfInt 3) aM)))
        (qMul (qOfInt 8) mqM) := by
  exact qRing_eq (fun i => if i = 0 then mqM else aM)
    (RExpr.add
      (RExpr.mul (RExpr.const 3)
        (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.var 1)))
      (RExpr.sub (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.mul (RExpr.const 3) (RExpr.var 1))))
    (RExpr.mul (RExpr.const 8) (RExpr.var 0)) rfl

theorem hd4_spin_block (mqB mqM aM : RatV3) :
    qEq (qMul (qOfInt 5) (mDel mqB)) (qMul (qOfInt 7) (mN mqB)) ∧
    qEq (qSub (mDel mqB) (mN mqB)) mqB ∧
    qEq (qAdd (mDel mqB) (mN mqB)) (qMul (qOfInt 6) mqB) ∧
    qEq (qAdd (qMul (qOfInt 3) (qAdd (qMul (qOfInt 2) mqM) aM))
          (qSub (qMul (qOfInt 2) mqM) (qMul (qOfInt 3) aM)))
        (qMul (qOfInt 8) mqM) := by
  exact ⟨hd4_spin_5m mqB, hd4_spin_dnm mqB, hd4_spin_sum mqB, hd4_spin_mqm mqM aM⟩

theorem hd4_beta_and_poles :
    (qEq (beta0 3) (qOfInt 9) ∧
     qEq (beta0 4) (⟨25, 3, by decide⟩ : RatV3) ∧
     qEq (beta0 5) (⟨23, 3, by decide⟩ : RatV3) ∧
     qEq (beta0 6) (qOfInt 7) ∧
     qEq (qMul (qOfInt 25) (qNeg (⟨6, 25, by decide⟩ : RatV3)))
         (qNeg (qOfInt 6))) ∧
    (1280 = 5 * 16 * 16 ∧ 960 = 15 * 64 ∧ 1280 * 3 = 960 * 4) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold beta0
    decide
  · unfold beta0
    decide
  · unfold beta0
    decide
  · unfold beta0
    decide
  · decide
  · decide
  · decide
  · decide

theorem HD4_constituent_spin_averages_and_hqet_beta :
    HD4_constituent_spin_averages_and_hqet_beta_stmt := by
  unfold HD4_constituent_spin_averages_and_hqet_beta_stmt
  refine ⟨fun mqB mqM aM => hd4_spin_block mqB mqM aM, hd4_beta_and_poles⟩

end HD4

end Qubiticks