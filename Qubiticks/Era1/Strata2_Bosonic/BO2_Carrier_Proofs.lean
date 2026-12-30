import Qubiticks.Era1.Strata2_Bosonic.BO2_Carrier_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Proofs
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.2 — PROOFS.

All eleven theorems of the bosonic capstone: the carrier ranks and rung
activation, the signed coset reach, unitary conjugation, the additive
obstruction, the routed two-by-two blocks, the Pi24 split, propagation
exhaustion, the sealed rung cumulative overflow, the Ihara pole coincidence and
the zeta sign.  Share identities are closed by the reflective ring normaliser;
finite identities are decided; the matrix results use the QB.0/QB.1/QB.2 kits.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace BO2

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.BO1
open Qubiticks.QB2

/-! ## T.BO.2.1 — the carrier, rung activation and the coset reach -/

theorem bo2_inRung_of_ge4 (n : Nat) (hn : 4 ≤ n) (A : Interface9) :
    inRung n A = true := by
  cases A <;> simp only [inRung, ifaceLayer] <;> exact decide_eq_true (by omega)

theorem T_BO_2_1_carrier_ranks : T_BO_2_1_carrier_ranks_stmt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n hn
  unfold rungCarrierDim natSum
  have hfun : (fun A : Interface9 => if inRung n A then ifaceRank A else 0) = ifaceRank := by
    funext A
    rw [bo2_inRung_of_ge4 n hn A]
    rfl
  rw [hfun]
  decide

theorem T_BO_2_1_rung_activation : T_BO_2_1_rung_activation_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    simp only [inRung, ifaceLayer]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  · intro n
    simp only [inRung, ifaceLayer]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  · intro n
    simp only [inRung, ifaceLayer]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  · intro n hn
    simp only [inRung, ifaceLayer]
    exact ⟨decide_eq_false_iff_not.mpr (by omega),
      decide_eq_false_iff_not.mpr (by omega),
      decide_eq_false_iff_not.mpr (by omega)⟩

theorem T_BO_2_1_rung_derivation : T_BO_2_1_rung_derivation_stmt := by
  unfold T_BO_2_1_rung_derivation_stmt
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro N hN
  have h16 : 16 ≤ N * N := by
    have h := Nat.mul_le_mul hN hN
    simpa using h
  omega

theorem T_BO_2_1_signs_from_twist : T_BO_2_1_signs_from_twist_stmt := by
  have hsuper : QB0.ppDim + QB0.pmDim = 10 ∧ QB0.mpDim + QB0.mmDim = 6 ∧
      QB0.ppDim + QB0.pmDim = (QB0.mpDim + QB0.mmDim) + 4 :=
    QB0.T_QB_0_1_supertrace
  have hdim : QB0.ppDim + QB0.pmDim + QB0.mpDim + QB0.mmDim = C_q :=
    (QB0.T_QB_0_1_dim_sum).1
  unfold T_BO_2_1_signs_from_twist_stmt
  refine ⟨hsuper.1, hsuper.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | decide
      | (unfold fStarSign; decide)

theorem T_BO_2_1_coset_reach : T_BO_2_1_coset_reach_stmt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro A
    cases A <;> decide
  · unfold carrierTrace QB1.E_int
    decide

theorem T_BO_2_2_pi24_split : T_BO_2_2_pi24_split_stmt := by
  unfold T_BO_2_2_pi24_split_stmt dimPi24 QB1.dimCarrier ifaceRank
  decide

theorem T_BO_2_3_massless_from_gram : T_BO_2_3_massless_from_gram_stmt := by
  unfold T_BO_2_3_massless_from_gram_stmt
  have hph := BO0.T_BO_0_4_photon_Z
  have hwein := BO0.T_BO_0_4_weinberg
  have hpos := hwein.2.1 qOne qOne (by decide) (by decide) qOne (by decide)
  refine ⟨fun muSq g g' a => (hph muSq g g').1 a, ?_, ?_, hpos.1, ?_, ?_⟩
  · decide
  · decide
  · exact qLt_trans qZero (BO0.mWSq qOne qOne) (BO0.mZSq qOne qOne qOne) hpos.1 hpos.2
  · intro A
    cases A <;> decide

theorem T_BO_2_3_propagation_exhaustion : T_BO_2_3_propagation_exhaustion_stmt := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro A
    cases A <;> decide
  · intro A
    cases A <;> decide

/-! ## T.BO.2.2 — the routed two-by-two blocks -/

theorem bo2_gSub_congr {a a' b b' : GaussianRat}
    (h1 : gEq a a') (h2 : gEq b b') : gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

theorem bo2_gSub_ofRat (a b : RatV3) :
    gEq (gSub (gOfRat a) (gOfRat b)) (gOfRat (qSub a b)) := by
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl (gOfRat a)) (RingKit.gneg_ofRat b)) ?_
  exact RingKit.gadd_ofRat a (qNeg b)

theorem T_BO_2_2_routed_blocks : T_BO_2_2_routed_blocks_stmt := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro fa fb c lam
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mTr routed2
    change gEq (gAdd (gOfRat fa) (gAdd (gOfRat fb) gZero))
      (gOfRat (qAdd fa fb))
    exact bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl (gOfRat fa))
        (bt3_gAdd_zero_r (gOfRat fb)))
      (RingKit.gadd_ofRat fa fb)
  · unfold det2 routed2
    change gEq
      (gSub (gMul (gOfRat fa) (gOfRat fb)) (gMul (gOfRat c) (gOfRat c)))
      (gOfRat (qSub (qMul fa fb) (qMul c c)))
    exact bt3_gEq_trans
      (bo2_gSub_congr (qb2_gMul_gOfRat fa fb) (qb2_gMul_gOfRat c c))
      (bo2_gSub_ofRat (qMul fa fb) (qMul c c))
  · unfold routedCharPoly
    exact RingKit.qRing_eq
      (fun i => if i = 0 then fa else if i = 1 then fb else
        if i = 2 then c else lam)
      (rS (rM (rS (rV 0) (rV 3)) (rS (rV 1) (rV 3)))
        (rM (rV 2) (rV 2)))
      (rA (rS (rM (rV 3) (rV 3)) (rM (rA (rV 0) (rV 1)) (rV 3)))
        (rS (rM (rV 0) (rV 1)) (rM (rV 2) (rV 2)))) rfl
  · unfold routedDisc
    exact RingKit.qRing_eq
      (fun i => if i = 0 then fa else if i = 1 then fb else c)
      (rA (rM (rS (rV 0) (rV 1)) (rS (rV 0) (rV 1)))
        (rM (rC 4) (rM (rV 2) (rV 2))))
      (rS (rM (rA (rV 0) (rV 1)) (rA (rV 0) (rV 1)))
        (rM (rC 4) (rS (rM (rV 0) (rV 1)) (rM (rV 2) (rV 2))))) rfl

/-! ## T.BO.2.4 — the Ihara pole coincidence -/

theorem bo2_qOfInt_pred_succ (d : Nat) (hd : 1 ≤ d) :
    qEq (qOfInt d) (qAdd (qOfInt (d - 1)) qOne) := by
  have hcast : (((d - 1 : Nat) : Int) + 1) = (d : Int) := by omega
  have hcast2 : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
  have h := bt2n_ofInt_add ((d - 1 : Nat) : Int) 1
  have hbase : qEq (qOfInt (((d - 1 : Nat) : Int) + 1))
      (qAdd (qOfInt ((d - 1 : Nat) : Int)) qOne) :=
    qEq_trans h (qEq_congr_add (qEq_refl _) (by decide : qEq (qOfInt (1 : Int)) qOne))
  have hq : qEq (qOfInt ((d - 1 : Nat) : Int)) (qOfInt (d - 1)) := by
    show qEq (qOfInt ((d - 1 : Nat) : Int)) (qOfInt ((d : Int) - 1))
    rw [hcast2]
  rw [hcast] at hbase
  exact qEq_trans hbase (qEq_congr_add hq (qEq_refl qOne))

theorem bo2_ihara_factor (d : Nat) (hd : 1 ≤ d) (u : RatV3) :
    qEq (iharaTopPoly d u)
      (qMul (qSub qOne u) (qSub qOne (qMul (qOfInt (d - 1)) u))) := by
  have hcoef : qEq (qOfInt d) (qAdd (qOfInt (d - 1)) qOne) :=
    bo2_qOfInt_pred_succ d hd
  have hL : qEq (iharaTopPoly d u)
      (qAdd (qSub qOne (qMul (qAdd (qOfInt (d - 1)) qOne) u))
        (qMul (qOfInt (d - 1)) (qMul u u))) := by
    unfold iharaTopPoly
    refine qEq_congr_add ?_ (qEq_refl _)
    refine qEq_congr_sub (qEq_refl qOne) ?_
    exact qEq_congr_mul hcoef (qEq_refl u)
  refine qEq_trans hL ?_
  exact RingKit.qRing_eq
    (fun i => if i = 0 then u else qOfInt (d - 1))
    (rA (rS (rC 1) (rM (rA (rV 1) (rC 1)) (rV 0)))
        (rM (rV 1) (rM (rV 0) (rV 0))))
    (rM (rS (rC 1) (rV 0)) (rS (rC 1) (rM (rV 1) (rV 0)))) rfl

theorem bo2_ihara_pole_iff (d : Nat) (hd : 2 ≤ d) :
    iharaPoleCond d qHalf ↔ d = 3 := by
  unfold iharaPoleCond
  constructor
  · intro h
    unfold qEq qMul qOfInt qHalf qOne at h
    simp only [Int.natCast_one, Int.natCast_mul, Int.mul_one, Int.one_mul] at h
    omega
  · intro hd3
    subst hd3
    decide

theorem bo2_ihara_pole_zero (u : RatV3) (h : iharaPoleCond 3 u) :
    qEq (iharaTopPoly 3 u) qZero := by
  have hfact := bo2_ihara_factor 3 (by omega) u
  have hzero : qEq (qSub qOne (qMul (qOfInt (3 - 1)) u)) qZero :=
    qEq_trans (qEq_congr_sub (qEq_refl qOne) h) (qSub_self qOne)
  have hmul : qEq
      (qMul (qSub qOne u) (qSub qOne (qMul (qOfInt (3 - 1)) u))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qSub qOne u)) hzero) (qMul_zero _)
  exact qEq_trans hfact hmul

theorem T_BO_2_4_ihara_coincidence : T_BO_2_4_ihara_coincidence_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro d u hd
    exact bo2_ihara_factor d hd u
  · intro d hd
    exact bo2_ihara_pole_iff d hd
  · intro u h
    exact bo2_ihara_pole_zero u h

/-! ## T.BO.2.4 — the zeta sign -/

theorem bo2_zeta_step (eps inv1p2e : RatV3)
    (h : qEq (qMul (qAdd qOne (qMul qTwo eps)) inv1p2e) qOne) :
    qEq (qSub (zetaRegPart inv1p2e) zetaFinitePart)
      (qMul (qOfInt (4 * C_q)) (qMul eps inv1p2e)) := by
  have hlin : qEq (qSub (zetaRegPart inv1p2e) zetaFinitePart)
      (qMul (qOfInt (2 * C_q)) (qSub qOne inv1p2e)) := by
    unfold zetaRegPart zetaFinitePart
    exact RingKit.qRing_eq
      (fun i => if i = 0 then inv1p2e else qOfInt (2 * C_q))
      (rS (rN (rM (rV 1) (rV 0))) (rN (rV 1)))
      (rM (rV 1) (rS (rC 1) (rV 0))) rfl
  have hExp : qEq (qMul (qAdd qOne (qMul qTwo eps)) inv1p2e)
      (qAdd inv1p2e (qMul qTwo (qMul eps inv1p2e))) :=
    RingKit.qRing_eq
      (fun i => if i = 0 then eps else inv1p2e)
      (rM (rA (rC 1) (rM (rC 2) (rV 0))) (rV 1))
      (rA (rV 1) (rM (rC 2) (rM (rV 0) (rV 1)))) rfl
  have h1 : qEq (qAdd inv1p2e (qMul qTwo (qMul eps inv1p2e))) qOne :=
    qEq_trans (qEq_symm hExp) h
  have hSub : qEq (qSub qOne inv1p2e) (qMul qTwo (qMul eps inv1p2e)) :=
    qEq_symm (bo1_eq_sub_of_add' h1)
  have hMul : qEq
      (qMul (qOfInt (2 * C_q)) (qSub qOne inv1p2e))
      (qMul (qOfInt (2 * C_q)) (qMul qTwo (qMul eps inv1p2e))) :=
    qEq_congr_mul (qEq_refl (qOfInt (2 * C_q))) hSub
  have hCoeff : qEq (qMul (qOfInt (2 * C_q)) qTwo) (qOfInt (4 * C_q)) := by
    decide
  have hAssoc : qEq
      (qMul (qOfInt (2 * C_q)) (qMul qTwo (qMul eps inv1p2e)))
      (qMul (qMul (qOfInt (2 * C_q)) qTwo) (qMul eps inv1p2e)) :=
    qEq_symm (qMul_assoc (qOfInt (2 * C_q)) qTwo (qMul eps inv1p2e))
  have hCoeffCongr : qEq
      (qMul (qMul (qOfInt (2 * C_q)) qTwo) (qMul eps inv1p2e))
      (qMul (qOfInt (4 * C_q)) (qMul eps inv1p2e)) :=
    qEq_congr_mul hCoeff (qEq_refl (qMul eps inv1p2e))
  exact qEq_trans hlin (qEq_trans hMul (qEq_trans hAssoc hCoeffCongr))

theorem T_BO_2_4_zeta_sign : T_BO_2_4_zeta_sign_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro eps inv1p2e h
    exact bo2_zeta_step eps inv1p2e h
  · unfold zetaRegPart zetaFinitePart
    exact qEq_congr_neg (qMul_one (qOfInt (2 * C_q)))
  · unfold zetaFinitePart
    decide
  · unfold fStarSign
    decide
  · unfold fStarSign zetaFinitePart
    decide

/-! ## T.BO.2.4 — the sealed rung cumulative overflow -/

theorem bo2_cumOverflow_step (k : Nat) :
    cumOverflow (k + 4) = cumOverflow (k + 3) + O (k + 4) := rfl

theorem bo2_cum_step (k : Nat)
    (ih : cumOverflow (k + 3) + 16 * (k + 3) = 4 * 2 ^ (k + 3) + 16) :
    cumOverflow (k + 4) + 16 * (k + 4) = 4 * 2 ^ (k + 4) + 16 := by
  rw [bo2_cumOverflow_step k]
  unfold O D_tau
  have hpow2 : (2 : Nat) ^ (k + 4) = 2 * 2 ^ (k + 3) := by
    rw [show k + 4 = (k + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpow1 : (2 : Nat) ^ (k + 5) = 4 * 2 ^ (k + 3) := by
    calc (2 : Nat) ^ (k + 5) = 2 ^ (k + 3) * 2 ^ 2 := by
          rw [show k + 5 = (k + 3) + 2 by omega, Nat.pow_add]
      _ = 2 ^ (k + 3) * 4 := by rfl
      _ = 4 * 2 ^ (k + 3) := Nat.mul_comm _ _
  have h16 : 16 ≤ 4 * 2 ^ (k + 3) := by
    have h := pow2_mono (show 4 ≤ k + 5 by omega)
    have h4 : (2 : Nat) ^ 4 = 16 := by decide
    rw [h4] at h
    rwa [hpow1] at h
  rw [hpow1, hpow2]
  omega

theorem bo2_cum_formula (n : Nat) (hn : 3 ≤ n) :
    cumOverflow n + 16 * n = 4 * 2 ^ n + 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  revert hn
  induction k with
  | zero => intro _; decide
  | succ k ih =>
    intro _
    exact bo2_cum_step k (ih (by omega))

theorem bo2_cum_over_cap : ∀ n : Nat, 4 < n → C_q < cumOverflow n := by
  have hbase : C_q < cumOverflow 5 := by decide
  have hstep : ∀ k : Nat, C_q < cumOverflow (k + 5) →
      C_q < cumOverflow (k + 6) := by
    intro k ih
    rw [show k + 6 = (k + 2) + 4 by omega]
    rw [bo2_cumOverflow_step (k + 2)]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  revert hn
  induction k with
  | zero => intro _; exact hbase
  | succ k ih => intro _; exact hstep k (ih (by omega))

theorem T_BO_2_4_cum_overflow : T_BO_2_4_cum_overflow_stmt := by
  refine ⟨?_, by decide, ?_⟩
  · intro n hn
    exact bo2_cum_formula n hn
  · intro n hn
    exact bo2_cum_over_cap n hn

/-! ## T.BO.2.2 — unitary conjugation and the additive obstruction -/

theorem bo2_dagger_dagger (A : Mat4) : mEq (dagger (dagger A)) A := by
  intro i j
  show gEq (gConj (gConj (A i j))) (A i j)
  exact qb0_gConj_conj (A i j)

theorem bo2_herm_of_dagger (A : Mat4) (h : mEq (dagger A) A) : IsHerm4 A := by
  intro i j
  exact bt3_gEq_symm (h i j)

theorem bo2_dagger_of_herm {A : Mat4} (h : IsHerm4 A) : mEq (dagger A) A :=
  qb0_dagger_herm h

theorem bo2_dagger_sub (A B : Mat4) :
    mEq (dagger (mSub A B)) (mSub (dagger A) (dagger B)) := by
  intro i j
  show gEq (gConj (gSub (A j i) (B j i)))
    (gSub (gConj (A j i)) (gConj (B j i)))
  exact qb0_gConj_sub (A j i) (B j i)

theorem bo2_gSub_neg_neg_swap (a b : GaussianRat) :
    gEq (gSub (gNeg a) (gNeg b)) (gSub b a) :=
  RingKit.gRing_eq (fun i => if i = 0 then a else b)
    (rS (rN (rV 0)) (rN (rV 1))) (rS (rV 1) (rV 0)) rfl

theorem bo2_mSub_neg_neg (A B : Mat4) :
    mEq (mSub (mNeg A) (mNeg B)) (mSub B A) := by
  intro i j
  show gEq (gSub (gNeg (A i j)) (gNeg (B i j))) (gSub (B i j) (A i j))
  exact bo2_gSub_neg_neg_swap (A i j) (B i j)

theorem bo2_gAdd_eq_left {a x : GaussianRat}
    (h : gEq (gAdd a x) a) : gEq x gZero := by
  have h1 : gEq (gAdd (gAdd a x) (gNeg a)) (gAdd a (gNeg a)) :=
    bt3_gAdd_congr h (bt3_gEq_refl (gNeg a))
  have hleft : gEq (gAdd (gAdd a x) (gNeg a)) x :=
    RingKit.gRing_eq (fun i => if i = 0 then a else x)
      (rA (rA (rV 0) (rV 1)) (rN (rV 0))) (rV 1) rfl
  have hright : gEq (gAdd a (gNeg a)) gZero :=
    RingKit.gRing_eq (fun i => a) (rA (rV 0) (rN (rV 0))) (rC 0) rfl
  exact bt3_gEq_trans (bt3_gEq_symm hleft) (bt3_gEq_trans h1 hright)

theorem T_BO_2_2_unitary_conj : T_BO_2_2_unitary_conj_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U F hU hF
    refine bo2_herm_of_dagger (conjMat U F) ?_
    unfold conjMat
    have hdU : mEq (dagger (dagger U)) U := bo2_dagger_dagger U
    have hdF : mEq (dagger F) F := bo2_dagger_of_herm hF
    have h1 : mEq (dagger (mMul (mMul U F) (dagger U)))
        (mMul (dagger (dagger U)) (dagger (mMul U F))) := dagger_mMul _ _
    have h2 : mEq (dagger (mMul U F)) (mMul (dagger F) (dagger U)) :=
      dagger_mMul U F
    have h3 : mEq (mMul (dagger (dagger U)) (dagger (mMul U F)))
        (mMul (dagger (dagger U)) (mMul (dagger F) (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl _) h2
    have h4 : mEq
        (mMul (dagger (dagger U)) (mMul (dagger F) (dagger U)))
        (mMul U (mMul F (dagger U))) :=
      qb0_mMul_congr hdU (qb0_mMul_congr hdF (qb1_mEq_refl _))
    have h5 : mEq (mMul U (mMul F (dagger U)))
        (mMul (mMul U F) (dagger U)) :=
      qb1_mEq_symm (qb1_mMul_assoc U F (dagger U))
    exact qb1_mEq_trans h1 (qb1_mEq_trans h3 (qb1_mEq_trans h4 h5))
  · intro U F hU hF
    unfold IsInvolution at hF ⊢
    unfold conjMat
    have e1 : mEq
        (mMul (mMul (mMul U F) (dagger U)) (mMul (mMul U F) (dagger U)))
        (mMul (mMul U F)
          (mMul (dagger U) (mMul (mMul U F) (dagger U)))) :=
      qb1_mMul_assoc (mMul U F) (dagger U) (mMul (mMul U F) (dagger U))
    have e2 : mEq
        (mMul (mMul U F)
          (mMul (dagger U) (mMul (mMul U F) (dagger U))))
        (mMul (mMul U F)
          (mMul (mMul (dagger U) (mMul U F)) (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl _)
        (qb1_mEq_symm (qb1_mMul_assoc (dagger U) (mMul U F) (dagger U)))
    have e3 : mEq
        (mMul (mMul U F)
          (mMul (mMul (dagger U) (mMul U F)) (dagger U)))
        (mMul (mMul U F)
          (mMul (mMul (mMul (dagger U) U) F) (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl _)
        (qb0_mMul_congr
          (qb1_mEq_symm (qb1_mMul_assoc (dagger U) U F))
          (qb1_mEq_refl (dagger U)))
    have hInner : mEq (mMul (mMul (dagger U) U) F) F :=
      qb1_mEq_trans
        (qb0_mMul_congr hU.1 (qb1_mEq_refl F))
        (qb0_mMul_I4_l F)
    have e4 : mEq
        (mMul (mMul U F) (mMul (mMul (mMul (dagger U) U) F) (dagger U)))
        (mMul (mMul U F) (mMul F (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl _)
        (qb0_mMul_congr hInner (qb1_mEq_refl (dagger U)))
    have e5 : mEq
        (mMul (mMul U F) (mMul F (dagger U)))
        (mMul U (mMul F (mMul F (dagger U)))) :=
      qb1_mMul_assoc U F (mMul F (dagger U))
    have hFF : mEq (mMul F F) (mOne 4) := hF
    have hInner2 : mEq (mMul F (mMul F (dagger U)))
        (dagger U) := by
      refine qb1_mEq_trans ?_ (qb0_mMul_I4_l (dagger U))
      exact qb1_mEq_trans
        (qb1_mEq_symm (qb1_mMul_assoc F F (dagger U)))
        (qb0_mMul_congr hFF (qb1_mEq_refl (dagger U)))
    have e6 : mEq (mMul U (mMul F (mMul F (dagger U))))
        (mMul U (dagger U)) :=
      qb0_mMul_congr (qb1_mEq_refl U) hInner2
    have e7 : mEq (mMul U (dagger U)) (mOne 4) := hU.2
    exact qb1_mEq_trans e1
      (qb1_mEq_trans e2 (qb1_mEq_trans e3 (qb1_mEq_trans e4
        (qb1_mEq_trans e5 (qb1_mEq_trans e6 e7)))))
  · intro U F hU
    unfold conjMat
    have t1 : gEq (tr4 (mMul (mMul U F) (dagger U)))
        (tr4 (mMul U (mMul F (dagger U)))) :=
      qb1_tr4_congr (qb1_mMul_assoc U F (dagger U))
    have t2 : gEq (tr4 (mMul U (mMul F (dagger U))))
        (tr4 (mMul (mMul F (dagger U)) U)) :=
      qb1_tr4_mMul_comm U (mMul F (dagger U))
    have t3 : gEq (tr4 (mMul (mMul F (dagger U)) U))
        (tr4 (mMul F (mMul (dagger U) U))) :=
      qb1_tr4_congr (qb1_mMul_assoc F (dagger U) U)
    have t4 : gEq (tr4 (mMul F (mMul (dagger U) U)))
        (tr4 (mMul F I4)) :=
      qb1_tr4_congr (qb0_mMul_congr (qb1_mEq_refl F) hU.1)
    have t5 : gEq (tr4 (mMul F I4)) (tr4 F) :=
      qb1_tr4_congr (qb0_mMul_I4_r F)
    exact bt3_gEq_trans t1
      (bt3_gEq_trans t2 (bt3_gEq_trans t3 (bt3_gEq_trans t4 t5)))
  · intro theta K F hK hF
    have hFdag : mEq (dagger F) F := bo2_dagger_of_herm hF
    have hA : mEq (dagger (mMul K F)) (mNeg (mMul F K)) :=
      qb1_mEq_trans (dagger_mMul K F)
        (qb1_mEq_trans (qb0_mMul_congr hFdag hK) (qb2_mMul_neg_r F K))
    have hB : mEq (dagger (mMul F K)) (mNeg (mMul K F)) :=
      qb1_mEq_trans (dagger_mMul F K)
        (qb1_mEq_trans (qb0_mMul_congr hK hFdag) (qb2_mMul_neg_l K F))
    have hComm : IsHerm4 (mComm K F) := by
      refine bo2_herm_of_dagger (mComm K F) ?_
      unfold mComm
      have d1 : mEq (dagger (mSub (mMul K F) (mMul F K)))
          (mSub (dagger (mMul K F)) (dagger (mMul F K))) :=
        bo2_dagger_sub (mMul K F) (mMul F K)
      have d2 : mEq
          (mSub (dagger (mMul K F)) (dagger (mMul F K)))
          (mSub (mNeg (mMul F K)) (mNeg (mMul K F))) :=
        qb0_mSub_congr hA hB
      have d3 : mEq (mSub (mNeg (mMul F K)) (mNeg (mMul K F)))
          (mSub (mMul K F) (mMul F K)) :=
        bo2_mSub_neg_neg (mMul F K) (mMul K F)
      exact qb1_mEq_trans d1 (qb1_mEq_trans d2 d3)
    unfold linVertex
    exact qb2_herm_scale_real theta hComm

theorem T_BO_2_2_additive_obstruction : T_BO_2_2_additive_obstruction_stmt := by
  intro F W hF hW hAnti
  have hFF : mEq (mMul F F) (mOne 4) := hF
  have hExpand : mEq (mMul (mAdd F W) (mAdd F W))
      (mAdd (mAdd (mMul F F) (mMul F W))
        (mAdd (mMul W F) (mMul W W))) :=
    qb1_mEq_trans (qb0_mMul_add_l F W (mAdd F W))
      (qb0_mAdd_congr (qb0_mMul_add_r F F W) (qb0_mMul_add_r W F W))
  have e1 : mEq
      (mAdd (mAdd (mMul F F) (mMul F W))
        (mAdd (mMul W F) (mMul W W)))
      (mAdd (mMul F F)
        (mAdd (mMul F W) (mAdd (mMul W F) (mMul W W)))) :=
    qb0_mAdd_assoc (mMul F F) (mMul F W) (mAdd (mMul W F) (mMul W W))
  have e2 : mEq
      (mAdd (mMul F F)
        (mAdd (mMul F W) (mAdd (mMul W F) (mMul W W))))
      (mAdd (mMul F F)
        (mAdd (mAdd (mMul F W) (mMul W F)) (mMul W W))) :=
    qb0_mAdd_congr (qb1_mEq_refl _)
      (qb1_mEq_symm (qb0_mAdd_assoc (mMul F W) (mMul W F) (mMul W W)))
  have e3 : mEq
      (mAdd (mMul F F)
        (mAdd (mAdd (mMul F W) (mMul W F)) (mMul W W)))
      (mAdd (mMul F F) (mAdd (mZero 4) (mMul W W))) :=
    qb0_mAdd_congr (qb1_mEq_refl _)
      (qb0_mAdd_congr hAnti (qb1_mEq_refl _))
  have e4 : mEq (mAdd (mMul F F) (mAdd (mZero 4) (mMul W W)))
      (mAdd (mMul F F) (mMul W W)) :=
    qb0_mAdd_congr (qb1_mEq_refl _) (qb0_mAdd_zero_m (mMul W W))
  have e5 : mEq (mAdd (mMul F F) (mMul W W))
      (mAdd (mOne 4) (mMul W W)) :=
    qb0_mAdd_congr hFF (qb1_mEq_refl _)
  have hLHS : mEq (mMul (mAdd F W) (mAdd F W))
      (mAdd (mOne 4) (mMul W W)) :=
    qb1_mEq_trans hExpand (qb1_mEq_trans e1 (qb1_mEq_trans e2
      (qb1_mEq_trans e3 (qb1_mEq_trans e4 e5))))
  constructor
  · intro hsq
    have h4 : mEq (mAdd (mOne 4) (mMul W W)) (mOne 4) :=
      qb1_mEq_trans (qb1_mEq_symm hLHS) hsq
    have hWW0 : mEq (mMul W W) (mZero 4) := by
      intro i j
      exact bo2_gAdd_eq_left (h4 i j)
    have htr0 : gEq (tr4 (mMul W W)) gZero :=
      bt3_gEq_trans (qb1_tr4_congr hWW0) qb0_mTr_zero
    have hnorm : qEq (hsNormSq W) qZero := by
      unfold hsNormSq
      exact htr0.1
    have hpos := T_QB_2_1_hs_posdef
    unfold T_QB_2_1_hs_posdef_stmt at hpos
    exact (hpos.1 W hW).2.mp hnorm
  · intro hW0
    have hFW : mEq (mAdd F W) F :=
      qb1_mEq_trans (qb0_mAdd_congr (qb1_mEq_refl F) hW0)
        (qb0_mAdd_m_zero F)
    have hmul : mEq (mMul (mAdd F W) (mAdd F W)) (mMul F F) :=
      qb0_mMul_congr hFW hFW
    exact qb1_mEq_trans hmul hFF

end BO2

end Qubiticks
