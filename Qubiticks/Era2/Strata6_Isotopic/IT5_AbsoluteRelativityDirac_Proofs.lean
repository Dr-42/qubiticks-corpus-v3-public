import Qubiticks.Era2.Strata6_Isotopic.IT5_AbsoluteRelativityDirac_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_SpacetimeLadder_Proofs
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.5 — PROOFS.

The two closed constant blocks (the Clifford algebra and the chiral weak sector)
are decided outright: every generator is a literal `8 x 8` Gaussian matrix, so
the kernel evaluates them and no decision procedure branches on a proposition.

The universal mass shell is proved **structurally**, never by a sixty-four entry
normal-form table.  Five pieces are assembled in two groups — the momentum block
`P_mom = p_1 A_1 + p_2 A_2 + p_3 A_3` and the isospin block
`M_iso = m_up B_up + m_dn B_dn` — each squared through the generic lemma
`sq_sum2` (a sum of mutually anticommuting pieces squares to the sum of the
squares), the six cross-anticommutators between the two groups are discharged
from the closed constant identities lifted through `acm_scale`, one final
`sq_sum2` collapses the pair, and the lapse square is pulled out with
`qb2l_mScale_mMul`.  The two `IT3` defect identities are one-variable rational
polynomial algebra and close by ring reflection.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 16000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT5

open Qubiticks
open Qubiticks.RingKit

/-! ## A. generic bilinear machinery -/

/-- A generic anticommutator on square matrices of any order. -/
def ACM {n : Nat} (X Y : GMat n) : GMat n := mAdd (mMul X Y) (mMul Y X)

/-- Swap the inner pair of a four-fold matrix sum. -/
theorem add4 {n : Nat} (A B C D : GMat n) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A C) (mAdd B D)) := by
  intro i j
  exact gRing_eq
    (fun k => if k = 0 then A i j else if k = 1 then B i j
              else if k = 2 then C i j else D i j)
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1))
               (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2))
               (RExpr.add (RExpr.var 1) (RExpr.var 3))) rfl

/-- Swap the middle two of a four-fold matrix sum. -/
theorem swap_mid {n : Nat} (A B C D : GMat n) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A D) (mAdd B C)) := by
  intro i j
  exact gRing_eq
    (fun k => if k = 0 then A i j else if k = 1 then B i j
              else if k = 2 then C i j else D i j)
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1))
               (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 3))
               (RExpr.add (RExpr.var 1) (RExpr.var 2))) rfl

/-- `(X + Y)^2 = X^2 + Y^2 + (X Y + Y X)`. -/
theorem sq_add {n : Nat} (X Y : GMat n) :
    mEq (mMul (mAdd X Y) (mAdd X Y))
        (mAdd (mAdd (mMul X X) (mMul Y Y)) (mAdd (mMul X Y) (mMul Y X))) := by
  refine QB2Ladder.qb2l_mEq_trans (QB2Ladder.qb2l_mMul_add_l X Y (mAdd X Y)) ?_
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr
      (QB2Ladder.qb2l_mMul_add_r X X Y)
      (QB2Ladder.qb2l_mMul_add_r Y X Y)) ?_
  exact swap_mid (mMul X X) (mMul X Y) (mMul Y X) (mMul Y Y)

/-- A pair of mutually anticommuting matrices squares to the sum of squares. -/
theorem sq_sum2 {n : Nat} (X Y : GMat n)
    (h : mEq (ACM X Y) (mZero n)) :
    mEq (mMul (mAdd X Y) (mAdd X Y)) (mAdd (mMul X X) (mMul Y Y)) := by
  refine QB2Ladder.qb2l_mEq_trans (sq_add X Y) ?_
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr (QB2Ladder.qb2l_mEq_refl _) h) ?_
  exact QB2Ladder.qb2l_mAdd_zero_r _

/-- The scaled anticommutator `{a X, b Y} = a b {X, Y}`. -/
theorem acm_scale {n : Nat} (a b : GaussianRat) (X Y : GMat n)
    (h : mEq (ACM X Y) (mZero n)) : mEq (ACM (mScale a X) (mScale b Y)) (mZero n) := by
  unfold ACM at *
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr
      (QB2Ladder.qb2l_mScale_mMul a b X Y)
      (QB2Ladder.qb2l_mScale_mMul b a Y X)) ?_
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr
      (QB2Ladder.qb2l_mEq_refl _)
      (QB2Ladder.qb2l_mScale_congr (bt3_gMul_comm_l b a) (QB2Ladder.qb2l_mEq_refl _))) ?_
  exact QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mEq_symm
      (QB2Ladder.qb2l_mScale_add (gMul a b) (mMul X Y) (mMul Y X)))
    (QB2Ladder.qb2l_mEq_trans
      (QB2Ladder.qb2l_mScale_congr (bt3_gEq_refl _) h)
      (QB2Ladder.qb2l_mScale_zero (gMul a b)))

/-- The anticommutator is additive on the left. -/
theorem acm_add_l {n : Nat} (A B C : GMat n) :
    mEq (ACM (mAdd A B) C) (mAdd (ACM A C) (ACM B C)) := by
  unfold ACM
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr
      (QB2Ladder.qb2l_mMul_add_l A B C)
      (QB2Ladder.qb2l_mMul_add_r C A B)) ?_
  exact add4 (mMul A C) (mMul B C) (mMul C A) (mMul C B)

/-- The anticommutator is additive on the right. -/
theorem acm_add_r {n : Nat} (A B C : GMat n) :
    mEq (ACM A (mAdd B C)) (mAdd (ACM A B) (ACM A C)) := by
  unfold ACM
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr
      (QB2Ladder.qb2l_mMul_add_r A B C)
      (QB2Ladder.qb2l_mMul_add_l B C A)) ?_
  exact add4 (mMul A B) (mMul A C) (mMul B A) (mMul C A)

/-- A sum of two vanishing matrices vanishes. -/
theorem zero_add2 {n : Nat} (A B : GMat n)
    (ha : mEq A (mZero n)) (hb : mEq B (mZero n)) :
    mEq (mAdd A B) (mZero n) :=
  QB2Ladder.qb2l_mEq_trans (QB2Ladder.qb2l_mAdd_congr ha hb)
    (QB2Ladder.qb2l_mAdd_zero_l (mZero n))

/-- The sum of scaled identities collapses to one scaled identity. -/
theorem scale_id_add (a b : GaussianRat) :
    mEq (mAdd (mScale a I8m) (mScale b I8m)) (mScale (gAdd a b) I8m) :=
  QB2Ladder.qb2l_mScale_add_coeff a b I8m

/-! ## B. the two closed constant blocks -/

/-- The Clifford algebra and the exact spin commutators. -/
theorem IT5_ar_dirac_clifford_and_spin_commutators :
    IT5_ar_dirac_clifford_and_spin_commutators_stmt := by
  unfold IT5_ar_dirac_clifford_and_spin_commutators_stmt
  unfold Am BTm G5m S2m BUp BDn PUp PDn acm8 cmm8 I8m g2i
  unfold AT1.kron42 kron QB0.succ3 AT1.ki42 AT1.kj42 ki4 kj4
  unfold p1m p2m p3m i2 E00 E11 sigma sigma0 sigma1 sigma2 sigma3
  unfold mMul mAdd mSub mScale mOne mZero mEq gEq gMul gOne gZero gNeg gOfRat
  decide

/-- The chiral weak sector together with the three doublet charge patterns. -/
theorem IT5_ar_dirac_chiral_weak_and_doublets :
    IT5_ar_dirac_chiral_weak_and_doublets_stmt := by
  unfold IT5_ar_dirac_chiral_weak_and_doublets_stmt
  unfold PLm PRm Vp Vm T3d S2m I8m tauUp tauDn cmm8
  unfold AT1.kron42 kron AT1.ki42 AT1.kj42 ki4 kj4
  unfold p3m i2 sigma sigma0 sigma1 sigma2 sigma3
  unfold mMul mAdd mSub mScale mOne mZero mEq gEq gMul gOne gZero gNeg gHalf
  unfold chargeQ coupGV
  unfold hyperY
  decide


/-! ## C. the closed constants and the universal mass shell -/

/-- The ten constant anticommutators: the three `A_a` against one another, the
six `A_a` against the two isospin mass insertions, and the two mass insertions
against each other. -/
theorem IT5_acm_const :
    mEq (ACM (Am 0) (Am 1)) (mZero 8) ∧
    mEq (ACM (Am 0) (Am 2)) (mZero 8) ∧
    mEq (ACM (Am 1) (Am 2)) (mZero 8) ∧
    mEq (ACM (Am 0) BUp) (mZero 8) ∧
    mEq (ACM (Am 1) BUp) (mZero 8) ∧
    mEq (ACM (Am 2) BUp) (mZero 8) ∧
    mEq (ACM (Am 0) BDn) (mZero 8) ∧
    mEq (ACM (Am 1) BDn) (mZero 8) ∧
    mEq (ACM (Am 2) BDn) (mZero 8) ∧
    mEq (ACM BUp BDn) (mZero 8) := by
  unfold ACM mAdd Am BUp BDn mZero AT1.kron42 kron QB0.succ3 AT1.ki42 AT1.kj42 ki4 kj4
  unfold p1m p2m i2 E00 E11 sigma sigma0 sigma1 sigma2 sigma3 mMul mEq gEq gMul gOne gZero
  decide

/-- The five constant squares: the three `A_a` and the two isospin mass
insertions. -/
theorem IT5_sq_const :
    mEq (mMul (Am 0) (Am 0)) I8m ∧
    mEq (mMul (Am 1) (Am 1)) I8m ∧
    mEq (mMul (Am 2) (Am 2)) I8m ∧
    mEq (mMul BUp BUp) PUp ∧
    mEq (mMul BDn BDn) PDn := by
  unfold Am BUp BDn PUp PDn I8m AT1.kron42 kron QB0.succ3 AT1.ki42 AT1.kj42 ki4 kj4
  unfold p1m p2m i2 E00 E11 sigma sigma0 sigma1 sigma2 sigma3 mMul mOne mEq gEq gMul gOne gZero
  decide

/-- A share-scaled anticommutator vanishes whenever the unscaled one does. -/
theorem acm_go (a b : RatV3) (X Y : GMat 8) (h : mEq (ACM X Y) (mZero 8)) :
    mEq (ACM (mScale (gOfRat a) X) (mScale (gOfRat b) Y)) (mZero 8) :=
  acm_scale (gOfRat a) (gOfRat b) X Y h

/-- A share-scaled matrix whose unscaled square is known squares to the scaled
square. -/
theorem gofrat_sq (a : RatV3) (X P : GMat 8) (hX : mEq (mMul X X) P) :
    mEq (mMul (mScale (gOfRat a) X) (mScale (gOfRat a) X))
        (mScale (gOfRat (qMul a a)) P) :=
  QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mScale_mMul (gOfRat a) (gOfRat a) X X)
    (QB2Ladder.qb2l_mEq_trans
      (QB2Ladder.qb2l_mScale_congr (bt3_gEq_refl _) hX)
      (QB2Ladder.qb2l_mScale_congr (QB2.qb2_gMul_gOfRat a a)
        (QB2Ladder.qb2l_mEq_refl _)))

/-- A pair of vanishing left anticommutators, combined. -/
theorem acm_zero_l {n : Nat} {A B C : GMat n}
    (hA : mEq (ACM A C) (mZero n)) (hB : mEq (ACM B C) (mZero n)) :
    mEq (ACM (mAdd A B) C) (mZero n) :=
  QB2Ladder.qb2l_mEq_trans (acm_add_l A B C) (zero_add2 _ _ hA hB)

/-- A pair of vanishing right anticommutators, combined. -/
theorem acm_zero_r {n : Nat} {A B C : GMat n}
    (hA : mEq (ACM A B) (mZero n)) (hB : mEq (ACM A C) (mZero n)) :
    mEq (ACM A (mAdd B C)) (mZero n) :=
  QB2Ladder.qb2l_mEq_trans (acm_add_r A B C) (zero_add2 _ _ hA hB)

/-- A three-term left sum against a two-term right sum: six vanishing cross
anticommutators make the whole vanish. -/
theorem acm_3_2_zero {n : Nat} (X1 X2 X3 Y1 Y2 : GMat n)
    (h11 : mEq (ACM X1 Y1) (mZero n)) (h12 : mEq (ACM X1 Y2) (mZero n))
    (h21 : mEq (ACM X2 Y1) (mZero n)) (h22 : mEq (ACM X2 Y2) (mZero n))
    (h31 : mEq (ACM X3 Y1) (mZero n)) (h32 : mEq (ACM X3 Y2) (mZero n)) :
    mEq (ACM (mAdd (mAdd X1 X2) X3) (mAdd Y1 Y2)) (mZero n) :=
  acm_zero_l (acm_zero_l (acm_zero_r h11 h12) (acm_zero_r h21 h22))
    (acm_zero_r h31 h32)

/-- The momentum block squares to the squared momentum on the identity. -/
theorem pmom_sq (q1 q2 q3 : RatV3) :
    mEq (mMul (Pmom q1 q2 q3) (Pmom q1 q2 q3))
        (mScale (gOfRat (pSq q1 q2 q3)) I8m) := by
  obtain ⟨h01, h02, h12, h0p, h1p, h2p, h0d, h1d, h2d, hpd⟩ := IT5_acm_const
  obtain ⟨s0, s1, s2, sp, sd⟩ := IT5_sq_const
  have e1 := gofrat_sq q1 (Am 0) I8m s0
  have e2 := gofrat_sq q2 (Am 1) I8m s1
  have e3 := gofrat_sq q3 (Am 2) I8m s2
  have hq1 : mEq (ACM (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1))) (mZero 8) :=
    acm_go q1 q2 (Am 0) (Am 1) h01
  have hq2 : mEq (ACM (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q3) (Am 2))) (mZero 8) :=
    acm_go q1 q3 (Am 0) (Am 2) h02
  have hq3 : mEq (ACM (mScale (gOfRat q2) (Am 1)) (mScale (gOfRat q3) (Am 2))) (mZero 8) :=
    acm_go q2 q3 (Am 1) (Am 2) h12
  have hstep1 :
      mEq (mMul (mAdd (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)))
                       (mScale (gOfRat q3) (Am 2)))
               (mAdd (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)))
                     (mScale (gOfRat q3) (Am 2))))
          (mAdd (mMul (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)))
                      (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1))))
                (mMul (mScale (gOfRat q3) (Am 2)) (mScale (gOfRat q3) (Am 2)))) :=
    sq_sum2 _ _ (acm_zero_l hq2 hq3)
  have hstep2 :
      mEq (mAdd (mMul (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)))
                      (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1))))
                (mMul (mScale (gOfRat q3) (Am 2)) (mScale (gOfRat q3) (Am 2))))
          (mAdd (mAdd (mMul (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q1) (Am 0)))
                      (mMul (mScale (gOfRat q2) (Am 1)) (mScale (gOfRat q2) (Am 1))))
                (mMul (mScale (gOfRat q3) (Am 2)) (mScale (gOfRat q3) (Am 2)))) :=
    QB2Ladder.qb2l_mAdd_congr (sq_sum2 _ _ hq1) (QB2Ladder.qb2l_mEq_refl _)
  have c12 :
      mEq (mAdd (mScale (gOfRat (qMul q1 q1)) I8m) (mScale (gOfRat (qMul q2 q2)) I8m))
          (mScale (gOfRat (qAdd (qMul q1 q1) (qMul q2 q2))) I8m) :=
    QB2Ladder.qb2l_mEq_trans
      (QB2Ladder.qb2l_mScale_add_coeff (gOfRat (qMul q1 q1)) (gOfRat (qMul q2 q2)) I8m)
      (QB2Ladder.qb2l_mScale_congr (gadd_ofRat (qMul q1 q1) (qMul q2 q2))
        (QB2Ladder.qb2l_mEq_refl _))
  have c123 :
      mEq (mAdd (mAdd (mScale (gOfRat (qMul q1 q1)) I8m) (mScale (gOfRat (qMul q2 q2)) I8m))
                (mScale (gOfRat (qMul q3 q3)) I8m))
          (mScale (gOfRat (qAdd (qAdd (qMul q1 q1) (qMul q2 q2)) (qMul q3 q3))) I8m) :=
    QB2Ladder.qb2l_mEq_trans
      (QB2Ladder.qb2l_mAdd_congr c12 (QB2Ladder.qb2l_mEq_refl _))
      (QB2Ladder.qb2l_mEq_trans
        (QB2Ladder.qb2l_mScale_add_coeff (gOfRat (qAdd (qMul q1 q1) (qMul q2 q2)))
          (gOfRat (qMul q3 q3)) I8m)
        (QB2Ladder.qb2l_mScale_congr
          (gadd_ofRat (qAdd (qMul q1 q1) (qMul q2 q2)) (qMul q3 q3))
          (QB2Ladder.qb2l_mEq_refl _)))
  refine QB2Ladder.qb2l_mEq_trans hstep1 ?_
  refine QB2Ladder.qb2l_mEq_trans hstep2 ?_
  refine QB2Ladder.qb2l_mEq_trans
    (QB2Ladder.qb2l_mAdd_congr (QB2Ladder.qb2l_mAdd_congr e1 e2) e3) ?_
  exact c123

/-- The isospin mass block squares to the two squared masses on the two isospin
projectors. -/
theorem miso_sq (mu md : RatV3) :
    mEq (mMul (Miso mu md) (Miso mu md))
        (mAdd (mScale (gOfRat (qMul mu mu)) PUp) (mScale (gOfRat (qMul md md)) PDn)) := by
  obtain ⟨h01, h02, h12, h0p, h1p, h2p, h0d, h1d, h2d, hpd⟩ := IT5_acm_const
  obtain ⟨s0, s1, s2, sp, sd⟩ := IT5_sq_const
  have e1 := gofrat_sq mu BUp PUp sp
  have e2 := gofrat_sq md BDn PDn sd
  have hcross : mEq (ACM (mScale (gOfRat mu) BUp) (mScale (gOfRat md) BDn)) (mZero 8) :=
    acm_go mu md BUp BDn hpd
  refine QB2Ladder.qb2l_mEq_trans (sq_sum2 _ _ hcross) ?_
  exact QB2Ladder.qb2l_mAdd_congr e1 e2

/-- The momentum block and the isospin block anticommute: the six cross
anticommutators vanish. -/
theorem acm_pmom_miso (q1 q2 q3 mu md : RatV3) :
    mEq (ACM (Pmom q1 q2 q3) (Miso mu md)) (mZero 8) := by
  obtain ⟨h01, h02, h12, h0p, h1p, h2p, h0d, h1d, h2d, hpd⟩ := IT5_acm_const
  exact acm_3_2_zero
    (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)) (mScale (gOfRat q3) (Am 2))
    (mScale (gOfRat mu) BUp) (mScale (gOfRat md) BDn)
    (acm_go q1 mu (Am 0) BUp h0p) (acm_go q1 md (Am 0) BDn h0d)
    (acm_go q2 mu (Am 1) BUp h1p) (acm_go q2 md (Am 1) BDn h1d)
    (acm_go q3 mu (Am 2) BUp h2p) (acm_go q3 md (Am 2) BDn h2d)

/-- The sum of the momentum block and the isospin block squares to the sum of
their squares. -/
theorem pmiso_sq (q1 q2 q3 mu md : RatV3) :
    mEq (mMul (mAdd (Pmom q1 q2 q3) (Miso mu md)) (mAdd (Pmom q1 q2 q3) (Miso mu md)))
        (mAdd (mScale (gOfRat (pSq q1 q2 q3)) I8m)
              (mAdd (mScale (gOfRat (qMul mu mu)) PUp) (mScale (gOfRat (qMul md md)) PDn))) := by
  refine QB2Ladder.qb2l_mEq_trans (sq_sum2 _ _ (acm_pmom_miso q1 q2 q3 mu md)) ?_
  exact QB2Ladder.qb2l_mAdd_congr (pmom_sq q1 q2 q3) (miso_sq mu md)

/-- The universal mass shell: the co-rotating operator squares to the lapse
square times the sum of the momentum square and the two isospin mass squares. -/
theorem h0_sq (N q1 q2 q3 mu md : RatV3) :
    mEq (mMul (H0 N q1 q2 q3 mu md) (H0 N q1 q2 q3 mu md)) (H0sq N q1 q2 q3 mu md) := by
  have h1 :
      mEq (mMul (H0 N q1 q2 q3 mu md) (H0 N q1 q2 q3 mu md))
          (mScale (gMul (gOfRat N) (gOfRat N))
            (mMul (mAdd (Pmom q1 q2 q3) (Miso mu md))
                  (mAdd (Pmom q1 q2 q3) (Miso mu md)))) :=
    QB2Ladder.qb2l_mScale_mMul (gOfRat N) (gOfRat N)
      (mAdd (Pmom q1 q2 q3) (Miso mu md)) (mAdd (Pmom q1 q2 q3) (Miso mu md))
  have h2 :
      mEq (mScale (gMul (gOfRat N) (gOfRat N))
            (mMul (mAdd (Pmom q1 q2 q3) (Miso mu md))
                  (mAdd (Pmom q1 q2 q3) (Miso mu md))))
          (mScale (gOfRat (qMul N N))
            (mMul (mAdd (Pmom q1 q2 q3) (Miso mu md))
                  (mAdd (Pmom q1 q2 q3) (Miso mu md)))) :=
    QB2Ladder.qb2l_mScale_congr (QB2.qb2_gMul_gOfRat N N)
      (QB2Ladder.qb2l_mEq_refl _)
  have h3 :
      mEq (mScale (gOfRat (qMul N N))
            (mMul (mAdd (Pmom q1 q2 q3) (Miso mu md))
                  (mAdd (Pmom q1 q2 q3) (Miso mu md))))
          (mScale (gOfRat (qMul N N))
            (mAdd (mScale (gOfRat (pSq q1 q2 q3)) I8m)
                  (mAdd (mScale (gOfRat (qMul mu mu)) PUp)
                        (mScale (gOfRat (qMul md md)) PDn)))) :=
    QB2Ladder.qb2l_mScale_congr (bt3_gEq_refl _) (pmiso_sq q1 q2 q3 mu md)
  refine QB2Ladder.qb2l_mEq_trans (QB2Ladder.qb2l_mEq_trans h1 h2) ?_
  refine QB2Ladder.qb2l_mEq_trans h3 ?_
  unfold H0sq
  refine QB2Ladder.qb2l_mScale_congr (bt3_gEq_refl _) ?_
  exact QB2Ladder.qb2l_mEq_symm
    (QB2Ladder.qb2l_mAdd_assoc
      (mScale (gOfRat (pSq q1 q2 q3)) I8m)
      (mScale (gOfRat (qMul mu mu)) PUp)
      (mScale (gOfRat (qMul md md)) PDn))

/-! ## D. the two `IT3` defect identities -/

/-- The two-variable reflection environment on `(eps, m)`. -/
def it5env2 (a b : RatV3) : Nat → RatV3 := fun i => if i = 0 then a else b

/-- The observed and the leaking mass squares add back to the mass square. -/
theorem it5_mobs_leak (m eps : RatV3) :
    qEq (qAdd (mObsSq m eps) (mLeakSq m eps)) (qMul m m) := by
  unfold mObsSq mLeakSq
  exact qRing_eq (it5env2 eps m)
    (RExpr.add
      (RExpr.mul
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
      (RExpr.mul
        (RExpr.mul (RExpr.const 4) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
    (RExpr.mul (RExpr.var 1) (RExpr.var 1)) rfl

/-- Three times the product of the observed and the leaking mass squares is the
`IT3` observation defect times the fourth power of the mass. -/
theorem it5_defect_prod (m eps : RatV3) :
    qEq (qMul qThree (qMul (mObsSq m eps) (mLeakSq m eps)))
        (qMul (it3Defect eps) (qMul (qMul m m) (qMul m m))) := by
  unfold mObsSq mLeakSq it3Defect
  exact qRing_eq (it5env2 eps m)
    (RExpr.mul (RExpr.const 3)
      (RExpr.mul
        (RExpr.mul
          (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0)))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1)))
        (RExpr.mul
          (RExpr.mul (RExpr.const 4) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))
    (RExpr.mul
      (RExpr.mul
        (RExpr.mul (RExpr.const 12) (RExpr.var 0))
        (RExpr.sub (RExpr.const 1) (RExpr.mul (RExpr.const 4) (RExpr.var 0))))
      (RExpr.mul
        (RExpr.mul (RExpr.var 1) (RExpr.var 1))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

/-- The universal mass shell together with the observation-defect split. -/
theorem IT5_ar_dirac_kerr_mass_shell_and_it3_defect :
    IT5_ar_dirac_kerr_mass_shell_and_it3_defect_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro N q1 q2 q3 mu md
    exact h0_sq N q1 q2 q3 mu md
  · intro m eps
    exact it5_mobs_leak m eps
  · intro m eps
    exact it5_defect_prod m eps

end IT5

end Qubiticks
