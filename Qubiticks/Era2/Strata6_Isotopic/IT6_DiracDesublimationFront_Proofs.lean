import Qubiticks.Era2.Strata6_Isotopic.IT6_DiracDesublimationFront_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_SpacetimeLadder_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.6 — PROOFS.

The closed constant blocks (the projector algebra, the four generator
front hypotheses and the volume-chirality identities) are decided outright
over the opened literal eight-by-eight Gaussian matrices.  The coin and
shift identities are proved **structurally** from the front hypotheses:
the coin is split into its mass part and its sine part, the two parts
commute, the sine part squares onto the projector combination, and the
cross terms cancel through the anticommutation relations; the shift squares
onto the circle share through the involution; and the front is unitary on
the circles by the one-directional chain.  The dispersion identities follow
from the same split, and the 3D traces reduce through a five-group
expansion of the triple shift against a constant trace table decided
outright.  No decision procedure branches on a proposition anywhere in
the terms.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 16000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT6

open Qubiticks
open Qubiticks.RingKit
open QB2Ladder QB2

/-! ## A. the trace machinery for the eight-dimensional carrier -/

theorem it6_foldr_distrib (L : List (Fin 8)) (f g : Fin 8 → GaussianRat) :
    gEq (L.foldr (fun k acc => gAdd (gAdd (f k) (g k)) acc) gZero)
      (gAdd (L.foldr (fun k acc => gAdd (f k) acc) gZero)
        (L.foldr (fun k acc => gAdd (g k) acc) gZero)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | cons x xs ih =>
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih) ?_
    exact QB0.qb0_gAdd_mid (f x) (g x)
      (xs.foldr (fun k acc => gAdd (f k) acc) gZero)
      (xs.foldr (fun k acc => gAdd (g k) acc) gZero)

theorem it6_foldr_scale (k : GaussianRat) (L : List (Fin 8))
    (f : Fin 8 → GaussianRat) :
    gEq (L.foldr (fun i acc => gAdd (gMul k (f i)) acc) gZero)
      (gMul k (L.foldr (fun i acc => gAdd (f i) acc) gZero)) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gMul_zero_r k)
  | cons x xs ih =>
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih) ?_
    exact bt3_gEq_symm
      (bt3_gMul_distrib_l k (f x)
        (xs.foldr (fun i acc => gAdd (f i) acc) gZero))

theorem it6_foldr_congr {L : List (Fin 8)} {f g : Fin 8 → GaussianRat}
    (h : ∀ i, gEq (f i) (g i)) :
    gEq (L.foldr (fun k acc => gAdd (f k) acc) gZero)
      (L.foldr (fun k acc => gAdd (g k) acc) gZero) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih => exact bt3_gAdd_congr (h x) ih

theorem it6_foldr_zero8 (L : List (Fin 8)) :
    gEq (L.foldr (fun _ acc => gAdd gZero acc) gZero) gZero := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih => exact bt3_gEq_trans (bt3_gAdd_zero_l _) ih

theorem it6_mTr_add (A B : GMat 8) :
    gEq (mTr (mAdd A B)) (gAdd (mTr A) (mTr B)) := by
  unfold mTr
  exact it6_foldr_distrib (List.finRange 8) (fun i => A i i) (fun i => B i i)

theorem it6_mTr_scale (k : GaussianRat) (A : GMat 8) :
    gEq (mTr (mScale k A)) (gMul k (mTr A)) := by
  unfold mTr
  exact it6_foldr_scale k (List.finRange 8) (fun i => A i i)

theorem it6_mTr_congr {A B : GMat 8} (h : mEq A B) : gEq (mTr A) (mTr B) := by
  unfold mTr
  exact it6_foldr_congr (fun i => h i i)

theorem it6_mTr_zero : gEq (mTr (mZero 8)) gZero := by
  unfold mTr
  exact it6_foldr_zero8 (List.finRange 8)


/-! ## B. the closed constant blocks -/

theorem it6_const_projectors :
    mEq (mMul IT5.PUp IT5.PDn) (mZero 8) ∧
    mEq (mMul IT5.PDn IT5.PUp) (mZero 8) ∧
    mEq (mMul IT5.PUp IT5.PUp) IT5.PUp ∧
    mEq (mMul IT5.PDn IT5.PDn) IT5.PDn ∧
    mEq (mMul IT5.PUp IT5.BUp) IT5.BUp ∧
    mEq (mMul IT5.BUp IT5.PUp) IT5.BUp ∧
    mEq (mMul IT5.PDn IT5.BDn) IT5.BDn ∧
    mEq (mMul IT5.BDn IT5.PDn) IT5.BDn ∧
    mEq (mMul IT5.PUp IT5.BDn) (mZero 8) ∧
    mEq (mMul IT5.BDn IT5.PUp) (mZero 8) ∧
    mEq (mMul IT5.PDn IT5.BUp) (mZero 8) ∧
    mEq (mMul IT5.BUp IT5.PDn) (mZero 8) ∧
    mEq (mMul IT5.BUp IT5.BDn) (mZero 8) ∧
    mEq (mMul IT5.BDn IT5.BUp) (mZero 8) ∧
    mEq (dagger IT5.PUp) IT5.PUp ∧
    mEq (dagger IT5.PDn) IT5.PDn ∧
    mEq (dagger IT5.BUp) IT5.BUp ∧
    mEq (dagger IT5.BDn) IT5.BDn ∧
    mEq (dagger IT5.I8m) IT5.I8m ∧
    mEq (mMul IT5.BUp IT5.BUp) IT5.PUp ∧
    mEq (mMul IT5.BDn IT5.BDn) IT5.PDn := by
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11; try unfold IT5.i2
  try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold mMul; try unfold mOne; try unfold mZero; try unfold mAdd; try unfold mScale
  try unfold dagger; try unfold mEq; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  decide

theorem it6_front_hyp_insts :
    frontHyp (IT5.Am 0) ∧ frontHyp (IT5.Am 1) ∧ frontHyp (IT5.Am 2) ∧
    frontHyp IT5.G5m := by
  try unfold frontHyp; try unfold IT5.Am; try unfold IT5.G5m; try unfold IT5.acm8
  try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold IT5.i2; try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.BUp; try unfold IT5.BDn; try unfold IT5.I8m
  try unfold IT5.E00; try unfold IT5.E11
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold mEq; try unfold mMul; try unfold mAdd; try unfold mOne; try unfold mZero
  try unfold mScale; try unfold mNeg; try unfold dagger
  try unfold gEq; try unfold gMul; try unfold gAdd; try unfold gOne; try unfold gZero
  try unfold gNeg; try unfold gConj; try unfold gOfRat
  decide

theorem it6_vol_chirality :
    mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BUp))
        (mScale (gNeg gOne) (mMul IT5.G5m IT5.PUp)) ∧
    mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BDn))
        (mScale (gNeg gOne) (mMul IT5.G5m IT5.PDn)) := by
  try unfold IT5.Am; try unfold IT5.BUp; try unfold IT5.BDn; try unfold IT5.G5m
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold mMul; try unfold mScale; try unfold mOne; try unfold mZero
  try unfold mEq; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj
  decide

/-- The Hermitian constants of the isospin sector. -/
theorem it6_herm_constants :
    mEq (dagger IT5.PUp) IT5.PUp ∧
    mEq (dagger IT5.PDn) IT5.PDn ∧
    mEq (dagger IT5.BUp) IT5.BUp ∧
    mEq (dagger IT5.BDn) IT5.BDn ∧
    mEq (dagger IT5.I8m) IT5.I8m ∧
    mEq (mMul IT5.BUp IT5.BUp) IT5.PUp ∧
    mEq (mMul IT5.BDn IT5.BDn) IT5.PDn := by
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11; try unfold IT5.i2
  try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold dagger; try unfold mEq; try unfold gEq; try unfold gMul
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj
  decide

/-- The conjugate of the shift scalar: `conj(−i S) = i S`. -/
theorem it6_gConj_iS (s : RatV3) :
    gEq (gConj (gNeg (gMul gI (gOfRat s)))) (gMul gI (gOfRat s)) := by
  have h1 : gEq (gConj (gNeg (gMul gI (gOfRat s))))
      (gNeg (gConj (gMul gI (gOfRat s)))) := qb2l_gConj_gNeg _
  have h2 : gEq (gConj (gMul gI (gOfRat s)))
      (gMul (gNeg gI) (gOfRat s)) :=
    bt3_gEq_trans (qb2l_gConj_mul gI (gOfRat s))
      (bt3_gMul_congr qb2l_gConj_gI (qb2l_gConj_gOfRat s))
  have h3 : gEq (gNeg (gMul (gNeg gI) (gOfRat s))) (gMul gI (gOfRat s)) :=
    gRing_eq (fun i => if i = 0 then gOfRat s else gI)
      (RExpr.neg (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 0)))
      (RExpr.mul (RExpr.var 1) (RExpr.var 0)) rfl
  exact bt3_gEq_trans h1 (bt3_gEq_trans (bt3_gNeg_congr h2) h3)

/-- The mass part `M = Cu P_up + Cd P_dn` of the coin. -/
def M8 (Cu Cd : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)

/-- The sine part `N = Su B_up + Sd B_dn` of the coin. -/
def N8 (Su Sd : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)

/-- The coin split: `C8 = M − i N`. -/
theorem it6_C8_split (Cu Su Cd Sd : RatV3) :
    mEq (C8 Cu Su Cd Sd)
      (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))) := by
  unfold C8 M8 N8
  have hs1 : gEq (gNeg (gMul gI (gOfRat Su))) (gMul (gNeg gI) (gOfRat Su)) :=
    gRing_eq (fun i => if i = 0 then gOfRat Su else gI)
      (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
      (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 0)) rfl
  have hs2 : gEq (gNeg (gMul gI (gOfRat Sd))) (gMul (gNeg gI) (gOfRat Sd)) :=
    gRing_eq (fun i => if i = 0 then gOfRat Sd else gI)
      (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
      (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 0)) rfl
  have hA2 : mEq (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
      (mScale (gNeg gI) (mScale (gOfRat Su) IT5.BUp)) :=
    qb2l_mEq_trans
      (qb2l_mScale_congr hs1 (qb2l_mEq_refl _))
      (qb2l_mScale_assoc (gNeg gI) (gOfRat Su) IT5.BUp)
  have hA4 : mEq (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)
      (mScale (gNeg gI) (mScale (gOfRat Sd) IT5.BDn)) :=
    qb2l_mEq_trans
      (qb2l_mScale_congr hs2 (qb2l_mEq_refl _))
      (qb2l_mScale_assoc (gNeg gI) (gOfRat Sd) IT5.BDn)
  have hN : mEq (mAdd (mScale (gNeg gI) (mScale (gOfRat Su) IT5.BUp))
        (mScale (gNeg gI) (mScale (gOfRat Sd) IT5.BDn)))
      (mScale (gNeg gI) (mAdd (mScale (gOfRat Su) IT5.BUp)
                          (mScale (gOfRat Sd) IT5.BDn))) :=
    qb2l_mEq_symm (qb2l_mScale_add (gNeg gI) (mScale (gOfRat Su) IT5.BUp)
      (mScale (gOfRat Sd) IT5.BDn))
  have s1 : mEq (mAdd (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)))
      (mAdd (mScale (gOfRat Cd) IT5.PDn)
        (mAdd (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
              (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))) :=
    qb2l_mEq_trans
      (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))
      (qb2l_mEq_trans
        (qb2l_mAdd_congr (qb2l_mAdd_comm _ _) (qb2l_mEq_refl _))
        (qb2l_mAdd_assoc _ _ _))
  have hswap : mEq (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)))
      (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn))
        (mAdd (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
              (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))) :=
    qb2l_mEq_trans
      (qb2l_mEq_trans (qb2l_mAdd_assoc _ _ _)
        (qb2l_mAdd_congr (qb2l_mEq_refl _) s1))
      (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))
  exact qb2l_mEq_trans hswap
    (qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mEq_trans (qb2l_mAdd_congr hA2 hA4) hN))

/-- The conjugate coin split: `C8† = M + i N`. -/
theorem it6_C8dagger_split (Cu Su Cd Sd : RatV3) :
    mEq (dagger (C8 Cu Su Cd Sd))
      (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd))) := by
  obtain ⟨hPUp, hPDn, hBUp, hBDn, _⟩ := it6_herm_constants
  unfold C8 M8 N8
  have s1 : mEq (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gMul gI (gOfRat Sd)) IT5.BDn)))
      (mAdd (mScale (gOfRat Cd) IT5.PDn)
        (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
              (mScale (gMul gI (gOfRat Sd)) IT5.BDn))) :=
    qb2l_mEq_trans
      (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))
      (qb2l_mEq_trans
        (qb2l_mAdd_congr (qb2l_mAdd_comm _ _) (qb2l_mEq_refl _))
        (qb2l_mAdd_assoc _ _ _))
  have hswap : mEq (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gMul gI (gOfRat Su)) IT5.BUp))
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gMul gI (gOfRat Sd)) IT5.BDn)))
      (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn))
        (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
              (mScale (gMul gI (gOfRat Sd)) IT5.BDn))) :=
    qb2l_mEq_trans
      (qb2l_mEq_trans (qb2l_mAdd_assoc _ _ _)
        (qb2l_mAdd_congr (qb2l_mEq_refl _) s1))
      (qb2l_mEq_symm (qb2l_mAdd_assoc _ _ _))
  have hN : mEq (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
        (mScale (gMul gI (gOfRat Sd)) IT5.BDn))
      (mScale gI (mAdd (mScale (gOfRat Su) IT5.BUp)
                      (mScale (gOfRat Sd) IT5.BDn))) :=
    qb2l_mEq_trans
      (qb2l_mAdd_congr
        (qb2l_mScale_assoc gI (gOfRat Su) IT5.BUp)
        (qb2l_mScale_assoc gI (gOfRat Sd) IT5.BDn))
      (qb2l_mEq_symm (qb2l_mScale_add gI (mScale (gOfRat Su) IT5.BUp)
        (mScale (gOfRat Sd) IT5.BDn)))
  have hd : mEq (dagger (C8 Cu Su Cd Sd))
      (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gMul gI (gOfRat Su)) IT5.BUp))
        (mAdd (mScale (gOfRat Cd) IT5.PDn)
              (mScale (gMul gI (gOfRat Sd)) IT5.BDn))) := by
    have h1 := qb2l_dagger_add
      (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
      (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))
    have h1b := qb2l_dagger_add (mScale (gOfRat Cu) IT5.PUp)
      (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
    have h1c := qb2l_dagger_add (mScale (gOfRat Cd) IT5.PDn)
      (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)
    have h2 := qb2l_mAdd_congr
      (qb2l_mAdd_congr
        (qb2l_mEq_trans (qb2l_dagger_scale (gOfRat Cu) IT5.PUp)
          (qb2l_mScale_congr (qb2l_gConj_gOfRat Cu) hPUp))
        (qb2l_mEq_trans
          (qb2l_dagger_scale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)
          (qb2l_mScale_congr (it6_gConj_iS Su) hBUp)))
      (qb2l_mAdd_congr
        (qb2l_mEq_trans (qb2l_dagger_scale (gOfRat Cd) IT5.PDn)
          (qb2l_mScale_congr (qb2l_gConj_gOfRat Cd) hPDn))
        (qb2l_mEq_trans
          (qb2l_dagger_scale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)
          (qb2l_mScale_congr (it6_gConj_iS Sd) hBDn)))
    exact qb2l_mEq_trans h1 (qb2l_mEq_trans (qb2l_mAdd_congr h1b h1c) h2)
  exact qb2l_mEq_trans hd
    (qb2l_mEq_trans hswap
      (qb2l_mAdd_congr (qb2l_mEq_refl _) hN))


/-! ## D. the coin square and the shift square -/

/-- The two-by-two product expansion. -/
theorem it6_mul2x2 {A B C D : GMat 8} :
    mEq (mMul (mAdd A B) (mAdd C D))
      (mAdd (mAdd (mMul A C) (mMul A D))
        (mAdd (mMul B C) (mMul B D))) :=
  qb2l_mEq_trans (qb2l_mMul_add_l A B (mAdd C D))
    (qb2l_mAdd_congr (qb2l_mMul_add_r A C D) (qb2l_mMul_add_r B C D))

/-- `−i · i = 1`. -/
theorem it6_negI_mul_I : gEq (gMul (gNeg gI) gI) gOne :=
  bt3_gEq_trans (SetoidRing.negMulL gaussRing gI gI)
    (bt3_gEq_trans (bt3_gNeg_congr qb2l_gMul_gI_sq) (qb2l_gNeg_gNeg gOne))

/-- `i + (−i) = 0`. -/
theorem it6_I_add_negI : gEq (gAdd gI (gNeg gI)) gZero :=
  gRing_eq (fun _ => gI) (RExpr.add (RExpr.var 0) (RExpr.neg (RExpr.var 0)))
    (RExpr.const 0) rfl

/-- A sum whose second summand is zero collapses. -/
theorem it6_add_zero_right {A B : GMat 8} (h : mEq B (mZero 8)) :
    mEq (mAdd A B) A :=
  qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl _) h) (qb2l_mAdd_zero_r _)

/-- A sum whose first summand is zero collapses. -/
theorem it6_add_zero_left {A B : GMat 8} (h : mEq A (mZero 8)) :
    mEq (mAdd A B) B :=
  qb2l_mEq_trans (qb2l_mAdd_congr h (qb2l_mEq_refl _)) (qb2l_mAdd_zero_l _)

/-- A scaled zero matrix is zero. -/
theorem it6_scale_zero (c : GaussianRat) : mEq (mScale c (mZero 8)) (mZero 8) :=
  qb2l_mScale_zero c

theorem it6_collapse_mid {T11 T22 : GMat 8} :
    mEq (mAdd (mAdd T11 (mZero 8)) (mAdd (mZero 8) T22)) (mAdd T11 T22) :=
  qb2l_mAdd_congr
    (it6_add_zero_right (qb2l_mEq_refl (mZero 8)))
    (it6_add_zero_left (qb2l_mEq_refl (mZero 8)))

/-- The mass part squares onto the projector combination. -/
theorem it6_M8_sq (Cu Cd : RatV3) :
    mEq (mMul (M8 Cu Cd) (M8 Cu Cd))
      (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)) := by
  obtain ⟨hPpdn, hdpup, hpup, hpdn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := it6_const_projectors
  have h1 : mEq
      (mMul (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn))
            (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)))
      (mAdd (mAdd (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cu) IT5.PUp))
            (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)))
        (mAdd (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Cu) IT5.PUp))
              (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Cd) IT5.PDn)))) :=
    it6_mul2x2
  have h2 : mEq (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cu) IT5.PUp))
      (mScale (gOfRat (qMul Cu Cu)) IT5.PUp) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Cu) (gOfRat Cu) IT5.PUp IT5.PUp)
      (qb2l_mScale_congr (qb2_gMul_gOfRat Cu Cu) hpup)
  have h3 : mEq (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Cu) (gOfRat Cd) IT5.PUp IT5.PDn)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hPpdn)
        (it6_scale_zero _))
  have h4 : mEq (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Cu) IT5.PUp))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Cd) (gOfRat Cu) IT5.PDn IT5.PUp)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hdpup)
        (it6_scale_zero _))
  have h5 : mEq (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Cd) IT5.PDn))
      (mScale (gOfRat (qMul Cd Cd)) IT5.PDn) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Cd) (gOfRat Cd) IT5.PDn IT5.PDn)
      (qb2l_mScale_congr (qb2_gMul_gOfRat Cd Cd) hpdn)
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans
      (qb2l_mAdd_congr
        (qb2l_mAdd_congr h2 h3)
        (qb2l_mAdd_congr h4 h5))
      it6_collapse_mid)

/-- The sine part squares onto the projector combination. -/
theorem it6_N8_sq (Su Sd : RatV3) :
    mEq (mMul (N8 Su Sd) (N8 Su Sd))
      (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
            (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbbd, hbdb, _, _, _, _, _, hbup2, hbdn2⟩ := it6_const_projectors
  have h1 : mEq
      (mMul (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn))
            (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)))
      (mAdd (mAdd (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Su) IT5.BUp))
            (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)))
        (mAdd (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Su) IT5.BUp))
              (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Sd) IT5.BDn)))) :=
    it6_mul2x2
  have h2 : mEq (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Su) IT5.BUp))
      (mScale (gOfRat (qMul Su Su)) IT5.PUp) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Su) (gOfRat Su) IT5.BUp IT5.BUp)
      (qb2l_mScale_congr (qb2_gMul_gOfRat Su Su) hbup2)
  have h3 : mEq (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Su) (gOfRat Sd) IT5.BUp IT5.BDn)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hbbd)
        (it6_scale_zero _))
  have h4 : mEq (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Su) IT5.BUp))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Sd) (gOfRat Su) IT5.BDn IT5.BUp)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hbdb)
        (it6_scale_zero _))
  have h5 : mEq (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Sd) IT5.BDn))
      (mScale (gOfRat (qMul Sd Sd)) IT5.PDn) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat Sd) (gOfRat Sd) IT5.BDn IT5.BDn)
      (qb2l_mScale_congr (qb2_gMul_gOfRat Sd Sd) hbdn2)
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans
      (qb2l_mAdd_congr
        (qb2l_mAdd_congr h2 h3)
        (qb2l_mAdd_congr h4 h5))
      it6_collapse_mid)

/-- A scaled product whose unscaled product is zero is zero. -/
theorem it6_scaled_zero_prod {P Q : GMat 8} {a b : RatV3}
    (h : mEq (mMul P Q) (mZero 8)) :
    mEq (mMul (mScale (gOfRat a) P) (mScale (gOfRat b) Q)) (mZero 8) :=
  qb2l_mEq_trans
    (qb2l_mScale_mMul (gOfRat a) (gOfRat b) P Q)
    (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) h) (it6_scale_zero _))

/-- A scaled product whose unscaled product is known. -/
theorem it6_scaled_prod {P Q R : GMat 8} {a b : RatV3}
    (h : mEq (mMul P Q) R) :
    mEq (mMul (mScale (gOfRat a) P) (mScale (gOfRat b) Q))
      (mScale (gMul (gOfRat a) (gOfRat b)) R) :=
  qb2l_mEq_trans
    (qb2l_mScale_mMul (gOfRat a) (gOfRat b) P Q)
    (qb2l_mScale_congr (bt3_gEq_refl _) h)

/-- The middle two summands of a four-fold sum swap. -/
theorem it6_swap_mid {A B C D : GMat 8} :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd (mAdd A C) (mAdd B D)) :=
  qb2l_mEq_trans
    (qb2l_mEq_trans (qb2l_mAdd_assoc A B (mAdd C D))
      (qb2l_mAdd_congr (qb2l_mEq_refl A)
        (qb2l_mEq_trans
          (qb2l_mEq_symm (qb2l_mAdd_assoc B C D))
          (qb2l_mEq_trans
            (qb2l_mAdd_congr (qb2l_mAdd_comm B C) (qb2l_mEq_refl D))
            (qb2l_mAdd_assoc C B D)))))
    (qb2l_mEq_symm (qb2l_mAdd_assoc A C (mAdd B D)))

/-- The mass and sine parts commute. -/
theorem it6_MN_comm (Cu Su Cd Sd : RatV3) :
    mEq (mMul (M8 Cu Cd) (N8 Su Sd)) (mMul (N8 Su Sd) (M8 Cu Cd)) := by
  obtain ⟨_, _, _, _, hpupB, pBup, hpdnD, pDdn, hpbdn, hbdup, hpdup, hbpdn,
    _, _, _, _, _, _, _, _, _⟩ := it6_const_projectors
  have hL : mEq (mMul (M8 Cu Cd) (N8 Su Sd))
      (mAdd (mAdd (mScale (gMul (gOfRat Cu) (gOfRat Su)) IT5.BUp) (mZero 8))
        (mAdd (mZero 8) (mScale (gMul (gOfRat Cd) (gOfRat Sd)) IT5.BDn))) := by
    unfold M8 N8
    have hexp : mEq
        (mMul (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn))
              (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)))
        (mAdd (mAdd (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Su) IT5.BUp))
              (mMul (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Sd) IT5.BDn)))
          (mAdd (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Su) IT5.BUp))
                (mMul (mScale (gOfRat Cd) IT5.PDn) (mScale (gOfRat Sd) IT5.BDn)))) :=
      it6_mul2x2
    exact qb2l_mEq_trans hexp
      (qb2l_mAdd_congr
        (qb2l_mAdd_congr
          (it6_scaled_prod (a := Cu) (b := Su) hpupB)
          (it6_scaled_zero_prod (a := Cu) (b := Sd) hpbdn))
        (qb2l_mAdd_congr
          (it6_scaled_zero_prod (a := Cd) (b := Su) hpdup)
          (it6_scaled_prod (a := Cd) (b := Sd) hpdnD)))
  have hR : mEq (mMul (N8 Su Sd) (M8 Cu Cd))
      (mAdd (mAdd (mScale (gMul (gOfRat Su) (gOfRat Cu)) IT5.BUp) (mZero 8))
        (mAdd (mZero 8) (mScale (gMul (gOfRat Sd) (gOfRat Cd)) IT5.BDn))) := by
    unfold N8 M8
    have hexp : mEq
        (mMul (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn))
              (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)))
        (mAdd (mAdd (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Cu) IT5.PUp))
              (mMul (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Cd) IT5.PDn)))
          (mAdd (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Cu) IT5.PUp))
                (mMul (mScale (gOfRat Sd) IT5.BDn) (mScale (gOfRat Cd) IT5.PDn)))) :=
      it6_mul2x2
    exact qb2l_mEq_trans hexp
      (qb2l_mAdd_congr
        (qb2l_mAdd_congr
          (it6_scaled_prod (a := Su) (b := Cu) pBup)
          (it6_scaled_zero_prod (a := Su) (b := Cd) hbpdn))
        (qb2l_mAdd_congr
          (it6_scaled_zero_prod (a := Sd) (b := Cu) hbdup)
          (it6_scaled_prod (a := Sd) (b := Cd) pDdn)))
  have sc1 : gEq (gMul (gOfRat Cu) (gOfRat Su)) (gMul (gOfRat Su) (gOfRat Cu)) :=
    bt3_gMul_comm_l _ _
  have sc2 : gEq (gMul (gOfRat Cd) (gOfRat Sd)) (gMul (gOfRat Sd) (gOfRat Cd)) :=
    bt3_gMul_comm_l _ _
  have hLc : mEq (mAdd (mAdd (mScale (gMul (gOfRat Cu) (gOfRat Su)) IT5.BUp) (mZero 8))
        (mAdd (mZero 8) (mScale (gMul (gOfRat Cd) (gOfRat Sd)) IT5.BDn)))
      (mAdd (mScale (gMul (gOfRat Cu) (gOfRat Su)) IT5.BUp)
            (mScale (gMul (gOfRat Cd) (gOfRat Sd)) IT5.BDn)) :=
    it6_collapse_mid
  have hRc : mEq (mAdd (mAdd (mScale (gMul (gOfRat Su) (gOfRat Cu)) IT5.BUp) (mZero 8))
        (mAdd (mZero 8) (mScale (gMul (gOfRat Sd) (gOfRat Cd)) IT5.BDn)))
      (mAdd (mScale (gMul (gOfRat Su) (gOfRat Cu)) IT5.BUp)
            (mScale (gMul (gOfRat Sd) (gOfRat Cd)) IT5.BDn)) :=
    it6_collapse_mid
  have hsc : mEq (mAdd (mScale (gMul (gOfRat Cu) (gOfRat Su)) IT5.BUp)
        (mScale (gMul (gOfRat Cd) (gOfRat Sd)) IT5.BDn))
      (mAdd (mScale (gMul (gOfRat Su) (gOfRat Cu)) IT5.BUp)
            (mScale (gMul (gOfRat Sd) (gOfRat Cd)) IT5.BDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_congr sc1 (qb2l_mEq_refl _))
      (qb2l_mScale_congr sc2 (qb2l_mEq_refl _))
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans hLc
      (qb2l_mEq_trans hsc
        (qb2l_mEq_trans (qb2l_mEq_symm hRc) (qb2l_mEq_symm hR))))
/-- On the three circles the coin square is the identity. -/
theorem it6_coinSq_circle (Cu Su Cd Sd : RatV3)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (coinSq Cu Su Cd Sd) IT5.I8m := by
  have h1 : mEq (mScale (gOfRat (qAdd (qMul Cu Cu) (qMul Su Su))) IT5.PUp) IT5.PUp :=
    qb2l_mEq_trans
      (qb2l_mScale_congr (qb2_gOfRat_congr hu) (qb2l_mEq_refl _))
      (qb2l_mScale_one _)
  have h2 : mEq (mScale (gOfRat (qAdd (qMul Cd Cd) (qMul Sd Sd))) IT5.PDn) IT5.PDn :=
    qb2l_mEq_trans
      (qb2l_mScale_congr (qb2_gOfRat_congr hd) (qb2l_mEq_refl _))
      (qb2l_mScale_one _)
  have hI : mEq (mAdd IT5.PUp IT5.PDn) IT5.I8m := by
    try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.I8m; try unfold IT5.E00
    try unfold IT5.E11; try unfold IT5.i2; try unfold IT5.p1m; try unfold AT1.kron42
    try unfold kron; try unfold ki4; try unfold kj4; try unfold mAdd; try unfold mOne
    try unfold mZero; try unfold mEq; try unfold gEq; try unfold gMul; try unfold gAdd
    try unfold gOne; try unfold gZero
    decide
  exact qb2l_mEq_trans (qb2l_mAdd_congr h1 h2) hI


/-! ## C. the shift dagger, the shift square and the middle cancellation -/

/-- Dagger of a negated matrix. -/
theorem it6_dagger_mNeg {n : Nat} (A : GMat n) :
    mEq (dagger (mNeg A)) (mNeg (dagger A)) :=
  fun i j => qb2l_gConj_gNeg (A j i)

/-- A four-fold sum whose middle pair cancels collapses to the outer pair. -/
theorem it6_cancel_mid {A B C D : GMat 8} (h : mEq (mAdd B C) (mZero 8)) :
    mEq (mAdd (mAdd A B) (mAdd C D)) (mAdd A D) :=
  qb2l_mEq_trans
    (qb2l_mAdd_assoc A B (mAdd C D))
    (qb2l_mEq_trans
      (qb2l_mAdd_congr (qb2l_mEq_refl A)
        (qb2l_mEq_symm (qb2l_mAdd_assoc B C D)))
      (qb2l_mEq_trans
        (qb2l_mAdd_congr (qb2l_mEq_refl A)
          (qb2l_mAdd_congr h (qb2l_mEq_refl D)))
        (qb2l_mAdd_congr (qb2l_mEq_refl A)
          (it6_add_zero_left (qb2l_mEq_refl (mZero 8))))))

/-- Dagger of the directional shift: the conjugate of `ck I − i sk X` is
`ck I + i sk X` for a Hermitian `X`. -/
theorem it6_shift8_dagger (X : GMat 8) (ck sk : RatV3)
    (hX : mEq (dagger X) X) :
    mEq (dagger (shift8 X ck sk))
      (mAdd (mScale (gOfRat ck) IT5.I8m)
        (mScale (gMul gI (gOfRat sk)) X)) := by
  obtain ⟨_, _, _, _, hIdag, _⟩ := it6_herm_constants
  have h1 : mEq (dagger (shift8 X ck sk))
      (dagger (mAdd (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X)))) :=
    fun i j => bt3_gEq_refl _
  have h2 : mEq (dagger (mAdd (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (dagger (mScale (gOfRat ck) IT5.I8m))
        (dagger (mNeg (mScale (gMul gI (gOfRat sk)) X)))) :=
    qb2l_dagger_add _ _
  have h3 : mEq (dagger (mScale (gOfRat ck) IT5.I8m))
      (mScale (gOfRat ck) IT5.I8m) :=
    qb2l_mEq_trans (qb2l_dagger_scale (gOfRat ck) IT5.I8m)
      (qb2l_mScale_congr (qb2l_gConj_gOfRat ck) hIdag)
  have hc : gEq (gConj (gMul gI (gOfRat sk))) (gMul (gNeg gI) (gOfRat sk)) :=
    bt3_gEq_trans (qb2l_gConj_mul gI (gOfRat sk))
      (bt3_gMul_congr qb2l_gConj_gI (qb2l_gConj_gOfRat sk))
  have h4 : mEq (dagger (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gMul (gNeg gI) (gOfRat sk)) X) :=
    qb2l_mEq_trans (qb2l_dagger_scale (gMul gI (gOfRat sk)) X)
      (qb2l_mScale_congr hc hX)
  have h5 : gEq (gNeg (gMul (gNeg gI) (gOfRat sk))) (gMul gI (gOfRat sk)) :=
    gRing_eq (fun k => if k = 0 then gOfRat sk else gI)
      (RExpr.neg (RExpr.mul (RExpr.neg (RExpr.var 1)) (RExpr.var 0)))
      (RExpr.mul (RExpr.var 1) (RExpr.var 0)) rfl
  have h6 : mEq (dagger (mNeg (mScale (gMul gI (gOfRat sk)) X)))
      (mScale (gMul gI (gOfRat sk)) X) :=
    qb2l_mEq_trans (it6_dagger_mNeg _)
      (qb2l_mEq_trans (qb2l_mNeg_congr h4)
        (qb2l_mEq_trans (qb2l_mNeg_scale (gMul (gNeg gI) (gOfRat sk)) X)
          (qb2l_mScale_congr h5 (qb2l_mEq_refl _))))
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2 (qb2l_mAdd_congr h3 h6))

/-- The square of the shifted Hermitian involution `X² = I₈` is the circle
share: `(ck I − i sk X)(ck I + i sk X) = (ck² + sk²) I₈`. -/
theorem it6_shift8_sq (X : GMat 8) (ck sk : RatV3)
    (hX : mEq (dagger X) X) (hX2 : mEq (mMul X X) IT5.I8m) :
    mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk))) (shiftSq ck sk) := by
  have hI8 : mEq (mMul IT5.I8m IT5.I8m) IT5.I8m := by
    unfold IT5.I8m
    exact qb2l_mMul_mOne_l _
  have hscalar : gEq (gMul (gMul gI (gOfRat sk)) (gMul gI (gOfRat sk)))
      (gNeg (gOfRat (qMul sk sk))) :=
    bt3_gEq_trans
      (SetoidRing.mid4 gaussRing gI (gOfRat sk) gI (gOfRat sk))
      (bt3_gEq_trans
        (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gEq_trans
          (SetoidRing.negMulL gaussRing gOne (gMul (gOfRat sk) (gOfRat sk)))
          (bt3_gNeg_congr
            (bt3_gEq_trans (bt3_gMul_one_l (gMul (gOfRat sk) (gOfRat sk)))
              (qb2_gMul_gOfRat sk sk)))))
  have hcomm : gEq (gMul (gMul gI (gOfRat sk)) (gOfRat ck))
      (gMul (gOfRat ck) (gMul gI (gOfRat sk))) :=
    gRing_eq (fun k => if k = 0 then gOfRat ck else
      if k = 1 then gOfRat sk else gI)
      (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.var 1)) (RExpr.var 0))
      (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 1))) rfl
  have hT1 : mEq (mMul (mScale (gOfRat ck) IT5.I8m) (mScale (gOfRat ck) IT5.I8m))
      (mScale (gOfRat (qMul ck ck)) IT5.I8m) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat ck) (gOfRat ck) IT5.I8m IT5.I8m)
      (qb2l_mScale_congr (qb2_gMul_gOfRat ck ck) hI8)
  have hT2 : mEq (mMul (mScale (gOfRat ck) IT5.I8m)
      (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat ck) (gMul gI (gOfRat sk)) IT5.I8m X)
      (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_l X))
  have hT3 : mEq (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gOfRat ck) IT5.I8m))
      (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_l (mScale (gMul gI (gOfRat sk)) X)
        (mScale (gOfRat ck) IT5.I8m))
      (qb2l_mEq_trans
        (qb2l_mNeg_congr
          (qb2l_mEq_trans
            (qb2l_mScale_mMul (gMul gI (gOfRat sk)) (gOfRat ck) X IT5.I8m)
            (qb2l_mScale_congr hcomm (qb2l_mMul_mOne_r X))))
        (qb2l_mNeg_scale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X))
  have hT4 : mEq (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gOfRat (qMul sk sk)) IT5.I8m) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_l (mScale (gMul gI (gOfRat sk)) X)
        (mScale (gMul gI (gOfRat sk)) X))
      (qb2l_mEq_trans
        (qb2l_mNeg_congr
          (qb2l_mEq_trans
            (qb2l_mScale_mMul (gMul gI (gOfRat sk)) (gMul gI (gOfRat sk)) X X)
            (qb2l_mScale_congr hscalar hX2)))
        (qb2l_mEq_trans
          (qb2l_mNeg_scale (gNeg (gOfRat (qMul sk sk))) IT5.I8m)
          (qb2l_mScale_congr (qb2l_gNeg_gNeg (gOfRat (qMul sk sk)))
            (qb2l_mEq_refl _))))
  have hT23 : mEq
      (mAdd (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X)
        (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_add_coeff (gMul (gOfRat ck) (gMul gI (gOfRat sk)))
        (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X)
      (qb2l_mEq_trans
        (qb2l_mScale_congr
          (gRing_eq (fun _ => gMul (gOfRat ck) (gMul gI (gOfRat sk)))
            (RExpr.add (RExpr.var 0) (RExpr.neg (RExpr.var 0)))
            (RExpr.const 0) rfl)
          (qb2l_mEq_refl _))
        (fun i j => bt3_gMul_zero_l (X i j)))
  have hL : mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk)))
      (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mNeg (mScale (gMul gI (gOfRat sk)) X)))
           (mAdd (mScale (gOfRat ck) IT5.I8m)
             (mScale (gMul gI (gOfRat sk)) X))) :=
    qb2l_mMul_congr
      (fun i j => bt3_gEq_refl _)
      (it6_shift8_dagger X ck sk hX)
  have hexp : mEq
      (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mNeg (mScale (gMul gI (gOfRat sk)) X)))
           (mAdd (mScale (gOfRat ck) IT5.I8m)
             (mScale (gMul gI (gOfRat sk)) X)))
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gMul gI (gOfRat sk)) X)))
        (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
            (mScale (gMul gI (gOfRat sk)) X)))) :=
    it6_mul2x2
  have hrewA : mEq
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gMul gI (gOfRat sk)) X)))
        (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
            (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (mAdd (mScale (gOfRat (qMul ck ck)) IT5.I8m)
          (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X))
        (mAdd (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X)
          (mScale (gOfRat (qMul sk sk)) IT5.I8m))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr hT1 hT2) (qb2l_mAdd_congr hT3 hT4)
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans hexp
      (qb2l_mEq_trans hrewA
        (qb2l_mEq_trans (it6_cancel_mid hT23)
          (qb2l_mEq_trans
            (qb2l_mScale_add_coeff (gOfRat (qMul ck ck))
              (gOfRat (qMul sk sk)) IT5.I8m)
            (qb2l_mScale_congr (gadd_ofRat (qMul ck ck) (qMul sk sk))
              (qb2l_mEq_refl _))))))

/-- The reversed order of the shift square: `(ck I + i sk X)(ck I − i sk X)
= (ck² + sk²) I₈`. -/
theorem it6_shift8_dagger_sq (X : GMat 8) (ck sk : RatV3)
    (hX : mEq (dagger X) X) (hX2 : mEq (mMul X X) IT5.I8m) :
    mEq (mMul (dagger (shift8 X ck sk)) (shift8 X ck sk)) (shiftSq ck sk) := by
  have hI8 : mEq (mMul IT5.I8m IT5.I8m) IT5.I8m := by
    unfold IT5.I8m
    exact qb2l_mMul_mOne_l _
  have hscalar : gEq (gMul (gMul gI (gOfRat sk)) (gMul gI (gOfRat sk)))
      (gNeg (gOfRat (qMul sk sk))) :=
    bt3_gEq_trans
      (SetoidRing.mid4 gaussRing gI (gOfRat sk) gI (gOfRat sk))
      (bt3_gEq_trans
        (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gEq_trans
          (SetoidRing.negMulL gaussRing gOne (gMul (gOfRat sk) (gOfRat sk)))
          (bt3_gNeg_congr
            (bt3_gEq_trans (bt3_gMul_one_l (gMul (gOfRat sk) (gOfRat sk)))
              (qb2_gMul_gOfRat sk sk)))))
  have hcomm : gEq (gMul (gMul gI (gOfRat sk)) (gOfRat ck))
      (gMul (gOfRat ck) (gMul gI (gOfRat sk))) :=
    gRing_eq (fun k => if k = 0 then gOfRat ck else
      if k = 1 then gOfRat sk else gI)
      (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.var 1)) (RExpr.var 0))
      (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 1))) rfl
  have hT1 : mEq (mMul (mScale (gOfRat ck) IT5.I8m) (mScale (gOfRat ck) IT5.I8m))
      (mScale (gOfRat (qMul ck ck)) IT5.I8m) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gOfRat ck) (gOfRat ck) IT5.I8m IT5.I8m)
      (qb2l_mScale_congr (qb2_gMul_gOfRat ck ck) hI8)
  have hT2 : mEq (mMul (mScale (gOfRat ck) IT5.I8m)
      (mNeg (mScale (gMul gI (gOfRat sk)) X)))
      (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_r (mScale (gOfRat ck) IT5.I8m)
        (mScale (gMul gI (gOfRat sk)) X))
      (qb2l_mEq_trans
        (qb2l_mNeg_congr
          (qb2l_mEq_trans
            (qb2l_mScale_mMul (gOfRat ck) (gMul gI (gOfRat sk)) IT5.I8m X)
            (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mMul_mOne_l X))))
        (qb2l_mNeg_scale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X))
  have hT3 : mEq (mMul (mScale (gMul gI (gOfRat sk)) X)
      (mScale (gOfRat ck) IT5.I8m))
      (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X) :=
    qb2l_mEq_trans
      (qb2l_mScale_mMul (gMul gI (gOfRat sk)) (gOfRat ck) X IT5.I8m)
      (qb2l_mScale_congr hcomm (qb2l_mMul_mOne_r X))
  have hT4 : mEq (mMul (mScale (gMul gI (gOfRat sk)) X)
      (mNeg (mScale (gMul gI (gOfRat sk)) X)))
      (mScale (gOfRat (qMul sk sk)) IT5.I8m) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_r (mScale (gMul gI (gOfRat sk)) X)
        (mScale (gMul gI (gOfRat sk)) X))
      (qb2l_mEq_trans
        (qb2l_mNeg_congr
          (qb2l_mEq_trans
            (qb2l_mScale_mMul (gMul gI (gOfRat sk)) (gMul gI (gOfRat sk)) X X)
            (qb2l_mScale_congr hscalar hX2)))
        (qb2l_mEq_trans
          (qb2l_mNeg_scale (gNeg (gOfRat (qMul sk sk))) IT5.I8m)
          (qb2l_mScale_congr (qb2l_gNeg_gNeg (gOfRat (qMul sk sk)))
            (qb2l_mEq_refl _))))
  have hT23 : mEq
      (mAdd (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X)
        (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_add_coeff (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk))))
        (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X)
      (qb2l_mEq_trans
        (qb2l_mScale_congr
          (gRing_eq (fun _ => gMul (gOfRat ck) (gMul gI (gOfRat sk)))
            (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.var 0))
            (RExpr.const 0) rfl)
          (qb2l_mEq_refl _))
        (fun i j => bt3_gMul_zero_l (X i j)))
  have hL : mEq (mMul (dagger (shift8 X ck sk)) (shift8 X ck sk))
      (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mScale (gMul gI (gOfRat sk)) X))
           (mAdd (mScale (gOfRat ck) IT5.I8m)
             (mNeg (mScale (gMul gI (gOfRat sk)) X)))) :=
    qb2l_mMul_congr
      (it6_shift8_dagger X ck sk hX)
      (fun i j => bt3_gEq_refl _)
  have hexp : mEq
      (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mScale (gMul gI (gOfRat sk)) X))
           (mAdd (mScale (gOfRat ck) IT5.I8m)
             (mNeg (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gOfRat ck) IT5.I8m)
            (mNeg (mScale (gMul gI (gOfRat sk)) X))))
        (mAdd (mMul (mScale (gMul gI (gOfRat sk)) X)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gMul gI (gOfRat sk)) X)
            (mNeg (mScale (gMul gI (gOfRat sk)) X))))) :=
    it6_mul2x2
  have hrewA : mEq
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gOfRat ck) IT5.I8m)
            (mNeg (mScale (gMul gI (gOfRat sk)) X))))
        (mAdd (mMul (mScale (gMul gI (gOfRat sk)) X)
            (mScale (gOfRat ck) IT5.I8m))
          (mMul (mScale (gMul gI (gOfRat sk)) X)
            (mNeg (mScale (gMul gI (gOfRat sk)) X)))))
      (mAdd (mAdd (mScale (gOfRat (qMul ck ck)) IT5.I8m)
          (mScale (gNeg (gMul (gOfRat ck) (gMul gI (gOfRat sk)))) X))
        (mAdd (mScale (gMul (gOfRat ck) (gMul gI (gOfRat sk))) X)
          (mScale (gOfRat (qMul sk sk)) IT5.I8m))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr hT1 hT2) (qb2l_mAdd_congr hT3 hT4)
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans hexp
      (qb2l_mEq_trans hrewA
        (qb2l_mEq_trans (it6_cancel_mid hT23)
          (qb2l_mEq_trans
            (qb2l_mScale_add_coeff (gOfRat (qMul ck ck))
              (gOfRat (qMul sk sk)) IT5.I8m)
            (qb2l_mScale_congr (gadd_ofRat (qMul ck ck) (qMul sk sk))
              (qb2l_mEq_refl _))))))

/-! ## D. the coin squares in both orders -/

/-- The coin times its conjugate squares onto the projector combination. -/
theorem it6_C8_C8dagger_sq (Cu Su Cd Sd : RatV3) :
    mEq (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
      (coinSq Cu Su Cd Sd) := by
  have hsplit : mEq (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
      (mMul (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd)))) :=
    qb2l_mMul_congr (it6_C8_split Cu Su Cd Sd) (it6_C8dagger_split Cu Su Cd Sd)
  have hexp : mEq
      (mMul (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd))))
      (mAdd (mAdd (mMul (M8 Cu Cd) (M8 Cu Cd))
            (mMul (M8 Cu Cd) (mScale gI (N8 Su Sd))))
        (mAdd (mMul (mScale (gNeg gI) (N8 Su Sd)) (M8 Cu Cd))
              (mMul (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd))))) :=
    it6_mul2x2 (A := M8 Cu Cd) (B := mScale (gNeg gI) (N8 Su Sd))
      (C := M8 Cu Cd) (D := mScale gI (N8 Su Sd))
  have h1 : mEq (mMul (M8 Cu Cd) (M8 Cu Cd))
      (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)) :=
    it6_M8_sq Cu Cd
  have h2 : mEq (mMul (M8 Cu Cd) (mScale gI (N8 Su Sd)))
      (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd))) :=
    qb2l_mMul_scale_r gI (M8 Cu Cd) (N8 Su Sd)
  have h3 : mEq (mMul (mScale (gNeg gI) (N8 Su Sd)) (M8 Cu Cd))
      (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd))) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l (gNeg gI) (N8 Su Sd) (M8 Cu Cd))
      (qb2l_mScale_congr (bt3_gEq_refl _)
        (qb2l_mEq_symm (it6_MN_comm Cu Su Cd Sd)))
  have h4 : mEq (mMul (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd)))
      (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
            (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)) :=
    qb2l_mEq_trans (qb2l_mScale_mMul (gNeg gI) gI (N8 Su Sd) (N8 Su Sd))
      (qb2l_mEq_trans
        (qb2l_mScale_congr it6_negI_mul_I (qb2l_mEq_refl _))
        (qb2l_mEq_trans
          (qb2l_mScale_one (mMul (N8 Su Sd) (N8 Su Sd)))
          (it6_N8_sq Su Sd)))
  have hBC : mEq
      (mAdd (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd)))
            (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd))))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_add_coeff gI (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd)))
      (qb2l_mEq_trans
        (qb2l_mScale_congr it6_I_add_negI (qb2l_mEq_refl _))
        (fun i j => bt3_gMul_zero_l ((mMul (M8 Cu Cd) (N8 Su Sd)) i j)))
  have hrew : mEq
      (mAdd (mAdd (mMul (M8 Cu Cd) (M8 Cu Cd))
            (mMul (M8 Cu Cd) (mScale gI (N8 Su Sd))))
        (mAdd (mMul (mScale (gNeg gI) (N8 Su Sd)) (M8 Cu Cd))
              (mMul (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd)))))
      (mAdd (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
          (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd))))
        (mAdd (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd)))
          (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
                (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr h1 h2) (qb2l_mAdd_congr h3 h4)
  have hsw : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
        (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Su Su)) IT5.PUp))
        (mAdd (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn))) :=
    it6_swap_mid
  have hsc : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Su Su)) IT5.PUp))
        (mAdd (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))
      (mAdd (mScale (gAdd (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su))) IT5.PUp)
            (mScale (gAdd (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd))) IT5.PDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_add_coeff (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su)) IT5.PUp)
      (qb2l_mScale_add_coeff (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd)) IT5.PDn)
  have hg : mEq
      (mAdd (mScale (gAdd (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su))) IT5.PUp)
            (mScale (gAdd (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd))) IT5.PDn))
      (mAdd (mScale (gOfRat (qAdd (qMul Cu Cu) (qMul Su Su))) IT5.PUp)
            (mScale (gOfRat (qAdd (qMul Cd Cd) (qMul Sd Sd))) IT5.PDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_congr (gadd_ofRat (qMul Cu Cu) (qMul Su Su))
        (qb2l_mEq_refl _))
      (qb2l_mScale_congr (gadd_ofRat (qMul Cd Cd) (qMul Sd Sd))
        (qb2l_mEq_refl _))
  exact qb2l_mEq_trans hsplit
    (qb2l_mEq_trans hexp
      (qb2l_mEq_trans hrew
        (qb2l_mEq_trans (it6_cancel_mid hBC)
          (qb2l_mEq_trans hsw
            (qb2l_mEq_trans hsc hg)))))

/-- The conjugate coin times the coin squares onto the same projector
combination. -/
theorem it6_C8dagger_C8_sq (Cu Su Cd Sd : RatV3) :
    mEq (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd))
      (coinSq Cu Su Cd Sd) := by
  have hsplit : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd))
      (mMul (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))) :=
    qb2l_mMul_congr (it6_C8dagger_split Cu Su Cd Sd) (it6_C8_split Cu Su Cd Sd)
  have hexp : mEq
      (mMul (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))))
      (mAdd (mAdd (mMul (M8 Cu Cd) (M8 Cu Cd))
            (mMul (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))))
        (mAdd (mMul (mScale gI (N8 Su Sd)) (M8 Cu Cd))
              (mMul (mScale gI (N8 Su Sd)) (mScale (gNeg gI) (N8 Su Sd))))) :=
    it6_mul2x2 (A := M8 Cu Cd) (B := mScale gI (N8 Su Sd))
      (C := M8 Cu Cd) (D := mScale (gNeg gI) (N8 Su Sd))
  have h1 : mEq (mMul (M8 Cu Cd) (M8 Cu Cd))
      (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)) :=
    it6_M8_sq Cu Cd
  have h2 : mEq (mMul (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))
      (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd))) :=
    qb2l_mMul_scale_r (gNeg gI) (M8 Cu Cd) (N8 Su Sd)
  have h3 : mEq (mMul (mScale gI (N8 Su Sd)) (M8 Cu Cd))
      (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd))) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l gI (N8 Su Sd) (M8 Cu Cd))
      (qb2l_mScale_congr (bt3_gEq_refl _)
        (qb2l_mEq_symm (it6_MN_comm Cu Su Cd Sd)))
  have h4 : mEq (mMul (mScale gI (N8 Su Sd)) (mScale (gNeg gI) (N8 Su Sd)))
      (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
            (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)) :=
    qb2l_mEq_trans (qb2l_mScale_mMul gI (gNeg gI) (N8 Su Sd) (N8 Su Sd))
      (qb2l_mEq_trans
        (qb2l_mScale_congr
          (bt3_gEq_trans (SetoidRing.negMulR gaussRing gI gI)
            (bt3_gEq_trans
              (bt3_gNeg_congr qb2l_gMul_gI_sq)
              (qb2l_gNeg_gNeg gOne)))
          (qb2l_mEq_refl _))
        (qb2l_mEq_trans
          (qb2l_mScale_one (mMul (N8 Su Sd) (N8 Su Sd)))
          (it6_N8_sq Su Sd)))
  have hBC : mEq
      (mAdd (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd)))
            (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd))))
      (mZero 8) :=
    qb2l_mEq_trans
      (qb2l_mScale_add_coeff (gNeg gI) gI (mMul (M8 Cu Cd) (N8 Su Sd)))
      (qb2l_mEq_trans
        (qb2l_mScale_congr
          (gRing_eq (fun _ => gI)
            (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.var 0))
            (RExpr.const 0) rfl)
          (qb2l_mEq_refl _))
        (fun i j => bt3_gMul_zero_l ((mMul (M8 Cu Cd) (N8 Su Sd)) i j)))
  have hrew : mEq
      (mAdd (mAdd (mMul (M8 Cu Cd) (M8 Cu Cd))
            (mMul (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))))
        (mAdd (mMul (mScale gI (N8 Su Sd)) (M8 Cu Cd))
              (mMul (mScale gI (N8 Su Sd)) (mScale (gNeg gI) (N8 Su Sd)))))
      (mAdd (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
          (mScale (gNeg gI) (mMul (M8 Cu Cd) (N8 Su Sd))))
        (mAdd (mScale gI (mMul (M8 Cu Cd) (N8 Su Sd)))
          (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
                (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr h1 h2) (qb2l_mAdd_congr h3 h4)
  have hsw : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
        (mAdd (mScale (gOfRat (qMul Su Su)) IT5.PUp)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Su Su)) IT5.PUp))
        (mAdd (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn))) :=
    it6_swap_mid
  have hsc : mEq
      (mAdd (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Su Su)) IT5.PUp))
        (mAdd (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)
              (mScale (gOfRat (qMul Sd Sd)) IT5.PDn)))
      (mAdd (mScale (gAdd (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su))) IT5.PUp)
            (mScale (gAdd (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd))) IT5.PDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_add_coeff (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su)) IT5.PUp)
      (qb2l_mScale_add_coeff (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd)) IT5.PDn)
  have hg : mEq
      (mAdd (mScale (gAdd (gOfRat (qMul Cu Cu)) (gOfRat (qMul Su Su))) IT5.PUp)
            (mScale (gAdd (gOfRat (qMul Cd Cd)) (gOfRat (qMul Sd Sd))) IT5.PDn))
      (mAdd (mScale (gOfRat (qAdd (qMul Cu Cu) (qMul Su Su))) IT5.PUp)
            (mScale (gOfRat (qAdd (qMul Cd Cd) (qMul Sd Sd))) IT5.PDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_congr (gadd_ofRat (qMul Cu Cu) (qMul Su Su))
        (qb2l_mEq_refl _))
      (qb2l_mScale_congr (gadd_ofRat (qMul Cd Cd) (qMul Sd Sd))
        (qb2l_mEq_refl _))
  exact qb2l_mEq_trans hsplit
    (qb2l_mEq_trans hexp
      (qb2l_mEq_trans hrew
        (qb2l_mEq_trans (it6_cancel_mid hBC)
          (qb2l_mEq_trans hsw
            (qb2l_mEq_trans hsc hg)))))

/-! ## E. the front unitarity on the circles -/

/-- On the three circles the front is exactly unitary in both orders. -/
theorem it6_frontU_unitary (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X)
    (hcirc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (mMul (frontU X ck sk Cu Su Cd Sd)
          (dagger (frontU X ck sk Cu Su Cd Sd))) IT5.I8m ∧
    mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
          (frontU X ck sk Cu Su Cd Sd)) IT5.I8m := by
  obtain ⟨hXdag, hX2, _, _, _, _⟩ := hX
  have hCs : mEq (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd))) IT5.I8m :=
    qb2l_mEq_trans (it6_C8_C8dagger_sq Cu Su Cd Sd)
      (it6_coinSq_circle Cu Su Cd Sd hu hd)
  have hCd : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd)) IT5.I8m :=
    qb2l_mEq_trans (it6_C8dagger_C8_sq Cu Su Cd Sd)
      (it6_coinSq_circle Cu Su Cd Sd hu hd)
  have hSsc : mEq (shiftSq ck sk)
      (mScale (gOfRat qOne) IT5.I8m) :=
    qb2l_mScale_congr (qb2_gOfRat_congr hcirc) (qb2l_mEq_refl _)
  have hSone : mEq (mScale (gOfRat qOne) IT5.I8m) IT5.I8m := by
    unfold IT5.I8m
    exact qb2l_mScale_one _
  have hSd : mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk))) IT5.I8m :=
    qb2l_mEq_trans (it6_shift8_sq X ck sk hXdag hX2)
      (qb2l_mEq_trans hSsc hSone)
  have hSd2 : mEq (mMul (dagger (shift8 X ck sk)) (shift8 X ck sk)) IT5.I8m :=
    qb2l_mEq_trans (it6_shift8_dagger_sq X ck sk hXdag hX2)
      (qb2l_mEq_trans hSsc hSone)
  have hI8l : mEq (mMul IT5.I8m (dagger (shift8 X ck sk)))
      (dagger (shift8 X ck sk)) := by
    unfold IT5.I8m
    exact qb2l_mMul_mOne_l _
  have hI8r : mEq (mMul IT5.I8m (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd) := by
    unfold IT5.I8m
    exact qb2l_mMul_mOne_l _
  -- forward order
  have hp1a : mEq (mMul (frontU X ck sk Cu Su Cd Sd)
        (dagger (frontU X ck sk Cu Su Cd Sd)))
      (mMul (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _)
      (qb2l_dagger_mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
  have hp1b : mEq (mMul (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (mMul (shift8 X ck sk)
        (mMul (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
          (dagger (shift8 X ck sk)))) :=
    qb2l_mEq_trans
      (qb2l_mMul_assoc (shift8 X ck sk) (C8 Cu Su Cd Sd)
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mEq_symm (qb2l_mMul_assoc (C8 Cu Su Cd Sd)
          (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))))
  have hp1d : mEq (mMul (shift8 X ck sk)
        (mMul (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
          (dagger (shift8 X ck sk)))) IT5.I8m :=
    qb2l_mEq_trans
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mMul_congr hCs (qb2l_mEq_refl _)))
      (qb2l_mEq_trans
        (qb2l_mMul_congr (qb2l_mEq_refl _) hI8l)
        hSd)
  have hp1 : mEq (mMul (frontU X ck sk Cu Su Cd Sd)
        (dagger (frontU X ck sk Cu Su Cd Sd))) IT5.I8m :=
    qb2l_mEq_trans hp1a (qb2l_mEq_trans hp1b hp1d)
  -- reversed order
  have hp2a : mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
        (frontU X ck sk Cu Su Cd Sd))
      (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))) :=
    qb2l_mMul_congr (qb2l_dagger_mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
      (qb2l_mEq_refl _)
  have hp2b : mEq (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)))
      (mMul (dagger (C8 Cu Su Cd Sd))
        (mMul (mMul (dagger (shift8 X ck sk)) (shift8 X ck sk))
          (C8 Cu Su Cd Sd))) :=
    qb2l_mEq_trans
      (qb2l_mMul_assoc (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)))
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mEq_symm (qb2l_mMul_assoc (dagger (shift8 X ck sk))
          (shift8 X ck sk) (C8 Cu Su Cd Sd))))
  have hp2c : mEq (mMul (dagger (C8 Cu Su Cd Sd))
        (mMul (mMul (dagger (shift8 X ck sk)) (shift8 X ck sk))
          (C8 Cu Su Cd Sd))) IT5.I8m :=
    qb2l_mEq_trans
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mMul_congr hSd2 (qb2l_mEq_refl _)))
      (qb2l_mEq_trans
        (qb2l_mMul_congr (qb2l_mEq_refl _) hI8r)
        hCd)
  have hp2 : mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
        (frontU X ck sk Cu Su Cd Sd)) IT5.I8m :=
    qb2l_mEq_trans hp2a (qb2l_mEq_trans hp2b hp2c)
  exact ⟨hp1, hp2⟩

/-! ## F. the commutator calculus and the spin conservation -/

/-- A commutator with itself vanishes. -/
theorem it6_comm_self (X : GMat 8) : mEq (IT5.cmm8 X X) (mZero 8) :=
  fun i j => SetoidRing.addNeg gaussRing (mMul X X i j)

/-- The commutator distributes over the right summand. -/
theorem it6_comm_add_r (X A B : GMat 8) :
    mEq (IT5.cmm8 X (mAdd A B))
      (mAdd (IT5.cmm8 X A) (IT5.cmm8 X B)) :=
  qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mMul_add_r X A B)
      (qb2l_mNeg_congr (qb2l_mMul_add_l A B X)))
    (qb2l_mEq_trans
      (fun i j => gRing_eq
        (fun k => if k = 0 then mMul X A i j else
          if k = 1 then mMul X B i j else
          if k = 2 then mMul A X i j else mMul B X i j)
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1))
          (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2))
          (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl)
      (qb2l_mEq_refl _))

/-- The commutator distributes over the left summand. -/
theorem it6_comm_add_l (A B X : GMat 8) :
    mEq (IT5.cmm8 (mAdd A B) X)
      (mAdd (IT5.cmm8 A X) (IT5.cmm8 B X)) :=
  qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mMul_add_l A B X)
      (qb2l_mNeg_congr (qb2l_mMul_add_r X A B)))
    (qb2l_mEq_trans
      (fun i j => gRing_eq
        (fun k => if k = 0 then mMul A X i j else
          if k = 1 then mMul B X i j else
          if k = 2 then mMul X A i j else mMul X B i j)
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1))
          (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2))
          (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl)
      (qb2l_mEq_refl _))

/-- The commutator pulls the scalar out of the right slot. -/
theorem it6_comm_scale (X : GMat 8) (c : GaussianRat) (A : GMat 8) :
    mEq (IT5.cmm8 X (mScale c A)) (mScale c (IT5.cmm8 X A)) :=
  qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mMul_scale_r c X A)
      (qb2l_mNeg_congr (qb2l_mMul_scale_l c A X)))
    (fun i j => gRing_eq
      (fun k => if k = 0 then c else
        if k = 1 then mMul X A i j else mMul A X i j)
      (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 1))
        (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
      (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.var 2))) rfl)

/-- The commutator pulls the negation out of the right slot. -/
theorem it6_comm_neg (X A : GMat 8) :
    mEq (IT5.cmm8 X (mNeg A)) (mNeg (IT5.cmm8 X A)) :=
  qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mMul_neg_r X A)
      (qb2l_mNeg_congr (qb2l_mMul_neg_l A X)))
    (fun i j => gRing_eq
      (fun k => if k = 0 then mMul X A i j else mMul A X i j)
      (RExpr.add (RExpr.neg (RExpr.var 0))
        (RExpr.neg (RExpr.neg (RExpr.var 1))))
      (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.neg (RExpr.var 1)))) rfl)

/-- The commutator splits over a product (the derivation rule). -/
theorem it6_comm_split (X Y Z : GMat 8) :
    mEq (IT5.cmm8 X (mMul Y Z))
      (mAdd (mMul (IT5.cmm8 X Y) Z) (mMul Y (IT5.cmm8 X Z))) := by
  have hL : mEq (IT5.cmm8 X (mMul Y Z))
      (mSub (mMul (mMul X Y) Z) (mMul Y (mMul Z X))) :=
    qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mMul_assoc X Y Z))
      (qb2l_mNeg_congr (qb2l_mMul_assoc Y Z X))
  have hR1 : mEq (mMul (IT5.cmm8 X Y) Z)
      (mAdd (mMul (mMul X Y) Z) (mNeg (mMul (mMul Y X) Z))) :=
    qb2l_mEq_trans
      (qb2l_mMul_add_l (mMul X Y) (mNeg (mMul Y X)) Z)
      (qb2l_mAdd_congr (qb2l_mEq_refl _)
        (qb2l_mMul_neg_l (mMul Y X) Z))
  have hR2 : mEq (mMul Y (IT5.cmm8 X Z))
      (mAdd (mMul Y (mMul X Z)) (mNeg (mMul Y (mMul Z X)))) :=
    qb2l_mEq_trans
      (qb2l_mMul_add_r Y (mMul X Z) (mNeg (mMul Z X)))
      (qb2l_mAdd_congr (qb2l_mEq_refl _)
        (qb2l_mMul_neg_r Y (mMul Z X)))
  have hR : mEq (mAdd (mMul (IT5.cmm8 X Y) Z) (mMul Y (IT5.cmm8 X Z)))
      (mAdd (mAdd (mMul (mMul X Y) Z) (mNeg (mMul (mMul Y X) Z)))
        (mAdd (mMul Y (mMul X Z)) (mNeg (mMul Y (mMul Z X))))) :=
    qb2l_mAdd_congr hR1 hR2
  have hRew : mEq
      (mAdd (mAdd (mMul (mMul X Y) Z) (mNeg (mMul (mMul Y X) Z)))
        (mAdd (mMul Y (mMul X Z)) (mNeg (mMul Y (mMul Z X)))))
      (mAdd (mAdd (mMul (mMul X Y) Z) (mNeg (mMul (mMul Y X) Z)))
        (mAdd (mMul (mMul Y X) Z) (mNeg (mMul Y (mMul Z X))))) :=
    qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mMul_assoc Y X Z))
        (qb2l_mEq_refl _))
  have hNR : mEq
      (mAdd (mNeg (mMul (mMul Y X) Z)) (mMul (mMul Y X) Z)) (mZero 8) :=
    fun i j => gRing_eq (fun _ => mMul (mMul Y X) Z i j)
      (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.var 0))
      (RExpr.const 0) rfl
  have hCancel : mEq
      (mAdd (mAdd (mMul (mMul X Y) Z) (mNeg (mMul (mMul Y X) Z)))
        (mAdd (mMul (mMul Y X) Z) (mNeg (mMul Y (mMul Z X)))))
      (mAdd (mMul (mMul X Y) Z) (mNeg (mMul Y (mMul Z X)))) :=
    it6_cancel_mid hNR
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans
      (qb2l_mEq_symm hCancel)
      (qb2l_mEq_trans
        (qb2l_mEq_symm hRew)
        (qb2l_mEq_symm hR)))

/-- The doubled spin direction commutes with the whole isospin sector. -/
theorem it6_S2m2_commits :
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.I8m) (mZero 8) ∧
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.G5m) (mZero 8) ∧
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.PUp) (mZero 8) ∧
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.PDn) (mZero 8) ∧
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.BUp) (mZero 8) ∧
    mEq (IT5.cmm8 (IT5.S2m 2) IT5.BDn) (mZero 8) := by
  try unfold IT5.S2m; try unfold IT5.G5m; try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.BUp; try unfold IT5.BDn; try unfold IT5.I8m
  try unfold IT5.E00; try unfold IT5.E11; try unfold IT5.i2
  try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold IT5.cmm8; try unfold mMul; try unfold mSub; try unfold mAdd
  try unfold mOne; try unfold mZero; try unfold mEq; try unfold gEq
  try unfold gMul; try unfold gAdd; try unfold gOne; try unfold gZero
  try unfold gNeg; try unfold gConj; try unfold gOfRat
  decide

/-- The chirality front conserves the doubled spin. -/
theorem it6_spin_conservation (ck sk Cu Su Cd Sd : RatV3) :
    mEq (IT5.cmm8 (IT5.S2m 2)
        (frontU IT5.G5m ck sk Cu Su Cd Sd)) (mZero 8) := by
  obtain ⟨hI, hG, hPu, hPd, hBu, hBd⟩ := it6_S2m2_commits
  have hsplit : mEq (IT5.cmm8 (IT5.S2m 2)
      (mMul (shift8 IT5.G5m ck sk) (C8 Cu Su Cd Sd)))
      (mAdd (mMul (IT5.cmm8 (IT5.S2m 2) (shift8 IT5.G5m ck sk))
          (C8 Cu Su Cd Sd))
        (mMul (shift8 IT5.G5m ck sk)
          (IT5.cmm8 (IT5.S2m 2) (C8 Cu Su Cd Sd)))) :=
    it6_comm_split (IT5.S2m 2) (shift8 IT5.G5m ck sk) (C8 Cu Su Cd Sd)
  have hc8 : mEq (IT5.cmm8 (IT5.S2m 2) (C8 Cu Su Cd Sd)) (mZero 8) := by
    unfold C8
    have h1 : mEq (IT5.cmm8 (IT5.S2m 2)
        (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))))
        (mAdd (mAdd (IT5.cmm8 (IT5.S2m 2)
              (mScale (gOfRat Cu) IT5.PUp))
            (IT5.cmm8 (IT5.S2m 2)
              (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)))
          (mAdd (IT5.cmm8 (IT5.S2m 2)
              (mScale (gOfRat Cd) IT5.PDn))
            (IT5.cmm8 (IT5.S2m 2)
              (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)))) :=
      qb2l_mEq_trans
        (it6_comm_add_r (IT5.S2m 2)
          (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
          (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)))
        (qb2l_mAdd_congr
          (it6_comm_add_r (IT5.S2m 2) (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
          (it6_comm_add_r (IT5.S2m 2) (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)))
    have h2 : mEq
        (mAdd (mAdd (IT5.cmm8 (IT5.S2m 2) (mScale (gOfRat Cu) IT5.PUp))
            (IT5.cmm8 (IT5.S2m 2)
              (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)))
          (mAdd (IT5.cmm8 (IT5.S2m 2) (mScale (gOfRat Cd) IT5.PDn))
            (IT5.cmm8 (IT5.S2m 2)
              (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))))
        (mAdd (mAdd (mScale (gOfRat Cu) (IT5.cmm8 (IT5.S2m 2) IT5.PUp))
            (mScale (gNeg (gMul gI (gOfRat Su)))
              (IT5.cmm8 (IT5.S2m 2) IT5.BUp)))
          (mAdd (mScale (gOfRat Cd) (IT5.cmm8 (IT5.S2m 2) IT5.PDn))
            (mScale (gNeg (gMul gI (gOfRat Sd)))
              (IT5.cmm8 (IT5.S2m 2) IT5.BDn)))) :=
      qb2l_mAdd_congr
        (qb2l_mAdd_congr
          (it6_comm_scale (IT5.S2m 2) (gOfRat Cu) IT5.PUp)
          (it6_comm_scale (IT5.S2m 2) (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
        (qb2l_mAdd_congr
          (it6_comm_scale (IT5.S2m 2) (gOfRat Cd) IT5.PDn)
          (it6_comm_scale (IT5.S2m 2) (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))
    have z1 : mEq (mScale (gOfRat Cu) (IT5.cmm8 (IT5.S2m 2) IT5.PUp)) (mZero 8) :=
      qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hPu) (it6_scale_zero _)
    have z2 : mEq (mScale (gNeg (gMul gI (gOfRat Su)))
        (IT5.cmm8 (IT5.S2m 2) IT5.BUp)) (mZero 8) :=
      qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hBu) (it6_scale_zero _)
    have z3 : mEq (mScale (gOfRat Cd) (IT5.cmm8 (IT5.S2m 2) IT5.PDn)) (mZero 8) :=
      qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hPd) (it6_scale_zero _)
    have z4 : mEq (mScale (gNeg (gMul gI (gOfRat Sd)))
        (IT5.cmm8 (IT5.S2m 2) IT5.BDn)) (mZero 8) :=
      qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hBd) (it6_scale_zero _)
    have h3 : mEq
        (mAdd (mAdd (mScale (gOfRat Cu) (IT5.cmm8 (IT5.S2m 2) IT5.PUp))
            (mScale (gNeg (gMul gI (gOfRat Su)))
              (IT5.cmm8 (IT5.S2m 2) IT5.BUp)))
          (mAdd (mScale (gOfRat Cd) (IT5.cmm8 (IT5.S2m 2) IT5.PDn))
            (mScale (gNeg (gMul gI (gOfRat Sd)))
              (IT5.cmm8 (IT5.S2m 2) IT5.BDn))))
        (mZero 8) :=
      qb2l_mEq_trans
        (qb2l_mAdd_congr (qb2l_mAdd_congr z1 z2) (qb2l_mAdd_congr z3 z4))
        (qb2l_mEq_trans it6_collapse_mid
          (it6_add_zero_left (qb2l_mEq_refl (mZero 8))))
    exact qb2l_mEq_trans h1 (qb2l_mEq_trans h2 h3)
  have hS5 : mEq (IT5.cmm8 (IT5.S2m 2) (shift8 IT5.G5m ck sk)) (mZero 8) := by
    have h1 : mEq (IT5.cmm8 (IT5.S2m 2) (shift8 IT5.G5m ck sk))
        (mAdd (IT5.cmm8 (IT5.S2m 2) (mScale (gOfRat ck) IT5.I8m))
          (IT5.cmm8 (IT5.S2m 2)
            (mNeg (mScale (gMul gI (gOfRat sk)) IT5.G5m)))) :=
      it6_comm_add_r (IT5.S2m 2) (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) IT5.G5m))
    have h2 : mEq (IT5.cmm8 (IT5.S2m 2) (mScale (gOfRat ck) IT5.I8m)) (mZero 8) :=
      qb2l_mEq_trans (it6_comm_scale (IT5.S2m 2) (gOfRat ck) IT5.I8m)
        (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hI)
          (it6_scale_zero _))
    have h3 : mEq (IT5.cmm8 (IT5.S2m 2)
        (mNeg (mScale (gMul gI (gOfRat sk)) IT5.G5m))) (mZero 8) :=
      qb2l_mEq_trans
        (it6_comm_neg (IT5.S2m 2) (mScale (gMul gI (gOfRat sk)) IT5.G5m))
        (qb2l_mEq_trans
          (qb2l_mNeg_congr
            (it6_comm_scale (IT5.S2m 2) (gMul gI (gOfRat sk)) IT5.G5m))
          (qb2l_mEq_trans
            (qb2l_mNeg_congr (qb2l_mScale_congr (bt3_gEq_refl _) hG))
            (qb2l_mEq_trans
              (qb2l_mNeg_congr (it6_scale_zero _))
              (fun i j => SetoidRing.negZero gaussRing))))
    exact qb2l_mEq_trans h1
      (qb2l_mEq_trans (qb2l_mAdd_congr h2 h3)
        (qb2l_mAdd_zero_l (mZero 8)))
  have hz1 : mEq (mMul (IT5.cmm8 (IT5.S2m 2) (shift8 IT5.G5m ck sk))
      (C8 Cu Su Cd Sd)) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mMul_congr hS5 (qb2l_mEq_refl _))
      (qb2l_mMul_zero_l (C8 Cu Su Cd Sd))
  have hz2 : mEq (mMul (shift8 IT5.G5m ck sk)
      (IT5.cmm8 (IT5.S2m 2) (C8 Cu Su Cd Sd))) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) hc8)
      (qb2l_mMul_zero_r (shift8 IT5.G5m ck sk))
  exact qb2l_mEq_trans hsplit
    (qb2l_mEq_trans (qb2l_mAdd_congr hz1 hz2)
      (qb2l_mAdd_zero_l (mZero 8)))

/-! ## G. the three theorem assemblies -/

theorem IT6_unitary_desublimation_step : IT6_unitary_desublimation_step_stmt := by
  have hderiv : ∀ (X : GMat 8), frontHyp X →
      mEq (mMul (C8 qZero qZero qZero qZero)
          (dagger (C8 qZero qZero qZero qZero)))
        (coinSq qZero qZero qZero qZero) :=
    fun _ _ => it6_C8_C8dagger_sq qZero qZero qZero qZero
  unfold IT6_unitary_desublimation_step_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Cu Su Cd Sd hX
    exact ⟨it6_C8_C8dagger_sq Cu Su Cd Sd, it6_C8dagger_C8_sq Cu Su Cd Sd⟩
  · intro X ck sk hX
    exact it6_shift8_sq X ck sk hX.1 hX.2.1
  · intro X ck sk Cu Su Cd Sd hX hc hu hd
    exact it6_frontU_unitary X ck sk Cu Su Cd Sd hX hc hu hd
  · intro ck sk Cu Su Cd Sd
    exact it6_spin_conservation ck sk Cu Su Cd Sd
  · exact it6_front_hyp_insts

/-! ## F. the dispersion front: commutation helpers -/

/-- `X` commutes with the mass part `M8`. -/
theorem it6_XM_comm (X : GMat 8) (Cu Cd : RatV3)
    (hXPup : mEq (mMul X IT5.PUp) (mMul IT5.PUp X))
    (hXPDn : mEq (mMul X IT5.PDn) (mMul IT5.PDn X)) :
    mEq (mMul X (M8 Cu Cd)) (mMul (M8 Cu Cd) X) := by
  unfold M8
  have h1 : mEq (mMul X (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)))
      (mAdd (mMul X (mScale (gOfRat Cu) IT5.PUp))
            (mMul X (mScale (gOfRat Cd) IT5.PDn))) :=
    qb2l_mMul_add_r _ _ _
  have h2 : mEq (mMul (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)) X)
      (mAdd (mMul (mScale (gOfRat Cu) IT5.PUp) X)
            (mMul (mScale (gOfRat Cd) IT5.PDn) X)) :=
    qb2l_mMul_add_l _ _ _
  have h3 : mEq (mMul X (mScale (gOfRat Cu) IT5.PUp))
      (mScale (gOfRat Cu) (mMul X IT5.PUp)) :=
    qb2l_mMul_scale_r _ _ _
  have h4 : mEq (mScale (gOfRat Cu) (mMul X IT5.PUp))
      (mScale (gOfRat Cu) (mMul IT5.PUp X)) :=
    qb2l_mScale_congr (bt3_gEq_refl _) hXPup
  have h5 : mEq (mMul (mScale (gOfRat Cu) IT5.PUp) X)
      (mScale (gOfRat Cu) (mMul IT5.PUp X)) :=
    qb2l_mMul_scale_l _ _ _
  have h6 : mEq (mMul X (mScale (gOfRat Cd) IT5.PDn))
      (mScale (gOfRat Cd) (mMul X IT5.PDn)) :=
    qb2l_mMul_scale_r _ _ _
  have h7 : mEq (mScale (gOfRat Cd) (mMul X IT5.PDn))
      (mScale (gOfRat Cd) (mMul IT5.PDn X)) :=
    qb2l_mScale_congr (bt3_gEq_refl _) hXPDn
  have h8 : mEq (mMul (mScale (gOfRat Cd) IT5.PDn) X)
      (mScale (gOfRat Cd) (mMul IT5.PDn X)) :=
    qb2l_mMul_scale_l _ _ _
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans
      (qb2l_mAdd_congr
        (qb2l_mEq_trans h3 (qb2l_mEq_trans h4 (qb2l_mEq_symm h5)))
        (qb2l_mEq_trans h6 (qb2l_mEq_trans h7 (qb2l_mEq_symm h8))))
      (qb2l_mEq_symm h2))

/-- `X` anticommutes with the sine part `N8`. -/
theorem it6_XN_anticomm (X : GMat 8) (Su Sd : RatV3)
    (hXBup : mEq (IT5.acm8 X IT5.BUp) (mZero 8))
    (hXBDn : mEq (IT5.acm8 X IT5.BDn) (mZero 8)) :
    mEq (mAdd (mMul X (N8 Su Sd)) (mMul (N8 Su Sd) X)) (mZero 8) := by
  unfold N8
  have hB1 : mEq (mAdd (mMul X IT5.BUp) (mMul IT5.BUp X)) (mZero 8) := hXBup
  have hB2 : mEq (mAdd (mMul X IT5.BDn) (mMul IT5.BDn X)) (mZero 8) := hXBDn
  -- expand N8 on both sides into the four scaled products
  have h1 : mEq (mAdd (mMul X (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)))
        (mMul (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)) X))
      (mAdd (mAdd (mMul X (mScale (gOfRat Su) IT5.BUp))
            (mMul X (mScale (gOfRat Sd) IT5.BDn)))
        (mAdd (mMul (mScale (gOfRat Su) IT5.BUp) X)
              (mMul (mScale (gOfRat Sd) IT5.BDn) X))) :=
    qb2l_mAdd_congr (qb2l_mMul_add_r _ _ _) (qb2l_mMul_add_l _ _ _)
  -- pull the shares out to the front
  have e1 : mEq (mMul X (mScale (gOfRat Su) IT5.BUp))
      (mScale (gOfRat Su) (mMul X IT5.BUp)) := qb2l_mMul_scale_r _ _ _
  have e2 : mEq (mMul X (mScale (gOfRat Sd) IT5.BDn))
      (mScale (gOfRat Sd) (mMul X IT5.BDn)) := qb2l_mMul_scale_r _ _ _
  have e3 : mEq (mMul (mScale (gOfRat Su) IT5.BUp) X)
      (mScale (gOfRat Su) (mMul IT5.BUp X)) := qb2l_mMul_scale_l _ _ _
  have e4 : mEq (mMul (mScale (gOfRat Sd) IT5.BDn) X)
      (mScale (gOfRat Sd) (mMul IT5.BDn X)) := qb2l_mMul_scale_l _ _ _
  have h2 : mEq (mAdd (mAdd (mMul X (mScale (gOfRat Su) IT5.BUp))
            (mMul X (mScale (gOfRat Sd) IT5.BDn)))
        (mAdd (mMul (mScale (gOfRat Su) IT5.BUp) X)
              (mMul (mScale (gOfRat Sd) IT5.BDn) X)))
      (mAdd (mAdd (mScale (gOfRat Su) (mMul X IT5.BUp))
            (mScale (gOfRat Sd) (mMul X IT5.BDn)))
        (mAdd (mScale (gOfRat Su) (mMul IT5.BUp X))
              (mScale (gOfRat Sd) (mMul IT5.BDn X)))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr e1 e2) (qb2l_mAdd_congr e3 e4)
  -- swap the middle two so the Su-pair and Sd-pair sit together
  have h3 : mEq (mAdd (mAdd (mScale (gOfRat Su) (mMul X IT5.BUp))
            (mScale (gOfRat Sd) (mMul X IT5.BDn)))
        (mAdd (mScale (gOfRat Su) (mMul IT5.BUp X))
              (mScale (gOfRat Sd) (mMul IT5.BDn X))))
      (mAdd (mAdd (mScale (gOfRat Su) (mMul X IT5.BUp))
            (mScale (gOfRat Su) (mMul IT5.BUp X)))
        (mAdd (mScale (gOfRat Sd) (mMul X IT5.BDn))
              (mScale (gOfRat Sd) (mMul IT5.BDn X)))) :=
    it6_swap_mid
  -- factor each share out of its anticommutator
  have h4 : mEq (mAdd (mAdd (mScale (gOfRat Su) (mMul X IT5.BUp))
            (mScale (gOfRat Su) (mMul IT5.BUp X)))
        (mAdd (mScale (gOfRat Sd) (mMul X IT5.BDn))
              (mScale (gOfRat Sd) (mMul IT5.BDn X))))
      (mAdd (mScale (gOfRat Su) (mAdd (mMul X IT5.BUp) (mMul IT5.BUp X)))
            (mScale (gOfRat Sd) (mAdd (mMul X IT5.BDn) (mMul IT5.BDn X)))) :=
    qb2l_mAdd_congr
      (qb2l_mEq_symm (qb2l_mScale_add _ _ _))
      (qb2l_mEq_symm (qb2l_mScale_add _ _ _))
  -- the anticommutators vanish
  have h5 : mEq (mAdd (mScale (gOfRat Su) (mAdd (mMul X IT5.BUp) (mMul IT5.BUp X)))
        (mScale (gOfRat Sd) (mAdd (mMul X IT5.BDn) (mMul IT5.BDn X))))
      (mAdd (mScale (gOfRat Su) (mZero 8)) (mScale (gOfRat Sd) (mZero 8))) :=
    qb2l_mAdd_congr
      (qb2l_mScale_congr (bt3_gEq_refl _) hB1)
      (qb2l_mScale_congr (bt3_gEq_refl _) hB2)
  have h6 : mEq (mAdd (mScale (gOfRat Su) (mZero 8)) (mScale (gOfRat Sd) (mZero 8)))
      (mAdd (mZero 8) (mZero 8)) :=
    qb2l_mAdd_congr (it6_scale_zero _) (it6_scale_zero _)
  have h7 : mEq (mAdd (mZero 8) (mZero 8)) (mZero 8) := qb2l_mAdd_zero_l _
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2
      (qb2l_mEq_trans h3
        (qb2l_mEq_trans h4
          (qb2l_mEq_trans h5 (qb2l_mEq_trans h6 h7)))))


/-! ## G. the exact front dispersion: foundational helpers -/

/-- `I₈ · W = W`. -/
theorem it6_I8m_mul_l (W : GMat 8) : mEq (mMul IT5.I8m W) W := by
  unfold IT5.I8m; exact qb2l_mMul_mOne_l W

/-- `W · I₈ = W`. -/
theorem it6_I8m_mul_r (W : GMat 8) : mEq (mMul W IT5.I8m) W := by
  unfold IT5.I8m; exact qb2l_mMul_mOne_r W

/-- `(c I₈) · W = c • W`. -/
theorem it6_scale_I8_mul_l (c : GaussianRat) (W : GMat 8) :
    mEq (mMul (mScale c IT5.I8m) W) (mScale c W) :=
  qb2l_mEq_trans (qb2l_mMul_scale_l c IT5.I8m W)
    (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_l W))

/-- `W · (c I₈) = c • W`. -/
theorem it6_scale_I8_mul_r (c : GaussianRat) (W : GMat 8) :
    mEq (mMul W (mScale c IT5.I8m)) (mScale c W) :=
  qb2l_mEq_trans (qb2l_mMul_scale_r c W IT5.I8m)
    (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_r W))

/-- From `A + B = 0` conclude `B = −A`. -/
theorem it6_neg_of_add_zero {A B : GMat 8} (h : mEq (mAdd A B) (mZero 8)) :
    mEq B (mNeg A) :=
  fun i j => SetoidRing.negEqOfAdd gaussRing (h i j)

/-- `−Z + Z = 0`. -/
theorem it6_neg_add_self (Z : GMat 8) : mEq (mAdd (mNeg Z) Z) (mZero 8) :=
  fun i j => gRing_eq (fun _ => Z i j)
    (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.var 0))
    (RExpr.const 0) rfl

/-- The directional shift splits as `ck I₈ + (−(i sk X))`. -/
theorem it6_shift8_split (X : GMat 8) (ck sk : RatV3) :
    mEq (shift8 X ck sk)
      (mAdd (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X))) :=
  fun _ _ => bt3_gEq_refl _

/-- The energy cosine target is the scaled mass part:
`energyCosT = (2 ck) • M8`. -/
theorem it6_energyCosT_scale (ck Cu Cd : RatV3) :
    mEq (energyCosT ck Cu Cd)
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)) := by
  have hU : mEq (energyCosT ck Cu Cd)
      (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cu)) IT5.PUp)
            (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cd)) IT5.PDn)) := by
    unfold energyCosT; exact qb2l_mEq_refl _
  have h3 : mEq
      (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cu)) IT5.PUp)
            (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cd)) IT5.PDn))
      (mAdd (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cu)) IT5.PUp)
            (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cd)) IT5.PDn)) :=
    qb2l_mAdd_congr
      (qb2l_mScale_congr (bt3_gEq_symm (qb2_gMul_gOfRat (qMul (qOfInt 2) ck) Cu))
        (qb2l_mEq_refl _))
      (qb2l_mScale_congr (bt3_gEq_symm (qb2_gMul_gOfRat (qMul (qOfInt 2) ck) Cd))
        (qb2l_mEq_refl _))
  have h2 : mEq
      (mAdd (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cu)) IT5.PUp)
            (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cd)) IT5.PDn))
      (mAdd (mScale (gOfRat (qMul (qOfInt 2) ck)) (mScale (gOfRat Cu) IT5.PUp))
            (mScale (gOfRat (qMul (qOfInt 2) ck)) (mScale (gOfRat Cd) IT5.PDn))) :=
    qb2l_mAdd_congr
      (qb2l_mScale_assoc (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cu) IT5.PUp)
      (qb2l_mScale_assoc (gOfRat (qMul (qOfInt 2) ck)) (gOfRat Cd) IT5.PDn)
  have h1 : mEq
      (mAdd (mScale (gOfRat (qMul (qOfInt 2) ck)) (mScale (gOfRat Cu) IT5.PUp))
            (mScale (gOfRat (qMul (qOfInt 2) ck)) (mScale (gOfRat Cd) IT5.PDn)))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)) := by
    unfold M8; exact qb2l_mEq_symm (qb2l_mScale_add _ _ _)
  exact qb2l_mEq_trans hU
    (qb2l_mEq_trans h3 (qb2l_mEq_trans h2 h1))

/-- The coin plus its dagger collapses onto the doubled mass part:
`C8 + C8† = M8 + M8`. -/
theorem it6_C_add_daggerC (Cu Su Cd Sd : RatV3) :
    mEq (mAdd (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
      (mAdd (M8 Cu Cd) (M8 Cu Cd)) := by
  have hC : mEq (C8 Cu Su Cd Sd)
      (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))) := it6_C8_split Cu Su Cd Sd
  have hCd : mEq (dagger (C8 Cu Su Cd Sd))
      (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd))) := it6_C8dagger_split Cu Su Cd Sd
  have h1 : mEq (mAdd (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
      (mAdd (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd)))) :=
    qb2l_mAdd_congr hC hCd
  have h2 : mEq (mAdd (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd)))
            (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd))))
      (mAdd (mAdd (M8 Cu Cd) (M8 Cu Cd))
            (mAdd (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd)))) :=
    it6_swap_mid
  have hN : mEq (mAdd (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd))) (mZero 8) := by
    have hsc : mEq (mAdd (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd)))
        (mScale (gAdd (gNeg gI) gI) (N8 Su Sd)) :=
      qb2l_mScale_add_coeff (gNeg gI) gI (N8 Su Sd)
    exact qb2l_mEq_trans hsc
      (qb2l_mEq_trans (qb2l_mScale_congr it6_I_add_negI (qb2l_mEq_refl _))
        (qb2l_mScale_gZero (N8 Su Sd)))
  have h3 : mEq (mAdd (mAdd (M8 Cu Cd) (M8 Cu Cd))
            (mAdd (mScale (gNeg gI) (N8 Su Sd)) (mScale gI (N8 Su Sd))))
      (mAdd (mAdd (M8 Cu Cd) (M8 Cu Cd)) (mZero 8)) :=
    qb2l_mAdd_congr (qb2l_mEq_refl _) hN
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2
      (qb2l_mEq_trans h3 (it6_add_zero_right (qb2l_mEq_refl (mZero 8)))))

/-- `M8 + M8 = (2) • M8`. -/
theorem it6_M8_add_self (Cu Cd : RatV3) :
    mEq (mAdd (M8 Cu Cd) (M8 Cu Cd))
      (mScale (gOfRat (qOfInt 2)) (M8 Cu Cd)) := by
  have h1 : mEq (mAdd (M8 Cu Cd) (M8 Cu Cd))
      (mAdd (mScale gOne (M8 Cu Cd)) (mScale gOne (M8 Cu Cd))) :=
    qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mScale_one (M8 Cu Cd)))
      (qb2l_mEq_symm (qb2l_mScale_one (M8 Cu Cd)))
  have h2 : mEq (mAdd (mScale gOne (M8 Cu Cd)) (mScale gOne (M8 Cu Cd)))
      (mScale (gAdd gOne gOne) (M8 Cu Cd)) :=
    qb2l_mScale_add_coeff gOne gOne (M8 Cu Cd)
  have hgg : gEq (gAdd gOne gOne) (gOfRat (qOfInt 2)) :=
    gRing_eq (fun _ => gZero)
      (RExpr.add (RExpr.const 1) (RExpr.const 1))
      (RExpr.const 2) rfl
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2 (qb2l_mScale_congr hgg (qb2l_mEq_refl _)))

/-- The scaled doubled mass part is the energy cosine:
`ck • (M8 + M8) = energyCosT`. -/
theorem it6_scale_M8_add (ck Cu Cd : RatV3) :
    mEq (mScale (gOfRat ck) (mAdd (M8 Cu Cd) (M8 Cu Cd)))
      (energyCosT ck Cu Cd) := by
  have hq : qEq (qMul ck (qOfInt 2)) (qMul (qOfInt 2) ck) :=
    qRing_eq (fun i => if i = 0 then ck else qOfInt 2)
      (RExpr.mul (RExpr.var 0) (RExpr.var 1))
      (RExpr.mul (RExpr.var 1) (RExpr.var 0)) rfl
  have hsc : gEq (gMul (gOfRat ck) (gOfRat (qOfInt 2)))
      (gOfRat (qMul (qOfInt 2) ck)) :=
    bt3_gEq_trans (qb2_gMul_gOfRat ck (qOfInt 2)) (qb2_gOfRat_congr hq)
  have h1 : mEq (mScale (gOfRat ck) (mAdd (M8 Cu Cd) (M8 Cu Cd)))
      (mScale (gOfRat ck) (mScale (gOfRat (qOfInt 2)) (M8 Cu Cd))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) (it6_M8_add_self Cu Cd)
  have h2 : mEq (mScale (gOfRat ck) (mScale (gOfRat (qOfInt 2)) (M8 Cu Cd)))
      (mScale (gMul (gOfRat ck) (gOfRat (qOfInt 2))) (M8 Cu Cd)) :=
    qb2l_mEq_symm (qb2l_mScale_assoc (gOfRat ck) (gOfRat (qOfInt 2)) (M8 Cu Cd))
  have h3 : mEq (mScale (gMul (gOfRat ck) (gOfRat (qOfInt 2))) (M8 Cu Cd))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)) :=
    qb2l_mScale_congr hsc (qb2l_mEq_refl _)
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2
      (qb2l_mEq_trans h3 (qb2l_mEq_symm (it6_energyCosT_scale ck Cu Cd))))

/-- The twisted commutation `C8† · X = X · C8`, from `X M = M X` and
`X N + N X = 0`. -/
theorem it6_daggerC_X (X : GMat 8) (Cu Su Cd Sd : RatV3)
    (hXPup : mEq (mMul X IT5.PUp) (mMul IT5.PUp X))
    (hXPDn : mEq (mMul X IT5.PDn) (mMul IT5.PDn X))
    (hXBup : mEq (IT5.acm8 X IT5.BUp) (mZero 8))
    (hXBDn : mEq (IT5.acm8 X IT5.BDn) (mZero 8)) :
    mEq (mMul (dagger (C8 Cu Su Cd Sd)) X) (mMul X (C8 Cu Su Cd Sd)) := by
  have hCd : mEq (dagger (C8 Cu Su Cd Sd))
      (mAdd (M8 Cu Cd) (mScale gI (N8 Su Sd))) := it6_C8dagger_split Cu Su Cd Sd
  have hC : mEq (C8 Cu Su Cd Sd)
      (mAdd (M8 Cu Cd) (mScale (gNeg gI) (N8 Su Sd))) := it6_C8_split Cu Su Cd Sd
  have hL : mEq (mMul (dagger (C8 Cu Su Cd Sd)) X)
      (mAdd (mMul (M8 Cu Cd) X) (mScale gI (mMul (N8 Su Sd) X))) :=
    qb2l_mEq_trans (qb2l_mMul_congr hCd (qb2l_mEq_refl _))
      (qb2l_mEq_trans (qb2l_mMul_add_l _ _ _)
        (qb2l_mAdd_congr (qb2l_mEq_refl _) (qb2l_mMul_scale_l _ _ _)))
  have hR : mEq (mMul X (C8 Cu Su Cd Sd))
      (mAdd (mMul X (M8 Cu Cd)) (mScale (gNeg gI) (mMul X (N8 Su Sd)))) :=
    qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) hC)
      (qb2l_mEq_trans (qb2l_mMul_add_r _ _ _)
        (qb2l_mAdd_congr (qb2l_mEq_refl _) (qb2l_mMul_scale_r _ _ _)))
  have hXM : mEq (mMul (M8 Cu Cd) X) (mMul X (M8 Cu Cd)) :=
    qb2l_mEq_symm (it6_XM_comm X Cu Cd hXPup hXPDn)
  have hNX : mEq (mMul (N8 Su Sd) X) (mNeg (mMul X (N8 Su Sd))) :=
    it6_neg_of_add_zero (it6_XN_anticomm X Su Sd hXBup hXBDn)
  have h4 : mEq (mScale gI (mMul (N8 Su Sd) X))
      (mScale (gNeg gI) (mMul X (N8 Su Sd))) :=
    qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) hNX)
      (qb2l_mEq_trans (qb2l_mScale_mNeg gI (mMul X (N8 Su Sd)))
        (qb2l_mEq_symm (qb2l_mScale_neg gI (mMul X (N8 Su Sd)))))
  have hc1 : mEq (mAdd (mMul (M8 Cu Cd) X) (mScale gI (mMul (N8 Su Sd) X)))
      (mAdd (mMul X (M8 Cu Cd)) (mScale (gNeg gI) (mMul X (N8 Su Sd)))) :=
    qb2l_mAdd_congr hXM h4
  exact qb2l_mEq_trans hL (qb2l_mEq_trans hc1 (qb2l_mEq_symm hR))


/-- The first group `A C + C† A` (with `A = ck I₈`) is the energy cosine. -/
theorem it6_front_G1 (ck Cu Su Cd Sd : RatV3) :
    mEq (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
          (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m)))
        (energyCosT ck Cu Cd) := by
  have hAC : mEq (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
      (mScale (gOfRat ck) (C8 Cu Su Cd Sd)) :=
    it6_scale_I8_mul_l (gOfRat ck) (C8 Cu Su Cd Sd)
  have hCdA : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m))
      (mScale (gOfRat ck) (dagger (C8 Cu Su Cd Sd))) :=
    it6_scale_I8_mul_r (gOfRat ck) (dagger (C8 Cu Su Cd Sd))
  have h1 : mEq (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m)))
      (mAdd (mScale (gOfRat ck) (C8 Cu Su Cd Sd))
            (mScale (gOfRat ck) (dagger (C8 Cu Su Cd Sd)))) :=
    qb2l_mAdd_congr hAC hCdA
  have h2 : mEq (mAdd (mScale (gOfRat ck) (C8 Cu Su Cd Sd))
        (mScale (gOfRat ck) (dagger (C8 Cu Su Cd Sd))))
      (mScale (gOfRat ck)
        (mAdd (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))) :=
    qb2l_mEq_symm (qb2l_mScale_add (gOfRat ck) (C8 Cu Su Cd Sd)
      (dagger (C8 Cu Su Cd Sd)))
  have h3 : mEq (mScale (gOfRat ck)
        (mAdd (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd))))
      (mScale (gOfRat ck) (mAdd (M8 Cu Cd) (M8 Cu Cd))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) (it6_C_add_daggerC Cu Su Cd Sd)
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2 (qb2l_mEq_trans h3 (it6_scale_M8_add ck Cu Cd)))

/-- The second group `−B C + C† B` (with `B = i sk X`) vanishes. -/
theorem it6_front_G2 (X : GMat 8) (sk Cu Su Cd Sd : RatV3)
    (hXPup : mEq (mMul X IT5.PUp) (mMul IT5.PUp X))
    (hXPDn : mEq (mMul X IT5.PDn) (mMul IT5.PDn X))
    (hXBup : mEq (IT5.acm8 X IT5.BUp) (mZero 8))
    (hXBDn : mEq (IT5.acm8 X IT5.BDn) (mZero 8)) :
    mEq (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
          (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X)))
        (mZero 8) := by
  have hB1 : mEq (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
      (mNeg (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd))) :=
    qb2l_mMul_neg_l (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd)
  have hBC : mEq (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd))
      (mScale (gMul gI (gOfRat sk)) (mMul X (C8 Cu Su Cd Sd))) :=
    qb2l_mMul_scale_l (gMul gI (gOfRat sk)) X (C8 Cu Su Cd Sd)
  have hCd2 : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X))
      (mScale (gMul gI (gOfRat sk)) (mMul (dagger (C8 Cu Su Cd Sd)) X)) :=
    qb2l_mMul_scale_r (gMul gI (gOfRat sk)) (dagger (C8 Cu Su Cd Sd)) X
  have htw : mEq (mMul (dagger (C8 Cu Su Cd Sd)) X) (mMul X (C8 Cu Su Cd Sd)) :=
    it6_daggerC_X X Cu Su Cd Sd hXPup hXPDn hXBup hXBDn
  have hCd3 : mEq (mScale (gMul gI (gOfRat sk)) (mMul (dagger (C8 Cu Su Cd Sd)) X))
      (mScale (gMul gI (gOfRat sk)) (mMul X (C8 Cu Su Cd Sd))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) htw
  have hCd4 : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X))
      (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd)) :=
    qb2l_mEq_trans hCd2 (qb2l_mEq_trans hCd3 (qb2l_mEq_symm hBC))
  have h1 : mEq (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X)))
      (mAdd (mNeg (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd)))
            (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd))) :=
    qb2l_mAdd_congr hB1 hCd4
  exact qb2l_mEq_trans h1
    (it6_neg_add_self (mMul (mScale (gMul gI (gOfRat sk)) X) (C8 Cu Su Cd Sd)))

/-- Conjunct 1 of the exact front dispersion: the cleared energy cosine of
the front is `2 ck M`. -/
theorem it6_front_twoCosE (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (twoCosE (frontU X ck sk Cu Su Cd Sd)) (energyCosT ck Cu Cd) := by
  obtain ⟨hXdag, hX2, hXPup, hXPDn, hXBup, hXBDn⟩ := hX
  have hstep1 : mEq (twoCosE (frontU X ck sk Cu Su Cd Sd))
      (mAdd (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
            (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))) := by
    have h1 : mEq (twoCosE (frontU X ck sk Cu Su Cd Sd))
        (mAdd (frontU X ck sk Cu Su Cd Sd)
              (dagger (frontU X ck sk Cu Su Cd Sd))) := by
      unfold twoCosE; exact qb2l_mEq_refl _
    have h2 : mEq (frontU X ck sk Cu Su Cd Sd)
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)) := by
      unfold frontU; exact qb2l_mEq_refl _
    have h3 : mEq (dagger (frontU X ck sk Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))) :=
      qb2l_mEq_trans (qb2l_dagger_congr h2)
        (qb2l_dagger_mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
    exact qb2l_mEq_trans h1 (qb2l_mAdd_congr h2 h3)
  have hS : mEq (shift8 X ck sk)
      (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mNeg (mScale (gMul gI (gOfRat sk)) X))) :=
    it6_shift8_split X ck sk
  have hSd : mEq (dagger (shift8 X ck sk))
      (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mScale (gMul gI (gOfRat sk)) X)) :=
    it6_shift8_dagger X ck sk hXdag
  have hSC : mEq (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
      (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
            (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))) :=
    qb2l_mEq_trans (qb2l_mMul_congr hS (qb2l_mEq_refl (C8 Cu Su Cd Sd)))
      (qb2l_mMul_add_l (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
  have hCdS : mEq (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
      (mAdd (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m))
            (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X))) :=
    qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl (dagger (C8 Cu Su Cd Sd))) hSd)
      (qb2l_mMul_add_r (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m)
        (mScale (gMul gI (gOfRat sk)) X))
  have h4 : mEq (mAdd (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
              (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd)))
        (mAdd (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m))
              (mMul (dagger (C8 Cu Su Cd Sd))
                    (mScale (gMul gI (gOfRat sk)) X)))) :=
    qb2l_mAdd_congr hSC hCdS
  have h5 : mEq (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
              (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd)))
        (mAdd (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m))
              (mMul (dagger (C8 Cu Su Cd Sd))
                    (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
              (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m)))
        (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
              (mMul (dagger (C8 Cu Su Cd Sd))
                    (mScale (gMul gI (gOfRat sk)) X)))) :=
    @it6_swap_mid (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
      (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
      (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m))
      (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gMul gI (gOfRat sk)) X))
  have h6 : mEq (mAdd (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (C8 Cu Su Cd Sd))
              (mMul (dagger (C8 Cu Su Cd Sd)) (mScale (gOfRat ck) IT5.I8m)))
        (mAdd (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (C8 Cu Su Cd Sd))
              (mMul (dagger (C8 Cu Su Cd Sd))
                    (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (energyCosT ck Cu Cd) (mZero 8)) :=
    qb2l_mAdd_congr (it6_front_G1 ck Cu Su Cd Sd)
      (it6_front_G2 X sk Cu Su Cd Sd hXPup hXPDn hXBup hXBDn)
  exact qb2l_mEq_trans hstep1
    (qb2l_mEq_trans h4
      (qb2l_mEq_trans h5
        (qb2l_mEq_trans h6
          (it6_add_zero_right (qb2l_mEq_refl (mZero 8))))))

/-- `X` commutes with the off-circle coin square `coinSq`. -/
theorem it6_coinSq_comm_X (X : GMat 8) (Cu Su Cd Sd : RatV3)
    (hXPup : mEq (mMul X IT5.PUp) (mMul IT5.PUp X))
    (hXPDn : mEq (mMul X IT5.PDn) (mMul IT5.PDn X)) :
    mEq (mMul X (coinSq Cu Su Cd Sd)) (mMul (coinSq Cu Su Cd Sd) X) := by
  have h := it6_XM_comm X (qAdd (qMul Cu Cu) (qMul Su Su))
    (qAdd (qMul Cd Cd) (qMul Sd Sd)) hXPup hXPDn
  have hco : mEq (M8 (qAdd (qMul Cu Cu) (qMul Su Su))
      (qAdd (qMul Cd Cd) (qMul Sd Sd))) (coinSq Cu Su Cd Sd) := by
    unfold M8 coinSq; exact qb2l_mEq_refl _
  exact qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mEq_symm hco))
    (qb2l_mEq_trans h (qb2l_mMul_congr hco (qb2l_mEq_refl _)))

/-- `shiftSq` is a scalar multiple of `I₈`, hence commutes with everything. -/
theorem it6_shiftSq_comm (ck sk : RatV3) (W : GMat 8) :
    mEq (mMul (shiftSq ck sk) W) (mMul W (shiftSq ck sk)) := by
  have h1 : mEq (mMul (shiftSq ck sk) W)
      (mScale (gOfRat (qAdd (qMul ck ck) (qMul sk sk))) W) := by
    unfold shiftSq; exact it6_scale_I8_mul_l
      (gOfRat (qAdd (qMul ck ck) (qMul sk sk))) W
  have h2 : mEq (mMul W (shiftSq ck sk))
      (mScale (gOfRat (qAdd (qMul ck ck) (qMul sk sk))) W) := by
    unfold shiftSq; exact it6_scale_I8_mul_r
      (gOfRat (qAdd (qMul ck ck) (qMul sk sk))) W
  exact qb2l_mEq_trans h1 (qb2l_mEq_symm h2)

/-- The directional shift commutes with `coinSq`. -/
theorem it6_S_coinSq_comm (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hXPup : mEq (mMul X IT5.PUp) (mMul IT5.PUp X))
    (hXPDn : mEq (mMul X IT5.PDn) (mMul IT5.PDn X)) :
    mEq (mMul (shift8 X ck sk) (coinSq Cu Su Cd Sd))
      (mMul (coinSq Cu Su Cd Sd) (shift8 X ck sk)) := by
  have hXc : mEq (mMul X (coinSq Cu Su Cd Sd))
      (mMul (coinSq Cu Su Cd Sd) X) :=
    it6_coinSq_comm_X X Cu Su Cd Sd hXPup hXPDn
  have hA1 : mEq (mMul (mScale (gOfRat ck) IT5.I8m) (coinSq Cu Su Cd Sd))
      (mScale (gOfRat ck) (coinSq Cu Su Cd Sd)) :=
    it6_scale_I8_mul_l (gOfRat ck) (coinSq Cu Su Cd Sd)
  have hA2 : mEq (mMul (coinSq Cu Su Cd Sd) (mScale (gOfRat ck) IT5.I8m))
      (mScale (gOfRat ck) (coinSq Cu Su Cd Sd)) :=
    it6_scale_I8_mul_r (gOfRat ck) (coinSq Cu Su Cd Sd)
  have hB1 : mEq (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X))
      (coinSq Cu Su Cd Sd))
      (mNeg (mScale (gMul gI (gOfRat sk))
        (mMul (coinSq Cu Su Cd Sd) X))) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_l (mScale (gMul gI (gOfRat sk)) X) (coinSq Cu Su Cd Sd))
      (qb2l_mEq_trans
        (qb2l_mNeg_congr
          (qb2l_mMul_scale_l (gMul gI (gOfRat sk)) X (coinSq Cu Su Cd Sd)))
        (qb2l_mNeg_congr (qb2l_mScale_congr (bt3_gEq_refl _) hXc)))
  have hB2 : mEq (mMul (coinSq Cu Su Cd Sd)
      (mNeg (mScale (gMul gI (gOfRat sk)) X)))
      (mNeg (mScale (gMul gI (gOfRat sk))
        (mMul (coinSq Cu Su Cd Sd) X))) :=
    qb2l_mEq_trans
      (qb2l_mMul_neg_r (coinSq Cu Su Cd Sd) (mScale (gMul gI (gOfRat sk)) X))
      (qb2l_mNeg_congr
        (qb2l_mMul_scale_r (gMul gI (gOfRat sk)) (coinSq Cu Su Cd Sd) X))
  have hL : mEq (mMul (shift8 X ck sk) (coinSq Cu Su Cd Sd))
      (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (coinSq Cu Su Cd Sd))
            (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (coinSq Cu Su Cd Sd))) :=
    qb2l_mEq_trans
      (qb2l_mMul_congr (it6_shift8_split X ck sk) (qb2l_mEq_refl _))
      (qb2l_mMul_add_l (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X)) (coinSq Cu Su Cd Sd))
  have hR : mEq (mMul (coinSq Cu Su Cd Sd) (shift8 X ck sk))
      (mAdd (mMul (coinSq Cu Su Cd Sd) (mScale (gOfRat ck) IT5.I8m))
            (mMul (coinSq Cu Su Cd Sd)
              (mNeg (mScale (gMul gI (gOfRat sk)) X)))) :=
    qb2l_mEq_trans
      (qb2l_mMul_congr (qb2l_mEq_refl _) (it6_shift8_split X ck sk))
      (qb2l_mMul_add_r (coinSq Cu Su Cd Sd) (mScale (gOfRat ck) IT5.I8m)
        (mNeg (mScale (gMul gI (gOfRat sk)) X)))
  have h1 : mEq (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (coinSq Cu Su Cd Sd))
        (mMul (mNeg (mScale (gMul gI (gOfRat sk)) X)) (coinSq Cu Su Cd Sd)))
      (mAdd (mScale (gOfRat ck) (coinSq Cu Su Cd Sd))
            (mNeg (mScale (gMul gI (gOfRat sk))
              (mMul (coinSq Cu Su Cd Sd) X)))) :=
    qb2l_mAdd_congr hA1 hB1
  have h2 : mEq (mAdd (mMul (coinSq Cu Su Cd Sd) (mScale (gOfRat ck) IT5.I8m))
        (mMul (coinSq Cu Su Cd Sd)
          (mNeg (mScale (gMul gI (gOfRat sk)) X))))
      (mAdd (mScale (gOfRat ck) (coinSq Cu Su Cd Sd))
            (mNeg (mScale (gMul gI (gOfRat sk))
              (mMul (coinSq Cu Su Cd Sd) X)))) :=
    qb2l_mAdd_congr hA2 hB2
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans h1
      (qb2l_mEq_trans (qb2l_mEq_symm h2) (qb2l_mEq_symm hR)))

/-- The front's left unitarity defect: `U · U† = coinSq · shiftSq`. -/
theorem it6_front_UUdag (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (mMul (frontU X ck sk Cu Su Cd Sd)
          (dagger (frontU X ck sk Cu Su Cd Sd)))
      (mMul (coinSq Cu Su Cd Sd) (shiftSq ck sk)) := by
  obtain ⟨hXdag, hX2, hXPup, hXPDn, hXBup, hXBDn⟩ := hX
  have hU : mEq (frontU X ck sk Cu Su Cd Sd)
      (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)) := by
    unfold frontU; exact qb2l_mEq_refl _
  have hUd : mEq (dagger (frontU X ck sk Cu Su Cd Sd))
      (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))) :=
    qb2l_mEq_trans (qb2l_dagger_congr hU)
      (qb2l_dagger_mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
  have h0 : mEq (mMul (frontU X ck sk Cu Su Cd Sd)
        (dagger (frontU X ck sk Cu Su Cd Sd)))
      (mMul (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))) :=
    qb2l_mMul_congr hU hUd
  have e1 : mEq (mMul (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (mMul (shift8 X ck sk)
        (mMul (C8 Cu Su Cd Sd)
          (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))) :=
    qb2l_mMul_assoc (shift8 X ck sk) (C8 Cu Su Cd Sd)
      (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
  have e2 : mEq (mMul (C8 Cu Su Cd Sd)
        (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (mMul (coinSq Cu Su Cd Sd) (dagger (shift8 X ck sk))) :=
    qb2l_mEq_trans
      (qb2l_mEq_symm (qb2l_mMul_assoc (C8 Cu Su Cd Sd)
        (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))))
      (qb2l_mMul_congr (it6_C8_C8dagger_sq Cu Su Cd Sd) (qb2l_mEq_refl _))
  have e3 : mEq (mMul (shift8 X ck sk)
        (mMul (coinSq Cu Su Cd Sd) (dagger (shift8 X ck sk))))
      (mMul (mMul (shift8 X ck sk) (coinSq Cu Su Cd Sd))
        (dagger (shift8 X ck sk))) :=
    qb2l_mEq_symm (qb2l_mMul_assoc (shift8 X ck sk)
      (coinSq Cu Su Cd Sd) (dagger (shift8 X ck sk)))
  have e4 : mEq (mMul (mMul (shift8 X ck sk) (coinSq Cu Su Cd Sd))
        (dagger (shift8 X ck sk)))
      (mMul (mMul (coinSq Cu Su Cd Sd) (shift8 X ck sk))
        (dagger (shift8 X ck sk))) :=
    qb2l_mMul_congr (it6_S_coinSq_comm X ck sk Cu Su Cd Sd hXPup hXPDn)
      (qb2l_mEq_refl _)
  have e5 : mEq (mMul (mMul (coinSq Cu Su Cd Sd) (shift8 X ck sk))
        (dagger (shift8 X ck sk)))
      (mMul (coinSq Cu Su Cd Sd)
        (mMul (shift8 X ck sk) (dagger (shift8 X ck sk)))) :=
    qb2l_mMul_assoc (coinSq Cu Su Cd Sd) (shift8 X ck sk)
      (dagger (shift8 X ck sk))
  have e6 : mEq (mMul (coinSq Cu Su Cd Sd)
        (mMul (shift8 X ck sk) (dagger (shift8 X ck sk))))
      (mMul (coinSq Cu Su Cd Sd) (shiftSq ck sk)) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (it6_shift8_sq X ck sk hXdag hX2)
  exact qb2l_mEq_trans h0
    (qb2l_mEq_trans e1
      (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) e2)
        (qb2l_mEq_trans e3
          (qb2l_mEq_trans e4 (qb2l_mEq_trans e5 e6)))))

/-- The front's right unitarity defect: `U† · U = shiftSq · coinSq`. -/
theorem it6_front_UdagU (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
          (frontU X ck sk Cu Su Cd Sd))
      (mMul (shiftSq ck sk) (coinSq Cu Su Cd Sd)) := by
  obtain ⟨hXdag, hX2, hXPup, hXPDn, hXBup, hXBDn⟩ := hX
  have hU : mEq (frontU X ck sk Cu Su Cd Sd)
      (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)) := by
    unfold frontU; exact qb2l_mEq_refl _
  have hUd : mEq (dagger (frontU X ck sk Cu Su Cd Sd))
      (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))) :=
    qb2l_mEq_trans (qb2l_dagger_congr hU)
      (qb2l_dagger_mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
  have h0 : mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
        (frontU X ck sk Cu Su Cd Sd))
      (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))) :=
    qb2l_mMul_congr hUd hU
  have e1 : mEq (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk)))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)))
      (mMul (dagger (C8 Cu Su Cd Sd))
        (mMul (dagger (shift8 X ck sk))
          (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)))) :=
    qb2l_mMul_assoc (dagger (C8 Cu Su Cd Sd)) (dagger (shift8 X ck sk))
      (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd))
  have e2 : mEq (mMul (dagger (shift8 X ck sk))
        (mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)))
      (mMul (shiftSq ck sk) (C8 Cu Su Cd Sd)) :=
    qb2l_mEq_trans
      (qb2l_mEq_symm (qb2l_mMul_assoc (dagger (shift8 X ck sk))
        (shift8 X ck sk) (C8 Cu Su Cd Sd)))
      (qb2l_mMul_congr (it6_shift8_dagger_sq X ck sk hXdag hX2)
        (qb2l_mEq_refl _))
  have e3 : mEq (mMul (dagger (C8 Cu Su Cd Sd))
        (mMul (shiftSq ck sk) (C8 Cu Su Cd Sd)))
      (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (shiftSq ck sk))
        (C8 Cu Su Cd Sd)) :=
    qb2l_mEq_symm (qb2l_mMul_assoc (dagger (C8 Cu Su Cd Sd))
      (shiftSq ck sk) (C8 Cu Su Cd Sd))
  have e4 : mEq (mMul (mMul (dagger (C8 Cu Su Cd Sd)) (shiftSq ck sk))
        (C8 Cu Su Cd Sd))
      (mMul (mMul (shiftSq ck sk) (dagger (C8 Cu Su Cd Sd)))
        (C8 Cu Su Cd Sd)) :=
    qb2l_mMul_congr (qb2l_mEq_symm (it6_shiftSq_comm ck sk (dagger (C8 Cu Su Cd Sd))))
      (qb2l_mEq_refl _)
  have e5 : mEq (mMul (mMul (shiftSq ck sk) (dagger (C8 Cu Su Cd Sd)))
        (C8 Cu Su Cd Sd))
      (mMul (shiftSq ck sk)
        (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd))) :=
    qb2l_mMul_assoc (shiftSq ck sk) (dagger (C8 Cu Su Cd Sd))
      (C8 Cu Su Cd Sd)
  have e6 : mEq (mMul (shiftSq ck sk)
        (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd)))
      (mMul (shiftSq ck sk) (coinSq Cu Su Cd Sd)) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (it6_C8dagger_C8_sq Cu Su Cd Sd)
  exact qb2l_mEq_trans h0
    (qb2l_mEq_trans e1
      (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) e2)
        (qb2l_mEq_trans e3
          (qb2l_mEq_trans e4 (qb2l_mEq_trans e5 e6)))))

/-- The front's two unitarity defects coincide: `U · U† = U† · U`. -/
theorem it6_front_UUdag_eq (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (mMul (frontU X ck sk Cu Su Cd Sd)
          (dagger (frontU X ck sk Cu Su Cd Sd)))
      (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
        (frontU X ck sk Cu Su Cd Sd)) :=
  qb2l_mEq_trans (it6_front_UUdag X ck sk Cu Su Cd Sd hX)
    (qb2l_mEq_trans
      (qb2l_mEq_symm (it6_shiftSq_comm ck sk (coinSq Cu Su Cd Sd)))
      (qb2l_mEq_symm (it6_front_UdagU X ck sk Cu Su Cd Sd hX)))

/-- Double negation on matrices. -/
theorem it6_mNeg_mNeg (A : GMat 8) : mEq (mNeg (mNeg A)) A :=
  fun _ _ => qb2l_gNeg_gNeg _

/-- Negation distributes over matrix addition. -/
theorem it6_mNeg_add (A B : GMat 8) :
    mEq (mNeg (mAdd A B)) (mAdd (mNeg A) (mNeg B)) :=
  fun i j => SetoidRing.negAdd gaussRing (A i j) (B i j)

/-- `A + A = (2) • A`. -/
theorem it6_add_self_scale (A : GMat 8) :
    mEq (mAdd A A) (mScale (gOfRat (qOfInt 2)) A) := by
  have h1 : mEq (mAdd A A)
      (mAdd (mScale gOne A) (mScale gOne A)) :=
    qb2l_mAdd_congr (qb2l_mEq_symm (qb2l_mScale_one A))
      (qb2l_mEq_symm (qb2l_mScale_one A))
  have h2 : mEq (mAdd (mScale gOne A) (mScale gOne A))
      (mScale (gAdd gOne gOne) A) :=
    qb2l_mScale_add_coeff gOne gOne A
  have hgg : gEq (gAdd gOne gOne) (gOfRat (qOfInt 2)) :=
    gRing_eq (fun _ => gZero)
      (RExpr.add (RExpr.const 1) (RExpr.const 1))
      (RExpr.const 2) rfl
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2 (qb2l_mScale_congr hgg (qb2l_mEq_refl _)))


/-- `Z + (−Z) = 0`. -/
theorem it6_add_neg_self (Z : GMat 8) : mEq (mAdd Z (mNeg Z)) (mZero 8) :=
  qb2l_mEq_trans (qb2l_mAdd_comm Z (mNeg Z)) (it6_neg_add_self Z)

/-- The polarisation identity `(A+B)² − (A−B)² = 2(AB + BA)`. -/
theorem it6_sq_sum_diff (A B : GMat 8) :
    mEq (mAdd (mMul (mAdd A B) (mAdd A B))
          (mNeg (mMul (mSub A B) (mSub A B))))
      (mScale (gOfRat (qOfInt 2)) (mAdd (mMul A B) (mMul B A))) := by
  -- (A+B)^2
  have hP : mEq (mMul (mAdd A B) (mAdd A B))
      (mAdd (mAdd (mMul A A) (mMul A B))
            (mAdd (mMul B A) (mMul B B))) :=
    it6_mul2x2 (A := A) (B := B) (C := A) (D := B)
  -- mSub A B = mAdd A (mNeg B)
  have hsub : mEq (mSub A B) (mAdd A (mNeg B)) := fun _ _ => bt3_gEq_refl _
  -- (A-B)^2
  have hQ0 : mEq (mMul (mSub A B) (mSub A B))
      (mMul (mAdd A (mNeg B)) (mAdd A (mNeg B))) :=
    qb2l_mMul_congr hsub hsub
  have hQ1 : mEq (mMul (mAdd A (mNeg B)) (mAdd A (mNeg B)))
      (mAdd (mAdd (mMul A A) (mMul A (mNeg B)))
            (mAdd (mMul (mNeg B) A) (mMul (mNeg B) (mNeg B)))) :=
    it6_mul2x2 (A := A) (B := mNeg B) (C := A) (D := mNeg B)
  have hAN : mEq (mMul A (mNeg B)) (mNeg (mMul A B)) := qb2l_mMul_neg_r A B
  have hBN : mEq (mMul (mNeg B) A) (mNeg (mMul B A)) := qb2l_mMul_neg_l B A
  have hNN : mEq (mNeg (mNeg (mMul B B))) (mMul B B) :=
    fun _ _ => qb2l_gNeg_gNeg _
  have hBB : mEq (mMul (mNeg B) (mNeg B)) (mMul B B) :=
    qb2l_mEq_trans (qb2l_mMul_neg_l B (mNeg B))
      (qb2l_mEq_trans (qb2l_mNeg_congr (qb2l_mMul_neg_r B B)) hNN)
  have hQ2 : mEq (mAdd (mAdd (mMul A A) (mMul A (mNeg B)))
        (mAdd (mMul (mNeg B) A) (mMul (mNeg B) (mNeg B))))
      (mAdd (mAdd (mMul A A) (mNeg (mMul A B)))
            (mAdd (mNeg (mMul B A)) (mMul B B))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr (qb2l_mEq_refl _) hAN)
      (qb2l_mAdd_congr hBN hBB)
  have hQ : mEq (mMul (mSub A B) (mSub A B))
      (mAdd (mAdd (mMul A A) (mNeg (mMul A B)))
            (mAdd (mNeg (mMul B A)) (mMul B B))) :=
    qb2l_mEq_trans hQ0 (qb2l_mEq_trans hQ1 hQ2)
  -- negate (A-B)^2 and distribute the negation
  have hND : mEq (mNeg (mMul (mSub A B) (mSub A B)))
      (mAdd (mAdd (mNeg (mMul A A)) (mMul A B))
            (mAdd (mMul B A) (mNeg (mMul B B)))) := by
    have h1 : mEq (mNeg (mAdd (mAdd (mMul A A) (mNeg (mMul A B)))
            (mAdd (mNeg (mMul B A)) (mMul B B))))
        (mAdd (mNeg (mAdd (mMul A A) (mNeg (mMul A B))))
              (mNeg (mAdd (mNeg (mMul B A)) (mMul B B)))) :=
      it6_mNeg_add (mAdd (mMul A A) (mNeg (mMul A B)))
        (mAdd (mNeg (mMul B A)) (mMul B B))
    have h2 : mEq (mNeg (mAdd (mMul A A) (mNeg (mMul A B))))
        (mAdd (mNeg (mMul A A)) (mMul A B)) :=
      qb2l_mEq_trans
        (it6_mNeg_add (mMul A A) (mNeg (mMul A B)))
        (qb2l_mAdd_congr (qb2l_mEq_refl (mNeg (mMul A A)))
          (it6_mNeg_mNeg (mMul A B)))
    have h3 : mEq (mNeg (mAdd (mNeg (mMul B A)) (mMul B B)))
        (mAdd (mMul B A) (mNeg (mMul B B))) :=
      qb2l_mEq_trans
        (it6_mNeg_add (mNeg (mMul B A)) (mMul B B))
        (qb2l_mAdd_congr (it6_mNeg_mNeg (mMul B A))
          (qb2l_mEq_refl (mNeg (mMul B B))))
    exact qb2l_mEq_trans (qb2l_mNeg_congr hQ)
      (qb2l_mEq_trans h1 (qb2l_mAdd_congr h2 h3))
  -- assemble the eight-term sum
  have hL : mEq (mAdd (mMul (mAdd A B) (mAdd A B))
        (mNeg (mMul (mSub A B) (mSub A B))))
      (mAdd (mAdd (mAdd (mMul A A) (mMul A B))
              (mAdd (mMul B A) (mMul B B)))
        (mAdd (mAdd (mNeg (mMul A A)) (mMul A B))
              (mAdd (mMul B A) (mNeg (mMul B B))))) :=
    qb2l_mAdd_congr hP hND
  -- three swap_mid steps regroup the eight terms
  have hR : mEq (mAdd (mAdd (mAdd (mMul A A) (mMul A B))
              (mAdd (mMul B A) (mMul B B)))
        (mAdd (mAdd (mNeg (mMul A A)) (mMul A B))
              (mAdd (mMul B A) (mNeg (mMul B B)))))
      (mAdd (mAdd (mAdd (mMul A A) (mNeg (mMul A A)))
              (mAdd (mMul A B) (mMul A B)))
        (mAdd (mAdd (mMul B A) (mMul B A))
              (mAdd (mMul B B) (mNeg (mMul B B))))) := by
    have s1 : mEq (mAdd (mAdd (mAdd (mMul A A) (mMul A B))
              (mAdd (mMul B A) (mMul B B)))
        (mAdd (mAdd (mNeg (mMul A A)) (mMul A B))
              (mAdd (mMul B A) (mNeg (mMul B B)))))
      (mAdd (mAdd (mAdd (mMul A A) (mMul A B))
              (mAdd (mNeg (mMul A A)) (mMul A B)))
        (mAdd (mAdd (mMul B A) (mMul B B))
              (mAdd (mMul B A) (mNeg (mMul B B))))) :=
      @it6_swap_mid (mAdd (mMul A A) (mMul A B)) (mAdd (mMul B A) (mMul B B))
        (mAdd (mNeg (mMul A A)) (mMul A B))
        (mAdd (mMul B A) (mNeg (mMul B B)))
    have s2 : mEq (mAdd (mAdd (mMul A A) (mMul A B))
            (mAdd (mNeg (mMul A A)) (mMul A B)))
        (mAdd (mAdd (mMul A A) (mNeg (mMul A A)))
              (mAdd (mMul A B) (mMul A B))) :=
      @it6_swap_mid (mMul A A) (mMul A B) (mNeg (mMul A A)) (mMul A B)
    have s3 : mEq (mAdd (mAdd (mMul B A) (mMul B B))
            (mAdd (mMul B A) (mNeg (mMul B B))))
        (mAdd (mAdd (mMul B A) (mMul B A))
              (mAdd (mMul B B) (mNeg (mMul B B)))) :=
      @it6_swap_mid (mMul B A) (mMul B B) (mMul B A)
        (mNeg (mMul B B))
    exact qb2l_mEq_trans s1 (qb2l_mAdd_congr s2 s3)
  -- cancel the AA/−AA and BB/−BB pairs, double the cross terms
  have hz1 : mEq (mAdd (mMul A A) (mNeg (mMul A A))) (mZero 8) :=
    it6_add_neg_self (mMul A A)
  have hz2 : mEq (mAdd (mMul B B) (mNeg (mMul B B))) (mZero 8) :=
    it6_add_neg_self (mMul B B)
  have hd1 : mEq (mAdd (mMul A B) (mMul A B))
      (mScale (gOfRat (qOfInt 2)) (mMul A B)) :=
    it6_add_self_scale (mMul A B)
  have hd2 : mEq (mAdd (mMul B A) (mMul B A))
      (mScale (gOfRat (qOfInt 2)) (mMul B A)) :=
    it6_add_self_scale (mMul B A)
  have hconv1 : mEq (mAdd (mAdd (mAdd (mMul A A) (mNeg (mMul A A)))
              (mAdd (mMul A B) (mMul A B)))
        (mAdd (mAdd (mMul B A) (mMul B A))
              (mAdd (mMul B B) (mNeg (mMul B B)))))
      (mAdd (mAdd (mZero 8) (mScale (gOfRat (qOfInt 2)) (mMul A B)))
            (mAdd (mScale (gOfRat (qOfInt 2)) (mMul B A)) (mZero 8))) :=
    qb2l_mAdd_congr (qb2l_mAdd_congr hz1 hd1) (qb2l_mAdd_congr hd2 hz2)
  have hconv2 : mEq (mAdd (mAdd (mZero 8)
            (mScale (gOfRat (qOfInt 2)) (mMul A B)))
        (mAdd (mScale (gOfRat (qOfInt 2)) (mMul B A)) (mZero 8)))
      (mAdd (mScale (gOfRat (qOfInt 2)) (mMul A B))
            (mScale (gOfRat (qOfInt 2)) (mMul B A))) :=
    qb2l_mAdd_congr (it6_add_zero_left (qb2l_mEq_refl (mZero 8)))
      (it6_add_zero_right (qb2l_mEq_refl (mZero 8)))
  have hconv3 : mEq (mAdd (mScale (gOfRat (qOfInt 2)) (mMul A B))
        (mScale (gOfRat (qOfInt 2)) (mMul B A)))
      (mScale (gOfRat (qOfInt 2)) (mAdd (mMul A B) (mMul B A))) :=
    qb2l_mEq_symm (qb2l_mScale_add (gOfRat (qOfInt 2))
      (mMul A B) (mMul B A))
  exact qb2l_mEq_trans hL
    (qb2l_mEq_trans hR
      (qb2l_mEq_trans hconv1
        (qb2l_mEq_trans hconv2 hconv3)))

/-- `(−i)·(−i) = −1`. -/
theorem it6_negI_mul_negI : gEq (gMul (gNeg gI) (gNeg gI)) (gNeg gOne) :=
  bt3_gEq_trans
    (bt3_gEq_trans (SetoidRing.negMulL gaussRing gI (gNeg gI))
      (bt3_gNeg_congr (SetoidRing.negMulR gaussRing gI gI)))
    (bt3_gEq_trans (qb2l_gNeg_gNeg (gMul gI gI)) qb2l_gMul_gI_sq)

/-- `(−1) • X = −X`. -/
theorem it6_scale_negOne (X : GMat 8) : mEq (mScale (gNeg gOne) X) (mNeg X) :=
  fun i j => gRing_eq (fun _ => X i j)
    (RExpr.mul (RExpr.neg (RExpr.const 1)) (RExpr.var 0))
    (RExpr.neg (RExpr.var 0)) rfl

/-- `2·2 = 4` on the rational share. -/
theorem it6_qMul_two_two : qEq (qMul (qOfInt 2) (qOfInt 2)) (qOfInt 4) :=
  qRing_eq (fun _ => qZero)
    (RExpr.mul (RExpr.const 2) (RExpr.const 2))
    (RExpr.const 4) rfl

/-- The squared cleared energy cosine. -/
theorem it6_twoCosE_sq (U : GMat 8) :
    mEq (mMul (twoCosE U) (twoCosE U))
      (mMul (mAdd U (dagger U)) (mAdd U (dagger U))) := by
  unfold twoCosE; exact qb2l_mEq_refl _

/-- The squared cleared energy sine: `twoSinE(U)² = −(U − U†)²`. -/
theorem it6_twoSinE_sq (U : GMat 8) :
    mEq (mMul (twoSinE U) (twoSinE U))
      (mNeg (mMul (mSub U (dagger U)) (mSub U (dagger U)))) := by
  have h1 : mEq (mMul (twoSinE U) (twoSinE U))
      (mMul (mScale (gNeg gI) (mSub U (dagger U)))
            (mScale (gNeg gI) (mSub U (dagger U)))) := by
    unfold twoSinE; exact qb2l_mEq_refl _
  have h2 : mEq (mMul (mScale (gNeg gI) (mSub U (dagger U)))
        (mScale (gNeg gI) (mSub U (dagger U))))
      (mScale (gMul (gNeg gI) (gNeg gI))
        (mMul (mSub U (dagger U)) (mSub U (dagger U)))) :=
    qb2l_mScale_mMul (gNeg gI) (gNeg gI)
      (mSub U (dagger U)) (mSub U (dagger U))
  have h3 : mEq (mScale (gMul (gNeg gI) (gNeg gI))
        (mMul (mSub U (dagger U)) (mSub U (dagger U))))
      (mScale (gNeg gOne)
        (mMul (mSub U (dagger U)) (mSub U (dagger U)))) :=
    qb2l_mScale_congr it6_negI_mul_negI (qb2l_mEq_refl _)
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2
      (qb2l_mEq_trans h3
        (it6_scale_negOne (mMul (mSub U (dagger U)) (mSub U (dagger U))))))

/-- For any `U` whose two unitarity defects coincide, the cleared cosine and
sine squares sum to four times the left defect. -/
theorem it6_sq_sum_of_U (U : GMat 8)
    (hmaster : mEq (mMul (dagger U) U) (mMul U (dagger U))) :
    mEq (mAdd (mMul (twoCosE U) (twoCosE U))
          (mMul (twoSinE U) (twoSinE U)))
      (mScale (gOfRat (qOfInt 4)) (mMul U (dagger U))) := by
  have h1 : mEq (mAdd (mMul (twoCosE U) (twoCosE U))
        (mMul (twoSinE U) (twoSinE U)))
      (mAdd (mMul (mAdd U (dagger U)) (mAdd U (dagger U)))
        (mNeg (mMul (mSub U (dagger U)) (mSub U (dagger U))))) :=
    qb2l_mAdd_congr (it6_twoCosE_sq U) (it6_twoSinE_sq U)
  have h2 : mEq (mAdd (mMul (twoCosE U) (twoCosE U))
        (mMul (twoSinE U) (twoSinE U)))
      (mScale (gOfRat (qOfInt 2))
        (mAdd (mMul U (dagger U)) (mMul (dagger U) U))) :=
    qb2l_mEq_trans h1 (it6_sq_sum_diff U (dagger U))
  have h3 : mEq (mAdd (mMul U (dagger U)) (mMul (dagger U) U))
      (mAdd (mMul U (dagger U)) (mMul U (dagger U))) :=
    qb2l_mAdd_congr (qb2l_mEq_refl _) hmaster
  have h4 : mEq (mScale (gOfRat (qOfInt 2))
        (mAdd (mMul U (dagger U)) (mMul (dagger U) U)))
      (mScale (gOfRat (qOfInt 2))
        (mAdd (mMul U (dagger U)) (mMul U (dagger U)))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) h3
  have h5 : mEq (mAdd (mMul U (dagger U)) (mMul U (dagger U)))
      (mScale (gOfRat (qOfInt 2)) (mMul U (dagger U))) :=
    it6_add_self_scale (mMul U (dagger U))
  have h6 : mEq (mScale (gOfRat (qOfInt 2))
        (mAdd (mMul U (dagger U)) (mMul U (dagger U))))
      (mScale (gOfRat (qOfInt 2))
        (mScale (gOfRat (qOfInt 2)) (mMul U (dagger U)))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) h5
  have h7 : mEq (mScale (gOfRat (qOfInt 2))
        (mScale (gOfRat (qOfInt 2)) (mMul U (dagger U))))
      (mScale (gMul (gOfRat (qOfInt 2)) (gOfRat (qOfInt 2)))
        (mMul U (dagger U))) :=
    qb2l_mEq_symm (qb2l_mScale_assoc (gOfRat (qOfInt 2)) (gOfRat (qOfInt 2))
      (mMul U (dagger U)))
  have hsc : gEq (gMul (gOfRat (qOfInt 2)) (gOfRat (qOfInt 2)))
      (gOfRat (qOfInt 4)) :=
    bt3_gEq_trans (qb2_gMul_gOfRat (qOfInt 2) (qOfInt 2))
      (qb2_gOfRat_congr it6_qMul_two_two)
  have h8 : mEq (mScale (gMul (gOfRat (qOfInt 2)) (gOfRat (qOfInt 2)))
        (mMul U (dagger U)))
      (mScale (gOfRat (qOfInt 4)) (mMul U (dagger U))) :=
    qb2l_mScale_congr hsc (qb2l_mEq_refl _)
  exact qb2l_mEq_trans h2
    (qb2l_mEq_trans h4 (qb2l_mEq_trans h6 (qb2l_mEq_trans h7 h8)))

/-- Conjunct 2, second part: the cleared cosine and sine squares sum to
four times the front's left unitarity defect. -/
theorem it6_front_sq_sum (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
          (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
                (twoSinE (frontU X ck sk Cu Su Cd Sd))))
      (mScale (gOfRat (qOfInt 4))
        (mMul (frontU X ck sk Cu Su Cd Sd)
              (dagger (frontU X ck sk Cu Su Cd Sd)))) :=
  it6_sq_sum_of_U (frontU X ck sk Cu Su Cd Sd)
    (qb2l_mEq_symm (it6_front_UUdag_eq X ck sk Cu Su Cd Sd hX))

/-- Matrix subtraction as addition of the negation. -/
theorem it6_mSub_eq (A B : GMat 8) : mEq (mSub A B) (mAdd A (mNeg B)) :=
  fun _ _ => bt3_gEq_refl _

/-- A commutator of two commuting matrices vanishes. -/
theorem it6_cmm8_of_eq {X Y : GMat 8} (h : mEq (mMul X Y) (mMul Y X)) :
    mEq (IT5.cmm8 X Y) (mZero 8) := by
  have h0 : mEq (IT5.cmm8 X Y) (mSub (mMul X Y) (mMul Y X)) := by
    unfold IT5.cmm8; exact qb2l_mEq_refl _
  have h1 : mEq (mSub (mMul X Y) (mMul Y X))
      (mAdd (mMul X Y) (mNeg (mMul Y X))) :=
    it6_mSub_eq _ _
  have h2 : mEq (mNeg (mMul Y X)) (mNeg (mMul X Y)) :=
    qb2l_mEq_symm (qb2l_mNeg_congr h)
  have h3 : mEq (mAdd (mMul X Y) (mNeg (mMul Y X)))
      (mAdd (mMul X Y) (mNeg (mMul X Y))) :=
    qb2l_mAdd_congr (qb2l_mEq_refl _) h2
  exact qb2l_mEq_trans h0
    (qb2l_mEq_trans h1 (qb2l_mEq_trans h3 (it6_add_neg_self (mMul X Y))))

/-- `−0 = 0`. -/
theorem it6_mNeg_zero : mEq (mNeg (mZero 8)) (mZero 8) :=
  fun _ _ => bt3_gNeg_zero

/-- The commutator respects matrix equality in both slots. -/
theorem it6_cmm8_congr {X X' Y Y' : GMat 8} (hX : mEq X X') (hY : mEq Y Y') :
    mEq (IT5.cmm8 X Y) (IT5.cmm8 X' Y') := by
  have h1 : mEq (IT5.cmm8 X Y) (mSub (mMul X Y) (mMul Y X)) := by
    unfold IT5.cmm8; exact qb2l_mEq_refl _
  have h2 : mEq (mSub (mMul X Y) (mMul Y X))
      (mAdd (mMul X Y) (mNeg (mMul Y X))) := it6_mSub_eq _ _
  have h3 : mEq (mAdd (mMul X Y) (mNeg (mMul Y X)))
      (mAdd (mMul X' Y') (mNeg (mMul Y' X'))) :=
    qb2l_mAdd_congr (qb2l_mMul_congr hX hY)
      (qb2l_mNeg_congr (qb2l_mMul_congr hY hX))
  have h4 : mEq (mAdd (mMul X' Y') (mNeg (mMul Y' X')))
      (mSub (mMul X' Y') (mMul Y' X')) :=
    qb2l_mEq_symm (it6_mSub_eq _ _)
  have h5 : mEq (mSub (mMul X' Y') (mMul Y' X')) (IT5.cmm8 X' Y') := by
    unfold IT5.cmm8; exact qb2l_mEq_refl _
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2 (qb2l_mEq_trans h3 (qb2l_mEq_trans h4 h5)))

/-- For any `U` whose two unitarity defects coincide, the cleared energy
cosine and sine commute. -/
theorem it6_comm_of_U (U : GMat 8)
    (hmaster : mEq (mMul U (dagger U)) (mMul (dagger U) U)) :
    mEq (IT5.cmm8 (twoCosE U) (twoSinE U)) (mZero 8) := by
  have hz1 : mEq (IT5.cmm8 U (dagger U)) (mZero 8) := it6_cmm8_of_eq hmaster
  have hz2 : mEq (IT5.cmm8 (dagger U) U) (mZero 8) :=
    it6_cmm8_of_eq (qb2l_mEq_symm hmaster)
  have h1 : mEq (IT5.cmm8 (twoCosE U) (twoSinE U))
      (IT5.cmm8 (mAdd U (dagger U))
        (mScale (gNeg gI) (mSub U (dagger U)))) := by
    unfold twoCosE twoSinE; exact qb2l_mEq_refl _
  have h2 : mEq (IT5.cmm8 (mAdd U (dagger U))
        (mScale (gNeg gI) (mSub U (dagger U))))
      (mScale (gNeg gI)
        (IT5.cmm8 (mAdd U (dagger U)) (mSub U (dagger U)))) :=
    it6_comm_scale (mAdd U (dagger U)) (gNeg gI) (mSub U (dagger U))
  have h3 : mEq (IT5.cmm8 (mAdd U (dagger U)) (mSub U (dagger U)))
      (IT5.cmm8 (mAdd U (dagger U)) (mAdd U (mNeg (dagger U)))) :=
    it6_cmm8_congr (qb2l_mEq_refl _) (it6_mSub_eq U (dagger U))
  have h4 : mEq (IT5.cmm8 (mAdd U (dagger U)) (mAdd U (mNeg (dagger U))))
      (mAdd (IT5.cmm8 (mAdd U (dagger U)) U)
            (IT5.cmm8 (mAdd U (dagger U)) (mNeg (dagger U)))) :=
    it6_comm_add_r (mAdd U (dagger U)) U (mNeg (dagger U))
  have h5 : mEq (IT5.cmm8 (mAdd U (dagger U)) U)
      (mAdd (IT5.cmm8 U U) (IT5.cmm8 (dagger U) U)) :=
    it6_comm_add_l U (dagger U) U
  have h6 : mEq (IT5.cmm8 (mAdd U (dagger U)) (mNeg (dagger U)))
      (mAdd (IT5.cmm8 U (mNeg (dagger U)))
            (IT5.cmm8 (dagger U) (mNeg (dagger U)))) :=
    it6_comm_add_l U (dagger U) (mNeg (dagger U))
  have t1 : mEq (IT5.cmm8 (mAdd U (dagger U)) U) (mZero 8) :=
    qb2l_mEq_trans h5
      (qb2l_mEq_trans (qb2l_mAdd_congr (it6_comm_self U) hz2)
        (qb2l_mAdd_zero_l (mZero 8)))
  have t2 : mEq (IT5.cmm8 U (mNeg (dagger U))) (mZero 8) :=
    qb2l_mEq_trans (it6_comm_neg U (dagger U))
      (qb2l_mEq_trans (qb2l_mNeg_congr hz1) it6_mNeg_zero)
  have t3 : mEq (IT5.cmm8 (dagger U) (mNeg (dagger U))) (mZero 8) :=
    qb2l_mEq_trans (it6_comm_neg (dagger U) (dagger U))
      (qb2l_mEq_trans (qb2l_mNeg_congr (it6_comm_self (dagger U)))
        it6_mNeg_zero)
  have hQ : mEq (IT5.cmm8 (mAdd U (dagger U)) (mNeg (dagger U))) (mZero 8) :=
    qb2l_mEq_trans h6
      (qb2l_mEq_trans (qb2l_mAdd_congr t2 t3)
        (qb2l_mAdd_zero_l (mZero 8)))
  have hPQ : mEq (mAdd (IT5.cmm8 (mAdd U (dagger U)) U)
        (IT5.cmm8 (mAdd U (dagger U)) (mNeg (dagger U)))) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mAdd_congr t1 hQ) (qb2l_mAdd_zero_l (mZero 8))
  have hbig : mEq (IT5.cmm8 (mAdd U (dagger U)) (mAdd U (mNeg (dagger U))))
      (mZero 8) :=
    qb2l_mEq_trans h4 hPQ
  have h3' : mEq (IT5.cmm8 (mAdd U (dagger U)) (mSub U (dagger U))) (mZero 8) :=
    qb2l_mEq_trans h3 hbig
  have h2' : mEq (mScale (gNeg gI)
        (IT5.cmm8 (mAdd U (dagger U)) (mSub U (dagger U))))
      (mScale (gNeg gI) (mZero 8)) :=
    qb2l_mScale_congr (bt3_gEq_refl _) h3'
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans h2
      (qb2l_mEq_trans h2' (it6_scale_zero (gNeg gI))))

/-- Conjunct 2, first part: the cleared energy cosine and sine commute. -/
theorem it6_front_comm (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (IT5.cmm8 (twoCosE (frontU X ck sk Cu Su Cd Sd))
          (twoSinE (frontU X ck sk Cu Su Cd Sd))) (mZero 8) :=
  it6_comm_of_U (frontU X ck sk Cu Su Cd Sd)
    (it6_front_UUdag_eq X ck sk Cu Su Cd Sd hX)

/-- `qAdd` respects rational-share equality. -/
theorem it6_qAdd_congr {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') :=
  ratRing.congrAdd h1 h2

/-- `qMul` respects rational-share equality. -/
theorem it6_qMul_congr {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qMul a b) (qMul a' b') :=
  ratRing.congrMul h1 h2

/-- The circle share identity in additive form: on `ck²+sk² = 1` and
`X²+Y² = 1`, one equals `Y² + X²sk² + ck²X²`. -/
theorem it6_circle_coeff_add (ck sk X Y : RatV3)
    (hcirc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne)
    (hXY : qEq (qAdd (qMul X X) (qMul Y Y)) qOne) :
    qEq qOne (qAdd (qMul Y Y)
      (qAdd (qMul (qMul X X) (qMul sk sk)) (qMul (qMul ck ck) (qMul X X)))) := by
  have hT : qEq (qAdd (qMul (qMul X X) (qMul sk sk))
        (qMul (qMul ck ck) (qMul X X)))
      (qMul X X) := by
    have c1 : qEq (qMul (qMul ck ck) (qMul X X))
        (qMul (qMul X X) (qMul ck ck)) :=
      qMul_comm (qMul ck ck) (qMul X X)
    have t1 : qEq (qAdd (qMul (qMul X X) (qMul sk sk))
          (qMul (qMul ck ck) (qMul X X)))
        (qAdd (qMul (qMul X X) (qMul sk sk))
              (qMul (qMul X X) (qMul ck ck))) :=
      it6_qAdd_congr (qEq_refl _) c1
    have t2 : qEq (qAdd (qMul (qMul X X) (qMul sk sk))
          (qMul (qMul X X) (qMul ck ck)))
        (qMul (qMul X X) (qAdd (qMul sk sk) (qMul ck ck))) :=
      qEq_symm (qMul_distrib (qMul X X) (qMul sk sk) (qMul ck ck))
    have t3 : qEq (qMul (qMul X X) (qAdd (qMul sk sk) (qMul ck ck)))
        (qMul (qMul X X) (qAdd (qMul ck ck) (qMul sk sk))) :=
      it6_qMul_congr (qEq_refl _) (qAdd_comm (qMul sk sk) (qMul ck ck))
    have t4 : qEq (qMul (qMul X X) (qAdd (qMul ck ck) (qMul sk sk)))
        (qMul (qMul X X) qOne) :=
      it6_qMul_congr (qEq_refl _) hcirc
    have t5 : qEq (qMul (qMul X X) qOne) (qMul X X) :=
      qMul_one (qMul X X)
    exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 t5)))
  have h2 : qEq (qAdd (qMul Y Y)
        (qAdd (qMul (qMul X X) (qMul sk sk)) (qMul (qMul ck ck) (qMul X X))))
      (qAdd (qMul Y Y) (qMul X X)) :=
    it6_qAdd_congr (qEq_refl _) hT
  have h3 : qEq (qAdd (qMul Y Y) (qMul X X)) qOne :=
    qEq_trans (qAdd_comm (qMul Y Y) (qMul X X)) hXY
  exact qEq_symm (qEq_trans h2 h3)

/-- The two isospin projectors sum to the identity. -/
theorem it6_PUp_add_PDn : mEq (mAdd IT5.PUp IT5.PDn) IT5.I8m := by
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.I8m; try unfold IT5.E00
  try unfold IT5.E11; try unfold IT5.i2; try unfold IT5.p1m; try unfold AT1.kron42
  try unfold kron; try unfold ki4; try unfold kj4; try unfold mAdd; try unfold mOne
  try unfold mZero; try unfold mEq; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero
  decide

/-- The cleared energy cosine is the scaled mass part. -/
theorem it6_twoCosE_scale (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (twoCosE (frontU X ck sk Cu Su Cd Sd))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)) :=
  qb2l_mEq_trans (it6_front_twoCosE X ck sk Cu Su Cd Sd hX)
    (it6_energyCosT_scale ck Cu Cd)

/-- `(2 ck)·(2 ck) = 4·(ck·ck)` on the rational share. -/
theorem it6_qMul_2ck_2ck (ck : RatV3) :
    qEq (qMul (qMul (qOfInt 2) ck) (qMul (qOfInt 2) ck))
      (qMul (qOfInt 4) (qMul ck ck)) :=
  qRing_eq (fun _ => ck)
    (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
      (RExpr.mul (RExpr.const 2) (RExpr.var 0)))
    (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl


/-- Circle share coefficient collapse: on `c²+s² = 1` and `C²+S² = 1`,
`(4c²)·C² + 4·(S² + C²·s²) = 4`. -/
theorem it6_coeff_circle (c s C S : RatV3)
    (hc : qEq (qAdd (qMul c c) (qMul s s)) qOne)
    (hCS : qEq (qAdd (qMul C C) (qMul S S)) qOne) :
    qEq (qAdd (qMul (qMul (qOfInt 4) (qMul c c)) (qMul C C))
          (qMul (qOfInt 4) (qAdd (qMul S S) (qMul (qMul C C) (qMul s s)))))
        (qOfInt 4) := by
  have hstep1 : qEq
      (qAdd (qMul (qMul (qOfInt 4) (qMul c c)) (qMul C C))
            (qMul (qOfInt 4) (qAdd (qMul S S) (qMul (qMul C C) (qMul s s)))))
      (qAdd (qMul (qOfInt 4) (qMul (qMul c c) (qMul C C)))
            (qMul (qOfInt 4) (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))) :=
    it6_qAdd_congr (qMul_assoc (qOfInt 4) (qMul c c) (qMul C C)) (qEq_refl _)
  have hstep2 : qEq
      (qAdd (qMul (qOfInt 4) (qMul (qMul c c) (qMul C C)))
            (qMul (qOfInt 4) (qAdd (qMul S S) (qMul (qMul C C) (qMul s s)))))
      (qMul (qOfInt 4)
            (qAdd (qMul (qMul c c) (qMul C C))
                  (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))) :=
    qEq_symm (qMul_distrib (qOfInt 4) (qMul (qMul c c) (qMul C C))
      (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))
  have hrearr : qEq
      (qAdd (qMul (qMul c c) (qMul C C))
            (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))
      (qAdd (qMul S S)
            (qAdd (qMul (qMul c c) (qMul C C)) (qMul (qMul C C) (qMul s s)))) := by
    have e1 : qEq
        (qAdd (qMul (qMul c c) (qMul C C))
              (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))
        (qAdd (qAdd (qMul (qMul c c) (qMul C C)) (qMul S S))
              (qMul (qMul C C) (qMul s s))) :=
      qEq_symm (qAdd_assoc (qMul (qMul c c) (qMul C C)) (qMul S S)
        (qMul (qMul C C) (qMul s s)))
    have e2 : qEq
        (qAdd (qAdd (qMul (qMul c c) (qMul C C)) (qMul S S))
              (qMul (qMul C C) (qMul s s)))
        (qAdd (qAdd (qMul S S) (qMul (qMul c c) (qMul C C)))
              (qMul (qMul C C) (qMul s s))) :=
      it6_qAdd_congr (qAdd_comm (qMul (qMul c c) (qMul C C)) (qMul S S))
        (qEq_refl _)
    have e3 : qEq
        (qAdd (qAdd (qMul S S) (qMul (qMul c c) (qMul C C)))
              (qMul (qMul C C) (qMul s s)))
        (qAdd (qMul S S)
              (qAdd (qMul (qMul c c) (qMul C C)) (qMul (qMul C C) (qMul s s)))) :=
      qAdd_assoc (qMul S S) (qMul (qMul c c) (qMul C C))
        (qMul (qMul C C) (qMul s s))
    exact qEq_trans e1 (qEq_trans e2 e3)
  have hXZ : qEq
      (qAdd (qMul (qMul c c) (qMul C C)) (qMul (qMul C C) (qMul s s)))
      (qMul C C) := by
    have f1 : qEq
        (qAdd (qMul (qMul c c) (qMul C C)) (qMul (qMul C C) (qMul s s)))
        (qAdd (qMul (qMul C C) (qMul c c)) (qMul (qMul C C) (qMul s s))) :=
      it6_qAdd_congr (qMul_comm (qMul c c) (qMul C C)) (qEq_refl _)
    have f2 : qEq
        (qAdd (qMul (qMul C C) (qMul c c)) (qMul (qMul C C) (qMul s s)))
        (qMul (qMul C C) (qAdd (qMul c c) (qMul s s))) :=
      qEq_symm (qMul_distrib (qMul C C) (qMul c c) (qMul s s))
    have f3 : qEq
        (qMul (qMul C C) (qAdd (qMul c c) (qMul s s)))
        (qMul (qMul C C) qOne) :=
      it6_qMul_congr (qEq_refl _) hc
    have f4 : qEq (qMul (qMul C C) qOne) (qMul C C) :=
      qMul_one (qMul C C)
    exact qEq_trans f1 (qEq_trans f2 (qEq_trans f3 f4))
  have hinner : qEq
      (qAdd (qMul (qMul c c) (qMul C C))
            (qAdd (qMul S S) (qMul (qMul C C) (qMul s s))))
      qOne :=
    qEq_trans hrearr
      (qEq_trans (it6_qAdd_congr (qEq_refl _) hXZ)
        (qEq_trans (qAdd_comm (qMul S S) (qMul C C)) hCS))
  have hstep3 : qEq
      (qMul (qOfInt 4)
            (qAdd (qMul (qMul c c) (qMul C C))
                  (qAdd (qMul S S) (qMul (qMul C C) (qMul s s)))))
      (qMul (qOfInt 4) qOne) :=
    it6_qMul_congr (qEq_refl _) hinner
  have hstep4 : qEq (qMul (qOfInt 4) qOne) (qOfInt 4) :=
    qMul_one (qOfInt 4)
  exact qEq_trans hstep1 (qEq_trans hstep2 (qEq_trans hstep3 hstep4))

/-- Left cancellation of matrix addition. -/
theorem it6_add_left_cancel {A B C : GMat 8} (h : mEq (mAdd A B) (mAdd A C)) :
    mEq B C := by
  have h1 : mEq (mAdd (mNeg A) (mAdd A B)) (mAdd (mNeg A) (mAdd A C)) :=
    qb2l_mAdd_congr (qb2l_mEq_refl _) h
  have h2 : mEq (mAdd (mNeg A) (mAdd A B)) B := by
    have g1 : mEq (mAdd (mNeg A) (mAdd A B)) (mAdd (mAdd (mNeg A) A) B) :=
      qb2l_mEq_symm (qb2l_mAdd_assoc (mNeg A) A B)
    have g2 : mEq (mAdd (mAdd (mNeg A) A) B) (mAdd (mZero 8) B) :=
      qb2l_mAdd_congr (it6_neg_add_self A) (qb2l_mEq_refl _)
    have g3 : mEq (mAdd (mZero 8) B) B := qb2l_mAdd_zero_l B
    exact qb2l_mEq_trans g1 (qb2l_mEq_trans g2 g3)
  have h3 : mEq (mAdd (mNeg A) (mAdd A C)) C := by
    have g1 : mEq (mAdd (mNeg A) (mAdd A C)) (mAdd (mAdd (mNeg A) A) C) :=
      qb2l_mEq_symm (qb2l_mAdd_assoc (mNeg A) A C)
    have g2 : mEq (mAdd (mAdd (mNeg A) A) C) (mAdd (mZero 8) C) :=
      qb2l_mAdd_congr (it6_neg_add_self A) (qb2l_mEq_refl _)
    have g3 : mEq (mAdd (mZero 8) C) C := qb2l_mAdd_zero_l C
    exact qb2l_mEq_trans g1 (qb2l_mEq_trans g2 g3)
  exact qb2l_mEq_trans (qb2l_mEq_symm h2) (qb2l_mEq_trans h1 h3)

/-- From `P + Q = T` derive `T − P = Q`. -/
theorem it6_sub_of_add {P Q T : GMat 8} (h : mEq (mAdd P Q) T) :
    mEq (mSub T P) Q := by
  have h1 : mEq (mSub T P) (mAdd T (mNeg P)) := it6_mSub_eq T P
  have h2 : mEq T (mAdd P Q) := qb2l_mEq_symm h
  have h3 : mEq (mAdd T (mNeg P)) (mAdd (mAdd P Q) (mNeg P)) :=
    qb2l_mAdd_congr h2 (qb2l_mEq_refl _)
  have h4 : mEq (mAdd (mAdd P Q) (mNeg P)) Q := by
    have r1 : mEq (mAdd (mAdd P Q) (mNeg P)) (mAdd (mAdd Q P) (mNeg P)) :=
      qb2l_mAdd_congr (qb2l_mAdd_comm P Q) (qb2l_mEq_refl _)
    have r2 : mEq (mAdd (mAdd Q P) (mNeg P)) (mAdd Q (mAdd P (mNeg P))) :=
      qb2l_mAdd_assoc Q P (mNeg P)
    have r3 : mEq (mAdd Q (mAdd P (mNeg P))) (mAdd Q (mZero 8)) :=
      qb2l_mAdd_congr (qb2l_mEq_refl _) (it6_add_neg_self P)
    have r4 : mEq (mAdd Q (mZero 8)) Q := qb2l_mAdd_zero_r Q
    exact qb2l_mEq_trans r1 (qb2l_mEq_trans r2 (qb2l_mEq_trans r3 r4))
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans h3 h4)

/-- The squared cleared energy cosine in block form:
`twoCosE² = (4 ck² Cu²) PUp + (4 ck² Cd²) PDn`. -/
theorem it6_twoCosE_sq_block (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X) :
    mEq (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
      (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
            (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)) := by
  have htc : mEq (twoCosE (frontU X ck sk Cu Su Cd Sd))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)) :=
    it6_twoCosE_scale X ck sk Cu Su Cd Sd hX
  have hsq : mEq (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
      (mMul (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd))
            (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd))) :=
    qb2l_mMul_congr htc htc
  have hpull : mEq (mMul (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd))
            (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 Cu Cd)))
      (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat (qMul (qOfInt 2) ck)))
            (mMul (M8 Cu Cd) (M8 Cu Cd))) :=
    qb2l_mScale_mMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat (qMul (qOfInt 2) ck))
      (M8 Cu Cd) (M8 Cu Cd)
  have hsc : gEq (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat (qMul (qOfInt 2) ck)))
      (gOfRat (qMul (qOfInt 4) (qMul ck ck))) :=
    bt3_gEq_trans (qb2_gMul_gOfRat (qMul (qOfInt 2) ck) (qMul (qOfInt 2) ck))
      (qb2_gOfRat_congr (it6_qMul_2ck_2ck ck))
  have hsc2 : mEq (mScale (gMul (gOfRat (qMul (qOfInt 2) ck)) (gOfRat (qMul (qOfInt 2) ck)))
            (mMul (M8 Cu Cd) (M8 Cu Cd)))
      (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mMul (M8 Cu Cd) (M8 Cu Cd))) :=
    qb2l_mScale_congr hsc (qb2l_mEq_refl _)
  have hM2 : mEq (mMul (M8 Cu Cd) (M8 Cu Cd))
      (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
            (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)) :=
    it6_M8_sq Cu Cd
  have hM2s : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mMul (M8 Cu Cd) (M8 Cu Cd)))
      (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck)))
        (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
              (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))) :=
    qb2l_mScale_congr (bt3_gEq_refl _) hM2
  have hdist : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck)))
        (mAdd (mScale (gOfRat (qMul Cu Cu)) IT5.PUp)
              (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)))
      (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cu Cu)) IT5.PUp))
            (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))) :=
    qb2l_mScale_add (gOfRat (qMul (qOfInt 4) (qMul ck ck)))
      (mScale (gOfRat (qMul Cu Cu)) IT5.PUp) (mScale (gOfRat (qMul Cd Cd)) IT5.PDn)
  have ha1 : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cu Cu)) IT5.PUp))
      (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp) := by
    have a1 : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cu Cu)) IT5.PUp))
        (mScale (gMul (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cu Cu))) IT5.PUp) :=
      qb2l_mEq_symm (qb2l_mScale_assoc (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cu Cu)) IT5.PUp)
    have a2 : gEq (gMul (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cu Cu)))
        (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) :=
      qb2_gMul_gOfRat (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu)
    exact qb2l_mEq_trans a1 (qb2l_mScale_congr a2 (qb2l_mEq_refl _))
  have ha2 : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
      (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn) := by
    have a1 : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (mScale (gOfRat (qMul Cd Cd)) IT5.PDn))
        (mScale (gMul (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cd Cd))) IT5.PDn) :=
      qb2l_mEq_symm (qb2l_mScale_assoc (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cd Cd)) IT5.PDn)
    have a2 : gEq (gMul (gOfRat (qMul (qOfInt 4) (qMul ck ck))) (gOfRat (qMul Cd Cd)))
        (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) :=
      qb2_gMul_gOfRat (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd)
    exact qb2l_mEq_trans a1 (qb2l_mScale_congr a2 (qb2l_mEq_refl _))
  exact qb2l_mEq_trans hsq
    (qb2l_mEq_trans hpull
      (qb2l_mEq_trans hsc2
        (qb2l_mEq_trans hM2s
          (qb2l_mEq_trans hdist (qb2l_mAdd_congr ha1 ha2)))))

/-- The core dispersion identity in addition form:
`twoCosE² + dispTarget = 4 I₈` on the three circles. -/
theorem it6_core_add (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X)
    (hc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
          (dispTarget Su Cu sk Cd Sd))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) := by
  have coeffP : qEq (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))
        (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk)))))
      (qOfInt 4) :=
    it6_coeff_circle ck sk Cu Su hc hu
  have coeffD : qEq (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))
        (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk)))))
      (qOfInt 4) :=
    it6_coeff_circle ck sk Cd Sd hc hd
  have hTC : mEq (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
      (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
            (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)) :=
    it6_twoCosE_sq_block X ck sk Cu Su Cd Sd hX
  have hDT : mEq (dispTarget Su Cu sk Cd Sd)
      (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn)) := by
    unfold dispTarget; exact qb2l_mEq_refl _
  have hsum : mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
          (dispTarget Su Cu sk Cd Sd))
      (mAdd (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
                  (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn))
            (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn))) :=
    qb2l_mAdd_congr hTC hDT
  have hswap : mEq (mAdd (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
                  (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn))
            (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn)))
      (mAdd (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp))
            (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn))) :=
    @it6_swap_mid (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
      (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)
      (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp)
      (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn)
  have hPU : mEq (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
        (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp))
      (mScale (gOfRat (qOfInt 4)) IT5.PUp) := by
    have p1 : mEq (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
          (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp))
        (mScale (gAdd (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu)))
                      (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))))
          IT5.PUp) :=
      qb2l_mScale_add_coeff (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu)))
        (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp
    have p2 : gEq (gAdd (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu)))
          (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))))
        (gOfRat (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))
          (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk)))))) :=
      qb2l_gOfRat_add (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))
        (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))
    have p3 : gEq (gOfRat (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))
          (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))))
        (gOfRat (qOfInt 4)) :=
      qb2_gOfRat_congr coeffP
    exact qb2l_mEq_trans p1 (qb2l_mEq_trans (qb2l_mScale_congr p2 (qb2l_mEq_refl _))
      (qb2l_mScale_congr p3 (qb2l_mEq_refl _)))
  have hPD : mEq (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)
        (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn))
      (mScale (gOfRat (qOfInt 4)) IT5.PDn) := by
    have p1 : mEq (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)
          (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn))
        (mScale (gAdd (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd)))
                      (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))))
          IT5.PDn) :=
      qb2l_mScale_add_coeff (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd)))
        (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn
    have p2 : gEq (gAdd (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd)))
          (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))))
        (gOfRat (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))
          (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk)))))) :=
      qb2l_gOfRat_add (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))
        (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))
    have p3 : gEq (gOfRat (qAdd (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))
          (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))))
        (gOfRat (qOfInt 4)) :=
      qb2_gOfRat_congr coeffD
    exact qb2l_mEq_trans p1 (qb2l_mEq_trans (qb2l_mScale_congr p2 (qb2l_mEq_refl _))
      (qb2l_mScale_congr p3 (qb2l_mEq_refl _)))
  have hcomb : mEq (mAdd (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cu Cu))) IT5.PUp)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp))
            (mAdd (mScale (gOfRat (qMul (qMul (qOfInt 4) (qMul ck ck)) (qMul Cd Cd))) IT5.PDn)
                  (mScale (gOfRat (qMul (qOfInt 4) (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn)))
      (mAdd (mScale (gOfRat (qOfInt 4)) IT5.PUp) (mScale (gOfRat (qOfInt 4)) IT5.PDn)) :=
    qb2l_mAdd_congr hPU hPD
  have hfold : mEq (mAdd (mScale (gOfRat (qOfInt 4)) IT5.PUp) (mScale (gOfRat (qOfInt 4)) IT5.PDn))
      (mScale (gOfRat (qOfInt 4)) (mAdd IT5.PUp IT5.PDn)) :=
    qb2l_mEq_symm (qb2l_mScale_add (gOfRat (qOfInt 4)) IT5.PUp IT5.PDn)
  have hI8 : mEq (mScale (gOfRat (qOfInt 4)) (mAdd IT5.PUp IT5.PDn))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) :=
    qb2l_mScale_congr (bt3_gEq_refl _) it6_PUp_add_PDn
  exact qb2l_mEq_trans hsum
    (qb2l_mEq_trans hswap
      (qb2l_mEq_trans hcomb
        (qb2l_mEq_trans hfold hI8)))

/-- On the three circles the cleared squares sum to four times the identity. -/
theorem it6_front_sq_sum_I8 (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X)
    (hc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
          (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
                (twoSinE (frontU X ck sk Cu Su Cd Sd))))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) := by
  have h1 : mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
            (twoCosE (frontU X ck sk Cu Su Cd Sd)))
          (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
                (twoSinE (frontU X ck sk Cu Su Cd Sd))))
      (mScale (gOfRat (qOfInt 4))
        (mMul (frontU X ck sk Cu Su Cd Sd) (dagger (frontU X ck sk Cu Su Cd Sd)))) :=
    it6_front_sq_sum X ck sk Cu Su Cd Sd hX
  obtain ⟨hUU, _⟩ := it6_frontU_unitary X ck sk Cu Su Cd Sd hX hc hu hd
  have h3 : mEq (mScale (gOfRat (qOfInt 4))
        (mMul (frontU X ck sk Cu Su Cd Sd) (dagger (frontU X ck sk Cu Su Cd Sd))))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) :=
    qb2l_mScale_congr (bt3_gEq_refl _) hUU
  exact qb2l_mEq_trans h1 h3

/-- Conjunct 3 of the exact front dispersion: the cleared sine squares onto
the dispersion target and four times the identity minus the cleared cosine
squares equals the same target. -/
theorem it6_front_conj3 (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3)
    (hX : frontHyp X)
    (hc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
              (twoSinE (frontU X ck sk Cu Su Cd Sd)))
         (dispTarget Su Cu sk Cd Sd) ∧
    mEq (mSub (mScale (gOfRat (qOfInt 4)) IT5.I8m)
            (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
                  (twoCosE (frontU X ck sk Cu Su Cd Sd))))
         (dispTarget Su Cu sk Cd Sd) := by
  have hpart1 : mEq (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
            (twoSinE (frontU X ck sk Cu Su Cd Sd)))
        (dispTarget Su Cu sk Cd Sd) := by
    have hA : mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
              (twoCosE (frontU X ck sk Cu Su Cd Sd)))
            (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
                  (twoSinE (frontU X ck sk Cu Su Cd Sd))))
        (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
              (twoCosE (frontU X ck sk Cu Su Cd Sd)))
            (dispTarget Su Cu sk Cd Sd)) :=
      qb2l_mEq_trans (it6_front_sq_sum_I8 X ck sk Cu Su Cd Sd hX hc hu hd)
        (qb2l_mEq_symm (it6_core_add X ck sk Cu Su Cd Sd hX hc hu hd))
    exact it6_add_left_cancel hA
  have hpart2 : mEq (mSub (mScale (gOfRat (qOfInt 4)) IT5.I8m)
            (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
                  (twoCosE (frontU X ck sk Cu Su Cd Sd))))
        (dispTarget Su Cu sk Cd Sd) :=
    it6_sub_of_add (it6_core_add X ck sk Cu Su Cd Sd hX hc hu hd)
  exact ⟨hpart1, hpart2⟩

/-- The coin circle at `Cu = 1, Su = 0`. -/
theorem it6_coin_one_zero :
    qEq (qAdd (qMul (qOfInt 1) (qOfInt 1)) (qMul qZero qZero)) qOne := by
  have h1 : qEq (qMul qZero qZero) qZero := qMul_zeroL qZero
  have h2 : qEq (qMul (qOfInt 1) (qOfInt 1)) qOne := qMul_one qOne
  have h3 : qEq (qAdd (qMul (qOfInt 1) (qOfInt 1)) (qMul qZero qZero))
      (qAdd qOne qZero) :=
    it6_qAdd_congr h2 h1
  have h4 : qEq (qAdd qOne qZero) qOne :=
    qEq_trans (qAdd_comm qOne qZero) (qAdd_zeroL qOne)
  exact qEq_trans h3 h4

/-- The coin circle at `Cu = 0, Su = 1`. -/
theorem it6_coin_zero_one :
    qEq (qAdd (qMul qZero qZero) (qMul (qOfInt 1) (qOfInt 1))) qOne := by
  have h : qEq (qAdd (qMul qZero qZero) (qMul (qOfInt 1) (qOfInt 1)))
      (qAdd (qMul (qOfInt 1) (qOfInt 1)) (qMul qZero qZero)) :=
    qAdd_comm (qMul qZero qZero) (qMul (qOfInt 1) (qOfInt 1))
  exact qEq_trans h it6_coin_one_zero

/-- The dispersion target at the photon point `Cu = Cd = 1, Su = Sd = 0`:
it collapses to `4 sk² I₈`. -/
theorem it6_dispTarget_photon (sk : RatV3) :
    mEq (dispTarget qZero (qOfInt 1) sk (qOfInt 1) qZero)
      (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.I8m) := by
  have hcoef : qEq (qAdd (qMul qZero qZero)
        (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk)))
      (qMul sk sk) := by
    have a1 : qEq (qMul qZero qZero) qZero := qMul_zeroL qZero
    have a2 : qEq (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk))
        (qMul qOne (qMul sk sk)) :=
      it6_qMul_congr (qMul_one qOne) (qEq_refl _)
    have a3 : qEq (qMul qOne (qMul sk sk)) (qMul sk sk) :=
      qEq_trans (qMul_comm qOne (qMul sk sk)) (qMul_one (qMul sk sk))
    have a4 : qEq (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk)) (qMul sk sk) :=
      qEq_trans a2 a3
    have a5 : qEq (qAdd (qMul qZero qZero)
          (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk)))
        (qAdd qZero (qMul sk sk)) :=
      it6_qAdd_congr a1 a4
    have a6 : qEq (qAdd qZero (qMul sk sk)) (qMul sk sk) :=
      qAdd_zeroL (qMul sk sk)
    exact qEq_trans a5 a6
  have h1 : mEq (dispTarget qZero (qOfInt 1) sk (qOfInt 1) qZero)
      (mAdd (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul qZero qZero)
                    (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk))))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul qZero qZero)
                    (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk))))) IT5.PDn)) := by
    unfold dispTarget; exact qb2l_mEq_refl _
  have h2 : mEq (mAdd (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul qZero qZero)
                    (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk))))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul qZero qZero)
                    (qMul (qMul (qOfInt 1) (qOfInt 1)) (qMul sk sk))))) IT5.PDn))
      (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.PDn)) :=
    qb2l_mAdd_congr (qb2l_mScale_congr (qb2_gOfRat_congr
        (it6_qMul_congr (qEq_refl _) hcoef)) (qb2l_mEq_refl _))
      (qb2l_mScale_congr (qb2_gOfRat_congr
        (it6_qMul_congr (qEq_refl _) hcoef)) (qb2l_mEq_refl _))
  have h3 : mEq (mAdd (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.PUp)
        (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.PDn))
      (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) (mAdd IT5.PUp IT5.PDn)) :=
    qb2l_mEq_symm (qb2l_mScale_add (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.PUp IT5.PDn)
  have h4 : mEq (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) (mAdd IT5.PUp IT5.PDn))
      (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.I8m) :=
    qb2l_mScale_congr (bt3_gEq_refl _) it6_PUp_add_PDn
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans h2 (qb2l_mEq_trans h3 h4))

/-- The dispersion target at the horizon point `Cu = Cd = 0, Su = Sd = 1`:
it collapses to `4 I₈`. -/
theorem it6_dispTarget_horizon (sk : RatV3) :
    mEq (dispTarget (qOfInt 1) qZero sk qZero (qOfInt 1))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) := by
  have hcoef : qEq (qAdd (qMul (qOfInt 1) (qOfInt 1))
        (qMul (qMul qZero qZero) (qMul sk sk)))
      (qOfInt 1) := by
    have a1 : qEq (qMul qZero qZero) qZero := qMul_zeroL qZero
    have a2 : qEq (qMul (qMul qZero qZero) (qMul sk sk))
        (qMul qZero (qMul sk sk)) :=
      it6_qMul_congr a1 (qEq_refl _)
    have a3 : qEq (qMul qZero (qMul sk sk)) qZero := qMul_zeroL (qMul sk sk)
    have a4 : qEq (qMul (qMul qZero qZero) (qMul sk sk)) qZero :=
      qEq_trans a2 a3
    have a5 : qEq (qMul (qOfInt 1) (qOfInt 1)) qOne := qMul_one qOne
    have a6 : qEq (qAdd (qMul (qOfInt 1) (qOfInt 1))
          (qMul (qMul qZero qZero) (qMul sk sk)))
        (qAdd qOne qZero) :=
      it6_qAdd_congr a5 a4
    have a7 : qEq (qAdd qOne qZero) qOne :=
      qEq_trans (qAdd_comm qOne qZero) (qAdd_zeroL qOne)
    exact qEq_trans a6 a7
  have h1 : mEq (dispTarget (qOfInt 1) qZero sk qZero (qOfInt 1))
      (mAdd (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul (qOfInt 1) (qOfInt 1))
                    (qMul (qMul qZero qZero) (qMul sk sk))))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul (qOfInt 1) (qOfInt 1))
                    (qMul (qMul qZero qZero) (qMul sk sk))))) IT5.PDn)) := by
    unfold dispTarget; exact qb2l_mEq_refl _
  have h2 : mEq (mAdd (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul (qOfInt 1) (qOfInt 1))
                    (qMul (qMul qZero qZero) (qMul sk sk))))) IT5.PUp)
            (mScale (gOfRat (qMul (qOfInt 4)
              (qAdd (qMul (qOfInt 1) (qOfInt 1))
                    (qMul (qMul qZero qZero) (qMul sk sk))))) IT5.PDn))
      (mAdd (mScale (gOfRat (qOfInt 4)) IT5.PUp)
            (mScale (gOfRat (qOfInt 4)) IT5.PDn)) :=
    qb2l_mAdd_congr (qb2l_mScale_congr (qb2_gOfRat_congr
        (qEq_trans (it6_qMul_congr (qEq_refl _) hcoef) (qMul_one (qOfInt 4)))) (qb2l_mEq_refl _))
      (qb2l_mScale_congr (qb2_gOfRat_congr
        (qEq_trans (it6_qMul_congr (qEq_refl _) hcoef) (qMul_one (qOfInt 4)))) (qb2l_mEq_refl _))
  have h3 : mEq (mAdd (mScale (gOfRat (qOfInt 4)) IT5.PUp)
        (mScale (gOfRat (qOfInt 4)) IT5.PDn))
      (mScale (gOfRat (qOfInt 4)) (mAdd IT5.PUp IT5.PDn)) :=
    qb2l_mEq_symm (qb2l_mScale_add (gOfRat (qOfInt 4)) IT5.PUp IT5.PDn)
  have h4 : mEq (mScale (gOfRat (qOfInt 4)) (mAdd IT5.PUp IT5.PDn))
      (mScale (gOfRat (qOfInt 4)) IT5.I8m) :=
    qb2l_mScale_congr (bt3_gEq_refl _) it6_PUp_add_PDn
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans h2 (qb2l_mEq_trans h3 h4))

/-- The mass part vanishes at the horizon constants `Cu = Cd = 0`. -/
theorem it6_M8_zero : mEq (M8 qZero qZero) (mZero 8) := by
  have h1 : mEq (M8 qZero qZero)
      (mAdd (mScale (gOfRat qZero) IT5.PUp) (mScale (gOfRat qZero) IT5.PDn)) := by
    unfold M8; exact qb2l_mEq_refl _
  have hg : gEq (gOfRat qZero) gZero := bt3_gEq_refl gZero
  have h3 : mEq (mScale (gOfRat qZero) IT5.PUp) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mScale_congr hg (qb2l_mEq_refl _)) (qb2l_mScale_gZero IT5.PUp)
  have h4 : mEq (mScale (gOfRat qZero) IT5.PDn) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mScale_congr hg (qb2l_mEq_refl _)) (qb2l_mScale_gZero IT5.PDn)
  have h5 : mEq (mAdd (mZero 8) (mZero 8)) (mZero 8) := qb2l_mAdd_zero_l (mZero 8)
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans (qb2l_mAdd_congr h3 h4) h5)

/-- The cleared energy cosine vanishes at the horizon front. -/
theorem it6_twoCosE_horizon (X : GMat 8) (ck sk : RatV3) (hX : frontHyp X) :
    mEq (twoCosE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1))) (mZero 8) := by
  have h1 : mEq (twoCosE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1)))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 qZero qZero)) :=
    it6_twoCosE_scale X ck sk qZero (qOfInt 1) qZero (qOfInt 1) hX
  have h2 : mEq (mScale (gOfRat (qMul (qOfInt 2) ck)) (M8 qZero qZero))
      (mScale (gOfRat (qMul (qOfInt 2) ck)) (mZero 8)) :=
    qb2l_mScale_congr (bt3_gEq_refl _) it6_M8_zero
  have h3 : mEq (mScale (gOfRat (qMul (qOfInt 2) ck)) (mZero 8)) (mZero 8) :=
    it6_scale_zero (gOfRat (qMul (qOfInt 2) ck))
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans h2 h3)

/-- Conjunct 4 (photon point): the cleared sine squares onto `4 sk² I₈`. -/
theorem it6_front_conj4 (X : GMat 8) (ck sk : RatV3)
    (hX : frontHyp X)
    (hc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne) :
    mEq (mMul (twoSinE (frontU X ck sk (qOfInt 1) qZero (qOfInt 1) qZero))
              (twoSinE (frontU X ck sk (qOfInt 1) qZero (qOfInt 1) qZero)))
         (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.I8m) := by
  have h3 := it6_front_conj3 X ck sk (qOfInt 1) qZero (qOfInt 1) qZero
    hX hc it6_coin_one_zero it6_coin_one_zero
  exact qb2l_mEq_trans h3.1 (it6_dispTarget_photon sk)

/-- Conjunct 5 (horizon point): the cleared cosine vanishes and the cleared
sine squares onto `4 I₈`. -/
theorem it6_front_conj5 (X : GMat 8) (ck sk : RatV3)
    (hX : frontHyp X)
    (hc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne) :
    mEq (twoCosE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1))) (mZero 8) ∧
    mEq (mMul (twoSinE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1)))
              (twoSinE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1))))
         (mScale (gOfRat (qOfInt 4)) IT5.I8m) := by
  have hc2 := it6_twoCosE_horizon X ck sk hX
  have h3 := it6_front_conj3 X ck sk qZero (qOfInt 1) qZero (qOfInt 1)
    hX hc it6_coin_zero_one it6_coin_zero_one
  exact ⟨hc2, qb2l_mEq_trans h3.1 (it6_dispTarget_horizon sk)⟩

/-- The exact front dispersion theorem. -/
theorem IT6_exact_front_dispersion : IT6_exact_front_dispersion_stmt := by
  unfold IT6_exact_front_dispersion_stmt
  have hbase : ∀ (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3), frontHyp X →
      mEq (twoCosE (frontU X ck sk Cu Su Cd Sd)) (energyCosT ck Cu Cd) :=
    fun X ck sk Cu Su Cd Sd hX => it6_front_twoCosE X ck sk Cu Su Cd Sd hX
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩
  · intro X ck sk Cu Su Cd Sd hX
    exact ⟨it6_front_comm X ck sk Cu Su Cd Sd hX,
           it6_front_sq_sum X ck sk Cu Su Cd Sd hX⟩
  · intro X ck sk Cu Su Cd Sd hX hc hu hd
    exact it6_front_conj3 X ck sk Cu Su Cd Sd hX hc hu hd
  · intro X ck sk hX hc
    exact it6_front_conj4 X ck sk hX hc
  · intro X ck sk hX hc
    exact it6_front_conj5 X ck sk hX hc

/-- The basic constant trace table over the eight-dimensional carrier. -/
theorem it6_trace_basic :
    gEq (mTr IT5.PUp) (gOfRat (qOfInt 4)) ∧
    gEq (mTr IT5.PDn) (gOfRat (qOfInt 4)) ∧
    gEq (mTr IT5.PLm) (gOfRat (qOfInt 4)) ∧
    gEq (mTr IT5.PRm) (gOfRat (qOfInt 4)) ∧
    gEq (mTr IT5.BUp) (gOfRat qZero) ∧
    gEq (mTr IT5.BDn) (gOfRat qZero) ∧
    gEq (mTr IT5.G5m) (gOfRat qZero) ∧
    gEq (mTr (IT5.Am 0)) (gOfRat qZero) ∧
    gEq (mTr (IT5.Am 1)) (gOfRat qZero) ∧
    gEq (mTr (IT5.Am 2)) (gOfRat qZero) := by
  try unfold mTr; try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.PLm
  try unfold IT5.PRm; try unfold IT5.BUp; try unfold IT5.BDn; try unfold IT5.G5m
  try unfold IT5.Am; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold gHalf; try unfold qHalf; try unfold mAdd; try unfold mSub; try unfold mScale
  try unfold mOne; try unfold mZero; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-- Traces of the chiral projectors against the isospin projectors and mass
insertions, and the chirality against the projectors. -/
theorem it6_trace_proj :
    gEq (mTr (mMul IT5.PLm IT5.PUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul IT5.PLm IT5.PDn)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul IT5.PRm IT5.PUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul IT5.PRm IT5.PDn)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul IT5.G5m IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.G5m IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.PLm IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.PLm IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.PRm IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.PRm IT5.BDn)) (gOfRat qZero) := by
  try unfold mTr; try unfold mMul; try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.G5m; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold gHalf; try unfold qHalf
  try unfold mAdd; try unfold mSub; try unfold mScale; try unfold mOne; try unfold mZero
  try unfold gEq; try unfold gMul; try unfold gAdd; try unfold gOne; try unfold gZero
  try unfold gNeg; try unfold gConj; try unfold gOfRat; try unfold qEq; try unfold qAdd
  try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide


/-- The triple spin word `A₃A₂A₁ = (Am 2 · Am 1) · Am 0`. -/
def it6_W1 : GMat 8 := mMul (mMul (IT5.Am 2) (IT5.Am 1)) (IT5.Am 0)

/-- The triple spin word `A₁A₂A₃ = (Am 0 · Am 1) · Am 2`. -/
def it6_W2 : GMat 8 := mMul (mMul (IT5.Am 0) (IT5.Am 1)) (IT5.Am 2)

/-- The exceptional chiral traces of the triple spin words against the upper
mass insertion.  Product order is left-associated. -/
theorem it6_trace_exceptional :
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.BUp)) (gNeg (gOfRat (qOfInt 2))) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W1) IT5.BUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.BUp) it6_W2)) (gNeg (gOfRat (qOfInt 2))) ∧
    gEq (mTr (mMul (mMul IT5.PRm IT5.BUp) it6_W2)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W2) IT5.BUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W2) IT5.BUp)) (gNeg (gOfRat (qOfInt 2))) := by
  try unfold mTr; try unfold mMul; try unfold it6_W1; try unfold it6_W2
  try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.G5m; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold gHalf; try unfold qHalf; try unfold mAdd; try unfold mSub; try unfold mScale
  try unfold mOne; try unfold mZero; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-! ## H. the chiral-front trace theorem helpers -/

/-- A scaled idempotent absorbs the idempotent on its right: `(k·P)·P = k·P`. -/
theorem it6_idem_proj_r (P : GMat 8) (k : GaussianRat)
    (h : mEq (mMul P P) P) :
    mEq (mMul (mScale k P) P) (mScale k P) :=
  qb2l_mEq_trans
    (qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mEq_symm (qb2l_mScale_one P)))
    (qb2l_mEq_trans
      (qb2l_mScale_mMul k gOne P P)
      (qb2l_mScale_congr (SetoidRing.mulOne gaussRing k) h))

/-- A scaled idempotent absorbs the idempotent on its left: `P·(k·P) = k·P`. -/
theorem it6_idem_proj_l (P : GMat 8) (k : GaussianRat)
    (h : mEq (mMul P P) P) :
    mEq (mMul P (mScale k P)) (mScale k P) :=
  qb2l_mEq_trans
    (qb2l_mMul_congr (qb2l_mEq_symm (qb2l_mScale_one P)) (qb2l_mEq_refl _))
    (qb2l_mEq_trans
      (qb2l_mScale_mMul gOne k P P)
      (qb2l_mScale_congr (SetoidRing.mulOneL gaussRing k) h))


/-! ## I. the five-group spin words and the collapsed trace tables -/

/-- The triple word `A₃A₁ = Am 2 · Am 0`. -/
def it6_W5 : GMat 8 := mMul (IT5.Am 2) (IT5.Am 0)

/-- The triple word `A₂A₁ = Am 1 · Am 0`. -/
def it6_W6 : GMat 8 := mMul (IT5.Am 1) (IT5.Am 0)

/-- The triple word `A₃A₂ = Am 2 · Am 1`. -/
def it6_W7 : GMat 8 := mMul (IT5.Am 2) (IT5.Am 1)

/-- The plain trace table: only the identity word survives, and it sees the
trace four of each isospin projector. -/
theorem it6_trace_words :
    gEq (mTr (mMul IT5.I8m IT5.PUp)) (gOfRat (qOfInt 4)) ∧
    gEq (mTr (mMul IT5.I8m IT5.PDn)) (gOfRat (qOfInt 4)) ∧
    gEq (mTr (mMul IT5.I8m IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul IT5.I8m IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 2) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 2) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 2) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 2) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 1) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 1) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 1) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 1) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 0) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 0) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 0) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (IT5.Am 0) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W7 IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W7 IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W7 IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W7 IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W5 IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W5 IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W5 IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W5 IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W6 IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W6 IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W6 IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W6 IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W1 IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W1 IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W1 IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul it6_W1 IT5.BDn)) (gOfRat qZero) := by
  try unfold mTr; try unfold mMul
  try unfold it6_W1; try unfold it6_W5; try unfold it6_W6; try unfold it6_W7
  try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.G5m; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold gHalf; try unfold qHalf; try unfold mAdd; try unfold mSub; try unfold mScale
  try unfold mOne; try unfold mZero; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-- The collapsed chiral trace table: against each isospin projector only the
identity word survives, and against each mass insertion only the triple word
`A₃A₂A₁` survives, with the handedness sign. -/
theorem it6_trace_chiral :
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.PUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.PDn)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W7) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W7) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W7) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W7) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W5) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W5) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W5) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W5) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W6) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W6) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W6) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W6) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.BUp)) (gNeg (gOfRat (qOfInt 2))) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.BDn)) (gNeg (gOfRat (qOfInt 2))) ∧
    gEq (mTr (mMul (mMul IT5.PRm IT5.I8m) IT5.PUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PRm IT5.I8m) IT5.PDn)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PRm IT5.I8m) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm IT5.I8m) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 2)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 2)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 2)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 2)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 1)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 1)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 1)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 1)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 0)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 0)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 0)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm (IT5.Am 0)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W7) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W7) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W7) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W7) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W5) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W5) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W5) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W5) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W6) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W6) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W6) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W6) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W1) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W1) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W1) IT5.BUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PRm it6_W1) IT5.BDn)) (gOfRat (qOfInt 2)) := by
  try unfold mTr; try unfold mMul
  try unfold it6_W1; try unfold it6_W5; try unfold it6_W6; try unfold it6_W7
  try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.G5m; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold gHalf; try unfold qHalf; try unfold mAdd; try unfold mSub; try unfold mScale
  try unfold mOne; try unfold mZero; try unfold gEq; try unfold gMul; try unfold gAdd
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-! ## J. the 3D split-step unitarity and the product expansion machinery -/
theorem it6_shift_unit (X : GMat 8) (ck sk : RatV3) (hX : frontHyp X)
    (hcirc : qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne) :
    mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk))) IT5.I8m := by
  obtain ⟨hXd, hX2, _, _, _, _⟩ := hX
  have h1 : mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk)))
      (shiftSq ck sk) := it6_shift8_sq X ck sk hXd hX2
  have hSsc : mEq (shiftSq ck sk) (mScale (gOfRat qOne) IT5.I8m) :=
    qb2l_mScale_congr (qb2_gOfRat_congr hcirc) (qb2l_mEq_refl _)
  have hSone : mEq (mScale (gOfRat qOne) IT5.I8m) IT5.I8m := by
    unfold IT5.I8m
    exact qb2l_mScale_one _
  exact qb2l_mEq_trans h1 (qb2l_mEq_trans hSsc hSone)

/-- A product of four unitary factors is unitary, written so that the
adjacent dagger pairs cancel on the way in. -/
theorem it6_prod4_unit (S1 S2 S3 Cc : GMat 8)
    (h1 : mEq (mMul S1 (dagger S1)) IT5.I8m)
    (h2 : mEq (mMul S2 (dagger S2)) IT5.I8m)
    (h3 : mEq (mMul S3 (dagger S3)) IT5.I8m)
    (hC : mEq (mMul Cc (dagger Cc)) IT5.I8m) :
    mEq (mMul (mMul (mMul (mMul S3 S2) S1) Cc)
          (dagger (mMul (mMul (mMul S3 S2) S1) Cc))) IT5.I8m := by
  have hI8l : ∀ W : GMat 8, mEq (mMul IT5.I8m W) W := fun W => it6_I8m_mul_l W
  -- the dagger unfolds
  have hdA : mEq (dagger (mMul (mMul S3 S2) S1))
      (mMul (dagger S1) (dagger (mMul S3 S2))) :=
    qb2l_dagger_mMul (mMul S3 S2) S1
  have hdB : mEq (dagger (mMul S3 S2)) (mMul (dagger S2) (dagger S3)) :=
    qb2l_dagger_mMul S3 S2
  have hdag : mEq (dagger (mMul (mMul (mMul S3 S2) S1) Cc))
      (mMul (dagger Cc) (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))) :=
    qb2l_mEq_trans (qb2l_dagger_mMul (mMul (mMul S3 S2) S1) Cc)
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mEq_trans hdA (qb2l_mMul_congr (qb2l_mEq_refl _) hdB)))
  have e1 : mEq (mMul (mMul (mMul (mMul S3 S2) S1) Cc)
        (dagger (mMul (mMul (mMul S3 S2) S1) Cc)))
      (mMul (mMul (mMul (mMul S3 S2) S1) Cc)
        (mMul (dagger Cc) (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) hdag
  have e2 : mEq (mMul (mMul (mMul (mMul S3 S2) S1) Cc)
        (mMul (dagger Cc) (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))))
      (mMul (mMul (mMul S3 S2) S1)
        (mMul (mMul Cc (dagger Cc)) (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))) :=
    qb2l_mEq_trans
      (qb2l_mMul_assoc (mMul (mMul S3 S2) S1) Cc
        (mMul (dagger Cc) (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))))
      (qb2l_mMul_congr (qb2l_mEq_refl _)
        (qb2l_mEq_symm (qb2l_mMul_assoc Cc (dagger Cc)
          (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))))
  have e3 : mEq (mMul (mMul (mMul S3 S2) S1)
        (mMul (mMul Cc (dagger Cc)) (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))))
      (mMul (mMul (mMul S3 S2) S1)
        (mMul IT5.I8m (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mMul_congr hC (qb2l_mEq_refl _))
  have e4 : mEq (mMul (mMul (mMul S3 S2) S1)
        (mMul IT5.I8m (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))))
      (mMul (mMul (mMul S3 S2) S1) (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (hI8l _)
  -- now the three shift pairs
  have f1 : mEq (mMul (mMul (mMul S3 S2) S1) (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))
      (mMul (mMul S3 S2) (mMul S1 (mMul (dagger S1) (mMul (dagger S2) (dagger S3))))) :=
    qb2l_mMul_assoc (mMul S3 S2) S1 (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))
  have f2 : mEq (mMul (mMul S3 S2) (mMul S1 (mMul (dagger S1) (mMul (dagger S2) (dagger S3)))))
      (mMul (mMul S3 S2) (mMul (mMul S1 (dagger S1)) (mMul (dagger S2) (dagger S3)))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _)
      (qb2l_mEq_symm (qb2l_mMul_assoc S1 (dagger S1) (mMul (dagger S2) (dagger S3))))
  have f3 : mEq (mMul (mMul S3 S2) (mMul (mMul S1 (dagger S1)) (mMul (dagger S2) (dagger S3))))
      (mMul (mMul S3 S2) (mMul IT5.I8m (mMul (dagger S2) (dagger S3)))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mMul_congr h1 (qb2l_mEq_refl _))
  have f4 : mEq (mMul (mMul S3 S2) (mMul IT5.I8m (mMul (dagger S2) (dagger S3))))
      (mMul (mMul S3 S2) (mMul (dagger S2) (dagger S3))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (hI8l _)
  have f5 : mEq (mMul (mMul S3 S2) (mMul (dagger S2) (dagger S3)))
      (mMul S3 (mMul S2 (mMul (dagger S2) (dagger S3)))) :=
    qb2l_mMul_assoc S3 S2 (mMul (dagger S2) (dagger S3))
  have f6 : mEq (mMul S3 (mMul S2 (mMul (dagger S2) (dagger S3))))
      (mMul S3 (mMul (mMul S2 (dagger S2)) (dagger S3))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _)
      (qb2l_mEq_symm (qb2l_mMul_assoc S2 (dagger S2) (dagger S3)))
  have f7 : mEq (mMul S3 (mMul (mMul S2 (dagger S2)) (dagger S3)))
      (mMul S3 (mMul IT5.I8m (dagger S3))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mMul_congr h2 (qb2l_mEq_refl _))
  have f8 : mEq (mMul S3 (mMul IT5.I8m (dagger S3))) (mMul S3 (dagger S3)) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) (hI8l _)
  exact qb2l_mEq_trans e1 (qb2l_mEq_trans e2 (qb2l_mEq_trans e3
    (qb2l_mEq_trans e4 (qb2l_mEq_trans f1 (qb2l_mEq_trans f2
      (qb2l_mEq_trans f3 (qb2l_mEq_trans f4 (qb2l_mEq_trans f5
        (qb2l_mEq_trans f6 (qb2l_mEq_trans f7 (qb2l_mEq_trans f8 h3)))))))))))


/-- The 3D split-step front is unitary on the five circles. -/
theorem it6_conj1 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3)
    (h1c : qEq (qAdd (qMul c1 c1) (qMul s1 s1)) qOne)
    (h2c : qEq (qAdd (qMul c2 c2) (qMul s2 s2)) qOne)
    (h3c : qEq (qAdd (qMul c3 c3) (qMul s3 s3)) qOne)
    (hu : qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne)
    (hd : qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne) :
    mEq (mMul (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
          (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))) IT5.I8m := by
  obtain ⟨hF0, hF1, hF2, _, _, _, _⟩ := it6_front_hyp_insts
  have hS1 : mEq (mMul (shift8 (IT5.Am 0) c1 s1) (dagger (shift8 (IT5.Am 0) c1 s1)))
      IT5.I8m := it6_shift_unit (IT5.Am 0) c1 s1 hF0 h1c
  have hS2 : mEq (mMul (shift8 (IT5.Am 1) c2 s2) (dagger (shift8 (IT5.Am 1) c2 s2)))
      IT5.I8m := it6_shift_unit (IT5.Am 1) c2 s2 hF1 h2c
  have hS3 : mEq (mMul (shift8 (IT5.Am 2) c3 s3) (dagger (shift8 (IT5.Am 2) c3 s3)))
      IT5.I8m := it6_shift_unit (IT5.Am 2) c3 s3 hF2 h3c
  have hC : mEq (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd))) IT5.I8m :=
    qb2l_mEq_trans (it6_C8_C8dagger_sq Cu Su Cd Sd)
      (it6_coinSq_circle Cu Su Cd Sd hu hd)
  exact it6_prod4_unit (shift8 (IT5.Am 0) c1 s1) (shift8 (IT5.Am 1) c2 s2)
    (shift8 (IT5.Am 2) c3 s3) (C8 Cu Su Cd Sd) hS1 hS2 hS3 hC

/-- The volume chirality conjunct, read off the closed constant block. -/
theorem it6_conj2 :
    mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BUp))
        (mScale (gNeg gOne) (mMul IT5.G5m IT5.PUp)) ∧
    mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BDn))
        (mScale (gNeg gOne) (mMul IT5.G5m IT5.PDn)) :=
  it6_vol_chirality


theorem it6_shift8_mul (A B : GMat 8) (a b c d : GaussianRat) :
    mEq (mMul (mAdd (mScale a IT5.I8m) (mScale b A))
              (mAdd (mScale c IT5.I8m) (mScale d B)))
      (mAdd (mAdd (mScale (gMul a c) IT5.I8m) (mScale (gMul a d) B))
        (mAdd (mScale (gMul b c) A) (mScale (gMul b d) (mMul A B)))) := by
  have hexp : mEq
      (mMul (mAdd (mScale a IT5.I8m) (mScale b A))
            (mAdd (mScale c IT5.I8m) (mScale d B)))
      (mAdd (mAdd (mMul (mScale a IT5.I8m) (mScale c IT5.I8m))
                  (mMul (mScale a IT5.I8m) (mScale d B)))
            (mAdd (mMul (mScale b A) (mScale c IT5.I8m))
                  (mMul (mScale b A) (mScale d B)))) :=
    it6_mul2x2
  have h1 : mEq (mMul (mScale a IT5.I8m) (mScale c IT5.I8m))
      (mScale (gMul a c) IT5.I8m) :=
    qb2l_mEq_trans (qb2l_mScale_mMul a c IT5.I8m IT5.I8m)
      (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_l IT5.I8m))
  have h2 : mEq (mMul (mScale a IT5.I8m) (mScale d B))
      (mScale (gMul a d) B) :=
    qb2l_mEq_trans (qb2l_mScale_mMul a d IT5.I8m B)
      (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_l B))
  have h3 : mEq (mMul (mScale b A) (mScale c IT5.I8m))
      (mScale (gMul b c) A) :=
    qb2l_mEq_trans (qb2l_mScale_mMul b c A IT5.I8m)
      (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_r A))
  have h4 : mEq (mMul (mScale b A) (mScale d B))
      (mScale (gMul b d) (mMul A B)) :=
    qb2l_mScale_mMul b d A B
  exact qb2l_mEq_trans hexp
    (qb2l_mAdd_congr (qb2l_mAdd_congr h1 h2) (qb2l_mAdd_congr h3 h4))


theorem it6_scaled_word_mul_shift (key : GaussianRat) (W X : GMat 8)
    (ck sk : RatV3) :
    mEq (mMul (mScale key W)
          (mAdd (mScale (gOfRat ck) IT5.I8m)
                (mScale (gNeg (gMul gI (gOfRat sk))) X)))
      (mAdd (mScale (gMul key (gOfRat ck)) W)
            (mScale (gMul key (gNeg (gMul gI (gOfRat sk)))) (mMul W X))) := by
  have e1 : mEq (mMul (mScale key W)
        (mAdd (mScale (gOfRat ck) IT5.I8m)
              (mScale (gNeg (gMul gI (gOfRat sk))) X)))
      (mScale key (mMul W (mAdd (mScale (gOfRat ck) IT5.I8m)
              (mScale (gNeg (gMul gI (gOfRat sk))) X)))) :=
    qb2l_mMul_scale_l key W _
  have e2 : mEq (mMul W (mAdd (mScale (gOfRat ck) IT5.I8m)
              (mScale (gNeg (gMul gI (gOfRat sk))) X)))
      (mAdd (mMul W (mScale (gOfRat ck) IT5.I8m))
            (mMul W (mScale (gNeg (gMul gI (gOfRat sk))) X))) :=
    qb2l_mMul_add_r W _ _
  have e3 : mEq (mMul W (mScale (gOfRat ck) IT5.I8m)) (mScale (gOfRat ck) W) :=
    it6_scale_I8_mul_r (gOfRat ck) W
  have e4 : mEq (mMul W (mScale (gNeg (gMul gI (gOfRat sk))) X))
      (mScale (gNeg (gMul gI (gOfRat sk))) (mMul W X)) :=
    qb2l_mMul_scale_r (gNeg (gMul gI (gOfRat sk))) W X
  have e5 : mEq (mScale key (mAdd (mScale (gOfRat ck) W)
              (mScale (gNeg (gMul gI (gOfRat sk))) (mMul W X))))
      (mAdd (mScale key (mScale (gOfRat ck) W))
            (mScale key (mScale (gNeg (gMul gI (gOfRat sk))) (mMul W X)))) :=
    qb2l_mScale_add key _ _
  have e6 : mEq (mScale key (mScale (gOfRat ck) W)) (mScale (gMul key (gOfRat ck)) W) :=
    qb2l_mEq_symm (qb2l_mScale_assoc key (gOfRat ck) W)
  have e7 : mEq (mScale key (mScale (gNeg (gMul gI (gOfRat sk))) (mMul W X)))
      (mScale (gMul key (gNeg (gMul gI (gOfRat sk)))) (mMul W X)) :=
    qb2l_mEq_symm (qb2l_mScale_assoc key (gNeg (gMul gI (gOfRat sk))) (mMul W X))
  exact qb2l_mEq_trans e1
    (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) e2)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _)
          (qb2l_mAdd_congr e3 e4))
        (qb2l_mEq_trans e5 (qb2l_mAdd_congr e6 e7))))



/-! ## K. the eight-word expansion of the triple shift -/
theorem it6_shift8_split2 (X : GMat 8) (ck sk : RatV3) :
    mEq (shift8 X ck sk)
      (mAdd (mScale (gOfRat ck) IT5.I8m)
            (mScale (gNeg (gMul gI (gOfRat sk))) X)) :=
  qb2l_mEq_trans (it6_shift8_split X ck sk)
    (qb2l_mAdd_congr (qb2l_mEq_refl _)
      (qb2l_mNeg_scale (gMul gI (gOfRat sk)) X))


/-- A shift times a scaled word splits into the two scaled words. -/
theorem it6_shift_mul_scaled_word2 (X W : GMat 8) (ck sk : RatV3) (key : GaussianRat) :
    mEq (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
                    (mScale (gNeg (gMul gI (gOfRat sk))) X))
              (mScale key W))
      (mAdd (mScale (gMul (gOfRat ck) key) W)
            (mScale (gMul (gNeg (gMul gI (gOfRat sk))) key) (mMul X W))) := by
  have e1 : mEq (mMul (mAdd (mScale (gOfRat ck) IT5.I8m)
                    (mScale (gNeg (gMul gI (gOfRat sk))) X))
              (mScale key W))
      (mAdd (mMul (mScale (gOfRat ck) IT5.I8m) (mScale key W))
            (mMul (mScale (gNeg (gMul gI (gOfRat sk))) X) (mScale key W))) :=
    qb2l_mMul_add_l _ _ _
  have e2 : mEq (mMul (mScale (gOfRat ck) IT5.I8m) (mScale key W))
      (mScale (gMul (gOfRat ck) key) W) :=
    qb2l_mEq_trans (qb2l_mScale_mMul (gOfRat ck) key IT5.I8m W)
      (qb2l_mScale_congr (bt3_gEq_refl _) (it6_I8m_mul_l W))
  have e3 : mEq (mMul (mScale (gNeg (gMul gI (gOfRat sk))) X) (mScale key W))
      (mScale (gMul (gNeg (gMul gI (gOfRat sk))) key) (mMul X W)) :=
    qb2l_mScale_mMul _ key X W
  exact qb2l_mEq_trans e1 (qb2l_mAdd_congr e2 e3)

/-- Stage one: the product of the two lower shift factors, in four words. -/
theorem it6_S2S1_expand (c1 s1 c2 s2 : RatV3) :
    mEq (mMul (shift8 (IT5.Am 1) c2 s2) (shift8 (IT5.Am 0) c1 s1))
      (mAdd (mAdd
              (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m)
              (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0)))
            (mAdd
              (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1))
              (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1))))
                (mMul (IT5.Am 1) (IT5.Am 0))))) := by
  have hs2 : mEq (shift8 (IT5.Am 1) c2 s2)
      (mAdd (mScale (gOfRat c2) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s2))) (IT5.Am 1))) :=
    it6_shift8_split2 (IT5.Am 1) c2 s2
  have hs1 : mEq (shift8 (IT5.Am 0) c1 s1)
      (mAdd (mScale (gOfRat c1) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s1))) (IT5.Am 0))) :=
    it6_shift8_split2 (IT5.Am 0) c1 s1
  have h := it6_shift8_mul (IT5.Am 1) (IT5.Am 0)
    (gOfRat c2) (gNeg (gMul gI (gOfRat s2))) (gOfRat c1) (gNeg (gMul gI (gOfRat s1)))
  exact qb2l_mEq_trans
    (qb2l_mMul_congr hs2 hs1) h


/-- Stage two: the full eight-word expansion of the triple shift. -/
theorem it6_S3S2S1_expand (c1 s1 c2 s2 c3 s3 : RatV3) :
    mEq (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
              (shift8 (IT5.Am 0) c1 s1))
      (mAdd (mAdd
              (mAdd (mScale (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) IT5.I8m)
                    (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gOfRat c1))) (IT5.Am 2)))
              (mAdd (mScale (gMul (gOfRat c3) (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) (IT5.Am 0))
                    (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) (mMul (IT5.Am 2) (IT5.Am 0)))))
            (mAdd
              (mAdd (mScale (gMul (gOfRat c3) (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) (IT5.Am 1))
                    (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) (mMul (IT5.Am 2) (IT5.Am 1))))
              (mAdd (mScale (gMul (gOfRat c3) (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1))))) (mMul (IT5.Am 1) (IT5.Am 0)))
                    (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1))))) it6_W1)))) := by
  have h21 := it6_S2S1_expand c1 s1 c2 s2
  have hs3 : mEq (shift8 (IT5.Am 2) c3 s3)
      (mAdd (mScale (gOfRat c3) IT5.I8m)
            (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2))) :=
    it6_shift8_split2 (IT5.Am 2) c3 s3
  have hI8r : mEq (mMul (IT5.Am 2) IT5.I8m) (IT5.Am 2) := it6_I8m_mul_r (IT5.Am 2)
  have hassoc : mEq (mMul (IT5.Am 2) (mMul (IT5.Am 1) (IT5.Am 0))) it6_W1 := by
    unfold it6_W1
    exact qb2l_mEq_symm (qb2l_mMul_assoc (IT5.Am 2) (IT5.Am 1) (IT5.Am 0))
  have hA : ∀ (k1 k2 : GaussianRat) (Q : GMat 8),
      mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m)
                      (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
                (mScale k1 Q))
        (mAdd (mScale (gMul (gOfRat c3) k1) Q)
              (mScale (gMul (gNeg (gMul gI (gOfRat s3))) k1) (mMul (IT5.Am 2) Q))) := by
    intro k1 k2 Q
    exact it6_shift_mul_scaled_word2 (IT5.Am 2) Q c3 s3 k1
  -- term by term
  have eA1 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m))
      (mAdd (mScale (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) IT5.I8m)
            (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gOfRat c1))) (IT5.Am 2))) :=
    qb2l_mEq_trans (hA (gMul (gOfRat c2) (gOfRat c1)) gZero IT5.I8m)
      (qb2l_mAdd_congr (qb2l_mEq_refl _) (qb2l_mScale_congr (bt3_gEq_refl _) hI8r))
  have eA2 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0)))
      (mAdd (mScale (gMul (gOfRat c3) (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) (IT5.Am 0))
            (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) (mMul (IT5.Am 2) (IT5.Am 0)))) :=
    hA (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) gZero (IT5.Am 0)
  have eA3 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1)))
      (mAdd (mScale (gMul (gOfRat c3) (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) (IT5.Am 1))
            (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) (mMul (IT5.Am 2) (IT5.Am 1)))) :=
    hA (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) gZero (IT5.Am 1)
  have eA4 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0))))
      (mAdd (mScale (gMul (gOfRat c3) (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1))))) (mMul (IT5.Am 1) (IT5.Am 0)))
            (mScale (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1))))) it6_W1)) :=
    qb2l_mEq_trans (hA (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) gZero (mMul (IT5.Am 1) (IT5.Am 0)))
      (qb2l_mAdd_congr (qb2l_mEq_refl _) (qb2l_mScale_congr (bt3_gEq_refl _) hassoc))
  -- assemble
  have l1 : mEq (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
        (shift8 (IT5.Am 0) c1 s1))
      (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mAdd (mAdd (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m)
                (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0)))
              (mAdd (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1))
                (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0)))))) :=
    qb2l_mEq_trans (qb2l_mMul_assoc (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2) (shift8 (IT5.Am 0) c1 s1))
      (qb2l_mMul_congr hs3 h21)
  have d1 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
        (mAdd (mAdd (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m)
                (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0)))
              (mAdd (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1))
                (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0))))))
      (mAdd (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
                  (mAdd (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m)
                        (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0))))
            (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
                  (mAdd (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1))
                        (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0)))))) :=
    qb2l_mMul_add_r _ _ _
  have d2 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
                  (mAdd (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m)
                        (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0))))
      (mAdd (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2))) (mScale (gMul (gOfRat c2) (gOfRat c1)) IT5.I8m))
            (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2))) (mScale (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))) (IT5.Am 0)))) :=
    qb2l_mMul_add_r _ _ _
  have d3 : mEq (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2)))
                  (mAdd (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1))
                        (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0)))))
      (mAdd (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2))) (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)) (IT5.Am 1)))
            (mMul (mAdd (mScale (gOfRat c3) IT5.I8m) (mScale (gNeg (gMul gI (gOfRat s3))) (IT5.Am 2))) (mScale (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))) (mMul (IT5.Am 1) (IT5.Am 0))))) :=
    qb2l_mMul_add_r _ _ _
  exact qb2l_mEq_trans l1 (qb2l_mEq_trans d1
    (qb2l_mEq_trans (qb2l_mAdd_congr d2 d3)
      (qb2l_mAdd_congr (qb2l_mAdd_congr eA1 eA2) (qb2l_mAdd_congr eA3 eA4))))


/-! ## L. the slot-indexed trace machinery -/
/-- Single-word traces in the identity slot.  Only the identity word
survives, and it sees the projector trace four. -/
theorem it6_trI8 :
    gEq (mTr (mMul (mMul IT5.I8m IT5.I8m) IT5.PUp)) (gOfRat (qOfInt 4)) ∧
    gEq (mTr (mMul (mMul IT5.I8m IT5.I8m) IT5.PDn)) (gOfRat (qOfInt 4)) ∧
    gEq (mTr (mMul (mMul IT5.I8m IT5.I8m) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m IT5.I8m) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 2)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 2)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 2)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 2)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 0)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 0)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 0)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 0)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 0))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 0))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 0))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 0))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 1)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 1)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 1)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (IT5.Am 1)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 1))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 1))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 1))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 2) (IT5.Am 1))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 1) (IT5.Am 0))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 1) (IT5.Am 0))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 1) (IT5.Am 0))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m (mMul (IT5.Am 1) (IT5.Am 0))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m it6_W1) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m it6_W1) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m it6_W1) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.I8m it6_W1) IT5.BDn)) (gOfRat qZero) := by
  try unfold mTr; try unfold mMul
  try unfold it6_W1
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold mAdd; try unfold mSub; try unfold mScale; try unfold mOne; try unfold mZero
  try unfold gEq; try unfold gMul; try unfold gAdd; try unfold gOne; try unfold gZero
  try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-- Single-word traces in the left-handed slot. -/
theorem it6_trPL :
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.PUp)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.PDn)) (gOfRat (qOfInt 2)) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm IT5.I8m) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 2)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 0)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 0))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 0))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 0))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 0))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (IT5.Am 1)) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 1))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 1))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 1))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 2) (IT5.Am 1))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 1) (IT5.Am 0))) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 1) (IT5.Am 0))) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 1) (IT5.Am 0))) IT5.BUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm (mMul (IT5.Am 1) (IT5.Am 0))) IT5.BDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.PUp)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.PDn)) (gOfRat qZero) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.BUp)) (gNeg (gOfRat (qOfInt 2))) ∧
    gEq (mTr (mMul (mMul IT5.PLm it6_W1) IT5.BDn)) (gNeg (gOfRat (qOfInt 2))) := by
  try unfold mTr; try unfold mMul
  try unfold it6_W1
  try unfold IT5.PUp; try unfold IT5.PDn; try unfold IT5.BUp; try unfold IT5.BDn
  try unfold IT5.PLm; try unfold IT5.G5m; try unfold IT5.I8m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p1m; try unfold IT5.p2m; try unfold IT5.p3m
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold QB0.succ3
  try unfold gHalf; try unfold qHalf
  try unfold mAdd; try unfold mSub; try unfold mScale; try unfold mOne; try unfold mZero
  try unfold gEq; try unfold gMul; try unfold gAdd; try unfold gOne; try unfold gZero
  try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

theorem it6_mTr_padd (P V A B : GMat 8) :
    gEq (mTr (mMul (mMul P (mAdd A B)) V))
      (gAdd (mTr (mMul (mMul P A) V)) (mTr (mMul (mMul P B) V))) := by
  have h1 : mEq (mMul P (mAdd A B)) (mAdd (mMul P A) (mMul P B)) :=
    qb2l_mMul_add_r P A B
  have h2 : mEq (mMul (mMul P (mAdd A B)) V)
      (mAdd (mMul (mMul P A) V) (mMul (mMul P B) V)) :=
    qb2l_mEq_trans (qb2l_mMul_congr h1 (qb2l_mEq_refl V))
      (qb2l_mMul_add_l (mMul P A) (mMul P B) V)
  exact bt3_gEq_trans (it6_mTr_congr h2) (it6_mTr_add _ _)

/-- Traces pull out a scalar coefficient in the middle slot. -/
theorem it6_mTr_pscale (P V : GMat 8) (k : GaussianRat) (W : GMat 8) :
    gEq (mTr (mMul (mMul P (mScale k W)) V))
      (gMul k (mTr (mMul (mMul P W) V))) := by
  have h1 : mEq (mMul P (mScale k W)) (mScale k (mMul P W)) :=
    qb2l_mMul_scale_r k P W
  have h2 : mEq (mMul (mMul P (mScale k W)) V)
      (mScale k (mMul (mMul P W) V)) :=
    qb2l_mEq_trans (qb2l_mMul_congr h1 (qb2l_mEq_refl V))
      (qb2l_mMul_scale_l k (mMul P W) V)
  exact bt3_gEq_trans (it6_mTr_congr h2) (it6_mTr_scale k _)

/-- The trace of the eight-word expansion against one constant matrix, reduced
to the eight single-word traces. -/
theorem it6_mTr_tree8 (P V : GMat 8)
    (k1 k2 k3 k4 k5 k6 k7 k8 : GaussianRat)
    (t1 t2 t3 t4 t5 t6 t7 t8 : GaussianRat)
    (h1 : gEq (mTr (mMul (mMul P IT5.I8m) V)) t1)
    (h2 : gEq (mTr (mMul (mMul P (IT5.Am 2)) V)) t2)
    (h3 : gEq (mTr (mMul (mMul P (IT5.Am 0)) V)) t3)
    (h4 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 2) (IT5.Am 0))) V)) t4)
    (h5 : gEq (mTr (mMul (mMul P (IT5.Am 1)) V)) t5)
    (h6 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 2) (IT5.Am 1))) V)) t6)
    (h7 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 1) (IT5.Am 0))) V)) t7)
    (h8 : gEq (mTr (mMul (mMul P it6_W1) V)) t8) :
    gEq (mTr (mMul (mMul P
        (mAdd (mAdd (mAdd (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2)))
                     (mAdd (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0)))))
               (mAdd (mAdd (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1))))
                     (mAdd (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1))))) V))
      (gAdd (gAdd (gAdd (gMul k1 t1) (gMul k2 t2)) (gAdd (gMul k3 t3) (gMul k4 t4)))
            (gAdd (gAdd (gMul k5 t5) (gMul k6 t6)) (gAdd (gMul k7 t7) (gMul k8 t8)))) := by
  have tA : gEq (mTr (mMul (mMul P (mScale k1 IT5.I8m)) V)) (gMul k1 t1) :=
    bt3_gEq_trans (it6_mTr_pscale P V k1 IT5.I8m) (bt3_gMul_congr (bt3_gEq_refl _) h1)
  have tB : gEq (mTr (mMul (mMul P (mScale k2 (IT5.Am 2))) V)) (gMul k2 t2) :=
    bt3_gEq_trans (it6_mTr_pscale P V k2 (IT5.Am 2)) (bt3_gMul_congr (bt3_gEq_refl _) h2)
  have tC : gEq (mTr (mMul (mMul P (mScale k3 (IT5.Am 0))) V)) (gMul k3 t3) :=
    bt3_gEq_trans (it6_mTr_pscale P V k3 (IT5.Am 0)) (bt3_gMul_congr (bt3_gEq_refl _) h3)
  have tD : gEq (mTr (mMul (mMul P (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0)))) V)) (gMul k4 t4) :=
    bt3_gEq_trans (it6_mTr_pscale P V k4 (mMul (IT5.Am 2) (IT5.Am 0)))
      (bt3_gMul_congr (bt3_gEq_refl _) h4)
  have tE : gEq (mTr (mMul (mMul P (mScale k5 (IT5.Am 1))) V)) (gMul k5 t5) :=
    bt3_gEq_trans (it6_mTr_pscale P V k5 (IT5.Am 1)) (bt3_gMul_congr (bt3_gEq_refl _) h5)
  have tF : gEq (mTr (mMul (mMul P (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1)))) V)) (gMul k6 t6) :=
    bt3_gEq_trans (it6_mTr_pscale P V k6 (mMul (IT5.Am 2) (IT5.Am 1)))
      (bt3_gMul_congr (bt3_gEq_refl _) h6)
  have tG : gEq (mTr (mMul (mMul P (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0)))) V)) (gMul k7 t7) :=
    bt3_gEq_trans (it6_mTr_pscale P V k7 (mMul (IT5.Am 1) (IT5.Am 0)))
      (bt3_gMul_congr (bt3_gEq_refl _) h7)
  have tH : gEq (mTr (mMul (mMul P (mScale k8 it6_W1)) V)) (gMul k8 t8) :=
    bt3_gEq_trans (it6_mTr_pscale P V k8 it6_W1) (bt3_gMul_congr (bt3_gEq_refl _) h8)
  have bAB : gEq (mTr (mMul (mMul P (mAdd (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2)))) V)) (gAdd (gMul k1 t1) (gMul k2 t2)) :=
    bt3_gEq_trans (it6_mTr_padd P V (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2))) (bt3_gAdd_congr tA tB)
  have bCD : gEq (mTr (mMul (mMul P (mAdd (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0))))) V)) (gAdd (gMul k3 t3) (gMul k4 t4)) :=
    bt3_gEq_trans (it6_mTr_padd P V (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0)))) (bt3_gAdd_congr tC tD)
  have bEF : gEq (mTr (mMul (mMul P (mAdd (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1))))) V)) (gAdd (gMul k5 t5) (gMul k6 t6)) :=
    bt3_gEq_trans (it6_mTr_padd P V (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1)))) (bt3_gAdd_congr tE tF)
  have bGH : gEq (mTr (mMul (mMul P (mAdd (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1))) V)) (gAdd (gMul k7 t7) (gMul k8 t8)) :=
    bt3_gEq_trans (it6_mTr_padd P V (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1)) (bt3_gAdd_congr tG tH)
  have bABCD : gEq (mTr (mMul (mMul P (mAdd (mAdd (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2))) (mAdd (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0)))))) V))
      (gAdd (gAdd (gMul k1 t1) (gMul k2 t2)) (gAdd (gMul k3 t3) (gMul k4 t4))) :=
    bt3_gEq_trans (it6_mTr_padd P V (mAdd (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2))) (mAdd (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0))))) (bt3_gAdd_congr bAB bCD)
  have bEFGH : gEq (mTr (mMul (mMul P (mAdd (mAdd (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1)))) (mAdd (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1)))) V))
      (gAdd (gAdd (gMul k5 t5) (gMul k6 t6)) (gAdd (gMul k7 t7) (gMul k8 t8))) :=
    bt3_gEq_trans (it6_mTr_padd P V (mAdd (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1)))) (mAdd (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1))) (bt3_gAdd_congr bEF bGH)
  exact bt3_gEq_trans
    (it6_mTr_padd P V (mAdd (mAdd (mScale k1 IT5.I8m) (mScale k2 (IT5.Am 2))) (mAdd (mScale k3 (IT5.Am 0)) (mScale k4 (mMul (IT5.Am 2) (IT5.Am 0)))))
                       (mAdd (mAdd (mScale k5 (IT5.Am 1)) (mScale k6 (mMul (IT5.Am 2) (IT5.Am 1)))) (mAdd (mScale k7 (mMul (IT5.Am 1) (IT5.Am 0))) (mScale k8 it6_W1))))
    (bt3_gAdd_congr bABCD bEFGH)


/-! ## M. trace conjugation, absorption and the coin trace -/

theorem it6_c8_absorb4 (a b c d : GaussianRat) (V R1 R2 R3 R4 : GMat 8)
    (h1 : mEq (mMul IT5.PUp V) R1)
    (h2 : mEq (mMul IT5.BUp V) R2)
    (h3 : mEq (mMul IT5.PDn V) R3)
    (h4 : mEq (mMul IT5.BDn V) R4) :
    mEq (mMul
        (mAdd (mAdd (mScale a IT5.PUp) (mScale b IT5.BUp))
              (mAdd (mScale c IT5.PDn) (mScale d IT5.BDn))) V)
      (mAdd (mAdd (mScale a R1) (mScale b R2))
            (mAdd (mScale c R3) (mScale d R4))) := by
  refine qb2l_mEq_trans (qb2l_mMul_add_l _ _ V) ?_
  refine qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mMul_add_l _ _ V) (qb2l_mMul_add_l _ _ V)) ?_
  exact qb2l_mAdd_congr
    (qb2l_mAdd_congr
      (qb2l_mEq_trans (qb2l_mMul_scale_l a IT5.PUp V) (qb2l_mScale_congr (bt3_gEq_refl _) h1))
      (qb2l_mEq_trans (qb2l_mMul_scale_l b IT5.BUp V) (qb2l_mScale_congr (bt3_gEq_refl _) h2)))
    (qb2l_mAdd_congr
      (qb2l_mEq_trans (qb2l_mMul_scale_l c IT5.PDn V) (qb2l_mScale_congr (bt3_gEq_refl _) h3))
      (qb2l_mEq_trans (qb2l_mMul_scale_l d IT5.BDn V) (qb2l_mScale_congr (bt3_gEq_refl _) h4)))

/-- `tr(Q · C8)` in terms of the four slot traces of `Q`. -/
theorem it6_mTr_word_C8b (Q : GMat 8) (Cu Su Cd Sd : RatV3)
    (a b c d : GaussianRat)
    (h1 : gEq (mTr (mMul Q IT5.PUp)) a)
    (h2 : gEq (mTr (mMul Q IT5.BUp)) b)
    (h3 : gEq (mTr (mMul Q IT5.PDn)) c)
    (h4 : gEq (mTr (mMul Q IT5.BDn)) d) :
    gEq (mTr (mMul Q (C8 Cu Su Cd Sd)))
      (gAdd (gAdd (gMul (gOfRat Cu) a) (gMul (gNeg (gMul gI (gOfRat Su))) b))
            (gAdd (gMul (gOfRat Cd) c) (gMul (gNeg (gMul gI (gOfRat Sd))) d))) := by
  have hs : mEq (C8 Cu Su Cd Sd)
      (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
                  (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
            (mAdd (mScale (gOfRat Cd) IT5.PDn)
                  (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))) :=
    qb2l_mEq_refl _
  have hadd : ∀ A B : GMat 8, gEq (mTr (mMul Q (mAdd A B)))
      (gAdd (mTr (mMul Q A)) (mTr (mMul Q B))) := fun A B =>
    bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_add_r Q A B)) (it6_mTr_add _ _)
  have hsc : ∀ (k : GaussianRat) (A : GMat 8),
      gEq (mTr (mMul Q (mScale k A))) (gMul k (mTr (mMul Q A))) := fun k A =>
    bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_scale_r k Q A)) (it6_mTr_scale k _)
  refine bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_congr (qb2l_mEq_refl _) hs)) ?_
  refine bt3_gEq_trans (hadd _ _) ?_
  refine bt3_gAdd_congr ?_ ?_
  · refine bt3_gEq_trans (hadd _ _) ?_
    exact bt3_gAdd_congr
      (bt3_gEq_trans (hsc (gOfRat Cu) IT5.PUp) (bt3_gMul_congr (bt3_gEq_refl _) h1))
      (bt3_gEq_trans (hsc (gNeg (gMul gI (gOfRat Su))) IT5.BUp) (bt3_gMul_congr (bt3_gEq_refl _) h2))
  · refine bt3_gEq_trans (hadd _ _) ?_
    exact bt3_gAdd_congr
      (bt3_gEq_trans (hsc (gOfRat Cd) IT5.PDn) (bt3_gMul_congr (bt3_gEq_refl _) h3))
      (bt3_gEq_trans (hsc (gNeg (gMul gI (gOfRat Sd))) IT5.BDn) (bt3_gMul_congr (bt3_gEq_refl _) h4))


/-! ## I. the chiral trace assembly: absorption and the dagger coin -/

/-- Absorption of the coin by a right factor that annihilates `P_dn` and `B_dn`. -/
theorem it6_c8_absorb (Cu Su Cd Sd : RatV3) (V R1 R2 : GMat 8)
    (h1 : mEq (mMul IT5.PUp V) R1)
    (h2 : mEq (mMul IT5.BUp V) R2)
    (h3 : mEq (mMul IT5.PDn V) (mZero 8))
    (h4 : mEq (mMul IT5.BDn V) (mZero 8)) :
    mEq (mMul (C8 Cu Su Cd Sd) V)
      (mAdd (mScale (gOfRat Cu) R1) (mScale (gNeg (gMul gI (gOfRat Su))) R2)) := by
  have hL : mEq (mMul (C8 Cu Su Cd Sd) V)
      (mAdd (mAdd (mMul (mScale (gOfRat Cu) IT5.PUp) V)
                  (mMul (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp) V))
            (mAdd (mMul (mScale (gOfRat Cd) IT5.PDn) V)
                  (mMul (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn) V))) := by
    exact qb2l_mEq_trans (qb2l_mMul_add_l _ _ V)
      (qb2l_mAdd_congr (qb2l_mMul_add_l _ _ V) (qb2l_mMul_add_l _ _ V))
  have p1 : mEq (mMul (mScale (gOfRat Cu) IT5.PUp) V) (mScale (gOfRat Cu) R1) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l (gOfRat Cu) IT5.PUp V)
      (qb2l_mScale_congr (bt3_gEq_refl _) h1)
  have p2 : mEq (mMul (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp) V)
      (mScale (gNeg (gMul gI (gOfRat Su))) R2) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l (gNeg (gMul gI (gOfRat Su))) IT5.BUp V)
      (qb2l_mScale_congr (bt3_gEq_refl _) h2)
  have p3 : mEq (mMul (mScale (gOfRat Cd) IT5.PDn) V) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l (gOfRat Cd) IT5.PDn V)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) h3) (it6_scale_zero _))
  have p4 : mEq (mMul (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn) V) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mMul_scale_l (gNeg (gMul gI (gOfRat Sd))) IT5.BDn V)
      (qb2l_mEq_trans (qb2l_mScale_congr (bt3_gEq_refl _) h4) (it6_scale_zero _))
  have zz : mEq (mAdd (mZero 8) (mZero 8)) (mZero 8) :=
    it6_add_zero_left (qb2l_mEq_refl (mZero 8))
  refine qb2l_mEq_trans hL ?_
  refine qb2l_mEq_trans
    (qb2l_mAdd_congr (qb2l_mAdd_congr p1 p2) (qb2l_mAdd_congr p3 p4)) ?_
  exact it6_add_zero_right
    (qb2l_mEq_trans (qb2l_mAdd_congr (qb2l_mEq_refl _) zz)
      (it6_add_zero_left (qb2l_mEq_refl (mZero 8))))

/-- Collapse of a trailing zero block. -/
theorem it6_collapse_tail {X Y : GMat 8} {c d : GaussianRat} :
    mEq (mAdd (mAdd X Y) (mAdd (mScale c (mZero 8)) (mScale d (mZero 8)))) (mAdd X Y) := by
  have z : mEq (mAdd (mScale c (mZero 8)) (mScale d (mZero 8))) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mAdd_congr (it6_scale_zero c) (it6_scale_zero d))
      (it6_add_zero_left (qb2l_mEq_refl (mZero 8)))
  exact it6_add_zero_right z

/-- Collapse of a leading zero block. -/
theorem it6_collapse_head {X Y : GMat 8} {c d : GaussianRat} :
    mEq (mAdd (mAdd (mScale c (mZero 8)) (mScale d (mZero 8))) (mAdd X Y)) (mAdd X Y) := by
  have z : mEq (mAdd (mScale c (mZero 8)) (mScale d (mZero 8))) (mZero 8) :=
    qb2l_mEq_trans (qb2l_mAdd_congr (it6_scale_zero c) (it6_scale_zero d))
      (it6_add_zero_left (qb2l_mEq_refl (mZero 8)))
  exact it6_add_zero_left z

/-- The coin on the upper projector (correct projector components). -/
theorem it6_c8_PUp (Cu Su Cd Sd : RatV3) :
    mEq (mMul (C8 Cu Su Cd Sd) IT5.PUp)
      (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp)) := by
  obtain ⟨_, hdpup, hpup, _, _, pBup, _, _, _, hBdUp, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    it6_const_projectors
  exact it6_c8_absorb Cu Su Cd Sd IT5.PUp IT5.PUp IT5.BUp hpup pBup hdpup hBdUp

/-- The coin on the lower projector. -/
theorem it6_c8_PDn (Cu Su Cd Sd : RatV3) :
    mEq (mMul (C8 Cu Su Cd Sd) IT5.PDn)
      (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn)) := by
  obtain ⟨hPpdn, _, _, hpdn, _, _, _, pDdn, _, _, _, hBdPdn, _, _, _, _, _, _, _, _, _⟩ :=
    it6_const_projectors
  have habs := it6_c8_absorb4 (gOfRat Cu) (gNeg (gMul gI (gOfRat Su)))
    (gOfRat Cd) (gNeg (gMul gI (gOfRat Sd)))
    IT5.PDn (mZero 8) (mZero 8) IT5.PDn IT5.BDn hPpdn hBdPdn hpdn pDdn
  exact qb2l_mEq_trans habs (it6_collapse_head)

/-- The dagger coin in four-term form (conjugated cusp shares). -/
theorem it6_dc8_four (Cu Su Cd Sd : RatV3) :
    mEq (dagger (C8 Cu Su Cd Sd))
      (mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
                  (mScale (gMul gI (gOfRat Su)) IT5.BUp))
            (mAdd (mScale (gOfRat Cd) IT5.PDn)
                  (mScale (gMul gI (gOfRat Sd)) IT5.BDn))) := by
  have h1 := it6_C8dagger_split Cu Su Cd Sd
  have hM : mEq (M8 Cu Cd)
      (mAdd (mScale (gOfRat Cu) IT5.PUp) (mScale (gOfRat Cd) IT5.PDn)) :=
    qb2l_mEq_refl _
  have hdist : mEq (mScale gI (N8 Su Sd))
      (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
            (mScale (gMul gI (gOfRat Sd)) IT5.BDn)) := by
    have hu : mEq (N8 Su Sd)
        (mAdd (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)) :=
      qb2l_mEq_refl _
    have h2 : mEq (mScale gI (N8 Su Sd))
        (mScale gI (mAdd (mScale (gOfRat Su) IT5.BUp)
                         (mScale (gOfRat Sd) IT5.BDn))) :=
      qb2l_mScale_congr (bt3_gEq_refl _) hu
    have h3 : mEq (mScale gI (mAdd (mScale (gOfRat Su) IT5.BUp)
            (mScale (gOfRat Sd) IT5.BDn)))
        (mAdd (mScale gI (mScale (gOfRat Su) IT5.BUp))
              (mScale gI (mScale (gOfRat Sd) IT5.BDn))) :=
      qb2l_mScale_add gI (mScale (gOfRat Su) IT5.BUp) (mScale (gOfRat Sd) IT5.BDn)
    have h4 : mEq (mAdd (mScale (gMul gI (gOfRat Su)) IT5.BUp)
            (mScale (gMul gI (gOfRat Sd)) IT5.BDn))
        (mAdd (mScale gI (mScale (gOfRat Su) IT5.BUp))
              (mScale gI (mScale (gOfRat Sd) IT5.BDn))) :=
      qb2l_mAdd_congr
        (qb2l_mScale_assoc gI (gOfRat Su) IT5.BUp)
        (qb2l_mScale_assoc gI (gOfRat Sd) IT5.BDn)
    exact qb2l_mEq_trans h2 (qb2l_mEq_trans h3 (qb2l_mEq_symm h4))
  exact qb2l_mEq_trans h1
    (qb2l_mEq_trans (qb2l_mAdd_congr hM hdist) it6_swap_mid)

/-- The dagger coin on the upper projector. -/
theorem it6_dc8_PUp (Cu Su Cd Sd : RatV3) :
    mEq (mMul (dagger (C8 Cu Su Cd Sd)) IT5.PUp)
      (mAdd (mScale (gOfRat Cu) IT5.PUp)
            (mScale (gMul gI (gOfRat Su)) IT5.BUp)) := by
  obtain ⟨_, hdpup, hpup, _, _, pBup, _, _, _, hBdUp, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    it6_const_projectors
  have habs := it6_c8_absorb4 (gOfRat Cu) (gMul gI (gOfRat Su))
    (gOfRat Cd) (gMul gI (gOfRat Sd))
    IT5.PUp IT5.PUp IT5.BUp (mZero 8) (mZero 8) hpup pBup hdpup hBdUp
  exact qb2l_mEq_trans (qb2l_mMul_congr (it6_dc8_four Cu Su Cd Sd) (qb2l_mEq_refl _))
    (qb2l_mEq_trans habs it6_collapse_tail)

/-- The dagger coin on the lower projector. -/
theorem it6_dc8_PDn (Cu Su Cd Sd : RatV3) :
    mEq (mMul (dagger (C8 Cu Su Cd Sd)) IT5.PDn)
      (mAdd (mScale (gOfRat Cd) IT5.PDn)
            (mScale (gMul gI (gOfRat Sd)) IT5.BDn)) := by
  obtain ⟨hPpdn, _, _, hpdn, _, _, _, pDdn, _, _, _, hBdPdn, _, _, _, _, _, _, _, _, _⟩ :=
    it6_const_projectors
  have habs := it6_c8_absorb4 (gOfRat Cu) (gMul gI (gOfRat Su))
    (gOfRat Cd) (gMul gI (gOfRat Sd))
    IT5.PDn (mZero 8) (mZero 8) IT5.PDn IT5.BDn hPpdn hBdPdn hpdn pDdn
  exact qb2l_mEq_trans (qb2l_mMul_congr (it6_dc8_four Cu Su Cd Sd) (qb2l_mEq_refl _))
    (qb2l_mEq_trans habs it6_collapse_head)

/-! ## J. the dagger five-group: word lemmas -/

/-- `A₀A₂ = −A₂A₀`. -/
theorem it6_A0A2_anti :
    mEq (mMul (IT5.Am 0) (IT5.Am 2))
      (mScale (gNeg gOne) (mMul (IT5.Am 2) (IT5.Am 0))) := by
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p2m
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold mEq; try unfold mMul; try unfold mScale; try unfold mOne
  try unfold gEq; try unfold gMul; try unfold gOne; try unfold gNeg
  decide

/-- `A₀A₁ = −A₁A₀`. -/
theorem it6_A0A1_anti :
    mEq (mMul (IT5.Am 0) (IT5.Am 1))
      (mScale (gNeg gOne) (mMul (IT5.Am 1) (IT5.Am 0))) := by
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p2m
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold mEq; try unfold mMul; try unfold mScale; try unfold mOne
  try unfold gEq; try unfold gMul; try unfold gOne; try unfold gNeg
  decide

/-- `A₁A₂ = −A₂A₁`. -/
theorem it6_A1A2_anti :
    mEq (mMul (IT5.Am 1) (IT5.Am 2))
      (mScale (gNeg gOne) (mMul (IT5.Am 2) (IT5.Am 1))) := by
  try unfold IT5.Am; try unfold IT5.i2; try unfold IT5.p2m
  try unfold AT1.kron42; try unfold kron; try unfold QB0.succ3
  try unfold AT1.ki42; try unfold AT1.kj42; try unfold ki4; try unfold kj4
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold mEq; try unfold mMul; try unfold mScale; try unfold mOne
  try unfold gEq; try unfold gMul; try unfold gOne; try unfold gNeg
  decide

/-- The dagger of the word `W₅ = A₂A₀` is its negation. -/
theorem it6_dagger_W5 : mEq (dagger it6_W5) (mScale (gNeg gOne) it6_W5) := by
  have dA0 : mEq (dagger (IT5.Am 0)) (IT5.Am 0) := it6_front_hyp_insts.1.1
  have dA2 : mEq (dagger (IT5.Am 2)) (IT5.Am 2) := it6_front_hyp_insts.2.2.1.1
  show mEq (dagger (mMul (IT5.Am 2) (IT5.Am 0))) _
  exact qb2l_mEq_trans (qb2l_dagger_mMul (IT5.Am 2) (IT5.Am 0))
    (qb2l_mEq_trans
      (qb2l_mMul_congr dA0 dA2)
      (qb2l_mEq_trans it6_A0A2_anti
        (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mEq_refl _))))

/-- The dagger of the word `W₆ = A₁A₀` is its negation. -/
theorem it6_dagger_W6 : mEq (dagger it6_W6) (mScale (gNeg gOne) it6_W6) := by
  have dA0 : mEq (dagger (IT5.Am 0)) (IT5.Am 0) := it6_front_hyp_insts.1.1
  have dA1 : mEq (dagger (IT5.Am 1)) (IT5.Am 1) := it6_front_hyp_insts.2.1.1
  show mEq (dagger (mMul (IT5.Am 1) (IT5.Am 0))) _
  exact qb2l_mEq_trans (qb2l_dagger_mMul (IT5.Am 1) (IT5.Am 0))
    (qb2l_mEq_trans
      (qb2l_mMul_congr dA0 dA1)
      (qb2l_mEq_trans it6_A0A1_anti
        (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mEq_refl _))))

/-- The dagger of the word `W₇ = A₂A₁` is its negation. -/
theorem it6_dagger_W7 : mEq (dagger it6_W7) (mScale (gNeg gOne) it6_W7) := by
  have dA1 : mEq (dagger (IT5.Am 1)) (IT5.Am 1) := it6_front_hyp_insts.2.1.1
  have dA2 : mEq (dagger (IT5.Am 2)) (IT5.Am 2) := it6_front_hyp_insts.2.2.1.1
  show mEq (dagger (mMul (IT5.Am 2) (IT5.Am 1))) _
  exact qb2l_mEq_trans (qb2l_dagger_mMul (IT5.Am 2) (IT5.Am 1))
    (qb2l_mEq_trans
      (qb2l_mMul_congr dA1 dA2)
      (qb2l_mEq_trans it6_A1A2_anti
        (qb2l_mScale_congr (bt3_gEq_refl _) (qb2l_mEq_refl _))))

/-- The dagger of `W₁ = A₂A₁A₀` is `W₂ = A₀A₁A₂`. -/
theorem it6_dagger_W1 : mEq (dagger it6_W1) it6_W2 := by
  have dA0 : mEq (dagger (IT5.Am 0)) (IT5.Am 0) := it6_front_hyp_insts.1.1
  have dA1 : mEq (dagger (IT5.Am 1)) (IT5.Am 1) := it6_front_hyp_insts.2.1.1
  have dA2 : mEq (dagger (IT5.Am 2)) (IT5.Am 2) := it6_front_hyp_insts.2.2.1.1
  -- dagger ((A₂A₁)A₀) = A₀† (A₂A₁)† = A₀ (A₁† A₂†) = A₀ (A₁ A₂) = (A₀A₁)A₂
  exact qb2l_mEq_trans (qb2l_dagger_mMul (mMul (IT5.Am 2) (IT5.Am 1)) (IT5.Am 0))
    (qb2l_mEq_trans
      (qb2l_mMul_congr dA0
        (qb2l_dagger_mMul (IT5.Am 2) (IT5.Am 1)))
      (qb2l_mEq_trans
        (qb2l_mMul_congr (qb2l_mEq_refl (IT5.Am 0)) (qb2l_mMul_congr dA1 dA2))
        (qb2l_mEq_symm
          (qb2l_mMul_assoc (IT5.Am 0) (IT5.Am 1) (IT5.Am 2)))))



/-! ## K. trace infrastructure for the 3D split-step: cyclicity, dagger, collapses -/

/-- `gOfRat 0` is the Gaussian zero. -/
theorem it6_gOfRat_zero : gEq (gOfRat qZero) gZero :=
  (qb2_gEq_gOfRat_zero (a := qZero)).mpr (qEq_refl qZero)

/-- A foldr-addition equals the mapped foldr-addition. -/
theorem it6_foldr_map (L : List (Fin 8)) (h : Fin 8 → GaussianRat) :
    gEq (L.foldr (fun x acc => gAdd (h x) acc) gZero)
        ((L.map h).foldr (fun x acc => gAdd x acc) gZero) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih => exact bt3_gAdd_congr (bt3_gEq_refl _) ih

/-- Swap the order of a double foldr-sum over two `Fin 8` index lists. -/
theorem it6_foldr_swap (L M : List (Fin 8)) (f : Fin 8 → Fin 8 → GaussianRat) :
    gEq (L.foldr (fun i acc => gAdd (M.foldr (fun k acc' => gAdd (f i k) acc') gZero) acc) gZero)
        (M.foldr (fun k acc => gAdd (L.foldr (fun i acc' => gAdd (f i k) acc') gZero) acc) gZero) := by
  induction L with
  | nil => exact bt3_gEq_symm (it6_foldr_zero8 M)
  | cons x xs ih =>
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih) ?_
    exact bt3_gEq_symm
      (it6_foldr_distrib M (fun k => f x k)
        (fun k => xs.foldr (fun i acc' => gAdd (f i k) acc') gZero))

/-- Cyclicity of the trace in two factors. -/
theorem it6_mTr_comm (A B : GMat 8) : gEq (mTr (mMul A B)) (mTr (mMul B A)) := by
  unfold mTr mMul
  refine bt3_gEq_trans
    (it6_foldr_swap (List.finRange 8) (List.finRange 8)
      (fun i k => gMul (A i k) (B k i))) ?_
  exact it6_foldr_congr
    (fun k => it6_foldr_congr (fun i => bt3_gMul_comm_l (A i k) (B k i)))

/-- Cyclicity of the trace in three factors. -/
theorem it6_mTr_cyc3 (A B C : GMat 8) :
    gEq (mTr (mMul (mMul A B) C)) (mTr (mMul (mMul B C) A)) :=
  bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_assoc A B C))
    (it6_mTr_comm A (mMul B C))

/-- The trace of a dagger is the conjugate of the trace. -/
theorem it6_mTr_dagger (A : GMat 8) : gEq (mTr (dagger A)) (gConj (mTr A)) := by
  have h1 : gEq (mTr (dagger A))
      (((List.finRange 8).map (fun i => gConj (A i i))).foldr
        (fun x acc => gAdd x acc) gZero) := by
    unfold mTr dagger
    exact it6_foldr_map (List.finRange 8) (fun i => gConj (A i i))
  have h2 : gEq (gConj (mTr A))
      (((List.finRange 8).map (fun i => gConj (A i i))).foldr
        (fun x acc => gAdd x acc) gZero) := by
    unfold mTr
    refine bt3_gEq_trans (qb2l_gConj_congr (it6_foldr_map (List.finRange 8) (fun i => A i i))) ?_
    refine bt3_gEq_trans (qb2l_gConj_gsum (List.finRange 8) (fun i => A i i)) ?_
    exact bt3_gEq_symm (it6_foldr_map (List.finRange 8) (fun i => gConj (A i i)))
  exact bt3_gEq_trans h1 (bt3_gEq_symm h2)

/-- A scalar times `gOfRat 0` is the Gaussian zero. -/
theorem it6_mul_gOfRat_zero (k : GaussianRat) : gEq (gMul k (gOfRat qZero)) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl k) it6_gOfRat_zero) (bt3_gMul_zero_r k)

/-- Collapse the eight-summand tree when only the first summand survives. -/
theorem it6_gadd8_collapse {a b c d e f g h : GaussianRat}
    (hb : gEq b gZero) (hc : gEq c gZero) (hd : gEq d gZero)
    (he : gEq e gZero) (hf : gEq f gZero) (hg : gEq g gZero) (hh : gEq h gZero) :
    gEq (gAdd (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd e f) (gAdd g h))) a := by
  have hEF : gEq (gAdd e f) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr he hf) (bt3_gAdd_zero_r gZero)
  have hGH : gEq (gAdd g h) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hg hh) (bt3_gAdd_zero_r gZero)
  have hRIGHT : gEq (gAdd (gAdd e f) (gAdd g h)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hEF hGH) (bt3_gAdd_zero_r gZero)
  have hAB : gEq (gAdd a b) a :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) hb) (bt3_gAdd_zero_r a)
  have hCD : gEq (gAdd c d) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hc hd) (bt3_gAdd_zero_r gZero)
  have hLEFT : gEq (gAdd (gAdd a b) (gAdd c d)) a :=
    bt3_gEq_trans (bt3_gAdd_congr hAB hCD) (bt3_gAdd_zero_r a)
  exact bt3_gEq_trans (bt3_gAdd_congr hLEFT hRIGHT) (bt3_gAdd_zero_r a)

/-- Collapse the eight-summand tree when only the last summand survives. -/
theorem it6_gadd8_collapse_r {a b c d e f g h : GaussianRat}
    (ha : gEq a gZero) (hb : gEq b gZero) (hc : gEq c gZero) (hd : gEq d gZero)
    (he : gEq e gZero) (hf : gEq f gZero) (hg : gEq g gZero) :
    gEq (gAdd (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd e f) (gAdd g h))) h := by
  have hAB : gEq (gAdd a b) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr ha hb) (bt3_gAdd_zero_r gZero)
  have hCD : gEq (gAdd c d) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hc hd) (bt3_gAdd_zero_r gZero)
  have hEF : gEq (gAdd e f) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr he hf) (bt3_gAdd_zero_r gZero)
  have hGH : gEq (gAdd g h) h :=
    bt3_gEq_trans (bt3_gAdd_congr hg (bt3_gEq_refl h)) (bt3_gAdd_zero_l h)
  have hRIGHT : gEq (gAdd (gAdd e f) (gAdd g h)) h :=
    bt3_gEq_trans (bt3_gAdd_congr hEF hGH) (bt3_gAdd_zero_l h)
  have hLEFT : gEq (gAdd (gAdd a b) (gAdd c d)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr hAB hCD) (bt3_gAdd_zero_r gZero)
  exact bt3_gEq_trans (bt3_gAdd_congr hLEFT hRIGHT) (bt3_gAdd_zero_l h)

/-- Collapse the eight-summand tree when every summand is zero. -/
theorem it6_gadd8_zero {a b c d e f g h : GaussianRat}
    (ha : gEq a gZero) (hb : gEq b gZero) (hc : gEq c gZero) (hd : gEq d gZero)
    (he : gEq e gZero) (hf : gEq f gZero) (hg : gEq g gZero) (hh : gEq h gZero) :
    gEq (gAdd (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd e f) (gAdd g h))) gZero :=
  bt3_gEq_trans (it6_gadd8_collapse hb hc hd he hf hg hh) ha

/-- Fold a product of two `gOfRat` shares into one. -/
theorem it6_gfold_mul {a b : RatV3} {x y : GaussianRat}
    (hx : gEq x (gOfRat a)) (hy : gEq y (gOfRat b)) :
    gEq (gMul x y) (gOfRat (qMul a b)) :=
  bt3_gEq_trans (bt3_gMul_congr hx hy) (qb2_gMul_gOfRat a b)

/-- Fold a sum of two `gOfRat` shares into one. -/
theorem it6_gfold_add {a b : RatV3} {x y : GaussianRat}
    (hx : gEq x (gOfRat a)) (hy : gEq y (gOfRat b)) :
    gEq (gAdd x y) (gOfRat (qAdd a b)) :=
  bt3_gEq_trans (bt3_gAdd_congr hx hy) (gadd_ofRat a b)

/-- `PL` and `PR` are Hermitian. -/
theorem it6_PLPR_herm :
    mEq (dagger IT5.PLm) IT5.PLm ∧ mEq (dagger IT5.PRm) IT5.PRm := by
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.I8m; try unfold IT5.G5m
  try unfold IT5.p3m; try unfold IT5.i2
  try unfold dagger; try unfold mScale; try unfold mAdd; try unfold mSub
  try unfold mOne; try unfold mZero
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold gHalf; try unfold qHalf; try unfold mEq; try unfold gEq; try unfold gMul
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-- `PL` and `PR` commute with both isospin projectors. -/
theorem it6_PLPR_commP :
    mEq (mMul IT5.PLm IT5.PUp) (mMul IT5.PUp IT5.PLm) ∧
    mEq (mMul IT5.PLm IT5.PDn) (mMul IT5.PDn IT5.PLm) ∧
    mEq (mMul IT5.PRm IT5.PUp) (mMul IT5.PUp IT5.PRm) ∧
    mEq (mMul IT5.PRm IT5.PDn) (mMul IT5.PDn IT5.PRm) := by
  try unfold IT5.PLm; try unfold IT5.PRm; try unfold IT5.PUp; try unfold IT5.PDn
  try unfold IT5.I8m; try unfold IT5.G5m; try unfold IT5.E00; try unfold IT5.E11
  try unfold IT5.p3m; try unfold IT5.i2
  try unfold mMul; try unfold mScale; try unfold mAdd; try unfold mSub
  try unfold mOne; try unfold mZero
  try unfold AT1.kron42; try unfold kron; try unfold ki4; try unfold kj4
  try unfold AT1.ki42; try unfold AT1.kj42
  try unfold sigma; try unfold sigma0; try unfold sigma1; try unfold sigma2; try unfold sigma3
  try unfold gHalf; try unfold qHalf; try unfold mEq; try unfold gEq; try unfold gMul
  try unfold gOne; try unfold gZero; try unfold gNeg; try unfold gConj; try unfold gOfRat
  try unfold qEq; try unfold qAdd; try unfold qMul; try unfold qOfInt; try unfold qZero; try unfold qOne
  decide

/-- For Hermitian, commuting `P` and `V`, the dagger sandwich trace equals the
conjugate of the forward sandwich trace. -/
theorem it6_dagger_trace_swap (P V U : GMat 8)
    (hPV : mEq (mMul V P) (mMul P V))
    (hPd : mEq (dagger P) P)
    (hVd : mEq (dagger V) V) :
    gEq (mTr (mMul (mMul P (dagger U)) V))
        (gConj (mTr (mMul (mMul P U) V))) := by
  -- tr(P·U†·V) = tr(U†·V·P)
  have h1 : gEq (mTr (mMul (mMul P (dagger U)) V))
      (mTr (mMul (mMul (dagger U) V) P)) := it6_mTr_cyc3 P (dagger U) V
  -- tr(U†·V·P) = tr(U†·P·V)
  have h2 : gEq (mTr (mMul (mMul (dagger U) V) P))
      (mTr (mMul (mMul (dagger U) P) V)) :=
    it6_mTr_congr
      (qb2l_mEq_trans (qb2l_mMul_assoc (dagger U) V P)
        (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) hPV)
          (qb2l_mEq_symm (qb2l_mMul_assoc (dagger U) P V))))
  -- tr(U†·P·V) = tr(dagger(P·V·U))
  have h3 : mEq (dagger (mMul (mMul P V) U)) (mMul (mMul (dagger U) P) V) :=
    qb2l_mEq_trans (qb2l_dagger_mMul (mMul P V) U)
      (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_dagger_mMul P V))
        (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mMul_congr hVd hPd))
          (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) hPV)
            (qb2l_mEq_symm (qb2l_mMul_assoc (dagger U) P V)))))
  -- tr(dagger(P·V·U)) = gConj(tr(P·V·U))
  have h4 : gEq (mTr (mMul (mMul (dagger U) P) V))
      (gConj (mTr (mMul (mMul P V) U))) :=
    bt3_gEq_trans (it6_mTr_congr (qb2l_mEq_symm h3))
      (it6_mTr_dagger (mMul (mMul P V) U))
  -- tr(P·V·U) = tr(P·U·V)
  have h5 : gEq (mTr (mMul (mMul P V) U)) (mTr (mMul (mMul P U) V)) :=
    bt3_gEq_trans (it6_mTr_cyc3 P V U)
      (bt3_gEq_trans (it6_mTr_cyc3 V U P)
        (bt3_gEq_trans
          (it6_mTr_congr
            (qb2l_mEq_trans (qb2l_mMul_assoc U P V)
              (qb2l_mEq_trans (qb2l_mMul_congr (qb2l_mEq_refl _) (qb2l_mEq_symm hPV))
                (qb2l_mEq_symm (qb2l_mMul_assoc U V P)))))
          (bt3_gEq_trans (it6_mTr_cyc3 U V P) (it6_mTr_cyc3 V P U))))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h4 (qb2l_gConj_congr h5)))

/-- Four conjugate-imaginary shift factors collapse to `+1`:
`(-i·a)·((-i·b)·((-i·c)·(-i·d)))·t = t·(a·(b·(c·d)))`. -/
theorem it6_negi4_collapse (a b c d : RatV3) (t : GaussianRat) :
    gEq (gMul (gNeg (gMul gI (gOfRat a)))
          (gMul (gMul (gNeg (gMul gI (gOfRat b)))
                      (gMul (gNeg (gMul gI (gOfRat c)))
                            (gNeg (gMul gI (gOfRat d)))))
               t))
        (gMul t (gMul (gOfRat a) (gMul (gOfRat b) (gMul (gOfRat c) (gOfRat d))))) := by
  have h1 : gEq (gMul (gNeg (gMul gI (gOfRat a)))
          (gMul (gMul (gNeg (gMul gI (gOfRat b)))
                      (gMul (gNeg (gMul gI (gOfRat c)))
                            (gNeg (gMul gI (gOfRat d))))) t))
      (gMul (gMul (gMul (gNeg (gMul gI (gOfRat a))) (gNeg (gMul gI (gOfRat b))))
              (gMul (gNeg (gMul gI (gOfRat c))) (gNeg (gMul gI (gOfRat d))))) t) :=
    gRing_eq (fun i => if i = 0 then gNeg (gMul gI (gOfRat a))
                else if i = 1 then gNeg (gMul gI (gOfRat b))
                else if i = 2 then gNeg (gMul gI (gOfRat c))
                else if i = 3 then gNeg (gMul gI (gOfRat d))
                else t)
      (RExpr.mul (RExpr.var 0)
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
          (RExpr.var 4)))
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
              (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.var 4))
      rfl
  have h2 : gEq (gMul (gNeg (gMul gI (gOfRat a))) (gNeg (gMul gI (gOfRat b))))
      (gNeg (gMul (gOfRat a) (gOfRat b))) := by
    have p : gEq (gMul (gNeg (gMul gI (gOfRat a))) (gNeg (gMul gI (gOfRat b))))
        (gMul (gMul gI gI) (gMul (gOfRat a) (gOfRat b))) :=
      gRing_eq (fun i => if i = 0 then gI else if i = 1 then gOfRat a else gOfRat b)
        (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
          (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 2))))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        rfl
    have q : gEq (gMul (gMul gI gI) (gMul (gOfRat a) (gOfRat b)))
        (gNeg (gMul (gOfRat a) (gOfRat b))) :=
      bt3_gEq_trans (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gMul_neg_one_l (gMul (gOfRat a) (gOfRat b)))
    exact bt3_gEq_trans p q
  have h3 : gEq (gMul (gNeg (gMul gI (gOfRat c))) (gNeg (gMul gI (gOfRat d))))
      (gNeg (gMul (gOfRat c) (gOfRat d))) := by
    have p : gEq (gMul (gNeg (gMul gI (gOfRat c))) (gNeg (gMul gI (gOfRat d))))
        (gMul (gMul gI gI) (gMul (gOfRat c) (gOfRat d))) :=
      gRing_eq (fun i => if i = 0 then gI else if i = 1 then gOfRat c else gOfRat d)
        (RExpr.mul (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
          (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 2))))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        rfl
    have q : gEq (gMul (gMul gI gI) (gMul (gOfRat c) (gOfRat d)))
        (gNeg (gMul (gOfRat c) (gOfRat d))) :=
      bt3_gEq_trans (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gMul_neg_one_l (gMul (gOfRat c) (gOfRat d)))
    exact bt3_gEq_trans p q
  have h4 : gEq (gMul (gNeg (gMul (gOfRat a) (gOfRat b)))
              (gNeg (gMul (gOfRat c) (gOfRat d))))
      (gMul (gMul (gOfRat a) (gOfRat b)) (gMul (gOfRat c) (gOfRat d))) :=
    gRing_eq (fun i => if i = 0 then gMul (gOfRat a) (gOfRat b)
                else gMul (gOfRat c) (gOfRat d))
      (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1)))
      (RExpr.mul (RExpr.var 0) (RExpr.var 1))
      rfl
  have h5 : gEq (gMul (gMul (gMul (gOfRat a) (gOfRat b)) (gMul (gOfRat c) (gOfRat d))) t)
      (gMul t (gMul (gOfRat a) (gMul (gOfRat b) (gMul (gOfRat c) (gOfRat d))))) :=
    gRing_eq (fun i => if i = 0 then gOfRat a else if i = 1 then gOfRat b
                else if i = 2 then gOfRat c else if i = 3 then gOfRat d else t)
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
              (RExpr.mul (RExpr.var 2) (RExpr.var 3))) (RExpr.var 4))
      (RExpr.mul (RExpr.var 4)
        (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1)
              (RExpr.mul (RExpr.var 2) (RExpr.var 3)))))
      rfl
  exact bt3_gEq_trans h1
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_congr h2 h3) (bt3_gEq_refl _))
      (bt3_gEq_trans (bt3_gMul_congr h4 (bt3_gEq_refl _)) h5))

/-- The plain-imaginary twin of `it6_negi4_collapse`:
`(i·a)·((i·b)·((i·c)·(i·d)))·t = t·(a·(b·(c·d)))`. -/
theorem it6_negi4_collapse_pos (a b c d : RatV3) (t : GaussianRat) :
    gEq (gMul (gMul gI (gOfRat a))
          (gMul (gMul (gMul gI (gOfRat b))
                      (gMul (gMul gI (gOfRat c))
                            (gMul gI (gOfRat d))))
               t))
        (gMul t (gMul (gOfRat a) (gMul (gOfRat b) (gMul (gOfRat c) (gOfRat d))))) := by
  have h1 : gEq (gMul (gMul gI (gOfRat a))
          (gMul (gMul (gMul gI (gOfRat b))
                      (gMul (gMul gI (gOfRat c))
                            (gMul gI (gOfRat d)))) t))
      (gMul (gMul (gMul (gMul gI (gOfRat a)) (gMul gI (gOfRat b)))
              (gMul (gMul gI (gOfRat c)) (gMul gI (gOfRat d)))) t) :=
    gRing_eq (fun i => if i = 0 then gMul gI (gOfRat a)
                else if i = 1 then gMul gI (gOfRat b)
                else if i = 2 then gMul gI (gOfRat c)
                else if i = 3 then gMul gI (gOfRat d)
                else t)
      (RExpr.mul (RExpr.var 0)
        (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
          (RExpr.var 4)))
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
              (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.var 4))
      rfl
  have h2 : gEq (gMul (gMul gI (gOfRat a)) (gMul gI (gOfRat b)))
      (gNeg (gMul (gOfRat a) (gOfRat b))) :=
    bt3_gEq_trans
      (gRing_eq (fun i => if i = 0 then gI else if i = 1 then gOfRat a else gOfRat b)
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
          (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        rfl)
      (bt3_gEq_trans (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gMul_neg_one_l (gMul (gOfRat a) (gOfRat b))))
  have h3 : gEq (gMul (gMul gI (gOfRat c)) (gMul gI (gOfRat d)))
      (gNeg (gMul (gOfRat c) (gOfRat d))) :=
    bt3_gEq_trans
      (gRing_eq (fun i => if i = 0 then gI else if i = 1 then gOfRat c else gOfRat d)
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
          (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
          (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        rfl)
      (bt3_gEq_trans (bt3_gMul_congr qb2l_gMul_gI_sq (bt3_gEq_refl _))
        (bt3_gMul_neg_one_l (gMul (gOfRat c) (gOfRat d))))
  have h4 : gEq (gMul (gNeg (gMul (gOfRat a) (gOfRat b)))
              (gNeg (gMul (gOfRat c) (gOfRat d))))
      (gMul (gMul (gOfRat a) (gOfRat b)) (gMul (gOfRat c) (gOfRat d))) :=
    gRing_eq (fun i => if i = 0 then gMul (gOfRat a) (gOfRat b)
                else gMul (gOfRat c) (gOfRat d))
      (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1)))
      (RExpr.mul (RExpr.var 0) (RExpr.var 1))
      rfl
  have h5 : gEq (gMul (gMul (gMul (gOfRat a) (gOfRat b)) (gMul (gOfRat c) (gOfRat d))) t)
      (gMul t (gMul (gOfRat a) (gMul (gOfRat b) (gMul (gOfRat c) (gOfRat d))))) :=
    gRing_eq (fun i => if i = 0 then gOfRat a else if i = 1 then gOfRat b
                else if i = 2 then gOfRat c else if i = 3 then gOfRat d else t)
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
              (RExpr.mul (RExpr.var 2) (RExpr.var 3))) (RExpr.var 4))
      (RExpr.mul (RExpr.var 4)
        (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1)
              (RExpr.mul (RExpr.var 2) (RExpr.var 3)))))
      rfl
  exact bt3_gEq_trans h1
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gMul_congr h2 h3) (bt3_gEq_refl _))
      (bt3_gEq_trans (bt3_gMul_congr h4 (bt3_gEq_refl _)) h5))

/-- Pull a scalar out of the right factor of a matrix product. -/
theorem it6_mScale_mMul_l (b : GaussianRat) (A B : GMat 8) :
    mEq (mMul A (mScale b B)) (mScale b (mMul A B)) :=
  qb2l_mEq_trans (qb2l_mEq_symm (qb2l_mMul_congr (qb2l_mScale_one A) (qb2l_mEq_refl _)))
    (qb2l_mEq_trans (qb2l_mScale_mMul gOne b A B)
      (qb2l_mScale_congr (bt3_gMul_one_l b) (qb2l_mEq_refl _)))

/-- The trace of `P·W'·V` through the eight-word expansion of the triple
shift, given the eight slot traces of `P·Y·V`. -/
theorem it6_W_slotP (c1 s1 c2 s2 c3 s3 : RatV3) (P V : GMat 8)
    (t1 t2 t3 t4 t5 t6 t7 t8 : GaussianRat)
    (h1 : gEq (mTr (mMul (mMul P IT5.I8m) V)) t1)
    (h2 : gEq (mTr (mMul (mMul P (IT5.Am 2)) V)) t2)
    (h3 : gEq (mTr (mMul (mMul P (IT5.Am 0)) V)) t3)
    (h4 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 2) (IT5.Am 0))) V)) t4)
    (h5 : gEq (mTr (mMul (mMul P (IT5.Am 1)) V)) t5)
    (h6 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 2) (IT5.Am 1))) V)) t6)
    (h7 : gEq (mTr (mMul (mMul P (mMul (IT5.Am 1) (IT5.Am 0))) V)) t7)
    (h8 : gEq (mTr (mMul (mMul P it6_W1) V)) t8) :
    gEq (mTr (mMul (mMul P
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1))) V))
      (gAdd (gAdd (gAdd
              (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) t1)
              (gMul (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gOfRat c1))) t2))
            (gAdd
              (gMul (gMul (gOfRat c3)
                        (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) t3)
              (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                        (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) t4)))
          (gAdd
            (gAdd
              (gMul (gMul (gOfRat c3)
                        (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) t5)
              (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                        (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) t6))
            (gAdd
              (gMul (gMul (gOfRat c3)
                        (gMul (gNeg (gMul gI (gOfRat s2)))
                              (gNeg (gMul gI (gOfRat s1))))) t7)
              (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                        (gMul (gNeg (gMul gI (gOfRat s2)))
                              (gNeg (gMul gI (gOfRat s1))))) t8)))) := by
  have htree : gEq (mTr (mMul (mMul P
              (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                    (shift8 (IT5.Am 0) c1 s1))) V))
      (mTr (mMul (mMul P
          (mAdd (mAdd (mAdd (mScale (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) IT5.I8m)
                         (mScale (gMul (gNeg (gMul gI (gOfRat s3)))
                                   (gMul (gOfRat c2) (gOfRat c1))) (IT5.Am 2)))
                    (mAdd (mScale (gMul (gOfRat c3)
                               (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1))))) (IT5.Am 0))
                          (mScale (gMul (gNeg (gMul gI (gOfRat s3)))
                                   (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))))
                            (mMul (IT5.Am 2) (IT5.Am 0)))))
                  (mAdd (mAdd (mScale (gMul (gOfRat c3)
                                  (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1))) (IT5.Am 1))
                          (mScale (gMul (gNeg (gMul gI (gOfRat s3)))
                                   (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)))
                            (mMul (IT5.Am 2) (IT5.Am 1))))
                    (mAdd (mScale (gMul (gOfRat c3)
                               (gMul (gNeg (gMul gI (gOfRat s2)))
                                     (gNeg (gMul gI (gOfRat s1)))))
                           (mMul (IT5.Am 1) (IT5.Am 0)))
                          (mScale (gMul (gNeg (gMul gI (gOfRat s3)))
                                   (gMul (gNeg (gMul gI (gOfRat s2)))
                                         (gNeg (gMul gI (gOfRat s1)))))
                            it6_W1))))) V)) :=
    it6_mTr_congr
      (qb2l_mMul_congr
        (qb2l_mMul_congr (qb2l_mEq_refl _) (it6_S3S2S1_expand c1 s1 c2 s2 c3 s3))
        (qb2l_mEq_refl _))
  exact bt3_gEq_trans htree
    (it6_mTr_tree8 P V
      (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
      (gMul (gNeg (gMul gI (gOfRat s3))) (gMul (gOfRat c2) (gOfRat c1)))
      (gMul (gOfRat c3) (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))))
      (gMul (gNeg (gMul gI (gOfRat s3)))
        (gMul (gOfRat c2) (gNeg (gMul gI (gOfRat s1)))))
      (gMul (gOfRat c3) (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)))
      (gMul (gNeg (gMul gI (gOfRat s3)))
        (gMul (gNeg (gMul gI (gOfRat s2))) (gOfRat c1)))
      (gMul (gOfRat c3)
        (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
      (gMul (gNeg (gMul gI (gOfRat s3)))
        (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
      t1 t2 t3 t4 t5 t6 t7 t8 h1 h2 h3 h4 h5 h6 h7 h8)

/-- Conjunct 3: the trace of the 3D split step. -/
theorem it6_c3 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (mTr (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))
        (gOfRat (qMul (qOfInt 4)
          (qMul (qMul (qMul c1 c2) c3) (qAdd Cu Cd)))) := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15,
          i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30,
          i31⟩ := it6_trI8
  -- the four slot traces of the triple shift
  have hPU : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PUp))
      (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
        (gOfRat (qOfInt 4))) := by
    have hI8 : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
            (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PUp))
        (mTr (mMul (mMul IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1))) IT5.PUp)) :=
      bt3_gEq_symm (it6_mTr_congr
        (qb2l_mEq_trans (qb2l_mMul_assoc IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)) IT5.PUp)
          (it6_I8m_mul_l (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
                    (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PUp))))
    exact bt3_gEq_trans hI8
      (bt3_gEq_trans
        (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.I8m IT5.PUp
          (gOfRat (qOfInt 4)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          i0 i4 i8 i12 i16 i20 i24 i28)
        (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)))
  have hPD : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PDn))
      (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
        (gOfRat (qOfInt 4))) := by
    have hI8 : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
            (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PDn))
        (mTr (mMul (mMul IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1))) IT5.PDn)) :=
      bt3_gEq_symm (it6_mTr_congr
        (qb2l_mEq_trans (qb2l_mMul_assoc IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)) IT5.PDn)
          (it6_I8m_mul_l (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
                    (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.PDn))))
    exact bt3_gEq_trans hI8
      (bt3_gEq_trans
        (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.I8m IT5.PDn
          (gOfRat (qOfInt 4)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          i1 i5 i9 i13 i17 i21 i25 i29)
        (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)))
  have hBU : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BUp)) gZero := by
    have hI8 : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
            (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BUp))
        (mTr (mMul (mMul IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1))) IT5.BUp)) :=
      bt3_gEq_symm (it6_mTr_congr
        (qb2l_mEq_trans (qb2l_mMul_assoc IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)) IT5.BUp)
          (it6_I8m_mul_l (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
                    (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BUp))))
    exact bt3_gEq_trans hI8
      (bt3_gEq_trans
        (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.I8m IT5.BUp
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          i2 i6 i10 i14 i18 i22 i26 i30)
        (it6_gadd8_zero (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _)))
  have hBD : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BDn)) gZero := by
    have hI8 : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
            (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BDn))
        (mTr (mMul (mMul IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1))) IT5.BDn)) :=
      bt3_gEq_symm (it6_mTr_congr
        (qb2l_mEq_trans (qb2l_mMul_assoc IT5.I8m
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)) IT5.BDn)
          (it6_I8m_mul_l (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
                    (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1)) IT5.BDn))))
    exact bt3_gEq_trans hI8
      (bt3_gEq_trans
        (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.I8m IT5.BDn
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
          i3 i7 i11 i15 i19 i23 i27 i31)
        (it6_gadd8_zero (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
          (it6_mul_gOfRat_zero _)))
  -- assemble through the coin
  have hCU := it6_mTr_word_C8b
    (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
      (shift8 (IT5.Am 0) c1 s1))
    Cu Su Cd Sd
    (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) (gOfRat (qOfInt 4)))
    gZero
    (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1))) (gOfRat (qOfInt 4)))
    gZero
    hPU hBU hPD hBD
  have hCUz : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1))
        (C8 Cu Su Cd Sd)))
      (gAdd
        (gMul (gOfRat Cu)
          (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
            (gOfRat (qOfInt 4))))
        (gMul (gOfRat Cd)
          (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
            (gOfRat (qOfInt 4))))) :=
    bt3_gEq_trans hCU
      (bt3_gAdd_congr
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gMul_zero_r _))
          (bt3_gAdd_zero_r _))
        (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gMul_zero_r _))
          (bt3_gAdd_zero_r _)))
  -- fold to a single `gOfRat` share
  have hk1 : gEq (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
      (gOfRat (qMul c3 (qMul c2 c1))) :=
    it6_gfold_mul (bt3_gEq_refl _)
      (it6_gfold_mul (bt3_gEq_refl _) (bt3_gEq_refl _))
  have ha : gEq (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
      (gOfRat (qOfInt 4)))
      (gOfRat (qMul (qMul c3 (qMul c2 c1)) (qOfInt 4))) :=
    it6_gfold_mul hk1 (bt3_gEq_refl _)
  have hCUf : gEq (mTr (mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3)
          (shift8 (IT5.Am 1) c2 s2)) (shift8 (IT5.Am 0) c1 s1))
        (C8 Cu Su Cd Sd)))
      (gOfRat (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 4)))
                   (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 4))))) :=
    bt3_gEq_trans hCUz
      (it6_gfold_add (it6_gfold_mul (bt3_gEq_refl _) ha)
        (it6_gfold_mul (bt3_gEq_refl _) ha))
  have hq : qEq (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 4)))
        (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 4))))
      (qMul (qOfInt 4) (qMul (qMul (qMul c1 c2) c3) (qAdd Cu Cd))) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then c2 else if i = 2 then c3
                else if i = 3 then Cu else Cd)
      (RExpr.add (RExpr.mul (RExpr.var 3)
          (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
            (RExpr.const 4)))
        (RExpr.mul (RExpr.var 4)
          (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 1) (RExpr.var 0)))
            (RExpr.const 4))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
          (RExpr.add (RExpr.var 3) (RExpr.var 4))))
      rfl
  exact bt3_gEq_trans hCUf (qb2_gOfRat_congr hq)
/-- The eight single-word slot traces of the triple shift against `PL` and
`PR`: against the identity projector only the identity word survives (value
two), and against the mass-insertion spinors only the triple word `W1`
survives (value minus or plus two by handedness). -/
theorem it6_slot_table (c1 s1 c2 s2 c3 s3 : RatV3) :
    (gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PUp))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2)))) ∧
    (gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BUp))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gNeg (gOfRat (qOfInt 2))))) ∧
    (gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PDn))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2)))) ∧
    (gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BDn))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gNeg (gOfRat (qOfInt 2))))) ∧
    (gEq (mTr (mMul (mMul IT5.PRm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PUp))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2)))) ∧
    (gEq (mTr (mMul (mMul IT5.PRm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BUp))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gOfRat (qOfInt 2)))) ∧
    (gEq (mTr (mMul (mMul IT5.PRm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PDn))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2)))) ∧
    (gEq (mTr (mMul (mMul IT5.PRm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BDn))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gOfRat (qOfInt 2)))) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
          p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29,
          p30, p31, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13,
          q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27,
          q28, q29, q30, q31⟩ := it6_trace_chiral
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PLm IT5.PUp
        (gOfRat (qOfInt 2)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        p0 p4 p12 p20 p8 p16 p24 p28)
      (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PLm IT5.BUp
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gNeg (gOfRat (qOfInt 2)))
        p2 p6 p14 p22 p10 p18 p26 p30)
      (it6_gadd8_collapse_r (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PLm IT5.PDn
        (gOfRat (qOfInt 2)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        p1 p5 p13 p21 p9 p17 p25 p29)
      (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PLm IT5.BDn
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gNeg (gOfRat (qOfInt 2)))
        p3 p7 p15 p23 p11 p19 p27 p31)
      (it6_gadd8_collapse_r (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PRm IT5.PUp
        (gOfRat (qOfInt 2)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        q0 q4 q12 q20 q8 q16 q24 q28)
      (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PRm IT5.BUp
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat (qOfInt 2))
        q2 q6 q14 q22 q10 q18 q26 q30)
      (it6_gadd8_collapse_r (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PRm IT5.PDn
        (gOfRat (qOfInt 2)) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        q1 q5 q13 q21 q9 q17 q25 q29)
      (it6_gadd8_collapse (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
  · exact bt3_gEq_trans
      (it6_W_slotP c1 s1 c2 s2 c3 s3 IT5.PRm IT5.BDn
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat qZero)
        (gOfRat qZero) (gOfRat qZero) (gOfRat qZero) (gOfRat (qOfInt 2))
        q3 q7 q15 q23 q11 q19 q27 q31)
      (it6_gadd8_collapse_r (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _)
        (it6_mul_gOfRat_zero _) (it6_mul_gOfRat_zero _))
/-- Re-associate `P·(W·Coin)·V` to `(P·W)·(Coin·V)` and absorb the coin
through the supplied absorption identity. -/
theorem it6_coin_reassoc (P W V A B : GMat 8) (k k' : GaussianRat) (Coin : GMat 8)
    (habs : mEq (mMul Coin V) (mAdd (mScale k A) (mScale k' B))) :
    mEq (mMul (mMul P (mMul W Coin)) V)
      (mMul (mMul P W) (mAdd (mScale k A) (mScale k' B))) := by
  have h1 : mEq (mMul P (mMul W Coin)) (mMul (mMul P W) Coin) :=
    qb2l_mEq_symm (qb2l_mMul_assoc P W Coin)
  have h2 : mEq (mMul (mMul (mMul P W) Coin) V) (mMul (mMul P W) (mMul Coin V)) :=
    qb2l_mMul_assoc _ _ _
  have h3 : mEq (mMul (mMul P W) (mMul Coin V))
      (mMul (mMul P W) (mAdd (mScale k A) (mScale k' B))) :=
    qb2l_mMul_congr (qb2l_mEq_refl _) habs
  exact qb2l_mEq_trans (qb2l_mEq_trans (qb2l_mMul_congr h1 (qb2l_mEq_refl V)) h2) h3

/-- Trace of `P·W·(k·V + k'·V')` splits into the two scaled slot traces. -/
theorem it6_coin_dist (P W V V' : GMat 8) (k k' : GaussianRat) :
    gEq (mTr (mMul (mMul P W) (mAdd (mScale k V) (mScale k' V'))))
      (gAdd (gMul k (mTr (mMul (mMul P W) V)))
            (gMul k' (mTr (mMul (mMul P W) V')))) := by
  have hd : mEq (mMul (mMul P W) (mAdd (mScale k V) (mScale k' V')))
      (mAdd (mMul (mMul P W) (mScale k V)) (mMul (mMul P W) (mScale k' V'))) :=
    qb2l_mMul_add_r _ _ _
  have hs1 : gEq (mTr (mMul (mMul P W) (mScale k V)))
      (gMul k (mTr (mMul (mMul P W) V))) :=
    bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_scale_r k _ _)) (it6_mTr_scale k _)
  have hs2 : gEq (mTr (mMul (mMul P W) (mScale k' V')))
      (gMul k' (mTr (mMul (mMul P W) V'))) :=
    bt3_gEq_trans (it6_mTr_congr (qb2l_mMul_scale_r k' _ _)) (it6_mTr_scale k' _)
  exact bt3_gEq_trans (it6_mTr_congr hd)
    (bt3_gEq_trans (it6_mTr_add _ _) (bt3_gAdd_congr hs1 hs2))

/-- The forward chiral sandwich trace on the left projector, upper doublet. -/
theorem it6_c4_fwd (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3)
    (hPU : gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PUp))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2))))
    (hBU : gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BUp))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gNeg (gOfRat (qOfInt 2))))) :
    gEq (mTr (mMul (mMul IT5.PLm (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)) IT5.PUp))
      (gAdd (gMul (gOfRat Cu)
              (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
                (gOfRat (qOfInt 2))))
            (gMul (gNeg (gMul gI (gOfRat Su)))
              (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                      (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
                (gNeg (gOfRat (qOfInt 2)))))) :=
  bt3_gEq_trans (it6_mTr_congr
    (it6_coin_reassoc IT5.PLm
      (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
            (shift8 (IT5.Am 0) c1 s1))
      IT5.PUp IT5.PUp IT5.BUp (gOfRat Cu) (gNeg (gMul gI (gOfRat Su)))
      (C8 Cu Su Cd Sd) (it6_c8_PUp Cu Su Cd Sd)))
      (bt3_gEq_trans
        (it6_coin_dist IT5.PLm
          (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                (shift8 (IT5.Am 0) c1 s1))
          IT5.PUp IT5.BUp (gOfRat Cu) (gNeg (gMul gI (gOfRat Su))))
        (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) hPU)
          (bt3_gMul_congr (bt3_gEq_refl _) hBU)))

/-- A share that folds to a rational share is fixed by conjugation, and so is
the sum of two such shares. -/
theorem it6_double_conj (X Y : GaussianRat) (qX qY : RatV3)
    (hX : gEq X (gOfRat qX)) (hY : gEq Y (gOfRat qY)) :
    gEq (gConj (gAdd X Y)) (gAdd X Y) :=
  bt3_gEq_trans (qb2l_gConj_congr (it6_gfold_add hX hY))
    (bt3_gEq_trans (qb2l_gConj_gOfRat _) (bt3_gEq_symm (it6_gfold_add hX hY)))

/-- The doubled forward share folds to the double rational share. -/
theorem it6_double_fold (X Y : GaussianRat) (qX qY : RatV3)
    (hX : gEq X (gOfRat qX)) (hY : gEq Y (gOfRat qY)) :
    gEq (gAdd (gAdd X Y) (gAdd X Y))
      (gOfRat (qAdd (qAdd qX qY) (qAdd qX qY))) :=
  bt3_gEq_trans (bt3_gAdd_congr (it6_gfold_add hX hY) (it6_gfold_add hX hY))
    (it6_gfold_add (bt3_gEq_refl _) (bt3_gEq_refl _))

/-- The dagger sandwich trace is the conjugate of the forward one. -/
theorem it6_dagger_half (P V U : GMat 8) (hPV : mEq (mMul V P) (mMul P V))
    (hPd : mEq (dagger P) P) (hVd : mEq (dagger V) V) (Z : GaussianRat)
    (hT1 : gEq (mTr (mMul (mMul P U) V)) Z) :
    gEq (mTr (mMul (mMul P (dagger U)) V)) (gConj Z) :=
  bt3_gEq_trans
    (it6_dagger_trace_swap P V U hPV hPd hVd)
    (qb2l_gConj_congr hT1)

/-- The full sandwich trace adds the forward and dagger halves. -/
theorem it6_sandwich_sum (P U V : GMat 8) (Z : GaussianRat)
    (hT1 : gEq (mTr (mMul (mMul P U) V)) Z)
    (hT2 : gEq (mTr (mMul (mMul P (dagger U)) V)) (gConj Z))
    (hgc : gEq (gConj Z) Z) :
    gEq (mTr (mMul (mMul P (mAdd U (dagger U))) V)) (gAdd Z Z) := by
  have hd : mEq (mMul (mMul P (mAdd U (dagger U))) V)
      (mAdd (mMul (mMul P U) V) (mMul (mMul P (dagger U)) V)) :=
    qb2l_mEq_trans
      (qb2l_mMul_congr (qb2l_mMul_add_r P U (dagger U)) (qb2l_mEq_refl V))
      (qb2l_mMul_add_l _ _ _)
  exact bt3_gEq_trans (it6_mTr_congr hd)
    (bt3_gEq_trans (it6_mTr_add _ _)
      (bt3_gAdd_congr hT1 (bt3_gEq_trans hT2 hgc)))

/-- The identity-slot fold: the circle coefficient times two, as one share. -/
theorem it6_Afold (C c1 c2 c3 : RatV3) :
    gEq (gMul (gOfRat C)
          (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
            (gOfRat (qOfInt 2))))
      (gOfRat (qMul C (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))) :=
  it6_gfold_mul (bt3_gEq_refl _)
    (it6_gfold_mul
      (it6_gfold_mul (bt3_gEq_refl _) (it6_gfold_mul (bt3_gEq_refl _) (bt3_gEq_refl _)))
      (bt3_gEq_refl _))

/-- The triple-word fold with the left-handed (minus two) tail. -/
theorem it6_Bfold_neg (s1 s2 s3 S : RatV3) :
    gEq (gMul (gNeg (gMul gI (gOfRat S)))
          (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                  (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
            (gNeg (gOfRat (qOfInt 2)))))
      (gOfRat (qMul (qNeg (qOfInt 2)) (qMul S (qMul s3 (qMul s2 s1))))) :=
  bt3_gEq_trans (it6_negi4_collapse S s3 s2 s1 (gNeg (gOfRat (qOfInt 2))))
    (it6_gfold_mul (gneg_ofRat (qOfInt 2))
      (it6_gfold_mul (bt3_gEq_refl _)
        (it6_gfold_mul (bt3_gEq_refl _) (it6_gfold_mul (bt3_gEq_refl _) (bt3_gEq_refl _)))))

/-- The triple-word fold with the right-handed (plus two) tail. -/
theorem it6_Bfold_pos (s1 s2 s3 S : RatV3) :
    gEq (gMul (gNeg (gMul gI (gOfRat S)))
          (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                  (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
            (gOfRat (qOfInt 2))))
      (gOfRat (qMul (qOfInt 2) (qMul S (qMul s3 (qMul s2 s1))))) :=
  bt3_gEq_trans (it6_negi4_collapse S s3 s2 s1 (gOfRat (qOfInt 2)))
    (it6_gfold_mul (bt3_gEq_refl _)
      (it6_gfold_mul (bt3_gEq_refl _)
        (it6_gfold_mul (bt3_gEq_refl _) (it6_gfold_mul (bt3_gEq_refl _) (bt3_gEq_refl _)))))

/-- The full chiral sandwich trace on the left projector, upper doublet:
the forward half and the dagger half coincide because the share is real. -/
theorem it6_c4_half (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3)
    (hPU : gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.PUp))
        (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
          (gOfRat (qOfInt 2))))
    (hBU : gEq (mTr (mMul (mMul IT5.PLm
            (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
                  (shift8 (IT5.Am 0) c1 s1)))
          IT5.BUp))
        (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                (gMul (gNeg (gMul gI (gOfRat s2))) (gNeg (gMul gI (gOfRat s1)))))
          (gNeg (gOfRat (qOfInt 2))))) :
    gEq (mTr (mMul (mMul IT5.PLm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PUp))
      (gAdd (gAdd (gMul (gOfRat Cu)
                  (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
                    (gOfRat (qOfInt 2))))
                (gMul (gNeg (gMul gI (gOfRat Su)))
                  (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                          (gMul (gNeg (gMul gI (gOfRat s2)))
                            (gNeg (gMul gI (gOfRat s1)))))
                    (gNeg (gOfRat (qOfInt 2))))))
            (gAdd (gMul (gOfRat Cu)
                  (gMul (gMul (gOfRat c3) (gMul (gOfRat c2) (gOfRat c1)))
                    (gOfRat (qOfInt 2))))
                (gMul (gNeg (gMul gI (gOfRat Su)))
                  (gMul (gMul (gNeg (gMul gI (gOfRat s3)))
                          (gMul (gNeg (gMul gI (gOfRat s2)))
                            (gNeg (gMul gI (gOfRat s1)))))
                    (gNeg (gOfRat (qOfInt 2))))))) := by
  have hT1 := it6_c4_fwd c1 s1 c2 s2 c3 s3 Cu Su Cd Sd hPU hBU
  have hT2 := it6_dagger_half IT5.PLm IT5.PUp
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
    (qb2l_mEq_symm it6_PLPR_commP.1) it6_PLPR_herm.1 it6_herm_constants.1 _ hT1
  have hgc := it6_double_conj _ _ _ _ (it6_Afold Cu c1 c2 c3)
    (it6_Bfold_neg s1 s2 s3 Su)
  exact it6_sandwich_sum IT5.PLm (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd) IT5.PUp _
    hT1 hT2 hgc

/-- Conjunct four: the left-projector chiral sandwich trace on the upper
doublet reads four times the mass term minus the sine term. -/
theorem it6_c4 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (mTr (mMul (mMul IT5.PLm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PUp))
        (gOfRat (qMul (qOfInt 4)
          (qSub (qMul (qMul (qMul c1 c2) c3) Cu)
                (qMul (qMul (qMul s1 s2) s3) Su)))) := by
  obtain ⟨hPU, hBU, _, _, _, _, _, _⟩ := it6_slot_table c1 s1 c2 s2 c3 s3
  have hsum := it6_c4_half c1 s1 c2 s2 c3 s3 Cu Su Cd Sd hPU hBU
  have hfin := it6_double_fold _ _ _ _ (it6_Afold Cu c1 c2 c3)
    (it6_Bfold_neg s1 s2 s3 Su)
  have hq : qEq (qAdd (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qNeg (qOfInt 2)) (qMul Su (qMul s3 (qMul s2 s1)))))
               (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qNeg (qOfInt 2)) (qMul Su (qMul s3 (qMul s2 s1))))))
      (qMul (qOfInt 4)
        (qSub (qMul (qMul (qMul c1 c2) c3) Cu)
              (qMul (qMul (qMul s1 s2) s3) Su))) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cu
                else if i = 6 then s3 else Su)
      (RExpr.add
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.neg (RExpr.const 2))
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1))))))
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.neg (RExpr.const 2))
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1)))))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.sub
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
            (RExpr.var 5))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
            (RExpr.var 7))))
      rfl
  exact bt3_gEq_trans hsum
    (bt3_gEq_trans hfin (qb2_gOfRat_congr hq))

/-- The forward sandwich trace through the coin, generic in projector, shift
product, coin and absorbed pair. -/
theorem it6_sandwich_fwd (P W V V' : GMat 8) (k k' : GaussianRat) (Coin : GMat 8)
    (habs : mEq (mMul Coin V) (mAdd (mScale k V) (mScale k' V')))
    (tV tV' : GaussianRat)
    (hV : gEq (mTr (mMul (mMul P W) V)) tV)
    (hV' : gEq (mTr (mMul (mMul P W) V')) tV') :
    gEq (mTr (mMul (mMul P (mMul W Coin)) V))
      (gAdd (gMul k tV) (gMul k' tV')) :=
  bt3_gEq_trans (it6_mTr_congr (it6_coin_reassoc P W V V V' k k' Coin habs))
    (bt3_gEq_trans (it6_coin_dist P W V V' k k')
      (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) hV)
        (bt3_gMul_congr (bt3_gEq_refl _) hV')))

/-- Conjunct five: the right-projector chiral sandwich trace on the upper
doublet reads four times the mass term plus the sine term. -/
theorem it6_c5 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (mTr (mMul (mMul IT5.PRm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PUp))
        (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul (qMul (qMul c1 c2) c3) Cu)
                (qMul (qMul (qMul s1 s2) s3) Su)))) := by
  obtain ⟨_, _, _, _, hPU, hBU, _, _⟩ := it6_slot_table c1 s1 c2 s2 c3 s3
  have hT1 := it6_sandwich_fwd IT5.PRm
    (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
          (shift8 (IT5.Am 0) c1 s1))
    IT5.PUp IT5.BUp (gOfRat Cu) (gNeg (gMul gI (gOfRat Su)))
    (C8 Cu Su Cd Sd) (it6_c8_PUp Cu Su Cd Sd) _ _ hPU hBU
  have hT2 := it6_dagger_half IT5.PRm IT5.PUp
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
    (qb2l_mEq_symm it6_PLPR_commP.2.2.1) it6_PLPR_herm.2 it6_herm_constants.1 _ hT1
  have hgc := it6_double_conj _ _ _ _ (it6_Afold Cu c1 c2 c3)
    (it6_Bfold_pos s1 s2 s3 Su)
  have hsum := it6_sandwich_sum IT5.PRm
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd) IT5.PUp _ hT1 hT2 hgc
  have hfin := it6_double_fold _ _ _ _ (it6_Afold Cu c1 c2 c3)
    (it6_Bfold_pos s1 s2 s3 Su)
  have hq : qEq (qAdd (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qOfInt 2) (qMul Su (qMul s3 (qMul s2 s1)))))
               (qAdd (qMul Cu (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qOfInt 2) (qMul Su (qMul s3 (qMul s2 s1))))))
      (qMul (qOfInt 4)
        (qAdd (qMul (qMul (qMul c1 c2) c3) Cu)
              (qMul (qMul (qMul s1 s2) s3) Su))) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cu
                else if i = 6 then s3 else Su)
      (RExpr.add
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2)
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1))))))
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2)
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1)))))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
            (RExpr.var 5))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
            (RExpr.var 7))))
      rfl
  exact bt3_gEq_trans hsum
    (bt3_gEq_trans hfin (qb2_gOfRat_congr hq))

/-- Conjunct six: the left-projector chiral sandwich trace on the lower
doublet reads four times the mass term minus the sine term. -/
theorem it6_c6 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (mTr (mMul (mMul IT5.PLm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PDn))
        (gOfRat (qMul (qOfInt 4)
          (qSub (qMul (qMul (qMul c1 c2) c3) Cd)
                (qMul (qMul (qMul s1 s2) s3) Sd)))) := by
  obtain ⟨_, _, hPD, hBD, _, _, _, _⟩ := it6_slot_table c1 s1 c2 s2 c3 s3
  have hT1 := it6_sandwich_fwd IT5.PLm
    (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
          (shift8 (IT5.Am 0) c1 s1))
    IT5.PDn IT5.BDn (gOfRat Cd) (gNeg (gMul gI (gOfRat Sd)))
    (C8 Cu Su Cd Sd) (it6_c8_PDn Cu Su Cd Sd) _ _ hPD hBD
  have hT2 := it6_dagger_half IT5.PLm IT5.PDn
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
    (qb2l_mEq_symm it6_PLPR_commP.2.1) it6_PLPR_herm.1 it6_herm_constants.2.1 _ hT1
  have hgc := it6_double_conj _ _ _ _ (it6_Afold Cd c1 c2 c3)
    (it6_Bfold_neg s1 s2 s3 Sd)
  have hsum := it6_sandwich_sum IT5.PLm
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd) IT5.PDn _ hT1 hT2 hgc
  have hfin := it6_double_fold _ _ _ _ (it6_Afold Cd c1 c2 c3)
    (it6_Bfold_neg s1 s2 s3 Sd)
  have hq : qEq (qAdd (qAdd (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qNeg (qOfInt 2)) (qMul Sd (qMul s3 (qMul s2 s1))))) 
               (qAdd (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qNeg (qOfInt 2)) (qMul Sd (qMul s3 (qMul s2 s1)))))) 
      (qMul (qOfInt 4)
        (qSub (qMul (qMul (qMul c1 c2) c3) Cd)
              (qMul (qMul (qMul s1 s2) s3) Sd))) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cd
                else if i = 6 then s3 else Sd)
      (RExpr.add
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.neg (RExpr.const 2))
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1))))))
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.neg (RExpr.const 2))
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1)))))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.sub
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
            (RExpr.var 5))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
            (RExpr.var 7))))
      rfl
  exact bt3_gEq_trans hsum
    (bt3_gEq_trans hfin (qb2_gOfRat_congr hq))

/-- Conjunct seven: the right-projector chiral sandwich trace on the lower
doublet reads four times the mass term plus the sine term. -/
theorem it6_c7 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (mTr (mMul (mMul IT5.PRm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PDn))
        (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul (qMul (qMul c1 c2) c3) Cd)
                (qMul (qMul (qMul s1 s2) s3) Sd)))) := by
  obtain ⟨_, _, _, _, _, _, hPD, hBD⟩ := it6_slot_table c1 s1 c2 s2 c3 s3
  have hT1 := it6_sandwich_fwd IT5.PRm
    (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
          (shift8 (IT5.Am 0) c1 s1))
    IT5.PDn IT5.BDn (gOfRat Cd) (gNeg (gMul gI (gOfRat Sd)))
    (C8 Cu Su Cd Sd) (it6_c8_PDn Cu Su Cd Sd) _ _ hPD hBD
  have hT2 := it6_dagger_half IT5.PRm IT5.PDn
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
    (qb2l_mEq_symm it6_PLPR_commP.2.2.2) it6_PLPR_herm.2 it6_herm_constants.2.1 _ hT1
  have hgc := it6_double_conj _ _ _ _ (it6_Afold Cd c1 c2 c3)
    (it6_Bfold_pos s1 s2 s3 Sd)
  have hsum := it6_sandwich_sum IT5.PRm
    (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd) IT5.PDn _ hT1 hT2 hgc
  have hfin := it6_double_fold _ _ _ _ (it6_Afold Cd c1 c2 c3)
    (it6_Bfold_pos s1 s2 s3 Sd)
  have hq : qEq (qAdd (qAdd (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qOfInt 2) (qMul Sd (qMul s3 (qMul s2 s1)))))
               (qAdd (qMul Cd (qMul (qMul c3 (qMul c2 c1)) (qOfInt 2)))
                     (qMul (qOfInt 2) (qMul Sd (qMul s3 (qMul s2 s1)))))) 
      (qMul (qOfInt 4)
        (qAdd (qMul (qMul (qMul c1 c2) c3) Cd)
              (qMul (qMul (qMul s1 s2) s3) Sd))) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cd
                else if i = 6 then s3 else Sd)
      (RExpr.add
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2)
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1))))))
        (RExpr.add
          (RExpr.mul (RExpr.var 5)
            (RExpr.mul (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 2) (RExpr.var 0)))
              (RExpr.const 2)))
          (RExpr.mul (RExpr.const 2)
            (RExpr.mul (RExpr.var 7)
              (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 3) (RExpr.var 1)))))))
      (RExpr.mul (RExpr.const 4)
        (RExpr.add
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
            (RExpr.var 5))
          (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
            (RExpr.var 7))))
      rfl
  exact bt3_gEq_trans hsum
    (bt3_gEq_trans hfin (qb2_gOfRat_congr hq))

/-- Conjunct eight: the chiral split on the upper doublet is eight times the
sine product, the difference of the two sandwich traces. -/
theorem it6_c8 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (gSub
          (mTr (mMul (mMul IT5.PRm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PUp))
          (mTr (mMul (mMul IT5.PLm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PUp)))
        (gOfRat (qMul (qOfInt 8)
          (qMul (qMul (qMul s1 s2) s3) Su))) := by
  have hPR := it6_c5 c1 s1 c2 s2 c3 s3 Cu Su Cd Sd
  have hPL := it6_c4 c1 s1 c2 s2 c3 s3 Cu Su Cd Sd
  have hq : qEq (qSub (qMul (qOfInt 4) (qAdd (qMul (qMul (qMul c1 c2) c3) Cu) (qMul (qMul (qMul s1 s2) s3) Su))) (qMul (qOfInt 4) (qSub (qMul (qMul (qMul c1 c2) c3) Cu) (qMul (qMul (qMul s1 s2) s3) Su)))) (qMul (qOfInt 8) (qMul (qMul (qMul s1 s2) s3) Su)) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cu
                else if i = 6 then s3 else Su)
      (RExpr.sub
        (RExpr.mul (RExpr.const 4)
          (RExpr.add
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
              (RExpr.var 5))
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
              (RExpr.var 7))))
        (RExpr.mul (RExpr.const 4)
          (RExpr.sub
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
              (RExpr.var 5))
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
              (RExpr.var 7)))))
      (RExpr.mul (RExpr.const 8)
        (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
          (RExpr.var 7)))
      rfl
  exact bt3_gEq_trans
    (bt3_gEq_trans
      (bt3_gEq_trans
        (bt3_gEq_trans (bt3_gAdd_congr hPR (bt3_gNeg_congr hPL))
          (bt3_gAdd_congr (bt3_gEq_refl _) (gneg_ofRat _)))
        (gadd_ofRat _ _))
      (bt3_gEq_refl _))
    (qb2_gOfRat_congr hq)

/-- Conjunct nine: the chiral split on the lower doublet is eight times the
sine product, the difference of the two sandwich traces. -/
theorem it6_c9 (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) :
    gEq (gSub
          (mTr (mMul (mMul IT5.PRm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PDn))
          (mTr (mMul (mMul IT5.PLm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PDn)))
        (gOfRat (qMul (qOfInt 8)
          (qMul (qMul (qMul s1 s2) s3) Sd))) := by
  have hPR := it6_c7 c1 s1 c2 s2 c3 s3 Cu Su Cd Sd
  have hPL := it6_c6 c1 s1 c2 s2 c3 s3 Cu Su Cd Sd
  have hq : qEq (qSub (qMul (qOfInt 4) (qAdd (qMul (qMul (qMul c1 c2) c3) Cd) (qMul (qMul (qMul s1 s2) s3) Sd))) (qMul (qOfInt 4) (qSub (qMul (qMul (qMul c1 c2) c3) Cd) (qMul (qMul (qMul s1 s2) s3) Sd)))) (qMul (qOfInt 8) (qMul (qMul (qMul s1 s2) s3) Sd)) :=
    qRing_eq (fun i => if i = 0 then c1 else if i = 1 then s1 else if i = 2 then c2
                else if i = 3 then s2 else if i = 4 then c3 else if i = 5 then Cd
                else if i = 6 then s3 else Sd)
      (RExpr.sub
        (RExpr.mul (RExpr.const 4)
          (RExpr.add
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
              (RExpr.var 5))
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
              (RExpr.var 7))))
        (RExpr.mul (RExpr.const 4)
          (RExpr.sub
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 4))
              (RExpr.var 5))
            (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
              (RExpr.var 7)))))
      (RExpr.mul (RExpr.const 8)
        (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 6))
          (RExpr.var 7)))
      rfl
  exact bt3_gEq_trans
    (bt3_gEq_trans
      (bt3_gEq_trans
        (bt3_gEq_trans (bt3_gAdd_congr hPR (bt3_gNeg_congr hPL))
          (bt3_gAdd_congr (bt3_gEq_refl _) (gneg_ofRat _)))
        (gadd_ofRat _ _))
      (bt3_gEq_refl _))
    (qb2_gOfRat_congr hq)

/-- Theorem three: the nine conjuncts of the three-dimensional split-step
chiral front, assembled from the unitarity, chirality, trace and sandwich
blocks above. -/
theorem IT6_3d_split_step_chiral_front : IT6_3d_split_step_chiral_front_stmt := by
  have hc4 := it6_c4
  have hc5 := it6_c5
  have hc6 := it6_c6
  have hc7 := it6_c7
  have hc8 := it6_c8
  have hc9 := it6_c9
  exact ⟨it6_conj1, it6_conj2, it6_c3, hc4, hc5, hc6, hc7, hc8, hc9⟩
