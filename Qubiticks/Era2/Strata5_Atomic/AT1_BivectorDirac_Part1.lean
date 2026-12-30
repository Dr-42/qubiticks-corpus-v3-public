import Qubiticks.Era2.Strata5_Atomic.AT1_BivectorDirac_MatrixAux

/-!
Era 2 • Strata 5 (Atomic) — AT.1 bivector Dirac anatomy, Part 1.

The closed six-bivector, chiral-projector, Hodge-duality, so(4),
lattice-curvature and 8x8 Kronecker product identities, followed by the
symbolic two-channel decomposition and the moment identity.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace AT1

open Qubiticks.QB0
open Qubiticks.QB1
open Qubiticks.RingKit

theorem at1_mScale_msum3 {n : Nat} (s : GaussianRat) (f : Fin 3 -> GMat n) :
    mEq (mScale s (msum3 f)) (msum3 (fun i => mScale s (f i))) := by
  unfold msum3
  have h1 := at1_mScale_add s (f 0) (mAdd (f 1) (f 2))
  have h2 := at1_mScale_add s (f 1) (f 2)
  exact at1_mEq_trans h1 (at1_mAdd_congr (at1_mEq_refl _) h2)

theorem at1_mScale_swap {n : Nat} (s c : GaussianRat) (A : GMat n) :
    mEq (mScale s (mScale c A)) (mScale c (mScale s A)) :=
  fun i j => at1_gMul_swap3 s c (A i j)

theorem at1_msum3_congr {n : Nat} {f g : Fin 3 -> GMat n}
    (h : forall i, mEq (f i) (g i)) : mEq (msum3 f) (msum3 g) := by
  unfold msum3
  exact at1_mAdd_congr (h 0) (at1_mAdd_congr (h 1) (h 2))

theorem at1_lin6_congr {n : Nat} (c : Fin 6 -> GaussianRat)
    {M M' : Fin 6 -> GMat n} (h : forall k, mEq (M k) (M' k)) :
    mEq (lin6 c M) (lin6 c M') := by
  unfold lin6
  exact at1_mAdd_congr
    (at1_mAdd_congr
      (at1_mScale_congr (bt3_gEq_refl _) (h 0))
      (at1_mAdd_congr
        (at1_mScale_congr (bt3_gEq_refl _) (h 1))
        (at1_mScale_congr (bt3_gEq_refl _) (h 2))))
    (at1_mAdd_congr
      (at1_mScale_congr (bt3_gEq_refl _) (h 3))
      (at1_mAdd_congr
        (at1_mScale_congr (bt3_gEq_refl _) (h 4))
        (at1_mScale_congr (bt3_gEq_refl _) (h 5))))

/-! ## Closed finite identities -/

theorem T_AT1_gammaF0 : T_AT1_gammaF0_stmt := by
  unfold T_AT1_gammaF0_stmt
  constructor <;> decide

theorem T_AT1_bivector_spatial : T_AT1_bivector_spatial_stmt := by
  unfold T_AT1_bivector_spatial_stmt
  decide

theorem T_AT1_bivector_mixed : T_AT1_bivector_mixed_stmt := by
  unfold T_AT1_bivector_mixed_stmt
  decide

theorem T_AT1_chiral_projectors : T_AT1_chiral_projectors_stmt := by
  unfold T_AT1_chiral_projectors_stmt
  decide

theorem T_AT1_hodge : T_AT1_hodge_stmt := by
  unfold T_AT1_hodge_stmt
  decide

theorem T_AT1_so4_chiral : T_AT1_so4_chiral_stmt := by
  unfold T_AT1_so4_chiral_stmt
  decide

theorem T_AT1_gamma_clifford : T_AT1_gamma_clifford_stmt := by
  unfold T_AT1_gamma_clifford_stmt
  decide

theorem T_AT1_lattice_curvature : T_AT1_lattice_curvature_stmt := by
  unfold T_AT1_lattice_curvature_stmt rootCurvNonzeroCount
  decide

theorem T_AT1_kron42_mul : T_AT1_kron42_mul_stmt :=
  at1_kron42_mul


theorem at1_mScale_comm_assoc {n : Nat} (a b : GaussianRat) (A : GMat n) :
    mEq (mScale a (mScale b A)) (mScale (gMul b a) A) := by
  have h1 : mEq (mScale a (mScale b A)) (mScale b (mScale a A)) :=
    at1_mScale_swap a b A
  have h2 : mEq (mScale (gMul b a) A) (mScale b (mScale a A)) :=
    at1_mScale_assoc b a A
  exact at1_mEq_trans h1 (at1_mEq_symm h2)

def at1_channelCoeffSix : Fin 6 -> Mat4 :=
  fun k =>
    if k.val = 0 then mScale (gNeg (gOfRat qFour)) (W_ext 0)
    else if k.val = 1 then mScale (gNeg (gOfRat qFour)) (W_ext 1)
    else if k.val = 2 then mScale (gNeg (gOfRat qFour)) (W_ext 2)
    else if k.val = 3 then mScale (gOfRat qTwo) (sigmaKappa 0)
    else if k.val = 4 then mScale (gOfRat qTwo) (sigmaKappa 1)
    else mScale (gOfRat qTwo) (sigmaKappa 2)

theorem at1_sigmaCoeffSix_eq_channel :
    forall k : Fin 6, mEq (sigmaCoeffSix k) (at1_channelCoeffSix k) := by
  unfold sigmaCoeffSix at1_channelCoeffSix
  decide

theorem at1_Bblock (F : Fin 4 -> Fin 4 -> GaussianRat) :
    mEq (mScale (gNeg (gOfRat qFour))
          (msum3 (fun c => mScale (BofF F c) (W_ext c))))
      (mAdd (mScale (sixCoeff F 0) (at1_channelCoeffSix 0))
        (mAdd (mScale (sixCoeff F 1) (at1_channelCoeffSix 1))
              (mScale (sixCoeff F 2) (at1_channelCoeffSix 2)))) := by
  have h1 := at1_mScale_msum3 (gNeg (gOfRat qFour))
    (fun c : Fin 3 => mScale (BofF F c) (W_ext c))
  refine at1_mEq_trans h1 ?_
  unfold msum3
  refine at1_mAdd_congr ?_ (at1_mAdd_congr ?_ ?_)
  · exact at1_mScale_swap (gNeg (gOfRat qFour)) (BofF F 0) (W_ext 0)
  · exact at1_mScale_swap (gNeg (gOfRat qFour)) (BofF F 1) (W_ext 1)
  · exact at1_mScale_swap (gNeg (gOfRat qFour)) (BofF F 2) (W_ext 2)

theorem at1_Eblock (F : Fin 4 -> Fin 4 -> GaussianRat) :
    mEq (mScale (gOfRat qTwo)
          (msum3 (fun a => mScale (EofF F a) (sigmaKappa a))))
      (mAdd (mScale (sixCoeff F 3) (at1_channelCoeffSix 3))
        (mAdd (mScale (sixCoeff F 4) (at1_channelCoeffSix 4))
              (mScale (sixCoeff F 5) (at1_channelCoeffSix 5)))) := by
  have h1 := at1_mScale_msum3 (gOfRat qTwo)
    (fun a : Fin 3 => mScale (EofF F a) (sigmaKappa a))
  refine at1_mEq_trans h1 ?_
  unfold msum3
  refine at1_mAdd_congr ?_ (at1_mAdd_congr ?_ ?_)
  · exact at1_mScale_swap (gOfRat qTwo) (EofF F 0) (sigmaKappa 0)
  · exact at1_mScale_swap (gOfRat qTwo) (EofF F 1) (sigmaKappa 1)
  · exact at1_mScale_swap (gOfRat qTwo) (EofF F 2) (sigmaKappa 2)

theorem T_AT1_two_channel : T_AT1_two_channel_stmt := by
  unfold T_AT1_two_channel_stmt
  intro F _hF
  have hlin : mEq (lin6 (sixCoeff F) sigmaCoeffSix)
      (lin6 (sixCoeff F) at1_channelCoeffSix) :=
    at1_lin6_congr (sixCoeff F) at1_sigmaCoeffSix_eq_channel
  have hBE : mEq
      (mAdd
        (mScale (gNeg (gOfRat qFour))
          (msum3 (fun c => mScale (BofF F c) (W_ext c))))
        (mScale (gOfRat qTwo)
          (msum3 (fun a => mScale (EofF F a) (sigmaKappa a)))))
      (lin6 (sixCoeff F) at1_channelCoeffSix) :=
    at1_mAdd_congr (at1_Bblock F) (at1_Eblock F)
  exact at1_mEq_trans hlin (at1_mEq_symm hBE)


/-! ## Moment operator linearity and the Hodge shift -/

theorem at1_fin6_elim {P : Fin 6 -> Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    forall k : Fin 6, P k := by
  intro k
  refine Fin.cases h0 (fun i1 => ?_) k
  refine Fin.cases h1 (fun i2 => ?_) i1
  refine Fin.cases h2 (fun i3 => ?_) i2
  refine Fin.cases h3 (fun i4 => ?_) i3
  refine Fin.cases h4 (fun i5 => ?_) i4
  refine Fin.cases h5 (fun i6 => Fin.elim0 i6) i5

theorem at1_hodge_sixCoeff (F : Fin 4 -> Fin 4 -> GaussianRat) (k : Fin 6) :
    gEq (sixCoeff (hodgeField F) k) (sixCoeff F (shift6 k)) := by
  refine at1_fin6_elim
    (P := fun k => gEq (sixCoeff (hodgeField F) k) (sixCoeff F (shift6 k)))
    ?_ ?_ ?_ ?_ ?_ ?_ k
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gEq_refl _
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gNeg_neg_l _
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gEq_refl _
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gEq_refl _
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gEq_refl _
  · unfold sixCoeff hodgeField sixForm shift6
    exact bt3_gEq_refl _

theorem at1_sigma_gamma_shift :
    forall k : Fin 6, mEq (mMul (sigmaCoeffSix k) gammaF0)
      (mNeg (sigmaCoeffSix (shift6 k))) := by
  unfold sigmaCoeffSix shift6 gammaF0 F0dir
  decide

theorem at1_gMul_neg_neg (a b : GaussianRat) :
    gEq (gMul (gNeg a) (gNeg b)) (gMul a b) := by
  refine gRing_eq (fun k => if k = 0 then a else b)
    (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1)))
    (RExpr.mul (RExpr.var 0) (RExpr.var 1)) rfl

theorem at1_mScale_neg_neg {n : Nat} (q : GaussianRat) (X : GMat n) :
    mEq (mScale (gNeg q) (mNeg X)) (mScale q X) :=
  fun i j => at1_gMul_neg_neg q (X i j)

theorem at1_mMul_lin3_r {n : Nat} (c0 c1 c2 : GaussianRat)
    (M0 M1 M2 X : GMat n) :
    mEq (mMul (mAdd (mScale c0 M0) (mAdd (mScale c1 M1) (mScale c2 M2))) X)
      (mAdd (mScale c0 (mMul M0 X))
        (mAdd (mScale c1 (mMul M1 X)) (mScale c2 (mMul M2 X)))) := by
  have h1 := at1_mMul_add_l (mScale c0 M0)
    (mAdd (mScale c1 M1) (mScale c2 M2)) X
  refine at1_mEq_trans h1 ?_
  have h2 := at1_mMul_add_l (mScale c1 M1) (mScale c2 M2) X
  have t0 := at1_mMul_scale_l c0 M0 X
  have t1 := at1_mMul_scale_l c1 M1 X
  have t2 := at1_mMul_scale_l c2 M2 X
  exact at1_mAdd_congr t0 (at1_mEq_trans h2 (at1_mAdd_congr t1 t2))

theorem at1_mMul_lin6_r {n : Nat} (c : Fin 6 -> GaussianRat)
    (M : Fin 6 -> GMat n) (X : GMat n) :
    mEq (mMul (lin6 c M) X)
      (lin6 c (fun k => mMul (M k) X)) := by
  unfold lin6
  have h1 := at1_mMul_add_l
    (mAdd (mScale (c 0) (M 0)) (mAdd (mScale (c 1) (M 1)) (mScale (c 2) (M 2))))
    (mAdd (mScale (c 3) (M 3)) (mAdd (mScale (c 4) (M 4)) (mScale (c 5) (M 5)))) X
  refine at1_mEq_trans h1 ?_
  exact at1_mAdd_congr
    (at1_mMul_lin3_r (c 0) (c 1) (c 2) (M 0) (M 1) (M 2) X)
    (at1_mMul_lin3_r (c 3) (c 4) (c 5) (M 3) (M 4) (M 5) X)

theorem at1_mScale_lin6 {n : Nat} (q : GaussianRat)
    (c : Fin 6 -> GaussianRat) (M : Fin 6 -> GMat n) :
    mEq (mScale q (lin6 c M))
      (lin6 (fun k => gMul q (c k)) M) := by
  unfold lin6
  have hterm : forall k : Fin 6,
      mEq (mScale q (mScale (c k) (M k)))
          (mScale (gMul q (c k)) (M k)) :=
    fun k => at1_mEq_symm (at1_mScale_assoc q (c k) (M k))
  have h1 := at1_mScale_add q
    (mAdd (mScale (c 0) (M 0)) (mAdd (mScale (c 1) (M 1)) (mScale (c 2) (M 2))))
    (mAdd (mScale (c 3) (M 3)) (mAdd (mScale (c 4) (M 4)) (mScale (c 5) (M 5))))
  refine at1_mEq_trans h1 ?_
  have hL1 := at1_mScale_add q
    (mScale (c 0) (M 0)) (mAdd (mScale (c 1) (M 1)) (mScale (c 2) (M 2)))
  have hL2 := at1_mScale_add q (mScale (c 1) (M 1)) (mScale (c 2) (M 2))
  have hR1 := at1_mScale_add q
    (mScale (c 3) (M 3)) (mAdd (mScale (c 4) (M 4)) (mScale (c 5) (M 5)))
  have hR2 := at1_mScale_add q (mScale (c 4) (M 4)) (mScale (c 5) (M 5))
  have hL : mEq
      (mScale q (mAdd (mScale (c 0) (M 0))
        (mAdd (mScale (c 1) (M 1)) (mScale (c 2) (M 2)))))
      (mAdd (mScale (gMul q (c 0)) (M 0))
        (mAdd (mScale (gMul q (c 1)) (M 1)) (mScale (gMul q (c 2)) (M 2)))) := by
    refine at1_mEq_trans hL1 ?_
    refine at1_mAdd_congr (hterm 0) ?_
    refine at1_mEq_trans hL2 ?_
    exact at1_mAdd_congr (hterm 1) (hterm 2)
  have hR : mEq
      (mScale q (mAdd (mScale (c 3) (M 3))
        (mAdd (mScale (c 4) (M 4)) (mScale (c 5) (M 5)))))
      (mAdd (mScale (gMul q (c 3)) (M 3))
        (mAdd (mScale (gMul q (c 4)) (M 4)) (mScale (gMul q (c 5)) (M 5)))) := by
    refine at1_mEq_trans hR1 ?_
    refine at1_mAdd_congr (hterm 3) ?_
    refine at1_mEq_trans hR2 ?_
    exact at1_mAdd_congr (hterm 4) (hterm 5)
  exact at1_mAdd_congr hL hR

theorem at1_mScale_q_comm {n : Nat} (c q : GaussianRat) (A : GMat n) :
    mEq (mScale c (mScale q A)) (mScale (gMul q c) A) := by
  have h := at1_mEq_symm (at1_mScale_assoc c q A)
  exact at1_mEq_trans h
    (at1_mScale_congr (bt3_gMul_comm_l c q) (at1_mEq_refl A))

theorem at1_shift6_0 : shift6 0 = (3 : Fin 6) := by decide
theorem at1_shift6_1 : shift6 1 = (4 : Fin 6) := by decide
theorem at1_shift6_2 : shift6 2 = (5 : Fin 6) := by decide
theorem at1_shift6_3 : shift6 3 = (0 : Fin 6) := by decide
theorem at1_shift6_4 : shift6 4 = (1 : Fin 6) := by decide
theorem at1_shift6_5 : shift6 5 = (2 : Fin 6) := by decide

theorem at1_lin6_shift {n : Nat} (c : Fin 6 -> GaussianRat) (q : GaussianRat)
    (S : Fin 6 -> GMat n) :
    mEq (lin6 c (fun k => mScale q (S (shift6 k))))
        (lin6 (fun j => gMul q (c (shift6 j))) S) := by
  unfold lin6
  dsimp only
  rw [at1_shift6_0, at1_shift6_1, at1_shift6_2,
    at1_shift6_3, at1_shift6_4, at1_shift6_5]
  have a0 : mEq (mScale (c 0) (mScale q (S 3)))
      (mScale (gMul q (c 0)) (S 3)) := at1_mScale_q_comm (c 0) q (S 3)
  have a1 : mEq (mScale (c 1) (mScale q (S 4)))
      (mScale (gMul q (c 1)) (S 4)) := at1_mScale_q_comm (c 1) q (S 4)
  have a2 : mEq (mScale (c 2) (mScale q (S 5)))
      (mScale (gMul q (c 2)) (S 5)) := at1_mScale_q_comm (c 2) q (S 5)
  have a3 : mEq (mScale (c 3) (mScale q (S 0)))
      (mScale (gMul q (c 3)) (S 0)) := at1_mScale_q_comm (c 3) q (S 0)
  have a4 : mEq (mScale (c 4) (mScale q (S 1)))
      (mScale (gMul q (c 4)) (S 1)) := at1_mScale_q_comm (c 4) q (S 1)
  have a5 : mEq (mScale (c 5) (mScale q (S 2)))
      (mScale (gMul q (c 5)) (S 2)) := at1_mScale_q_comm (c 5) q (S 2)
  have hL : mEq
      (mAdd (mScale (c 0) (mScale q (S 3)))
        (mAdd (mScale (c 1) (mScale q (S 4)))
          (mScale (c 2) (mScale q (S 5)))))
      (mAdd (mScale (gMul q (c 0)) (S 3))
        (mAdd (mScale (gMul q (c 1)) (S 4))
          (mScale (gMul q (c 2)) (S 5)))) :=
    at1_mAdd_congr a0 (at1_mAdd_congr a1 a2)
  have hR : mEq
      (mAdd (mScale (c 3) (mScale q (S 0)))
        (mAdd (mScale (c 4) (mScale q (S 1)))
          (mScale (c 5) (mScale q (S 2)))))
      (mAdd (mScale (gMul q (c 3)) (S 0))
        (mAdd (mScale (gMul q (c 4)) (S 1))
          (mScale (gMul q (c 5)) (S 2)))) :=
    at1_mAdd_congr a3 (at1_mAdd_congr a4 a5)
  have hLR : mEq
      (mAdd
        (mAdd (mScale (gMul q (c 0)) (S 3))
          (mAdd (mScale (gMul q (c 1)) (S 4))
            (mScale (gMul q (c 2)) (S 5))))
        (mAdd (mScale (gMul q (c 3)) (S 0))
          (mAdd (mScale (gMul q (c 4)) (S 1))
            (mScale (gMul q (c 5)) (S 2)))))
      (mAdd
        (mAdd (mScale (gMul q (c 3)) (S 0))
          (mAdd (mScale (gMul q (c 4)) (S 1))
            (mScale (gMul q (c 5)) (S 2))))
        (mAdd (mScale (gMul q (c 0)) (S 3))
          (mAdd (mScale (gMul q (c 1)) (S 4))
            (mScale (gMul q (c 2)) (S 5))))) :=
    at1_mAdd_comm
      (mAdd (mScale (gMul q (c 0)) (S 3))
        (mAdd (mScale (gMul q (c 1)) (S 4))
          (mScale (gMul q (c 2)) (S 5))))
      (mAdd (mScale (gMul q (c 3)) (S 0))
        (mAdd (mScale (gMul q (c 4)) (S 1))
          (mScale (gMul q (c 5)) (S 2))))
  exact at1_mEq_trans (at1_mAdd_congr hL hR) hLR

theorem at1_lin6_coeff_congr {n : Nat} {c c' : Fin 6 -> GaussianRat}
    (M : Fin 6 -> GMat n) (h : forall k, gEq (c k) (c' k)) :
    mEq (lin6 c M) (lin6 c' M) := by
  unfold lin6
  exact at1_mAdd_congr
    (at1_mAdd_congr
      (at1_mScale_congr (h 0) (at1_mEq_refl (M 0)))
      (at1_mAdd_congr
        (at1_mScale_congr (h 1) (at1_mEq_refl (M 1)))
        (at1_mScale_congr (h 2) (at1_mEq_refl (M 2)))))
    (at1_mAdd_congr
      (at1_mScale_congr (h 3) (at1_mEq_refl (M 3)))
      (at1_mAdd_congr
        (at1_mScale_congr (h 4) (at1_mEq_refl (M 4)))
        (at1_mScale_congr (h 5) (at1_mEq_refl (M 5)))))


theorem at1_sigma_hatKappa_shift (k : Fin 6) :
    mEq (mMul (sigmaCoeffSix k) hatKappaExt)
      (mNeg (sigmaCoeffSix (shift6 k))) := by
  have hk : mEq hatKappaExt gammaF0 := at1_mEq_symm T_AT1_gammaF0.1
  exact at1_mEq_trans (at1_mMul_congr (at1_mEq_refl (sigmaCoeffSix k)) hk)
    (at1_sigma_gamma_shift k)

theorem T_AT1_moment : T_AT1_moment_stmt := by
  unfold T_AT1_moment_stmt
  intro F _hF q
  change mEq
    (mMul (lin6 (sixCoeff F) sigmaCoeffSix)
      (mScale (gNeg q) hatKappaExt))
    (mScale q (lin6 (sixCoeff (hodgeField F)) sigmaCoeffSix))
  have step : forall k : Fin 6,
      mEq (mMul (sigmaCoeffSix k) (mScale (gNeg q) hatKappaExt))
          (mScale q (sigmaCoeffSix (shift6 k))) := by
    intro k
    have h1 := at1_mMul_scale_r (gNeg q) (sigmaCoeffSix k) hatKappaExt
    have h2 := at1_mScale_congr (bt3_gEq_refl (gNeg q))
      (at1_sigma_hatKappa_shift k)
    refine at1_mEq_trans h1 ?_
    refine at1_mEq_trans h2 ?_
    exact at1_mScale_neg_neg q (sigmaCoeffSix (shift6 k))
  have hL1 : mEq
      (mMul (lin6 (sixCoeff F) sigmaCoeffSix)
        (mScale (gNeg q) hatKappaExt))
      (lin6 (sixCoeff F) (fun k =>
        mMul (sigmaCoeffSix k) (mScale (gNeg q) hatKappaExt))) :=
    at1_mMul_lin6_r (sixCoeff F) sigmaCoeffSix (mScale (gNeg q) hatKappaExt)
  have hL2 : mEq
      (lin6 (sixCoeff F) (fun k =>
        mMul (sigmaCoeffSix k) (mScale (gNeg q) hatKappaExt)))
      (lin6 (sixCoeff F) (fun k => mScale q (sigmaCoeffSix (shift6 k)))) :=
    at1_lin6_congr (sixCoeff F) step
  have hL3 : mEq
      (lin6 (sixCoeff F) (fun k => mScale q (sigmaCoeffSix (shift6 k))))
      (lin6 (fun j => gMul q (sixCoeff F (shift6 j))) sigmaCoeffSix) :=
    at1_lin6_shift (sixCoeff F) q sigmaCoeffSix
  have hR1 : mEq
      (mScale q (lin6 (sixCoeff (hodgeField F)) sigmaCoeffSix))
      (lin6 (fun j => gMul q (sixCoeff (hodgeField F) j)) sigmaCoeffSix) :=
    at1_mScale_lin6 q (sixCoeff (hodgeField F)) sigmaCoeffSix
  have hR2 : mEq
      (lin6 (fun j => gMul q (sixCoeff (hodgeField F) j)) sigmaCoeffSix)
      (lin6 (fun j => gMul q (sixCoeff F (shift6 j))) sigmaCoeffSix) :=
    at1_lin6_coeff_congr sigmaCoeffSix
      (fun j => bt3_gMul_congr (bt3_gEq_refl q) (at1_hodge_sixCoeff F j))
  have hL : mEq
      (mMul (lin6 (sixCoeff F) sigmaCoeffSix)
        (mScale (gNeg q) hatKappaExt))
      (lin6 (fun j => gMul q (sixCoeff F (shift6 j))) sigmaCoeffSix) :=
    at1_mEq_trans hL1 (at1_mEq_trans hL2 hL3)
  have hR : mEq
      (mScale q (lin6 (sixCoeff (hodgeField F)) sigmaCoeffSix))
      (lin6 (fun j => gMul q (sixCoeff F (shift6 j))) sigmaCoeffSix) :=
    at1_mEq_trans hR1 hR2
  exact at1_mEq_trans hL (at1_mEq_symm hR)

end AT1

end Qubiticks
