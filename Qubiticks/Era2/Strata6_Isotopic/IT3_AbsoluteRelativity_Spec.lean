import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 • Strata 6 (Isotopic) — IT.3 — Absolute Relativity — SPEC.

Six pillars over exact rational shares (RatV3) and the Gaussian rational
matrices of tier BT.3:

  I    Special relativity: the cross-multiplied deficit (E - p)(E + p) = m^2,
       positivity of the squared mass, the subluminal deficit, and the exact
       unwinding cancellation k - k = 0.
  II   Equivalence principle: the conformal lapse square Omega^2 = 1 - 4 eps,
       the universal 24-direction projector (26 - 2 = 24 = 6 * 4), and the
       unrestricted shift varpi <= varpi + Q for non-negative Q.
  III  Force-matrix frame covariance: trace invariance under conjugation by an
       explicit involution permutation matrix, the 11 + Theta_* total, an
       involution on 25 indices that is a bijection, and the Schur split
       16 - 6 = 10 with 16 = 6 + 10.
  IV   Local colour seal: finite pigeonhole for Fin L -> Fin 3 and Fin L -> Fin 2,
       and the rung-3 floor package.
  V    The exact 8 x 8 three-body O-A-B observation-defect centrepiece over
       GMat 8 = Fin 8 -> Fin 8 -> GaussianRat, with the vacuum locality shield
       and the algebraic defect identities.
  VI   Inductive N-body saturation: the three-regime predicate Regime and its
       totality, the overflow 2^(n+1) - 16 > 0, and the accessible-dimension cap.

Statements only; every _stmt below is proved in IT3_AbsoluteRelativity_Proofs.
-/

namespace Qubiticks

namespace IT3

open Qubiticks

/-! ## Pillar I — special relativity and the open-null / closed-wound split -/

/-- Cross-multiplied deficit: from E^2 = m^2 + p^2 the product (E - p)(E + p)
equals m^2. -/
def T_IT3_sr_deficit_cross_stmt : Prop :=
  ∀ E p m : RatV3,
    qEq (qMul E E) (qAdd (qMul m m) (qMul p p)) →
      qEq (qMul (qSub E p) (qAdd E p)) (qMul m m)

/-- The squared mass is positive when the mass is positive. -/
def T_IT3_sr_mass_sq_pos_stmt : Prop :=
  ∀ m : RatV3, qLt qZero m → qLt qZero (qMul m m)

/-- The subluminal deficit: E > p gives E - p > 0. -/
def T_IT3_sr_subluminal_pos_stmt : Prop :=
  ∀ E p : RatV3, qLt p E → qLt qZero (qSub E p)

/-- The unwinding cancellation: the wound integer k unwinds to zero. -/
def T_IT3_sr_unwind_cancel_stmt : Prop :=
  ∀ k : RatV3, qEq (qSub k k) qZero

/-! ## Pillar II — equivalence principle -/

/-- The conformal lapse square Omega^2 = 1 - 4 eps. -/
def lapseSq (eps : RatV3) : RatV3 := qSub qOne (qMul qFour eps)

/-- The conformal lapse law: Omega^2 + 4 eps = 1. -/
def T_IT3_ep_lapse_stmt : Prop :=
  ∀ eps : RatV3, qEq (qAdd (lapseSq eps) (qMul qFour eps)) qOne

/-- The universal 24-direction projector count: 26 - 2 = 24. -/
def projTr : Nat := 26 - 2

/-- The universal 24-direction projector: projTr = 24 = 6 * 4. -/
def T_IT3_ep_projector_stmt : Prop :=
  projTr = 24 ∧ projTr = 6 * 4

/-- The unrestricted shift: the lapse square never decreases when a
non-negative Q is added. -/
def T_IT3_ep_shift_stmt : Prop :=
  ∀ varpi Q : RatV3, qLe qZero Q → qLe varpi (qAdd varpi Q)

/-! ## Pillar III — force-matrix frame covariance -/

/-- The involution on Fin 4 that swaps 0 and 1 and fixes 2 and 3. -/
def permInv : Fin 4 → Fin 4 :=
  fun i => if i = 0 then 1 else if i = 1 then 0 else i

/-- The permutation matrix of permInv, entrywise one on the permutation. -/
def framePerm : Mat4 :=
  fun i j => if j = permInv i then gOne else gZero

/-- Orthogonality of the frame permutation matrix. -/
def T_IT3_frame_orth_stmt : Prop :=
  mEq (mMul framePerm (mTranspose framePerm)) I4

/-- Trace invariance under conjugation by the frame permutation. -/
def T_IT3_frame_trace_stmt : Prop :=
  ∀ M : Mat4, gEq (tr4 (mMul (mTranspose framePerm) (mMul M framePerm))) (tr4 M)

/-- The size of the Theta_* sector. -/
def splitTheta : Nat := 15

/-- The 11 + Theta_* split sums to the fixed total 26. -/
def T_IT3_split_total_stmt : Prop :=
  11 + splitTheta = 26

/-- The involution on 25 indices that swaps 0 and 1 and fixes the rest. -/
def inv25 : Fin 25 → Fin 25 :=
  fun i => if i = 0 then 1 else if i = 1 then 0 else i

/-- The 25-index involution is a bijection. -/
def T_IT3_involution_bijective_stmt : Prop :=
  (∀ a b : Fin 25, inv25 a = inv25 b → a = b) ∧
  (∀ b : Fin 25, ∃ a : Fin 25, inv25 a = b)

/-- The dimension of the 6D negative core. -/
def negCoreDim : Nat := 6

/-- The dimension of the positive 10D block. -/
def neuCoreDim : Nat := 10

/-- The 6D negative-core Schur mediation split: 16 - 6 = 10 and 16 = 6 + 10. -/
def T_IT3_schur_stmt : Prop :=
  16 - negCoreDim = 10 ∧ 16 = negCoreDim + neuCoreDim

/-! ## Pillar IV — local colour seal vs global EM closure -/

/-- Finite pigeonhole for Fin L -> Fin 3 when L is larger than three. -/
def T_IT3_pigeonhole3_stmt : Prop :=
  ∀ (L : Nat), 3 < L → ∀ f : Fin L → Fin 3,
    ∃ a b : Fin L, a ≠ b ∧ f a = f b

/-- Finite pigeonhole for Fin L -> Fin 2 when L is larger than two. -/
def T_IT3_pigeonhole2_stmt : Prop :=
  ∀ (L : Nat), 2 < L → ∀ g : Fin L → Fin 2,
    ∃ a b : Fin L, a ≠ b ∧ g a = g b

/-- The rung-3 floor package: at most three dims, at least four vertices, empty
boundary. -/
structure Rung3Floor where
  V : Nat
  d : Nat
  boundary : List Nat
  hV : 4 ≤ V
  hd : d ≤ 3
  hboundary : boundary = []

/-- The exact witness of the rung-3 floor. -/
def rung3Exact : Rung3Floor :=
  ⟨4, 3, [], by decide, by decide, rfl⟩

/-- The rung-3 floor package is inhabited by the exact values. -/
def T_IT3_rung3_floor_stmt : Prop :=
  ∃ r : Rung3Floor, r.V = 4 ∧ r.d = 3 ∧ r.boundary = []

/-! ## Pillar V — the 8 x 8 three-body O-A-B observation-defect centrepiece -/

/-- The unnormalised Bell state projector |Phi+><Phi+| on two qubits (4 x 4). -/
def bellPhi : Mat4 :=
  fun i j => if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then gHalf else gZero

/-- The unnormalised Bell state projector |Psi-><Psi-| on two qubits (4 x 4),
from the antisymmetric vector (0, 1, -1, 0). -/
def bellPsi : Mat4 :=
  fun i j =>
    if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
      (if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then gHalf else gNeg gHalf)
    else gZero

/-- The initial Phi state rho0 = (1/2) I2 tensor |Phi+><Phi+| on Fin 8, indexed
as O tensor A tensor B with index 4 o + 2 a + b. -/
def rho0Phi : GMat 8 :=
  fun i j =>
    if (i.val / 4 = j.val / 4) ∧ ((i.val / 2) % 2 = i.val % 2) ∧
        ((j.val / 2) % 2 = j.val % 2) then gQuarter else gZero

/-- The initial Psi state (1/2) I2 tensored with the antisymmetric Bell
projector: the AB slot is off-diagonal (a != b), with the minus sign off the
Bell diagonal. -/
def rho0Psi : GMat 8 :=
  fun i j =>
    if (i.val / 4 = j.val / 4) ∧ ((i.val / 2) % 2 ≠ i.val % 2) ∧
        ((j.val / 2) % 2 ≠ j.val % 2) then
      (if ((i.val / 2) % 2 = (j.val / 2) % 2) then gQuarter else gNeg gQuarter)
    else gZero

/-- The O-A leg swap on Fin 8: swaps 2 and 4, 3 and 5, fixes 0, 1, 6 and 7. -/
def swapOA8 : Fin 8 → Fin 8 :=
  fun i =>
    if i.val = 2 then ⟨4, by decide⟩
    else if i.val = 3 then ⟨5, by decide⟩
    else if i.val = 4 then ⟨2, by decide⟩
    else if i.val = 5 then ⟨3, by decide⟩
    else i

/-- The O-A swap permutation matrix on Fin 8. -/
def S8 : GMat 8 :=
  fun i j => if j = swapOA8 i then gOne else gZero

/-- The probe unitary U_OA(c, s) = (c I4 + i s S_OA) tensor I2, written directly
on Fin 8 as c I8 + i s S8. -/
def Uop (c s : RatV3) : GMat 8 :=
  fun i j =>
    gAdd (if i = j then gOfRat c else gZero)
         (if j = swapOA8 i then gMul gI (gOfRat s) else gZero)

/-- The low (o = 0) index lift from Fin 4 to Fin 8, keeping the AB pair. -/
def lift8lo (k : Fin 4) : Fin 8 := ⟨k.val, by omega⟩

/-- The high (o = 1) index lift from Fin 4 to Fin 8, keeping the AB pair. -/
def lift8hi (k : Fin 4) : Fin 8 := ⟨k.val + 4, by omega⟩

/-- Index into Fin 8 keeping the OB pair k and inserting the A value a. -/
def obIdx (k : Fin 4) (a : Fin 2) : Fin 8 :=
  if k.val = 0 then (if a.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  else if k.val = 1 then (if a.val = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩)
  else if k.val = 2 then (if a.val = 0 then ⟨4, by decide⟩ else ⟨6, by decide⟩)
  else (if a.val = 0 then ⟨5, by decide⟩ else ⟨7, by decide⟩)

/-- Index into Fin 8 keeping the OA pair k and inserting the B value b. -/
def oaIdx (k : Fin 4) (b : Fin 2) : Fin 8 := ⟨2 * k.val + b.val, by omega⟩

/-- The partial trace over O of an 8 x 8 matrix, landing on the AB pair. -/
def pTraceO (A : GMat 8) : Mat4 :=
  fun k l => gAdd (A (lift8lo k) (lift8lo l)) (A (lift8hi k) (lift8hi l))

/-- The partial trace over A of an 8 x 8 matrix, landing on the OB pair. -/
def pTraceA (A : GMat 8) : Mat4 :=
  fun k l => gAdd (A (obIdx k ⟨0, by decide⟩) (obIdx l ⟨0, by decide⟩))
                  (A (obIdx k ⟨1, by decide⟩) (obIdx l ⟨1, by decide⟩))

/-- The partial trace over B of an 8 x 8 matrix, landing on the OA pair. -/
def pTraceB (A : GMat 8) : Mat4 :=
  fun k l => gAdd (A (oaIdx k ⟨0, by decide⟩) (oaIdx l ⟨0, by decide⟩))
                  (A (oaIdx k ⟨1, by decide⟩) (oaIdx l ⟨1, by decide⟩))

/-- The vacuum state rho = U rho0Phi U^dagger at c = 1, s = 0. -/
def rhoVac : GMat 8 :=
  mMul (mMul (Uop qOne qZero) rho0Phi) (dagger (Uop qOne qZero))

/-- The observation defect ΔS2(rho) = 2 tr((rho - rho_circ)^2) on Mat4. -/
def deltaS2 (A : Mat4) : GaussianRat :=
  gMul (gOfRat qTwo) (tr4 (mMul (mSub A rho_circ) (mSub A rho_circ)))

/-- The conjugation channel proj c s rho0 = U(c, s) rho0 U(c, s)^dagger. -/
def proj (c s : RatV3) (rho0 : GMat 8) : GMat 8 :=
  mMul (mMul (Uop c s) rho0) (dagger (Uop c s))

/-- Three halves of the share line. -/
def qThreeHalves : RatV3 := qMul qThree qHalf

/-- Three quarters of the share line. -/
def qThreeQuarters : RatV3 := ⟨3, 4, by decide⟩

/-- Five quarters of the share line. -/
def qFiveQuarters : RatV3 := ⟨5, 4, by decide⟩

/-- Werner reduction on the AB pair (trace over O), Phi state. -/
def T_IT3_werner_AB_stmt : Prop :=
  ∀ c s : RatV3, mEq (pTraceO (proj c s rho0Phi))
    (fun i j => gAdd (gMul (gOfRat (qMul c c)) (bellPhi i j))
                      (gMul (gOfRat (qMul s s)) (rho_circ i j)))

/-- Werner reduction on the OB pair (trace over A), Phi state. -/
def T_IT3_werner_OB_stmt : Prop :=
  ∀ c s : RatV3, mEq (pTraceA (proj c s rho0Phi))
    (fun i j => gAdd (gMul (gOfRat (qMul s s)) (bellPhi i j))
                      (gMul (gOfRat (qMul c c)) (rho_circ i j)))

/-- Werner reduction on the AB pair, Psi state. -/
def T_IT3_werner_AB_psi_stmt : Prop :=
  ∀ c s : RatV3, mEq (pTraceO (proj c s rho0Psi))
    (fun i j => gAdd (gMul (gOfRat (qMul c c)) (bellPsi i j))
                      (gMul (gOfRat (qMul s s)) (rho_circ i j)))

/-- Werner reduction on the OB pair, Psi state. -/
def T_IT3_werner_OB_psi_stmt : Prop :=
  ∀ c s : RatV3, mEq (pTraceA (proj c s rho0Psi))
    (fun i j => gAdd (gMul (gOfRat (qMul s s)) (bellPsi i j))
                      (gMul (gOfRat (qMul c c)) (rho_circ i j)))

/-- The OA marginal is circular on the light cone c^2 + s^2 = 1. -/
def T_IT3_werner_OA_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    mEq (pTraceB (proj c s rho0Phi)) rho_circ

/-- Vacuum-weight conservation, Phi state: pV(rhoAB) + pV(rhoOB) = 1/4. -/
def T_IT3_pv_conserve_phi_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    gEq (gAdd (pV (pTraceO (proj c s rho0Phi))) (pV (pTraceA (proj c s rho0Phi))))
        (gOfRat qQuarter)

/-- Vacuum-weight conservation, Psi state: pV(rhoAB) + pV(rhoOB) = 5/4. -/
def T_IT3_pv_conserve_psi_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    gEq (gAdd (pV (pTraceO (proj c s rho0Psi))) (pV (pTraceA (proj c s rho0Psi))))
        (gOfRat qFiveQuarters)

/-- The observation defect on the AB marginal: (3/2) c^4. -/
def T_IT3_ds2_AB_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    gEq (deltaS2 (pTraceO (proj c s rho0Phi)))
        (gOfRat (qMul qThreeHalves (qMul (qMul c c) (qMul c c))))

/-- The observation defect on the OB marginal: (3/2) s^4. -/
def T_IT3_ds2_OB_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    gEq (deltaS2 (pTraceA (proj c s rho0Phi)))
        (gOfRat (qMul qThreeHalves (qMul (qMul s s) (qMul s s))))

/-- The exact defect: 3/2 - (dS2_AB + dS2_OB) = 3 c^2 s^2 on the light cone. -/
def T_IT3_defect_exact_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    gEq (gSub (gOfRat qThreeHalves)
          (gAdd (deltaS2 (pTraceO (proj c s rho0Phi)))
                (deltaS2 (pTraceA (proj c s rho0Phi)))))
        (gOfRat (qMul (qMul qThree (qMul c c)) (qMul s s)))

/-- The algebraic defect in the two squeezing shares x = c^2 and y = s^2:
ΔEdefect = 3/2 - ((3/2) x^2 + (3/2) y^2). -/
def defectXY (x y : RatV3) : RatV3 :=
  qSub (qMul qThree qHalf)
    (qAdd (qMul (qMul qThree qHalf) (qMul x x))
          (qMul (qMul qThree qHalf) (qMul y y)))

/-- The vacuum locality shield at c = 1, s = 0: the OA partial trace is the
circular (1/4) I4, its vector share is the vacuum value, and the AB partial
trace is undisturbed (bellPhi). -/
def T_IT3_vac_locality_stmt : Prop :=
  mEq (pTraceB rhoVac) rho_circ ∧
    gEq (pV (pTraceB rhoVac)) (pV rho_circ) ∧
    mEq (pTraceO rhoVac) bellPhi

/-- The O-A swap permutation squares to the identity on Fin 8. -/
def T_IT3_s8_invol_stmt : Prop :=
  mEq (mMul S8 S8) (mOne 8)

/-- The defect algebra: with x + y = 1, defectXY x y = 3 x y. -/
def T_IT3_defect_identity_stmt : Prop :=
  ∀ x y : RatV3, qEq (qAdd x y) qOne →
    qEq (defectXY x y) (qMul (qMul qThree x) y)

/-- The defect is non-negative for squares x = c^2, y = s^2 with x + y = 1. -/
def T_IT3_defect_nonneg_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    qLe qZero (defectXY (qMul c c) (qMul s s))

/-- The defect vanishes exactly when c = 0 or s = 0. -/
def T_IT3_defect_zero_iff_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    (qEq (defectXY (qMul c c) (qMul s s)) qZero ↔ qEq c qZero ∨ qEq s qZero)

/-- The defect is bounded by 3/4 with equality exactly at c^2 = s^2 = 1/2. -/
def T_IT3_defect_max_stmt : Prop :=
  ∀ c s : RatV3, qEq (qAdd (qMul c c) (qMul s s)) qOne →
    qLe (defectXY (qMul c c) (qMul s s)) (qMul qThree qQuarter) ∧
    (qEq (defectXY (qMul c c) (qMul s s)) (qMul qThree qQuarter) ↔
      qEq (qMul c c) qHalf ∧ qEq (qMul s s) qHalf)

/-- The epsilon-quantified defect: with c^2 = 1 - 4 eps and s^2 = 4 eps,
defectXY = 12 eps (1 - 4 eps). -/
def T_IT3_defect_epsilon_stmt : Prop :=
  ∀ eps : RatV3,
    qEq (defectXY (qSub qOne (qMul qFour eps)) (qMul qFour eps))
        (qMul (qMul (qOfInt 12) eps) (qSub qOne (qMul qFour eps)))

/-- The exact eighth share. -/
def qEighth : RatV3 := ⟨1, 8, by decide⟩

/-- The defect peaks at eps = 1/8 with value 3/4. -/
def T_IT3_defect_peak_stmt : Prop :=
  qEq (defectXY (qSub qOne (qMul qFour qEighth)) (qMul qFour qEighth))
      (qMul qThree qQuarter)

/-- The finite two-target Gibbs comparison, algebraic surrogate:
4 p (1 - p) <= 1 with equality exactly at p = 1/2. -/
def T_IT3_gibbs_stmt : Prop :=
  ∀ p : RatV3, qLe qZero p → qLe p qOne →
    qLe (qMul (qMul qFour p) (qSub qOne p)) qOne ∧
      (qEq (qMul (qMul qFour p) (qSub qOne p)) qOne ↔ qEq p qHalf)

/-! ## Pillar VI — inductive N-body saturation -/

/-- The three N-body regimes: zero contribution, sub-saturation, overflow. -/
inductive Regime : Nat → Prop
  | zero : Regime 0
  | sub (n : Nat) : 1 ≤ n → n ≤ 3 → Regime n
  | overflow (n : Nat) : 4 ≤ n → Regime n

/-- Every n lands in one of the three regimes. -/
def T_IT3_regime_total_stmt : Prop :=
  ∀ n : Nat, Regime n

/-- The saturation overflow O(n) = 2^(n+1) - 16. -/
def overflowO (n : Nat) : Nat := 2 ^ (n + 1) - 16

/-- The accessible dimension, capped at 18. -/
def accessibleDim (n : Nat) : Nat := if n ≤ 18 then n else 18

/-- Every n at or above four has a positive saturation overflow. -/
def T_IT3_overflow_pos_stmt : Prop :=
  ∀ n : Nat, 4 ≤ n → 0 < overflowO n

/-- The accessible dimension is always at most 18 and agrees with n up to 18. -/
def T_IT3_dim_cap_stmt : Prop :=
  (∀ n : Nat, accessibleDim n ≤ 18) ∧
    (∀ n : Nat, n ≤ 18 → accessibleDim n = n)

/-- The saturation statement: at or above four the overflow is positive and the
accessible dimension is capped at 18. -/
def T_IT3_saturation_stmt : Prop :=
  ∀ n : Nat, 4 ≤ n → 0 < overflowO n ∧ accessibleDim n ≤ 18

/-! ## The six pillar packages and the capstone -/

def T_IT3_Pillar1_stmt : Prop :=
  T_IT3_sr_deficit_cross_stmt ∧ T_IT3_sr_mass_sq_pos_stmt ∧
    T_IT3_sr_subluminal_pos_stmt ∧ T_IT3_sr_unwind_cancel_stmt

def T_IT3_Pillar2_stmt : Prop :=
  T_IT3_ep_lapse_stmt ∧ T_IT3_ep_projector_stmt ∧ T_IT3_ep_shift_stmt

def T_IT3_Pillar3_stmt : Prop :=
  T_IT3_frame_orth_stmt ∧ T_IT3_frame_trace_stmt ∧ T_IT3_split_total_stmt ∧
    T_IT3_involution_bijective_stmt ∧ T_IT3_schur_stmt

def T_IT3_Pillar4_stmt : Prop :=
  T_IT3_pigeonhole3_stmt ∧ T_IT3_pigeonhole2_stmt ∧ T_IT3_rung3_floor_stmt

def T_IT3_Pillar5_stmt : Prop :=
  T_IT3_vac_locality_stmt ∧ T_IT3_s8_invol_stmt ∧
    T_IT3_werner_AB_stmt ∧ T_IT3_werner_OB_stmt ∧
    T_IT3_werner_AB_psi_stmt ∧ T_IT3_werner_OB_psi_stmt ∧
    T_IT3_werner_OA_stmt ∧ T_IT3_pv_conserve_phi_stmt ∧
    T_IT3_pv_conserve_psi_stmt ∧ T_IT3_ds2_AB_stmt ∧
    T_IT3_ds2_OB_stmt ∧ T_IT3_defect_exact_stmt ∧
    T_IT3_defect_identity_stmt ∧ T_IT3_defect_nonneg_stmt ∧
    T_IT3_defect_zero_iff_stmt ∧ T_IT3_defect_max_stmt ∧
    T_IT3_defect_epsilon_stmt ∧ T_IT3_defect_peak_stmt ∧ T_IT3_gibbs_stmt

def T_IT3_Pillar6_stmt : Prop :=
  T_IT3_regime_total_stmt ∧ T_IT3_overflow_pos_stmt ∧
    T_IT3_dim_cap_stmt ∧ T_IT3_saturation_stmt

/-- The capstone: all six pillars conjoined. -/
def T_IT3_AbsoluteRelativity_stmt : Prop :=
  T_IT3_Pillar1_stmt ∧ T_IT3_Pillar2_stmt ∧ T_IT3_Pillar3_stmt ∧
    T_IT3_Pillar4_stmt ∧ T_IT3_Pillar5_stmt ∧ T_IT3_Pillar6_stmt


/-! ## D. the block cards -/

/-!
@block D.IT.3.1 | Special-Relativity Shares, the Conformal Lapse, the Frame Permutation and the 25-Index Involution | Definition | Math
@type op("lapseSq") : bb(Q) -> bb(Q) ; op("projTr") : NN ; op("permInv") : [4] -> [4] ; op("framePerm") : op("Mat")(4) ; op("splitTheta") : NN ; op("inv25") : [25] -> [25] ; op("negCoreDim"), op("neuCoreDim") : NN
@semantics op("lapseSq")(eps) := 1 - 4 eps ; op("projTr") := 26 - 2 ; op("permInv")(i) := 1 (i = 0) ; op("permInv")(i) := 0 (i = 1) ; op("permInv")(i) := i (else) ; op("framePerm")(i, j) := 1 (j = op("permInv")(i)) ; op("framePerm")(i, j) := 0 (else) ; op("splitTheta") := 15 ; op("inv25")(i) := 1 (i = 0) ; op("inv25")(i) := 0 (i = 1) ; op("inv25")(i) := i (else) ; op("negCoreDim") := 6 ; op("neuCoreDim") := 10
@basis D.BT.1.1, D.BT.3.3, D.BT.3.4
@math The conformal lapse square is one minus four eps. The projector trace is 26 minus 2, the permutation on the four frame directions swaps zero and one and fixes two and three, and its permutation matrix has unit entry where the column is the image of the row. The Theta-star split has size 15 and the involution on the 25 indices swaps zero and one and fixes the rest. The negative core has dimension 6 and the positive core has dimension 10.
@phys The conformal lapse square Omega^2 = 1 - 4 eps, the universal 24-direction projector (26 - 2 = 24 = 6 * 4), the frame permutation of the force matrix, the 11 + Theta-star split with Theta-star = 15, the 25-index involution and the Schur split 16 = 6 + 10 are the equivalence-principle and frame-covariance readouts of the isotopic tier; the values are exact natural and rational shares.
@decl Qubiticks.IT3.lapseSq
@decl Qubiticks.IT3.projTr
@decl Qubiticks.IT3.permInv
@decl Qubiticks.IT3.framePerm
@decl Qubiticks.IT3.splitTheta
@decl Qubiticks.IT3.inv25
@decl Qubiticks.IT3.negCoreDim
@decl Qubiticks.IT3.neuCoreDim

@block D.IT.3.2 | The Rung-Three Floor and the Eight-Dimensional Three-Body Observation-Defect Data | Definition | Math
@type op("Rung3Floor") := { op("V") : NN, op("d") : NN, op("boundary") : [NN], 4 <= op("V"), op("d") <= 3, op("boundary") = [] } ; op("rung3Exact") : op("Rung3Floor") ; op("bellPhi"), op("bellPsi") : op("Mat")(4) ; op("rho0Phi"), op("rho0Psi") : op("Mat")(8) ; op("swapOA8") : [8] -> [8] ; op("S8") : op("Mat")(8) ; op("Uop") : bb(Q) times bb(Q) -> op("Mat")(8) ; op("lift8lo"), op("lift8hi") : [4] -> [8] ; op("obIdx"), op("oaIdx") : [4] times [2] -> [8] ; op("pTraceO"), op("pTraceA"), op("pTraceB") : op("Mat")(8) -> op("Mat")(4) ; op("rhoVac") : op("Mat")(8) ; op("deltaS2") : op("Mat")(4) -> bb(Q)[i] ; op("proj") : bb(Q) times bb(Q) times op("Mat")(8) -> op("Mat")(8)
@semantics op("rung3Exact") := (4, 3, []) ; op("bellPhi")(i, j) := 1/2 ((i = 0 or i = 3) and (j = 0 or j = 3)) ; op("bellPhi")(i, j) := 0 (else) ; op("bellPsi")(i, j) := 1/2 ((i = 1 or i = 2) and (j = 1 or j = 2) and ((i = 1 and j = 1) or (i = 2 and j = 2))) ; op("bellPsi")(i, j) := -1/2 ((i = 1 or i = 2) and (j = 1 or j = 2)) ; op("bellPsi")(i, j) := 0 (else) ; op("rho0Phi")(i, j) := 1/4 ((i/4 = j/4) and ((i/2) mod 2 = i mod 2) and ((j/2) mod 2 = j mod 2)) ; op("rho0Phi")(i, j) := 0 (else) ; op("rho0Psi")(i, j) := 1/4 ((i/4 = j/4) and ((i/2) mod 2 != i mod 2) and ((j/2) mod 2 != j mod 2) and ((i/2) mod 2 = (j/2) mod 2)) ; op("rho0Psi")(i, j) := -1/4 ((i/4 = j/4) and ((i/2) mod 2 != i mod 2) and ((j/2) mod 2 != j mod 2)) ; op("rho0Psi")(i, j) := 0 (else) ; op("swapOA8")(i) := 4 (i = 2) ; op("swapOA8")(i) := 5 (i = 3) ; op("swapOA8")(i) := 2 (i = 4) ; op("swapOA8")(i) := 3 (i = 5) ; op("swapOA8")(i) := i (else) ; op("S8")(i, j) := 1 (j = op("swapOA8")(i)) ; op("S8")(i, j) := 0 (else) ; op("Uop")(c, s)(i, j) := c (i = j) + i s (j = op("swapOA8")(i)) ; op("lift8lo")(k) := k ; op("lift8hi")(k) := k + 4 ; op("obIdx")(k, a) := 0 (k = 0 and a = 0) ; op("obIdx")(k, a) := 2 (k = 0 and a = 1) ; op("obIdx")(k, a) := 1 (k = 1 and a = 0) ; op("obIdx")(k, a) := 3 (k = 1 and a = 1) ; op("obIdx")(k, a) := 4 (k = 2 and a = 0) ; op("obIdx")(k, a) := 6 (k = 2 and a = 1) ; op("obIdx")(k, a) := 5 (k = 3 and a = 0) ; op("obIdx")(k, a) := 7 (else) ; op("oaIdx")(k, b) := 2 k + b ; op("pTraceO")(A)(k, l) := A(op("lift8lo")(k), op("lift8lo")(l)) + A(op("lift8hi")(k), op("lift8hi")(l)) ; op("pTraceA")(A)(k, l) := A(op("obIdx")(k, 0), op("obIdx")(l, 0)) + A(op("obIdx")(k, 1), op("obIdx")(l, 1)) ; op("pTraceB")(A)(k, l) := A(op("oaIdx")(k, 0), op("oaIdx")(l, 0)) + A(op("oaIdx")(k, 1), op("oaIdx")(l, 1)) ; op("rhoVac") := op("Uop")(1, 0) op("rho0Phi") op("Uop")(1, 0)^dagger ; op("deltaS2")(A) := 2 op("Tr")((A - rho_"circ") (A - rho_"circ")) ; op("proj")(c, s, rho_0) := op("Uop")(c, s) rho_0 op("Uop")(c, s)^dagger
@basis D.IT.3.1, D.BT.3.3, D.BT.3.4, D.BT.1.1
@math A rung-3 floor is a finite vertex count V at least four, a dimension d at most three, an empty boundary list, with the exact witness (4, 3, []). The Bell projectors bellPhi and bellPsi are the unnormalised rank-one projectors on the even and odd Bell directions; rho0Phi and rho0Psi are the initial O-A-B states with the 1/4 quarter entries and the antisymmetric sign pattern. The O-A leg swap on the eight sites exchanges 2 with 4 and 3 with 5 and fixes 0, 1, 6, 7; its permutation matrix is S8 and the probe unitary is U(c, s) = c times the identity plus i s times S8. The index lifts, the OB and OA pair insertions, and the three partial traces over O, A and B give the three 4-by-4 marginals; the vacuum state is U(1, 0) rho0Phi U(1, 0)^dagger, the observation defect is twice the trace of (A - rho_circ)^2, and proj is the conjugation channel U(c, s) rho0 U(c, s)^dagger.
@phys The rung-3 floor package (V at least 4, d at most 3, empty boundary), the exact three-body O-A-B Bell states on the 8-dimensional three-qubit space, the O-A swap and probe unitary U_OA(c, s), the three partial traces and the vacuum state, the expectation defect Delta S2 = 2 tr((rho - rho_circ)^2) and the conjugation channel are the three-body O-A-B observation-defect readouts of the isotopic tier; the entries are exact Gaussian shares.
@decl Qubiticks.IT3.Rung3Floor
@decl Qubiticks.IT3.rung3Exact
@decl Qubiticks.IT3.bellPhi
@decl Qubiticks.IT3.bellPsi
@decl Qubiticks.IT3.rho0Phi
@decl Qubiticks.IT3.rho0Psi
@decl Qubiticks.IT3.swapOA8
@decl Qubiticks.IT3.S8
@decl Qubiticks.IT3.Uop
@decl Qubiticks.IT3.lift8lo
@decl Qubiticks.IT3.lift8hi
@decl Qubiticks.IT3.obIdx
@decl Qubiticks.IT3.oaIdx
@decl Qubiticks.IT3.pTraceO
@decl Qubiticks.IT3.pTraceA
@decl Qubiticks.IT3.pTraceB
@decl Qubiticks.IT3.rhoVac
@decl Qubiticks.IT3.deltaS2
@decl Qubiticks.IT3.proj

@block D.IT.3.3 | Share Constants, the Two-Share Defect and the Three-Regime Induction | Definition | Math
@type op("qThreeHalves"), op("qThreeQuarters"), op("qFiveQuarters"), op("qEighth") : bb(Q) ; op("defectXY") : bb(Q) times bb(Q) -> bb(Q) ; op("Regime") : NN -> op("Prop") ; op("overflowO"), op("accessibleDim") : NN -> NN
@semantics op("qThreeHalves") := 3/2 ; op("qThreeQuarters") := 3/4 ; op("qFiveQuarters") := 5/4 ; op("defectXY")(x, y) := 3/2 - ((3/2) x^2 + (3/2) y^2) ; op("qEighth") := 1/8 ; op("Regime")(0) ; op("Regime")(n) (1 <= n and n <= 3) ; op("Regime")(n) (4 <= n) ; op("overflowO")(n) := 2^(n + 1) - 16 ; op("accessibleDim")(n) := n (n <= 18) ; op("accessibleDim")(n) := 18 (else)
@basis D.IT.3.2, D.IT.3.1, D.BT.1.1
@math The exact shares are three halves, three quarters, five quarters and one eighth. The two-share defect is three halves minus three halves times (x squared plus y squared). The N-body regime predicate holds at zero, in the sub-saturation range one to three, and in the overflow range from four; the saturation overflow is two to the n+1 minus sixteen, and the accessible dimension is n up to eighteen and eighteen above it.
@phys The exact observation-defect shares (3/2, 3/4, 5/4, 1/8), the two-share defect 3/2 - (3/2)(x^2 + y^2), the three N-body regimes (zero, sub-saturation, overflow), the saturation overflow O(n) = 2^(n+1) - 16 and the accessible-dimension cap 18 are the inductive saturation and defect readouts of the isotopic tier; the data are exact natural and rational shares.
@decl Qubiticks.IT3.qThreeHalves
@decl Qubiticks.IT3.qThreeQuarters
@decl Qubiticks.IT3.qFiveQuarters
@decl Qubiticks.IT3.defectXY
@decl Qubiticks.IT3.qEighth
@decl Qubiticks.IT3.Regime
@decl Qubiticks.IT3.overflowO
@decl Qubiticks.IT3.accessibleDim

@block T.IT.3.1 | Special Relativity: the Cross-Multiplied Deficit, Positive Mass Square, Subluminal Positivity and Unwinding | Theorem | Math
@stmt forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2 ; forall m : bb(Q) ; 0 < m ==> 0 < m^2 ; forall E, p : bb(Q) ; p < E ==> 0 < E - p ; forall k : bb(Q) ; k - k = 0
@basis D.IT.3.1, D.BT.1.1, D.BT.3.3
@math On the mass shell E^2 = m^2 + p^2 the product (E - p)(E + p) equals m^2. A positive mass has positive square, a subluminal energy p below E gives a positive deficit E - p, and every share unwinds to zero when subtracted from itself.
@phys The special-relativity deficit (E - p)(E + p) = m^2 on the mass shell, the positivity of the squared mass, the subluminal deficit E - p > 0 and the exact unwinding k - k = 0 are the SR subluminal-deficit readouts of the isotopic tier; the shares are exact rationals.
@proof forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2 | [D.IT.3.1, D.BT.1.1]
@proof forall m : bb(Q) ; 0 < m ==> 0 < m^2 | [D.BT.1.1]
@proof forall E, p : bb(Q) ; p < E ==> 0 < E - p | [D.BT.1.1]
@proof forall k : bb(Q) ; k - k = 0 | [D.BT.1.1, D.BT.3.3]
@decl Qubiticks.IT3.T_IT3_sr_deficit_cross
@decl Qubiticks.IT3.T_IT3_sr_mass_sq_pos
@decl Qubiticks.IT3.T_IT3_sr_subluminal_pos
@decl Qubiticks.IT3.T_IT3_sr_unwind_cancel

@block T.IT.3.2 | Equivalence Principle: the Conformal Lapse, the 24-Direction Projector and the Unrestricted Shift | Theorem | Math
@stmt forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1 ; op("projTr") = 24 and op("projTr") = 6 * 4 ; forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q
@basis D.IT.3.1, D.BT.1.1
@math The conformal lapse square plus four eps equals one; the projector trace is 24 and 24 is 6 times 4; and adding a non-negative share to the shift never decreases it.
@phys The conformal lapse law Omega^2 + 4 eps = 1, the universal 24-direction projector count 26 - 2 = 24 = 6 * 4, and the unrestricted shift monotonicity w <= w + Q for non-negative Q are the equivalence-principle readouts of the isotopic tier; the shares are exact rationals.
@proof forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1 | [D.IT.3.1, D.BT.1.1]
@proof op("projTr") = 24 and op("projTr") = 6 * 4 | [D.IT.3.1]
@proof forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q | [D.BT.1.1]
@decl Qubiticks.IT3.T_IT3_ep_lapse
@decl Qubiticks.IT3.T_IT3_ep_projector
@decl Qubiticks.IT3.T_IT3_ep_shift

@block T.IT.3.3 | Force-Matrix Frame Covariance: Orthogonality, Trace Invariance, the 11 + 15 Total, the 25-Index Involution and the Schur Split | Theorem | Math
@stmt op("framePerm") op("framePerm")^T = 1 ; forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M) ; 11 + op("splitTheta") = 26 ; (forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b) ; 16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim")
@basis D.IT.3.1, D.BT.1.1, D.BT.3.3
@math The frame permutation matrix is orthogonal. Conjugation by it preserves the trace of every 4-by-4 matrix. The 11 plus Theta-star split with Theta-star = 15 totals 26. The 25-index involution is injective and surjective. The negative-core Schur split gives 16 - 6 = 10 and 16 = 6 + 10.
@phys The orthogonality and trace invariance of the force-matrix frame permutation, the 11 + Theta-star total 26, the bijective 25-index involution and the Schur split 16 = 6 + 10 are the frame-covariance readouts of the isotopic tier; the values are exact natural and rational shares.
@proof op("framePerm") op("framePerm")^T = 1 | [D.IT.3.1, D.BT.3.3]
@proof forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M) | [D.IT.3.1, D.BT.3.3]
@proof 11 + op("splitTheta") = 26 | [D.IT.3.1]
@proof (forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b) | [D.IT.3.1]
@proof 16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim") | [D.IT.3.1]
@decl Qubiticks.IT3.T_IT3_frame_orth
@decl Qubiticks.IT3.T_IT3_frame_trace
@decl Qubiticks.IT3.T_IT3_split_total
@decl Qubiticks.IT3.T_IT3_involution_bijective
@decl Qubiticks.IT3.T_IT3_schur

@block T.IT.3.4 | The Finite Pigeonhole Laws and the Rung-Three Floor | Theorem | Math
@stmt forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b) ; forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b) ; exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = []
@basis D.IT.3.1, D.BT.1.1
@math A map from L slots to three values has a repeated image when L exceeds three; a map from L slots to two values has a repeated image when L exceeds two; and the rung-3 floor package is inhabited by a witness with four vertices, dimension three and empty boundary.
@phys The finite pigeonhole laws for the Fin L into Fin 3 and Fin L into Fin 2 seals, and the inhabited rung-3 floor package (V = 4, d = 3, empty boundary) are the local colour seal and rung-three floor readouts of the isotopic tier; the data are exact natural arithmetic.
@proof forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b) | [D.IT.3.1, D.BT.1.1]
@proof forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b) | [D.IT.3.1, D.BT.1.1]
@proof exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = [] | [D.IT.3.1, D.IT.3.2]
@decl Qubiticks.IT3.T_IT3_pigeonhole3
@decl Qubiticks.IT3.T_IT3_pigeonhole2
@decl Qubiticks.IT3.T_IT3_rung3_floor

@block T.IT.3.5 | The 8x8 Three-Body O-A-B Observation-Defect Centrepiece | Theorem | Math
@stmt op("S8") op("S8") = 1 ; op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi") ; forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ" ; forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ" ; forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ" ; forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ" ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ" ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4 ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4 ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4 ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4 ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2 ; forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2) ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0) ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2) ; forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps) ; op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4 ; forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2)
@basis D.IT.3.2, D.IT.3.1, D.IT.3.3, D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The O-A swap permutation squares to the identity. The vacuum OA partial trace is the circular quarter identity, its vacuum weight is the circular vacuum weight, and the AB partial trace is the Bell projector. The four Werner reductions hold: on the Phi state the AB marginal is c^2 bellPhi plus s^2 rho_circ and the OB marginal is s^2 bellPhi plus c^2 rho_circ; on the Psi state the AB marginal is c^2 bellPsi plus s^2 rho_circ and the OB marginal is s^2 bellPsi plus c^2 rho_circ. On the light cone c^2 + s^2 = 1 the OA marginal is circular, the vacuum weights of the AB and OB marginals sum to 1/4 for the Phi state and to 5/4 for the Psi state, the two observation defects are (3/2) c^4 and (3/2) s^4, and their deficit below 3/2 is 3 c^2 s^2. In the two-share variables with x + y = 1 the defect is 3 x y; for squared shares on the light cone it is non-negative, vanishes exactly when c = 0 or s = 0, is at most 3/4 with equality exactly when c^2 = s^2 = 1/2, equals 12 eps (1 - 4 eps) on the epsilon line, peaks at the eighth share with value 3/4, and the Gibbs comparison 4 p (1 - p) <= 1 holds with equality exactly at p = 1/2.
@phys The three-body O-A-B centrepiece on GMat 8: the O-A swap involution, the vacuum locality shield, the four Werner reductions, the circular OA marginal on the light cone, the vacuum-weight conservation 1/4 and 5/4, the phase defect (3/2) c^4 + (3/2) s^4 = 3/2 - 3 c^2 s^2, the exact defect 12 eps (1 - 4 eps) with peak 3/4 at the eighth share, and the Gibbs comparison are the three-body O-A-B observation-defect readouts of the isotopic tier; the entries are exact Gaussian shares.
@proof op("S8") op("S8") = 1 | [D.IT.3.2]
@proof op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi") | [D.IT.3.2, D.BT.3.4]
@proof forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ" and op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ" and op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ" and op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ" | [D.IT.3.2, D.BT.3.4]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ" | [D.IT.3.2, D.BT.3.4]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4 and op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4 | [D.IT.3.2, D.BT.3.4]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4 and op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4 | [D.IT.3.2, D.BT.3.4]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2 | [D.IT.3.2, D.IT.3.3, D.BT.3.4]
@proof forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y | [D.IT.3.3, D.BT.1.1]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2) and (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0) and op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2) | [D.IT.3.3, D.IT.3.2, D.BT.1.1]
@proof forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps) and op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4 | [D.IT.3.3, D.BT.1.1]
@proof forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2) | [D.IT.3.3, D.BT.1.1]
@decl Qubiticks.IT3.T_IT3_s8_invol
@decl Qubiticks.IT3.T_IT3_vac_locality
@decl Qubiticks.IT3.T_IT3_werner_AB
@decl Qubiticks.IT3.T_IT3_werner_OB
@decl Qubiticks.IT3.T_IT3_werner_AB_psi
@decl Qubiticks.IT3.T_IT3_werner_OB_psi
@decl Qubiticks.IT3.T_IT3_werner_OA
@decl Qubiticks.IT3.T_IT3_pv_conserve_phi
@decl Qubiticks.IT3.T_IT3_pv_conserve_psi
@decl Qubiticks.IT3.T_IT3_ds2_AB
@decl Qubiticks.IT3.T_IT3_ds2_OB
@decl Qubiticks.IT3.T_IT3_defect_exact
@decl Qubiticks.IT3.T_IT3_defect_identity
@decl Qubiticks.IT3.T_IT3_defect_nonneg
@decl Qubiticks.IT3.T_IT3_defect_zero_iff
@decl Qubiticks.IT3.T_IT3_defect_max
@decl Qubiticks.IT3.T_IT3_defect_epsilon
@decl Qubiticks.IT3.T_IT3_defect_peak
@decl Qubiticks.IT3.T_IT3_gibbs
@block T.IT.3.6 | Inductive N-Body Saturation, the Six Pillar Packages and the Capstone | Theorem | Math
@stmt forall n : NN ; op("Regime")(n) ; forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) ; (forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n) ; forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18 ; ((forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2) and (forall m : bb(Q) ; 0 < m ==> 0 < m^2) and (forall E, p : bb(Q) ; p < E ==> 0 < E - p) and (forall k : bb(Q) ; k - k = 0)) ; ((forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1) and (op("projTr") = 24 and op("projTr") = 6 * 4) and (forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q)) ; ((op("framePerm") op("framePerm")^T = 1) and (forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M)) and (11 + op("splitTheta") = 26) and ((forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b)) and (16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim"))) ; ((forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b)) and (forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b)) and (exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = [])) ; ((op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi")) and (op("S8") op("S8") = 1) and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2) and (forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2)) and (forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps)) and (op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4) and (forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2))) ; ((forall n : NN ; op("Regime")(n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n)) and ((forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18)) ; ((forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2) and (forall m : bb(Q) ; 0 < m ==> 0 < m^2) and (forall E, p : bb(Q) ; p < E ==> 0 < E - p) and (forall k : bb(Q) ; k - k = 0)) and ((forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1) and (op("projTr") = 24 and op("projTr") = 6 * 4) and (forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q)) and ((op("framePerm") op("framePerm")^T = 1) and (forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M)) and (11 + op("splitTheta") = 26) and ((forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b)) and (16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim"))) and ((forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b)) and (forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b)) and (exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = [])) and ((op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi")) and (op("S8") op("S8") = 1) and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2) and (forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2)) and (forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps)) and (op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4) and (forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2))) and ((forall n : NN ; op("Regime")(n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n)) and ((forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18))
@basis D.IT.3.1, D.IT.3.2, D.IT.3.3, D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The three-regime predicate Regime is total on the natural numbers; every n at or above four has a positive saturation overflow; the accessible dimension is at most eighteen and agrees with n up to eighteen; and every n at or above four is simultaneously overflow-positive and dimension-capped. The six pillar packages conjoin the identities proved above: pillar one is the four special-relativity statements, pillar two is the conformal lapse, the 24-direction projector and the shift monotonicity, pillar three is the frame orthogonality, trace invariance, 11 + Theta-star total, 25-index involution and Schur split, pillar four is the two pigeonhole laws and the rung-3 floor, pillar five is the nineteen O-A-B three-body identities (locality shield, swap involution, Werner reductions, circular OA marginal, vacuum-weight conservation, defects, two-share identity, non-negativity, zero condition, maximum, epsilon and peak forms, and the Gibbs comparison), and pillar six is the induction package. The capstone is the conjunction of all six pillars.
@phys The inductive N-body saturation package (three regimes, overflow O(n) = 2^(n+1) - 16 > 0 at n at least 4, accessible-dimension cap 18) and the six pillar packages with their capstone conjoining the SR deficit, equivalence-principle lapse, frame covariance, local colour seal, 3-body O-A-B Werner observation defect and saturation are the absolute-relativity readouts of the isotopic tier; the shares are exact rationals and the integers exact.
@proof forall n : NN ; op("Regime")(n) | [D.IT.3.3]
@proof forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) | [D.IT.3.3]
@proof (forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n) | [D.IT.3.3]
@proof forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18 | [D.IT.3.3]
@proof ((forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2) and (forall m : bb(Q) ; 0 < m ==> 0 < m^2) and (forall E, p : bb(Q) ; p < E ==> 0 < E - p) and (forall k : bb(Q) ; k - k = 0)) | [D.IT.3.1, D.BT.1.1]
@proof ((forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1) and (op("projTr") = 24 and op("projTr") = 6 * 4) and (forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q)) | [D.IT.3.1, D.BT.1.1]
@proof ((op("framePerm") op("framePerm")^T = 1) and (forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M)) and (11 + op("splitTheta") = 26) and ((forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b)) and (16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim"))) | [D.IT.3.1, D.BT.3.3]
@proof ((forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b)) and (forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b)) and (exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = [])) | [D.IT.3.1, D.IT.3.2]
@proof ((op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi")) and (op("S8") op("S8") = 1) and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2) and (forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2)) and (forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps)) and (op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4) and (forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2))) | [D.IT.3.2, D.IT.3.3, D.BT.3.4]
@proof ((forall n : NN ; op("Regime")(n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n)) and ((forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18)) | [D.IT.3.3]
@proof ((forall E, p, m : bb(Q) ; E^2 = m^2 + p^2 ==> (E - p)(E + p) = m^2) and (forall m : bb(Q) ; 0 < m ==> 0 < m^2) and (forall E, p : bb(Q) ; p < E ==> 0 < E - p) and (forall k : bb(Q) ; k - k = 0)) and ((forall eps : bb(Q) ; op("lapseSq")(eps) + 4 eps = 1) and (op("projTr") = 24 and op("projTr") = 6 * 4) and (forall w, Q : bb(Q) ; 0 <= Q ==> w <= w + Q)) and ((op("framePerm") op("framePerm")^T = 1) and (forall M : op("Mat")(4) ; op("Tr")(op("framePerm")^T M op("framePerm")) = op("Tr")(M)) and (11 + op("splitTheta") = 26) and ((forall a, b : [25] ; op("inv25")(a) = op("inv25")(b) ==> a = b) and (forall b : [25] ; exists a : [25] ; op("inv25")(a) = b)) and (16 - op("negCoreDim") = 10 and 16 = op("negCoreDim") + op("neuCoreDim"))) and ((forall L : NN ; 3 < L ==> forall f : [L] -> [3] ; exists a, b : [L] ; a != b and f(a) = f(b)) and (forall L : NN ; 2 < L ==> forall g : [L] -> [2] ; exists a, b : [L] ; a != b and g(a) = g(b)) and (exists r : op("Rung3Floor") ; op("V")(r) = 4 and op("d")(r) = 3 and op("boundary")(r) = [])) and ((op("pTraceB")(op("rhoVac")) = rho_"circ" and op("pV")(op("pTraceB")(op("rhoVac"))) = op("pV")(rho_"circ") and op("pTraceO")(op("rhoVac")) = op("bellPhi")) and (op("S8") op("S8") = 1) and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Phi"))) = c^2 op("bellPhi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Phi"))) = s^2 op("bellPhi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceO")(op("proj")(c, s, op("rho0Psi"))) = c^2 op("bellPsi") + s^2 rho_"circ") and (forall c, s : bb(Q) ; op("pTraceA")(op("proj")(c, s, op("rho0Psi"))) = s^2 op("bellPsi") + c^2 rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pTraceB")(op("proj")(c, s, op("rho0Phi"))) = rho_"circ") and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = 1/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("pV")(op("pTraceO")(op("proj")(c, s, op("rho0Psi")))) + op("pV")(op("pTraceA")(op("proj")(c, s, op("rho0Psi")))) = 5/4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) = (3/2) c^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi")))) = (3/2) s^4) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 3/2 - (op("deltaS2")(op("pTraceO")(op("proj")(c, s, op("rho0Phi")))) + op("deltaS2")(op("pTraceA")(op("proj")(c, s, op("rho0Phi"))))) = 3 c^2 s^2) and (forall x, y : bb(Q) ; x + y = 1 ==> op("defectXY")(x, y) = 3 x y) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> 0 <= op("defectXY")(c^2, s^2)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> (op("defectXY")(c^2, s^2) = 0 <=> c = 0 or s = 0)) and (forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("defectXY")(c^2, s^2) <= 3/4 and (op("defectXY")(c^2, s^2) = 3/4 <=> c^2 = 1/2 and s^2 = 1/2)) and (forall eps : bb(Q) ; op("defectXY")(1 - 4 eps, 4 eps) = 12 eps (1 - 4 eps)) and (op("defectXY")(1 - 4 op("qEighth"), 4 op("qEighth")) = 3/4) and (forall p : bb(Q) ; 0 <= p and p <= 1 ==> 4 p (1 - p) <= 1 and (4 p (1 - p) = 1 <=> p = 1/2))) and ((forall n : NN ; op("Regime")(n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n)) and ((forall n : NN ; op("accessibleDim")(n) <= 18) and (forall n : NN ; n <= 18 ==> op("accessibleDim")(n) = n)) and (forall n : NN ; 4 <= n ==> 0 < op("overflowO")(n) and op("accessibleDim")(n) <= 18)) | [D.IT.3.1, D.IT.3.2, D.IT.3.3, D.BT.3.4, D.BT.1.1]
@decl Qubiticks.IT3.T_IT3_regime_total
@decl Qubiticks.IT3.T_IT3_overflow_pos
@decl Qubiticks.IT3.T_IT3_dim_cap
@decl Qubiticks.IT3.T_IT3_saturation
@decl Qubiticks.IT3.T_IT3_Pillar1
@decl Qubiticks.IT3.T_IT3_Pillar2
@decl Qubiticks.IT3.T_IT3_Pillar3
@decl Qubiticks.IT3.T_IT3_Pillar4
@decl Qubiticks.IT3.T_IT3_Pillar5
@decl Qubiticks.IT3.T_IT3_Pillar6
@decl Qubiticks.IT3.T_IT3_AbsoluteRelativity
-/

end IT3

end Qubiticks
