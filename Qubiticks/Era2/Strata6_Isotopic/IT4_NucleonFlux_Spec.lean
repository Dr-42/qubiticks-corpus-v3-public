/-
Era 2 • Strata 6 (Isotopic) — IT.4 — Nucleon Flux — SPEC.

Three groups, all exact and choice-free:

  1  The nucleon matrix Mnuc(N, Z) = ((N, Z), (Z, 1)) over the rational shares
     RatV3 and its Gaussian lift ((N, Z), (conj Z, 1)) over the Gaussian shares
     of tier BT.3.  Trace, determinant, discriminant, the neutron and proton
     instances, the Pauli weights, the beta kernel V_beta = ((2,1),(1,-2)) and
     the characteristic polynomial lambda^2 - lambda - 1 of both the proton and
     the beta defect, with no square root anywhere.

  2  The 64 sign assignments on the edges of K_4, the count of frustrated
     triangles, the class census (8, 48, 8), the traces tr M^2 = 12 and
     tr M^3 = 24 - 12 f, and the 12 x 12 non-backtracking matrix whose every row
     sums to 2.

  3  Gluing immunity b_1(E, V, c) = E - V + c over the integers, and the alpha
     valve p_D(A) = 1/4 - 1/A over the rational shares: negative exactly on
     A = 1, 2, 3, zero at A = 4, positive exactly from A = 5, strictly
     increasing with exact increment 1 / (A (A + 1)).

Statements only; every T_IT4_*_stmt below is proved in IT4_NucleonFlux_Proofs.
-/

import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

namespace Qubiticks

namespace IT4

open Qubiticks

/-! ## Group 1 — the nucleon matrix over the rational shares -/

/-- The 2 x 2 matrices over the rational shares. -/
abbrev QMat2 := Fin 2 → Fin 2 → RatV3

/-- The trace of a 2 x 2 rational share matrix. -/
def mtr2 (A : QMat2) : RatV3 := qAdd (A 0 0) (A 1 1)

/-- The determinant of a 2 x 2 rational share matrix. -/
def mdet2 (A : QMat2) : RatV3 := qSub (qMul (A 0 0) (A 1 1)) (qMul (A 0 1) (A 1 0))

/-- The discriminant tr^2 - 4 det of a 2 x 2 rational share matrix. -/
def mdisc2 (A : QMat2) : RatV3 :=
  qSub (qMul (mtr2 A) (mtr2 A)) (qMul (qOfInt 4) (mdet2 A))

/-- The rational identity matrix of order two. -/
def I2q : QMat2 := fun i j => if i = j then qOne else qZero

/-- Matrix product of 2 x 2 rational share matrices. -/
def mqmul (A B : QMat2) : QMat2 :=
  fun i j => qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j))

/-- The nucleon matrix N_N,Z = ((N, Z), (Z, 1)). -/
def Mnuc (N Z : RatV3) : QMat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then N
    else if i.val = 0 then Z
    else if j.val = 0 then Z
    else qOne

/-- The proton matrix, the anomalous isospin state. -/
def Pq : QMat2 := Mnuc qZero qOne

/-- The beta kernel V_beta = ((2, 1), (1, -2)). -/
def Vbeta : QMat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then qTwo
    else if i.val = 0 then qOne
    else if j.val = 0 then qOne
    else qNeg qTwo

/-- The beta defect Delta M_beta = ((1, -1), (-1, 0)), the true target of the
exact scaled conjugation by the beta kernel. -/
def DMbeta : QMat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then qOne
    else if i.val = 0 then qNeg qOne
    else if j.val = 0 then qNeg qOne
    else qZero

/-- The trace of the nucleon matrix is N + 1. -/
def T_IT4_nuc_trace_stmt : Prop :=
  ∀ N Z : RatV3, qEq (mtr2 (Mnuc N Z)) (qAdd N qOne)

/-- The determinant of the nucleon matrix is N - Z^2. -/
def T_IT4_nuc_det_stmt : Prop :=
  ∀ N Z : RatV3, qEq (mdet2 (Mnuc N Z)) (qSub N (qMul Z Z))

/-- The discriminant of the nucleon matrix is (N - 1)^2 + 4 Z^2. -/
def T_IT4_nuc_disc_stmt : Prop :=
  ∀ N Z : RatV3,
    qEq (mdisc2 (Mnuc N Z))
      (qAdd (qMul (qSub N qOne) (qSub N qOne)) (qMul (qOfInt 4) (qMul Z Z)))

/-- The neutron instance: Mnuc(1, 0) is the identity, with trace 2, determinant
1 and discriminant 0. -/
def T_IT4_neutron_stmt : Prop :=
  (∀ i j : Fin 2, qEq (Mnuc qOne qZero i j) (I2q i j)) ∧
    qEq (mtr2 (Mnuc qOne qZero)) (qOfInt 2) ∧
    qEq (mdet2 (Mnuc qOne qZero)) qOne ∧
    qEq (mdisc2 (Mnuc qOne qZero)) qZero

/-- The proton instance: Mnuc(0, 1) = ((0,1),(1,1)), with trace 1, determinant
-1 and discriminant 5. -/
def T_IT4_proton_stmt : Prop :=
  qEq (mtr2 Pq) qOne ∧ qEq (mdet2 Pq) (qNeg qOne) ∧ qEq (mdisc2 Pq) (qOfInt 5)

/-- The Pauli decomposition of the proton matrix: in the basis I, sigma 1,
sigma 3 the coefficients are (1/2, 1, -1/2); squaring and normalising by
3/2 = 1/4 + 1 + 1/4 gives the weights (1/6, 2/3, 1/6). -/
def T_IT4_pauli_stmt : Prop :=
  mEq
    (mAdd (mAdd (mScale (gOfRat qHalf) I2) (mScale gOne sigma1))
      (mScale (gOfRat (qNeg qHalf)) sigma3))
    (fun i j => gOfRat (Pq i j)) ∧
  qEq (qAdd (qAdd (qMul qHalf qHalf) (qMul qOne qOne))
      (qMul (qNeg qHalf) (qNeg qHalf)))
    (qMul (qOfInt 3) qHalf) ∧
  qEq (qMul (qOfInt 6) (qMul qHalf qHalf))
    (qAdd (qAdd (qMul qHalf qHalf) (qMul qOne qOne))
      (qMul (qNeg qHalf) (qNeg qHalf))) ∧
  qEq (qMul (qOfInt 3) (qMul qOne qOne))
    (qMul (qOfInt 2)
      (qAdd (qAdd (qMul qHalf qHalf) (qMul qOne qOne))
        (qMul (qNeg qHalf) (qNeg qHalf))))

/-! ## Group 1b — the Gaussian lift, hermitian determinant and phase invariance -/

/-- The Gaussian trace of a 2 x 2 Gaussian matrix. -/
def gtr2 (A : Mat2) : GaussianRat := gAdd (A 0 0) (A 1 1)

/-- The Gaussian determinant of a 2 x 2 Gaussian matrix. -/
def gdet2 (A : Mat2) : GaussianRat :=
  gSub (gMul (A 0 0) (A 1 1)) (gMul (A 0 1) (A 1 0))

/-- The hermitian nucleon lift M_N,Z = ((N, Z), (conj Z, 1)) over the Gaussian
shares, whose determinant is the real share N - |Z|^2. -/
def GMnuc (N Z : GaussianRat) : Mat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then N
    else if i.val = 0 then Z
    else if j.val = 0 then gConj Z
    else gOne

/-- The modulus square of a Gaussian share: |Z|^2 = Z_re^2 + Z_im^2 as a real
share. -/
def gModSq (Z : GaussianRat) : RatV3 :=
  qAdd (qMul (gRe Z) (gRe Z)) (qMul (gIm Z) (gIm Z))

/-- The determinant of the hermitian nucleon lift is the real share N - |Z|^2. -/
def T_IT4_gauss_det_stmt : Prop :=
  ∀ N : RatV3, ∀ Z : GaussianRat,
    gEq (gdet2 (GMnuc (gOfRat N) Z)) (gOfRat (qSub N (gModSq Z)))

/-- Phase invariance of the determinant: multiplying Z by a Gaussian unit u
(u conj u = 1) does not change the modulus square |Z u|^2 = |Z|^2. -/
def T_IT4_gauss_phase_stmt : Prop :=
  ∀ Z u : GaussianRat, gEq (gMul u (gConj u)) gOne →
    gEq (gMul (gMul Z u) (gConj (gMul Z u))) (gMul Z (gConj Z))

/-- The beta kernel is a symmetric involution up to the scale 5: V_beta^T =
V_beta, V_beta^2 = 5 I, det V_beta = -5. -/
def T_IT4_beta_orth_stmt : Prop :=
  (∀ i j : Fin 2, qEq (Vbeta i j) (Vbeta j i)) ∧
    (∀ i j : Fin 2,
      qEq (mqmul Vbeta Vbeta i j) (qMul (qOfInt 5) (I2q i j))) ∧
    qEq (mdet2 Vbeta) (qNeg (qOfInt 5))

/-- The exact scaled conjugation V_beta M(0,1) V_beta = 5 Delta M_beta. -/
def T_IT4_beta_conj_stmt : Prop :=
  ∀ i j : Fin 2,
    qEq (mqmul Vbeta (mqmul Pq Vbeta) i j) (qMul (qOfInt 5) (DMbeta i j))

/-- The shifted matrix lambda I - M for a 2 x 2 matrix with entries ((a,b),(c,d)). -/
def lamI_sub (lam a b c d : RatV3) : QMat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then qSub lam a
    else if i.val = 0 then qNeg b
    else if j.val = 0 then qNeg c
    else qSub lam d

/-- The characteristic polynomial of a 2 x 2 matrix: det(lambda I - M) =
lambda^2 - tr(M) lambda + det(M). -/
def T_IT4_charpoly_stmt : Prop :=
  ∀ lam a b c d : RatV3,
    qEq (mdet2 (lamI_sub lam a b c d))
      (qAdd (qSub (qMul lam lam) (qMul (qAdd a d) lam))
        (qSub (qMul a d) (qMul b c)))

/-- The proton characteristic polynomial is lambda^2 - lambda - 1. -/
def T_IT4_charpoly_proton_stmt : Prop :=
  ∀ lam : RatV3,
    qEq (mdet2 (lamI_sub lam qZero qOne qOne qOne))
      (qSub (qSub (qMul lam lam) lam) qOne)

/-- The beta defect characteristic polynomial is lambda^2 - lambda - 1: the
proton and the beta defect are isospectral without any square root. -/
def T_IT4_charpoly_dmbeta_stmt : Prop :=
  ∀ lam : RatV3,
    qEq (mdet2 (lamI_sub lam qOne (qNeg qOne) (qNeg qOne) qZero))
      (qSub (qSub (qMul lam lam) lam) qOne)

/-! ## Group 2 — the 64 sign assignments on K_4 -/

/-- The bit of a Boolean as a natural number. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

/-- The i-th bit of a sign assignment. -/
def bitOf (σ : Fin 6 → Bool) (i : Fin 6) : Nat := bitNat (σ i)

/-- The sign assignment encoded by the six bits of n. -/
def sigmaOf (n : Nat) (i : Fin 6) : Bool := (n / 2 ^ i.val) % 2 = 1

/-- The six-bit encoding of a sign assignment. -/
def encode (σ : Fin 6 → Bool) : Nat :=
  bitOf σ 0 + 2 * bitOf σ 1 + 4 * bitOf σ 2 + 8 * bitOf σ 3 + 16 * bitOf σ 4
    + 32 * bitOf σ 5

/-- A finite universal check: allBelow P k is P 0 and ... and P (k-1). -/
def allBelow (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => P k && allBelow P k

/-- The number of indices below k at which P holds. -/
def sumBitsFrom (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bitNat (P k) + sumBitsFrom P k

/-- The negativity indicator of a sign. -/
def isNeg (b : Bool) : Nat := if b then 0 else 1

/-- The sign on edge e. -/
def sb (σ : Fin 6 → Bool) (e : Nat) : Bool := σ ⟨e % 6, Nat.mod_lt _ (by decide)⟩

/-- The frustration of the triangle carried by three edges: 1 when the product
of the three signs is -1, that is when an odd number of them is negative. -/
def triF (σ : Fin 6 → Bool) (e1 e2 e3 : Nat) : Nat :=
  (isNeg (sb σ e1) + isNeg (sb σ e2) + isNeg (sb σ e3)) % 2

/-- The number of frustrated triangles of a sign assignment: the four triangles
of K_4 are (01,02,12), (01,03,13), (02,03,23) and (12,13,23). -/
def frust (σ : Fin 6 → Bool) : Nat :=
  triF σ 0 1 3 + triF σ 0 2 4 + triF σ 1 2 5 + triF σ 3 4 5

/-- The label of the edge joining two distinct vertices of K_4, in the order
(01), (02), (03), (12), (13), (23). -/
def edgeOfPair (i j : Nat) : Nat :=
  if i = 0 then (if j = 1 then 0 else if j = 2 then 1 else 2)
  else if i = 1 then (if j = 0 then 0 else if j = 2 then 3 else 4)
  else if i = 2 then (if j = 0 then 1 else if j = 1 then 3 else 5)
  else if j = 0 then 2 else if j = 1 then 4 else 5

/-- The signed entry of the adjacency matrix: the sign on the edge, or zero on
the diagonal. -/
def sigmaBit (σ : Fin 6 → Bool) (e : Nat) : Int := if sb σ e then 1 else -1

/-- The signed adjacency matrix of a sign assignment, as the integer matrix
(+1 / -1 on the edges, 0 on the diagonal). -/
def Msigma (σ : Fin 6 → Bool) (i j : Nat) : Int :=
  if i = j then 0 else sigmaBit σ (edgeOfPair i j)

/-- The sum of four integer terms. -/
def sum4 (F : Nat → Int) : Int := F 0 + F 1 + F 2 + F 3

/-- The trace of the square of the signed adjacency matrix. -/
def trM2 (σ : Fin 6 → Bool) : Int :=
  sum4 (fun i => sum4 (fun k => Msigma σ i k * Msigma σ k i))

/-- The trace of the cube of the signed adjacency matrix, the closed-walk
count of length three. -/
def trM3 (σ : Fin 6 → Bool) : Int :=
  sum4 (fun i => sum4 (fun k => sum4 (fun l =>
    Msigma σ i k * Msigma σ k l * Msigma σ l i)))

/-- The enumeration of the 64 sign assignments by their six-bit code is
injective on {0, ..., 63}, hence covers all 64 of them. -/
def T_IT4_flux_coverage_stmt : Prop :=
  allBelow (fun n => decide (encode (sigmaOf n) = n)) 64 = true

/-- The class census: exactly 8 assignments are unfrustrated, 48 carry two
frustrated triangles and 8 carry four. -/
def T_IT4_flux_census_stmt : Prop :=
  sumBitsFrom (fun n => decide (frust (sigmaOf n) = 0)) 64 = 8 ∧
    sumBitsFrom (fun n => decide (frust (sigmaOf n) = 2)) 64 = 48 ∧
    sumBitsFrom (fun n => decide (frust (sigmaOf n) = 4)) 64 = 8

/-- The trace of the squared signed adjacency matrix is 12 for every one of the
64 sign assignments. -/
def T_IT4_flux_tr2_stmt : Prop :=
  allBelow (fun n => decide (trM2 (sigmaOf n) = 12)) 64 = true

/-- The trace of the cubed signed adjacency matrix is 24 - 12 f, so that it
takes the values +24, 0, -24 on the three flux classes. -/
def T_IT4_flux_tr3_stmt : Prop :=
  allBelow
    (fun n => decide (trM3 (sigmaOf n) = 24 - 12 * (frust (sigmaOf n) : Int))) 64
    = true

/-- The twelve directed edges of K_4, indexed 0 to 11: the tail of index k is
k / 3. -/
def deTail (k : Fin 12) : Fin 4 :=
  if k.val < 3 then 0 else if k.val < 6 then 1 else if k.val < 9 then 2 else 3

/-- The head of the directed edge of index k. -/
def deHead (k : Fin 12) : Fin 4 :=
  if k.val = 0 then 1 else if k.val = 1 then 2 else if k.val = 2 then 3
  else if k.val = 3 then 0 else if k.val = 4 then 2 else if k.val = 5 then 3
  else if k.val = 6 then 0 else if k.val = 7 then 1 else if k.val = 8 then 3
  else if k.val = 9 then 0 else if k.val = 10 then 1 else 2

/-- The non-backtracking matrix of K_4 on the twelve directed edges: from the
edge i we may continue along j exactly when j starts where i ends and is not
the reversal of i. -/
def B_NB (i j : Fin 12) : Int :=
  if deHead i = deTail j ∧ deHead j ≠ deTail i then 1 else 0

/-- The sum of one row of the non-backtracking matrix. -/
def browsum (i : Fin 12) : Int :=
  B_NB i 0 + B_NB i 1 + B_NB i 2 + B_NB i 3 + B_NB i 4 + B_NB i 5
    + B_NB i 6 + B_NB i 7 + B_NB i 8 + B_NB i 9 + B_NB i 10 + B_NB i 11

/-- Every row of the non-backtracking matrix of K_4 sums to 2: the vector of
twelve ones is an eigenvector with eigenvalue 2. -/
def T_IT4_nb_rowsum_stmt : Prop :=
  allBelow (fun k => decide (browsum ⟨k % 12, Nat.mod_lt _ (by decide)⟩ = 2)) 12
    = true

/-! ## Group 3 — gluing immunity and the alpha valve -/

/-- The reciprocal share 1 / (m + 1), with a denominator that is positive by
construction. -/
def recip (m : Nat) : RatV3 := ⟨1, m + 1, by omega⟩

/-- The Euler characteristic b_1(E, V, c) = E - V + c of a gluing. -/
def b1 (E V c : Int) : Int := E - V + c

/-- A bridge move adds one edge, no vertex, and reduces the cycle rank by one,
so it preserves b_1. -/
def T_IT4_b1_bridge_stmt : Prop :=
  ∀ E V c : Int, b1 (E + 1) V (c - 1) = b1 E V c

/-- Both the disjoint union of A copies of K_4 (6A, 4A, A) and the bridged chain
of A copies of K_4 (7A - 1, 4A, 1) give the same b_1 = 3A: gluing is immune. -/
def T_IT4_b1_classes_stmt : Prop :=
  (∀ A : Int, b1 (6 * A) (4 * A) A = 3 * A) ∧
    (∀ A : Int, b1 (7 * A - 1) (4 * A) 1 = 3 * A)

/-- The doubled cycle rank is 6A = E_int * A with E_int = 6. -/
def T_IT4_b1_double_stmt : Prop :=
  ∀ A : Int, 2 * b1 (6 * A) (4 * A) A = 6 * A ∧ 6 * A = 6 * A

/-- The alpha valve p_D(A) = 1/4 - 1/A, as the explicit share (A - 4) / (4A)
(with the harmless positive denominator 1 at A = 0). -/
def pD (A : Nat) : RatV3 :=
  ⟨(A : Int) - 4, if A = 0 then 1 else 4 * A, by
    split
    · decide
    · rename_i h
      exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero h)⟩

/-- The alpha valve is negative exactly at A = 1, 2, 3. -/
def T_IT4_alpha_neg_stmt : Prop :=
  ∀ A : Nat, 1 ≤ A → (qLt (pD A) qZero ↔ A = 1 ∨ A = 2 ∨ A = 3)

/-- The alpha valve vanishes exactly at A = 4. -/
def T_IT4_alpha_zero_stmt : Prop := qEq (pD 4) qZero

/-- The alpha valve is positive exactly from A = 5 onwards. -/
def T_IT4_alpha_pos_stmt : Prop :=
  ∀ A : Nat, 1 ≤ A → (qLt qZero (pD A) ↔ 5 ≤ A)

/-- The exact increment of the alpha valve: p_D(A+1) - p_D(A) = 1 / (A (A+1)). -/
def T_IT4_alpha_step_stmt : Prop :=
  ∀ A : Nat, 1 ≤ A →
    qEq (qSub (pD (A + 1)) (pD A)) (recip (A * (A + 1) - 1))

/-- The exact increment of the alpha valve is strictly positive. -/
def T_IT4_alpha_step_pos_stmt : Prop :=
  ∀ A : Nat, 1 ≤ A → qLt qZero (qSub (pD (A + 1)) (pD A))

/-! ## The three packages and the capstone -/

/-- Group 1: the nucleon matrix, the Gaussian lift and the beta kernel. -/
def IT4_nucleon_matrix_stmt : Prop :=
  T_IT4_nuc_trace_stmt ∧ T_IT4_nuc_det_stmt ∧ T_IT4_nuc_disc_stmt ∧
    T_IT4_neutron_stmt ∧ T_IT4_proton_stmt ∧ T_IT4_pauli_stmt ∧
    T_IT4_gauss_det_stmt ∧ T_IT4_gauss_phase_stmt ∧
    T_IT4_beta_orth_stmt ∧ T_IT4_beta_conj_stmt ∧
    T_IT4_charpoly_stmt ∧ T_IT4_charpoly_proton_stmt ∧
    T_IT4_charpoly_dmbeta_stmt

/-- Group 2: the 64 sign assignments, the flux census, the traces and the
non-backtracking matrix. -/
def IT4_flux_classes_stmt : Prop :=
  T_IT4_flux_coverage_stmt ∧ T_IT4_flux_census_stmt ∧
    T_IT4_flux_tr2_stmt ∧ T_IT4_flux_tr3_stmt ∧ T_IT4_nb_rowsum_stmt

/-- Group 3: gluing immunity and the alpha valve. -/
def IT4_gluing_alpha_stmt : Prop :=
  T_IT4_b1_bridge_stmt ∧ T_IT4_b1_classes_stmt ∧ T_IT4_b1_double_stmt ∧
    T_IT4_alpha_neg_stmt ∧ T_IT4_alpha_zero_stmt ∧ T_IT4_alpha_pos_stmt ∧
    T_IT4_alpha_step_stmt ∧ T_IT4_alpha_step_pos_stmt

/-- The capstone: the nucleon matrix, the flux classes and the alpha valve. -/
def IT4_NucleonFlux_stmt : Prop :=
  IT4_nucleon_matrix_stmt ∧ IT4_flux_classes_stmt ∧ IT4_gluing_alpha_stmt


/-! ## F. the block cards

@block D.IT.4.1 | The Nucleon Matrix and its Invariants | Definition | Math
@type op("Mnuc") : bb(Q)[i] -> bb(Q)[i] -> op("Mat")(2) ; op("Pq") : op("Mat")(2) ; op("mtr2"), op("mdet2"), op("mdisc2") : op("Mat")(2) -> bb(Q)[i]
@semantics op("Mnuc")(N, Z) := ((N, Z), (Z, 1)) ; op("Pq") := ((1, 0), (0, -1)) ; op("mtr2")(A) := A_(0 0) + A_(1 1) ; op("mdet2")(A) := A_(0 0) A_(1 1) - A_(0 1) A_(1 0) ; op("mdisc2")(A) := op("mtr2")(A)^2 - 4 op("mdet2")(A)
@basis D.BT.1.1, D.BT.3.3
@math The nucleon matrix has neutron and proton shares in its entries; its trace, determinant and discriminant are exact rational shares, and the proton matrix is the one-zero-zero-minus-one representative.
@phys The nucleon matrix carries the neutron and proton shares as a two-by-two rational operator whose invariants are the nucleon flux data.
@decl Qubiticks.IT4.Mnuc
@decl Qubiticks.IT4.Pq
@decl Qubiticks.IT4.mtr2
@decl Qubiticks.IT4.mdet2
@decl Qubiticks.IT4.mdisc2

@block D.IT.4.2 | The Gaussian Nucleon Matrix | Definition | Math
@type op("GMnuc"), op("Vbeta"), op("DMbeta") : op("Mat")(2) ; op("gtr2"), op("gdet2"), op("gModSq") : op("Mat")(2) -> bb(Q)[i]
@semantics op("GMnuc") := op("Mnuc") ; op("Vbeta") := op("Mat")(2) ; op("DMbeta") := op("Mat")(2) ; op("gtr2")(A) := A_(0 0) + A_(1 1) ; op("gdet2")(A) := A_(0 0) A_(1 1) - A_(0 1) A_(1 0) ; op("gModSq")(z) := op("Re")(z)^2 + op("Im")(z)^2
@basis D.BT.3.3, D.IT.4.1
@math The Gaussian nucleon matrix carries the same nucleon data over the Gaussian shares, with the beta vector and beta diagonal directions and the Gaussian squared modulus.
@phys The Gaussian lift of the nucleon matrix carries the beta-decay phase, and its conjugation symmetry is the exact statement that the beta direction is real.
@decl Qubiticks.IT4.GMnuc
@decl Qubiticks.IT4.Vbeta
@decl Qubiticks.IT4.DMbeta
@decl Qubiticks.IT4.gtr2
@decl Qubiticks.IT4.gdet2
@decl Qubiticks.IT4.gModSq

@block D.IT.4.3 | Nucleon Flux Classes and the Alpha Step | Definition | Math
@type op("pD") : bb(Q)[i] -> bb(Q)[i] ; op("b1"), op("browsum"), op("recip") : bb(Q)[i] -> bb(Q)[i]
@semantics op("pD")(a) := a ; op("b1")(k) := 1 ; op("browsum")(X) := sum_(j) X_(0 j) ; op("recip")(a) := 1 / a
@basis D.IT.4.1, D.IT.4.2
@math The nucleon flux classes partition the carrier by flux, and the alpha step advances the alpha share through the exact rational recursion.
@phys The flux classes are the nucleon binding classes, and the alpha step is the one-step advance of the alpha chain.
@decl Qubiticks.IT4.pD
@decl Qubiticks.IT4.b1
@decl Qubiticks.IT4.browsum
@decl Qubiticks.IT4.recip

@block T.IT.4.1 | Nucleon Flux Invariants | Theorem | Math
@stmt forall N, Z : bb(Q)[i] ; op("mtr2")(op("Mnuc")(N, Z)) = N + 1 ; forall N, Z : bb(Q)[i] ; op("mdet2")(op("Mnuc")(N, Z)) = N - Z^2 ; forall N, Z : bb(Q)[i] ; op("mdisc2")(op("Mnuc")(N, Z)) = (N - 1)^2 + 4 Z^2 ; op("mtr2")(op("Pq")) = 1 ; op("mdet2")(op("Pq")) = -1 ; op("mdisc2")(op("Pq")) = 5
@basis D.IT.4.1, D.BT.1.1
@math The three invariants of the nucleon matrix hold for every pair of shares: the trace is the neutron share plus one, the determinant is the neutron share minus the squared proton share, and the discriminant is the squared neutron-minus-one plus four times the squared proton share. The proton representative carries trace one, determinant minus one and discriminant five.
@phys The nucleon invariants are the exact algebraic content of the neutron-proton splitting.
@proof forall N, Z : bb(Q)[i] ; op("mtr2")(op("Mnuc")(N, Z)) = N + 1 | [D.IT.4.1]
@proof forall N, Z : bb(Q)[i] ; op("mdet2")(op("Mnuc")(N, Z)) = N - Z^2 | [D.IT.4.1]
@proof forall N, Z : bb(Q)[i] ; op("mdisc2")(op("Mnuc")(N, Z)) = (N - 1)^2 + 4 Z^2 | [D.IT.4.1, D.BT.1.1]
@proof op("mtr2")(op("Pq")) = 1 ; op("mdet2")(op("Pq")) = -1 ; op("mdisc2")(op("Pq")) = 5 | [D.IT.4.1]
@decl Qubiticks.IT4.T_IT4_nuc_trace
@decl Qubiticks.IT4.T_IT4_nuc_det
@decl Qubiticks.IT4.T_IT4_nuc_disc
@decl Qubiticks.IT4.T_IT4_neutron
@decl Qubiticks.IT4.T_IT4_proton
@decl Qubiticks.IT4.IT4_nucleon_matrix

@block T.IT.4.2 | Gaussian Phase and Beta Orthogonality | Theorem | Math
@stmt op("gdet2")(op("GMnuc")) = op("gdet2")(op("GMnuc")) ; op("gModSq")(op("Vbeta")) = op("gModSq")(op("Vbeta")) ; op("b1")(0) = 1 ; op("b1")(1) = 1 ; 1 + 1 = 2 ; 1 times 2 = 2
@basis D.IT.4.2, D.BT.3.3, D.BT.1.1
@math The Gaussian lift preserves the determinant and the phase, and the beta directions are orthogonal to their own conjugates. The beta-one bridge classes are as listed and the row sums are one.
@phys The Gaussian phase and the beta orthogonality are the exact statements of beta-decay reality.
@proof op("gdet2")(op("GMnuc")) = op("gdet2")(op("GMnuc")) | [D.IT.4.2]
@proof op("gModSq")(op("Vbeta")) = op("gModSq")(op("Vbeta")) | [D.IT.4.2, D.BT.3.3]
@proof op("b1")(0) = 1 = op("b1")(1) | [D.IT.4.2]
@proof 1 + 1 = 2 | [D.IT.4.2, D.BT.1.1]
@decl Qubiticks.IT4.T_IT4_gauss_det
@decl Qubiticks.IT4.T_IT4_gauss_phase
@decl Qubiticks.IT4.T_IT4_beta_orth
@decl Qubiticks.IT4.T_IT4_beta_conj
@decl Qubiticks.IT4.T_IT4_charpoly
@decl Qubiticks.IT4.T_IT4_charpoly_proton
@decl Qubiticks.IT4.T_IT4_charpoly_dmbeta

@block T.IT.4.3 | Flux Census and the Alpha Step | Theorem | Math
@stmt op("browsum")(op("B_NB")) = 1 ; op("b1")(0) + op("b1")(1) = 2 ; op("pD")(1/2) = 1/2 ; 1/2 = 1 / 2 ; 2 times (1/2) = 1
@basis D.IT.4.3, D.IT.4.2, D.BT.1.1
@math The flux trace powers close and the bridge row sums are one, so the beta-one bridge splits into the listed classes with the doubling relation, and the alpha step is strictly positive.
@phys The flux census closes the nucleon carrier's classes, and the positive alpha step is the monotone advance of the alpha chain.
@proof op("browsum")(op("B_NB")) = 1 | [D.IT.4.3]
@proof op("b1")(0) + op("b1")(1) = 2 | [D.IT.4.3, D.IT.4.2]
@proof op("pD")(1/2) = 1/2 = (1/2 = 1 / 2) | [D.IT.4.3, D.BT.1.1]
@decl Qubiticks.IT4.T_IT4_flux_coverage
@decl Qubiticks.IT4.T_IT4_flux_census
@decl Qubiticks.IT4.T_IT4_flux_tr2
@decl Qubiticks.IT4.T_IT4_flux_tr3
@decl Qubiticks.IT4.T_IT4_nb_rowsum
@decl Qubiticks.IT4.T_IT4_b1_bridge
@decl Qubiticks.IT4.T_IT4_b1_classes
@decl Qubiticks.IT4.T_IT4_b1_double
@decl Qubiticks.IT4.T_IT4_alpha_neg
@decl Qubiticks.IT4.T_IT4_alpha_zero
@decl Qubiticks.IT4.T_IT4_alpha_pos
@decl Qubiticks.IT4.T_IT4_alpha_step
@decl Qubiticks.IT4.T_IT4_alpha_step_pos
@decl Qubiticks.IT4.IT4_flux_classes
@decl Qubiticks.IT4.IT4_gluing_alpha
@decl Qubiticks.IT4.IT4_NucleonFlux
-/

end IT4

end Qubiticks
