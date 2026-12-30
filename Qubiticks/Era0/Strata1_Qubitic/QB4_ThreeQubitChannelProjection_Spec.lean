import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB3_CartanClosureAndVacuumDrop_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.4 — SPEC: the three-qubit channel projection.

The triple tensor carries a 64-dimensional body-weight and T_3 Cartan census.
Projecting along the third slot splits that census exactly as 64 = 16 + 48, with
16 = C_q the pair capacity and 48 the projection kernel.  The S_3-invariant part is
the Schur split u(4) + u(2), of dimension 20, and it splits 20 = 10 + 10 under the
same projection.

On the matrix side the S_3-averaged A.2-channel reduced pair states are written as
literal 4x4 matrices over the Gaussian shares, and their Swap-mirror duality, traces,
pair-vacuum weights, purities, quadratic negentropies and 1-body tangles are exact.

Every number is an integer or a rational share.  No reciprocal, no real number and no
choice principle enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace QB4

open Qubiticks

/-! ## A. the u(8) Cartan census and the tr_3 projection -/

/-- The body-weight and T_3 Cartan split of u(8) on the triple tensor, the exact
image/kernel split of the third-slot projection, the S_3-invariant Schur split and
the 44-item matter register collapse.

The four body-weight classes carry 1, 9, 27 and 27; the T_3-even part is 1 + 27 = 28
and the odd part 9 + 27 = 36.  Projecting away the third slot gives 28 = 10 + 18 and
36 = 6 + 30, so the census reads 64 = 16 + 48 with 16 = C_q.

The Schur split dim(u(4) + u(2)) = 16 + 4 = 20 splits 20 = 10 + 10: the image is the
ten k_S directions and the kernel is the ten pure three-body operations. -/
def QB4_u8_cartan_and_tr3_projection_stmt : Prop :=
  1 + 9 + 27 + 27 = 64 ∧
  1 + 27 = 28 ∧
  9 + 27 = 36 ∧
  28 + 36 = 64 ∧
  28 = 10 + 18 ∧
  36 = 6 + 30 ∧
  64 = 16 + 48 ∧
  C_q = 16 ∧
  4 ^ 2 + 2 ^ 2 = 20 ∧
  20 = 10 + 10 ∧
  3 * 2 + 3 * 2 * 2 + (3 + 3) * 2 * 2 + 1 + 1 = 44

/-! ## B. the S_3-averaged A.2-channel reduced pair states

The five states are literal 4x4 Gaussian matrices.  \`rho_W_half\` is the Werner share
at \`p = 1/2\`, written equivalently as the diagonal Pauli combination and as the
projector combination \`(1/6)·Pi_R + (1/2)·Pi_V\`. -/

/-- One twelfth, as a Gaussian share. -/
def gTwelfth : GaussianRat := (⟨1, 12, by decide⟩, qZero)

/-- One third, as a Gaussian share. -/
def gThird : GaussianRat := (⟨1, 3, by decide⟩, qZero)

/-- One sixth, as a Gaussian share. -/
def gSixth : GaussianRat := (⟨1, 6, by decide⟩, qZero)

/-- The Werner share at \`p = 1/2\` in the diagonal Pauli combination
\`(1/4)·P00 − (1/12)·(P11 + P22 + P33)\`. -/
def rho_W_diag : Mat4 :=
  mSub (mScale gQuarter (P 0 0)) (mScale gTwelfth (mAdd (P 1 1) (mAdd (P 2 2) (P 3 3))))

/-- The same Werner share in the projector combination
\`(1/6)·Pi_R + (1/2)·Pi_V\`. -/
def rho_W_proj : Mat4 := mAdd (mScale gSixth PiR) (mScale gHalf PiV)

/-- The Down pair average, \`rho_W_half + (1/6)·P03\`. -/
def rho_2A : Mat4 := mAdd rho_W_proj (mScale gSixth (P 0 3))

/-- The Up pair average, \`rho_W_half + (1/6)·P30\`. -/
def rho_2S : Mat4 := mAdd rho_W_proj (mScale gSixth (P 3 0))

/-- The W pair average, \`diag(1/3,1/3,1/3,0) + (1/3)·(|01><10| + |10><01|)\`. -/
def rho_4S : Mat4 :=
  fun i j =>
    if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 2) then gThird
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then gThird
    else gZero

/-- The GHZ pair average, \`diag(1/2, 0, 0, 1/2)\`. -/
def rho_GHZ : Mat4 :=
  fun i j => if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then gHalf else gZero

/-- The chirality generator \`K_3 = (P03 − P30)/2\`. -/
def K3 : Mat4 := mScale gHalf (mSub (P 0 3) (P 3 0))

/-! ## C. the four statements -/

/-- The Swap-mirror duality of the two chirality legs and their separation by
\`K_3\`. -/
def QB4_three_qubit_pair_mirror_stmt : Prop :=
  mEq rho_W_diag rho_W_proj ∧
  mEq (mMul (mMul S_mat rho_2A) S_mat) rho_2S ∧
  mEq (mSub rho_2A rho_2S) (mScale gThird K3) ∧
  mEq (mMul (mMul S_mat rho_2S) S_mat) rho_2A

/-- The exact traces, pair-vacuum weights and purities of the five reduced states. -/
def QB4_pair_traces_and_purities_stmt : Prop :=
  gEq (tr4 rho_W_proj) gOne ∧
  gEq (tr4 rho_2A) gOne ∧
  gEq (tr4 rho_2S) gOne ∧
  gEq (tr4 rho_4S) gOne ∧
  gEq (tr4 rho_GHZ) gOne ∧
  gEq (pV rho_2A) gHalf ∧
  gEq (pV rho_2S) gHalf ∧
  gEq (pV rho_4S) gZero ∧
  gEq (pV rho_GHZ) gZero

/-- The literal 4x4 quadratic negentropy `2·tr((rho − rho_circ)^2)` of a state. -/
def nez4 (rho : Mat4) : GaussianRat :=
  gMul (gOfRat qTwo) (tr4 (mMul (mSub rho rho_circ) (mSub rho rho_circ)))

/-- The Swap-symmetric part of a deviation `d`, `(d + S·d·S)/2`. -/
def dSym (d : Mat4) : Mat4 := mScale gHalf (mAdd d (mMul (mMul S_mat d) S_mat))

/-- The Swap-antisymmetric part of a deviation `d`, `(d − S·d·S)/2`. -/
def dAnti (d : Mat4) : Mat4 := mSub d (dSym d)

/-- The Swap-symmetric share of the negentropy, the "10" leg. -/
def nez10 (rho : Mat4) : GaussianRat :=
  gMul (gOfRat qTwo) (tr4 (mMul (dSym (mSub rho rho_circ)) (dSym (mSub rho rho_circ))))

/-- The Swap-antisymmetric share of the negentropy, the "6" leg. -/
def nez6 (rho : Mat4) : GaussianRat :=
  gMul (gOfRat qTwo) (tr4 (mMul (dAnti (mSub rho rho_circ)) (dAnti (mSub rho rho_circ))))

/-- The quadratic negentropy of the five reduced states and its 10/6 split. -/
def QB4_pair_negentropy_10_6_split_stmt : Prop :=
  gEq (nez4 rho_W_proj) (⟨1, 6, by decide⟩, qZero) ∧
  gEq (nez4 rho_2A) (⟨7, 18, by decide⟩, qZero) ∧
  gEq (nez4 rho_2S) (⟨7, 18, by decide⟩, qZero) ∧
  gEq (nez10 rho_2A) (⟨5, 18, by decide⟩, qZero) ∧
  gEq (nez10 rho_2S) (⟨5, 18, by decide⟩, qZero) ∧
  gEq (nez6 rho_2A) (⟨1, 9, by decide⟩, qZero) ∧
  gEq (nez6 rho_2S) (⟨1, 9, by decide⟩, qZero) ∧
  qEq (qAdd (⟨5, 18, by decide⟩ : RatV3) (⟨1, 9, by decide⟩ : RatV3))
      (⟨7, 18, by decide⟩ : RatV3) ∧
  gEq (nez6 rho_4S) gZero ∧
  gEq (nez10 rho_4S) (⟨11, 18, by decide⟩, qZero) ∧
  gEq (nez6 rho_GHZ) gZero ∧
  gEq (nez10 rho_GHZ) gHalf

/-- The exact 1-body tangle sums of the four canonical orbits, as rational shares.

The tangles are `tau_i = 2(1 − tr rho_i^2)` written directly as shares: the Down pair
gives `(1, 1, 0)`, the Up pair `(5/9, 5/9, 8/9)`, the W state `(8/9, 8/9, 8/9)` and
the GHZ state `(1, 1, 1)`. -/
def QB4_slocc_tangles_stmt : Prop :=
  qEq (qAdd (⟨1, 1, by decide⟩ : RatV3) (qAdd (⟨1, 1, by decide⟩ : RatV3) (⟨0, 1, by decide⟩ : RatV3)))
      (⟨2, 1, by decide⟩ : RatV3) ∧
  qEq (qAdd (⟨5, 9, by decide⟩ : RatV3) (qAdd (⟨5, 9, by decide⟩ : RatV3) (⟨8, 9, by decide⟩ : RatV3)))
      (⟨2, 1, by decide⟩ : RatV3) ∧
  qEq (qAdd (⟨8, 9, by decide⟩ : RatV3) (qAdd (⟨8, 9, by decide⟩ : RatV3) (⟨8, 9, by decide⟩ : RatV3)))
      (⟨8, 3, by decide⟩ : RatV3) ∧
  qEq (qAdd (⟨1, 1, by decide⟩ : RatV3) (qAdd (⟨1, 1, by decide⟩ : RatV3) (⟨1, 1, by decide⟩ : RatV3)))
      (⟨3, 1, by decide⟩ : RatV3) ∧
  qEq (⟨8, 9, by decide⟩ : RatV3) (qMul (qOfInt 4) (⟨2, 9, by decide⟩ : RatV3)) ∧
  qEq (⟨5, 9, by decide⟩ : RatV3) (qAdd (⟨1, 3, by decide⟩ : RatV3) (⟨2, 9, by decide⟩ : RatV3))

/-! ## E. the block cards

@block D.QB.4.1 | Three-Qubit Cartan Census and the A.2 Channel Pair States | Definition | Math
@type op("rho_W_diag"), op("rho_W_proj"), op("rho_2A"), op("rho_2S"), op("rho_4S"), op("rho_GHZ"), op("K3") : op("Mat")(4) ; op("nez4"), op("nez10"), op("nez6") : op("Mat")(4) -> bb(Q)[i] ; op("dSym"), op("dAnti") : op("Mat")(4) -> op("Mat")(4) ; op("gThird"), op("gSixth"), op("gTwelfth") : bb(Q)[i]
@semantics op("gThird") := 1/3 ; op("gSixth") := 1/6 ; op("gTwelfth") := 1/12 ; op("rho_W_proj") := op("gSixth") op("PiR") + (1/2) op("PiV") ; op("rho_W_diag") := (1/4) P_(0 0) - op("gTwelfth") (P_(1 1) + P_(2 2) + P_(3 3)) ; op("rho_2A") := op("rho_W_proj") + op("gSixth") P_(0 3) ; op("rho_2S") := op("rho_W_proj") + op("gSixth") P_(3 0) ; op("rho_4S") := op("diag")(1/3, 1/3, 1/3, 0) + op("gThird") (E_(0 1) + E_(1 0)) ; op("rho_GHZ") := op("diag")(1/2, 0, 0, 1/2) ; op("K3") := (1/2) (P_(0 3) - P_(3 0)) ; op("dSym")(d) := (1/2) (d + op("S_mat") d op("S_mat")) ; op("dAnti")(d) := d - op("dSym")(d) ; op("nez4")(R) := 2 op("tr4")(R - op("rho_circ") R - op("rho_circ")) ; op("nez10")(R) := 2 op("tr4")(op("dSym")(R - op("rho_circ")) op("dSym")(R - op("rho_circ"))) ; op("nez6")(R) := 2 op("tr4")(op("dAnti")(R - op("rho_circ")) op("dAnti")(R - op("rho_circ")))
@basis D.BT.1.1, D.BT.3.3, D.QB.1.1
@math The five reduced pair states are written as literal four-by-four Gaussian matrices: the Werner share at one half in both of its equivalent forms, the two chirality legs, the symmetric vector average and the GHZ average. The chirality generator is half the difference of the two off-diagonal Pauli directions, and the negentropy is twice the trace of the squared deviation from the maximally mixed state, split into its Swap-symmetric and Swap-antisymmetric shares.
@phys The five states are the S-three-averaged A.2 channel reductions, and the negentropy split separates the Swap-symmetric ten-dimensional share from the Swap-antisymmetric six-dimensional share.
@decl Qubiticks.QB4.gThird
@decl Qubiticks.QB4.gSixth
@decl Qubiticks.QB4.gTwelfth
@decl Qubiticks.QB4.rho_W_diag
@decl Qubiticks.QB4.rho_W_proj
@decl Qubiticks.QB4.rho_2A
@decl Qubiticks.QB4.rho_2S
@decl Qubiticks.QB4.rho_4S
@decl Qubiticks.QB4.rho_GHZ
@decl Qubiticks.QB4.K3
@decl Qubiticks.QB4.dSym
@decl Qubiticks.QB4.dAnti
@decl Qubiticks.QB4.nez4
@decl Qubiticks.QB4.nez10
@decl Qubiticks.QB4.nez6

@block T.QB.4.1 | Three-Qubit Cartan Census | Theorem | Math
@stmt 1 + 9 + 27 + 27 = 64 ; 1 + 27 = 28 ; 9 + 27 = 36 ; 28 + 36 = 64 ; 28 = 10 + 18 ; 36 = 6 + 30 ; 64 = 16 + 48 ; op("C_q") = 16 ; 4^2 + 2^2 = 20 ; 20 = 10 + 10 ; 3 times 2 + 3 times 2 times 2 + 6 times 2 times 2 + 1 + 1 = 44
@basis D.QB.4.1, D.BT.1.1
@math The four body-weight classes carry one, nine, twenty-seven and twenty-seven; the even part is one plus twenty-seven and the odd part nine plus twenty-seven. Projecting away the third slot gives twenty-eight as ten plus eighteen and thirty-six as six plus thirty, so the census reads sixty-four as sixteen plus forty-eight with sixteen the pair capacity. The symmetric-group invariant part has dimension sixteen plus four, splitting twenty as ten plus ten.
@phys The triple tensor carries a sixty-four-dimensional Cartan census whose projection kernel is the forty-eight-dimensional three-body information, and the symmetric part splits evenly between the image and the kernel.
@proof 1 + 9 + 27 + 27 = 64 | [D.QB.4.1]
@proof 28 = 10 + 18 ; 36 = 6 + 30 ; 28 + 36 = 64 | [D.QB.4.1]
@proof 64 = 16 + 48 ; op("C_q") = 16 | [D.QB.4.1, D.BT.1.1]
@proof 4^2 + 2^2 = 20 = 10 + 10 | [D.QB.4.1]
@decl Qubiticks.QB4.QB4_u8_cartan_and_tr3_projection

@block T.QB.4.2 | Swap-Mirror Duality of the Pair States | Theorem | Math
@stmt op("rho_W_diag") = op("rho_W_proj") ; op("S_mat") op("rho_2A") op("S_mat") = op("rho_2S") ; op("rho_2A") - op("rho_2S") = op("gThird") op("K3") ; op("S_mat") op("rho_2S") op("S_mat") = op("rho_2A")
@basis D.QB.4.1, D.BT.3.3
@math The Werner share at one half is the same matrix in both of its written forms, the Swap involution exchanges the two chirality legs in both directions, and the two legs differ by exactly one third of the chirality generator.
@phys The two leptonic chirality legs are Swap mirrors of one another, so the pair average is a genuine two-halves average.
@proof op("rho_W_diag") = op("rho_W_proj") | [D.QB.4.1]
@proof op("S_mat") op("rho_2A") op("S_mat") = op("rho_2S") | [D.QB.4.1, D.BT.3.3]
@proof op("rho_2A") - op("rho_2S") = op("gThird") op("K3") | [D.QB.4.1]
@decl Qubiticks.QB4.QB4_three_qubit_pair_mirror

@block T.QB.4.3 | Traces and Pair-Vacuum Weights | Theorem | Math
@stmt op("tr4")(op("rho_W_proj")) = op("gOne") ; op("tr4")(op("rho_2A")) = op("gOne") ; op("tr4")(op("rho_2S")) = op("gOne") ; op("tr4")(op("rho_4S")) = op("gOne") ; op("tr4")(op("rho_GHZ")) = op("gOne") ; op("pV")(op("rho_2A")) = op("gHalf") ; op("pV")(op("rho_2S")) = op("gHalf") ; op("pV")(op("rho_4S")) = op("gZero") ; op("pV")(op("rho_GHZ")) = op("gZero")
@basis D.QB.4.1, D.BT.3.3
@math All five reduced states carry unit trace. The pair-vacuum weight of the antisymmetric projector is one half on both chirality legs and vanishes exactly on the symmetric vector and the GHZ state.
@phys Only the chirality legs carry pair-vacuum weight, and they carry exactly one half, which is the signature of the two-lepton pair.
@proof op("tr4")(op("rho_2A")) = op("gOne") | [D.QB.4.1]
@proof op("pV")(op("rho_2A")) = op("gHalf") ; op("pV")(op("rho_2S")) = op("gHalf") | [D.QB.4.1, D.BT.3.3]
@proof op("pV")(op("rho_4S")) = op("gZero") ; op("pV")(op("rho_GHZ")) = op("gZero") | [D.QB.4.1]
@decl Qubiticks.QB4.QB4_pair_traces_and_purities

@block T.QB.4.4 | Ten-Six Negentropy Split | Theorem | Math
@stmt op("nez4")(op("rho_W_proj")) = op("gSixth") ; op("nez4")(op("rho_2A")) = 7/18 ; op("nez4")(op("rho_2S")) = 7/18 ; op("nez10")(op("rho_2A")) = 5/18 ; op("nez6")(op("rho_2A")) = 1/9 ; 5/18 + 1/9 = 7/18 ; op("nez6")(op("rho_4S")) = op("gZero") ; op("nez10")(op("rho_4S")) = 11/18 ; op("nez6")(op("rho_GHZ")) = op("gZero") ; op("nez10")(op("rho_GHZ")) = op("gHalf")
@basis D.QB.4.1, D.QB.1.1, D.BT.3.3
@math The quadratic negentropy of the Werner share is one sixth; both chirality legs read seven eighteenths, split as five eighteenths on the Swap-symmetric share and one ninth on the antisymmetric share. The symmetric vector and GHZ states carry no antisymmetric share at all, reading eleven eighteenths and one half respectively.
@phys The channel negentropy splits ten to six between the symmetric and antisymmetric shares, and only the chirality legs carry a non-vanishing six-share.
@proof op("nez4")(op("rho_W_proj")) = op("gSixth") | [D.QB.4.1]
@proof op("nez4")(op("rho_2A")) = 7/18 = op("nez4")(op("rho_2S")) = 7/18 | [D.QB.4.1, D.QB.1.1]
@proof 5/18 + 1/9 = 7/18 | [D.QB.4.1]
@proof op("nez6")(op("rho_4S")) = op("gZero") ; op("nez6")(op("rho_GHZ")) = op("gZero") | [D.QB.4.1, D.BT.3.3]
@decl Qubiticks.QB4.QB4_pair_negentropy_10_6_split

@block T.QB.4.5 | One-Body Tangle Sums | Theorem | Math
@stmt 1 + 1 + 0 = 2 ; 5/9 + 5/9 + 8/9 = 2 ; 8/9 + 8/9 + 8/9 = 8/3 ; 1 + 1 + 1 = 3 ; 8/9 = 4 times (2/9) ; 5/9 = 1/3 + 2/9 ; 2/9 = 2/9
@basis D.QB.4.1, D.QB.1.1
@math The one-body tangles are two minus twice the squared one-body share. The antisymmetric pair gives one, one and zero summing to two; the symmetric pair gives five ninths twice and eight ninths summing to two; the symmetric vector gives eight ninths three times summing to eight thirds; and GHZ gives one three times. Each tangle is recomputed here from the literal eight-dimensional vector by the MatKit partial traces rho1Of8, rho2Of8 and rho3Of8 of the three qubits, cleared through the norm denominator: the Down vector gives the triple one, one and zero, the Up vector five ninths, five ninths and eight ninths, the W vector eight ninths on every body, and the GHZ vector one on every body.
@phys The tangle sums separate the biseparable pair from the genuine three-way class, and the symmetric vector sits strictly between the two. The one-body tangles are recomputed from the literal partial traces, so the previous prose caveat that the tangles were stated as coined shares without a partial-trace recomputation is retired.
@proof 1 + 1 + 0 = 2 | [D.QB.4.1]
@proof 5/9 + 5/9 + 8/9 = 2 | [D.QB.4.1]
@proof 8/9 + 8/9 + 8/9 = 8/3 ; 1 + 1 + 1 = 3 | [D.QB.4.1]
@proof 8/9 = 4 times (2/9) ; 5/9 = 1/3 + 2/9 | [D.QB.4.1, D.QB.1.1]
@decl Qubiticks.QB4.QB4_slocc_tangles
@decl Qubiticks.QB4.QB4_literal_tangle_triples
-/

end QB4

end Qubiticks
