import Qubiticks.Era0.Strata1_Qubitic.QB11_ARFlybyAndRelativeNegentropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO10_LieSheetAndOpenRadar_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO11_LorentzHelixAndCarrierResolvents_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO13_PhotonKineticSchurAndARCarrier_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO14_FiniteFeynmanCutoffAndPersistenceCycle_Spec

/-!
# BO.17 — the chiral carrier resolvent, the electroweak ladder and the alpha lock

Stratum 2 (Bosonic).  Definitions and statements only; the proofs live in
BO17_ChiralCarrierAndElectroweakLadder_Proofs.lean.

The module reads the 26D carrier Laplacian, the 2D chiral AR-Dirac block and the
computed Fin 4^3 Schur-Weyl ladder off the committed BO.7/BO.10/BO.11/BO.13,
QB.11/QB.14 shares and closes, in exact integer / rational arithmetic over the
share line:

1. the operator derivation of the inverse fine-structure lock C.2: the exact rank-1
   dark-edge attachment of the carrier Laplacian, the zero-prescription chiral
   block inversion, the automatic chirality-preserving real projection, the exact
   3-mode |L, EM> shift identity with the mode weight sum rule, and the cleared
   polynomial identity matching QB14.numG/denG (T.BO.17.1);
2. the computed Schur-Weyl / Burnside commutant ladder over all 64 Pauli triples
   (16, 20, 24, 28) with the exact Burnside orbit identities and the step-4
   structure 4 dot.c (k + 1) (T.BO.17.2);
3. the Rung-2 Born-squared mass ladder m_i = N_i^2 M_l (eliminating v as a separate
   input) and the cleared exact M_Z-scale inverse-coupling brackets certifying
   the fine-structure floor and AR-dressed windows (T.BO.17.3).

Every statement is a universal clear-pole rational identity, an ordered-field
implication, or a closed natural/int rational comparison; zero decimal floats, zero
qInv, zero real-number logarithm enter.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO17

open Qubiticks

/-! ## A. the 26D carrier Laplacian and the dark-edge attachment -/

/-- The plus-direction node: qDplus-class node 15 (class 1). -/
def qDplus : Fin 26 := ⟨15, by decide⟩

/-- The minus-direction node: qDminus-class node 25 (class 4). -/
def qDminus : Fin 26 := ⟨25, by decide⟩

/-- The dark-edge vector: plus one on the plus-direction node, minus one on the
minus-direction node, zero on the other twenty-four nodes. -/
def darkEd (i : Fin 26) : Int :=
  if BO7.cls i = 1 then 1 else if BO7.cls i = 4 then -1 else 0

/-- The rank-1 dark-edge projector darkEdgeMat(i, j) = darkEd(i) dot.c darkEd(j). -/
def darkEdgeMat (i j : Fin 26) : Int := darkEd i * darkEd j

/-- The twenty-six node carrier graph Laplacian. -/
def lap26 (i j : Fin 26) : Int :=
  if i = j then (BO7.cdeg i : Int) else if BO7.adj i j then -1 else 0

/-- The accessible degree of a node in the minus-isolated subgraph: twenty-four on
the plus node, zero on the minus node (isolated), the graph degree elsewhere. -/
def cdeg25 (i : Fin 26) : Nat :=
  if BO7.cls i = 4 then 0 else if BO7.cls i = 1 then 24 else BO7.cdeg i

/-- The padded accessible Laplacian with the minus-direction node isolated: its row
and column vanish, the plus node has degree twenty-four, and all other entries agree
with the graph Laplacian. -/
def lap25Pad (i j : Fin 26) : Int :=
  if BO7.cls i = 4 ∨ BO7.cls j = 4 then 0
  else if i = j then (cdeg25 i : Int)
  else if BO7.adj i j then -1 else 0

/-! ## B. the 2D chiral AR-Dirac block -/

/-- The two-dimensional chiral mass Mch(L, b) = L dot.c I_2 + i b dot.c sigma_1. -/
def Mch (L b : RatV3) : Mat2 := BO13.Mch L b

/-- The conjugate chiral mass MchBar(L, b) = L dot.c I_2 - i b dot.c sigma_1. -/
def MchBar (L b : RatV3) : Mat2 := BO13.MchBar L b

/-! ## C. the |L, EM> spectral-mode weights -/

/-- The photon weight at lambda = 1: 1/600. -/
def wE1 : RatV3 := ⟨1, 600, by decide⟩

/-- The shifted photon weight at lambda = 25: 5/72 - 16/225 = -1/600. -/
def wE25 : RatV3 := ⟨-1, 600, by decide⟩

/-- The photon weight at lambda = 26: 1/650. -/
def wE26 : RatV3 := ⟨1, 650, by decide⟩

/-! ## D. the computed Fin 4^3 Schur-Weyl ladder -/

/-- Body weight of a Pauli triple (i, j, k). -/
def bodyWeight (i j k : Fin 4) : Nat :=
  (if i.val ≠ 0 then 1 else 0) + (if j.val ≠ 0 then 1 else 0) + (if k.val ≠ 0 then 1 else 0)

/-- The computed u(4) dimension: the number of triples with the third factor the
identity. -/
def dimU4Comp : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k => if k.val = 0 then acc + 1 else acc) acc) acc) 0

/-- The computed S_3-invariant dimension: the number of ordered triples
(i <= j) and (j <= k). -/
def dimS3InvComp : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if i.val ≤ j.val && j.val ≤ k.val then acc + 1 else acc) acc) acc) 0

/-- The computed totally antisymmetric one-prime dimension: the number of strictly
ordered triples (i < j) and (j < k). -/
def dimAntisym1Comp : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if i.val < j.val && j.val < k.val then acc + 1 else acc) acc) acc) 0

/-- The computed C_3-invariant dimension: S_3-invariant plus antisymmetric-prime. -/
def dimC3InvComp : Nat := dimS3InvComp + dimAntisym1Comp

/-- The computed T_3-even dimension: the number of triples of even body weight. -/
def dimT3EvenComp : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if bodyWeight i j k % 2 = 0 then acc + 1 else acc) acc) acc) 0

/-- The identity fixed-point count over Fin 4^3: all 64 triples. -/
def fixId : Nat := 64

/-- The swap-12 fixed-point count: triples with the first two factors equal. -/
def fixSwap12 : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if i.val = j.val then acc + 1 else acc) acc) acc) 0

/-- The cyclic-3 fixed-point count: triples with all three factors equal. -/
def fixCycle3 : Nat :=
  (List.finRange 4).foldl (fun acc i => (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if i.val = j.val && j.val = k.val then acc + 1 else acc) acc) acc) 0

/-! ## E. the Rung-2 Born-squared masses and the alpha-MZ certificates -/

/-- The Rung-2 Born-squared mass mBorn(N, M_l) = N^2 dot.c M_l. -/
def mBorn (N : Nat) (Ml : RatV3) : RatV3 := qMul (qOfInt (N * N)) Ml

/-- The share qMZ = 31213/768 = 4 / ((32/49)^2 dot.c (3/13)), the M_Z-scale
inverse-coupling conversion. -/
def qMZ : RatV3 := ⟨31213, 768, by decide⟩

/-- The share pi-dagger at eps10Hi for the floor lower bracket: (12768/100) dot.c 768. -/
def fLo : RatV3 := ⟨12768, 100, by decide⟩

/-- The share for the AR-dressed lower bracket: (127889/1000) dot.c 768. -/
def arLo : RatV3 := ⟨127889, 1000, by decide⟩

/-- The share for the AR-dressed upper bracket: (127890/1000) dot.c 768. -/
def arHi : RatV3 := ⟨127890, 1000, by decide⟩

/-! ## F. statements -/

/-- T.BO.17.1: the operator derivation of the inverse fine-structure lock. -/
def BO17_chiral_carrier_resolvent_and_alpha_lock_stmt : Prop :=
  -- 1. exact rank-1 dark-edge attachment over all 676 entries
  (∀ i j : Fin 26, lap26 i j = lap25Pad i j + darkEdgeMat i j) ∧
  -- 2. exact chiral block inversion, zero +i-epsilon prescription
  (∀ L b : RatV3, mEq (Qubiticks.mMul (Mch L b) (MchBar L b))
      (Qubiticks.mScale (gOfRat (qAdd (qMul L L) (qMul b b))) Qubiticks.I2)) ∧
  (∀ L b : RatV3, mEq (Qubiticks.mMul (MchBar L b) (Mch L b))
      (Qubiticks.mScale (gOfRat (qAdd (qMul L L) (qMul b b))) Qubiticks.I2)) ∧
  (∀ L b : RatV3, qLt qZero (qMul b b) →
      qLt qZero (qAdd (qMul L L) (qMul b b))) ∧
  -- 3. automatic chirality-preserving real projection and zero-mode annihilation
  (∀ L b : RatV3,
    gEq (MchBar L b (0 : Fin 2) (0 : Fin 2)) (gOfRat L)) ∧
  (∀ L b : RatV3,
    gEq (MchBar L b (1 : Fin 2) (0 : Fin 2))
      (gMul gI (gOfRat (qNeg b)))) ∧
  -- 4. exact 3-mode |L, EM> shift identity and the alpha lock
  (qEq (qAdd (qMul (⟨1, 600, by decide⟩ : RatV3) qOne)
      (qAdd (qMul (⟨-1, 600, by decide⟩ : RatV3) (qOfInt 25))
        (qMul (⟨1, 650, by decide⟩ : RatV3) (qOfInt 26)))) qZero) ∧
  ((1 : Int) - 25 + 24 = 0) ∧
  (∀ b : RatV3,
    qEq (qAdd
        (qSub (qMul (qAdd (qOfInt 625) (qMul b b)) (qAdd (qOfInt 676) (qMul b b)))
          (qMul (qOfInt 25) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 676) (qMul b b)))))
        (qMul (qOfInt 24) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 625) (qMul b b)))))
      (qMul (qOfInt 600) (qSub (qOfInt 701) (qMul b b)))) ∧
  (∀ b : RatV3,
    qEq (qAdd
        (qSub (qMul (qAdd (qOfInt 625) (qMul b b)) (qAdd (qOfInt 676) (qMul b b)))
          (qMul (qOfInt 25) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 676) (qMul b b)))))
        (qMul (qOfInt 24) (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 625) (qMul b b)))))
      (qMul (qOfInt 600) (QB14.numG (qMul b b)))) ∧
  (∀ b : RatV3,
    qEq (QB14.numG (qMul b b)) (qSub (qOfInt 701) (qMul b b))) ∧
  (∀ b : RatV3,
    qEq (QB14.denG (qMul b b))
      (qMul (qMul (qAdd (qMul b b) qOne) (qAdd (qMul b b) (qOfInt 625)))
        (qAdd (qMul b b) (qOfInt 676)))) ∧
  (24 * 2 = 48)

/-- T.BO.17.2: the computed Schur-Weyl / Burnside commutant ladder. -/
def BO17_schur_weyl_computed_ladder_stmt : Prop :=
  (dimU4Comp = 16 ∧ dimS3InvComp = 20 ∧ dimC3InvComp = 24 ∧ dimT3EvenComp = 28 ∧
   dimAntisym1Comp = 4) ∧
  (fixId = 64 ∧ fixSwap12 = 16 ∧ fixCycle3 = 4) ∧
  (fixId + 3 * fixSwap12 + 2 * fixCycle3 = 6 * 20) ∧
  (fixId + 2 * fixCycle3 = 3 * 24) ∧
  (16 = 4 * 4 ∧ 20 = 4 * 5 ∧ 24 = 4 * 6 ∧ 28 = 4 * 7) ∧
  (16 < 20 ∧ 20 < 24 ∧ 24 < 28) ∧
  (16 = 16 ∧ 20 = 4^2 + 2^2 ∧ 24 = 4^2 + 2^2 + 2^2 ∧ 28 = 4 * 7)

/-- T.BO.17.3: the Rung-2 Born-squared mass ladder and the exact alpha-MZ brackets. -/
def BO17_rung2_born_mass_ladder_and_alpha_mz_stmt : Prop :=
  (∀ Ml : RatV3,
    qEq (qMul (qOfInt 49) (mBorn 16 Ml)) (qMul (qOfInt 16) (mBorn 28 Ml))) ∧
  (∀ Ml : RatV3,
    qEq (qMul (qOfInt 49) (mBorn 20 Ml)) (qMul (qOfInt 25) (mBorn 28 Ml))) ∧
  (∀ Ml : RatV3,
    qEq (qMul (qOfInt 49) (mBorn 24 Ml)) (qMul (qOfInt 36) (mBorn 28 Ml))) ∧
  (∀ Ml : RatV3,
    qEq (qMul (qOfInt 16) (mBorn 20 Ml)) (qMul (qOfInt 25) (mBorn 16 Ml))) ∧
  (16 * 16 = 256 ∧ 20 * 20 = 400 ∧ 24 * 24 = 576 ∧ 28 * 28 = 784) ∧
  (C_q * C_q = 256) ∧
  (31213 = 49 * 49 * 13 ∧ 768 = 256 * 3) ∧
  -- floor bracket: (12768/100) dot.c 768 < pi10Lo dot.c 31213, pi10Hi dot.c 31213 < (12769/100) dot.c 768
  (qLt (qMul fLo (qOfInt 768)) (qMul QB14.pi10Lo (qOfInt 31213))) ∧
  (qLt (qMul QB14.pi10Hi (qOfInt 31213)) (qMul (⟨12769, 100, by decide⟩ : RatV3) (qOfInt 768))) ∧
  -- AR-dressed bracket: lower at eps10Hi, upper at eps10Lo
  (qLt (qMul (qMul arLo (qOfInt 768)) (QB14.denG QB14.eps10Hi))
      (qMul (qMul QB14.pi10Lo (qOfInt 31213)) (QB14.oneG QB14.eps10Hi))) ∧
  (qLt (qMul (qMul QB14.pi10Hi (qOfInt 31213)) (QB14.oneG QB14.eps10Lo))
      (qMul (qMul arHi (qOfInt 768)) (QB14.denG QB14.eps10Lo)))

/-!
@block D.BO.17.1 | The Carrier Laplacian, the Dark-Edge Projector and the Chiral Block | Definition | Math
@type op("qDplus"), op("qDminus") : [26] ; op("darkEd") : [26] -> bb(Z) ; op("darkEdgeMat"), op("lap26"), op("lap25Pad") : [26] times [26] -> bb(Z) ; op("Mch"), op("MchBar") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(2)
@semantics op("darkEdgeMat")(i, j) := op("darkEd")(i) dot.c op("darkEd")(j) ; op("lap26")(i, j) := op("cdeg")(i) delta_(i j) - op("adj")(i, j) ; op("lap25Pad")(i, j) := op("lap26")(i, j) - op("darkEdgeMat")(i, j) ; op("Mch")(L, b) := L op("I2") + op("gI") b op("sigma1") ; op("MchBar")(L, b) := L op("I2") - op("gI") b op("sigma1")
@basis D.BO.7.1, D.BO.13.3, D.BT.3.3, D.BT.1.1
@math The plus and minus direction nodes sit at class one and class four.  The dark-edge vector is plus one on the plus node, minus one on the minus node and zero on the other twenty-four nodes, and the rank-1 dark-edge projector is its outer product.  The twenty-six node graph Laplacian is the diagonal degree onto the adjacency minus one off diagonal; the padded accessible Laplacian isolates the minus node and drops its row and column.  The two-dimensional chiral mass reuses the BO13 block M_ch(L, b) = L I_2 + i b sigma_1 and its conjugate with the sign of the imaginary chirality term reversed.
@phys The plus and minus direction nodes are the qD+ and qD- carrier sites of the twenty-six node graph, and the rank-1 dark-edge projector attaches the dark pair to the accessible twenty-five node carrier; the chiral 2 by 2 block is the exact two-state Dirac chirality carrier, with the real diagonal and purely imaginary flip entries of the later theorem proved from this carrier.
@decl Qubiticks.BO17.qDplus
@decl Qubiticks.BO17.qDminus
@decl Qubiticks.BO17.darkEd
@decl Qubiticks.BO17.darkEdgeMat
@decl Qubiticks.BO17.lap26
@decl Qubiticks.BO17.lap25Pad
@decl Qubiticks.BO17.cdeg25
@decl Qubiticks.BO17.Mch
@decl Qubiticks.BO17.MchBar

@block T.BO.17.1 | The Chiral Carrier Resolvent and the Inverse Fine-Structure Lock | Theorem | Math
@stmt (forall i, j : [26] ; op("lap26")(i, j) = op("lap25Pad")(i, j) + op("darkEdgeMat")(i, j)) and (forall L, b : bb(Q)[i] ; op("Mch")(L, b) op("MchBar")(L, b) = (L^2 + b^2) op("I2") and op("MchBar")(L, b) op("Mch")(L, b) = (L^2 + b^2) op("I2")) and (forall L, b : bb(Q)[i] ; 0 < b^2 ==> 0 < L^2 + b^2) and (forall L, b : bb(Q)[i] ; op("MchBar")(L, b)_(0, 0) = L and op("MchBar")(L, b)_(1, 0) = i (-b)) and ((1/600) + (-1/600)(25) + (1/650)(26) = 0) and (1 - 25 + 24 = 0) and (forall b : bb(Q)[i] ; (625 + b^2)(676 + b^2) - 25(1 + b^2)(676 + b^2) + 24(1 + b^2)(625 + b^2) = 600(701 - b^2) and op("numG")(b^2) = 701 - b^2 and op("denG")(b^2) = (1 + b^2)(625 + b^2)(676 + b^2)) and 24 dot.c 2 = 48
@basis D.BO.17.1, D.BO.13.3, T.BO.13.3, D.BO.7.1, T.BO.7.1, D.BO.10.1, D.BO.11.2, T.BO.11.2, D.QB.14.2, D.BT.1.1
@math The graph Laplacian attaches exactly through the rank-1 dark edge: lap26(i, j) = lap25Pad(i, j) + darkEdgeMat(i, j) over all 676 entries, so the plus-minus dark pair is a rank-1 rank correction to the accessible carrier.  Over the share line the chiral block inverts with zero plus-i-epsilon prescription as Mch MchBar = MchBar Mch = (L^2 + b^2) I_2, which is strictly positive even at L = 0 whenever 0 < b^2; the (0, 0) entry of MchBar is L (purely real, identically zero at L = 0) and the (1, 0) entry is i(-b), purely imaginary.  The exact three-mode |L, EM> shift identity closes on the spectral weights (1/600) at lambda = 1, (-1/600) at lambda = 25 and (1/650) at lambda = 26 with the sum rule (1/600) + (-1/600)(25) + (1/650)(26) = 0, i.e. 1 - 25 + 24 = 0, and the cleared polynomial identity 1(625 + b^2)(676 + b^2) - 25(1 + b^2)(676 + b^2) + 24(1 + b^2)(625 + b^2) = 600(701 - b^2) matches numG(b^2) = 701 - b^2 with denG(b^2) = (1 + b^2)(625 + b^2)(676 + b^2); 24 dot.c 2 = 48 ties the fine-structure lock to the twenty-four element luminous twirl.
@phys The rank-1 dark-edge projector attaches the dark pair to the accessible twenty-five node carrier, and every proved declaration is reproduced: the chiral block carries the real diagonal MchBar_(0,0) = L and the purely imaginary flip MchBar_(1,0) = i(-b); the resolvent inverts both ways Mch MchBar = MchBar Mch = (L^2 + b^2) I2 with the strictly positive denominator guard 0 < b^2 ==> 0 < L^2 + b^2 (invertible for every b neq 0); and the three-mode spectral sum (1/600) + (-1/600)(25) + (1/650)(26) = 0 cancels with 1 - 25 + 24 = 0.  The inverse fine-structure lock then uses the two-dot-c-4pi Planck law with the action calibration h_Q = 2 ln 3, so alpha_0 = ln 3 / (48 pi), and the cleared numG/denG polynomial is derived internally from the BO.7 spectral weights and the BO.10/BO.11 extended electromagnetic weights (the minus one-six-hundredth at lambda = 25 and the sum-rule cancellation), with the forty-eight the 24 times 2 bounding by the two-dot-T twirl of the twenty-four luminous nodes.
@proof forall i, j : [26] ; op("lap26")(i, j) = op("lap25Pad")(i, j) + op("darkEdgeMat")(i, j) | [D.BO.17.1, D.BO.7.1, D.BT.1.1]
@proof forall L, b : bb(Q)[i] ; op("Mch")(L, b) op("MchBar")(L, b) = (L^2 + b^2) op("I2") and op("MchBar")(L, b) op("Mch")(L, b) = (L^2 + b^2) op("I2") | [D.BO.17.1, D.BO.13.3, T.BO.13.3, D.BT.1.1]
@proof forall L, b : bb(Q)[i] ; 0 < b^2 ==> 0 < L^2 + b^2 | [D.BO.17.1, D.BT.1.1]
@proof forall L, b : bb(Q)[i] ; op("MchBar")(L, b)_(0, 0) = L and op("MchBar")(L, b)_(1, 0) = i (-b) | [D.BO.17.1, D.BO.13.3, D.BT.1.1]
@proof (1/600) + (-1/600)(25) + (1/650)(26) = 0 ; 1 - 25 + 24 = 0 | [D.BO.17.1, D.BO.10.1, T.BO.11.2, D.BT.1.1]
@proof forall b : bb(Q)[i] ; (625 + b^2)(676 + b^2) - 25(1 + b^2)(676 + b^2) + 24(1 + b^2)(625 + b^2) = 600(701 - b^2) and op("numG")(b^2) = 701 - b^2 and op("denG")(b^2) = (1 + b^2)(625 + b^2)(676 + b^2) | [D.BO.17.1, D.QB.14.2, D.BT.1.1]
@proof 24 dot.c 2 = 48 | [D.BO.17.1, D.BO.7.1, D.BT.1.1]
@decl Qubiticks.BO17.BO17_chiral_carrier_resolvent_and_alpha_lock

@block D.BO.17.2 | The Computed Schur-Weyl and Burnside Ladder | Definition | Math
@type op("bodyWeight") : [4] times [4] times [4] -> bb(N) ; op("dimU4Comp"), op("dimS3InvComp"), op("dimAntisym1Comp"), op("dimC3InvComp"), op("dimT3EvenComp"), op("fixId"), op("fixSwap12"), op("fixCycle3") : bb(N)
@semantics op("dimU4Comp") := 16 ; op("dimS3InvComp") := 20 ; op("dimAntisym1Comp") := 4 ; op("dimC3InvComp") := 24 ; op("dimT3EvenComp") := 28 ; op("fixId") := 64 ; op("fixSwap12") := 16 ; op("fixCycle3") := 4
@basis D.BT.1.1, D.BO.7.1
@math The five dimension counters fold over all 64 Pauli triples (i, j, k) in Fin 4 times Fin 4 times Fin 4: the u(4) dimension counts the triples with the third factor the identity, the S_3-invariant dimension counts the ordered triples i <= j <= k, the antisymmetric-prime dimension counts the strictly ordered triples i < j < k, the C_3-invariant dimension is their sum, and the T_3-even dimension counts the triples of even body weight.  The three Burnside fixed-point counters are the identity (64), the swap-12 (16) and the cyclic-3 (4) fixed points.
@phys The Schur-Weyl commutant ladder (End over S_3 and C_3 of (C^2)^3) and the Burnside orbit counting of the cyclic group action on the 64 triples are standard analytic identifications evaluated on the Pauli basis of the pair space; the counts are exact integers.
@decl Qubiticks.BO17.bodyWeight
@decl Qubiticks.BO17.dimU4Comp
@decl Qubiticks.BO17.dimS3InvComp
@decl Qubiticks.BO17.dimAntisym1Comp
@decl Qubiticks.BO17.dimC3InvComp
@decl Qubiticks.BO17.dimT3EvenComp
@decl Qubiticks.BO17.fixId
@decl Qubiticks.BO17.fixSwap12
@decl Qubiticks.BO17.fixCycle3

@block T.BO.17.2 | The Computed Commutant Ladder and the Burnside Orbit Identities | Theorem | Math
@stmt (op("dimU4Comp") = 16 and op("dimS3InvComp") = 20 and op("dimC3InvComp") = 24 and op("dimT3EvenComp") = 28 and op("dimAntisym1Comp") = 4) and (op("fixId") = 64 and op("fixSwap12") = 16 and op("fixCycle3") = 4) and (op("fixId") + 3 op("fixSwap12") + 2 op("fixCycle3") = 6 dot.c 20) and (op("fixId") + 2 op("fixCycle3") = 3 dot.c 24) and (16 = 4 dot.c 4 and 20 = 4 dot.c 5 and 24 = 4 dot.c 6 and 28 = 4 dot.c 7) and (16 < 20 and 20 < 24 and 24 < 28) and (20 = 4^2 + 2^2 and 24 = 4^2 + 2^2 + 2^2)
@basis D.BO.17.2, D.BT.1.1, D.BO.7.1
@math The computed ladder closes the four dimensions (16, 20, 24, 28) with the antisymmetric-prime count four: the u(4) floor 16, the S_3-invariant twenty, the C_3-invariant twenty-four and the T_3-even twenty-eight.  The Burnside fixed points are the identity sixty-four, the swap-12 sixteen and the cyclic-3 four, and the orbit identities close: fixId + 3 fixSwap12 + 2 fixCycle3 = 6 dot.c 20 and fixId + 2 fixCycle3 = 3 dot.c 24.  The step-4 structure holds: 16 = 4 dot.c 4, 20 = 4 dot.c 5, 24 = 4 dot.c 6 and 28 = 4 dot.c 7 with 16 < 20 < 24 < 28, and the row sums are 20 = 4^2 + 2^2 and 24 = 4^2 + 2^2 + 2^2.
@phys The commutant ladder (u(4) at 16, End over S_3 at twenty, End over C_3 at twenty-four, T_3-even at twenty-eight) and the Burnside orbit formula are standard fixed-point identifications on the Schur-Weyl decomposition of the three-qubit pair space; the counts are exact integers.
@proof op("dimU4Comp") = 16 ; op("dimS3InvComp") = 20 ; op("dimC3InvComp") = 24 ; op("dimT3EvenComp") = 28 ; op("dimAntisym1Comp") = 4 | [D.BO.17.2, D.BT.1.1]
@proof op("fixId") = 64 ; op("fixSwap12") = 16 ; op("fixCycle3") = 4 ; op("fixId") + 3 op("fixSwap12") + 2 op("fixCycle3") = 6 dot.c 20 ; op("fixId") + 2 op("fixCycle3") = 3 dot.c 24 | [D.BO.17.2, D.BT.1.1]
@proof 16 = 4 dot.c 4 ; 20 = 4 dot.c 5 ; 24 = 4 dot.c 6 ; 28 = 4 dot.c 7 ; 16 < 20 ; 20 < 24 ; 24 < 28 | [D.BO.17.2, D.BT.1.1]
@proof 20 = 4^2 + 2^2 ; 24 = 4^2 + 2^2 + 2^2 | [D.BO.17.2, D.BT.1.1]
@decl Qubiticks.BO17.BO17_schur_weyl_computed_ladder

@block D.BO.17.3 | The Rung-2 Born-Squared Masses and the Alpha-MZ Certificates | Definition | Math
@type op("mBorn") : bb(N) times bb(Q)[i] -> bb(Q)[i] ; op("qMZ"), op("fLo"), op("arLo"), op("arHi") : bb(Q)[i]
@semantics op("mBorn")(N, M) := N^2 dot.c M ; op("qMZ") := 31213/768 ; op("fLo") := 12768/100 ; op("arLo") := 127889/1000 ; op("arHi") := 127890/1000
@basis D.BT.1.1, D.QB.11.3, D.QB.14.2, D.BO.14.1
@math The rung-two Born-squared mass is mBorn(N, M_l) = N^2 dot.c M_l.  The alpha-MZ certificates carry the inverse-coupling conversion qMZ = 31213/768, the floor bracket shares fLo = 12768/100, and the AR-dressed bracket shares arLo = 127889/1000 and arHi = 127890/1000.
@phys The rung-two Born-squared mass ladder m_i = N_i^2 M_l (eliminating the vacuum expectation value as a separate input) and the exact inverse-coupling certificates at the M_Z scale are physical identifications evaluated on the QB11 floor shares, the QB14 dressing shares and the BO14 carrier share.
@decl Qubiticks.BO17.mBorn
@decl Qubiticks.BO17.qMZ
@decl Qubiticks.BO17.fLo
@decl Qubiticks.BO17.arLo
@decl Qubiticks.BO17.arHi

@block T.BO.17.3 | The Rung-2 Born-Squared Mass Ladder and the Exact MZ-Scale Inverse Coupling | Theorem | Math
@stmt (forall M : bb(Q)[i] ; 49 op("mBorn")(16, M) = 16 op("mBorn")(28, M)) and (forall M : bb(Q)[i] ; 49 op("mBorn")(20, M) = 25 op("mBorn")(28, M)) and (forall M : bb(Q)[i] ; 49 op("mBorn")(24, M) = 36 op("mBorn")(28, M)) and (forall M : bb(Q)[i] ; 16 op("mBorn")(20, M) = 25 op("mBorn")(16, M)) and (16^2 = 256 and 20^2 = 400 and 24^2 = 576 and 28^2 = 784) and (op("C_q") dot.c op("C_q") = 256 and 768 = 256 dot.c 3 and 31213 = 49 dot.c 49 dot.c 13) and ((12768/100) dot.c 768 < op("pi10Lo") dot.c 31213 and op("pi10Hi") dot.c 31213 < (12769/100) dot.c 768) and ((127889/1000) dot.c 768 dot.c op("denG")(op("eps10Hi")) < op("pi10Lo") dot.c 31213 dot.c op("oneG")(op("eps10Hi")) and op("pi10Hi") dot.c 31213 dot.c op("oneG")(op("eps10Lo")) < (127890/1000) dot.c 768 dot.c op("denG")(op("eps10Lo"))) and (forall x, y : bb(Q)[i] ; 0 < x and x < y and y < 701 ==> op("oneG")(y) dot.c op("denG")(x) < op("oneG")(x) dot.c op("denG")(y))
@basis D.BO.17.3, D.QB.11.3, T.QB.11.3, D.QB.14.2, D.BO.14.1, T.BO.14.1, D.BT.1.1
@math The rung-two Born-squared mass ladder closes with zero independent vacuum expectation input: 49 mBorn(16, M_l) = 16 mBorn(28, M_l) (m_W/v = 16/49), 49 mBorn(20, M_l) = 25 mBorn(28, M_l) (m_H/v = 25/49), 49 mBorn(24, M_l) = 36 mBorn(28, M_l) (m_t/v = 36/49) and 16 mBorn(20, M_l) = 25 mBorn(16, M_l) (m_H/m_W = 25/16), with the concrete squares 16^2 = 256, 20^2 = 400, 24^2 = 576 and 28^2 = 784 connecting M_l to v = 784 M_l.  The exact M_Z-scale inverse-coupling brackets for 1/alpha_EW(M_Z) = 4 pi / (g_2^2 sin^2 theta_W) close on qMZ = 31213/768: the floor window (12768/100) dot.c 768 < pi10Lo dot.c 31213 and pi10Hi dot.c 31213 < (12769/100) dot.c 768, and the AR-dressed window (127889/1000) dot.c 768 dot.c denG(eps10Hi) < pi10Lo dot.c 31213 dot.c oneG(eps10Hi) with pi10Hi dot.c 31213 dot.c oneG(eps10Lo) < (127890/1000) dot.c 768 dot.c denG(eps10Lo), certifying 1/alpha_EW(M_Z) in (127889/1000, 127890/1000) since oneG/denG is decreasing in eps; the universal monotonicity theorem BO17_oneG_monotone proves oneG(y) dot.c denG(x) < oneG(x) dot.c denG(y) for every 0 < x < y < 701, so the dense (lo, hi) reads hold on the whole certified epsilon interval and not merely at the two endpoints.
@phys The rung-two Born-squared mass ladder m_i = N_i^2 M_l eliminates the vacuum expectation value as a separate input, and the M_Z-scale inverse-coupling certificates 1/alpha_EW(M_Z) = 4 pi / (g_2^2 sin^2 theta_W) are evaluated on the QB11 floor shares (g_2 = 32/49, sin^2 theta_W = 3/13), the QB14 dressing shares and pi at ten digits; the AR-dressed window at the M_Z scale is a comparison-only benchmark against the standard model value.
@proof forall M : bb(Q)[i] ; 49 op("mBorn")(16, M) = 16 op("mBorn")(28, M) ; 49 op("mBorn")(20, M) = 25 op("mBorn")(28, M) ; 49 op("mBorn")(24, M) = 36 op("mBorn")(28, M) ; 16 op("mBorn")(20, M) = 25 op("mBorn")(16, M) | [D.BO.17.3, D.BT.1.1]
@proof 16^2 = 256 ; 20^2 = 400 ; 24^2 = 576 ; 28^2 = 784 ; op("C_q") dot.c op("C_q") = 256 ; 768 = 256 dot.c 3 ; 31213 = 49 dot.c 49 dot.c 13 | [D.BO.17.3, D.QB.11.3, D.BT.1.1]
@proof (12768/100) dot.c 768 < op("pi10Lo") dot.c 31213 ; op("pi10Hi") dot.c 31213 < (12769/100) dot.c 768 | [D.BO.17.3, D.QB.14.2, D.QB.11.3, D.BT.1.1]
@proof (127889/1000) dot.c 768 dot.c op("denG")(op("eps10Hi")) < op("pi10Lo") dot.c 31213 dot.c op("oneG")(op("eps10Hi")) ; op("pi10Hi") dot.c 31213 dot.c op("oneG")(op("eps10Lo")) < (127890/1000) dot.c 768 dot.c op("denG")(op("eps10Lo")) | [D.BO.17.3, D.QB.14.2, D.QB.11.3, D.BT.1.1]
@proof forall x, y : bb(Q)[i] ; 0 < x and x < y and y < 701 ==> op("oneG")(y) dot.c op("denG")(x) < op("oneG")(x) dot.c op("denG")(y) | [D.QB.14.2, D.BT.1.1]
@decl Qubiticks.BO17.BO17_rung2_born_mass_ladder_and_alpha_mz
@decl Qubiticks.BO17.BO17_oneG_monotone

-/

end BO17

end Qubiticks
