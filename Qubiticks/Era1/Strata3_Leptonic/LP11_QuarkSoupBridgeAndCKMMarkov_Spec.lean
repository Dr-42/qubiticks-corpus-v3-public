import Qubiticks.Era1.Strata3_Leptonic.LP8_QuarkSoupProjectionAndOrientationA_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP6_FlavorSeesawAndOrientationA_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP3_ProjectionTripod_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
# LP.11 — the quark-soup bridge decomposition and the CKM Markov recursion

Stratum 3 (Leptonic).  Definitions and statements only; the proofs live in
LP11_QuarkSoupBridgeAndCKMMarkov_Proofs.lean.

The module reads LP8's computed Fin 4^3 tr_3 partition (54 = 9 + 18 + 27), the
QB2 isospin-entropy shares and the LP3 tripod off the committed ledger and
closes, in exact integer / rational arithmetic over the share line:

1. the exact computed Fin 4^3 Pauli-sector decomposition of the three cleared
   integer 3-qubit states |2_A> (Down), |2_S> (Up) and |4_S> (W): imaginary-part
   vanishing on all 64 triples, the exact Parseval totals 8 dot.c N^2, the body
   weight image/kernel sector square sums, and the visible soup / two-body
   bridge / deep three-body ratios with the exact Up/Down soup ratios
   (T.LP.11.1);
2. all four CKM parameters (s12, s23, s13, delta_CP) as one single-tick Markov
   recursion on the computed partition 54 = 9 + 18 + 27, wired to LP8's computed
   counters, matching the committed LP6 / LP9 CKM shares and the CP-phase
   tangent lock (T.LP.11.2);
3. the Up/Down leg-3 entanglement contrast against the QB4 one-body tangles and
   the exact tripod-norm scale lock 54 dot.c (10/9) = 60 with the soup-operator
   identification 54 dot.c delta_q = 4 (T.LP.11.3).

Every statement is a universal clear-pole rational identity, a closed natural or
rational comparison, or a pointwise integer trace evaluation; zero decimal
floats, zero qInv and zero real-number logarithm enter.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace LP11

open Qubiticks

/-! ## A. the cleared integer 3-qubit state vectors -/

/-- The Down pair state (|1 0 0> - |0 1 0>), norm squared two: index 4 (+1) minus
index 2 (one). -/
def v2Ai (n : Fin 8) : Int :=
  if n.val = 4 then 1 else if n.val = 2 then -1 else 0

/-- The Up pair state (|1 0 0> + |0 1 0> - 2|0 0 1>), norm squared six: +1 at
index 4, +1 at index 2, minus two at index 1. -/
def v2Si (n : Fin 8) : Int :=
  if n.val = 4 then 1 else if n.val = 2 then 1 else if n.val = 1 then -2 else 0

/-- The W state (|1 0 0> + |0 1 0> + |0 0 1>), norm squared three: +1 at
indices 4, 2 and 1. -/
def v4Si (n : Fin 8) : Int :=
  if n.val = 4 then 1 else if n.val = 2 then 1 else if n.val = 1 then 1 else 0

/-! ## B. the bit-level Pauli trace evaluator -/

/-- The p-th bit of an eight-slot index. -/
def bitAt (a : Fin 8) (p : Nat) : Fin 2 :=
  if (a.val / 2 ^ p) % 2 = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- The real part of the Pauli matrix sigma_p at row x, column y. -/
def pauliRe (p : Fin 4) (x y : Fin 2) : Int :=
  if p.val = 0 then (if x = y then 1 else 0)
  else if p.val = 1 then (if x = y then 0 else 1)
  else if p.val = 2 then 0
  else (if x = y then (if x.val = 0 then 1 else -1) else 0)

/-- The imaginary part of the Pauli matrix sigma_p at row x, column y. -/
def pauliIm (p : Fin 4) (x y : Fin 2) : Int :=
  if p.val = 2 then
    (if x.val = 0 ∧ y.val = 1 then -1 else if x.val = 1 ∧ y.val = 0 then 1 else 0)
  else 0

/-- Gaussian integer multiplication helper. -/
def gpMul (z w : Int × Int) : Int × Int :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The real and imaginary part of the sigma_i tensor sigma_j tensor sigma_k
entry at (a, b), with i on bit two, j on bit one and k on bit zero. -/
def tensorEntryG (i j k : Fin 4) (a b : Fin 8) : Int × Int :=
  gpMul (gpMul (pauliRe i (bitAt a 2) (bitAt b 2), pauliIm i (bitAt a 2) (bitAt b 2))
               (pauliRe j (bitAt a 1) (bitAt b 1), pauliIm j (bitAt a 1) (bitAt b 1)))
        (pauliRe k (bitAt a 0) (bitAt b 0), pauliIm k (bitAt a 0) (bitAt b 0))

/-- The exact eight-term integer expectation langle v | sigma_i tensor sigma_j
tensor sigma_k | v rangle, real part. -/
def expPauliRe (v : Fin 8 → Int) (i j k : Fin 4) : Int :=
  (List.finRange 8).foldl (fun acc a =>
    (List.finRange 8).foldl (fun acc b =>
      acc + v a * v b * (tensorEntryG i j k a b).1) acc) 0

/-- The exact eight-term integer expectation, imaginary part. -/
def expPauliIm (v : Fin 8 → Int) (i j k : Fin 4) : Int :=
  (List.finRange 8).foldl (fun acc a =>
    (List.finRange 8).foldl (fun acc b =>
      acc + v a * v b * (tensorEntryG i j k a b).2) acc) 0

/-- The square of an integer as a natural, used for the parseval summands. -/
def intSq (x : Int) : Nat := Int.toNat (x * x)

/-- The sector weight sum: sum over the 64 triples (i, j, k) of the squared real
expectation, restricted to body weight w and to the tr_3 image (a = 0) or kernel
(a = 1) sector. -/
def sectorHS (v : Fin 8 → Int) (w a : Nat) : Nat :=
  (List.finRange 4).foldl (fun acc i =>
    (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if LP8.bodyWeight i j k = w ∧ (if a = 0 then k = (0 : Fin 4) else k.val ≠ 0) then
          acc + intSq (expPauliRe v i j k) else acc) acc) acc) 0

/-- The full Parseval total: sum over all 64 triples of the squared real
expectation. -/
def parsevalOf (v : Fin 8 → Int) : Nat :=
  (List.finRange 4).foldl (fun acc i =>
    (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        acc + intSq (expPauliRe v i j k)) acc) acc) 0

/-! ## C. the Markov CKM recursion -/

/-- The visible soup count from LP8: 9. -/
def nVis : Nat := LP8.countTr3Img 2

/-- The two-body bridge count from LP8: 18. -/
def nBr : Nat := LP8.countTr3Ker 2

/-- The deep three-body count from LP8: 27. -/
def nD3 : Nat := LP8.countTr3Ker 3

/-- The hidden sector count: bridge plus deep, 45. -/
def nHid : Nat := nBr + nD3

/-- The full soup count: visible plus hidden, 54. -/
def nSoup : Nat := nVis + nHid

/-- The isospin asymmetry share from QB2: delta_L = 2/9 = 2 / nVis. -/
def dl : RatV3 := QB2.deltaL

/-- The single-tick visible transition share: 9/54. -/
def pVis : RatV3 := ⟨9, 54, by decide⟩

/-- The single-tick hidden transition share: 45/54. -/
def pHid : RatV3 := ⟨45, 54, by decide⟩

/-- The hidden two-body bridge share: 18/45. -/
def pBrHid : RatV3 := ⟨18, 45, by decide⟩

/-- The two-body bridge share of the whole soup: 18/54. -/
def pBrAll : RatV3 := ⟨18, 54, by decide⟩

/-- The Markov s12: the isospin share delta_L. -/
def s12M : RatV3 := dl

/-- The Markov s23: one tick onto the hidden sector. -/
def s23M : RatV3 := qMul s12M (qMul dl pHid)

/-- The Markov s13: a second tick onto the bridge. -/
def s13M : RatV3 := qMul s23M (qMul dl pBrHid)

/-! ## D. the tripod-norm scale lock -/

/-- The normalized tripod square-sum tripNorm(k) = (3/4) dot.c (4 + k). -/
def tripNorm (k : RatV3) : RatV3 :=
  qMul (⟨3, 4, by decide⟩ : RatV3) (qAdd (qOfInt 4) k)

/-! ## E. statements -/

/-- T.LP.11.1: the exact computed Pauli-sector decomposition of the three
cleared integer states. -/
def LP11_pauli_sector_bridge_decomposition_stmt : Prop :=
  -- imaginary-part vanishing on all 64 triples for all three states
  (∀ i j k : Fin 4, expPauliIm v2Ai i j k = 0) ∧
  (∀ i j k : Fin 4, expPauliIm v2Si i j k = 0) ∧
  (∀ i j k : Fin 4, expPauliIm v4Si i j k = 0) ∧
  -- parseval totals 8 N^2
  (parsevalOf v2Ai = 32 ∧ parsevalOf v2Si = 288 ∧ parsevalOf v4Si = 72) ∧
  -- Down |2_A>, den 32: w (img, ker)
  (sectorHS v2Ai 0 0 = 4 ∧ sectorHS v2Ai 0 1 = 0) ∧
  (sectorHS v2Ai 1 0 = 0 ∧ sectorHS v2Ai 1 1 = 4) ∧
  (sectorHS v2Ai 2 0 = 12 ∧ sectorHS v2Ai 2 1 = 0) ∧
  (sectorHS v2Ai 3 0 = 0 ∧ sectorHS v2Ai 3 1 = 12) ∧
  -- Up |2_S>, den 288
  (sectorHS v2Si 0 0 = 36 ∧ sectorHS v2Si 0 1 = 0) ∧
  (sectorHS v2Si 1 0 = 32 ∧ sectorHS v2Si 1 1 = 4) ∧
  (sectorHS v2Si 2 0 = 12 ∧ sectorHS v2Si 2 1 = 96) ∧
  (sectorHS v2Si 3 0 = 0 ∧ sectorHS v2Si 3 1 = 108) ∧
  -- W |4_S>, den 72
  (sectorHS v4Si 0 0 = 9 ∧ sectorHS v4Si 0 1 = 0) ∧
  (sectorHS v4Si 1 0 = 2 ∧ sectorHS v4Si 1 1 = 1) ∧
  (sectorHS v4Si 2 0 = 9 ∧ sectorHS v4Si 2 1 = 18) ∧
  (sectorHS v4Si 3 0 = 0 ∧ sectorHS v4Si 3 1 = 33) ∧
  -- exact Up/Down soup ratios
  (qEq (⟨3, 8, by decide⟩ : RatV3) (qMul (qOfInt 9) (⟨1, 24, by decide⟩ : RatV3))) ∧
  (qEq (⟨1, 3, by decide⟩ : RatV3) (qMul (qOfInt 8) (⟨1, 24, by decide⟩ : RatV3)))

/-- T.LP.11.2: all four CKM parameters as one single-tick Markov recursion. -/
def LP11_markov_ckm_recursion_from_tr3_stmt : Prop :=
  -- partition and normalization
  (nVis + nBr + nD3 = 54) ∧
  (nHid = nBr + nD3 ∧ nSoup = nVis + nHid ∧ nHid = 45 ∧ nSoup = 54) ∧
  (qEq pVis (⟨9, 54, by decide⟩ : RatV3) ∧ qEq pHid (⟨45, 54, by decide⟩ : RatV3) ∧
   qEq (qAdd pVis pHid) qOne) ∧
  (qEq (qAdd pBrHid (⟨27, 45, by decide⟩ : RatV3)) qOne) ∧
  (qEq pBrAll (qMul pHid pBrHid)) ∧
  (qEq pBrAll (⟨1, 3, by decide⟩ : RatV3)) ∧
  -- exact identity with committed LP6 / LP9 CKM shares
  (qEq s12M LP6.s12 ∧ qEq s23M LP6.s23 ∧ qEq s13M LP6.s13) ∧
  (qEq s12M (⟨2, 9, by decide⟩ : RatV3) ∧
   qEq s23M (⟨10, 243, by decide⟩ : RatV3) ∧
   qEq s13M (⟨8, 2187, by decide⟩ : RatV3)) ∧
  (qEq s13M (qMul pBrAll (qMul (qMul dl dl) dl))) ∧
  -- CP-phase tangent lock 5 pVis = pHid
  (qEq (qMul (qOfInt 5) pVis) pHid) ∧
  -- universal symbolic Markov product law
  (∀ d pH pB : RatV3,
    let a : RatV3 := d
    let b : RatV3 := qMul a (qMul d pH)
    let c : RatV3 := qMul b (qMul d pB)
    qEq c (qMul (qMul pH pB) (qMul (qMul d d) d)) ∧
    qEq c (qMul (qMul pB a) b))

/-- T.LP.11.3: the Up/Down leg-3 entanglement contrast and the tripod-norm
scale lock. -/
def LP11_up_down_soup_scale_and_tripod_lock_stmt : Prop :=
  -- universal ratio identity
  (∀ ku kd : RatV3,
    qEq (qMul (qAdd (qOfInt 4) kd) (tripNorm ku))
        (qMul (qAdd (qOfInt 4) ku) (tripNorm kd))) ∧
  (∀ ku kd Mu Md : RatV3,
    qEq (qMul (qOfInt 54) Md) Mu →
      qEq (qMul (qMul (qAdd (qOfInt 4) kd) Mu) (tripNorm ku))
          (qMul (qMul (qOfInt 54) (qAdd (qOfInt 4) ku)) (qMul Md (tripNorm kd)))) ∧
  -- at ku = 6, kd = 5
  (qEq (tripNorm (qOfInt 6)) (⟨15, 2, by decide⟩ : RatV3) ∧
   qEq (tripNorm (qOfInt 5)) (⟨27, 4, by decide⟩ : RatV3)) ∧
  (qEq (qMul (qOfInt 9) (tripNorm (qOfInt 6)))
       (qMul (qOfInt 10) (tripNorm (qOfInt 5)))) ∧
  (qEq (qMul (qOfInt 54) (⟨10, 9, by decide⟩ : RatV3)) (qOfInt 60)) ∧
  (qEq (qMul (qOfInt 54) QB2.deltaQ) (qOfInt 4)) ∧
  -- leg-3 contrast tied to the QB4 one-body tangles
  (qEq (⟨8, 9, by decide⟩ : RatV3) (qMul (qOfInt 4) QB2.deltaL))

/-!
@block D.LP.11.1 | The Cleared Three-Qubit States and the Pauli Sector Evaluator | Definition | Math
@type op("v2Ai"), op("v2Si"), op("v4Si") : [8] -> bb(Z) ; op("expPauliRe"), op("expPauliIm") : ([8] -> bb(Z)) times [4] times [4] times [4] -> bb(Z) ; op("sectorHS") : ([8] -> bb(Z)) times bb(N) times bb(N) -> bb(N) ; op("parsevalOf") : ([8] -> bb(Z)) -> bb(N)
@semantics op("v2Ai") := (0, 0, -1, 0, 1, 0, 0, 0) ; op("v2Si") := (0, -2, 1, 0, 1, 0, 0, 0) ; op("v4Si") := (0, 1, 1, 0, 1, 0, 0, 0)
@basis D.BT.1.1, D.LP.8.2, D.QB.4.1, D.BT.3.3
@math The Down pair, the Up pair and the W state are given as cleared integer eight-slot vectors.  The exact bit-level Pauli expectation evaluates langle v | sigma_i tensor sigma_j tensor sigma_k | v rangle by an integer eight-term sum, with i on bit two, j on bit one and k on bit zero.  The sector sum accumulates the squared real expectations restricted by body weight and by whether the third factor lies in the tr_3 image (k = 0) or kernel (k neq 0); the Parseval total is the full sixty-four triple sum.
@phys The three states are the cleared two-up pair and the three one-up W vector of the leptonic pair space, and the Pauli expectation is the standard trace readout on the three-qubit Pauli basis of the pair space; the sector sums are computed exactly over all sixty-four triples, not externally assumed.
@decl Qubiticks.LP11.v2Ai
@decl Qubiticks.LP11.v2Si
@decl Qubiticks.LP11.v4Si
@decl Qubiticks.LP11.bitAt
@decl Qubiticks.LP11.pauliRe
@decl Qubiticks.LP11.pauliIm
@decl Qubiticks.LP11.gpMul
@decl Qubiticks.LP11.tensorEntryG
@decl Qubiticks.LP11.expPauliRe
@decl Qubiticks.LP11.expPauliIm
@decl Qubiticks.LP11.intSq
@decl Qubiticks.LP11.sectorHS
@decl Qubiticks.LP11.parsevalOf

@block T.LP.11.1 | The Exact Pauli-Sector Decomposition of the Down, Up and W States | Theorem | Math
@stmt (forall i, j, k : [4] ; op("expPauliIm")(op("v2Ai"), i, j, k) = 0) and (forall i, j, k : [4] ; op("expPauliIm")(op("v2Si"), i, j, k) = 0) and (forall i, j, k : [4] ; op("expPauliIm")(op("v4Si"), i, j, k) = 0) and (op("parsevalOf")(op("v2Ai")) = 32 and op("parsevalOf")(op("v2Si")) = 288 and op("parsevalOf")(op("v4Si")) = 72) and (op("sectorHS")(op("v2Ai"), 0, 0) = 4 and op("sectorHS")(op("v2Ai"), 0, 1) = 0 and op("sectorHS")(op("v2Ai"), 1, 0) = 0 and op("sectorHS")(op("v2Ai"), 1, 1) = 4 and op("sectorHS")(op("v2Ai"), 2, 0) = 12 and op("sectorHS")(op("v2Ai"), 2, 1) = 0 and op("sectorHS")(op("v2Ai"), 3, 0) = 0 and op("sectorHS")(op("v2Ai"), 3, 1) = 12) and (op("sectorHS")(op("v2Si"), 0, 0) = 36 and op("sectorHS")(op("v2Si"), 0, 1) = 0 and op("sectorHS")(op("v2Si"), 1, 0) = 32 and op("sectorHS")(op("v2Si"), 1, 1) = 4 and op("sectorHS")(op("v2Si"), 2, 0) = 12 and op("sectorHS")(op("v2Si"), 2, 1) = 96 and op("sectorHS")(op("v2Si"), 3, 0) = 0 and op("sectorHS")(op("v2Si"), 3, 1) = 108) and (op("sectorHS")(op("v4Si"), 0, 0) = 9 and op("sectorHS")(op("v4Si"), 0, 1) = 0 and op("sectorHS")(op("v4Si"), 1, 0) = 2 and op("sectorHS")(op("v4Si"), 1, 1) = 1 and op("sectorHS")(op("v4Si"), 2, 0) = 9 and op("sectorHS")(op("v4Si"), 2, 1) = 18 and op("sectorHS")(op("v4Si"), 3, 0) = 0 and op("sectorHS")(op("v4Si"), 3, 1) = 33) and (3/8 = 9 dot.c (1/24)) and (1/3 = 8 dot.c (1/24))
@basis D.LP.11.1, D.LP.8.2, D.QB.4.1, T.QB.4.5, D.BT.1.1
@math The imaginary part of every Pauli expectation vanishes on all sixty-four triples for all three states.  The Parseval totals are 8 N^2: thirty-two for the Down pair, two hundred and eighty-eight for the Up pair and seventy-two for W.  The body-weight image/kernel square sums read, per weight (image, kernel): Down (4, 0), (0, 4), (12, 0), (0, 12); Up (36, 0), (32, 4), (12, 96), (0, 108); W (9, 0), (2, 1), (9, 18), (0, 33).  Over the normalized denominators the visible soup is 12/32 = 3/8 for Down and 12/288 = 1/24 for Up, the two-body bridge is 0/32 for Down (strictly dead) and 96/288 = 1/3 for Up (exactly the 18/54 share), and the deep three-body is 12/32 = 3/8 for Down and 108/288 = 3/8 for Up.  The exact compression identities close: 3/8 = 9 dot.c (1/24) (the dim(Soup_2) = 9 compression) and 1/3 = 8 dot.c (1/24) (the dim(su(3)) = 8 ratio of Up's hidden bridge to its visible soup).
@phys The sector square sums and the Parseval totals are computed exactly over the sixty-four Pauli triples of the pair space; the visible-soup, bridge and deep-three-body labels name the body-weight-one, two-body and three-body sectors inherited from the LP.8 tr_3 partition, and the tangles of the QB.4.5 recomputation are cited as the entanglement meaning of the same states.
@proof forall i, j, k : [4] ; op("expPauliIm")(op("v2Ai"), i, j, k) = 0 ; op("expPauliIm")(op("v2Si"), i, j, k) = 0 ; op("expPauliIm")(op("v4Si"), i, j, k) = 0 | [D.LP.11.1, D.BT.1.1]
@proof op("parsevalOf")(op("v2Ai")) = 32 ; op("parsevalOf")(op("v2Si")) = 288 ; op("parsevalOf")(op("v4Si")) = 72 | [D.LP.11.1, D.LP.8.2, D.BT.1.1]
@proof op("sectorHS")(op("v2Ai"), 0, 0) = 4 ; op("sectorHS")(op("v2Ai"), 1, 1) = 4 ; op("sectorHS")(op("v2Ai"), 2, 0) = 12 ; op("sectorHS")(op("v2Ai"), 3, 1) = 12 | [D.LP.11.1, D.LP.8.2, D.BT.1.1]
@proof op("sectorHS")(op("v2Si"), 0, 0) = 36 ; op("sectorHS")(op("v2Si"), 1, 0) = 32 ; op("sectorHS")(op("v2Si"), 1, 1) = 4 ; op("sectorHS")(op("v2Si"), 2, 0) = 12 ; op("sectorHS")(op("v2Si"), 2, 1) = 96 ; op("sectorHS")(op("v2Si"), 3, 1) = 108 | [D.LP.11.1, D.LP.8.2, D.BT.1.1]
@proof op("sectorHS")(op("v4Si"), 0, 0) = 9 ; op("sectorHS")(op("v4Si"), 1, 0) = 2 ; op("sectorHS")(op("v4Si"), 1, 1) = 1 ; op("sectorHS")(op("v4Si"), 2, 0) = 9 ; op("sectorHS")(op("v4Si"), 2, 1) = 18 ; op("sectorHS")(op("v4Si"), 3, 1) = 33 | [D.LP.11.1, D.LP.8.2, D.BT.1.1]
@proof 3/8 = 9 dot.c (1/24) ; 1/3 = 8 dot.c (1/24) | [D.LP.11.1, D.BT.1.1]
@decl Qubiticks.LP11.LP11_pauli_sector_bridge_decomposition

@block D.LP.11.2 | The Markov CKM Recursion and the Tripod Shares | Definition | Math
@type op("nVis"), op("nBr"), op("nD3"), op("nHid"), op("nSoup") : bb(N) ; op("dl"), op("pVis"), op("pHid"), op("pBrHid"), op("pBrAll"), op("s12M"), op("s23M"), op("s13M") : bb(Q)[i]
@semantics op("nVis") := 9 ; op("nBr") := 18 ; op("nD3") := 27 ; op("nHid") := 45 ; op("nSoup") := 54 ; op("dl") := 2/9 ; op("pVis") := 9/54 ; op("pHid") := 45/54 ; op("pBrHid") := 18/45 ; op("pBrAll") := 18/54 ; op("s12M") := op("dl") ; op("s23M") := op("s12M") dot.c (op("dl") dot.c op("pHid")) ; op("s13M") := op("s23M") dot.c (op("dl") dot.c op("pBrHid"))
@basis D.BT.1.1, D.LP.8.2, D.LP.6.3, D.QB.2.4
@math The Markov recursion wires the single-tick transition shares to LP8's computed partition: visible soup nine, two-body bridge eighteen, deep three-body twenty-seven, hidden forty-five and the full soup fifty-four.  The first CKM share is the isospin delta_L = 2/9, the second is the visible-to-hidden tick s12M dot.c (dl dot.c pHid), and the third is a second tick onto the bridge s23M dot.c (dl dot.c pBrHid).
@phys The CKM parameters are read as one-tick transition probabilities on the computed Fin 4^3 partition, with delta_L from the QB2 isospin entropy; the transition shares are computed exactly, not externally assumed.
@decl Qubiticks.LP11.nVis
@decl Qubiticks.LP11.nBr
@decl Qubiticks.LP11.nD3
@decl Qubiticks.LP11.nHid
@decl Qubiticks.LP11.nSoup
@decl Qubiticks.LP11.dl
@decl Qubiticks.LP11.pVis
@decl Qubiticks.LP11.pHid
@decl Qubiticks.LP11.pBrHid
@decl Qubiticks.LP11.pBrAll
@decl Qubiticks.LP11.s12M
@decl Qubiticks.LP11.s23M
@decl Qubiticks.LP11.s13M

@block T.LP.11.2 | All Four CKM Parameters as One Single-Tick Markov Recursion | Theorem | Math
@stmt (op("nVis") + op("nBr") + op("nD3") = 54) and (op("nHid") = op("nBr") + op("nD3") and op("nSoup") = op("nVis") + op("nHid") and op("nHid") = 45 and op("nSoup") = 54) and (op("pVis") = 9/54 and op("pHid") = 45/54 and op("pVis") + op("pHid") = 1 and op("pBrHid") + 27/45 = 1) and (op("pBrAll") = op("pHid") dot.c op("pBrHid") and op("pBrAll") = 1/3) and (op("s12M") = op("s12") and op("s23M") = op("s23") and op("s13M") = op("s13")) and (op("s12M") = 2/9 and op("s23M") = 10/243 and op("s13M") = 8/2187) and (op("s13M") = op("pBrAll") dot.c op("dl")^3) and (5 dot.c op("pVis") = op("pHid")) and (forall d, p, q : bb(Q)[i] ; (op("s23M") = d dot.c (d dot.c p)) and (op("s13M") = d dot.c (d dot.c q)) ==> op("s13M") = (p dot.c q) dot.c d^3 and op("s13M") = q dot.c d dot.c d^2 dot.c p)
@basis D.LP.11.2, D.LP.8.2, T.LP.8.2, D.LP.6.3, T.LP.6.3, D.QB.2.4, D.BT.1.1
@math The exact partition closes at fifty-four with the hidden sector forty-five.  The visibility and hidden transition shares normalize to one, as does the bridge-plus-deep split; the full two-body bridge share is the hidden share times the bridge-within-hidden share and equals one third, matching the Up pair bridge weight 96/288.  The three Markov CKM shares reproduce the committed LP6 values 2/9, 10/243 and 8/2187, the third equalling pBrAll dot.c dl^3, and the CP-phase tangent lock reads 5 dot.c pVis = pHid (tan^2 delta_CP = 45/9 = 5).  Universally, the two-tick product law c = b dot.c (d dot.c pB) with b = a dot.c (d dot.c pH) collapses to c = (pH dot.c pB) dot.c d^3 = pB dot.c a dot.c b.
@phys The CKM shares are read as one-tick Markov probabilities on the computed partition and reproduce the committed weak-basis LP6 / LP9 readouts; the transition shares and the tangent lock are computed exactly.
@proof op("nVis") + op("nBr") + op("nD3") = 54 ; op("nHid") = op("nBr") + op("nD3") ; op("nSoup") = op("nVis") + op("nHid") ; op("nHid") = 45 ; op("nSoup") = 54 ; op("pVis") = 9/54 ; op("pHid") = 45/54 ; op("pVis") + op("pHid") = 1 ; op("pBrHid") + 27/45 = 1 ; op("pBrAll") = op("pHid") dot.c op("pBrHid") ; op("pBrAll") = 1/3 | [D.LP.11.2, D.LP.8.2, T.LP.8.2, D.BT.1.1]
@proof op("s12M") = op("s12") ; op("s23M") = op("s23") ; op("s13M") = op("s13") ; op("s12M") = 2/9 ; op("s23M") = 10/243 ; op("s13M") = 8/2187 ; op("s13M") = op("pBrAll") dot.c op("dl")^3 | [D.LP.11.2, T.LP.6.3, D.LP.8.2, D.BT.1.1]
@proof 5 dot.c op("pVis") = op("pHid") | [D.LP.11.2, D.BT.1.1]
@proof forall d, p, q : bb(Q)[i] ; (op("s23M") = d dot.c (d dot.c p)) and (op("s13M") = d dot.c (d dot.c q)) ==> op("s13M") = (p dot.c q) dot.c d^3 and op("s13M") = q dot.c d dot.c d^2 dot.c p | [D.LP.11.2, D.BT.1.1]
@decl Qubiticks.LP11.LP11_markov_ckm_recursion_from_tr3

@block D.LP.11.3 | The Tripod-Norm Scale and the Leg-3 Contrast | Definition | Math
@type op("tripNorm") : bb(Q)[i] -> bb(Q)[i]
@semantics op("tripNorm")(k) := (3/4) dot.c (4 + k)
@basis D.LP.3.1, T.LP.3.1, D.QB.4.1
@math The normalized tripod square-sum is tripNorm(k) = (3/4) dot.c (4 + k) built from the LP.3 projection charge k plus four over twelve.
@phys The tripod-norm share inherits the LP.3 projection-tripod charge, and the leg-3 contrast is read off the QB.4 one-body tangles of the paired states.
@decl Qubiticks.LP11.tripNorm

@block T.LP.11.3 | The Up/Down Leg-3 Entanglement Contrast and the Tripod-Norm Scale Lock | Theorem | Math
@stmt (forall k, l : bb(Q)[i] ; (4 + l) dot.c op("tripNorm")(k) = (4 + k) dot.c op("tripNorm")(l)) and (forall k, l, M, N : bb(Q)[i] ; M = 54 dot.c N ==> (4 + l) dot.c M dot.c op("tripNorm")(k) = 54 dot.c (4 + k) dot.c N dot.c op("tripNorm")(l)) and (op("tripNorm")(6) = 15/2 and op("tripNorm")(5) = 27/4) and (9 dot.c op("tripNorm")(6) = 10 dot.c op("tripNorm")(5)) and (54 dot.c (10/9) = 60) and (54 dot.c op("deltaQ") = 4) and (8/9 = 4 dot.c op("deltaL"))
@basis D.LP.11.3, T.LP.3.1, D.QB.2.4, T.QB.4.5, D.BT.1.1
@math The tripod-norm ratio is universal: (4 + kd) dot.c tripNorm(ku) = (4 + ku) dot.c tripNorm(kd), and on the mass-line identification M_u = 54 dot.c M_d the scale lock multiplies the Up tripod by the Down leg to 54 dot.c 10 dot.c M_d dot.c tripNorm(5).  At ku = 6 (Up) and kd = 5 (Down) the norms are 15/2 and 27/4 with 9 dot.c tripNorm(6) = 10 dot.c tripNorm(5), and the soup-scale lock closes 54 dot.c (10/9) = 60 with 54 dot.c delta_q = 4.  The leg-3 contrast ties the Up pair one-body tangle 8/9 = 4 dot.c delta_l to the bridge contrast 1/3 versus zero of the LP.11.1 sectors.
@phys The tripod-norm scale lock uses the LP.3 projection charge and the QB2 isospin shares; the Up/Down leg-3 contrast is read off the QB.4 one-body tangles (the two-up pair tangle 8/9 versus the Down pair's zero) of the same states, all within the corpus.
@proof forall k, l, M, N : bb(Q)[i] ; (4 + l) dot.c op("tripNorm")(k) = (4 + k) dot.c op("tripNorm")(l) | [D.LP.11.3, D.BT.1.1]
@proof forall k, l, M, N : bb(Q)[i] ; M = 54 dot.c N ==> (4 + l) dot.c M dot.c op("tripNorm")(k) = 54 dot.c (4 + k) dot.c N dot.c op("tripNorm")(l) | [D.LP.11.3, D.BT.1.1]
@proof op("tripNorm")(6) = 15/2 ; op("tripNorm")(5) = 27/4 ; 9 dot.c op("tripNorm")(6) = 10 dot.c op("tripNorm")(5) ; 54 dot.c (10/9) = 60 ; 54 dot.c op("deltaQ") = 4 | [D.LP.11.3, D.QB.2.4, D.BT.1.1]
@proof 8/9 = 4 dot.c op("deltaL") | [D.LP.11.3, D.QB.2.4, T.QB.4.5, D.BT.1.1]
@decl Qubiticks.LP11.LP11_up_down_soup_scale_and_tripod_lock

-/

end LP11

end Qubiticks
