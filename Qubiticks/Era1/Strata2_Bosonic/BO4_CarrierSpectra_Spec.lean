import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO2_Carrier_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.4 — CARRIER SPECTRA SPEC.

This module records exact finite invariants of the 26-dimensional carrier:

* the twist-sign diagonal and its physical theta-star deformation;
* the minimal-completion block spectrum with its exact trace, trace-square and
  determinant;
* the abstract finite Schur mediation inside the 16-dimensional core;
* the missing electroweak Gram rank and nullity certificate.

No square root is used: the square-root spectral blocks of the minimal
completion are represented by exact rational two-by-two matrices whose
characteristic polynomials have the required roots.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO4

open Qubiticks.BO0
open Qubiticks.QB0

/-! ## Exact rational constants of the spectral blocks -/

/-- Three tenths of the share line. -/
def qThreeTenths : RatV3 := ⟨3, 10, by decide⟩

/-- One tenth of the share line. -/
def qOneTenth : RatV3 := ⟨1, 10, by decide⟩

/-- Five halves of the share line. -/
def qFiveHalves : RatV3 := ⟨5, 2, by decide⟩

/-- One hundred nine fiftieths of the share line. -/
def q109_50 : RatV3 := ⟨109, 50, by decide⟩

/-- One hundred one fiftieths of the share line. -/
def q101_50 : RatV3 := ⟨101, 50, by decide⟩

/-- Minus one hundred nine hundredths of the share line. -/
def qNeg109_100 : RatV3 := ⟨-109, 100, by decide⟩

/-- Minus one hundred one hundredths of the share line. -/
def qNeg101_100 : RatV3 := ⟨-101, 100, by decide⟩

/-- Three hundred twenty-seven tenths of the share line. -/
def q327_10 : RatV3 := ⟨327, 10, by decide⟩

/-- Minus thirty-three thousand twenty-seven five-thousandths. -/
def qNeg33027_5000 : RatV3 := ⟨-33027, 5000, by decide⟩

/-- The off-diagonal magnitude of the electroweak block between slots two and
three. -/
def ewOffD (muSq g g' : RatV3) : RatV3 :=
  qMul qQuarter (qMul muSq (qMul g g'))

/-- The lower-right diagonal entry of the electroweak block. -/
def ewOffE (muSq _g g' : RatV3) : RatV3 :=
  qMul qQuarter (qMul muSq (qMul g' g'))

/-! ## D.IT.9.1 — the 26D twist-sign diagonal and the physical deformation -/

/-- The three kinds of diagonal slot: plus one, minus one, or the ambient pole. -/
inductive DiagKind
  | plus
  | minus
  | pole
  deriving DecidableEq

/-- The value of a diagonal slot. -/
def diagValue (thetaStar : RatV3) : DiagKind -> RatV3
  | .plus => qOne
  | .minus => qNeg qOne
  | .pole => thetaStar

/-- The 26 carrier positions read through the nine interfaces of BO.2 in the
canonical interface order: J+ has three positions, J- three, G five, W three,
H one, D+ one, EM one, S eight and D- one. -/
def ifaceAt (i : Fin 26) : BO2.Interface9 :=
  if i.val < 3 then .Jp
  else if i.val < 6 then .Jm
  else if i.val < 11 then .G
  else if i.val < 14 then .W
  else if i.val < 15 then .H
  else if i.val < 16 then .Dp
  else if i.val < 17 then .EM
  else if i.val < 25 then .S
  else .Dm

/-- The twist sign of an interface: plus on J+, G, H, D+, EM and S; minus on
J-, W and D-. -/
def ifaceKind : BO2.Interface9 -> DiagKind
  | .Jp => .plus
  | .Jm => .minus
  | .G => .plus
  | .W => .minus
  | .H => .plus
  | .Dp => .plus
  | .EM => .plus
  | .S => .plus
  | .Dm => .minus

/-- The slot kind of each of the 26 carrier positions. -/
def fSignKind (i : Fin 26) : DiagKind := ifaceKind (ifaceAt i)

/-- The 26-dimensional twist-sign diagonal: nineteen plus entries and seven
minus entries. -/
def fSign (i : Fin 26) : RatV3 := diagValue qOne (fSignKind i)

/-- The physical D.BO.6.1 slot kind: the D+ position, index fifteen, carries
the ambient pole thetaStar; the eighteen other positive positions and the
seven negative positions keep their twist signs. -/
def fPhysKind (i : Fin 26) : DiagKind :=
  if i.val = 15 then .pole else fSignKind i

/-- The physical D.BO.6.1 symbolic diagonal: eighteen plus entries, seven minus
entries and one thetaStar entry. -/
def fPhys (thetaStar : RatV3) (i : Fin 26) : RatV3 :=
  diagValue thetaStar (fPhysKind i)

/-- The first fifteen carrier positions. -/
def pre15 : List (Fin 26) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- The last ten carrier positions, after the theta slot at index fifteen. -/
def post10 : List (Fin 26) :=
  [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

/-- All 26 carrier positions in order, split at the theta slot. -/
def all26 : List (Fin 26) := pre15 ++ ((15 : Fin 26) :: post10)

/-- The finite sum of a 26-vector of shares. -/
def qsum26 (f : Fin 26 -> RatV3) : RatV3 := qsumL (all26.map f)

/-- The trace of a diagonal 26-vector. -/
def trace26 (f : Fin 26 -> RatV3) : RatV3 := qsum26 f

/-- The sum of squares of a diagonal 26-vector. -/
def sqSum26 (f : Fin 26 -> RatV3) : RatV3 :=
  qsum26 (fun i => qMul (f i) (f i))

/-- The number of slots of a given diagonal kind. -/
def countKind26 (k : Fin 26 -> DiagKind) (target : DiagKind) : Nat :=
  BO2.natSum (all26.map (fun i => if k i = target then 1 else 0))

/-- The number of +1 values among the 26 entries. -/
def countPos26 (f : Fin 26 -> RatV3) : Nat :=
  BO2.natSum (all26.map (fun i => if qEqB (f i) qOne then 1 else 0))

/-- The number of -1 values among the 26 entries. -/
def countNeg26 (f : Fin 26 -> RatV3) : Nat :=
  BO2.natSum (all26.map (fun i => if qEqB (f i) (qNeg qOne) then 1 else 0))

/-- The twist-sign diagonal has 19 plus entries and 7 minus entries, trace 12
and sum of squares 26; the recorded value 82 is not the exact sum of squares. -/
def fSign_stmt : Prop :=
  countPos26 fSign = 19 ∧
  countNeg26 fSign = 7 ∧
  countKind26 fSignKind .plus = 19 ∧
  countKind26 fSignKind .minus = 7 ∧
  qEq (trace26 fSign) (qOfInt 12) ∧
  qEq (sqSum26 fSign) (qOfInt 26) ∧
  ¬ qEq (sqSum26 fSign) (qOfInt 82)

/-- The physical diagonal has 18 plus entries, 7 minus entries and one theta
entry, with trace 11 + thetaStar and sum of squares 25 + thetaStar squared. -/
def fPhys_stmt : Prop :=
  countKind26 fPhysKind .plus = 18 ∧
  countKind26 fPhysKind .minus = 7 ∧
  countKind26 fPhysKind .pole = 1 ∧
  (∀ thetaStar : RatV3,
    qEq (trace26 (fPhys thetaStar)) (qAdd (qOfInt 11) thetaStar)) ∧
  (∀ thetaStar : RatV3,
    qEq (sqSum26 (fPhys thetaStar))
      (qAdd (qOfInt 25) (qMul thetaStar thetaStar)))

/-! ## T.IT.9.2 — the minimal-completion block spectrum -/

/-- The four two-dimensional spectral block types of the minimal completion. -/
inductive TwoBlock
  | sqrt2
  | half
  | s109
  | s101
  deriving DecidableEq

/-- The exact rational matrix of each two-dimensional block. -/
def blockMat (b : TwoBlock) (i j : Fin 2) : RatV3 :=
  match b with
  | .sqrt2 =>
      if i = 0 ∧ j = 1 then qTwo
      else if i = 1 ∧ j = 0 then qOne
      else qZero
  | .half =>
      if i = j then qOne else qHalf
  | .s109 =>
      if i = 0 ∧ j = 0 then qNeg qOne
      else if i = 1 ∧ j = 1 then qOne
      else qThreeTenths
  | .s101 =>
      if i = 0 ∧ j = 0 then qOne
      else if i = 1 ∧ j = 1 then qNeg qOne
      else qOneTenth

/-- The dimension of a spectral block. -/
def blockDim (b : TwoBlock) : Nat :=
  match b with
  | _ => 2

/-- The trace of a spectral block. -/
def blockTrace (b : TwoBlock) : RatV3 :=
  qAdd (blockMat b 0 0) (blockMat b 1 1)

/-- The trace of the square of a spectral block. -/
def blockTrSq (b : TwoBlock) : RatV3 :=
  qAdd (qMul (blockMat b 0 0) (blockMat b 0 0))
    (qAdd (qMul (blockMat b 0 1) (blockMat b 1 0))
      (qAdd (qMul (blockMat b 1 0) (blockMat b 0 1))
        (qMul (blockMat b 1 1) (blockMat b 1 1))))

/-- The determinant of a spectral block. -/
def blockDet (b : TwoBlock) : RatV3 :=
  qSub (qMul (blockMat b 0 0) (blockMat b 1 1))
    (qMul (blockMat b 0 1) (blockMat b 1 0))

/-- The six two-dimensional blocks: three copies of the sqrt2 block, then the
half block, the sqrt109 block and the sqrt101 block. -/
def spec2Blocks : List TwoBlock :=
  [.sqrt2, .sqrt2, .sqrt2, .half, .s109, .s101]

/-- The twelve unit singleton modes of the minimal completion. -/
def specPlusOnes : List RatV3 := List.replicate 12 qOne

/-- The two minus unit singleton modes of the minimal completion. -/
def specMinusOnes : List RatV3 := List.replicate 2 (qNeg qOne)

/-- The fourteen singleton entries of the minimal completion. -/
def specSingletonList : List RatV3 := specPlusOnes ++ specMinusOnes

/-- Sum of a list of natural numbers. -/
def listSumNat (L : List Nat) : Nat :=
  L.foldr (fun n acc => n + acc) 0

/-- Sum of the dimensions of a list of spectral blocks. -/
def blockDimSum (L : List TwoBlock) : Nat :=
  listSumNat (L.map blockDim)

/-- Sum of a list of shares. -/
def listSumRat (L : List RatV3) : RatV3 :=
  L.foldr (fun x acc => qAdd x acc) qZero

/-- Sum of the squares of a list of shares. -/
def listSqSumRat (L : List RatV3) : RatV3 :=
  L.foldr (fun x acc => qAdd (qMul x x) acc) qZero

/-- Product of a list of shares. -/
def listProdRat (L : List RatV3) : RatV3 :=
  L.foldr (fun x acc => qMul x acc) qOne

/-- Sum of the traces of a list of spectral blocks. -/
def blockTraceSum (L : List TwoBlock) : RatV3 :=
  L.foldr (fun b acc => qAdd (blockTrace b) acc) qZero

/-- Sum of the trace-squares of a list of spectral blocks. -/
def blockTrSqSum (L : List TwoBlock) : RatV3 :=
  L.foldr (fun b acc => qAdd (blockTrSq b) acc) qZero

/-- Product of the determinants of a list of spectral blocks. -/
def blockDetProd (L : List TwoBlock) : RatV3 :=
  L.foldr (fun b acc => qMul (blockDet b) acc) qOne

/-- The number of modes of the minimal completion. -/
def spec26Count : Nat :=
  blockDimSum spec2Blocks + specSingletonList.length

/-- The trace of the block direct sum. -/
def spec26Trace : RatV3 :=
  qAdd (blockTraceSum spec2Blocks) (listSumRat specSingletonList)

/-- The trace of the square of the block direct sum. -/
def spec26TrSq : RatV3 :=
  qAdd (blockTrSqSum spec2Blocks) (listSqSumRat specSingletonList)

/-- The determinant of the block direct sum, defined as the product of the
block determinants and the singleton determinants. -/
def spec26Det : RatV3 :=
  qMul (blockDetProd spec2Blocks) (listProdRat specSingletonList)

/-- The block invariants of the minimal completion. -/
def spec26_blocks_stmt : Prop :=
  (∀ b : TwoBlock, blockDim b = 2) ∧
  qEq (blockTrace .sqrt2) qZero ∧
  qEq (blockTrace .half) qTwo ∧
  qEq (blockTrace .s109) qZero ∧
  qEq (blockTrace .s101) qZero ∧
  qEq (blockTrSq .sqrt2) (qOfInt 4) ∧
  qEq (blockTrSq .half) qFiveHalves ∧
  qEq (blockTrSq .s109) q109_50 ∧
  qEq (blockTrSq .s101) q101_50 ∧
  qEq (blockDet .sqrt2) (qNeg qTwo) ∧
  qEq (blockDet .half) QB2.qThreeQuarters ∧
  qEq (blockDet .s109) qNeg109_100 ∧
  qEq (blockDet .s101) qNeg101_100

/-- Total invariants of the minimal completion: count 26, trace 12, trace of
the square 327/10 and determinant -33027/5000. -/
def spec26_totals_stmt : Prop :=
  spec26Count = 26 ∧
  qEq spec26Trace (qOfInt 12) ∧
  qEq spec26TrSq q327_10 ∧
  qEq spec26Det qNeg33027_5000

/-! ### The concrete 26x26 Fin matrix of the minimal completion -/

/-- Place a two-by-two block at a fixed diagonal offset. -/
def place2 (offset : Nat) (B : Fin 2 -> Fin 2 -> RatV3) (i j : Fin 26) : RatV3 :=
  if i.val = offset ∧ j.val = offset then B 0 0
  else if i.val = offset ∧ j.val = offset + 1 then B 0 1
  else if i.val = offset + 1 ∧ j.val = offset then B 1 0
  else if i.val = offset + 1 ∧ j.val = offset + 1 then B 1 1
  else qZero

/-- The contributions of the six two-dimensional blocks at their offsets. -/
def spec2Contribution (i j : Fin 26) : RatV3 :=
  qAdd (place2 0 (blockMat .sqrt2) i j)
    (qAdd (place2 2 (blockMat .sqrt2) i j)
      (qAdd (place2 4 (blockMat .sqrt2) i j)
        (qAdd (place2 6 (blockMat .half) i j)
          (qAdd (place2 8 (blockMat .s109) i j)
            (place2 10 (blockMat .s101) i j)))))

/-- The singleton diagonal entries: twelve plus ones at offsets 12 through 23
and two minus ones at offsets 24 and 25. -/
def specDiagContribution (i j : Fin 26) : RatV3 :=
  if i.val = j.val then
    if 12 ≤ i.val ∧ i.val < 24 then qOne
    else if 24 ≤ i.val then qNeg qOne
    else qZero
  else qZero

/-- The concrete 26-by-26 rational matrix of the minimal completion. -/
def spec26 (i j : Fin 26) : RatV3 :=
  qAdd (spec2Contribution i j) (specDiagContribution i j)

/-- The trace of a 26-by-26 matrix. -/
def matTrace26 (M : Fin 26 -> Fin 26 -> RatV3) : RatV3 :=
  qsum26 (fun i => M i i)

/-- The trace of the square of a 26-by-26 matrix. -/
def matTrSq26 (M : Fin 26 -> Fin 26 -> RatV3) : RatV3 :=
  qsum26 (fun i => qsum26 (fun j => qMul (M i j) (M j i)))

/-- The concrete matrix has the same trace and trace-square as the block direct
sum. -/
def spec26_matrix_stmt : Prop :=
  qEq (matTrace26 spec26) (qOfInt 12) ∧
  qEq (matTrSq26 spec26) q327_10

/-! ## The abstract 16-dimensional Schur mediation -/

/-- The diagonal involution on the 16-dimensional core: ten plus entries at
indices 0 through 9 and six minus entries at indices 10 through 15. -/
def fCore (i : Fin 16) : RatV3 :=
  if i.val < 10 then qOne else qNeg qOne

/-- The ten positive core positions. -/
def posPos (k : Fin 10) : Fin 16 := ⟨k.val, by omega⟩

/-- The six negative core positions. -/
def negPos (j : Fin 6) : Fin 16 := ⟨j.val + 10, by omega⟩

/-- The positive core index list. -/
def posIdxList : List (Fin 16) := (List.finRange 10).map posPos

/-- The negative core index list. -/
def negIdxList : List (Fin 16) := (List.finRange 6).map negPos

/-- The full core index list. -/
def coreIdxList : List (Fin 16) := posIdxList ++ negIdxList

/-- The full 16-term core sum. -/
def coreSum (g : Fin 16 -> RatV3) : RatV3 := qsumL (coreIdxList.map g)

/-- The positive-core contribution. -/
def posSum (g : Fin 16 -> RatV3) : RatV3 := qsumL (posIdxList.map g)

/-- The negative-core contribution. -/
def negSum (g : Fin 16 -> RatV3) : RatV3 := qsumL (negIdxList.map g)

/-- The Schur mediation M a = sum_i V_S i a * fCore i * V_EM i. -/
def schurM (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3)
    (a : Fin 8) : RatV3 :=
  coreSum (fun i => qMul (qMul (V_S i a) (fCore i)) (V_EM i))

/-- The positive-core part of the Schur mediation. -/
def schurMPos (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3)
    (a : Fin 8) : RatV3 :=
  posSum (fun i => qMul (qMul (V_S i a) (fCore i)) (V_EM i))

/-- First-order K-compatibility: on the positive core, the equal-sign
core-external commutator block vanishes because the external EM and S signs are
plus one. -/
def FirstOrderKCompatible (V_EM : Fin 16 -> RatV3)
    (V_S : Fin 16 -> Fin 8 -> RatV3) : Prop :=
  ∀ i : Fin 16, qEq (fCore i) qOne →
    qEq (V_EM i) qZero ∧ ∀ a : Fin 8, qEq (V_S i a) qZero

/-- The fCore involution has ten plus and six minus entries and squares to one. -/
def fCore_stmt : Prop :=
  (∀ i : Fin 16, qEq (qMul (fCore i) (fCore i)) qOne) ∧
  (BO2.natSum ((List.finRange 16).map
      (fun i : Fin 16 => if qEqB (fCore i) qOne then 1 else 0)) = 10) ∧
  (BO2.natSum ((List.finRange 16).map
      (fun i : Fin 16 => if qEqB (fCore i) (qNeg qOne) then 1 else 0)) = 6)

/-- Under first-order K-compatibility the EM and S vectors vanish on the ten
positive core positions. -/
def kCompat_positive_vanish_stmt : Prop :=
  ∀ (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3),
    FirstOrderKCompatible V_EM V_S →
    ∀ k : Fin 10, qEq (V_EM (posPos k)) qZero ∧
      ∀ a : Fin 8, qEq (V_S (posPos k) a) qZero

/-- The positive-core contribution to the Schur mediation vanishes. -/
def schurM_pos_zero_stmt : Prop :=
  ∀ (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3),
    FirstOrderKCompatible V_EM V_S →
    ∀ a : Fin 8, qEq (schurMPos V_EM V_S a) qZero

/-- The Schur mediation factors strictly through the six-dimensional negative
subspace P_minus. -/
def schurM_neg_six_stmt : Prop :=
  ∀ (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3),
    FirstOrderKCompatible V_EM V_S →
    ∀ a : Fin 8,
      qEq (schurM V_EM V_S a)
        (qsumL ((List.finRange 6).map
          (fun j : Fin 6 =>
            qMul (qMul (V_S (negPos j) a) (qNeg qOne)) (V_EM (negPos j)))))

/-- The 8-by-1 Schur vector factors through a one-dimensional index. -/
def schurM_rank_one_stmt : Prop :=
  ∀ (V_EM : Fin 16 -> RatV3) (V_S : Fin 16 -> Fin 8 -> RatV3),
    ∃ (U : Fin 8 -> Fin 1 -> RatV3) (W : Fin 1 -> RatV3),
      ∀ a : Fin 8,
        qEq (schurM V_EM V_S a)
          (qsumL ((List.finRange 1).map
            (fun j : Fin 1 => qMul (U a j) (W j))))

/-! ## The electroweak Gram rank and nullity certificate -/

/-- The first three columns of a four-by-four matrix, embedded into the four
column indices. -/
def fin4OfFin3 (j : Fin 3) : Fin 4 := ⟨j.val, by omega⟩

/-- A linear combination of three shares. -/
def linComb3 (c v : Fin 3 -> RatV3) : RatV3 :=
  qAdd (qMul (c 0) (v 0)) (qAdd (qMul (c 1) (v 1)) (qMul (c 2) (v 2)))

/-- The kernel of the electroweak Gram matrix is exactly the photon line when
muSq and g are nonzero. -/
def ewGram_kernel_stmt : Prop :=
  ∀ (muSq g g' : RatV3), ¬ qEq muSq qZero → ¬ qEq g qZero →
    ∀ x : Fin 4 -> RatV3,
      (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) →
      ∃ t : RatV3, ∀ a : Fin 4, qEq (x a) (qMul t (photonVec g g' a))

/-- The kernel of the electroweak Gram matrix is exactly the photon line when
muSq and g are nonzero. -/
def ewGram_kernel_iff_stmt : Prop :=
  ∀ (muSq g g' : RatV3), ¬ qEq muSq qZero → ¬ qEq g qZero →
    ∀ x : Fin 4 -> RatV3,
      ((∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) ↔
        ∃ t : RatV3, ∀ a : Fin 4, qEq (x a) (qMul t (photonVec g g' a)))

/-- The first three columns of the electroweak Gram matrix are linearly
independent when muSq and g are nonzero. -/
def ewGram_independent_stmt : Prop :=
  ∀ (muSq g g' : RatV3), ¬ qEq muSq qZero → ¬ qEq g qZero →
    ∀ c : Fin 3 -> RatV3,
      (∀ i : Fin 4,
        qEq (linComb3 c (fun j => ewGram muSq g g' i (fin4OfFin3 j))) qZero) →
      qEq (c 0) qZero ∧ qEq (c 1) qZero ∧ qEq (c 2) qZero

/-- The fourth-column relation of the electroweak Gram matrix: g col3 + g'
col2 vanishes entrywise. -/
def ewGram_column_relation_stmt : Prop :=
  ∀ (muSq g g' : RatV3), ∀ i : Fin 4,
    qEq (qAdd (qMul g (ewGram muSq g g' i 3))
      (qMul g' (ewGram muSq g g' i 2))) qZero

/-- The exact rank-three / nullity-one certificate for the electroweak Gram
matrix when muSq and g are nonzero: the kernel is the photon line, the first
three columns are independent, and the fourth column obeys the exact relation
g col3 + g' col2 = 0. -/
def ewGram_rank_stmt : Prop :=
  ∀ (muSq g g' : RatV3), ¬ qEq muSq qZero → ¬ qEq g qZero →
    (∀ x : Fin 4 -> RatV3,
      (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') x a) qZero) ↔
        ∃ t : RatV3, ∀ a : Fin 4, qEq (x a) (qMul t (photonVec g g' a))) ∧
    (∀ c : Fin 3 -> RatV3,
      (∀ i : Fin 4,
        qEq (linComb3 c (fun j => ewGram muSq g g' i (fin4OfFin3 j))) qZero) →
      qEq (c 0) qZero ∧ qEq (c 1) qZero ∧ qEq (c 2) qZero) ∧
    (∀ i : Fin 4,
      qEq (qAdd (qMul g (ewGram muSq g g' i 3))
        (qMul g' (ewGram muSq g g' i 2))) qZero)


/-! ## D. the block cards -/

/-!
@block D.BO.4.1 | Twist-Sign Diagonal, the Physical Theta-Star Slot and the Electroweak Off-Diagonal Shares | Definition | Math
@type op("qThreeTenths"), op("qOneTenth"), op("qFiveHalves"), op("q109_50"), op("q101_50"), op("qNeg109_100"), op("qNeg101_100"), op("q327_10"), op("qNeg33027_5000") : bb(Q) ; op("ewOffD"), op("ewOffE") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("DiagKind") := { op("plus"), op("minus"), op("pole") } ; op("diagValue") : bb(Q) times op("DiagKind") -> bb(Q) ; op("ifaceAt") : [26] -> op("Interface9") ; op("ifaceKind") : op("Interface9") -> op("DiagKind") ; op("fSignKind") : [26] -> op("DiagKind") ; op("fSign") : [26] -> bb(Q) ; op("fPhysKind") : [26] -> op("DiagKind") ; op("fPhys") : bb(Q) times [26] -> bb(Q) ; op("pre15"), op("post10"), op("all26") : [[26]] ; op("qsum26") : ([26] -> bb(Q)) -> bb(Q) ; op("trace26"), op("sqSum26") : ([26] -> bb(Q)) -> bb(Q) ; op("countKind26") : ([26] -> op("DiagKind")) times op("DiagKind") -> NN ; op("countPos26"), op("countNeg26") : ([26] -> bb(Q)) -> NN
@semantics op("qThreeTenths") := 3/10 ; op("qOneTenth") := 1/10 ; op("qFiveHalves") := 5/2 ; op("q109_50") := 109/50 ; op("q101_50") := 101/50 ; op("qNeg109_100") := -109/100 ; op("qNeg101_100") := -101/100 ; op("q327_10") := 327/10 ; op("qNeg33027_5000") := -33027/5000 ; op("ewOffD")(mu, g, g') := (1/4) mu g g' ; op("ewOffE")(mu, g, g') := (1/4) mu g' g' ; op("diagValue")(theta, op("plus")) := 1 ; op("diagValue")(theta, op("minus")) := -1 ; op("diagValue")(theta, op("pole")) := theta ; op("ifaceAt")(i) := op("Jp") (i < 3) ; op("ifaceAt")(i) := op("Jm") (3 <= i and i < 6) ; op("ifaceAt")(i) := op("G") (6 <= i and i < 11) ; op("ifaceAt")(i) := op("W") (11 <= i and i < 14) ; op("ifaceAt")(i) := op("H") (i = 14) ; op("ifaceAt")(i) := op("Dp") (i = 15) ; op("ifaceAt")(i) := op("EM") (i = 16) ; op("ifaceAt")(i) := op("S") (17 <= i and i < 25) ; op("ifaceAt")(i) := op("Dm") (i = 25) ; op("ifaceKind")(op("Jp")) := op("plus") ; op("ifaceKind")(op("Jm")) := op("minus") ; op("ifaceKind")(op("G")) := op("plus") ; op("ifaceKind")(op("W")) := op("minus") ; op("ifaceKind")(op("H")) := op("plus") ; op("ifaceKind")(op("Dp")) := op("plus") ; op("ifaceKind")(op("EM")) := op("plus") ; op("ifaceKind")(op("S")) := op("plus") ; op("ifaceKind")(op("Dm")) := op("minus") ; op("fSignKind")(i) := op("ifaceKind")(op("ifaceAt")(i)) ; op("fSign")(i) := op("diagValue")(1, op("fSignKind")(i)) ; op("fPhysKind")(i) := op("pole") (i = 15) ; op("fPhysKind")(i) := op("fSignKind")(i) (else) ; op("fPhys")(theta, i) := op("diagValue")(theta, op("fPhysKind")(i)) ; op("pre15") := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ; op("post10") := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ; op("all26") := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ; op("qsum26")(f) := sum_(i = 0)^25 f(i) ; op("trace26")(f) := op("qsum26")(f) ; op("sqSum26")(f) := sum_(i = 0)^25 f(i)^2 ; op("countKind26")(k, T) := sum_(i = 0)^25 (k(i) = T) ; op("countPos26")(f) := sum_(i = 0)^25 (f(i) = 1) ; op("countNeg26")(f) := sum_(i = 0)^25 (f(i) = -1)
@basis D.BO.2.1, D.BO.0.4, D.BT.1.1
@math The nine rational spectral shares are three tenths, one tenth, five halves, one hundred nine fiftieths, one hundred one fiftieths, minus one hundred nine hundredths, minus one hundred one hundredths, three hundred twenty seven tenths and minus thirty three thousand twenty seven five thousandths. The two electroweak off-diagonal shares are a quarter of mu squared g g prime and a quarter of mu squared g prime squared. A diagonal slot is positive, negative or the ambient pole theta, and the 26 carrier positions are read through the nine BO.2 interfaces in their canonical order: J+, J-, G, W, H, D+, EM, S and D-. The twist-sign diagonal has plus on J+, G, H, D+, EM and S and minus on J-, W and D-; the physical diagonal replaces the D+ slot at index fifteen by theta. The three position lists are the fifteen positions before the theta slot, the ten after it, and all twenty six; the trace and square sum are the sums over all twenty six positions, and the counts total the slots of each sign or of a chosen diagonal kind.
@phys The 26-slot twist-sign diagonal with its nineteen plus and seven minus entries, the physical theta-star slot at the D+ position, the interface order J+, J-, G, W, H, D+, EM, S, D- and the electroweak off-diagonal shares are the carrier readout of the bosonic sector on the BO.2 interface list; all values are exact rational shares, not measurements.
@decl Qubiticks.BO4.qThreeTenths
@decl Qubiticks.BO4.qOneTenth
@decl Qubiticks.BO4.qFiveHalves
@decl Qubiticks.BO4.q109_50
@decl Qubiticks.BO4.q101_50
@decl Qubiticks.BO4.qNeg109_100
@decl Qubiticks.BO4.qNeg101_100
@decl Qubiticks.BO4.q327_10
@decl Qubiticks.BO4.qNeg33027_5000
@decl Qubiticks.BO4.ewOffD
@decl Qubiticks.BO4.ewOffE
@decl Qubiticks.BO4.DiagKind
@decl Qubiticks.BO4.diagValue
@decl Qubiticks.BO4.ifaceAt
@decl Qubiticks.BO4.ifaceKind
@decl Qubiticks.BO4.fSignKind
@decl Qubiticks.BO4.fSign
@decl Qubiticks.BO4.fPhysKind
@decl Qubiticks.BO4.fPhys
@decl Qubiticks.BO4.pre15
@decl Qubiticks.BO4.post10
@decl Qubiticks.BO4.all26
@decl Qubiticks.BO4.qsum26
@decl Qubiticks.BO4.trace26
@decl Qubiticks.BO4.sqSum26
@decl Qubiticks.BO4.countKind26
@decl Qubiticks.BO4.countPos26
@decl Qubiticks.BO4.countNeg26

@block D.BO.4.2 | Minimal-Completion Spectral Blocks, the Concrete 26 Matrix and Its Invariants | Definition | Math
@type op("TwoBlock") := { op("sqrt2"), op("half"), op("s109"), op("s101") } ; op("blockMat") : op("TwoBlock") times [2] times [2] -> bb(Q) ; op("blockDim") : op("TwoBlock") -> NN ; op("blockTrace"), op("blockTrSq"), op("blockDet") : op("TwoBlock") -> bb(Q) ; op("spec2Blocks") : [op("TwoBlock")] ; op("specPlusOnes"), op("specMinusOnes"), op("specSingletonList") : [bb(Q)] ; op("listSumNat") : [NN] -> NN ; op("blockDimSum") : [op("TwoBlock")] -> NN ; op("listSumRat"), op("listSqSumRat"), op("listProdRat") : [bb(Q)] -> bb(Q) ; op("blockTraceSum"), op("blockTrSqSum"), op("blockDetProd") : [op("TwoBlock")] -> bb(Q) ; op("spec26Count") : NN ; op("spec26Trace"), op("spec26TrSq"), op("spec26Det") : bb(Q) ; op("place2") : NN times ([2] times [2] -> bb(Q)) times [26] times [26] -> bb(Q) ; op("spec2Contribution"), op("specDiagContribution"), op("spec26") : [26] times [26] -> bb(Q) ; op("matTrace26"), op("matTrSq26") : ([26] times [26] -> bb(Q)) -> bb(Q)
@semantics op("blockMat")(op("sqrt2"))(0, 1) := 2 ; op("blockMat")(op("sqrt2"))(1, 0) := 1 ; op("blockMat")(op("sqrt2"))(i, j) := 0 (else) ; op("blockMat")(op("half"))(0, 0) := 1 ; op("blockMat")(op("half"))(1, 1) := 1 ; op("blockMat")(op("half"))(0, 1) := 1/2 ; op("blockMat")(op("half"))(1, 0) := 1/2 ; op("blockMat")(op("s109"))(0, 0) := -1 ; op("blockMat")(op("s109"))(1, 1) := 1 ; op("blockMat")(op("s109"))(0, 1) := 3/10 ; op("blockMat")(op("s109"))(1, 0) := 3/10 ; op("blockMat")(op("s101"))(0, 0) := 1 ; op("blockMat")(op("s101"))(1, 1) := -1 ; op("blockMat")(op("s101"))(0, 1) := 1/10 ; op("blockMat")(op("s101"))(1, 0) := 1/10 ; op("blockDim")(b) := 2 ; op("blockTrace")(b) := op("blockMat")(b)(0, 0) + op("blockMat")(b)(1, 1) ; op("blockTrSq")(b) := op("blockMat")(b)(0, 0)^2 + 2 op("blockMat")(b)(0, 1) op("blockMat")(b)(1, 0) + op("blockMat")(b)(1, 1)^2 ; op("blockDet")(b) := op("blockMat")(b)(0, 0) op("blockMat")(b)(1, 1) - op("blockMat")(b)(0, 1) op("blockMat")(b)(1, 0) ; op("spec2Blocks") := [op("sqrt2"), op("sqrt2"), op("sqrt2"), op("half"), op("s109"), op("s101")] ; op("specPlusOnes") := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ; op("specMinusOnes") := [-1, -1] ; op("specSingletonList") := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1] ; op("listSumNat")(L) := sum_(x in L) x ; op("blockDimSum")(L) := sum_(b in L) op("blockDim")(b) ; op("listSumRat")(L) := sum_(x in L) x ; op("listSqSumRat")(L) := sum_(x in L) x^2 ; op("listProdRat")(L) := Pi_(x in L) x ; op("blockTraceSum")(L) := sum_(b in L) op("blockTrace")(b) ; op("blockTrSqSum")(L) := sum_(b in L) op("blockTrSq")(b) ; op("blockDetProd")(L) := Pi_(b in L) op("blockDet")(b) ; op("spec26Count") := op("blockDimSum")(op("spec2Blocks")) + op("len")(op("specSingletonList")) ; op("spec26Trace") := op("blockTraceSum")(op("spec2Blocks")) + op("listSumRat")(op("specSingletonList")) ; op("spec26TrSq") := op("blockTrSqSum")(op("spec2Blocks")) + op("listSqSumRat")(op("specSingletonList")) ; op("spec26Det") := op("blockDetProd")(op("spec2Blocks")) op("listProdRat")(op("specSingletonList")) ; op("place2")(o, B, i, j) := B(0, 0) (i = o and j = o) ; op("place2")(o, B, i, j) := B(0, 1) (i = o and j = o + 1) ; op("place2")(o, B, i, j) := B(1, 0) (i = o + 1 and j = o) ; op("place2")(o, B, i, j) := B(1, 1) (i = o + 1 and j = o + 1) ; op("place2")(o, B, i, j) := 0 (else) ; op("spec2Contribution")(i, j) := op("place2")(0, op("blockMat")(op("sqrt2")), i, j) + op("place2")(2, op("blockMat")(op("sqrt2")), i, j) + op("place2")(4, op("blockMat")(op("sqrt2")), i, j) + op("place2")(6, op("blockMat")(op("half")), i, j) + op("place2")(8, op("blockMat")(op("s109")), i, j) + op("place2")(10, op("blockMat")(op("s101")), i, j) ; op("specDiagContribution")(i, j) := 1 (i = j and 12 <= i and i < 24) ; op("specDiagContribution")(i, j) := -1 (i = j and 24 <= i) ; op("specDiagContribution")(i, j) := 0 (else) ; op("spec26")(i, j) := op("spec2Contribution")(i, j) + op("specDiagContribution")(i, j) ; op("matTrace26")(M) := sum_(i = 0)^25 M(i, i) ; op("matTrSq26")(M) := sum_(i = 0)^25 sum_(j = 0)^25 M(i, j) M(j, i)
@basis D.BO.4.1, D.BT.1.1, D.BT.3.3
@math The four two-dimensional spectral blocks are the sqrt(2) block with entries 2 and 1 in the off-diagonal pair, the half block with diagonal 1 and off-diagonal 1/2, the sqrt(109) block with diagonal minus 1 and 1 and off-diagonal 3/10, and the sqrt(101) block with diagonal 1 and minus 1 and off-diagonal 1/10. The minimal completion is three sqrt(2) blocks, the half block, the sqrt(109) block and the sqrt(101) block, which is six blocks of dimension two, together with twelve plus-one singletons and two minus-one singletons: twenty-six modes in all. The trace, trace-square and determinant of each block are the usual two-by-two invariants, and the totals over the direct sum are blockDimSum = 12, twelve plus and two minus singletons, trace 12, trace-square 327/10 and determinant -33027/5000. The concrete 26-by-26 matrix places the six blocks at offsets 0, 2, 4, 6, 8 and 10 and the singleton diagonals at 12 to 23 (plus one) and 24, 25 (minus one); its trace and trace-square are read by the 26 sums.
@phys The minimal-completion spectrum (three sqrt(2) blocks, one half block, one sqrt(109) block and one sqrt(101) block) with its twelve plus-one and two minus-one singletons, and the concrete 26-by-26 carrier matrix with its trace 12 and trace-square 327/10, are the bosonic carrier-spectrum readouts; the block entries and the total invariant shares are exact rationals, not measurements.
@decl Qubiticks.BO4.TwoBlock
@decl Qubiticks.BO4.blockMat
@decl Qubiticks.BO4.blockDim
@decl Qubiticks.BO4.blockTrace
@decl Qubiticks.BO4.blockTrSq
@decl Qubiticks.BO4.blockDet
@decl Qubiticks.BO4.spec2Blocks
@decl Qubiticks.BO4.specPlusOnes
@decl Qubiticks.BO4.specMinusOnes
@decl Qubiticks.BO4.specSingletonList
@decl Qubiticks.BO4.listSumNat
@decl Qubiticks.BO4.blockDimSum
@decl Qubiticks.BO4.listSumRat
@decl Qubiticks.BO4.listSqSumRat
@decl Qubiticks.BO4.listProdRat
@decl Qubiticks.BO4.blockTraceSum
@decl Qubiticks.BO4.blockTrSqSum
@decl Qubiticks.BO4.blockDetProd
@decl Qubiticks.BO4.spec26Count
@decl Qubiticks.BO4.spec26Trace
@decl Qubiticks.BO4.spec26TrSq
@decl Qubiticks.BO4.spec26Det
@decl Qubiticks.BO4.place2
@decl Qubiticks.BO4.spec2Contribution
@decl Qubiticks.BO4.specDiagContribution
@decl Qubiticks.BO4.spec26
@decl Qubiticks.BO4.matTrace26
@decl Qubiticks.BO4.matTrSq26

@block D.BO.4.3 | The Sixteen-Core Involution, Schur Mediation and the Electroweak Independence Certificate | Definition | Math
@type op("fCore") : [16] -> bb(Q) ; op("posPos") : [10] -> [16] ; op("negPos") : [6] -> [16] ; op("posIdxList"), op("negIdxList"), op("coreIdxList") : [[16]] ; op("coreSum"), op("posSum"), op("negSum") : ([16] -> bb(Q)) -> bb(Q) ; op("schurM"), op("schurMPos") : ([16] -> bb(Q)) times ([16] -> [8] -> bb(Q)) times [8] -> bb(Q) ; op("FirstOrderKCompatible") : ([16] -> bb(Q)) times ([16] -> [8] -> bb(Q)) -> op("Prop") ; op("fin4OfFin3") : [3] -> [4] ; op("linComb3") : ([3] -> bb(Q)) times ([3] -> bb(Q)) -> bb(Q)
@semantics op("fCore")(i) := 1 (i < 10) ; op("fCore")(i) := -1 (else) ; op("posPos")(k) := k ; op("negPos")(j) := j + 10 ; op("posIdxList") := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ; op("negIdxList") := [10, 11, 12, 13, 14, 15] ; op("coreIdxList") := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ; op("coreSum")(g) := sum_(i in op("coreIdxList")) g(i) ; op("posSum")(g) := sum_(i in op("posIdxList")) g(i) ; op("negSum")(g) := sum_(i in op("negIdxList")) g(i) ; op("schurM")(V_0, V_S, a) := sum_(i in op("coreIdxList")) V_S(i, a) op("fCore")(i) V_0(i) ; op("schurMPos")(V_0, V_S, a) := sum_(i in op("posIdxList")) V_S(i, a) op("fCore")(i) V_0(i) ; op("FirstOrderKCompatible")(V_0, V_S) <=> forall i : [16] ; op("fCore")(i) = 1 ==> V_0(i) = 0 and forall a : [8] ; V_S(i, a) = 0 ; op("fin4OfFin3")(j) := j ; op("linComb3")(c, v) := c(0) v(0) + c(1) v(1) + c(2) v(2)
@basis D.BO.4.2, D.BO.4.1, D.BO.0.4, D.BT.1.1
@math The core involution fCore is plus one on the ten positions zero through nine and minus one on the six positions ten through fifteen. The three index lists are the ten positive positions, the six negative positions and their union. The Schur mediation of the EM vector V_0 and the strong vector V_S at slot a sums V_S i a times fCore i times V_0 i over the core; its positive part restricts to the ten positive positions. First-order K-compatibility says that the EM vector and all eight strong vectors vanish on the ten positive positions. The first-three-columns embedding and the three-term linear combination complete the electroweak rank certificate.
@phys The sixteen-dimensional core involution with its ten-plus and six-minus split, the Schur mediation between the EM and strong vectors, and the first-order K-compatibility that kills the positive core are the rank-reduction readouts of the bosonic electroweak/strong mixing; all data are exact rational shares and no measured value enters.
@decl Qubiticks.BO4.fCore
@decl Qubiticks.BO4.posPos
@decl Qubiticks.BO4.negPos
@decl Qubiticks.BO4.posIdxList
@decl Qubiticks.BO4.negIdxList
@decl Qubiticks.BO4.coreIdxList
@decl Qubiticks.BO4.coreSum
@decl Qubiticks.BO4.posSum
@decl Qubiticks.BO4.negSum
@decl Qubiticks.BO4.schurM
@decl Qubiticks.BO4.schurMPos
@decl Qubiticks.BO4.FirstOrderKCompatible
@decl Qubiticks.BO4.fin4OfFin3
@decl Qubiticks.BO4.linComb3

@block T.BO.4.1 | Twist-Sign and Physical Diagonals | Theorem | Math
@stmt op("countPos26")(op("fSign")) = 19 and op("countNeg26")(op("fSign")) = 7 and op("countKind26")(op("fSignKind"), op("plus")) = 19 and op("countKind26")(op("fSignKind"), op("minus")) = 7 and op("trace26")(op("fSign")) = 12 and op("sqSum26")(op("fSign")) = 26 and not (op("sqSum26")(op("fSign")) = 82) ; op("countKind26")(op("fPhysKind"), op("plus")) = 18 and op("countKind26")(op("fPhysKind"), op("minus")) = 7 and op("countKind26")(op("fPhysKind"), op("pole")) = 1 and (forall theta : bb(Q) ; op("trace26")(op("fPhys")(theta)) = 11 + theta) and (forall theta : bb(Q) ; op("sqSum26")(op("fPhys")(theta)) = 25 + theta^2)
@basis D.BO.4.1, D.BO.2.1, D.BT.1.1
@math The twist-sign diagonal has nineteen plus entries and seven minus entries, with trace twelve and sum of squares twenty six, and its sum of squares is not eighty two. The physical theta-star diagonal has eighteen plus entries, seven minus entries and one pole entry; its trace is eleven plus theta and its sum of squares is twenty five plus theta squared for every share theta.
@phys The nineteen-plus and seven-minus twist-sign diagonal, its trace twelve and square sum twenty six (and not the recorded eighty two), and the physical diagonal reading eighteen plus seven plus one theta-star with trace eleven plus theta and square sum twenty five plus theta squared, are the carrier-spectrum readouts of the 26-slot bosonic carrier; the values are exact rationals and no measured value enters.
@proof op("countPos26")(op("fSign")) = 19 and op("countNeg26")(op("fSign")) = 7 and op("trace26")(op("fSign")) = 12 and op("sqSum26")(op("fSign")) = 26 and not (op("sqSum26")(op("fSign")) = 82) | [D.BO.4.1]
@proof op("countKind26")(op("fSignKind"), op("plus")) = 19 and op("countKind26")(op("fSignKind"), op("minus")) = 7 | [D.BO.4.1, D.BO.2.1]
@proof op("countKind26")(op("fPhysKind"), op("plus")) = 18 and op("countKind26")(op("fPhysKind"), op("minus")) = 7 and op("countKind26")(op("fPhysKind"), op("pole")) = 1 | [D.BO.4.1]
@proof forall theta : bb(Q) ; op("trace26")(op("fPhys")(theta)) = 11 + theta and op("sqSum26")(op("fPhys")(theta)) = 25 + theta^2 | [D.BO.4.1, D.BT.1.1]
@decl Qubiticks.BO4.fSign_invariants
@decl Qubiticks.BO4.fPhys_invariants

@block T.BO.4.2 | Minimal-Completion Block Spectrum, Totals and Matrix Readouts | Theorem | Math
@stmt forall b : op("TwoBlock") ; op("blockDim")(b) = 2 ; op("blockTrace")(op("sqrt2")) = 0 and op("blockTrace")(op("half")) = 2 and op("blockTrace")(op("s109")) = 0 and op("blockTrace")(op("s101")) = 0 ; op("blockTrSq")(op("sqrt2")) = 4 and op("blockTrSq")(op("half")) = 5/2 and op("blockTrSq")(op("s109")) = 109/50 and op("blockTrSq")(op("s101")) = 101/50 ; op("blockDet")(op("sqrt2")) = -2 and op("blockDet")(op("half")) = 3/4 and op("blockDet")(op("s109")) = -109/100 and op("blockDet")(op("s101")) = -101/100 ; op("spec26Count") = 26 and op("spec26Trace") = 12 and op("spec26TrSq") = 327/10 and op("spec26Det") = -33027/5000 ; op("matTrace26")(op("spec26")) = 12 and op("matTrSq26")(op("spec26")) = 327/10
@basis D.BO.4.2, D.BO.4.1, D.BT.1.1
@math Every minimal-completion block has dimension two. Their traces are zero, two, zero and zero; their trace-squares are four, five halves, one hundred nine fiftieths and one hundred one fiftieths; their determinants are minus two, three quarters, minus one hundred nine hundredths and minus one hundred one hundredths. The total count is twenty six, the total trace is twelve, the total trace-square is three hundred twenty seven tenths and the total determinant is minus thirty three thousand twenty seven five thousandths. The concrete 26-by-26 matrix has the same trace twelve and trace-square three hundred twenty seven tenths.
@phys The minimal-completion six-block plus fourteen-singleton spectrum with its dimension, trace, trace-square and determinant totals, and the matching concrete 26-by-26 matrix readout, are the bosonic carrier-spectrum invariants; the block entries and totals are exact rationals and no measured value enters.
@proof forall b : op("TwoBlock") ; op("blockDim")(b) = 2 | [D.BO.4.2]
@proof op("blockTrace")(op("sqrt2")) = 0 and op("blockTrace")(op("half")) = 2 and op("blockTrace")(op("s109")) = 0 and op("blockTrace")(op("s101")) = 0 and op("blockTrSq")(op("sqrt2")) = 4 and op("blockTrSq")(op("half")) = 5/2 and op("blockTrSq")(op("s109")) = 109/50 and op("blockTrSq")(op("s101")) = 101/50 and op("blockDet")(op("sqrt2")) = -2 and op("blockDet")(op("half")) = 3/4 and op("blockDet")(op("s109")) = -109/100 and op("blockDet")(op("s101")) = -101/100 | [D.BO.4.2, D.BT.1.1]
@proof op("spec26Count") = 26 and op("spec26Trace") = 12 and op("spec26TrSq") = 327/10 and op("spec26Det") = -33027/5000 | [D.BO.4.2, D.BT.1.1]
@proof op("matTrace26")(op("spec26")) = 12 and op("matTrSq26")(op("spec26")) = 327/10 | [D.BO.4.2, D.BT.1.1]
@decl Qubiticks.BO4.spec26_blocks
@decl Qubiticks.BO4.spec26_totals
@decl Qubiticks.BO4.spec26_matrix

@block T.BO.4.3 | The Core Involution, Positive-Core Vanishing and Rank-One Schur Mediation | Theorem | Math
@stmt (forall i : [16] ; op("fCore")(i)^2 = 1) and sum_(i = 0)^15 (op("fCore")(i) = 1) = 10 and sum_(i = 0)^15 (op("fCore")(i) = -1) = 6 ; forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall k : [10] ; V_0(op("posPos")(k)) = 0 and forall a : [8] ; V_S(op("posPos")(k), a) = 0 ; forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall a : [8] ; op("schurMPos")(V_0, V_S, a) = 0 ; forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall a : [8] ; op("schurM")(V_0, V_S, a) = sum_(j = 0)^5 V_S(op("negPos")(j), a) (-1) V_0(op("negPos")(j)) ; forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; exists U : [8] -> [1] -> bb(Q), W : [1] -> bb(Q) ; forall a : [8] ; op("schurM")(V_0, V_S, a) = U(a, 0) W(0)
@basis D.BO.4.3, D.BO.4.2, D.BO.0.4, D.BT.1.1
@math The core involution squares to one, has ten plus entries and six minus entries. Under first-order K-compatibility the EM vector and the eight strong vectors vanish on the ten positive core positions. The positive-core part of the Schur mediation vanishes for every slot, the whole Schur mediation factors through the six negative positions with the involution value minus one, and the 8-by-1 Schur vector factors through a one-dimensional index: there are functions U of shape 8 by 1 and W of shape 1 with the Schur value equal to U(a, 0) W(0).
@phys The 16-core involution with its ten-plus and six-minus split, the vanishing of the EM and strong vectors on the positive core, and the rank-one factorization of the Schur mediation through the six-dimensional negative subspace are the rank-reduction readouts of the bosonic electroweak/strong mixing; the data are exact rational shares and no measured value enters.
@proof (forall i : [16] ; op("fCore")(i)^2 = 1) and sum_(i = 0)^15 (op("fCore")(i) = 1) = 10 and sum_(i = 0)^15 (op("fCore")(i) = -1) = 6 | [D.BO.4.3]
@proof forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall k : [10] ; V_0(op("posPos")(k)) = 0 and forall a : [8] ; V_S(op("posPos")(k), a) = 0 | [D.BO.4.3]
@proof forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall a : [8] ; op("schurMPos")(V_0, V_S, a) = 0 | [D.BO.4.3]
@proof forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; op("FirstOrderKCompatible")(V_0, V_S) ==> forall a : [8] ; op("schurM")(V_0, V_S, a) = sum_(j = 0)^5 V_S(op("negPos")(j), a) (-1) V_0(op("negPos")(j)) | [D.BO.4.3, D.BT.1.1]
@proof forall V_0 : [16] -> bb(Q), V_S : [16] -> [8] -> bb(Q) ; exists U : [8] -> [1] -> bb(Q), W : [1] -> bb(Q) ; forall a : [8] ; op("schurM")(V_0, V_S, a) = U(a, 0) W(0) | [D.BO.4.3, D.BO.0.4]
@decl Qubiticks.BO4.fCore_ten_six
@decl Qubiticks.BO4.kCompat_positive_vanish
@decl Qubiticks.BO4.schurM_pos_zero
@decl Qubiticks.BO4.schurM_neg_six
@decl Qubiticks.BO4.schurM_rank_one

@block T.BO.4.4 | The Electroweak Gram Rank-Three Nullity-One Certificate | Theorem | Math
@stmt forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall x : [4] -> bb(Q) ; (forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) ==> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a) ; forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall x : [4] -> bb(Q) ; ((forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) <=> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a)) ; forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall c : [3] -> bb(Q) ; (forall i : [4] ; sum_(j = 0)^2 c(j) op("ewGram")(mu, g, g')(i, j) = 0) ==> c(0) = 0 and c(1) = 0 and c(2) = 0 ; forall mu, g, g' : bb(Q), i : [4] ; g op("ewGram")(mu, g, g')(i, 3) + g' op("ewGram")(mu, g, g')(i, 2) = 0 ; forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> ((forall x : [4] -> bb(Q) ; ((forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) <=> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a))) and (forall c : [3] -> bb(Q) ; (forall i : [4] ; sum_(j = 0)^2 c(j) op("ewGram")(mu, g, g')(i, j) = 0) ==> c(0) = 0 and c(1) = 0 and c(2) = 0) and (forall i : [4] ; g op("ewGram")(mu, g, g')(i, 3) + g' op("ewGram")(mu, g, g')(i, 2) = 0))
@basis D.BO.4.3, D.BO.4.1, D.BO.0.4, D.BO.0.1, D.BT.1.1
@math For every nonzero mu and g the kernel of the electroweak Gram matrix is exactly the photon line: a four-vector is killed exactly when it is a scalar multiple of the photon direction. The first three columns of the Gram matrix are linearly independent under the same hypotheses, and the fourth column obeys the exact relation g times column three plus g prime times column two equals zero. The conjunction of kernel, independence and relation is the rank-three, nullity-one certificate.
@phys The electroweak Gram matrix of the doublet, its three independent columns, its photon-line kernel and the fourth-column relation g col3 plus g prime col2 equals zero are the rank-three nullity-one electroweak readout; the entries are exact rational shares and no measured value enters.
@proof forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall x : [4] -> bb(Q) ; (forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) ==> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a) | [D.BO.4.3, D.BO.0.4, D.BO.0.1]
@proof forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall x : [4] -> bb(Q) ; ((forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) <=> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a)) | [D.BO.4.3, D.BO.0.4, D.BO.0.1]
@proof forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> forall c : [3] -> bb(Q) ; (forall i : [4] ; sum_(j = 0)^2 c(j) op("ewGram")(mu, g, g')(i, j) = 0) ==> c(0) = 0 and c(1) = 0 and c(2) = 0 | [D.BO.4.3, D.BO.0.4, D.BT.1.1]
@proof forall mu, g, g' : bb(Q), i : [4] ; g op("ewGram")(mu, g, g')(i, 3) + g' op("ewGram")(mu, g, g')(i, 2) = 0 | [D.BO.4.3, D.BO.0.4, D.BT.1.1]
@proof forall mu, g, g' : bb(Q) ; mu != 0 and g != 0 ==> ((forall x : [4] -> bb(Q) ; ((forall a : [4] ; op("matVec4")(op("ewGram")(mu, g, g'), x)(a) = 0) <=> exists t : bb(Q) ; forall a : [4] ; x(a) = t op("photonVec")(g, g')(a))) and (forall c : [3] -> bb(Q) ; (forall i : [4] ; sum_(j = 0)^2 c(j) op("ewGram")(mu, g, g')(i, j) = 0) ==> c(0) = 0 and c(1) = 0 and c(2) = 0) and (forall i : [4] ; g op("ewGram")(mu, g, g')(i, 3) + g' op("ewGram")(mu, g, g')(i, 2) = 0)) | [D.BO.4.3, D.BO.0.4, D.BO.0.1, D.BT.1.1]
@decl Qubiticks.BO4.ewGram_kernel
@decl Qubiticks.BO4.ewGram_kernel_iff
@decl Qubiticks.BO4.ewGram_independent
@decl Qubiticks.BO4.ewGram_column_relation
@decl Qubiticks.BO4.ewGram_rank
-/

end BO4

end Qubiticks
