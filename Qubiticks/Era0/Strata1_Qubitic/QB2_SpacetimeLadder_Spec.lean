import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 - Strata 1 (Qubitic) - T.QB.2 - SPACETIME LADDER (SPEC).

Builds the eleven-node truncated spacetime ladder for the qubit v3 corpus.
Everything is over symbolic shares c s : RatV3 with the single hypothesis
h : qEq (qAdd (qMul c c) (qMul s s)) qOne, and no square root is ever taken.

This file declares definitions and statements only.  Every def ending in _stmt
is proved in the companion Proofs module (QB2_SpacetimeLadder_Proofs).

CORRECTIONS to the brief, recorded here because every statement is exact:
  (a) H2's null direction is s|0,2> - c|2,0> (the polar H2 = [[0,c,0],[c,0,s],
      [0,s,0]] kills that vector via cs - sc = 0).  The brief writes
      "c|0,2> - s|2,0>"; the c and s are swapped in D2 below.
  (b) With the coherent rung-3 states taken UN-normalised as |+3> = |B3end> - |B3int>
      and |-3> = |B3end> + |B3int>, the modulus-squared Rule-1 value is 16 c^2 s^2
      (the unit-normalised pair would carry an extra half and give the brief's
      8 c^2 s^2; exact qEq over RatV3 allows the un-normalised form).
-/

namespace Qubiticks
namespace QB2Ladder

open Qubiticks

-- ---------------------------------------------------------------------------
-- 1. the eleven-node ladder, the coordinate functions and the reversal
-- ---------------------------------------------------------------------------

/-- The row coordinate (the "a" of (a,b)) of each node; sat records (3,3). -/
def rowOf (i : Fin 11) : Nat :=
  if i.val = 0 then 0
  else if i.val = 1 then 0
  else if i.val = 2 then 1
  else if i.val = 3 then 0
  else if i.val = 4 then 1
  else if i.val = 5 then 2
  else if i.val = 6 then 0
  else if i.val = 7 then 1
  else if i.val = 8 then 2
  else if i.val = 9 then 3
  else 3

/-- The column coordinate (the "b" of (a,b)) of each node; sat records (3,3). -/
def colOf (i : Fin 11) : Nat :=
  if i.val = 0 then 0
  else if i.val = 1 then 1
  else if i.val = 2 then 0
  else if i.val = 3 then 2
  else if i.val = 4 then 1
  else if i.val = 5 then 0
  else if i.val = 6 then 3
  else if i.val = 7 then 2
  else if i.val = 8 then 1
  else if i.val = 9 then 0
  else 3

/-- The reverse-ladder involution: swaps (a,b) with (b,a), fixes sat. -/
def OmegaT (i : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨7, by decide⟩
  | 9 => ⟨6, by decide⟩
  | _ => ⟨10, by decide⟩

/-- The reversal is an involution. -/
def QB2L_OmegaT_invol_stmt : Prop := ∀ i : Fin 11, OmegaT (OmegaT i) = i

/-- The reversal is not the identity. -/
def QB2L_OmegaT_nontriv_stmt : Prop := OmegaT ≠ id

-- ---------------------------------------------------------------------------
-- vectors and the one-sided matrix action
-- ---------------------------------------------------------------------------

/-- The zero vector. -/
def vZero {n : Nat} : Fin n → GaussianRat := fun _ => gZero

/-- A vector equality. -/
def vEq {n : Nat} (v w : Fin n → GaussianRat) : Prop := ∀ i, gEq (v i) (w i)

/-- A single computational-basis ket. -/
def vKet {n : Nat} (a : Fin n) : Fin n → GaussianRat :=
  fun i => if i = a then gOne else gZero

/-- The action of a matrix on a vector. -/
def appM {n : Nat} (A : GMat n) (v : Fin n → GaussianRat) : Fin n → GaussianRat :=
  fun i => (List.finRange n).foldr (fun k acc => gAdd (gMul (A i k) (v k)) acc) gZero

/-- The eleven-term matrix-vector product with the sum written out explicitly.
`List.finRange` does not reduce in the kernel, so the dark-kernel statements use
this form; every entry of H and of the five kernel vectors is real, so the
`GaussianRat` and `RatV3` readings agree entrywise. -/
def appM11 (A : Fin 11 → Fin 11 → RatV3) (v : Fin 11 → RatV3) : Fin 11 → RatV3 :=
  fun i =>
    qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd
      (qMul (A i 0) (v 0)) (qMul (A i 1) (v 1)))
      (qMul (A i 2) (v 2))) (qMul (A i 3) (v 3)))
      (qMul (A i 4) (v 4))) (qMul (A i 5) (v 5)))
      (qMul (A i 6) (v 6))) (qMul (A i 7) (v 7)))
      (qMul (A i 8) (v 8))) (qMul (A i 9) (v 9)))
      (qMul (A i 10) (v 10))

/-- A `RatV3` vector is zero. -/
def vZeroR {n : Nat} : Fin n → RatV3 := fun _ => qZero

/-- `RatV3` vector equality. -/
def vEqR {n : Nat} (v w : Fin n → RatV3) : Prop := ∀ i, qEq (v i) (w i)

-- ---------------------------------------------------------------------------
-- 2. the intra-rung polar generator H
-- ---------------------------------------------------------------------------

/-- The eleven-node polar generator.  Real entries; block diagonal over the rungs. -/
def H (c s : RatV3) : GMat 11 := fun i j =>
  if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then gOne
  else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then gOfRat c
  else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then gOfRat s
  else if (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then gOfRat (qMul c c)
  else if (i.val = 6 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 6) then gOfRat (qMul c s)
  else if (i.val = 7 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 7) then gOfRat (qMul s c)
  else if (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) then gOfRat (qMul s s)
  else gZero

/-- The identity eleven-by-eleven matrix. -/
def I11 : GMat 11 := mOne 11

/-- H is Hermitian. -/
def QB2L_H_herm_stmt (c s : RatV3) : Prop := mHerm (H c s)

-- The dark kernel vectors of H.  See the note at the top of the module for the
-- D2 correction.

/-- The ground node e0 of rung 0. -/
def e0 : Fin 11 → GaussianRat := vKet ⟨0, by decide⟩

/-- The dark vector of rung 2: s|0,2> - c|2,0>. -/
def D2 (c s : RatV3) : Fin 11 → GaussianRat :=
  fun i => if i.val = 3 then gOfRat s
           else if i.val = 5 then gNeg (gOfRat c) else gZero

/-- The dark vector D3e of rung 3 at the end nodes: s|0,3> - c|3,0>. -/
def D3e (c s : RatV3) : Fin 11 → GaussianRat :=
  fun i => if i.val = 6 then gOfRat s
           else if i.val = 9 then gNeg (gOfRat c) else gZero

/-- The dark vector D3i of rung 3 at the interior nodes: s|1,2> - c|2,1>. -/
def D3i (c s : RatV3) : Fin 11 → GaussianRat :=
  fun i => if i.val = 7 then gOfRat s
           else if i.val = 8 then gNeg (gOfRat c) else gZero

/-- The saturation node esat. -/
def esat : Fin 11 → GaussianRat := vKet ⟨10, by decide⟩

/-- The eleven-node generator read on the rational share line.  Every entry of
`H` is real (no imaginary part), so this is the same matrix as `H`, written
with `RatV3` entries so that the entrywise share identities are computable. -/
def Hr (c s : RatV3) : Fin 11 → Fin 11 → RatV3 := fun i j =>
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then qOne
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then c
  else if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then s
  else if (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then qMul c c
  else if (i = 6 ∧ j = 8) ∨ (i = 8 ∧ j = 6) then qMul c s
  else if (i = 7 ∧ j = 9) ∨ (i = 9 ∧ j = 7) then qMul s c
  else if (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) then qMul s s
  else qZero

/-- The rational share-line form of the ground node `e0`. -/
def e0r : Fin 11 → RatV3 := fun i => if i = 0 then qOne else qZero
/-- The rational share-line form of `D2`. -/
def D2r (c s : RatV3) : Fin 11 → RatV3 :=
  fun i => if i = 3 then s else if i = 5 then qNeg c else qZero
/-- The rational share-line form of `D3e`. -/
def D3er (c s : RatV3) : Fin 11 → RatV3 :=
  fun i => if i = 6 then s else if i = 9 then qNeg c else qZero
/-- The rational share-line form of `D3i`. -/
def D3ir (c s : RatV3) : Fin 11 → RatV3 :=
  fun i => if i = 7 then s else if i = 8 then qNeg c else qZero
/-- The rational share-line form of the saturation node `esat`. -/
def esatr : Fin 11 → RatV3 := fun i => if i = 10 then qOne else qZero

/-- The dark-kernel dimension tuple (rungs 1,2,3 -> 0,1,2). -/
def darkDimRung1 : Nat := 0
def darkDimRung2 : Nat := 1
def darkDimRung3 : Nat := 2

-- ---------------------------------------------------------------------------
-- 2 (continued).  spin-1 Rodrigues closure
-- ---------------------------------------------------------------------------

/-- The spin-one rotation matrix.  i.X is the entrywise product mScale gI; the
kernel is fixed and the accessible part rotates with the (Ct, St) half-angle
data, Ct^2 + St^2 = 1. -/
def U (c s Ct St : RatV3) : GMat 11 :=
  mAdd (mSub I11 (mScale gI (mScale (gOfRat St) (H c s))))
       (mScale (gOfRat (qSub Ct qOne)) (mMul (H c s) (H c s)))


-- ---------------------------------------------------------------------------
-- 2b. the rung blocks of H at their natural sizes, with explicit finite sums
--     (List.finRange does not reduce in the kernel, so every block product is
--     written out as an explicit sum instead)
-- ---------------------------------------------------------------------------

/-- Product of two 2×2 share matrices. -/
def mul2 (A B : Fin 2 → Fin 2 → RatV3) : Fin 2 → Fin 2 → RatV3 :=
  fun i j => qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j))

/-- Product of two 3×3 share matrices. -/
def mul3 (A B : Fin 3 → Fin 3 → RatV3) : Fin 3 → Fin 3 → RatV3 :=
  fun i j => qAdd (qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j))) (qMul (A i 2) (B 2 j))

/-- Product of two 4×4 share matrices. -/
def mul4 (A B : Fin 4 → Fin 4 → RatV3) : Fin 4 → Fin 4 → RatV3 :=
  fun i j => qAdd (qAdd (qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j)))
                          (qMul (A i 2) (B 2 j))) (qMul (A i 3) (B 3 j))

/-- The rung-1 block: sigma 1 as a 2×2 share matrix. -/
def H1b (_c _s : RatV3) : Fin 2 → Fin 2 → RatV3 :=
  fun i j => if i = 0 ∧ j = 1 then qOne else if i = 1 ∧ j = 0 then qOne else qZero

/-- The rung-2 block: H2 = [[0,c,0],[c,0,s],[0,s,0]]. -/
def H2b (c s : RatV3) : Fin 3 → Fin 3 → RatV3 :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then s
    else qZero

/-- The rung-3 block: H3 = |e><i| + |i><e| with |e> = c|0>+s|3>, |i> = c|1>+s|2>. -/
def H3b (c s : RatV3) : Fin 4 → Fin 4 → RatV3 :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then qMul c c
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then qMul c s
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then qMul s c
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then qMul s s
    else qZero

-- ---------------------------------------------------------------------------
-- 2c. tripotency of the rung blocks (H^3 = H on each block)
-- ---------------------------------------------------------------------------

/-- Rung 1: sigma1^3 = sigma1 holds unconditionally (no c^2+s^2 needed). -/
def QB2L_H1_cube_stmt (c s : RatV3) : Prop :=
  ∀ i j : Fin 2, qEq (mul2 (mul2 (H1b c s) (H1b c s)) (H1b c s) i j) (H1b c s i j)

/-- Rung 2: H2^3 = H2 under c^2 + s^2 = 1.  The exact factorisation is
H2^3 - H2 = (c^2 + s^2 - 1) * [[0,c,0],[0,0,s],[0,s,0]]. -/
def QB2L_H2_cube_stmt (c s : RatV3) : Prop :=
  qEq (qAdd (qMul c c) (qMul s s)) qOne →
  ∀ i j : Fin 3, qEq (mul3 (mul3 (H2b c s) (H2b c s)) (H2b c s) i j) (H2b c s i j)

/-- Rung 3: H3^3 = H3 under c^2 + s^2 = 1.  Because H3 = |e><i| + |i><e| with
<i|e> = <e|i> = 0 and <e|e> = <i|i> = c^2 + s^2, one has
H3^2 = (c^2+s^2)(|e><e| + |i><i|) and therefore H3^3 = (c^2+s^2)^2 H3, so
H3^3 - H3 = (c^2+s^2-1)(c^2+s^2+1) H3. -/
def QB2L_H3_cube_stmt (c s : RatV3) : Prop :=
  qEq (qAdd (qMul c c) (qMul s s)) qOne →
  ∀ i j : Fin 4, qEq (mul4 (mul4 (H3b c s) (H3b c s)) (H3b c s) i j) (H3b c s i j)

/-- The five dark kernel vectors of the 11-node generator: |0,0>, |D2>, |D3e>,
|D3i> and |sat>.  Stated on the explicit-sum product `appM11` (so the sum is
computable), with c^2 + s^2 = 1 supplying the cancellation in the |D2>, |D3e> and
|D3i> cases. -/
def QB2L_dark_kernel_stmt (c s : RatV3) : Prop :=
  qEq (qAdd (qMul c c) (qMul s s)) qOne →
  vEqR (appM11 (Hr c s) e0r) vZeroR ∧
  vEqR (appM11 (Hr c s) (D2r c s)) vZeroR ∧
  vEqR (appM11 (Hr c s) (D3er c s)) vZeroR ∧
  vEqR (appM11 (Hr c s) (D3ir c s)) vZeroR ∧
  vEqR (appM11 (Hr c s) esatr) vZeroR

-- ---------------------------------------------------------------------------
-- 3.  rung-2 Markov transfer
-- ---------------------------------------------------------------------------

/-- The rung-2 Markov matrix over the plain rational shares. -/
def R2 (p q : RatV3) : Fin 3 → Fin 3 → RatV3 :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 1) then p
    else if (i.val = 1 ∧ j.val = 0) then qOne
    else if (i.val = 1 ∧ j.val = 2) then qOne
    else if (i.val = 2 ∧ j.val = 1) then q
    else qZero

/-- The product of two rung-2 share matrices. -/
def mMulQ (A B : Fin 3 → Fin 3 → RatV3) : Fin 3 → Fin 3 → RatV3 :=
  fun i j => qAdd (qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j))) (qMul (A i 2) (B 2 j))

/-- The rung-2 share matrix acting on a vector. -/
def appR2 (A : Fin 3 → Fin 3 → RatV3) (v : Fin 3 → RatV3) : Fin 3 → RatV3 :=
  fun i => qAdd (qAdd (qMul (A i 0) (v 0)) (qMul (A i 1) (v 1))) (qMul (A i 2) (v 2))

/-- A column sum of a rung-2 share matrix. -/
def colSum (A : Fin 3 → Fin 3 → RatV3) (j : Fin 3) : RatV3 :=
  qAdd (qAdd (A 0 j) (A 1 j)) (A 2 j)

/-- R2 columns sum to one exactly when p + q = 1. -/
def QB2L_R2_columns_stmt (p q : RatV3) : Prop :=
  qEq (qAdd p q) qOne → ∀ j : Fin 3, qEq (colSum (R2 p q) j) qOne

/-- The stationary distribution of rung 2: (p/2, 1/2, q/2). -/
def pi2 (p q : RatV3) : Fin 3 → RatV3 :=
  fun i => if i.val = 0 then qMul p qHalf
           else if i.val = 1 then qHalf
           else qMul q qHalf

/-- The share 10/16. -/
def q1016 : RatV3 := ⟨10, 16, by decide⟩
/-- The share 6/16. -/
def q616 : RatV3 := ⟨6, 16, by decide⟩
/-- The share 5/16. -/
def q516 : RatV3 := ⟨5, 16, by decide⟩
/-- The share 3/16. -/
def q316 : RatV3 := ⟨3, 16, by decide⟩

-- ---------------------------------------------------------------------------
-- 4.  unified lapse identity
-- ---------------------------------------------------------------------------

/-- Lapse block one: with c^2 = 1 - 2e and s^2 = 2e, c^2 + s^2 = 1 and
c^2 - s^2 = 1 - 4e. -/
def QB2L_lapse_1_stmt (c s e : RatV3) : Prop :=
  qEq (qMul c c) (qSub qOne (qMul (qOfInt 2) e)) →
  qEq (qMul s s) (qMul (qOfInt 2) e) →
  qEq (qAdd (qMul c c) (qMul s s)) qOne ∧
  qEq (qSub (qMul c c) (qMul s s)) (qSub qOne (qMul (qOfInt 4) e))

/-- Lapse block two: with c^2 = 1 - 4e and s^2 = 4e, c^2 + s^2 = 1 and
4 c^2 s^2 = 16 e (1 - 4e). -/
def QB2L_lapse_2_stmt (c s e : RatV3) : Prop :=
  qEq (qMul c c) (qSub qOne (qMul (qOfInt 4) e)) →
  qEq (qMul s s) (qMul (qOfInt 4) e) →
  qEq (qAdd (qMul c c) (qMul s s)) qOne ∧
  qEq (qMul (qOfInt 4) (qMul (qMul c c) (qMul s s)))
      (qMul (qOfInt 16) (qMul e (qSub qOne (qMul (qOfInt 4) e))))

-- ---------------------------------------------------------------------------
-- 5.  ladder operators
-- ---------------------------------------------------------------------------

/-- The future-ladder target: (a,b) -> (a,b+1) when a+b<3, -> sat when a+b=3. -/
def jfutTarget (i : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨8, by decide⟩
  | 6 => ⟨10, by decide⟩
  | 7 => ⟨10, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨10, by decide⟩
  | _ => ⟨10, by decide⟩

/-- The past-ladder target: (a,b) -> (a+1,b) when a+b<3, -> sat when a+b=3. -/
def jpastTarget (i : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨8, by decide⟩
  | 5 => ⟨9, by decide⟩
  | 6 => ⟨10, by decide⟩
  | 7 => ⟨10, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨10, by decide⟩
  | _ => ⟨10, by decide⟩

/-- The future-ladder adjacency matrix: row is the target, column the source. -/
def Jfut : GMat 11 := fun i j => if jfutTarget j = i then gOne else gZero

/-- The past-ladder adjacency matrix: row is the target, column the source. -/
def Jpast : GMat 11 := fun i j => if jpastTarget j = i then gOne else gZero

/-- The symmetric ladder sum. -/
def Jsum : GMat 11 := mAdd Jfut Jpast

/-- The antisymmetric ladder difference. -/
def Jdiff : GMat 11 := mSub Jfut Jpast

/-- Conjugation of an eleven-by-eleven matrix by OmegaT on both indices. -/
def conjO (A : GMat 11) : GMat 11 := fun i j => A (OmegaT i) (OmegaT j)

/-- Rule (0): OmegaT closes the sum and flips the difference. -/
def QB2L_Rule0_conj_stmt : Prop :=
  (mEq (conjO Jsum) Jsum) ∧ (mEq (conjO Jdiff) (mNeg Jdiff))

/-- The coherent energy states of rung 3: |B3end> = c|0,3> + s|3,0> and
|B3int> = c|1,2> + s|2,1>. -/
def Rg3End (c s : RatV3) : Fin 11 → GaussianRat :=
  fun i => if i.val = 6 then gOfRat c else if i.val = 9 then gOfRat s else gZero
def Rg3Int (c s : RatV3) : Fin 11 → GaussianRat :=
  fun i => if i.val = 7 then gOfRat c else if i.val = 8 then gOfRat s else gZero
/-- |+3> = |B3end> - |B3int>. -/
def Rg3P (c s : RatV3) : Fin 11 → GaussianRat := fun i => gSub (Rg3End c s i) (Rg3Int c s i)
/-- |-3> = |B3end> + |B3int>. -/
def Rg3M (c s : RatV3) : Fin 11 → GaussianRat := fun i => gAdd (Rg3End c s i) (Rg3Int c s i)

/-- The overlap <b|v> of two real Gaussian vectors. -/
def gBra {n : Nat} (b v : Fin n → GaussianRat) : GaussianRat :=
  (List.finRange n).foldr (fun i acc => gAdd (gMul (gConj (b i)) (v i)) acc) gZero

/-- Rule 2: the rung-1 cell |+1> = |0,1> + |1,0>. -/
def Rg1P : Fin 11 → GaussianRat :=
  fun i => if i.val = 1 then gOne else if i.val = 2 then gOne else gZero

/-- Rule 2: <1,1|Jdiff|+1> = 0 and <1,1|Jsum|+1> = 2. -/
def QB2L_Rule2_stmt : Prop :=
  (qEq (gRe (gBra (vKet (⟨4, by decide⟩ : Fin 11)) (appM Jdiff Rg1P))) qZero) ∧
  (qEq (gRe (gBra (vKet (⟨4, by decide⟩ : Fin 11)) (appM Jsum Rg1P))) (qOfInt 2))

/-- The rung-3 node with the given in-rung offset. -/
def rung3node (b : Fin 4) : Fin 11 := ⟨6 + b.val, by omega⟩

/-- Rule 3: Jdiff from rung 3 into sat is identically zero on all four rung-3
basis vectors, and the sum of the squared Jsum saturation amplitudes over the
four rung-3 basis states is the exact, c,s-independent constant 16. -/
def ampJ (b : Fin 4) : RatV3 :=
  gRe ((appM Jsum (vKet (rung3node b))) (⟨10, by decide⟩ : Fin 11))

def QB2L_Rule3_stmt : Prop :=
  (∀ b : Fin 4,
      gEq ((appM Jdiff (vKet (rung3node b))) (⟨10, by decide⟩ : Fin 11)) gZero) ∧
  (qEq ((List.finRange 4).foldr
      (fun b acc => qAdd (qMul (ampJ b) (ampJ b)) acc) qZero)
   (qOfInt 16))

/-- The squared magnitude (real part) of a single matrix row, summed over the
columns. -/
def rowSq (A : GMat 11) (i : Fin 11) : RatV3 :=
  (List.finRange 11).foldr (fun j acc => qAdd (qMul (gRe (A i j)) (gRe (A i j))) acc) qZero

/-- The squared magnitude of a matrix over a listed set of rows. -/
def frobRows (A : GMat 11) (rows : List (Fin 11)) : RatV3 :=
  rows.foldr (fun i acc => qAdd (rowSq A i) acc) qZero

/-- The rows of rung 1. -/
def rung1rows : List (Fin 11) := [⟨1, by decide⟩, ⟨2, by decide⟩]
/-- The rows of rung 3. -/
def rung3rows : List (Fin 11) :=
  [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]


-- ---------------------------------------------------------------------------
-- 6.  the abstract spin-1 Rodrigues rotation U(C,S) = I - i S X + (C-1) X^2
-- ---------------------------------------------------------------------------

/-- The three-term matrix polynomial p I + q X + r X^2 in an n x n matrix X. -/
def P3 {n : Nat} (X : GMat n) (p q r : GaussianRat) : GMat n :=
  mAdd (mAdd (mScale p (mOne n)) (mScale q X)) (mScale r (mMul X X))

/-- The generic spin-1 rotation attached to an 11 x 11 matrix X. -/
def Ugen (X : GMat 11) (C S : RatV3) : GMat 11 :=
  mAdd (mSub (mOne 11) (mScale gI (mScale (gOfRat S) X)))
       (mScale (gOfRat (qSub C qOne)) (mMul X X))

/-- Abstract Rodrigues unitarity: for any Hermitian 11 x 11 matrix X with X^3 = X,
the spin-1 rotation U(C,S) = I - i S X + (C-1) X^2 is unitary whenever
C^2 + S^2 = 1.  The proof is the matrix-algebra expansion
U^dag U = I + (C^2 + S^2 - 1) X^2. -/
def QB2L_rodrigues_unitary_stmt : Prop :=
  ∀ X : GMat 11, mHerm X → mEq (mMul (mMul X X) X) X →
    ∀ C S : RatV3, qEq (qAdd (qMul C C) (qMul S S)) qOne →
      mEq (mMul (dagger (Ugen X C S)) (Ugen X C S)) (mOne 11)


/-- Kernel fixing: a vector annihilated by the Hermitian X with X^3 = X is fixed
by the spin-1 rotation U(C,S) = I - i S X + (C-1) X^2.  Derived from X v = 0:
the linear and the quadratic terms both vanish, leaving v. -/
def QB2L_rodrigues_fix_stmt : Prop :=
  ∀ X : GMat 11, mHerm X → mEq (mMul (mMul X X) X) X →
    ∀ C S : RatV3, qEq (qAdd (qMul C C) (qMul S S)) qOne →
      ∀ v : Fin 11 → GaussianRat, (∀ i, gEq (appM X v i) gZero) →
        ∀ i, gEq (appM (Ugen X C S) v i) (v i)


/-! ## D. the block cards -/

/-!
@block D.QB.2b.1 | The Eleven-Node Ladder, Its Reversal and the Dark Vectors | Definition | Math
@type op("rowOf"), op("colOf") : [11] -> NN ; op("OmegaT") : [11] -> [11] ; op("vZero") : [11] -> bb(Q)[i] ; op("vEq") : ([11] -> bb(Q)[i]) times ([11] -> bb(Q)[i]) -> op("Prop") ; op("vKet") : [11] -> ([11] -> bb(Q)[i]) ; op("appM") : op("Mat")(11) times ([11] -> bb(Q)[i]) -> ([11] -> bb(Q)[i]) ; op("appM11") : ([11] -> [11] -> bb(Q)) times ([11] -> bb(Q)) -> ([11] -> bb(Q)) ; op("vZeroR") : [11] -> bb(Q) ; op("vEqR") : ([11] -> bb(Q)) times ([11] -> bb(Q)) -> op("Prop") ; op("H") : bb(Q) times bb(Q) -> op("Mat")(11) ; op("I11") : op("Mat")(11) ; op("e0"), op("D2"), op("D3e"), op("D3i"), op("esat") : [11] -> bb(Q)[i] ; op("Hr") : bb(Q) times bb(Q) -> ([11] -> [11] -> bb(Q)) ; op("e0r"), op("D2r"), op("D3er"), op("D3ir"), op("esatr") : [11] -> bb(Q) ; op("darkDimRung1"), op("darkDimRung2"), op("darkDimRung3") : NN
@semantics (op("rowOf")(0), op("colOf")(0)) = (0, 0) ; (op("rowOf")(1), op("colOf")(1)) = (0, 1) ; (op("rowOf")(2), op("colOf")(2)) = (1, 0) ; (op("rowOf")(3), op("colOf")(3)) = (0, 2) ; (op("rowOf")(4), op("colOf")(4)) = (1, 1) ; (op("rowOf")(5), op("colOf")(5)) = (2, 0) ; (op("rowOf")(6), op("colOf")(6)) = (0, 3) ; (op("rowOf")(7), op("colOf")(7)) = (1, 2) ; (op("rowOf")(8), op("colOf")(8)) = (2, 1) ; (op("rowOf")(9), op("colOf")(9)) = (3, 0) ; (op("rowOf")(10), op("colOf")(10)) = (3, 3) ; op("OmegaT")(0) := 0 ; op("OmegaT")(1) := 2 ; op("OmegaT")(2) := 1 ; op("OmegaT")(3) := 5 ; op("OmegaT")(4) := 4 ; op("OmegaT")(5) := 3 ; op("OmegaT")(6) := 9 ; op("OmegaT")(7) := 8 ; op("OmegaT")(8) := 7 ; op("OmegaT")(9) := 6 ; op("OmegaT")(10) := 10 ; op("vZero")(i) := 0 ; op("vEq")(v, w) <=> forall i : [11] ; v(i) = w(i) ; op("vKet")(a)(i) := 1 (i = a) ; op("vKet")(a)(i) := 0 (else) ; op("appM")(A, v)(i) := sum_(k = 0)^10 A(i, k) v(k) ; op("appM11")(A, v)(i) := sum_(k = 0)^10 A(i, k) v(k) ; op("vZeroR")(i) := 0 ; op("vEqR")(v, w) <=> forall i : [11] ; v(i) = w(i) ; op("H")(c, s)(1, 2) := 1 ; op("H")(c, s)(2, 1) := 1 ; op("H")(c, s)(3, 4) := c ; op("H")(c, s)(4, 3) := c ; op("H")(c, s)(4, 5) := s ; op("H")(c, s)(5, 4) := s ; op("H")(c, s)(6, 7) := c^2 ; op("H")(c, s)(7, 6) := c^2 ; op("H")(c, s)(6, 8) := c s ; op("H")(c, s)(8, 6) := c s ; op("H")(c, s)(7, 9) := s c ; op("H")(c, s)(9, 7) := s c ; op("H")(c, s)(8, 9) := s^2 ; op("H")(c, s)(9, 8) := s^2 ; op("H")(c, s)(i, j) := 0 (else) ; op("I11") := 1 ; op("e0") := op("vKet")(0) ; op("D2")(c, s)(i) := s (i = 3) ; op("D2")(c, s)(i) := -c (i = 5) ; op("D2")(c, s)(i) := 0 (else) ; op("D3e")(c, s)(i) := s (i = 6) ; op("D3e")(c, s)(i) := -c (i = 9) ; op("D3e")(c, s)(i) := 0 (else) ; op("D3i")(c, s)(i) := s (i = 7) ; op("D3i")(c, s)(i) := -c (i = 8) ; op("D3i")(c, s)(i) := 0 (else) ; op("esat") := op("vKet")(10) ; op("Hr")(c, s)(1, 2) := 1 ; op("Hr")(c, s)(2, 1) := 1 ; op("Hr")(c, s)(3, 4) := c ; op("Hr")(c, s)(4, 3) := c ; op("Hr")(c, s)(4, 5) := s ; op("Hr")(c, s)(5, 4) := s ; op("Hr")(c, s)(6, 7) := c^2 ; op("Hr")(c, s)(7, 6) := c^2 ; op("Hr")(c, s)(6, 8) := c s ; op("Hr")(c, s)(8, 6) := c s ; op("Hr")(c, s)(7, 9) := s c ; op("Hr")(c, s)(9, 7) := s c ; op("Hr")(c, s)(8, 9) := s^2 ; op("Hr")(c, s)(9, 8) := s^2 ; op("Hr")(c, s)(i, j) := 0 (else) ; op("e0r")(i) := 1 (i = 0) ; op("e0r")(i) := 0 (else) ; op("D2r")(c, s)(i) := s (i = 3) ; op("D2r")(c, s)(i) := -c (i = 5) ; op("D2r")(c, s)(i) := 0 (else) ; op("D3er")(c, s)(i) := s (i = 6) ; op("D3er")(c, s)(i) := -c (i = 9) ; op("D3er")(c, s)(i) := 0 (else) ; op("D3ir")(c, s)(i) := s (i = 7) ; op("D3ir")(c, s)(i) := -c (i = 8) ; op("D3ir")(c, s)(i) := 0 (else) ; op("esatr")(i) := 1 (i = 10) ; op("esatr")(i) := 0 (else) ; op("darkDimRung1") := 0 ; op("darkDimRung2") := 1 ; op("darkDimRung3") := 2
@basis D.QB.0.2, D.BT.3.3, D.BT.1.1
@math The eleven ladder nodes are the four rungs of the spacetime ladder: rung zero is (0, 0), (0, 1), (1, 0); rung one is (0, 2), (1, 1), (2, 0); rung two is (0, 3), (1, 2), (2, 1), (3, 0); and the saturation node is (3, 3). The reversal transposes (a, b) to (b, a) and fixes the saturation node. The polar generator H is block diagonal over the rungs: the rung-one block is the swap, the rung-two block carries the rotation-by-angle shares c and s, and the rung-three block carries the squared shares c squared, c s, s c and s squared. The dark vectors e0, D2, D3e, D3i and esat are the five kernel candidates, and Hr with e0r, D2r, D3er, D3ir and esatr are the same matrices and vectors written on the rational share line. The dark dimensions of rungs one, two and three are 0, 1 and 2.
@phys The node reading (a, b) by rung, the reversal by transpose, and the split of the rung-three dark directions into end and interior are the physical ladder geometry of the spacetime tier; the entries are exact rational shares and no measured value enters.
@decl Qubiticks.QB2Ladder.rowOf
@decl Qubiticks.QB2Ladder.colOf
@decl Qubiticks.QB2Ladder.OmegaT
@decl Qubiticks.QB2Ladder.vZero
@decl Qubiticks.QB2Ladder.vEq
@decl Qubiticks.QB2Ladder.vKet
@decl Qubiticks.QB2Ladder.appM
@decl Qubiticks.QB2Ladder.appM11
@decl Qubiticks.QB2Ladder.vZeroR
@decl Qubiticks.QB2Ladder.vEqR
@decl Qubiticks.QB2Ladder.H
@decl Qubiticks.QB2Ladder.I11
@decl Qubiticks.QB2Ladder.e0
@decl Qubiticks.QB2Ladder.D2
@decl Qubiticks.QB2Ladder.D3e
@decl Qubiticks.QB2Ladder.D3i
@decl Qubiticks.QB2Ladder.esat
@decl Qubiticks.QB2Ladder.Hr
@decl Qubiticks.QB2Ladder.e0r
@decl Qubiticks.QB2Ladder.D2r
@decl Qubiticks.QB2Ladder.D3er
@decl Qubiticks.QB2Ladder.D3ir
@decl Qubiticks.QB2Ladder.esatr
@decl Qubiticks.QB2Ladder.darkDimRung1
@decl Qubiticks.QB2Ladder.darkDimRung2
@decl Qubiticks.QB2Ladder.darkDimRung3

@block D.QB.2b.2 | Rung Blocks, the Rung-Two Markov Matrix and the Rotation Shares | Definition | Math
@type op("U") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> op("Mat")(11) ; op("mul2") : ([2] -> [2] -> bb(Q)) times ([2] -> [2] -> bb(Q)) -> ([2] -> [2] -> bb(Q)) ; op("mul3") : ([3] -> [3] -> bb(Q)) times ([3] -> [3] -> bb(Q)) -> ([3] -> [3] -> bb(Q)) ; op("mul4") : ([4] -> [4] -> bb(Q)) times ([4] -> [4] -> bb(Q)) -> ([4] -> [4] -> bb(Q)) ; op("H1b") : bb(Q) times bb(Q) -> ([2] -> [2] -> bb(Q)) ; op("H2b") : bb(Q) times bb(Q) -> ([3] -> [3] -> bb(Q)) ; op("H3b") : bb(Q) times bb(Q) -> ([4] -> [4] -> bb(Q)) ; op("R2") : bb(Q) times bb(Q) -> ([3] -> [3] -> bb(Q)) ; op("mMulQ") : ([3] -> [3] -> bb(Q)) times ([3] -> [3] -> bb(Q)) -> ([3] -> [3] -> bb(Q)) ; op("appR2") : ([3] -> [3] -> bb(Q)) times ([3] -> bb(Q)) -> ([3] -> bb(Q)) ; op("colSum") : ([3] -> [3] -> bb(Q)) times [3] -> bb(Q) ; op("pi2") : bb(Q) times bb(Q) -> ([3] -> bb(Q)) ; op("q1016"), op("q616"), op("q516"), op("q316") : bb(Q)
@semantics op("U")(c, s, C_t, S_t) := 1 - i S_t op("H")(c, s) + (C_t - 1) op("H")(c, s)^2 ; op("mul2")(A, B)(i, j) := A(i, 0) B(0, j) + A(i, 1) B(1, j) ; op("mul3")(A, B)(i, j) := A(i, 0) B(0, j) + A(i, 1) B(1, j) + A(i, 2) B(2, j) ; op("mul4")(A, B)(i, j) := A(i, 0) B(0, j) + A(i, 1) B(1, j) + A(i, 2) B(2, j) + A(i, 3) B(3, j) ; op("H1b")(c, s)(0, 1) := 1 ; op("H1b")(c, s)(1, 0) := 1 ; op("H1b")(c, s)(i, j) := 0 (else) ; op("H2b")(c, s)(0, 1) := c ; op("H2b")(c, s)(1, 0) := c ; op("H2b")(c, s)(1, 2) := s ; op("H2b")(c, s)(2, 1) := s ; op("H2b")(c, s)(i, j) := 0 (else) ; op("H3b")(c, s)(0, 1) := c^2 ; op("H3b")(c, s)(1, 0) := c^2 ; op("H3b")(c, s)(0, 2) := c s ; op("H3b")(c, s)(2, 0) := c s ; op("H3b")(c, s)(1, 3) := s c ; op("H3b")(c, s)(3, 1) := s c ; op("H3b")(c, s)(2, 3) := s^2 ; op("H3b")(c, s)(3, 2) := s^2 ; op("H3b")(c, s)(i, j) := 0 (else) ; op("R2")(p, q)(0, 1) := p ; op("R2")(p, q)(1, 0) := 1 ; op("R2")(p, q)(1, 2) := 1 ; op("R2")(p, q)(2, 1) := q ; op("R2")(p, q)(i, j) := 0 (else) ; op("mMulQ")(A, B)(i, j) := A(i, 0) B(0, j) + A(i, 1) B(1, j) + A(i, 2) B(2, j) ; op("appR2")(A, v)(i) := A(i, 0) v(0) + A(i, 1) v(1) + A(i, 2) v(2) ; op("colSum")(A, j) := A(0, j) + A(1, j) + A(2, j) ; op("pi2")(p, q)(0) := p/2 ; op("pi2")(p, q)(1) := 1/2 ; op("pi2")(p, q)(2) := q/2 ; op("q1016") := 10/16 ; op("q616") := 6/16 ; op("q516") := 5/16 ; op("q316") := 3/16
@basis D.QB.2b.1, D.BT.3.3, D.BT.1.1
@math The eleven-node generator U is the spin-one Rodrigues expression one minus i S_t times H plus (C_t minus one) times H squared. The rung blocks sit at their natural sizes: H1b is the two-by-two swap, H2b is the nine-node rung-two block with shares c and s on its off-diagonal chain, and H3b is the four-by-four rung-three block with squared shares. The rung-two Markov matrix R2 carries p on the upper edge, q on the lower edge and unit edges through the middle, and its stationary distribution is (p/2, 1/2, q/2). The four rational shares 10/16, 6/16, 5/16 and 3/16 are the stationary weights of the ten-plus-six split of the sixteen channels.
@phys The naming of the two, three and four dimensional rung blocks and of the rung-two Markov ladder is the physical ladder readout of the spacetime tier; the shares are exact rationals and no measured value enters.
@decl Qubiticks.QB2Ladder.U
@decl Qubiticks.QB2Ladder.mul2
@decl Qubiticks.QB2Ladder.mul3
@decl Qubiticks.QB2Ladder.mul4
@decl Qubiticks.QB2Ladder.H1b
@decl Qubiticks.QB2Ladder.H2b
@decl Qubiticks.QB2Ladder.H3b
@decl Qubiticks.QB2Ladder.R2
@decl Qubiticks.QB2Ladder.mMulQ
@decl Qubiticks.QB2Ladder.appR2
@decl Qubiticks.QB2Ladder.colSum
@decl Qubiticks.QB2Ladder.pi2
@decl Qubiticks.QB2Ladder.q1016
@decl Qubiticks.QB2Ladder.q616
@decl Qubiticks.QB2Ladder.q516
@decl Qubiticks.QB2Ladder.q316

@block D.QB.2b.3 | The Ladder Operators, Coherent Rung States and the Spin-One Rodrigues Rotation | Definition | Math
@type op("jfutTarget"), op("jpastTarget") : [11] -> [11] ; op("Jfut"), op("Jpast"), op("Jsum"), op("Jdiff") : op("Mat")(11) ; op("conjO") : op("Mat")(11) -> op("Mat")(11) ; op("Rg3End"), op("Rg3Int"), op("Rg3P"), op("Rg3M") : bb(Q) times bb(Q) -> ([11] -> bb(Q)[i]) ; op("gBra") : ([11] -> bb(Q)[i]) times ([11] -> bb(Q)[i]) -> bb(Q)[i] ; op("Rg1P") : [11] -> bb(Q)[i] ; op("rung3node") : [4] -> [11] ; op("ampJ") : [4] -> bb(Q) ; op("rowSq") : op("Mat")(11) times [11] -> bb(Q) ; op("frobRows") : op("Mat")(11) times [[11]] -> bb(Q) ; op("rung1rows"), op("rung3rows") : [[11]] ; op("P3") : op("Mat")(11) times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(11) ; op("Ugen") : op("Mat")(11) times bb(Q) times bb(Q) -> op("Mat")(11)
@semantics op("jfutTarget")(0) := 1 ; op("jfutTarget")(1) := 3 ; op("jfutTarget")(2) := 4 ; op("jfutTarget")(3) := 6 ; op("jfutTarget")(4) := 7 ; op("jfutTarget")(5) := 8 ; op("jfutTarget")(6) := 10 ; op("jfutTarget")(7) := 10 ; op("jfutTarget")(8) := 10 ; op("jfutTarget")(9) := 10 ; op("jfutTarget")(10) := 10 ; op("jpastTarget")(0) := 2 ; op("jpastTarget")(1) := 4 ; op("jpastTarget")(2) := 5 ; op("jpastTarget")(3) := 7 ; op("jpastTarget")(4) := 8 ; op("jpastTarget")(5) := 9 ; op("jpastTarget")(6) := 10 ; op("jpastTarget")(7) := 10 ; op("jpastTarget")(8) := 10 ; op("jpastTarget")(9) := 10 ; op("jpastTarget")(10) := 10 ; op("Jfut")(i, j) := 1 (op("jfutTarget")(j) = i) ; op("Jfut")(i, j) := 0 (else) ; op("Jpast")(i, j) := 1 (op("jpastTarget")(j) = i) ; op("Jpast")(i, j) := 0 (else) ; op("Jsum") := op("Jfut") + op("Jpast") ; op("Jdiff") := op("Jfut") - op("Jpast") ; op("conjO")(A)(i, j) := A(op("OmegaT")(i), op("OmegaT")(j)) ; op("Rg3End")(c, s)(i) := c (i = 6) ; op("Rg3End")(c, s)(i) := s (i = 9) ; op("Rg3End")(c, s)(i) := 0 (else) ; op("Rg3Int")(c, s)(i) := c (i = 7) ; op("Rg3Int")(c, s)(i) := s (i = 8) ; op("Rg3Int")(c, s)(i) := 0 (else) ; op("Rg3P")(c, s) := op("Rg3End")(c, s) - op("Rg3Int")(c, s) ; op("Rg3M")(c, s) := op("Rg3End")(c, s) + op("Rg3Int")(c, s) ; op("gBra")(b, v) := sum_(i = 0)^10 op("conj")(b(i)) v(i) ; op("Rg1P")(i) := 1 (i = 1 or i = 2) ; op("Rg1P")(i) := 0 (else) ; op("rung3node")(b) := 6 + b ; op("ampJ")(b) := Re(op("appM")(op("Jsum"), op("vKet")(op("rung3node")(b)))(10)) ; op("rowSq")(A, i) := sum_(j = 0)^10 (Re(A(i, j)))^2 ; op("frobRows")(A, L) := sum_(i in L) op("rowSq")(A, i) ; op("rung1rows") := [1, 2] ; op("rung3rows") := [6, 7, 8, 9] ; op("P3")(X, p, q, r) := p 1 + q X + r X^2 ; op("Ugen")(X, C, S) := 1 - i S X + (C - 1) X^2
@basis D.QB.2b.1, D.QB.2b.2, D.BT.3.3, D.BT.1.1, D.BT.1.1
@math The future and past ladder targets move (a, b) to (a, b + 1) and (a + 1, b) inside the rungs and to the saturation node at the top; Jfut and Jpast are their adjacency matrices with row the target and column the source, and Jsum and Jdiff are the sum and the difference. Conjugation by the reversal acts on both indices. The coherent rung-three states are the end state c on node six and s on node nine, the interior state c on node seven and s on node eight, and their difference and sum are the two coherent states. The rung-one cell has unit entries on nodes one and two. The saturation amplitude of a ladder direction is the recessed top entry of the sum ladder, the Frobenius rows are sums of squared real entries, and P3 is the three-term matrix polynomial p plus q X plus r X squared that defines the generic spin-one rotation Ugen.
@phys The naming of the future and past ladder moves as the rung-raising operators, of the coherent states as the rung-three superpositions and of the saturation amplitude as the top-node readout is the physical ladder reading of the spacetime tier; the amplitudes are exact rational shares and no measured value enters.
@decl Qubiticks.QB2Ladder.jfutTarget
@decl Qubiticks.QB2Ladder.jpastTarget
@decl Qubiticks.QB2Ladder.Jfut
@decl Qubiticks.QB2Ladder.Jpast
@decl Qubiticks.QB2Ladder.Jsum
@decl Qubiticks.QB2Ladder.Jdiff
@decl Qubiticks.QB2Ladder.conjO
@decl Qubiticks.QB2Ladder.Rg3End
@decl Qubiticks.QB2Ladder.Rg3Int
@decl Qubiticks.QB2Ladder.Rg3P
@decl Qubiticks.QB2Ladder.Rg3M
@decl Qubiticks.QB2Ladder.gBra
@decl Qubiticks.QB2Ladder.Rg1P
@decl Qubiticks.QB2Ladder.rung3node
@decl Qubiticks.QB2Ladder.ampJ
@decl Qubiticks.QB2Ladder.rowSq
@decl Qubiticks.QB2Ladder.frobRows
@decl Qubiticks.QB2Ladder.rung1rows
@decl Qubiticks.QB2Ladder.rung3rows
@decl Qubiticks.QB2Ladder.P3
@decl Qubiticks.QB2Ladder.Ugen

@block T.QB.2b.1 | Ladder Reversal, Hermiticity and the Markov Column Sum | Theorem | Math
@stmt forall i : [11] ; op("OmegaT")(op("OmegaT")(i)) = i ; not (forall i : [11] ; op("OmegaT")(i) = i) ; forall c, s : bb(Q) ; op("Herm")(op("H")(c, s)) ; forall p, q : bb(Q) ; p + q = 1 ==> forall j : [3] ; op("colSum")(op("R2")(p, q), j) = 1
@basis D.QB.2b.1, D.QB.2b.2, D.BT.1.1, D.BT.3.3
@math The reversal of the eleven-node ladder is an involution and is not the identity, because it swaps the node (0, 1) with (1, 0). The polar generator H with shares c and s is Hermitian. The rung-two Markov matrix has its three columns summing to one exactly when p plus q equals one, which is the conservation of the rung-two transfer.
@phys The naming of the reversal as the past-future transpose symmetry of the ladder, and the reading of the column sum as probability conservation of the rung-two transition, is the physical ladder reading of the spacetime tier; the identities are exact rational and matrix statements.
@proof forall i : [11] ; op("OmegaT")(op("OmegaT")(i)) = i | [D.QB.2b.1]
@proof not (forall i : [11] ; op("OmegaT")(i) = i) | [D.QB.2b.1, D.BT.1.1]
@proof forall c, s : bb(Q) ; op("Herm")(op("H")(c, s)) | [D.QB.2b.1, D.BT.3.3]
@proof forall p, q : bb(Q) ; p + q = 1 ==> forall j : [3] ; op("colSum")(op("R2")(p, q), j) = 1 | [D.QB.2b.2, D.BT.1.1]
@decl Qubiticks.QB2Ladder.QB2L_OmegaT_invol
@decl Qubiticks.QB2Ladder.QB2L_OmegaT_nontriv
@decl Qubiticks.QB2Ladder.QB2L_H_herm
@decl Qubiticks.QB2Ladder.QB2L_R2_columns

@block T.QB.2b.2 | The Ladder Rules, the Saturation Amplitude and the Lapse Blocks | Theorem | Math
@stmt op("conjO")(op("Jsum")) = op("Jsum") and op("conjO")(op("Jdiff")) = -op("Jdiff") ; op("Re")(op("gBra")(op("vKet")(4), op("appM")(op("Jdiff"), op("Rg1P")))) = 0 and op("Re")(op("gBra")(op("vKet")(4), op("appM")(op("Jsum"), op("Rg1P")))) = 2 ; (forall b : [4] ; op("appM")(op("Jdiff"), op("vKet")(op("rung3node")(b)))(10) = 0) and sum_(b = 0)^3 op("ampJ")(b)^2 = 16 ; forall c, s, e : bb(Q) ; c^2 = 1 - 2 e and s^2 = 2 e ==> c^2 + s^2 = 1 and c^2 - s^2 = 1 - 4 e ; forall c, s, e : bb(Q) ; c^2 = 1 - 4 e and s^2 = 4 e ==> c^2 + s^2 = 1 and 4 c^2 s^2 = 16 e (1 - 4 e)
@basis D.QB.2b.3, D.QB.2b.1, D.QB.2b.2, D.BT.1.1, D.BT.3.3
@math The reversal closes the symmetric ladder sum and flips the antisymmetric ladder difference. The antisymmetric ladder kills the rung-one cell, while the symmetric ladder reads two on the middle node. The antisymmetric ladder has zero entry into the saturation node from every rung-three basis vector, and the four squared symmetric saturation amplitudes sum to the share-independent constant sixteen. The two lapse blocks state the two ways of splitting the rotation shares: c squared plus s squared is one with difference one minus four e when c squared is one minus two e, and c squared plus s squared is one with four c squared s squared equal to sixteen e times one minus four e when c squared is one minus four e.
@phys The naming of the ladder rules as the future, past, sum and difference moves, and of the saturation amplitude as the top-node readout, is the physical ladder reading of the spacetime tier; the share identities are exact rational statements and no measured value enters.
@proof op("conjO")(op("Jsum")) = op("Jsum") and op("conjO")(op("Jdiff")) = -op("Jdiff") | [D.QB.2b.3, D.QB.2b.1]
@proof op("Re")(op("gBra")(op("vKet")(4), op("appM")(op("Jdiff"), op("Rg1P")))) = 0 and op("Re")(op("gBra")(op("vKet")(4), op("appM")(op("Jsum"), op("Rg1P")))) = 2 | [D.QB.2b.3, D.QB.2b.1, D.BT.3.3]
@proof (forall b : [4] ; op("appM")(op("Jdiff"), op("vKet")(op("rung3node")(b)))(10) = 0) and sum_(b = 0)^3 op("ampJ")(b)^2 = 16 | [D.QB.2b.3, D.QB.2b.1]
@proof forall c, s, e : bb(Q) ; c^2 = 1 - 2 e and s^2 = 2 e ==> c^2 + s^2 = 1 and c^2 - s^2 = 1 - 4 e | [D.QB.2b.2, D.BT.1.1]
@proof forall c, s, e : bb(Q) ; c^2 = 1 - 4 e and s^2 = 4 e ==> c^2 + s^2 = 1 and 4 c^2 s^2 = 16 e (1 - 4 e) | [D.QB.2b.2, D.BT.1.1]
@decl Qubiticks.QB2Ladder.QB2L_Rule0_conj
@decl Qubiticks.QB2Ladder.QB2L_Rule2
@decl Qubiticks.QB2Ladder.QB2L_Rule3
@decl Qubiticks.QB2Ladder.QB2L_lapse_1
@decl Qubiticks.QB2Ladder.QB2L_lapse_2

@block T.QB.2b.3 | Rung Tripotency and the Five Dark Kernel Vectors | Theorem | Math
@stmt forall c, s : bb(Q) ; forall i, j : [2] ; op("mul2")(op("mul2")(op("H1b")(c, s), op("H1b")(c, s)), op("H1b")(c, s))(i, j) = op("H1b")(c, s)(i, j) ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> forall i, j : [3] ; op("mul3")(op("mul3")(op("H2b")(c, s), op("H2b")(c, s)), op("H2b")(c, s))(i, j) = op("H2b")(c, s)(i, j) ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> forall i, j : [4] ; op("mul4")(op("mul4")(op("H3b")(c, s), op("H3b")(c, s)), op("H3b")(c, s))(i, j) = op("H3b")(c, s)(i, j) ; forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("appM11")(op("Hr")(c, s), op("e0r")) = 0 and op("appM11")(op("Hr")(c, s), op("D2r")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("D3er")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("D3ir")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("esatr")) = 0
@basis D.QB.2b.1, D.QB.2b.2, D.BT.1.1, D.BT.3.3
@math On the three rungs the block representatives are tripotent: the two-by-two swap cubes to itself unconditionally, and the three-by-three and four-by-four rung blocks cube to themselves under the circle share condition c squared plus s squared equals one. The five rational dark vectors of the eleven-node generator are all annihilated by Hr under the same circle condition: the ground node, the rung-two dark vector s at node three minus c at node five, the rung-three end dark vector s at node six minus c at node nine, the rung-three interior dark vector s at node seven minus c at node eight, and the saturation node.
@phys The tripotency of the rung blocks and the five dark kernel directions are the physical ladder kernel structure of the spacetime tier; the shares and matrix entries are exact rationals and no measured value enters.
@proof forall c, s : bb(Q) ; forall i, j : [2] ; op("mul2")(op("mul2")(op("H1b")(c, s), op("H1b")(c, s)), op("H1b")(c, s))(i, j) = op("H1b")(c, s)(i, j) | [D.QB.2b.2, D.QB.2b.1]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> forall i, j : [3] ; op("mul3")(op("mul3")(op("H2b")(c, s), op("H2b")(c, s)), op("H2b")(c, s))(i, j) = op("H2b")(c, s)(i, j) | [D.QB.2b.2, D.BT.1.1]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> forall i, j : [4] ; op("mul4")(op("mul4")(op("H3b")(c, s), op("H3b")(c, s)), op("H3b")(c, s))(i, j) = op("H3b")(c, s)(i, j) | [D.QB.2b.2, D.BT.1.1]
@proof forall c, s : bb(Q) ; c^2 + s^2 = 1 ==> op("appM11")(op("Hr")(c, s), op("e0r")) = 0 and op("appM11")(op("Hr")(c, s), op("D2r")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("D3er")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("D3ir")(c, s)) = 0 and op("appM11")(op("Hr")(c, s), op("esatr")) = 0 | [D.QB.2b.1, D.QB.2b.2, D.BT.1.1]
@decl Qubiticks.QB2Ladder.QB2L_H1_cube
@decl Qubiticks.QB2Ladder.QB2L_H2_cube
@decl Qubiticks.QB2Ladder.QB2L_H3_cube
@decl Qubiticks.QB2Ladder.QB2L_dark_kernel

@block T.QB.2b.4 | Unitarity and Kernel Fixing of the Spin-One Rodrigues Rotation | Theorem | Math
@stmt forall X : op("Mat")(11), C, S : bb(Q) ; X^dagger = X and X^3 = X and C^2 + S^2 = 1 ==> op("Ugen")(X, C, S)^dagger op("Ugen")(X, C, S) = 1 ; forall X : op("Mat")(11), C, S : bb(Q), v : [11] -> bb(Q)[i] ; X^dagger = X and X^3 = X and C^2 + S^2 = 1 and (forall i : [11] ; op("appM")(X, v)(i) = 0) ==> forall i : [11] ; op("appM")(op("Ugen")(X, C, S), v)(i) = v(i)
@basis D.QB.2b.3, D.QB.2b.1, D.QB.2b.2, D.BT.3.3, D.BT.1.1
@math For every Hermitian eleven-by-eleven matrix X with X cubed equal to X and every pair C, S on the circle, the spin-one Rodrigues rotation one minus i S X plus (C minus one) X squared is unitary. Moreover the rotation fixes every vector annihilated by X: the linear and quadratic terms both vanish on the kernel, which is the spin-one part of the ladder decomposition.
@phys The spin-one Rodrigues rotation and its kernel fixing are the physical rotation readout of the spacetime ladder; the matrix entries are exact rational and Gaussian shares and no measured value enters.
@proof forall X : op("Mat")(11), C, S : bb(Q) ; X^dagger = X and X^3 = X and C^2 + S^2 = 1 ==> op("Ugen")(X, C, S)^dagger op("Ugen")(X, C, S) = 1 | [D.QB.2b.3, D.BT.3.3]
@proof op("Ugen")(X, C, S) = 1 - i S X + (C - 1) X^2 | [D.QB.2b.3, D.QB.2b.1]
@proof forall X : op("Mat")(11), C, S : bb(Q), v : [11] -> bb(Q)[i] ; X^dagger = X and X^3 = X and C^2 + S^2 = 1 and (forall i : [11] ; op("appM")(X, v)(i) = 0) ==> forall i : [11] ; op("appM")(op("Ugen")(X, C, S), v)(i) = v(i) | [D.QB.2b.3, D.BT.3.3, D.BT.1.1]
@decl Qubiticks.QB2Ladder.QB2L_rodrigues_unitary
@decl Qubiticks.QB2Ladder.QB2L_rodrigues_fix
-/

end QB2Ladder
end Qubiticks
