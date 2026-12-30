import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.3 — SPEC (strong algebra over Q(sqrt3)).

Exact strong-sector algebra with no analysis toward real numbers and no square-root
function: the coefficient field is the pair ring Q(sqrt3) on RatV3 pairs, and the
complex extension is a pair of those pairs.  Indices are zero based: Fin 8 index a
corresponds to the one-based Gell-Mann label a+1, so f 0 1 2 corresponds to f_123 and
d 0 0 7 corresponds to d_118.  The structure constants f and d are the finite direct
tables of the totally antisymmetric and totally symmetric extensions of the probe
values recorded in the corpus.  The quadratic and cubic Casimir sums, the six-root
two-Cartan split, the adjoint curvature, and the three-joint baryon and two-joint
meson singlets are all finite sums over Fin indices.  Statements are collected as
..._stmt propositions; proofs live in BO3_StrongAlgebra_Proofs.lean.
-/


namespace Qubiticks.BO3
open Qubiticks

def strip2Fuel : Nat → Int → Nat → Int × Nat
  | 0, n, d => (n, d)
  | f + 1, n, d =>
    if d % 2 = 0 ∧ n % 2 = 0 then strip2Fuel f (n / 2) (d / 2) else (n, d)

def strip3Fuel : Nat → Int → Nat → Int × Nat
  | 0, n, d => (n, d)
  | f + 1, n, d =>
    if d % 3 = 0 ∧ n % 3 = 0 then strip3Fuel f (n / 3) (d / 3) else (n, d)

theorem strip2_den_pos : ∀ f n d, 0 < d → 0 < (strip2Fuel f n d).2 := by
  intro f
  induction f with
  | zero => intro n d h; exact h
  | succ f ih =>
    intro n d h
    unfold strip2Fuel
    split
    · rename_i hc
      have hd : d % 2 = 0 := hc.1
      have h2 : 2 ≤ d := by omega
      exact ih (n / 2) (d / 2) (Nat.div_pos h2 (by decide))
    · exact h

theorem strip3_den_pos : ∀ f n d, 0 < d → 0 < (strip3Fuel f n d).2 := by
  intro f
  induction f with
  | zero => intro n d h; exact h
  | succ f ih =>
    intro n d h
    unfold strip3Fuel
    split
    · rename_i hc
      have hd : d % 3 = 0 := hc.1
      have h3 : 3 ≤ d := by omega
      exact ih (n / 3) (d / 3) (Nat.div_pos h3 (by decide))
    · exact h

def qRed (a : RatV3) : RatV3 :=
  let p := strip2Fuel 16 a.num a.den
  let q := strip3Fuel 16 p.1 p.2
  have h1 : 0 < p.2 := strip2_den_pos 16 a.num a.den a.den_pos
  have h2 : 0 < q.2 := strip3_den_pos 16 p.1 p.2 h1
  ⟨q.1, q.2, h2⟩

abbrev Q3 := RatV3 × RatV3

@[reducible] def q3IsZero (x : Q3) : Prop := x.1.num = 0 ∧ x.2.num = 0
@[reducible] def q3Eq (x y : Q3) : Prop := qEq x.1 y.1 ∧ qEq x.2 y.2

def q3Add (x y : Q3) : Q3 :=
  if q3IsZero x then y else if q3IsZero y then x
  else (qRed (qAdd x.1 y.1), qRed (qAdd x.2 y.2))

def q3Neg (x : Q3) : Q3 := (qNeg x.1, qNeg x.2)

def q3Sub (x y : Q3) : Q3 :=
  if q3IsZero y then x else q3Add x (q3Neg y)

def q3Mul (x y : Q3) : Q3 :=
  if (q3IsZero x ∨ q3IsZero y) then (qZero, qZero)
  else (qRed (qAdd (qMul x.1 y.1) (qMul (qOfInt 3) (qMul x.2 y.2))),
        qRed (qAdd (qMul x.1 y.2) (qMul x.2 y.1)))

def q3Zero : Q3 := (qZero, qZero)
def q3One : Q3 := (qOne, qZero)
def q3Sqrt3 : Q3 := (qZero, qOne)
def q3OfInt (z : Int) : Q3 := (qOfInt z, qZero)
def q3Rat (n : Int) (d : Nat) (h : 0 < d) : Q3 := (⟨n, d, h⟩, qZero)
def q3SqrtRat (n : Int) (d : Nat) (h : 0 < d) : Q3 := (qZero, ⟨n, d, h⟩)

def q3Three : Q3 := q3OfInt 3
def q3Two : Q3 := q3OfInt 2
def q3NegOne : Q3 := q3OfInt (-1)
def q3Half : Q3 := q3Rat 1 2 (by decide)
def q3NegHalf : Q3 := q3Rat (-1) 2 (by decide)
def q3Third : Q3 := q3Rat 1 3 (by decide)
def q3Fourth : Q3 := q3Rat 1 4 (by decide)
def q3FourThirds : Q3 := q3Rat 4 3 (by decide)
def q3NegFourThirds : Q3 := q3Rat (-4) 3 (by decide)
def q3TenNinths : Q3 := q3Rat 10 9 (by decide)
def q3NegTwoThirds : Q3 := q3Rat (-2) 3 (by decide)
def q3NegTwo : Q3 := q3OfInt (-2)
def q3ThreeHalves : Q3 := q3Rat 3 2 (by decide)
def q3Sqrt3Half : Q3 := q3SqrtRat 1 2 (by decide)
def q3Sqrt3Third : Q3 := q3SqrtRat 1 3 (by decide)
def q3NegSqrt3Sixth : Q3 := q3SqrtRat (-1) 6 (by decide)
def q3NegSqrt3Half : Q3 := q3SqrtRat (-1) 2 (by decide)
def q3Sqrt3Sixth : Q3 := q3SqrtRat 1 6 (by decide)
def q3NegSqrt3Third : Q3 := q3SqrtRat (-1) 3 (by decide)

abbrev C3 := Q3 × Q3

@[reducible] def cIsZero (z : C3) : Prop := q3IsZero z.1 ∧ q3IsZero z.2
@[reducible] def cEq (z w : C3) : Prop := q3Eq z.1 w.1 ∧ q3Eq z.2 w.2

def cZero : C3 := (q3Zero, q3Zero)
def cOne : C3 := (q3One, q3Zero)
def cI : C3 := (q3Zero, q3One)

def cAdd (z w : C3) : C3 :=
  if cIsZero z then w else if cIsZero w then z
  else (q3Add z.1 w.1, q3Add z.2 w.2)

def cNeg (z : C3) : C3 := (q3Neg z.1, q3Neg z.2)

def cSub (z w : C3) : C3 :=
  if cIsZero w then z else cAdd z (cNeg w)

def cMul (z w : C3) : C3 :=
  if (cIsZero z ∨ cIsZero w) then cZero
  else (q3Sub (q3Mul z.1 w.1) (q3Mul z.2 w.2),
        q3Add (q3Mul z.1 w.2) (q3Mul z.2 w.1))

def cScaleQ (x : Q3) (z : C3) : C3 :=
  if (q3IsZero x ∨ cIsZero z) then cZero else (q3Mul x z.1, q3Mul x z.2)

def cOfQ3 (x : Q3) : C3 :=
  if q3IsZero x then cZero else (x, q3Zero)

def cOfInt (k : Int) : C3 := cOfQ3 (q3OfInt k)
def iTimesQ3 (x : Q3) : C3 := if q3IsZero x then cZero else (q3Zero, x)

def cHalf : C3 := cOfQ3 q3Half
def cNegHalf : C3 := cOfQ3 q3NegHalf
def cIHalf : C3 := (q3Zero, q3Half)
def cNegIHalf : C3 := (q3Zero, q3Neg q3Half)
def cSqrt3Sixth : C3 := cOfQ3 (q3SqrtRat 1 6 (by decide))
def cNegSqrt3Third : C3 := cOfQ3 q3NegSqrt3Third

def cSumF (n : Nat) (g : Fin n → C3) : C3 :=
  ((List.finRange n).map g).foldr (fun x acc => cAdd x acc) cZero

abbrev CMat (n : Nat) := Fin n → Fin n → C3

def cMatZero (n : Nat) : CMat n := fun _ _ => cZero
def cMatOne (n : Nat) : CMat n := fun i j => if i = j then cOne else cZero
def cMatAdd {n : Nat} (A B : CMat n) : CMat n := fun i j => cAdd (A i j) (B i j)
def cMatSub {n : Nat} (A B : CMat n) : CMat n := fun i j => cSub (A i j) (B i j)
def cMatScale {n : Nat} (z : C3) (A : CMat n) : CMat n := fun i j => cMul z (A i j)
def cMatScaleQ {n : Nat} (x : Q3) (A : CMat n) : CMat n := fun i j => cScaleQ x (A i j)
def cMatMul {n : Nat} (A B : CMat n) : CMat n :=
  fun i j => cSumF n (fun k => cMul (A i k) (B k j))
@[reducible] def cMatEq {n : Nat} (A B : CMat n) : Prop := ∀ i j, cEq (A i j) (B i j)
def cMatComm {n : Nat} (A B : CMat n) : CMat n := cMatSub (cMatMul A B) (cMatMul B A)
def cMatSum {n : Nat} (L : List (CMat n)) : CMat n :=
  L.foldr (fun A B => cMatAdd A B) (cMatZero n)

def cMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : C3) : CMat 3 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a00 else if j.val = 1 then a01 else a02)
    else if i.val = 1 then (if j.val = 0 then a10 else if j.val = 1 then a11 else a12)
    else (if j.val = 0 then a20 else if j.val = 1 then a21 else a22)

def T (a : Fin 8) : CMat 3 :=
  if a.val = 0 then cMat3 cZero cHalf cZero cHalf cZero cZero cZero cZero cZero
  else if a.val = 1 then cMat3 cZero cNegIHalf cZero cIHalf cZero cZero cZero cZero cZero
  else if a.val = 2 then cMat3 cHalf cZero cZero cZero cNegHalf cZero cZero cZero cZero
  else if a.val = 3 then cMat3 cZero cZero cHalf cZero cZero cZero cHalf cZero cZero
  else if a.val = 4 then cMat3 cZero cZero cNegIHalf cZero cZero cZero cIHalf cZero cZero
  else if a.val = 5 then cMat3 cZero cZero cZero cZero cZero cHalf cZero cHalf cZero
  else if a.val = 6 then cMat3 cZero cZero cZero cZero cZero cNegIHalf cZero cIHalf cZero
  else cMat3 cSqrt3Sixth cZero cZero cZero cSqrt3Sixth cZero cZero cZero cNegSqrt3Third

def f (a b c : Fin 8) : Q3 :=
  if a.val = 0 then
    if b.val = 1 ∧ c.val = 2 then q3One else if b.val = 2 ∧ c.val = 1 then q3NegOne else if b.val = 3 ∧ c.val = 6 then q3Half else if b.val = 4 ∧ c.val = 5 then q3NegHalf else if b.val = 5 ∧ c.val = 4 then q3Half else if b.val = 6 ∧ c.val = 3 then q3NegHalf else q3Zero
  else if a.val = 1 then
    if b.val = 0 ∧ c.val = 2 then q3NegOne else if b.val = 2 ∧ c.val = 0 then q3One else if b.val = 3 ∧ c.val = 5 then q3Half else if b.val = 4 ∧ c.val = 6 then q3Half else if b.val = 5 ∧ c.val = 3 then q3NegHalf else if b.val = 6 ∧ c.val = 4 then q3NegHalf else q3Zero
  else if a.val = 2 then
    if b.val = 0 ∧ c.val = 1 then q3One else if b.val = 1 ∧ c.val = 0 then q3NegOne else if b.val = 3 ∧ c.val = 4 then q3Half else if b.val = 4 ∧ c.val = 3 then q3NegHalf else if b.val = 5 ∧ c.val = 6 then q3NegHalf else if b.val = 6 ∧ c.val = 5 then q3Half else q3Zero
  else if a.val = 3 then
    if b.val = 0 ∧ c.val = 6 then q3NegHalf else if b.val = 1 ∧ c.val = 5 then q3NegHalf else if b.val = 2 ∧ c.val = 4 then q3NegHalf else if b.val = 4 ∧ c.val = 2 then q3Half else if b.val = 4 ∧ c.val = 7 then q3Sqrt3Half else if b.val = 5 ∧ c.val = 1 then q3Half else if b.val = 6 ∧ c.val = 0 then q3Half else if b.val = 7 ∧ c.val = 4 then q3NegSqrt3Half else q3Zero
  else if a.val = 4 then
    if b.val = 0 ∧ c.val = 5 then q3Half else if b.val = 1 ∧ c.val = 6 then q3NegHalf else if b.val = 2 ∧ c.val = 3 then q3Half else if b.val = 3 ∧ c.val = 2 then q3NegHalf else if b.val = 3 ∧ c.val = 7 then q3NegSqrt3Half else if b.val = 5 ∧ c.val = 0 then q3NegHalf else if b.val = 6 ∧ c.val = 1 then q3Half else if b.val = 7 ∧ c.val = 3 then q3Sqrt3Half else q3Zero
  else if a.val = 5 then
    if b.val = 0 ∧ c.val = 4 then q3NegHalf else if b.val = 1 ∧ c.val = 3 then q3Half else if b.val = 2 ∧ c.val = 6 then q3Half else if b.val = 3 ∧ c.val = 1 then q3NegHalf else if b.val = 4 ∧ c.val = 0 then q3Half else if b.val = 6 ∧ c.val = 2 then q3NegHalf else if b.val = 6 ∧ c.val = 7 then q3Sqrt3Half else if b.val = 7 ∧ c.val = 6 then q3NegSqrt3Half else q3Zero
  else if a.val = 6 then
    if b.val = 0 ∧ c.val = 3 then q3Half else if b.val = 1 ∧ c.val = 4 then q3Half else if b.val = 2 ∧ c.val = 5 then q3NegHalf else if b.val = 3 ∧ c.val = 0 then q3NegHalf else if b.val = 4 ∧ c.val = 1 then q3NegHalf else if b.val = 5 ∧ c.val = 2 then q3Half else if b.val = 5 ∧ c.val = 7 then q3NegSqrt3Half else if b.val = 7 ∧ c.val = 5 then q3Sqrt3Half else q3Zero
  else if a.val = 7 then
    if b.val = 3 ∧ c.val = 4 then q3Sqrt3Half else if b.val = 4 ∧ c.val = 3 then q3NegSqrt3Half else if b.val = 5 ∧ c.val = 6 then q3Sqrt3Half else if b.val = 6 ∧ c.val = 5 then q3NegSqrt3Half else q3Zero
  else q3Zero


def d (a b c : Fin 8) : Q3 :=
  if a.val = 0 then
    if b.val = 0 ∧ c.val = 7 then q3Sqrt3Third else if b.val = 3 ∧ c.val = 5 then q3Half else if b.val = 4 ∧ c.val = 6 then q3Half else if b.val = 5 ∧ c.val = 3 then q3Half else if b.val = 6 ∧ c.val = 4 then q3Half else if b.val = 7 ∧ c.val = 0 then q3Sqrt3Third else q3Zero
  else if a.val = 1 then
    if b.val = 1 ∧ c.val = 7 then q3Sqrt3Third else if b.val = 3 ∧ c.val = 6 then q3NegHalf else if b.val = 4 ∧ c.val = 5 then q3Half else if b.val = 5 ∧ c.val = 4 then q3Half else if b.val = 6 ∧ c.val = 3 then q3NegHalf else if b.val = 7 ∧ c.val = 1 then q3Sqrt3Third else q3Zero
  else if a.val = 2 then
    if b.val = 2 ∧ c.val = 7 then q3Sqrt3Third else if b.val = 3 ∧ c.val = 3 then q3Half else if b.val = 4 ∧ c.val = 4 then q3Half else if b.val = 5 ∧ c.val = 5 then q3NegHalf else if b.val = 6 ∧ c.val = 6 then q3NegHalf else if b.val = 7 ∧ c.val = 2 then q3Sqrt3Third else q3Zero
  else if a.val = 3 then
    if b.val = 0 ∧ c.val = 5 then q3Half else if b.val = 1 ∧ c.val = 6 then q3NegHalf else if b.val = 2 ∧ c.val = 3 then q3Half else if b.val = 3 ∧ c.val = 2 then q3Half else if b.val = 3 ∧ c.val = 7 then q3NegSqrt3Sixth else if b.val = 5 ∧ c.val = 0 then q3Half else if b.val = 6 ∧ c.val = 1 then q3NegHalf else if b.val = 7 ∧ c.val = 3 then q3NegSqrt3Sixth else q3Zero
  else if a.val = 4 then
    if b.val = 0 ∧ c.val = 6 then q3Half else if b.val = 1 ∧ c.val = 5 then q3Half else if b.val = 2 ∧ c.val = 4 then q3Half else if b.val = 4 ∧ c.val = 2 then q3Half else if b.val = 4 ∧ c.val = 7 then q3NegSqrt3Sixth else if b.val = 5 ∧ c.val = 1 then q3Half else if b.val = 6 ∧ c.val = 0 then q3Half else if b.val = 7 ∧ c.val = 4 then q3NegSqrt3Sixth else q3Zero
  else if a.val = 5 then
    if b.val = 0 ∧ c.val = 3 then q3Half else if b.val = 1 ∧ c.val = 4 then q3Half else if b.val = 2 ∧ c.val = 5 then q3NegHalf else if b.val = 3 ∧ c.val = 0 then q3Half else if b.val = 4 ∧ c.val = 1 then q3Half else if b.val = 5 ∧ c.val = 2 then q3NegHalf else if b.val = 5 ∧ c.val = 7 then q3NegSqrt3Sixth else if b.val = 7 ∧ c.val = 5 then q3NegSqrt3Sixth else q3Zero
  else if a.val = 6 then
    if b.val = 0 ∧ c.val = 4 then q3Half else if b.val = 1 ∧ c.val = 3 then q3NegHalf else if b.val = 2 ∧ c.val = 6 then q3NegHalf else if b.val = 3 ∧ c.val = 1 then q3NegHalf else if b.val = 4 ∧ c.val = 0 then q3Half else if b.val = 6 ∧ c.val = 2 then q3NegHalf else if b.val = 6 ∧ c.val = 7 then q3NegSqrt3Sixth else if b.val = 7 ∧ c.val = 6 then q3NegSqrt3Sixth else q3Zero
  else if a.val = 7 then
    if b.val = 0 ∧ c.val = 0 then q3Sqrt3Third else if b.val = 1 ∧ c.val = 1 then q3Sqrt3Third else if b.val = 2 ∧ c.val = 2 then q3Sqrt3Third else if b.val = 3 ∧ c.val = 3 then q3NegSqrt3Sixth else if b.val = 4 ∧ c.val = 4 then q3NegSqrt3Sixth else if b.val = 5 ∧ c.val = 5 then q3NegSqrt3Sixth else if b.val = 6 ∧ c.val = 6 then q3NegSqrt3Sixth else if b.val = 7 ∧ c.val = 7 then q3NegSqrt3Third else q3Zero
  else q3Zero


def Adj (a : Fin 8) : CMat 8 :=
  fun b c => iTimesQ3 (q3Neg (f a b c))

def C2f : CMat 3 := cMatSum ((List.finRange 8).map (fun a => cMatMul (T a) (T a)))
def C2a : CMat 8 := cMatSum ((List.finRange 8).map (fun a => cMatMul (Adj a) (Adj a)))

def C3f : CMat 3 :=
  cMatSum ((List.finRange 8).map (fun a =>
    cMatSum ((List.finRange 8).map (fun b =>
      cMatSum ((List.finRange 8).map (fun c =>
        if q3IsZero (d a b c) then cMatZero 3 else
        cMatScaleQ (d a b c) (cMatMul (cMatMul (T a) (T b)) (T c))))))))

def C3a : CMat 8 :=
  cMatSum ((List.finRange 8).map (fun a =>
    cMatSum ((List.finRange 8).map (fun b =>
      cMatSum ((List.finRange 8).map (fun c =>
        if q3IsZero (d a b c) then cMatZero 8 else
        cMatScaleQ (d a b c) (cMatMul (cMatMul (Adj a) (Adj b)) (Adj c))))))))

def I3 : CMat 3 := cMatOne 3
def I8 : CMat 8 := cMatOne 8


def fundBracketRHS (a b : Fin 8) : CMat 3 :=
  cMatSum ((List.finRange 8).map (fun c =>
    if q3IsZero (f a b c) then cMatZero 3 else
    cMatScale (iTimesQ3 (f a b c)) (T c)))

def adjBracketRHS (a b : Fin 8) : CMat 8 :=
  cMatSum ((List.finRange 8).map (fun c =>
    if q3IsZero (f a b c) then cMatZero 8 else
    cMatScale (iTimesQ3 (f a b c)) (Adj c)))

/-! ## Root and Cartan split -/

def IsRoot (a : Fin 8) : Bool :=
  a.val = 0 || a.val = 1 || a.val = 3 || a.val = 4 || a.val = 5 || a.val = 6

def IsCartan (a : Fin 8) : Bool :=
  a.val = 2 || a.val = 7

def selAll (_a : Fin 8) : Bool := true

def rootIdx : List (Fin 8) := [0, 1, 3, 4, 5, 6]

def cartanIdx : List (Fin 8) := [2, 7]

def allIdx : List (Fin 8) := List.finRange 8

def P_root : CMat 8 :=
  fun c d => if c = d ∧ IsRoot c = true then cOne else cZero

def P_cartan : CMat 8 :=
  fun c d => if c = d ∧ IsCartan c = true then cOne else cZero

def C2On (sel : Fin 8 → Bool) : CMat 8 :=
  cMatSum ((List.finRange 8).map (fun a =>
    if sel a then cMatMul (Adj a) (Adj a) else cMatZero 8))

def C2root : CMat 8 := C2On IsRoot
def C2cartan : CMat 8 := C2On IsCartan

/-! ## Exact contractions and adjoint curvature -/

def q3SumL (L : List Q3) : Q3 :=
  L.foldr (fun x acc => q3Add x acc) q3Zero

def q3SumF (n : Nat) (g : Fin n → Q3) : Q3 :=
  q3SumL ((List.finRange n).map g)

def f2On (L1 L2 : List (Fin 8)) (c d : Fin 8) : Q3 :=
  q3SumL (L1.map (fun a =>
    q3SumL (L2.map (fun b => q3Mul (f a b c) (f a b d)))))

def fContractOn (L1 L2 : List (Fin 8)) : CMat 8 :=
  fun c d => cOfQ3 (f2On L1 L2 c d)

def fContractAll : CMat 8 := fContractOn allIdx allIdx

def fContractRootRoot : CMat 8 := fContractOn rootIdx rootIdx

def fContractCartanCartan : CMat 8 := fContractOn cartanIdx cartanIdx

def fContractMixed : CMat 8 :=
  cMatAdd (fContractOn rootIdx cartanIdx) (fContractOn cartanIdx rootIdx)

def curvOn (L1 L2 : List (Fin 8)) : CMat 8 :=
  cMatSum (L1.map (fun a => cMatSum (L2.map (fun b =>
    cMatMul (cMatComm (Adj a) (Adj b)) (cMatComm (Adj a) (Adj b))))))

def curvAll : CMat 8 := curvOn allIdx allIdx

def curvRootRoot : CMat 8 := curvOn rootIdx rootIdx

def curvCartanCartan : CMat 8 := curvOn cartanIdx cartanIdx

def curvMixed : CMat 8 :=
  cMatAdd (curvOn rootIdx cartanIdx) (curvOn cartanIdx rootIdx)

/-! ## Baryon and meson singlets -/

def q3NegSixth : Q3 := q3Rat (-1) 6 (by decide)
def q3NegNine : Q3 := q3OfInt (-9)
def q3NegNineHalves : Q3 := q3Rat (-9) 2 (by decide)
def cNegOne : C3 := cOfInt (-1)

def eps3 (i j k : Fin 3) : Int :=
  if (i.val = 0 ∧ j.val = 1 ∧ k.val = 2) ∨
     (i.val = 1 ∧ j.val = 2 ∧ k.val = 0) ∨
     (i.val = 2 ∧ j.val = 0 ∧ k.val = 1) then 1
  else if (i.val = 0 ∧ j.val = 2 ∧ k.val = 1) ∨
          (i.val = 2 ∧ j.val = 1 ∧ k.val = 0) ∨
          (i.val = 1 ∧ j.val = 0 ∧ k.val = 2) then -1
  else 0

def psiBaryon (i j k : Fin 3) : C3 :=
  if eps3 i j k = 1 then cOne
  else if eps3 i j k = -1 then cNegOne
  else cZero

def psiMeson (i j : Fin 3) : C3 :=
  if i = j then cOne else cZero

def baryPair01 (sel : Fin 8 → Bool) (psi : Fin 3 → Fin 3 → Fin 3 → C3)
    (i j k : Fin 3) : C3 :=
  cSumF 8 (fun a =>
    if sel a then
      cSumF 3 (fun i' => cSumF 3 (fun j' =>
        cMul (T a i i') (cMul (T a j j') (psi i' j' k))))
    else cZero)

def baryPair02 (sel : Fin 8 → Bool) (psi : Fin 3 → Fin 3 → Fin 3 → C3)
    (i j k : Fin 3) : C3 :=
  cSumF 8 (fun a =>
    if sel a then
      cSumF 3 (fun i' => cSumF 3 (fun k' =>
        cMul (T a i i') (cMul (T a k k') (psi i' j k'))))
    else cZero)

def baryPair12 (sel : Fin 8 → Bool) (psi : Fin 3 → Fin 3 → Fin 3 → C3)
    (i j k : Fin 3) : C3 :=
  cSumF 8 (fun a =>
    if sel a then
      cSumF 3 (fun j' => cSumF 3 (fun k' =>
        cMul (T a j j') (cMul (T a k k') (psi i j' k'))))
    else cZero)

def baryTotal (psi : Fin 3 → Fin 3 → Fin 3 → C3) (i j k : Fin 3) : C3 :=
  cAdd (baryPair01 selAll psi i j k)
    (cAdd (baryPair02 selAll psi i j k) (baryPair12 selAll psi i j k))

def mesonCross (psi : Fin 3 → Fin 3 → C3) (i j : Fin 3) : C3 :=
  cSumF 8 (fun a =>
    cSumF 3 (fun i' =>
      cSumF 3 (fun j' =>
        cMul (T a i i')
          (cMul (cNeg (T a j' j)) (psi i' j')))))

@[reducible] def q3RatioEq (a b c d : Q3) : Prop :=
  q3Eq (q3Mul a d) (q3Mul c b)

/-! ## Theorem statements -/

@[reducible] def T_BO_3_0_f_antisymm_stmt : Prop :=
  (∀ a b c : Fin 8, q3Eq (f a b c) (q3Neg (f b a c))) ∧
  (∀ a b c : Fin 8, q3Eq (f a b c) (q3Neg (f a c b)))

@[reducible] def T_BO_3_0_d_symm_stmt : Prop :=
  (∀ a b c : Fin 8, q3Eq (d a b c) (d b a c)) ∧
  (∀ a b c : Fin 8, q3Eq (d a b c) (d a c b))

@[reducible] def T_BO_3_0_f_probes_stmt : Prop :=
  q3Eq (f 0 1 2) q3One ∧
  q3Eq (f 0 3 6) q3Half ∧
  q3Eq (f 1 3 5) q3Half ∧
  q3Eq (f 1 4 6) q3Half ∧
  q3Eq (f 2 3 4) q3Half ∧
  q3Eq (f 0 4 5) q3NegHalf ∧
  q3Eq (f 2 5 6) q3NegHalf ∧
  q3Eq (f 3 4 7) q3Sqrt3Half ∧
  q3Eq (f 5 6 7) q3Sqrt3Half

@[reducible] def T_BO_3_0_d_probes_stmt : Prop :=
  q3Eq (d 0 0 7) q3Sqrt3Third ∧
  q3Eq (d 1 1 7) q3Sqrt3Third ∧
  q3Eq (d 2 2 7) q3Sqrt3Third ∧
  q3Eq (d 3 3 7) q3NegSqrt3Sixth ∧
  q3Eq (d 4 4 7) q3NegSqrt3Sixth ∧
  q3Eq (d 5 5 7) q3NegSqrt3Sixth ∧
  q3Eq (d 6 6 7) q3NegSqrt3Sixth ∧
  q3Eq (d 7 7 7) q3NegSqrt3Third ∧
  q3Eq (d 0 3 5) q3Half ∧
  q3Eq (d 0 4 6) q3Half ∧
  q3Eq (d 1 4 5) q3Half ∧
  q3Eq (d 2 3 3) q3Half ∧
  q3Eq (d 2 4 4) q3Half ∧
  q3Eq (d 1 3 6) q3NegHalf ∧
  q3Eq (d 2 5 5) q3NegHalf ∧
  q3Eq (d 2 6 6) q3NegHalf

@[reducible] def T_BO_3_1_fundamental_comm_stmt : Prop :=
  ∀ a b : Fin 8, cMatEq (cMatComm (T a) (T b)) (fundBracketRHS a b)

@[reducible] def T_BO_3_1_adjoint_comm_stmt : Prop :=
  ∀ a b : Fin 8, cMatEq (cMatComm (Adj a) (Adj b)) (adjBracketRHS a b)

@[reducible] def T_BO_3_1_C2_3_stmt : Prop :=
  cMatEq C2f (cMatScaleQ q3FourThirds I3)

@[reducible] def T_BO_3_1_C2_8_stmt : Prop :=
  cMatEq C2a (cMatScaleQ q3Three I8)

@[reducible] def T_BO_3_1_C3_3_stmt : Prop :=
  cMatEq C3f (cMatScaleQ q3TenNinths I3)

@[reducible] def T_BO_3_1_C3_8_stmt : Prop :=
  cMatEq C3a (cMatZero 8)

@[reducible] def T_BO_3_2_root_offdiag_stmt : Prop :=
  ∀ a : Fin 8, IsRoot a = true → ∀ i : Fin 3, cEq (T a i i) cZero

@[reducible] def T_BO_3_2_cartan_diag_stmt : Prop :=
  ∀ a : Fin 8, IsCartan a = true → ∀ i j : Fin 3, i ≠ j → cEq (T a i j) cZero

@[reducible] def T_BO_3_2_cartan_comm_stmt : Prop :=
  cMatEq (cMatComm (T 2) (T 7)) (cMatZero 3) ∧
  cMatEq (cMatComm (Adj 2) (Adj 7)) (cMatZero 8)

@[reducible] def T_BO_3_2_layer1_gluon_stmt : Prop :=
  ∀ a : Fin 8, cMatEq (cMatComm (Adj a) I8) (cMatZero 8)

@[reducible] def T_BO_3_2_f2_stmt : Prop :=
  cMatEq fContractAll (cMatScaleQ q3Three I8)

@[reducible] def T_BO_3_2_f2_split_stmt : Prop :=
  cMatEq fContractRootRoot (cMatAdd P_root (cMatScaleQ q3Three P_cartan)) ∧
  cMatEq fContractMixed (cMatScaleQ q3Two P_root) ∧
  cMatEq fContractCartanCartan (cMatZero 8)

@[reducible] def T_BO_3_2_C2_split_stmt : Prop :=
  cMatEq C2root (cMatAdd (cMatScaleQ q3Two P_root) (cMatScaleQ q3Three P_cartan)) ∧
  cMatEq C2cartan P_root

@[reducible] def T_BO_3_2_curvature_stmt : Prop :=
  cMatEq curvAll (cMatScaleQ q3NegNine I8)

/-- The probe's scalar figure minus nine halves is the trace average of each direct
part, not a scalar matrix identity: direct exact evaluation gives
curvRootRoot = -5 P_root - 3 P_cartan and curvMixed = -4 P_root - 6 P_cartan,
whose traces are both minus thirty-six, so both trace averages are minus nine
halves; their common sum with the vanishing Cartan-Cartan part is minus nine I8. -/
@[reducible] def T_BO_3_2_curvature_split_stmt : Prop :=
  cMatEq curvRootRoot
    (cMatAdd (cMatScaleQ (q3OfInt (-5)) P_root)
             (cMatScaleQ (q3OfInt (-3)) P_cartan)) ∧
  cMatEq curvMixed
    (cMatAdd (cMatScaleQ (q3OfInt (-4)) P_root)
             (cMatScaleQ (q3OfInt (-6)) P_cartan)) ∧
  cMatEq curvCartanCartan (cMatZero 8)

@[reducible] def T_BO_3_3_baryon_01_stmt : Prop :=
  (∀ i j k : Fin 3, cEq (baryPair01 IsRoot psiBaryon i j k)
      (cScaleQ q3NegHalf (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair01 IsCartan psiBaryon i j k)
      (cScaleQ q3NegSixth (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair01 selAll psiBaryon i j k)
      (cScaleQ q3NegTwoThirds (psiBaryon i j k)))

@[reducible] def T_BO_3_3_baryon_02_stmt : Prop :=
  (∀ i j k : Fin 3, cEq (baryPair02 IsRoot psiBaryon i j k)
      (cScaleQ q3NegHalf (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair02 IsCartan psiBaryon i j k)
      (cScaleQ q3NegSixth (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair02 selAll psiBaryon i j k)
      (cScaleQ q3NegTwoThirds (psiBaryon i j k)))

@[reducible] def T_BO_3_3_baryon_12_stmt : Prop :=
  (∀ i j k : Fin 3, cEq (baryPair12 IsRoot psiBaryon i j k)
      (cScaleQ q3NegHalf (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair12 IsCartan psiBaryon i j k)
      (cScaleQ q3NegSixth (psiBaryon i j k))) ∧
  (∀ i j k : Fin 3, cEq (baryPair12 selAll psiBaryon i j k)
      (cScaleQ q3NegTwoThirds (psiBaryon i j k)))

@[reducible] def T_BO_3_3_baryon_total_stmt : Prop :=
  ∀ i j k : Fin 3, cEq (baryTotal psiBaryon i j k)
      (cScaleQ q3NegTwo (psiBaryon i j k))

@[reducible] def T_BO_3_3_meson_pair_stmt : Prop :=
  ∀ i j : Fin 3, cEq (mesonCross psiMeson i j)
      (cScaleQ q3NegFourThirds (psiMeson i j))

@[reducible] def T_BO_3_3_ratio_pair_stmt : Prop :=
  q3RatioEq q3NegTwoThirds q3NegFourThirds q3Half q3One

@[reducible] def T_BO_3_3_ratio_total_stmt : Prop :=
  q3RatioEq q3NegTwo q3NegFourThirds q3ThreeHalves q3One


/-! ## D. the block cards -/

/-!
@block D.BO.3.1 | The Q(sqrt 3) Coefficient Ring and Its Complex Extension | Definition | Math
@type op("strip2Fuel"), op("strip3Fuel") : NN times ZZ times NN -> ZZ times NN ; op("qRed") : bb(Q) -> bb(Q) ; op("Q_3") := bb(Q) times bb(Q) ; op("q3IsZero") : op("Q_3") -> op("Prop") ; op("q3Eq") : op("Q_3") times op("Q_3") -> op("Prop") ; op("q3Add"), op("q3Sub"), op("q3Mul") : op("Q_3") times op("Q_3") -> op("Q_3") ; op("q3Neg") : op("Q_3") -> op("Q_3") ; op("q3Zero"), op("q3One"), op("q3Sqrt3") : op("Q_3") ; op("q3OfInt") : ZZ -> op("Q_3") ; op("q3Rat"), op("q3SqrtRat") : ZZ times NN -> op("Q_3") ; op("q3Three"), op("q3Two"), op("q3NegOne"), op("q3Half"), op("q3NegHalf"), op("q3Third"), op("q3Fourth"), op("q3FourThirds"), op("q3NegFourThirds"), op("q3TenNinths"), op("q3NegTwoThirds"), op("q3NegTwo"), op("q3ThreeHalves"), op("q3Sqrt3Half"), op("q3Sqrt3Third"), op("q3NegSqrt3Sixth"), op("q3NegSqrt3Half"), op("q3Sqrt3Sixth"), op("q3NegSqrt3Third") : op("Q_3") ; op("C_3") := op("Q_3") times op("Q_3") ; op("cIsZero") : op("C_3") -> op("Prop") ; op("cEq") : op("C_3") times op("C_3") -> op("Prop") ; op("cZero"), op("cOne"), op("cI") : op("C_3") ; op("cAdd"), op("cSub"), op("cMul") : op("C_3") times op("C_3") -> op("C_3") ; op("cNeg") : op("C_3") -> op("C_3") ; op("cScaleQ") : op("Q_3") times op("C_3") -> op("C_3") ; op("cOfQ3") : op("Q_3") -> op("C_3") ; op("cOfInt") : ZZ -> op("C_3") ; op("iTimesQ3") : op("Q_3") -> op("C_3") ; op("cHalf"), op("cNegHalf"), op("cIHalf"), op("cNegIHalf"), op("cSqrt3Sixth"), op("cNegSqrt3Third") : op("C_3")
@semantics op("strip2Fuel")(0, n, d) := (n, d) ; op("strip2Fuel")(m + 1, n, d) := op("strip2Fuel")(m, n/2, d/2) (d mod 2 = 0 and n mod 2 = 0) ; op("strip2Fuel")(m + 1, n, d) := (n, d) (else) ; op("strip3Fuel")(0, n, d) := (n, d) ; op("strip3Fuel")(m + 1, n, d) := op("strip3Fuel")(m, n/3, d/3) (d mod 3 = 0 and n mod 3 = 0) ; op("strip3Fuel")(m + 1, n, d) := (n, d) (else) ; op("qRed")(a) := a ; op("q3IsZero")(x) <=> x_1 = 0 and x_2 = 0 ; op("q3Eq")(x, y) <=> x_1 = y_1 and x_2 = y_2 ; op("q3Add")(x, y) := (x_1 + y_1, x_2 + y_2) ; op("q3Neg")(x) := (-x_1, -x_2) ; op("q3Sub")(x, y) := (x_1 - y_1, x_2 - y_2) ; op("q3Mul")(x, y) := (x_1 y_1 + 3 x_2 y_2, x_1 y_2 + x_2 y_1) ; op("q3Zero") := (0, 0) ; op("q3One") := (1, 0) ; op("q3Sqrt3") := (0, 1) ; op("q3OfInt")(z) := (z, 0) ; op("q3Rat")(n, d) := (n/d, 0) ; op("q3SqrtRat")(n, d) := (0, n/d) ; op("q3Three") := 3 ; op("q3Two") := 2 ; op("q3NegOne") := -1 ; op("q3Half") := 1/2 ; op("q3NegHalf") := -1/2 ; op("q3Third") := 1/3 ; op("q3Fourth") := 1/4 ; op("q3FourThirds") := 4/3 ; op("q3NegFourThirds") := -4/3 ; op("q3TenNinths") := 10/9 ; op("q3NegTwoThirds") := -2/3 ; op("q3NegTwo") := -2 ; op("q3ThreeHalves") := 3/2 ; op("q3Sqrt3Half") := sqrt(3)/2 ; op("q3Sqrt3Third") := sqrt(3)/3 ; op("q3NegSqrt3Sixth") := -sqrt(3)/6 ; op("q3NegSqrt3Half") := -sqrt(3)/2 ; op("q3Sqrt3Sixth") := sqrt(3)/6 ; op("q3NegSqrt3Third") := -sqrt(3)/3 ; op("cIsZero")(z) <=> z_1 = 0 and z_2 = 0 ; op("cEq")(z, w) <=> z_1 = w_1 and z_2 = w_2 ; op("cZero") := (0, 0) ; op("cOne") := (1, 0) ; op("cI") := (0, 1) ; op("cAdd")(z, w) := (z_1 + w_1, z_2 + w_2) ; op("cNeg")(z) := (-z_1, -z_2) ; op("cSub")(z, w) := (z_1 - w_1, z_2 - w_2) ; op("cMul")(z, w) := (z_1 w_1 - z_2 w_2, z_1 w_2 + z_2 w_1) ; op("cScaleQ")(x, z) := (x z_1, x z_2) ; op("cOfQ3")(x) := (x, 0) ; op("cOfInt")(k) := (k, 0) ; op("iTimesQ3")(x) := (0, x) ; op("cHalf") := 1/2 ; op("cNegHalf") := -1/2 ; op("cIHalf") := (0, 1/2) ; op("cNegIHalf") := (0, -1/2) ; op("cSqrt3Sixth") := sqrt(3)/6 ; op("cNegSqrt3Third") := -sqrt(3)/3
@basis D.BT.1.1, D.BT.3.3, D.BO.0.1
@math The coefficient ring is the pair ring Q(sqrt 3): a pair (a, b) reads a + b sqrt(3), addition and negation are componentwise, equality is componentwise, and multiplication is (a, b)(c, d) = (a c + 3 b d, a d + b c). The qRed map strips the factors two and three from the numerator and denominator of a rational share (up to sixteen fuel steps each), which never changes its value. The eighteen scalar constants are the rationals and root-of-three multiples used by the structure tables; the complex extension C_3 is a pair of Q(sqrt 3) elements with the Gaussian product (a + i b)(c + i d), the scalar multiplication by Q(sqrt 3), the embedding of Q(sqrt 3) and of the integers, and the multiplication by i. The six complex constants are one half, minus one half, i over two, minus i over two, sqrt(3) over six and minus sqrt(3) over three.
@phys The coefficient ring Q(sqrt 3) is the exact strong-sector number field on which the su(3) structure constants and the Gell-Mann matrices are written; the root of three is the strong-sector scale and the field arithmetic is exact rational arithmetic, not a measured evaluation.
@decl Qubiticks.BO3.strip2Fuel
@decl Qubiticks.BO3.strip3Fuel
@decl Qubiticks.BO3.qRed
@decl Qubiticks.BO3.Q3
@decl Qubiticks.BO3.q3IsZero
@decl Qubiticks.BO3.q3Eq
@decl Qubiticks.BO3.q3Add
@decl Qubiticks.BO3.q3Neg
@decl Qubiticks.BO3.q3Sub
@decl Qubiticks.BO3.q3Mul
@decl Qubiticks.BO3.q3Zero
@decl Qubiticks.BO3.q3One
@decl Qubiticks.BO3.q3Sqrt3
@decl Qubiticks.BO3.q3OfInt
@decl Qubiticks.BO3.q3Rat
@decl Qubiticks.BO3.q3SqrtRat
@decl Qubiticks.BO3.q3Three
@decl Qubiticks.BO3.q3Two
@decl Qubiticks.BO3.q3NegOne
@decl Qubiticks.BO3.q3Half
@decl Qubiticks.BO3.q3NegHalf
@decl Qubiticks.BO3.q3Third
@decl Qubiticks.BO3.q3Fourth
@decl Qubiticks.BO3.q3FourThirds
@decl Qubiticks.BO3.q3NegFourThirds
@decl Qubiticks.BO3.q3TenNinths
@decl Qubiticks.BO3.q3NegTwoThirds
@decl Qubiticks.BO3.q3NegTwo
@decl Qubiticks.BO3.q3ThreeHalves
@decl Qubiticks.BO3.q3Sqrt3Half
@decl Qubiticks.BO3.q3Sqrt3Third
@decl Qubiticks.BO3.q3NegSqrt3Sixth
@decl Qubiticks.BO3.q3NegSqrt3Half
@decl Qubiticks.BO3.q3Sqrt3Sixth
@decl Qubiticks.BO3.q3NegSqrt3Third
@decl Qubiticks.BO3.C3
@decl Qubiticks.BO3.cIsZero
@decl Qubiticks.BO3.cEq
@decl Qubiticks.BO3.cZero
@decl Qubiticks.BO3.cOne
@decl Qubiticks.BO3.cI
@decl Qubiticks.BO3.cAdd
@decl Qubiticks.BO3.cNeg
@decl Qubiticks.BO3.cSub
@decl Qubiticks.BO3.cMul
@decl Qubiticks.BO3.cScaleQ
@decl Qubiticks.BO3.cOfQ3
@decl Qubiticks.BO3.cOfInt
@decl Qubiticks.BO3.iTimesQ3
@decl Qubiticks.BO3.cHalf
@decl Qubiticks.BO3.cNegHalf
@decl Qubiticks.BO3.cIHalf
@decl Qubiticks.BO3.cNegIHalf
@decl Qubiticks.BO3.cSqrt3Sixth
@decl Qubiticks.BO3.cNegSqrt3Third

@block D.BO.3.2 | Gell-Mann Matrices, Structure Tables and Casimir Sums | Definition | Math
@type op("cSumF") : NN times ([n] -> op("C_3")) -> op("C_3") ; op("CMat")(n) := [n] times [n] -> op("C_3") ; op("cMatZero"), op("cMatOne") : NN -> op("CMat")(n) ; op("cMatAdd"), op("cMatSub") : op("CMat")(n) times op("CMat")(n) -> op("CMat")(n) ; op("cMatScale") : op("C_3") times op("CMat")(n) -> op("CMat")(n) ; op("cMatScaleQ") : op("Q_3") times op("CMat")(n) -> op("CMat")(n) ; op("cMatMul") : op("CMat")(n) times op("CMat")(n) -> op("CMat")(n) ; op("cMatEq") : op("CMat")(n) times op("CMat")(n) -> op("Prop") ; op("cMatComm") : op("CMat")(n) times op("CMat")(n) -> op("CMat")(n) ; op("cMatSum") : [op("CMat")(n)] -> op("CMat")(n) ; op("cMat3") : op("C_3") times op("C_3") times op("C_3") times op("C_3") times op("C_3") times op("C_3") times op("C_3") times op("C_3") times op("C_3") -> op("CMat")(3) ; op("T") : [8] -> op("CMat")(3) ; op("f"), op("d") : [8] times [8] times [8] -> op("Q_3") ; op("Adj") : [8] -> op("CMat")(8) ; op("C2f"), op("C3f") : op("CMat")(3) ; op("C2a"), op("C3a") : op("CMat")(8) ; op("I3") : op("CMat")(3) ; op("I8") : op("CMat")(8) ; op("fundBracketRHS") : [8] times [8] -> op("CMat")(3) ; op("adjBracketRHS") : [8] times [8] -> op("CMat")(8)
@semantics op("cSumF")(n, g) := sum_(k = 0)^(n - 1) g(k) ; op("cMatZero")(n)(i, j) := 0 ; op("cMatOne")(n)(i, j) := 1 (i = j) ; op("cMatOne")(n)(i, j) := 0 (else) ; op("cMatAdd")(A, B)(i, j) := A(i, j) + B(i, j) ; op("cMatSub")(A, B)(i, j) := A(i, j) - B(i, j) ; op("cMatScale")(z, A)(i, j) := z A(i, j) ; op("cMatScaleQ")(x, A)(i, j) := x A(i, j) ; op("cMatMul")(A, B)(i, j) := sum_(k = 0)^(n - 1) A(i, k) B(k, j) ; op("cMatEq")(A, B) <=> forall i, j ; A(i, j) = B(i, j) ; op("cMatComm")(A, B) := A B - B A ; op("cMatSum")(L) := sum_(A in L) A ; op("cMat3")(a_00, a_01, a_02, a_10, a_11, a_12, a_20, a_21, a_22) := ((a_00, a_01, a_02), (a_10, a_11, a_12), (a_20, a_21, a_22)) ; op("T")(0) := (1/2)(E_(0 1) + E_(1 0)) ; op("T")(1) := (i/2)(E_(1 0) - E_(0 1)) ; op("T")(2) := (1/2)(E_(0 0) - E_(1 1)) ; op("T")(3) := (1/2)(E_(0 2) + E_(2 0)) ; op("T")(4) := (i/2)(E_(2 0) - E_(0 2)) ; op("T")(5) := (1/2)(E_(1 2) + E_(2 1)) ; op("T")(6) := (i/2)(E_(2 1) - E_(1 2)) ; op("T")(7) := (sqrt(3)/6)(E_(0 0) + E_(1 1) - 2 E_(2 2)) ; op("f")(0, 1, 2) := 1 ; op("f")(0, 3, 6) := 1/2 ; op("f")(1, 3, 5) := 1/2 ; op("f")(1, 4, 6) := 1/2 ; op("f")(2, 3, 4) := 1/2 ; op("f")(0, 4, 5) := -1/2 ; op("f")(2, 5, 6) := -1/2 ; op("f")(3, 4, 7) := sqrt(3)/2 ; op("f")(5, 6, 7) := sqrt(3)/2 ; op("d")(0, 0, 7) := sqrt(3)/3 ; op("d")(1, 1, 7) := sqrt(3)/3 ; op("d")(2, 2, 7) := sqrt(3)/3 ; op("d")(3, 3, 7) := -sqrt(3)/6 ; op("d")(4, 4, 7) := -sqrt(3)/6 ; op("d")(5, 5, 7) := -sqrt(3)/6 ; op("d")(6, 6, 7) := -sqrt(3)/6 ; op("d")(7, 7, 7) := -sqrt(3)/3 ; op("d")(0, 3, 5) := 1/2 ; op("d")(0, 4, 6) := 1/2 ; op("d")(1, 4, 5) := 1/2 ; op("d")(2, 3, 3) := 1/2 ; op("d")(2, 4, 4) := 1/2 ; op("d")(1, 3, 6) := -1/2 ; op("d")(2, 5, 5) := -1/2 ; op("d")(2, 6, 6) := -1/2 ; op("Adj")(a)(b, c) := -i op("f")(a, b, c) ; op("C2f") := sum_(a = 0)^7 op("T")(a) op("T")(a) ; op("C2a") := sum_(a = 0)^7 op("Adj")(a) op("Adj")(a) ; op("C3f") := sum_(a = 0)^7 sum_(b = 0)^7 sum_(c = 0)^7 op("d")(a, b, c) op("T")(a) op("T")(b) op("T")(c) ; op("C3a") := sum_(a = 0)^7 sum_(b = 0)^7 sum_(c = 0)^7 op("d")(a, b, c) op("Adj")(a) op("Adj")(b) op("Adj")(c) ; op("I3") := 1 ; op("I8") := 1 ; op("fundBracketRHS")(a, b) := sum_(c = 0)^7 i op("f")(a, b, c) op("T")(c) ; op("adjBracketRHS")(a, b) := sum_(c = 0)^7 i op("f")(a, b, c) op("Adj")(c)
@basis D.BO.3.1, D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The matrices over C_3 carry their entrywise operations, the matrix unit is E_(i j) and the eight generators are the Gell-Mann matrices scaled by one half: T(0) and T(1) are the (0,1) pair with the clash of i, T(2) is the diagonal (0,0) minus (1,1), T(3) and T(4) are the (0,2) pair, T(5) and T(6) are the (1,2) pair, and T(7) is the diagonal (1, 1, minus 2) over two root three. The totally antisymmetric structure table f has the nine seed values 1, 1/2, 1/2, 1/2, 1/2, minus 1/2, minus 1/2, root three over two, root three over two; the totally symmetric table d has the sixteen seed values root three over three on the three diagonal (a, a, 7) slots and minus root three over three on (7, 7, 7), minus root three over six on (a, a, 7) for a from three to six, and the eight half values 1/2, 1/2, 1/2, 1/2, 1/2, minus 1/2, minus 1/2, minus 1/2. The adjoint generators are minus i times the f table, the quadratic Casimirs are the sums of squares, the cubic Casimirs are the d-weighted triple sums, and the bracket right-hand sides are the i-weighted f sums over the generators.
@phys The eight matrices are the Gell-Mann su(3) generators (one-based labels one through eight, the two diagonal generators being the isospin and hypercharge directions), the f and d tables are the su(3) structure constants and the symmetric d-constants of the strong sector, and the quadratic and cubic Casimir sums are the strong-sector Casimir readouts; the coefficients lie in Q(sqrt 3) and are exact, not measured.
@decl Qubiticks.BO3.cSumF
@decl Qubiticks.BO3.CMat
@decl Qubiticks.BO3.cMatZero
@decl Qubiticks.BO3.cMatOne
@decl Qubiticks.BO3.cMatAdd
@decl Qubiticks.BO3.cMatSub
@decl Qubiticks.BO3.cMatScale
@decl Qubiticks.BO3.cMatScaleQ
@decl Qubiticks.BO3.cMatMul
@decl Qubiticks.BO3.cMatEq
@decl Qubiticks.BO3.cMatComm
@decl Qubiticks.BO3.cMatSum
@decl Qubiticks.BO3.cMat3
@decl Qubiticks.BO3.T
@decl Qubiticks.BO3.f
@decl Qubiticks.BO3.d
@decl Qubiticks.BO3.Adj
@decl Qubiticks.BO3.C2f
@decl Qubiticks.BO3.C2a
@decl Qubiticks.BO3.C3f
@decl Qubiticks.BO3.C3a
@decl Qubiticks.BO3.I3
@decl Qubiticks.BO3.I8
@decl Qubiticks.BO3.fundBracketRHS
@decl Qubiticks.BO3.adjBracketRHS

@block D.BO.3.3 | The Root-Cartan Split, Structure Contractions, Adjoint Curvature and the Baryon and Meson Singlets | Definition | Math
@type op("IsRoot"), op("IsCartan"), op("selAll") : [8] -> bb(B) ; op("rootIdx"), op("cartanIdx"), op("allIdx") : [[8]] ; op("P_root"), op("P_cartan") : op("CMat")(8) ; op("C2On") : ([8] -> bb(B)) -> op("CMat")(8) ; op("C2root"), op("C2cartan") : op("CMat")(8) ; op("q3SumL") : [op("Q_3")] -> op("Q_3") ; op("q3SumF") : NN times ([n] -> op("Q_3")) -> op("Q_3") ; op("f2On") : [[8]] times [[8]] times [8] times [8] -> op("Q_3") ; op("fContractOn") : [[8]] times [[8]] -> op("CMat")(8) ; op("fContractAll"), op("fContractRootRoot"), op("fContractCartanCartan"), op("fContractMixed") : op("CMat")(8) ; op("curvOn") : [[8]] times [[8]] -> op("CMat")(8) ; op("curvAll"), op("curvRootRoot"), op("curvCartanCartan"), op("curvMixed") : op("CMat")(8) ; op("q3NegSixth"), op("q3NegNine"), op("q3NegNineHalves") : op("Q_3") ; op("cNegOne") : op("C_3") ; op("eps3") : [3] times [3] times [3] -> ZZ ; op("psiBaryon") : [3] times [3] times [3] -> op("C_3") ; op("psiMeson") : [3] times [3] -> op("C_3") ; op("baryPair01"), op("baryPair02"), op("baryPair12") : ([8] -> bb(B)) times ([3] times [3] times [3] -> op("C_3")) times [3] times [3] times [3] -> op("C_3") ; op("baryTotal") : ([3] times [3] times [3] -> op("C_3")) times [3] times [3] times [3] -> op("C_3") ; op("mesonCross") : ([3] times [3] -> op("C_3")) times [3] times [3] -> op("C_3") ; op("q3RatioEq") : op("Q_3") times op("Q_3") times op("Q_3") times op("Q_3") -> op("Prop")
@semantics op("IsRoot")(a) := 1 (a = 0 or a = 1 or a = 3 or a = 4 or a = 5 or a = 6) ; op("IsRoot")(a) := 0 (else) ; op("IsCartan")(a) := 1 (a = 2 or a = 7) ; op("IsCartan")(a) := 0 (else) ; op("selAll")(a) := 1 ; op("rootIdx") := [0, 1, 3, 4, 5, 6] ; op("cartanIdx") := [2, 7] ; op("allIdx") := [0, 1, 2, 3, 4, 5, 6, 7] ; op("P_root")(c, d) := 1 (c = d and op("IsRoot")(c) = 1) ; op("P_root")(c, d) := 0 (else) ; op("P_cartan")(c, d) := 1 (c = d and op("IsCartan")(c) = 1) ; op("P_cartan")(c, d) := 0 (else) ; op("C2On")(S) := sum_(a = 0)^7 op("Adj")(a) op("Adj")(a) (S(a)) ; op("C2root") := op("C2On")(op("IsRoot")) ; op("C2cartan") := op("C2On")(op("IsCartan")) ; op("q3SumL")(L) := sum_(x in L) x ; op("q3SumF")(n, g) := sum_(k = 0)^(n - 1) g(k) ; op("f2On")(L_1, L_2, c, d) := sum_(a in L_1) sum_(b in L_2) op("f")(a, b, c) op("f")(a, b, d) ; op("fContractOn")(L_1, L_2)(c, d) := op("f2On")(L_1, L_2, c, d) ; op("fContractAll") := op("fContractOn")(op("allIdx"), op("allIdx")) ; op("fContractRootRoot") := op("fContractOn")(op("rootIdx"), op("rootIdx")) ; op("fContractCartanCartan") := op("fContractOn")(op("cartanIdx"), op("cartanIdx")) ; op("fContractMixed") := op("fContractOn")(op("rootIdx"), op("cartanIdx")) + op("fContractOn")(op("cartanIdx"), op("rootIdx")) ; op("curvOn")(L_1, L_2) := sum_(a in L_1) sum_(b in L_2) (op("Adj")(a) op("Adj")(b) - op("Adj")(b) op("Adj")(a))^2 ; op("curvAll") := op("curvOn")(op("allIdx"), op("allIdx")) ; op("curvRootRoot") := op("curvOn")(op("rootIdx"), op("rootIdx")) ; op("curvCartanCartan") := op("curvOn")(op("cartanIdx"), op("cartanIdx")) ; op("curvMixed") := op("curvOn")(op("rootIdx"), op("cartanIdx")) + op("curvOn")(op("cartanIdx"), op("rootIdx")) ; op("q3NegSixth") := -1/6 ; op("q3NegNine") := -9 ; op("q3NegNineHalves") := -9/2 ; op("cNegOne") := -1 ; op("eps3")(i, j, k) := 1 ((i, j, k) = (0, 1, 2) or (i, j, k) = (1, 2, 0) or (i, j, k) = (2, 0, 1)) ; op("eps3")(i, j, k) := -1 ((i, j, k) = (0, 2, 1) or (i, j, k) = (2, 1, 0) or (i, j, k) = (1, 0, 2)) ; op("eps3")(i, j, k) := 0 (else) ; op("psiBaryon")(i, j, k) := 1 (op("eps3")(i, j, k) = 1) ; op("psiBaryon")(i, j, k) := -1 (op("eps3")(i, j, k) = -1) ; op("psiBaryon")(i, j, k) := 0 (else) ; op("psiMeson")(i, j) := 1 (i = j) ; op("psiMeson")(i, j) := 0 (else) ; op("baryPair01")(S, psi, i, j, k) := sum_(a = 0)^7 (S(a)) sum_(i' = 0)^2 sum_(j' = 0)^2 op("T")(a)(i, i') op("T")(a)(j, j') psi(i', j', k) ; op("baryPair02")(S, psi, i, j, k) := sum_(a = 0)^7 (S(a)) sum_(i' = 0)^2 sum_(k' = 0)^2 op("T")(a)(i, i') op("T")(a)(k, k') psi(i', j, k') ; op("baryPair12")(S, psi, i, j, k) := sum_(a = 0)^7 (S(a)) sum_(j' = 0)^2 sum_(k' = 0)^2 op("T")(a)(j, j') op("T")(a)(k, k') psi(i, j', k') ; op("baryTotal")(psi, i, j, k) := op("baryPair01")(op("selAll"), psi, i, j, k) + op("baryPair02")(op("selAll"), psi, i, j, k) + op("baryPair12")(op("selAll"), psi, i, j, k) ; op("mesonCross")(psi, i, j) := sum_(a = 0)^7 sum_(i' = 0)^2 sum_(j' = 0)^2 op("T")(a)(i, i') (-op("T")(a)(j', j)) psi(i', j') ; op("q3RatioEq")(a, b, c, d) <=> a d = c b
@basis D.BO.3.2, D.BO.3.1, D.BO.0.1, D.BT.1.1
@math The eight indices split into six roots (zero, one, three, four, five, six) and two Cartan directions (two and seven), with the two diagonal projectors P_root and P_cartan; the selected quadratic Casimir C2On sums the adjoint squares over the selected indices. The structure contraction over two index lists is the double sum of f products, and the curvature operator over two lists is the double sum of squared adjoint commutators; the all, root-root, Cartan-Cartan and mixed parts are the four specialisations. The epsilon symbol of three indices is the fully antisymmetric sign table, the baryon singlet psiBaryon is the same sign table read in C_3 with values one and minus one, and the meson singlet psiMeson is the diagonal unit. The three baryon pairing channels contract two of the three T-generator indices with the singlet and sum over the eight generators; the total is the sum of the three, and the meson crossing channel contracts T on the left and minus T on the right. Cross-multiplied ratio equality states a d = c b.
@phys The root-Cartan partition of the eight su(3) generators, the structure contractions f^2, the adjoint curvature sum and the baryon and meson singlet channels are the physical strong-sector readouts of the corpus; the singlet normalisations (minus one half, minus one sixth, minus two thirds, minus two and minus four thirds) are exact Q(sqrt 3) values, not measurements.
@decl Qubiticks.BO3.IsRoot
@decl Qubiticks.BO3.IsCartan
@decl Qubiticks.BO3.selAll
@decl Qubiticks.BO3.rootIdx
@decl Qubiticks.BO3.cartanIdx
@decl Qubiticks.BO3.allIdx
@decl Qubiticks.BO3.P_root
@decl Qubiticks.BO3.P_cartan
@decl Qubiticks.BO3.C2On
@decl Qubiticks.BO3.C2root
@decl Qubiticks.BO3.C2cartan
@decl Qubiticks.BO3.q3SumL
@decl Qubiticks.BO3.q3SumF
@decl Qubiticks.BO3.f2On
@decl Qubiticks.BO3.fContractOn
@decl Qubiticks.BO3.fContractAll
@decl Qubiticks.BO3.fContractRootRoot
@decl Qubiticks.BO3.fContractCartanCartan
@decl Qubiticks.BO3.fContractMixed
@decl Qubiticks.BO3.curvOn
@decl Qubiticks.BO3.curvAll
@decl Qubiticks.BO3.curvRootRoot
@decl Qubiticks.BO3.curvCartanCartan
@decl Qubiticks.BO3.curvMixed
@decl Qubiticks.BO3.q3NegSixth
@decl Qubiticks.BO3.q3NegNine
@decl Qubiticks.BO3.q3NegNineHalves
@decl Qubiticks.BO3.cNegOne
@decl Qubiticks.BO3.eps3
@decl Qubiticks.BO3.psiBaryon
@decl Qubiticks.BO3.psiMeson
@decl Qubiticks.BO3.baryPair01
@decl Qubiticks.BO3.baryPair02
@decl Qubiticks.BO3.baryPair12
@decl Qubiticks.BO3.baryTotal
@decl Qubiticks.BO3.mesonCross
@decl Qubiticks.BO3.q3RatioEq

@block T.BO.3.1 | Denominator Positivity, the Sign Tables, the Brackets and the Casimir Normalisations | Theorem | Math
@stmt forall f : NN, n : ZZ, d : NN ; 0 < d ==> 0 < (op("strip2Fuel")(f, n, d))_2 ; forall f : NN, n : ZZ, d : NN ; 0 < d ==> 0 < (op("strip3Fuel")(f, n, d))_2 ; forall a, b, c : [8] ; op("f")(a, b, c) = -op("f")(b, a, c) and op("f")(a, b, c) = -op("f")(a, c, b) ; forall a, b, c : [8] ; op("d")(a, b, c) = op("d")(b, a, c) and op("d")(a, b, c) = op("d")(a, c, b) ; op("f")(0, 1, 2) = 1 and op("f")(0, 3, 6) = 1/2 and op("f")(1, 3, 5) = 1/2 and op("f")(1, 4, 6) = 1/2 and op("f")(2, 3, 4) = 1/2 and op("f")(0, 4, 5) = -1/2 and op("f")(2, 5, 6) = -1/2 and op("f")(3, 4, 7) = sqrt(3)/2 and op("f")(5, 6, 7) = sqrt(3)/2 ; op("d")(0, 0, 7) = sqrt(3)/3 and op("d")(1, 1, 7) = sqrt(3)/3 and op("d")(2, 2, 7) = sqrt(3)/3 and op("d")(3, 3, 7) = -sqrt(3)/6 and op("d")(4, 4, 7) = -sqrt(3)/6 and op("d")(5, 5, 7) = -sqrt(3)/6 and op("d")(6, 6, 7) = -sqrt(3)/6 and op("d")(7, 7, 7) = -sqrt(3)/3 and op("d")(0, 3, 5) = 1/2 and op("d")(0, 4, 6) = 1/2 and op("d")(1, 4, 5) = 1/2 and op("d")(2, 3, 3) = 1/2 and op("d")(2, 4, 4) = 1/2 and op("d")(1, 3, 6) = -1/2 and op("d")(2, 5, 5) = -1/2 and op("d")(2, 6, 6) = -1/2 ; forall a, b : [8] ; op("T")(a) op("T")(b) - op("T")(b) op("T")(a) = op("fundBracketRHS")(a, b) ; forall a, b : [8] ; op("Adj")(a) op("Adj")(b) - op("Adj")(b) op("Adj")(a) = op("adjBracketRHS")(a, b) ; op("C2f") = (4/3) 1 and op("C2a") = 3 and op("C3f") = (10/9) 1 and op("C3a") = 0
@basis D.BO.3.1, D.BO.3.2, D.BO.0.1, D.BT.1.1
@math The two fuel maps keep a positive denominator positive at every step, so qRed is defined. The structure table f is totally antisymmetric, the table d is totally symmetric, and their seed values are the nine f-probes and sixteen d-probes listed in the specification. The fundamental generators have their commutator equal to i times the f sum over T, and the adjoint generators have their commutator equal to i times the f sum over Adj. The quadratic Casimir of the fundamental representation is (4/3) times the identity, the quadratic Casimir of the adjoint is three times the identity, the cubic fundamental Casimir is (10/9) times the identity, and the cubic adjoint Casimir vanishes.
@phys The two Casimir normalisations (4/3 and 3 on the fundamental and adjoint representations) and the vanishing cubic adjoint Casimir are the standard su(3) strong-sector normalisations read on the exact Gell-Mann table; the f and d tables are the exact structure constants, with root of three coefficients, not measurements.
@proof forall f : NN, n : ZZ, d : NN ; 0 < d ==> 0 < (op("strip2Fuel")(f, n, d))_2 and forall f : NN, n : ZZ, d : NN ; 0 < d ==> 0 < (op("strip3Fuel")(f, n, d))_2 | [D.BO.3.1]
@proof forall a, b, c : [8] ; op("f")(a, b, c) = -op("f")(b, a, c) and op("f")(a, b, c) = -op("f")(a, c, b) ; op("f")(0, 1, 2) = 1 and op("f")(0, 3, 6) = 1/2 and op("f")(1, 3, 5) = 1/2 and op("f")(1, 4, 6) = 1/2 and op("f")(2, 3, 4) = 1/2 and op("f")(0, 4, 5) = -1/2 and op("f")(2, 5, 6) = -1/2 and op("f")(3, 4, 7) = sqrt(3)/2 and op("f")(5, 6, 7) = sqrt(3)/2 | [D.BO.3.2]
@proof forall a, b, c : [8] ; op("d")(a, b, c) = op("d")(b, a, c) and op("d")(a, b, c) = op("d")(a, c, b) ; op("d")(0, 0, 7) = sqrt(3)/3 and op("d")(3, 3, 7) = -sqrt(3)/6 and op("d")(7, 7, 7) = -sqrt(3)/3 | [D.BO.3.2, D.BT.1.1]
@proof forall a, b : [8] ; op("T")(a) op("T")(b) - op("T")(b) op("T")(a) = op("fundBracketRHS")(a, b) and op("Adj")(a) op("Adj")(b) - op("Adj")(b) op("Adj")(a) = op("adjBracketRHS")(a, b) | [D.BO.3.2, D.BO.0.1]
@proof op("C2f") = (4/3) 1 and op("C2a") = 3 and op("C3f") = (10/9) 1 and op("C3a") = 0 | [D.BO.3.2, D.BO.0.1]
@decl Qubiticks.BO3.strip2_den_pos
@decl Qubiticks.BO3.strip3_den_pos
@decl Qubiticks.BO3.T_BO_3_0_f_antisymm
@decl Qubiticks.BO3.T_BO_3_0_d_symm
@decl Qubiticks.BO3.T_BO_3_0_f_probes
@decl Qubiticks.BO3.T_BO_3_0_d_probes
@decl Qubiticks.BO3.T_BO_3_1_fundamental_comm
@decl Qubiticks.BO3.T_BO_3_1_adjoint_comm
@decl Qubiticks.BO3.T_BO_3_1_C2_3
@decl Qubiticks.BO3.T_BO_3_1_C2_8
@decl Qubiticks.BO3.T_BO_3_1_C3_3
@decl Qubiticks.BO3.T_BO_3_1_C3_8

@block T.BO.3.2 | The Root-Cartan Split, Structure Contractions and the Adjoint Curvature | Theorem | Math
@stmt forall a : [8] ; op("IsRoot")(a) = 1 ==> forall i : [3] ; op("T")(a)(i, i) = 0 ; forall a : [8] ; op("IsCartan")(a) = 1 ==> forall i, j : [3] ; i != j ==> op("T")(a)(i, j) = 0 ; op("T")(2) op("T")(7) - op("T")(7) op("T")(2) = 0 and op("Adj")(2) op("Adj")(7) - op("Adj")(7) op("Adj")(2) = 0 ; forall a : [8] ; op("Adj")(a) 1 - 1 op("Adj")(a) = 0 ; op("fContractAll") = 3 ; op("fContractRootRoot") = op("P_root") + 3 op("P_cartan") and op("fContractMixed") = 2 op("P_root") and op("fContractCartanCartan") = 0 ; op("C2root") = 2 op("P_root") + 3 op("P_cartan") and op("C2cartan") = op("P_root") ; op("curvAll") = -9 ; op("curvRootRoot") = -5 op("P_root") - 3 op("P_cartan") and op("curvMixed") = -4 op("P_root") - 6 op("P_cartan") and op("curvCartanCartan") = 0
@basis D.BO.3.3, D.BO.3.2, D.BO.3.1, D.BT.1.1
@math Root generators have zero diagonal entries in the fundamental representation and Cartan generators are diagonal. The two Cartan generators commute in both the fundamental and adjoint representations, and every adjoint generator commutes with the identity. The full structure contraction is three times the identity; its root-root part is P_root plus three P_cartan, its mixed part is twice P_root, and its Cartan-Cartan part vanishes. The root-only quadratic Casimir is two P_root plus three P_cartan and the Cartan-only quadratic Casimir is P_root. The full adjoint curvature is minus nine times the identity; its root-root part is minus five P_root minus three P_cartan, its mixed part is minus four P_root minus six P_cartan, and the Cartan-Cartan part vanishes.
@phys The split of the eight su(3) generators into six roots and two Cartan directions, the f-squared contraction values three, P_root and two P_root and the adjoint curvature value minus nine are the strong-sector Casimir and curvature readouts on the exact Gell-Mann table; all values are exact Q(sqrt 3) numbers.
@proof forall a : [8] ; op("IsRoot")(a) = 1 ==> forall i : [3] ; op("T")(a)(i, i) = 0 and forall a : [8] ; op("IsCartan")(a) = 1 ==> forall i, j : [3] ; i != j ==> op("T")(a)(i, j) = 0 | [D.BO.3.3, D.BO.3.2]
@proof op("T")(2) op("T")(7) - op("T")(7) op("T")(2) = 0 and op("Adj")(2) op("Adj")(7) - op("Adj")(7) op("Adj")(2) = 0 and forall a : [8] ; op("Adj")(a) 1 - 1 op("Adj")(a) = 0 | [D.BO.3.3, D.BO.3.2]
@proof op("fContractAll") = 3 ; op("fContractRootRoot") = op("P_root") + 3 op("P_cartan") ; op("fContractMixed") = 2 op("P_root") ; op("fContractCartanCartan") = 0 | [D.BO.3.3, D.BO.0.1]
@proof op("C2root") = 2 op("P_root") + 3 op("P_cartan") and op("C2cartan") = op("P_root") | [D.BO.3.3, D.BO.0.1]
@proof op("curvAll") = -9 ; op("curvRootRoot") = -5 op("P_root") - 3 op("P_cartan") ; op("curvMixed") = -4 op("P_root") - 6 op("P_cartan") ; op("curvCartanCartan") = 0 | [D.BO.3.3, D.BO.0.1]
@decl Qubiticks.BO3.T_BO_3_2_root_offdiag
@decl Qubiticks.BO3.T_BO_3_2_cartan_diag
@decl Qubiticks.BO3.T_BO_3_2_cartan_comm
@decl Qubiticks.BO3.T_BO_3_2_layer1_gluon
@decl Qubiticks.BO3.T_BO_3_2_f2
@decl Qubiticks.BO3.T_BO_3_2_f2_split
@decl Qubiticks.BO3.T_BO_3_2_C2_split
@decl Qubiticks.BO3.T_BO_3_2_curvature
@decl Qubiticks.BO3.T_BO_3_2_curvature_split

@block T.BO.3.3 | The Baryon and Meson Singlets and the Casimir Ratios | Theorem | Math
@stmt forall i, j, k : [3] ; op("baryPair01")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair01")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair01")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) ; forall i, j, k : [3] ; op("baryPair02")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair02")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair02")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) ; forall i, j, k : [3] ; op("baryPair12")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair12")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair12")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) ; forall i, j, k : [3] ; op("baryTotal")(op("psiBaryon"), i, j, k) = -2 op("psiBaryon")(i, j, k) ; forall i, j : [3] ; op("mesonCross")(op("psiMeson"), i, j) = -(4/3) op("psiMeson")(i, j) ; op("q3RatioEq")(-2/3, -4/3, 1/2, 1) ; op("q3RatioEq")(-2, -4/3, 3/2, 1)
@basis D.BO.3.3, D.BO.3.2, D.BO.3.1, D.BT.1.1
@math Each of the three baryon pairing channels acts on the fully antisymmetric baryon singlet by the root share minus one half, the Cartan share minus one sixth and the all-index share minus two thirds. Their sum gives the baryon total share minus two. The meson crossing channel acts on the diagonal meson singlet by minus four thirds. The two cross-multiplied Casimir ratios hold: minus two thirds over minus four thirds equals one half over one, and minus two over minus four thirds equals three halves over one.
@phys The baryon singlet normalisations (minus one half, minus one sixth and minus two thirds), the total minus two and the meson share minus four thirds, together with the two ratios, are the hadronic singlet-charge readouts of the strong sector on the exact Gell-Mann table; no measured value enters.
@proof forall i, j, k : [3] ; op("baryPair01")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair01")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair01")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) | [D.BO.3.3, D.BO.3.2]
@proof forall i, j, k : [3] ; op("baryPair02")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair02")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair02")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) and forall i, j, k : [3] ; op("baryPair12")(op("IsRoot"), op("psiBaryon"), i, j, k) = -(1/2) op("psiBaryon")(i, j, k) and op("baryPair12")(op("IsCartan"), op("psiBaryon"), i, j, k) = -(1/6) op("psiBaryon")(i, j, k) and op("baryPair12")(op("selAll"), op("psiBaryon"), i, j, k) = -(2/3) op("psiBaryon")(i, j, k) | [D.BO.3.3, D.BO.3.2]
@proof forall i, j, k : [3] ; op("baryTotal")(op("psiBaryon"), i, j, k) = -2 op("psiBaryon")(i, j, k) | [D.BO.3.3, D.BO.3.2]
@proof forall i, j : [3] ; op("mesonCross")(op("psiMeson"), i, j) = -(4/3) op("psiMeson")(i, j) | [D.BO.3.3, D.BO.3.2]
@proof op("q3RatioEq")(-2/3, -4/3, 1/2, 1) and op("q3RatioEq")(-2, -4/3, 3/2, 1) | [D.BO.3.3, D.BO.3.1, D.BT.1.1]
@decl Qubiticks.BO3.T_BO_3_3_baryon_01
@decl Qubiticks.BO3.T_BO_3_3_baryon_02
@decl Qubiticks.BO3.T_BO_3_3_baryon_12
@decl Qubiticks.BO3.T_BO_3_3_baryon_total
@decl Qubiticks.BO3.T_BO_3_3_meson_pair
@decl Qubiticks.BO3.T_BO_3_3_ratio_pair
@decl Qubiticks.BO3.T_BO_3_3_ratio_total
-/

end Qubiticks.BO3
