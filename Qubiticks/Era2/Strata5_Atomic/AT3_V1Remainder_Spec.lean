import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 - Strata 5 (Atomic) - AT.3 - the V1 remainder: SPE  C (definitions and
statements).

Six deferred lemmas from the earlier wave, all closed here over exact data only
(rational shares, integer cross-multiplication, Gaussian matrices, natural
arithmetic).  Every  def ... _stmt  below is proved in
AT3_V1Remainder_Proofs.lean.

The six items:
  1. the zig-zag fourth-moment rigidity ratio  N_4 = (4^(m-1) + 1) N_2  over Nat;
  2. the sharp floor  <= mid  fuzziness bound over Int;
  3. the lepton price bound 4 eps (1 - 4 eps) <= 1/4 (complete the square);
  4. the width-bracket floor  1/(2 tau) <= 1/6;
  5. graph handshaking parity (the odd entries are even in number);
  6. the compressed K4 tetrahedral floor Dirac operator: Hermiticity, chiral
     anticommutation and the exact Weitzenboeck square  3 I + (two-path sum).

Nothing here leaves the exact share and natural/integer fragment: no choice principle, no axiomatised unproved goal, no irrational or inexact carrier.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace AT3

open Qubiticks

/-! ## (1) The zig-zag fourth-moment rigidity ratio -/

/-- The zig-zag moment N_k(2m) as a natural by its committed natural closed form:
N_1 = 1, N_2(2m) = 2^(2m-1) and the divided fourth moment
N_4(2m) = (1/8) 4^(2m) + (1/2) 2^(2m) written division-free as
2^(4m-3) + 2^(2m-1).  The natural subtraction never truncates for m >= 1. -/
def zigN (k m : Nat) : Nat :=
  if k = 1 then 1
  else if k = 2 then 2 ^ (2 * m - 1)
  else if k = 4 then 2 ^ (4 * m - 3) + 2 ^ (2 * m - 1)
  else 0

/-- N_2(2m) = 2^(2m-1) and N_1 = 1. -/
def T_AT3_zig_low_stmt : Prop :=
  (∀ m : Nat, 1 ≤ m → zigN 2 m = 2 ^ (2 * m - 1)) ∧
  (∀ m : Nat, zigN 1 m = 1)

/-- The exact rigidity ratio over Nat, division-free:
N_4(2m) = (4^(m-1) + 1) * N_2(2m). -/
def T_AT3_zig_ratio_stmt : Prop :=
  ∀ m : Nat, 1 ≤ m → zigN 4 m = (4 ^ (m - 1) + 1) * zigN 2 m

/-- The concrete witness: N_4(4) = 40 while N_2(2)^2 = 4, so N_4(4) != N_2(2)^2. -/
def T_AT3_zig_witness_stmt : Prop :=
  zigN 4 2 = 40 ∧ (zigN 2 1) ^ 2 = 4 ∧ zigN 4 2 ≠ (zigN 2 1) ^ 2

/-! ## (2) The sharp floor <= mid fuzziness bound -/

/-- The cross-multiplied (denominator-6) fuzziness chain, over Int so no natural
subtraction truncates:  for 1 <= n and 0 <= l <= n - 1,
    6 <= (n+1)(2n+1) <= 5n^2 + 1 - 3l(l+1) <= 5n^2 + 1. -/
def T_AT3_sharp_floor_stmt : Prop :=
  ∀ n l : Int,
    1 ≤ n → 0 ≤ l → l ≤ n - 1 →
      6 ≤ (n + 1) * (2 * n + 1) ∧
      (n + 1) * (2 * n + 1) ≤ 5 * n * n + 1 - 3 * l * (l + 1) ∧
      5 * n * n + 1 - 3 * l * (l + 1) ≤ 5 * n * n + 1

/-! ## (3) The lepton price bound -/

/-- An eighth of the share line, exactly. -/
def qEighth : RatV3 := ⟨1, 8, by decide⟩

/-- The product 4 eps (1 - 4 eps) completed as the square
1/4 - 16 (eps - 1/8)^2. -/
def T_AT3_lept_square_stmt : Prop :=
  ∀ eps : RatV3,
    qEq (qMul qFour (qMul eps (qSub qOne (qMul qFour eps))))
      (qSub qQuarter (qMul (qOfInt 16)
        (qMul (qSub eps qEighth) (qSub eps qEighth))))

/-- The maximiser bound: for 0 <= eps <= 1/4 the product stays at or below 1/4. -/
def T_AT3_lept_bound_stmt : Prop :=
  ∀ eps : RatV3,
    qLe qZero eps → qLe eps qQuarter →
      qLe (qMul qFour (qMul eps (qSub qOne (qMul qFour eps)))) qQuarter

/-- Equality is attained exactly at eps = 1/8. -/
def T_AT3_lept_max_stmt : Prop :=
  ∀ eps : RatV3,
    qLe qZero eps → qLe eps qQuarter →
      (qEq (qMul qFour (qMul eps (qSub qOne (qMul qFour eps)))) qQuarter ↔
        qEq eps qEighth)

/-! ## (4) The width-bracket floor -/

/-- The share 1/(2 tau) for tau >= 3. -/
def widthShare (tau : Nat) (htau : 3 ≤ tau) : RatV3 :=
  ⟨1, 2 * tau, by omega⟩

/-- 1/(2 tau) <= 1/6 for tau >= 3, by cross multiplication. -/
def T_AT3_width_floor_stmt : Prop :=
  ∀ tau : Nat, ∀ htau : 3 ≤ tau,
    qLe (widthShare tau htau) (⟨1, 6, by decide⟩ : RatV3)

/-! ## (5) Graph handshaking parity -/

/-- The number of odd entries in a degree list. -/
def countOdd : List Nat → Nat
  | [] => 0
  | x :: xs => if x % 2 = 1 then countOdd xs + 1 else countOdd xs

/-- The parity of the sum agrees with the parity of the odd count. -/
def T_AT3_handshaking_stmt : Prop :=
  ∀ l : List Nat, l.sum % 2 = countOdd l % 2

/-- If the degree sum is even then the number of odd degrees is even. -/
def T_AT3_handshaking_even_stmt : Prop :=
  ∀ l : List Nat, l.sum % 2 = 0 → countOdd l % 2 = 0

/-- On a graph of even degree sum whose degrees lie in {0, 2, 3} the number of
valence-3 vertices is even:  handshaking + the parity of the sum.  In particular
a lone trivalent vertex (odd count of 3s) forces an odd degree sum and so cannot
occur on an even-sum graph.  [Corrected from the briefed form, which dropped the
ever degree-sum assumption and is false for the single-vertex list [3].] -/
def T_AT3_trivalent_top_stmt : Prop :=
  ∀ l : List Nat, l.sum % 2 = 0 → (∀ x : Nat, x ∈ l → x = 0 ∨ x = 2 ∨ x = 3) →
    ((l.filter (fun x => x = 3)).length) % 2 = 0

/-! ## (6) The compressed K4 tetrahedral floor Dirac operator -/

/-- The 2x2 fibre chirality: sigma three, the committed hatKappa of the frame. -/
def gammaBase : Mat2 := sigma 3

/-- A symbolic unitary edge transport on K4 that anticommutes with the fibre
chirality.  herm  is the honest adjoint transport,  unit  makes opposite
orientations compose to the identity, and  anti  is the Dirac-antimultiplying
condition with the fibre chirality that the compressed floor embodies. -/
structure UnitTransportC where
  T : Fin 4 → Fin 4 → Mat2
  herm : ∀ v w : Fin 4, mEq (dagger (T v w)) (T w v)
  unit : ∀ v w : Fin 4, mEq (mMul (T v w) (dagger (T v w))) I2
  anti : ∀ v w : Fin 4,
    mEq (mMul gammaBase (T v w)) (mNeg (mMul (T v w) gammaBase))

/-- The compressed K4 floor Dirac operator as a 4 x 4 block of 2 x 2 fibre
blocks: the off-diagonal (edge) block is the transport slot T v w, and the
diagonal vanishes.  The edge transport projected onto the fibre is the honest
T v w, whose anticommutation with gammaBase is exactly the fibre chirality. -/
def Dfloor (U : UnitTransportC) : Fin 4 → Fin 4 → Mat2 :=
  fun v w => if v = w then mZero 2 else U.T v w

/-- The sum of a finite list of 2 x 2 matrices. -/
def mSum2 : List Mat2 → Mat2
  | [] => mZero 2
  | A :: rest => mAdd A (mSum2 rest)

/-- The block product of two compressed operators, over the Mat2 ring: an explicit
four-term sum over the intermediate vertex. -/
def blockMul (A B : Fin 4 → Fin 4 → Mat2) (v z : Fin 4) : Mat2 :=
  mAdd (mMul (A v 0) (B 0 z))
    (mAdd (mMul (A v 1) (B 1 z))
      (mAdd (mMul (A v 2) (B 2 z)) (mMul (A v 3) (B 3 z))))

/-- Hermiticity of the block operator (blockwise). -/
def T_AT3_dirac_herm_stmt : Prop :=
  ∀ U : UnitTransportC, ∀ v w : Fin 4,
    mEq (dagger (Dfloor U v w)) (Dfloor U w v)

/-- Chiral anticommutation with the fibre chirality. -/
def T_AT3_dirac_chiral_stmt : Prop :=
  ∀ U : UnitTransportC, ∀ v w : Fin 4,
    mEq (mMul gammaBase (Dfloor U v w)) (mNeg (mMul (Dfloor U v w) gammaBase))

/-- Every vertex of K4 has degree three. -/
def T_AT3_degree3_stmt : Prop :=
  ∀ v : Fin 4, ((List.range 4).filter (fun w : Nat => w ≠ v.val)).length = 3

/-- The exact Weitzenboeck square: on the diagonal the square of the floor Dirac
operator is  3 I2  (the degree-three bookkeeping of K4). -/
def T_AT3_weitzen_square_stmt : Prop :=
  ∀ U : UnitTransportC, ∀ v : Fin 4,
    mEq (blockMul (Dfloor U) (Dfloor U) v v) (mScale (gOfRat qThree) I2)

/-- One non-backtracking two-path block through the vertex w: it vanishes when w
is a degenerate vertex (v itself or z itself) and is the transport product
T v w * T w z otherwise. -/
def pathBlock (U : UnitTransportC) (v z w : Fin 4) : Mat2 :=
  if w = v ∨ w = z then mZero 2 else mMul (U.T v w) (U.T w z)

/-- The triangle two-path block sum: the off-diagonal entry (v,z) of the square is
the explicit ordered sum over the four two-path candidates, with the
non-backtracking guard w != v, w != z zeroing the degenerate ones. -/
def T_AT3_twopath_stmt : Prop :=
  ∀ U : UnitTransportC, ∀ v z : Fin 4, v ≠ z →
    mEq (blockMul (Dfloor U) (Dfloor U) v z)
      (mAdd (pathBlock U v z 0)
        (mAdd (pathBlock U v z 1)
          (mAdd (pathBlock U v z 2) (pathBlock U v z 3))))

attribute [reducible] countOdd


/-! ## D. the block cards -/

/-!
@block D.AT.3.1 | Zig-Zag Moments, the Width Share and the Odd-Count Data | Definition | Math
@type op("zigN") : NN times NN -> NN ; op("qEighth") : bb(Q) ; op("widthShare") : NN -> bb(Q) ; op("countOdd") : [NN] -> NN
@semantics op("zigN")(k, m) := 1 (k = 1) ; op("zigN")(k, m) := 2^(2 m - 1) (k = 2) ; op("zigN")(k, m) := 2^(4 m - 3) + 2^(2 m - 1) (k = 4) ; op("zigN")(k, m) := 0 (else) ; op("qEighth") := 1/8 ; op("widthShare")(tau) := 1/(2 tau) ; op("countOdd")(op("nil")) := 0 ; op("countOdd")(op("cons")(x, L)) := op("countOdd")(L) + 1 (x mod 2 = 1) ; op("countOdd")(op("cons")(x, L)) := op("countOdd")(L) (else)
@basis D.BT.1.1, D.BT.3.3
@math The zig-zag moment N_k(2m) is one at k = 1, has the natural closed form two to the 2m minus one power at k = 2, and has the division-free fourth moment two to the 4m minus three plus two to the 2m minus one at k = 4, and vanishes for the other k. The share one eighth is the exact maximiser of the lepton price, the width share is one over two tau, and the odd count adds one for each odd entry of a list of natural numbers.
@phys The zig-zag moments N_1, N_2(2m) = 2^(2m-1) and N_4(2m) = 2^(4m-3) + 2^(2m-1) with the witness N_4(4) = 40, the exact eighth share, the width share 1/(2 tau) and the odd-degree count are the V1-remainder readouts of the atomic tier; the data are exact natural and rational shares.
@decl Qubiticks.AT3.zigN
@decl Qubiticks.AT3.qEighth
@decl Qubiticks.AT3.widthShare
@decl Qubiticks.AT3.countOdd

@block D.AT.3.2 | The Compressed K4 Tetrahedral Floor Dirac Operator | Definition | Math
@type op("gammaBase") : op("Mat")(2) ; op("UnitTransportC") := { op("T") : [4] times [4] -> op("Mat")(2) } ; op("Dfloor") : op("UnitTransportC") -> [4] times [4] -> op("Mat")(2) ; op("mSum2") : [op("Mat")(2)] -> op("Mat")(2) ; op("blockMul") : ([4] times [4] -> op("Mat")(2)) times ([4] times [4] -> op("Mat")(2)) times [4] times [4] -> op("Mat")(2) ; op("pathBlock") : op("UnitTransportC") times [4] times [4] times [4] -> op("Mat")(2)
@semantics op("gammaBase") := sigma_3 ; op("Dfloor")(U)(v, w) := 0 (v = w) ; op("Dfloor")(U)(v, w) := op("T")(U, v, w) (else) ; op("mSum2")(op("nil")) := 0 ; op("mSum2")(op("cons")(A, L)) := A + op("mSum2")(L) ; op("blockMul")(A, B, v, z) := A(v, 0) B(0, z) + A(v, 1) B(1, z) + A(v, 2) B(2, z) + A(v, 3) B(3, z) ; op("pathBlock")(U, v, z, w) := 0 (w = v or w = z) ; op("pathBlock")(U, v, z, w) := op("T")(U, v, w) op("T")(U, w, z) (else)
@basis D.AT.3.1, D.BT.3.3, D.BT.1.1
@math The fibre chirality of the compressed floor is sigma_3. A symbolic unitary edge transport on K4 carries its 2-by-2 edge matrices on the four-by-four vertex pairs, with the reverse edge the adjoint, the opposite orientations composing to the identity and the transport anticommuting with the fibre chirality. The compressed floor Dirac operator has a zero diagonal block and the transport blocks off the diagonal, the 2-by-2 list sum and the four-term block product are the matrix operations on the compressed operator, and the two-path block vanishes at the degenerate vertices (the start and the end) and is the transport product otherwise.
@phys The compressed K4 tetrahedral floor Dirac operator on the four-vertex tetrahedron with its fibre chirality sigma_3, its symbolic unitary edge transport, the block product over the four intermediate vertices and the non-backtracking two-path blocks are the 32D-tetrahedral-floor Dirac readouts of the atomic tier; the entries are exact Gaussian shares.
@decl Qubiticks.AT3.gammaBase
@decl Qubiticks.AT3.UnitTransportC
@decl Qubiticks.AT3.Dfloor
@decl Qubiticks.AT3.mSum2
@decl Qubiticks.AT3.blockMul
@decl Qubiticks.AT3.pathBlock

@block T.AT.3.1 | Zig-Zag Rigidity, the Sharp Floor Chain and the Lepton Price | Theorem | Math
@stmt (forall m : NN ; 1 <= m ==> op("zigN")(2, m) = 2^(2 m - 1)) and (forall m : NN ; op("zigN")(1, m) = 1) ; forall m : NN ; 1 <= m ==> op("zigN")(4, m) = (4^(m - 1) + 1) op("zigN")(2, m) ; op("zigN")(4, 2) = 40 and (op("zigN")(2, 1))^2 = 4 and not (op("zigN")(4, 2) = (op("zigN")(2, 1))^2) ; forall n, l : ZZ ; 1 <= n and 0 <= l and l <= n - 1 ==> 6 <= (n + 1)(2 n + 1) and (n + 1)(2 n + 1) <= 5 n^2 + 1 - 3 l(l + 1) and 5 n^2 + 1 - 3 l(l + 1) <= 5 n^2 + 1 ; forall eps : bb(Q) ; 4 eps (1 - 4 eps) = 1/4 - 16 (eps - 1/8)^2 ; forall eps : bb(Q) ; 0 <= eps and eps <= 1/4 ==> 4 eps (1 - 4 eps) <= 1/4 ; forall eps : bb(Q) ; 0 <= eps and eps <= 1/4 ==> (4 eps (1 - 4 eps) = 1/4 <=> eps = 1/8)
@basis D.AT.3.1, D.BT.3.2, D.BT.1.1, D.BT.3.3
@math The zig-zag moments satisfy the low identities N_2(2m) = 2^(2m-1) and N_1 = 1, the division-free rigidity ratio N_4(2m) = (4^(m-1) + 1) N_2(2m) for m at least one, and the witness N_4(4) = 40 against N_2(2)^2 = 4. For integers n at least one and l between zero and n minus one, six is at most (n+1)(2n+1), which is at most 5n^2 + 1 - 3l(l+1), which is at most 5n^2 + 1. The lepton price 4 eps (1 - 4 eps) completes the square to 1/4 - 16 (eps - 1/8)^2, is at most 1/4 on the interval from zero to 1/4, and attains 1/4 exactly at eps = 1/8.
@phys The zig-zag fourth-moment rigidity ratio N_4 = (4^(m-1)+1) N_2, the sharp floor-mid fuzziness chain, and the exact lepton-price bound 4 eps (1 - 4 eps) <= 1/4 with the square completion and the maximiser eps = 1/8 are the V1-remainder readouts of the atomic tier; the shares are exact rationals and the integers are exact integer arithmetic.
@proof forall m : NN ; 1 <= m ==> op("zigN")(2, m) = 2^(2 m - 1) and forall m : NN ; op("zigN")(1, m) = 1 and forall m : NN ; 1 <= m ==> op("zigN")(4, m) = (4^(m - 1) + 1) op("zigN")(2, m) | [D.AT.3.1, D.BT.1.1]
@proof op("zigN")(4, 2) = 40 and (op("zigN")(2, 1))^2 = 4 and not (op("zigN")(4, 2) = (op("zigN")(2, 1))^2) | [D.AT.3.1]
@proof forall n, l : ZZ ; 1 <= n and 0 <= l and l <= n - 1 ==> 6 <= (n + 1)(2 n + 1) and (n + 1)(2 n + 1) <= 5 n^2 + 1 - 3 l(l + 1) and 5 n^2 + 1 - 3 l(l + 1) <= 5 n^2 + 1 | [D.AT.3.1, D.BT.1.1]
@proof forall eps : bb(Q) ; 4 eps (1 - 4 eps) = 1/4 - 16 (eps - 1/8)^2 and forall eps : bb(Q) ; 0 <= eps and eps <= 1/4 ==> 4 eps (1 - 4 eps) <= 1/4 and forall eps : bb(Q) ; 0 <= eps and eps <= 1/4 ==> (4 eps (1 - 4 eps) = 1/4 <=> eps = 1/8) | [D.AT.3.1, D.BT.1.1, D.BT.3.2]
@decl Qubiticks.AT3.T_AT3_zig_low
@decl Qubiticks.AT3.T_AT3_zig_ratio
@decl Qubiticks.AT3.T_AT3_zig_witness
@decl Qubiticks.AT3.T_AT3_sharp_floor
@decl Qubiticks.AT3.T_AT3_lept_square
@decl Qubiticks.AT3.T_AT3_lept_bound
@decl Qubiticks.AT3.T_AT3_lept_max

@block T.AT.3.2 | The Width Floor and Graph Handshaking Parity | Theorem | Math
@stmt forall tau : NN ; 3 <= tau ==> op("widthShare")(tau) <= 1/6 ; forall l : [NN] ; (sum_(x in l) x) mod 2 = op("countOdd")(l) mod 2 ; forall l : [NN] ; (sum_(x in l) x) mod 2 = 0 ==> op("countOdd")(l) mod 2 = 0 ; forall l : [NN] ; (sum_(x in l) x) mod 2 = 0 and (forall x : NN ; x in l ==> x = 0 or x = 2 or x = 3) ==> (op("len")([ x : x in l and x = 3 ])) mod 2 = 0
@basis D.AT.3.1, D.BT.1.1
@math For tau at least three the width share one over two tau is at most one sixth. For every list of natural numbers the parity of the degree sum equals the parity of the odd count, so an even degree sum forces an even odd count. If moreover every entry is zero, two or three, the number of valence-three vertices is even: on an even-sum graph the trivalent vertices occur in pairs.
@phys The width-bracket floor 1/(2 tau) <= 1/6 and the graph handshaking parity law (the odd-degree count has the parity of the degree sum, and trivalent vertices on an even-sum graph occur in even number) are the V1-remainder readouts of the atomic tier; the data are exact natural and rational shares.
@proof forall tau : NN ; 3 <= tau ==> op("widthShare")(tau) <= 1/6 | [D.AT.3.1, D.BT.1.1]
@proof forall l : [NN] ; (sum_(x in l) x) mod 2 = op("countOdd")(l) mod 2 | [D.AT.3.1]
@proof forall l : [NN] ; (sum_(x in l) x) mod 2 = 0 ==> op("countOdd")(l) mod 2 = 0 | [D.AT.3.1]
@proof forall l : [NN] ; (sum_(x in l) x) mod 2 = 0 and (forall x : NN ; x in l ==> x = 0 or x = 2 or x = 3) ==> (op("len")([ x : x in l and x = 3 ])) mod 2 = 0 | [D.AT.3.1, D.BT.1.1]
@decl Qubiticks.AT3.T_AT3_width_floor
@decl Qubiticks.AT3.T_AT3_handshaking
@decl Qubiticks.AT3.T_AT3_handshaking_even
@decl Qubiticks.AT3.T_AT3_trivalent_top

@block T.AT.3.3 | The Compressed K4 Tetrahedral Floor Dirac Operator | Theorem | Math
@stmt forall U : op("UnitTransportC"), v, w : [4] ; op("Dfloor")(U)(v, w)^dagger = op("Dfloor")(U)(w, v) ; forall U : op("UnitTransportC"), v, w : [4] ; op("gammaBase") op("Dfloor")(U)(v, w) = -op("Dfloor")(U)(v, w) op("gammaBase") ; forall v : [4] ; op("len")([ w : w in [4] and w != v ]) = 3 ; forall U : op("UnitTransportC"), v : [4] ; op("blockMul")(op("Dfloor")(U), op("Dfloor")(U), v, v) = 3 ; forall U : op("UnitTransportC"), v, z : [4] ; v != z ==> op("blockMul")(op("Dfloor")(U), op("Dfloor")(U), v, z) = op("pathBlock")(U, v, z, 0) + op("pathBlock")(U, v, z, 1) + op("pathBlock")(U, v, z, 2) + op("pathBlock")(U, v, z, 3)
@basis D.AT.3.2, D.AT.3.1, D.BT.3.3, D.BT.1.1
@math The compressed K4 floor Dirac operator is Hermitian blockwise, and every block anticommutes with the fibre chirality sigma_3. Every vertex of K4 has degree three. The square of the floor operator has diagonal blocks three times the 2-by-2 identity, and off the diagonal its (v, z) block is the explicit ordered sum of the four non-backtracking two-path blocks through the four intermediate vertices.
@phys The compressed K4 tetrahedral floor Dirac operator: Hermiticity, chiral anticommutation with the fibre chirality sigma_3, degree three at every vertex, the diagonal Weitzenbock square three times the identity, and the off-diagonal two-path sum are the tetrahedral-floor Dirac readouts of the atomic tier; the entries are exact Gaussian shares.
@proof forall U : op("UnitTransportC"), v, w : [4] ; op("Dfloor")(U)(v, w)^dagger = op("Dfloor")(U)(w, v) | [D.AT.3.2]
@proof forall U : op("UnitTransportC"), v, w : [4] ; op("gammaBase") op("Dfloor")(U)(v, w) = -op("Dfloor")(U)(v, w) op("gammaBase") | [D.AT.3.2, D.BT.3.3]
@proof forall v : [4] ; op("len")([ w : w in [4] and w != v ]) = 3 | [D.AT.3.2, D.BT.1.1]
@proof forall U : op("UnitTransportC"), v : [4] ; op("blockMul")(op("Dfloor")(U), op("Dfloor")(U), v, v) = 3 | [D.AT.3.2, D.BT.3.3]
@proof forall U : op("UnitTransportC"), v, z : [4] ; v != z ==> op("blockMul")(op("Dfloor")(U), op("Dfloor")(U), v, z) = op("pathBlock")(U, v, z, 0) + op("pathBlock")(U, v, z, 1) + op("pathBlock")(U, v, z, 2) + op("pathBlock")(U, v, z, 3) | [D.AT.3.2, D.BT.1.1]
@decl Qubiticks.AT3.T_AT3_dirac_herm
@decl Qubiticks.AT3.T_AT3_dirac_chiral
@decl Qubiticks.AT3.T_AT3_degree3
@decl Qubiticks.AT3.T_AT3_weitzen_square
@decl Qubiticks.AT3.T_AT3_twopath
-/

end AT3

end Qubiticks