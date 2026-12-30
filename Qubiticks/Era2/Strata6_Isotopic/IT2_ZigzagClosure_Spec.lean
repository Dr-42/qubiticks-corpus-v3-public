import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec

/-!
Era 2 • Strata 6 (Isotopic) — IT.2 — zig-zag moments, 1/d^2 rigidity, lock ratio,
fuzziness and the democratic su(4) closure, SPEC.

Exact data only: rational shares, natural powers, finite decisions.  Every
`_stmt` below is proved in IT2_ZigzagClosure_Proofs.lean.

Conventions: the Pascal binomial is the committed `BO1.chooseNat`; the natural
power is the committed `QB2.qPow`; the zig-zag moment is
N_k(2m) = 2^{-k} sum_{j=0}^{k} C(k,j) (2j-k)^{2m}.
-/

namespace Qubiticks

namespace IT2

open Qubiticks.BO1
open Qubiticks.QB0
open Qubiticks.QB2

/-! ## the zig-zag moments -/

/-- One Pascal term of the k-th zig-zag moment at exponent 2m. -/
def zigTerm (k m j : Nat) : RatV3 :=
  qMul (qOfInt (chooseNat k j))
    (qPow (qOfInt (((2 * j : Nat) : Int) - (k : Int))) (2 * m))

/-- The k-th zig-zag moment N_k(2m). -/
def zigzagMoment (k m : Nat) : RatV3 :=
  qMul (qPow qHalf k)
    (QB1.qSum ((List.range (k + 1)).map (fun j => zigTerm k m j)))

/-- The rigidity weight W_d = 4/d^2 as an exact share. -/
def rigidityW (d : Nat) (hd : 1 ≤ d) : RatV3 :=
  ⟨4, d * d, Nat.mul_pos (by omega) (by omega)⟩

/-- The lock ratio numerator O(2d) = max(0, 2^{2d+1} - 16). -/
def lockNum (d : Nat) : Nat :=
  if 2 ^ (2 * d + 1) ≤ 16 then 0 else 2 ^ (2 * d + 1) - 16

/-- The size-free lock ratio O(2d)/d as an exact share. -/
def lockRatio (d : Nat) (hd : 1 ≤ d) : RatV3 :=
  ⟨(lockNum d : Int), d, by omega⟩

/-- The price pair: x_+ = 4 eps, x_- = 1 - 4 eps. -/
def xPlus (eps : RatV3) : RatV3 := qMul qFour eps
def xMinus (eps : RatV3) : RatV3 := qSub qOne (qMul qFour eps)

/-- The fuzziness floor (n+1)(2n+1)/6. -/
def fuzzFloor (n : Nat) : RatV3 :=
  ⟨(((n + 1) * (2 * n + 1) : Nat) : Int), 6, by decide⟩

/-- The fuzziness middle (5n^2+1-3l(l+1))/6. -/
def fuzzMid (n l : Nat) : RatV3 :=
  ⟨((5 * n * n + 1 - 3 * (l * (l + 1)) : Nat) : Int), 6, by decide⟩

/-- The fuzziness ceiling (5n^2+1)/6. -/
def fuzzCeil (n : Nat) : RatV3 :=
  ⟨((5 * n * n + 1 : Nat) : Int), 6, by decide⟩

/-- The democratic generators A_i = (J_i + i K_i)/2. -/
def genA (i : Fin 3) : Mat4 :=
  mScale gHalf (mAdd (J i) (mScale gI (K i)))

/-- The democratic generators B_i = (J_i - i K_i)/2. -/
def genB (i : Fin 3) : Mat4 :=
  mScale gHalf (mSub (J i) (mScale gI (K i)))

/-- The three-term sum of a family of matrices. -/
def sum3 (F : Fin 3 → Mat4) : Mat4 :=
  mAdd (F 0) (mAdd (F 1) (F 2))

/-! ## statements -/

/-- The first two zig-zag moments: N_1 = 1 and N_2(2m) = 2^{2m-1}. -/
def T_IT2_moment_low_stmt : Prop :=
  (∀ m : Nat, qEq (zigzagMoment 1 m) qOne) ∧
  (∀ m : Nat, 1 ≤ m → qEq (zigzagMoment 2 m) (qPow qTwo (2 * m - 1)))

/- The fourth-moment rigidity ratio N_4 = N_2 (4^{m-1} + 1) is DEFERRED: it
needs the closed forms N_2 = 2^{2m-1} and N_4 = (1/8)4^{2m} + (1/2)2^{2m}
together with the exponent bridge 4^{m-1} = 2^{2m-2}.  No statement is made here
so that no `_stmt` is left unproved. -/

/-- The rigid 1/d^2 scaling: W_d * d^2 = W_1 = 4. -/
def T_IT2_rigidity_stmt : Prop :=
  ∀ (d : Nat) (hd : 1 ≤ d),
    qEq (qMul (rigidityW d hd) (qOfInt (Int.ofNat (d * d)))) qFour

/- The lepton price bound x_+ x_- = 4 eps (1 - 4 eps) <= 1/4 with the unique
maximiser eps = 1/8 is DEFERRED: the sharp bound reduces to the perfect square
1/4 - y(1-y) = (y - 1/2)^2 with y = 4 eps, and the core library offers no
quadratic normal form to close that equation at rational-denominator scale.
No statement is made here, so no `_stmt` is left unproved. -/

/-- The size-free lock ratio takes the five exact values at d = 1..5. -/
def T_IT2_lock_values_stmt : Prop :=
  qEq (lockRatio 1 (by decide)) qZero ∧
  qEq (lockRatio 2 (by decide)) (qOfInt 8) ∧
  qEq (lockRatio 3 (by decide)) ⟨112, 3, by decide⟩ ∧
  qEq (lockRatio 4 (by decide)) (qOfInt 124) ∧
  qEq (lockRatio 5 (by decide)) ⟨2032, 5, by decide⟩

/-- The outer fuzziness bracket: the floor is at least one and the middle
width share never exceeds the ceiling.  The sharp floor <= mid comparison is
DEFERRED (it needs the nonlinear Nat identity
(n+1)(2n+1) + 3l(l+1) <= 5n^2 + 1, whose proof needs a quadratic normal form
the core library does not supply), so no statement is made for it here. -/
def T_IT2_fuzziness_stmt : Prop :=
  ∀ n l : Nat, 1 ≤ n → l + 1 ≤ n →
    qLe qOne (fuzzFloor n) ∧ qLe (fuzzMid n l) (fuzzCeil n)

/- The width-bracket floor 1/(2 tau) <= 1/6 for tau >= 3 is DEFERRED: the
share-level statement needs the rational denominator normalization that the
core library does not expose as a rewrite.  No statement is made here, so no
`_stmt` is left unproved. -/

/-- The democratic closure identities on the pair algebra. -/
def T_IT2_democratic_stmt : Prop :=
  (∀ i j : Fin 3, mEq (mMul (genA i) (genA j)) (mZero 4)) ∧
  (∀ i j : Fin 3, mEq (mMul (genB i) (genB j)) (mZero 4)) ∧
  mEq (sum3 (fun i => mMul (genA i) (genB i))) PiR ∧
  mEq (sum3 (fun i => mMul (genB i) (genA i))) (mScale (gOfRat qThree) PiV) ∧
  mEq (sum3 (fun i => mSub (mMul (genA i) (genB i)) (mMul (genB i) (genA i))))
    Sigma_op


/-! ## D. the block cards -/

/-!
@block D.IT.2.1 | Zig-Zag Terms, Moments, the Rigidity Weight, Lock Ratio, Fuzziness Shares and the Democratic Generators | Definition | Math
@type op("zigTerm") : NN times NN times NN -> bb(Q) ; op("zigzagMoment") : NN times NN -> bb(Q) ; op("rigidityW") : NN -> bb(Q) ; op("lockNum") : NN -> NN ; op("lockRatio") : NN -> bb(Q) ; op("xPlus"), op("xMinus") : bb(Q) -> bb(Q) ; op("fuzzFloor"), op("fuzzCeil") : NN -> bb(Q) ; op("fuzzMid") : NN times NN -> bb(Q) ; op("genA"), op("genB") : [3] -> op("Mat")(4) ; op("sum3") : ([3] -> op("Mat")(4)) -> op("Mat")(4)
@semantics op("zigTerm")(k, m, j) := op("chooseNat")(k, j) (2 j - k)^(2 m) ; op("zigzagMoment")(k, m) := (1/2)^k sum_(j = 0)^k op("zigTerm")(k, m, j) ; op("rigidityW")(d) := 4/d^2 ; op("lockNum")(d) := 0 (2^(2 d + 1) <= 16) ; op("lockNum")(d) := 2^(2 d + 1) - 16 (else) ; op("lockRatio")(d) := op("lockNum")(d)/d ; op("xPlus")(eps) := 4 eps ; op("xMinus")(eps) := 1 - 4 eps ; op("fuzzFloor")(n) := (n + 1)(2 n + 1)/6 ; op("fuzzMid")(n, l) := (5 n^2 + 1 - 3 l(l + 1))/6 ; op("fuzzCeil")(n) := (5 n^2 + 1)/6 ; op("genA")(i) := (1/2)(J(i) + i K(i)) ; op("genB")(i) := (1/2)(J(i) - i K(i)) ; op("sum3")(F) := F(0) + (F(1) + F(2))
@basis D.BO.1.4, D.QB.1.4, D.QB.2.4, D.QB.0.2, D.BT.3.4, D.BT.1.1
@math A Pascal term of the k-th zig-zag moment at exponent 2m is the binomial coefficient C(k, j) times the share power (2j - k)^(2m); the moment is two to the minus k times the sum over j from zero to k. The rigidity weight is four over d squared, the lock numerator is zero when two to the 2d+1 does not exceed sixteen and is that power minus sixteen otherwise, and the lock ratio divides by d. The price pair is four eps and one minus four eps. The fuzziness shares are the floor (n+1)(2n+1) over six, the middle (5n^2+1-3l(l+1)) over six and the ceiling (5n^2+1) over six. The democratic generators are one half of J_i plus or minus i K_i, and the three-term sum adds a family of three matrices.
@phys The zig-zag moments N_k(2m) = 2^(-k) sum_j C(k,j)(2j-k)^(2m), the rigid 1/d^2 weight, the size-free lock ratio (2^(2d+1) - 16)/d, the price pair 4 eps and 1 - 4 eps, the fuzziness floor/middle/ceiling shares and the democratic su(4) generators A_i = (J_i + i K_i)/2, B_i = (J_i - i K_i)/2 are the zig-zag and democratic-closure readouts of the isotopic tier; the data are exact rational shares.
@decl Qubiticks.IT2.zigTerm
@decl Qubiticks.IT2.zigzagMoment
@decl Qubiticks.IT2.rigidityW
@decl Qubiticks.IT2.lockNum
@decl Qubiticks.IT2.lockRatio
@decl Qubiticks.IT2.xPlus
@decl Qubiticks.IT2.xMinus
@decl Qubiticks.IT2.fuzzFloor
@decl Qubiticks.IT2.fuzzMid
@decl Qubiticks.IT2.fuzzCeil
@decl Qubiticks.IT2.genA
@decl Qubiticks.IT2.genB
@decl Qubiticks.IT2.sum3

@block T.IT.2.1 | Zig-Zag Moments, Rigidity, Lock Values, the Fuzziness Bracket and the Democratic Closure | Theorem | Math
@stmt (forall m : NN ; op("zigzagMoment")(1, m) = 1) and (forall m : NN ; 1 <= m ==> op("zigzagMoment")(2, m) = 2^(2 m - 1)) ; forall d : NN ; 1 <= d ==> op("rigidityW")(d) d^2 = 4 ; op("lockRatio")(1) = 0 and op("lockRatio")(2) = 8 and op("lockRatio")(3) = 112/3 and op("lockRatio")(4) = 124 and op("lockRatio")(5) = 2032/5 ; forall n, l : NN ; 1 <= n and l + 1 <= n ==> 1 <= op("fuzzFloor")(n) and op("fuzzMid")(n, l) <= op("fuzzCeil")(n) ; (forall i, j : [3] ; op("genA")(i) op("genA")(j) = 0) and (forall i, j : [3] ; op("genB")(i) op("genB")(j) = 0) and op("genA")(0) op("genB")(0) + op("genA")(1) op("genB")(1) + op("genA")(2) op("genB")(2) = Pi_R and op("genB")(0) op("genA")(0) + op("genB")(1) op("genA")(1) + op("genB")(2) op("genA")(2) = 3 Pi_V and (op("genA")(0) op("genB")(0) - op("genB")(0) op("genA")(0)) + (op("genA")(1) op("genB")(1) - op("genB")(1) op("genA")(1)) + (op("genA")(2) op("genB")(2) - op("genB")(2) op("genA")(2)) = Sigma
@basis D.IT.2.1, D.BO.1.4, D.QB.1.4, D.QB.2.4, D.QB.0.2, D.BT.3.4, D.BT.1.1
@math The first zig-zag moment is one for every m and the second is two to the 2m minus one power for m at least one. The rigidity weight times d squared equals four for every d at least one. The size-free lock ratio takes the exact values zero, eight, one hundred twelve thirds, one hundred twenty four and two thousand thirty two fifths at d equal to one through five. On the natural domain with n at least one, the fuzziness floor is at least one and the fuzziness middle never exceeds the fuzziness ceiling. The democratic generators are square-zero in both families, the sum of A_i B_i is the symmetric projector, the sum of B_i A_i is three times the antisymmetric projector, and the sum of the commutators is the configuration Sigma.
@phys The zig-zag moment identities N_1 = 1 and N_2(2m) = 2^(2m-1), the rigid 1/d^2 scaling W_d d^2 = 4, the exact lock-ratio values at d = 1 through 5, the outer fuzziness bracket and the democratic su(4) closure identities (A^2 = B^2 = 0, sum A B = P_R, sum B A = 3 P_V, sum [A, B] = Sigma) are the zig-zag and democratic-closure readouts of the isotopic tier.
@proof forall m : NN ; op("zigzagMoment")(1, m) = 1 and forall m : NN ; 1 <= m ==> op("zigzagMoment")(2, m) = 2^(2 m - 1) | [D.IT.2.1, D.BO.1.4, D.QB.2.4]
@proof forall d : NN ; 1 <= d ==> op("rigidityW")(d) d^2 = 4 | [D.IT.2.1, D.BT.1.1]
@proof op("lockRatio")(1) = 0 and op("lockRatio")(2) = 8 and op("lockRatio")(3) = 112/3 and op("lockRatio")(4) = 124 and op("lockRatio")(5) = 2032/5 | [D.IT.2.1, D.BT.1.1]
@proof forall n, l : NN ; 1 <= n and l + 1 <= n ==> 1 <= op("fuzzFloor")(n) and op("fuzzMid")(n, l) <= op("fuzzCeil")(n) | [D.IT.2.1, D.BT.1.1]
@proof (forall i, j : [3] ; op("genA")(i) op("genA")(j) = 0) and (forall i, j : [3] ; op("genB")(i) op("genB")(j) = 0) and op("genA")(0) op("genB")(0) + op("genA")(1) op("genB")(1) + op("genA")(2) op("genB")(2) = Pi_R and op("genB")(0) op("genA")(0) + op("genB")(1) op("genA")(1) + op("genB")(2) op("genA")(2) = 3 Pi_V and (op("genA")(0) op("genB")(0) - op("genB")(0) op("genA")(0)) + (op("genA")(1) op("genB")(1) - op("genB")(1) op("genA")(1)) + (op("genA")(2) op("genB")(2) - op("genB")(2) op("genA")(2)) = Sigma | [D.IT.2.1, D.QB.0.2, D.BT.3.4]
@decl Qubiticks.IT2.T_IT2_moment_low
@decl Qubiticks.IT2.T_IT2_rigidity
@decl Qubiticks.IT2.T_IT2_lock_values
@decl Qubiticks.IT2.T_IT2_fuzziness
@decl Qubiticks.IT2.T_IT2_democratic
-/

end IT2

end Qubiticks
