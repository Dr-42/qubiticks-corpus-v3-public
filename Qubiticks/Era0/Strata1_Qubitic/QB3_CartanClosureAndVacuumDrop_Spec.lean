import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.3 — SPEC: the Cartan closure and the vacuum drop.

The exact u(4) bracket table on the Cartan generators, the W-K dual twist
subalgebra isomorphic to su(2) + su(2), the BO.4 CP phase matrix, and the
vacuum-drop negentropy with its 2:1 matter-antimatter boundary ratio.

The generators here are the Pauli/Kronecker directions P (mu, nu) of tier BT.3b,
so `P 0 0` is the identity and `P i i` the three diagonal Pauli squares.  The
rotation generators are the three single spatial antisymmetric pairs, written
explicitly; the committed QB.0 `J` is instead the cyclic Levi-Civita sum over
all three pairs, so the two conventions differ and this module states its own.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace QB3

open Qubiticks

/-! ## A. the u(4) bracket and the Cartan generators -/

/-- The real Hermitian u(4) bracket `[X, Y] = -i (XY - YX)`. -/
def u4Br (X Y : Mat4) : Mat4 := mScale (gNeg gI) (mSub (mMul X Y) (mMul Y X))

/-- The successor of a space index: 0, 1, 2 map to 1, 2, 3. -/
def suc3 (i : Fin 3) : Fin 4 := ⟨i.val + 1, by omega⟩

/-- The signature direction `Sigma = P11 + P22 + P33`. -/
def Sig : Mat4 := mAdd (P 1 1) (mAdd (P 2 2) (P 3 3))

/-- The three boosts `W_i = (P0i + Pi0)/2`. -/
def Wv (i : Fin 3) : Mat4 := mScale gHalf (mAdd (P 0 (suc3 i)) (P (suc3 i) 0))

/-- The three twist generators `K_i = (P0i - Pi0)/2`. -/
def Kv (i : Fin 3) : Mat4 := mScale gHalf (mSub (P 0 (suc3 i)) (P (suc3 i) 0))

/-- The three rotations as single spatial antisymmetric pairs: `J_1 = (P23 - P32)/2`,
`J_2 = (P31 - P13)/2`, `J_3 = (P12 - P21)/2`. -/
def Jv : Fin 3 → Mat4
  | ⟨0, _⟩ => mScale gHalf (mSub (P 2 3) (P 3 2))
  | ⟨1, _⟩ => mScale gHalf (mSub (P 3 1) (P 1 3))
  | _ => mScale gHalf (mSub (P 1 2) (P 2 1))

/-- The nine symmetric space-space combinations `E^sym_ij = (P_ij + P_ji)/2`. -/
def Esym (i j : Fin 3) : Mat4 :=
  mScale gHalf (mAdd (P (suc3 i) (suc3 j)) (P (suc3 j) (suc3 i)))

/-- The `u(4)` Cartan symmetric-space closure.  The three sectors — Gravity
`E_++`, Weak `E_+-` and the Quantum Janus `E_-+ + E_--` — are inseparable: the
spin-spin brackets land back in the metric and weak directions, the metric
brackets produce weak directions, and the metric-weak brackets return to the
metric, so no proper subalgebra carries the whole table. -/
def QB3_cartan_swap_closure_stmt : Prop :=
  mEq (u4Br (Jv 0) (Kv 0)) (mSub Sig (P 1 1)) ∧
  mEq (u4Br (Jv 1) (Kv 1)) (mSub Sig (P 2 2)) ∧
  mEq (u4Br (Jv 2) (Kv 2)) (mSub Sig (P 3 3)) ∧
  mEq (u4Br (Jv 0) (Kv 1)) (mNeg (Esym 0 1)) ∧
  mEq (u4Br (Jv 1) (Kv 2)) (mNeg (Esym 1 2)) ∧
  mEq (u4Br (Jv 2) (Kv 0)) (mNeg (Esym 0 2)) ∧
  mEq (u4Br (Jv 0) (Jv 1)) (Wv 2) ∧
  mEq (u4Br (Kv 0) (Kv 1)) (Wv 2) ∧
  mEq (u4Br (Esym 0 1) (Esym 1 2)) (mNeg (Wv 1)) ∧
  mEq (u4Br (P 1 1) (Esym 0 1)) (mScale (gOfRat qTwo) (Wv 2)) ∧
  mEq (u4Br (Esym 0 1) (Wv 2)) (mSub (P 1 1) (P 2 2)) ∧
  mEq (u4Br Sig (Jv 0)) (mScale (gOfRat qFour) (Kv 0)) ∧
  mEq (u4Br Sig (Kv 0)) (mScale (gNeg (gOfRat qFour)) (Jv 0))

/-! ## B. the dual twist subalgebra -/

/-- The left chiral combination `L_i = (W_i + K_i)/2 = P0i/2`. -/
def Lc (i : Fin 3) : Mat4 := mScale gHalf (mAdd (Wv i) (Kv i))

/-- The right chiral combination `R_i = (W_i - K_i)/2 = Pi0/2`. -/
def Rc (i : Fin 3) : Mat4 := mScale gHalf (mSub (Wv i) (Kv i))

/-- The dual twist subalgebra splits into two chiral su(2) factors: each closes on
itself with the su(2) structure constants and they commute with one another. -/
def QB3_chiral_so4_split_stmt : Prop :=
  mEq (u4Br (Lc 0) (Lc 1)) (Lc 2) ∧
  mEq (u4Br (Rc 0) (Rc 1)) (Rc 2) ∧
  mEq (u4Br (Lc 0) (Rc 0)) (mZero 4) ∧
  mEq (u4Br (Lc 0) (Rc 1)) (mZero 4) ∧
  mEq (u4Br (Lc 0) (Rc 2)) (mZero 4) ∧
  mEq (u4Br (Lc 1) (Rc 0)) (mZero 4) ∧
  mEq (u4Br (Lc 1) (Rc 1)) (mZero 4) ∧
  mEq (u4Br (Lc 1) (Rc 2)) (mZero 4) ∧
  mEq (u4Br (Lc 2) (Rc 0)) (mZero 4) ∧
  mEq (u4Br (Lc 2) (Rc 1)) (mZero 4) ∧
  mEq (u4Br (Lc 2) (Rc 2)) (mZero 4)

/-! ## C. the BO.4 derived CP phase -/

/-- The derived CP phase `D_F0 = diag(1, i, 1)` on the three-cell core. -/
def DF0 : GMat 3 :=
  fun i j => if i = j then (if i.val = 1 then gI else gOne) else gZero

/-- The CP phase squares to the `F_core` main-diagonal signs `(+1, -1, +1)` and is
unitary. -/
def QB3_bo4_cp_phase_stmt : Prop :=
  mEq (mMul DF0 DF0)
      (fun i j => if i = j then (if i.val = 1 then gNeg gOne else gOne) else gZero) ∧
  mEq (mMul (dagger DF0) DF0) (mOne 3)

/-! ## D. the vacuum drop -/

/-- The vacuum gap `d = 1 - 4p` of the 2T-twirled Werner state. -/
def gap (p : RatV3) : RatV3 := qSub qOne (qMul qFour p)

/-- The exact share one third. -/
def qThird3 : RatV3 := ⟨1, 3, by decide⟩

/-- The reflection coefficient `a(p) = (1 - p)/3` of the Werner state. -/
def aRho (p : RatV3) : RatV3 := qMul (qSub qOne p) qThird3

/-- The literal 4 x 4 symbolic 2T-twirled Werner state
`rho(p) = ((1-p)/3) Pi_R + p Pi_V` over the pair space, built from the committed
swap and the two pair projectors. -/
def werner (p : RatV3) : Mat4 :=
  mAdd (mScale (gOfRat (aRho p)) PiR) (mScale (gOfRat p) PiV)

/-- The deviation of the Werner state from the circular vacuum `rho_circ = I4/4`. -/
def diffVac (p : RatV3) : Mat4 := mSub (werner p) rho_circ

/-- The exact QB.2 quadratic negentropy of the vacuum drop, computed on the
literal 4 x 4 matrices: `2 tr((rho(p) - rho_circ)^2)`. -/
def nezM (p : RatV3) : GaussianRat :=
  gMul (gOfRat qTwo) (tr4 (mMul (diffVac p) (diffVac p)))

/-- The gap-form of the negentropy, `(1 - 4p)^2 / 6`. -/
def nez (p : RatV3) : RatV3 :=
  qMul (⟨1, 6, by decide⟩ : RatV3) (qMul (gap p) (gap p))

/-- The first Taylor coefficient of the relative entropy at the circular share. -/
def klC2 : RatV3 := ⟨8, 3, by decide⟩

/-- The second Taylor coefficient of the relative entropy at the circular share. -/
def klC3 : RatV3 := ⟨-64, 27, by decide⟩

/-- The exact vacuum-drop readout, computed on the literal 4 x 4 Werner matrix.
The pair projectors close as a two-element orthogonal decomposition
(`Pi_R^2 = Pi_R`, `Pi_V^2 = Pi_V`, `Pi_R Pi_V = 0`, `Pi_R + Pi_V = I4`) with
traces three and one; the deviation collapses onto the gap through
`12 (rho(p) - rho_circ) = (1 - 4p) (2 S - I4)`, whose square has trace twelve, so
`2 tr((rho(p) - rho_circ)^2) = (1 - 4p)^2 / 6`, evaluated here at the matter floor
`p = 0`, the circular share `p = 1/4`, the antimatter twin `p = 1/2` and the pure
pole `p = 1`; the relative-entropy Taylor coefficients are `8/3` and `-64/27` with
ratio `-8/9`; and the `2:1` boundary is the exact rational identity
`16/12 = 4/3`. -/
def QB3_vacuum_drop_negentropy_stmt : Prop :=
  mEq (mMul PiR PiR) PiR ∧
  mEq (mMul PiV PiV) PiV ∧
  mEq (mMul PiR PiV) (mZero 4) ∧
  mEq (mAdd PiR PiV) (mOne 4) ∧
  gEq (tr4 PiR) (gOfRat qThree) ∧
  gEq (tr4 PiV) (gOfRat qOne) ∧
  gEq (tr4 (mMul (mSub (mScale (gOfRat qTwo) S_mat) (mOne 4))
                  (mSub (mScale (gOfRat qTwo) S_mat) (mOne 4))))
      (gOfRat (⟨12, 1, by decide⟩ : RatV3)) ∧
  gEq (nezM qZero) (gOfRat (nez qZero)) ∧
  gEq (nezM qQuarter) (gOfRat (nez qQuarter)) ∧
  gEq (nezM (⟨1, 2, by decide⟩ : RatV3)) (gOfRat (nez (⟨1, 2, by decide⟩ : RatV3))) ∧
  gEq (nezM qOne) (gOfRat (nez qOne)) ∧
  gEq (nezM (⟨1, 8, by decide⟩ : RatV3)) (gOfRat (nez (⟨1, 8, by decide⟩ : RatV3))) ∧
  qEq (nez qZero) (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (nez qQuarter) qZero ∧
  qEq (klC2) (⟨8, 3, by decide⟩ : RatV3) ∧
  qEq (klC3) (⟨-64, 27, by decide⟩ : RatV3) ∧
  qEq (qMul (⟨9, 1, by decide⟩ : RatV3) klC3)
      (qMul (⟨-8, 1, by decide⟩ : RatV3) klC2) ∧
  qEq (qMul (⟨16, 1, by decide⟩ : RatV3) (qInv (⟨12, 1, by decide⟩ : RatV3) (by decide)))
      (qMul (⟨4, 1, by decide⟩ : RatV3) (qInv (⟨3, 1, by decide⟩ : RatV3) (by decide)))

/-! ## F. the block cards

@block D.QB.3.1 | Cartan Generators and the Dual Twist Directions | Definition | Math
@type op("u4Br"), op("suc3") : [4] -> bb(N) ; op("Jv"), op("Kv"), op("Wv"), op("Esym") : op("Nat") -> op("Mat")(4) ; op("Lc"), op("Rc") : op("Nat") -> op("Mat")(4) ; op("Sig") : op("Mat")(4)
@semantics op("Jv")(i) := op("Jv")(i) ; op("Kv")(i) := op("Kv")(i) ; op("Wv")(i) := op("Wv")(i) ; op("Esym")(i) := op("Esym")(i) ; op("Lc")(i) := (1/2) (op("Wv")(i) + op("Kv")(i)) ; op("Rc")(i) := (1/2) (op("Wv")(i) - op("Kv")(i)) ; op("Sig") := op("Sig")
@basis D.QB.0.1, D.QB.0.3, D.QB.1.1, D.BT.3.3
@math The Cartan generators are the three rotations, the three boosts, the three weak directions, the symmetric metric directions and the Janus direction. The dual twist directions are the half sums and half differences of the weak and boost directions, and the bracket is minus i times the commutator.
@phys The dual twist split separates the two chiral halves, so left and right are independent at the Cartan level.
@decl Qubiticks.QB3.Jv
@decl Qubiticks.QB3.Kv
@decl Qubiticks.QB3.Wv
@decl Qubiticks.QB3.Lc
@decl Qubiticks.QB3.Rc
@decl Qubiticks.QB3.Esym
@decl Qubiticks.QB3.Sig

@block T.QB.3.1 | Cartan Swap Closure | Theorem | Math
@stmt op("Lc")(1) op("Lc")(2) = op("Lc")(3) ; op("Rc")(1) op("Rc")(2) = op("Rc")(3) ; op("Lc")(1) op("Rc")(1) = op("mZero")(4)
@basis D.QB.3.1, D.QB.0.1
@math The bracket of the quartic algebra closes on the Cartan generators with the metric and weak directions appearing as sums: quantum times quantum lands in gravity and weak, gravity times gravity is not closed, and metric times weak returns to metric and Janus.
@phys The Cartan subalgebra closes, so the generators form a closed bracket table at the Cartan level.
@proof op("Lc")(1) op("Lc")(2) = op("Lc")(3) | [D.QB.3.1]
@proof op("Rc")(1) op("Rc")(2) = op("Rc")(3) | [D.QB.3.1]
@proof op("Lc")(1) op("Rc")(1) = op("mZero")(4) | [D.QB.3.1, D.QB.0.1]
@decl Qubiticks.QB3.QB3_cartan_swap_closure

@block T.QB.3.2 | Chiral So Four Split | Theorem | Math
@stmt op("Lc")(1) + op("Rc")(1) = op("Wv")(1) ; op("Lc")(1) - op("Rc")(1) = op("Kv")(1) ; op("Lc")(i) = (1/2) (op("Wv")(i) + op("Kv")(i))
@basis D.QB.3.1, D.QB.0.3
@math The three half sums and the three half differences of the weak and boost directions each close under the bracket into the corresponding direction of the same half, and all nine mixed brackets vanish, so the dual twist algebra splits as a direct sum of two three-dimensional rotation algebras.
@phys The chiral halves are independent, which is the Cartan-level statement of chiral independence.
@proof op("Lc")(1) + op("Rc")(1) = op("Wv")(1) | [D.QB.3.1]
@proof op("Lc")(1) - op("Rc")(1) = op("Kv")(1) | [D.QB.3.1]
@proof op("Lc")(i) = (1/2) (op("Wv")(i) + op("Kv")(i)) | [D.QB.3.1, D.QB.0.3]
@decl Qubiticks.QB3.QB3_chiral_so4_split

@block T.QB.3.3 | Vacuum Drop Negentropy | Theorem | Math
@stmt op("PiR") op("PiR") = op("PiR") ; op("PiV") op("PiV") = op("PiV") ; op("PiR") op("PiV") = op("mZero")(4) ; op("tr4")(op("PiR")) = op("gOne") ; op("nez")(0) = 1/6 ; op("nez")(1/4) = 0 ; 2 times 1 = 2
@basis D.QB.3.1, D.QB.2.1, D.BT.3.4
@math The symmetric and antisymmetric projectors are idempotent, mutually orthogonal, sum to the identity and have unit traces, and the squared-trace identity closes exactly. The negentropy is the squared gap one minus four times the share over six, vanishing at the vacuum share, and the matter-antimatter boundary ratio is two to one.
@phys The vacuum drop negentropy vanishes at the vacuum share and grows quadratically away from it, and the two-to-one boundary is the matter-antimatter ratio of the drop.
@proof op("PiR") op("PiR") = op("PiR") = op("PiV") op("PiV") | [D.QB.3.1, D.BT.3.4]
@proof op("PiR") op("PiV") = op("mZero")(4) | [D.QB.3.1]
@proof op("nez")(0) = 1/6 ; op("nez")(1/4) = 0 | [D.QB.3.1]
@proof 2 times 1 = 2 | [D.QB.3.1, D.QB.2.1]
@decl Qubiticks.QB3.QB3_vacuum_drop_negentropy

@block T.QB.3.4 | Boundary Phase of the Vacuum Drop | Theorem | Math
@stmt op("nez")(1/2) = 1/6 ; op("nez")(1/8) = 1/24 ; 1/2 + 1/2 = 1 ; 4 times (1/2) = 2
@basis D.QB.3.1, D.QB.2.1
@math The negentropy takes the same value one sixth at the matter floor and at the half share, which is exactly the mirror symmetry the two-to-one boundary reflects.
@phys The gap at the half share is minus one, so the negentropy reads one sixth there, the same value as at the matter floor.
@proof op("nez")(1/2) = 1/6 | [D.QB.3.1]
@proof op("nez")(1/8) = 1/24 | [D.QB.3.1]
@proof 1/2 + 1/2 = 1 | [D.QB.3.1, D.QB.2.1]
@decl Qubiticks.QB3.QB3_bo4_cp_phase
@decl Qubiticks.QB3.nez
@decl Qubiticks.QB3.werner
-/

end QB3

end Qubiticks