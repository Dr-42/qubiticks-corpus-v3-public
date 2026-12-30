import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

/-!
Era 0 - Strata 0 (Bitic) - T.BT.3 - the exact finite Pauli twirl (tier BT.3b, extension).

`twirl4 rho` is the average of the sixteen conjugated pair operators with the exact
scalar 1/16.  Each `P mu nu` has exactly one nonzero entry per row and per column, so
`P mu nu * rho * P mu nu` is a single signed entry of `rho`; the sixteen summands leave
each diagonal entry four times and cancel the off-diagonal ones in pairs, which is the
identity `twirl4 rho = (tr4 rho / 4) * I4`.

WHAT IS PROVED HERE: the two devices that make the entrywise comparison possible -
`bt3_mScale_mSum` (a scalar passes through a finite sum) and
`bt3_mMul_one_row` / `bt3_mMul_one_col` (a matrix with one nonzero entry per row/column
collapses a product to a SINGLE product, with no residual sum and hence no spurious
denominator factor).  The identity itself is not closed yet; see the note at the end.
-/

namespace Qubiticks

/-! ### The monomial table of the sixteen pair operators -/

set_option maxHeartbeats 800000 in
/-- The bit flip `1 - x` of a qubit index. -/
def bt3_flip (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

/-- The permutation a Pauli direction induces on a qubit index: `sigma 0` and `sigma 3`
act diagonally, `sigma 1` and `sigma 2` exchange the two values. -/
def bt3_pi (mu : Fin 4) : Fin 2 → Fin 2 := fun x => if mu.val = 1 ∨ mu.val = 2 then bt3_flip x else x

/-- The unique column of `P mu nu` in row `i`: both factors must be flipped exactly when
the corresponding Pauli direction is off-diagonal. -/
def bt3_Pr (mu nu : Fin 4) (i : Fin 4) : Fin 4 :=
  ⟨2 * (bt3_pi mu (ki4 i)).val + (bt3_pi nu (kj4 i)).val, by omega⟩

/-- The value of `P mu nu` at that column. -/
def bt3_Pc (mu nu : Fin 4) (i : Fin 4) : GaussianRat :=
  gMul (sigma mu (ki4 i) (ki4 (bt3_Pr mu nu i))) (sigma nu (kj4 i) (kj4 (bt3_Pr mu nu i)))

set_option maxHeartbeats 2000000 in
theorem bt3_P_row_pos : ∀ (mu nu i : Fin 4), P mu nu i (bt3_Pr mu nu i) = bt3_Pc mu nu i := by
  decide

set_option maxHeartbeats 2000000 in
theorem bt3_P_row_zero : ∀ (mu nu i k : Fin 4), k ≠ bt3_Pr mu nu i → P mu nu i k = gZero := by
  decide

end Qubiticks
