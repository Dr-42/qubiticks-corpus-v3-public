import Qubiticks.Era0.Strata0_Bitic.BT3b_Ext_Twirl

/-!
Era 0 - Strata 0 (Bitic) - T.BT.3.3: the finite Pauli twirl.

Each pair operator is a monomial matrix: one nonzero entry in every row and every
column.  A conjugated term therefore has exactly one surviving entry, and the
sixteen surviving shares regroup into four copies of the trace, after which the
exact scalar 1/16 turns 4 tr rho into tr rho / 4.
-/

namespace Qubiticks

set_option maxHeartbeats 200000 in
/-- A genuine equality of Gaussian rationals is a Gaussian equality. -/
theorem bt3_gEq_of_eq {z w : GaussianRat} (h : z = w) : gEq z w := by
  rw [h]
  exact bt3_gEq_refl _

/-- The value of the one nonzero entry of `P mu nu` in the column `j`, in the
shape the column device consumes. -/
def bt3_PcT (mu nu : Fin 4) (j : Fin 4) : GaussianRat :=
  gMul (sigma mu (ki4 (bt3_Pr mu nu j)) (ki4 j)) (sigma nu (kj4 (bt3_Pr mu nu j)) (kj4 j))

set_option maxHeartbeats 2000000 in
/-- The monomial column of `P mu nu`.  The transpose of sigma 2 is minus sigma 2, so
the column value is the row value up to sign; the sign is carried by `bt3_PcT`. -/
theorem bt3_P_col_pos : ∀ (mu nu j : Fin 4), P mu nu (bt3_Pr mu nu j) j = bt3_PcT mu nu j := by
  decide

set_option maxHeartbeats 2000000 in
/-- Every other entry of the column `j` of `P mu nu` vanishes. -/
theorem bt3_P_col_zero : ∀ (mu nu k j : Fin 4), k ≠ bt3_Pr mu nu j → P mu nu k j = gZero := by
  decide

set_option maxHeartbeats 800000 in
/-- The one surviving entry of a conjugated pair operator: the row device kills the left
factor and the column device kills the right one, leaving the two signs around the single
share `rho (Pr i) (Pr j)`. -/
theorem bt3_term_T (rho : Mat4) (mu nu i j : Fin 4) :
    gEq (mMul (mMul (P mu nu) rho) (P mu nu) i j)
      (gMul (gMul (bt3_Pc mu nu i) (bt3_PcT mu nu j))
        (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j))) := by
  refine bt3_gEq_trans
    (bt3_mMul_one_col (mMul (P mu nu) rho) (P mu nu) i j (bt3_Pr mu nu j) (bt3_PcT mu nu j)
      (bt3_gEq_of_eq (bt3_P_col_pos mu nu j))
      (fun l hl => bt3_gEq_of_eq (bt3_P_col_zero mu nu l j hl))) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr
      (bt3_mMul_one_row (P mu nu) rho i (bt3_Pr mu nu j) (bt3_Pr mu nu i) (bt3_Pc mu nu i)
        (bt3_gEq_of_eq (bt3_P_row_pos mu nu i))
        (fun k hk => bt3_gEq_of_eq (bt3_P_row_zero mu nu i k hk)))
      (bt3_gEq_refl (bt3_PcT mu nu j))) ?_
  refine bt3_gEq_trans
    (bt3_gMul_assoc_l (bt3_Pc mu nu i) (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j))
      (bt3_PcT mu nu j)) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl (bt3_Pc mu nu i))
      (bt3_gMul_comm_l (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j)) (bt3_PcT mu nu j))) ?_
  exact bt3_gEq_symm
    (bt3_gMul_assoc_l (bt3_Pc mu nu i) (bt3_PcT mu nu j)
      (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j)))

-- the monomial index table, decided at the literals
theorem bt3_Pr_0_0_0 : bt3_Pr 0 0 0 = (0 : Fin 4) := by decide
theorem bt3_Pc_0_0_0 : bt3_Pc 0 0 0 = gOne := by decide
theorem bt3_PcT_0_0_0 : bt3_PcT 0 0 0 = gOne := by decide
theorem bt3_Pr_0_0_1 : bt3_Pr 0 0 1 = (1 : Fin 4) := by decide
theorem bt3_Pc_0_0_1 : bt3_Pc 0 0 1 = gOne := by decide
theorem bt3_PcT_0_0_1 : bt3_PcT 0 0 1 = gOne := by decide
theorem bt3_Pr_0_0_2 : bt3_Pr 0 0 2 = (2 : Fin 4) := by decide
theorem bt3_Pc_0_0_2 : bt3_Pc 0 0 2 = gOne := by decide
theorem bt3_PcT_0_0_2 : bt3_PcT 0 0 2 = gOne := by decide
theorem bt3_Pr_0_0_3 : bt3_Pr 0 0 3 = (3 : Fin 4) := by decide
theorem bt3_Pc_0_0_3 : bt3_Pc 0 0 3 = gOne := by decide
theorem bt3_PcT_0_0_3 : bt3_PcT 0 0 3 = gOne := by decide
theorem bt3_Pr_0_1_0 : bt3_Pr 0 1 0 = (1 : Fin 4) := by decide
theorem bt3_Pc_0_1_0 : bt3_Pc 0 1 0 = gOne := by decide
theorem bt3_PcT_0_1_0 : bt3_PcT 0 1 0 = gOne := by decide
theorem bt3_Pr_0_1_1 : bt3_Pr 0 1 1 = (0 : Fin 4) := by decide
theorem bt3_Pc_0_1_1 : bt3_Pc 0 1 1 = gOne := by decide
theorem bt3_PcT_0_1_1 : bt3_PcT 0 1 1 = gOne := by decide
theorem bt3_Pr_0_1_2 : bt3_Pr 0 1 2 = (3 : Fin 4) := by decide
theorem bt3_Pc_0_1_2 : bt3_Pc 0 1 2 = gOne := by decide
theorem bt3_PcT_0_1_2 : bt3_PcT 0 1 2 = gOne := by decide
theorem bt3_Pr_0_1_3 : bt3_Pr 0 1 3 = (2 : Fin 4) := by decide
theorem bt3_Pc_0_1_3 : bt3_Pc 0 1 3 = gOne := by decide
theorem bt3_PcT_0_1_3 : bt3_PcT 0 1 3 = gOne := by decide
theorem bt3_Pr_0_2_0 : bt3_Pr 0 2 0 = (1 : Fin 4) := by decide
theorem bt3_Pc_0_2_0 : bt3_Pc 0 2 0 = gNeg gI := by decide
theorem bt3_PcT_0_2_0 : bt3_PcT 0 2 0 = gI := by decide
theorem bt3_Pr_0_2_1 : bt3_Pr 0 2 1 = (0 : Fin 4) := by decide
theorem bt3_Pc_0_2_1 : bt3_Pc 0 2 1 = gI := by decide
theorem bt3_PcT_0_2_1 : bt3_PcT 0 2 1 = gNeg gI := by decide
theorem bt3_Pr_0_2_2 : bt3_Pr 0 2 2 = (3 : Fin 4) := by decide
theorem bt3_Pc_0_2_2 : bt3_Pc 0 2 2 = gNeg gI := by decide
theorem bt3_PcT_0_2_2 : bt3_PcT 0 2 2 = gI := by decide
theorem bt3_Pr_0_2_3 : bt3_Pr 0 2 3 = (2 : Fin 4) := by decide
theorem bt3_Pc_0_2_3 : bt3_Pc 0 2 3 = gI := by decide
theorem bt3_PcT_0_2_3 : bt3_PcT 0 2 3 = gNeg gI := by decide
theorem bt3_Pr_0_3_0 : bt3_Pr 0 3 0 = (0 : Fin 4) := by decide
theorem bt3_Pc_0_3_0 : bt3_Pc 0 3 0 = gOne := by decide
theorem bt3_PcT_0_3_0 : bt3_PcT 0 3 0 = gOne := by decide
theorem bt3_Pr_0_3_1 : bt3_Pr 0 3 1 = (1 : Fin 4) := by decide
theorem bt3_Pc_0_3_1 : bt3_Pc 0 3 1 = gNeg gOne := by decide
theorem bt3_PcT_0_3_1 : bt3_PcT 0 3 1 = gNeg gOne := by decide
theorem bt3_Pr_0_3_2 : bt3_Pr 0 3 2 = (2 : Fin 4) := by decide
theorem bt3_Pc_0_3_2 : bt3_Pc 0 3 2 = gOne := by decide
theorem bt3_PcT_0_3_2 : bt3_PcT 0 3 2 = gOne := by decide
theorem bt3_Pr_0_3_3 : bt3_Pr 0 3 3 = (3 : Fin 4) := by decide
theorem bt3_Pc_0_3_3 : bt3_Pc 0 3 3 = gNeg gOne := by decide
theorem bt3_PcT_0_3_3 : bt3_PcT 0 3 3 = gNeg gOne := by decide
theorem bt3_Pr_1_0_0 : bt3_Pr 1 0 0 = (2 : Fin 4) := by decide
theorem bt3_Pc_1_0_0 : bt3_Pc 1 0 0 = gOne := by decide
theorem bt3_PcT_1_0_0 : bt3_PcT 1 0 0 = gOne := by decide
theorem bt3_Pr_1_0_1 : bt3_Pr 1 0 1 = (3 : Fin 4) := by decide
theorem bt3_Pc_1_0_1 : bt3_Pc 1 0 1 = gOne := by decide
theorem bt3_PcT_1_0_1 : bt3_PcT 1 0 1 = gOne := by decide
theorem bt3_Pr_1_0_2 : bt3_Pr 1 0 2 = (0 : Fin 4) := by decide
theorem bt3_Pc_1_0_2 : bt3_Pc 1 0 2 = gOne := by decide
theorem bt3_PcT_1_0_2 : bt3_PcT 1 0 2 = gOne := by decide
theorem bt3_Pr_1_0_3 : bt3_Pr 1 0 3 = (1 : Fin 4) := by decide
theorem bt3_Pc_1_0_3 : bt3_Pc 1 0 3 = gOne := by decide
theorem bt3_PcT_1_0_3 : bt3_PcT 1 0 3 = gOne := by decide
theorem bt3_Pr_1_1_0 : bt3_Pr 1 1 0 = (3 : Fin 4) := by decide
theorem bt3_Pc_1_1_0 : bt3_Pc 1 1 0 = gOne := by decide
theorem bt3_PcT_1_1_0 : bt3_PcT 1 1 0 = gOne := by decide
theorem bt3_Pr_1_1_1 : bt3_Pr 1 1 1 = (2 : Fin 4) := by decide
theorem bt3_Pc_1_1_1 : bt3_Pc 1 1 1 = gOne := by decide
theorem bt3_PcT_1_1_1 : bt3_PcT 1 1 1 = gOne := by decide
theorem bt3_Pr_1_1_2 : bt3_Pr 1 1 2 = (1 : Fin 4) := by decide
theorem bt3_Pc_1_1_2 : bt3_Pc 1 1 2 = gOne := by decide
theorem bt3_PcT_1_1_2 : bt3_PcT 1 1 2 = gOne := by decide
theorem bt3_Pr_1_1_3 : bt3_Pr 1 1 3 = (0 : Fin 4) := by decide
theorem bt3_Pc_1_1_3 : bt3_Pc 1 1 3 = gOne := by decide
theorem bt3_PcT_1_1_3 : bt3_PcT 1 1 3 = gOne := by decide
theorem bt3_Pr_1_2_0 : bt3_Pr 1 2 0 = (3 : Fin 4) := by decide
theorem bt3_Pc_1_2_0 : bt3_Pc 1 2 0 = gNeg gI := by decide
theorem bt3_PcT_1_2_0 : bt3_PcT 1 2 0 = gI := by decide
theorem bt3_Pr_1_2_1 : bt3_Pr 1 2 1 = (2 : Fin 4) := by decide
theorem bt3_Pc_1_2_1 : bt3_Pc 1 2 1 = gI := by decide
theorem bt3_PcT_1_2_1 : bt3_PcT 1 2 1 = gNeg gI := by decide
theorem bt3_Pr_1_2_2 : bt3_Pr 1 2 2 = (1 : Fin 4) := by decide
theorem bt3_Pc_1_2_2 : bt3_Pc 1 2 2 = gNeg gI := by decide
theorem bt3_PcT_1_2_2 : bt3_PcT 1 2 2 = gI := by decide
theorem bt3_Pr_1_2_3 : bt3_Pr 1 2 3 = (0 : Fin 4) := by decide
theorem bt3_Pc_1_2_3 : bt3_Pc 1 2 3 = gI := by decide
theorem bt3_PcT_1_2_3 : bt3_PcT 1 2 3 = gNeg gI := by decide
theorem bt3_Pr_1_3_0 : bt3_Pr 1 3 0 = (2 : Fin 4) := by decide
theorem bt3_Pc_1_3_0 : bt3_Pc 1 3 0 = gOne := by decide
theorem bt3_PcT_1_3_0 : bt3_PcT 1 3 0 = gOne := by decide
theorem bt3_Pr_1_3_1 : bt3_Pr 1 3 1 = (3 : Fin 4) := by decide
theorem bt3_Pc_1_3_1 : bt3_Pc 1 3 1 = gNeg gOne := by decide
theorem bt3_PcT_1_3_1 : bt3_PcT 1 3 1 = gNeg gOne := by decide
theorem bt3_Pr_1_3_2 : bt3_Pr 1 3 2 = (0 : Fin 4) := by decide
theorem bt3_Pc_1_3_2 : bt3_Pc 1 3 2 = gOne := by decide
theorem bt3_PcT_1_3_2 : bt3_PcT 1 3 2 = gOne := by decide
theorem bt3_Pr_1_3_3 : bt3_Pr 1 3 3 = (1 : Fin 4) := by decide
theorem bt3_Pc_1_3_3 : bt3_Pc 1 3 3 = gNeg gOne := by decide
theorem bt3_PcT_1_3_3 : bt3_PcT 1 3 3 = gNeg gOne := by decide
theorem bt3_Pr_2_0_0 : bt3_Pr 2 0 0 = (2 : Fin 4) := by decide
theorem bt3_Pc_2_0_0 : bt3_Pc 2 0 0 = gNeg gI := by decide
theorem bt3_PcT_2_0_0 : bt3_PcT 2 0 0 = gI := by decide
theorem bt3_Pr_2_0_1 : bt3_Pr 2 0 1 = (3 : Fin 4) := by decide
theorem bt3_Pc_2_0_1 : bt3_Pc 2 0 1 = gNeg gI := by decide
theorem bt3_PcT_2_0_1 : bt3_PcT 2 0 1 = gI := by decide
theorem bt3_Pr_2_0_2 : bt3_Pr 2 0 2 = (0 : Fin 4) := by decide
theorem bt3_Pc_2_0_2 : bt3_Pc 2 0 2 = gI := by decide
theorem bt3_PcT_2_0_2 : bt3_PcT 2 0 2 = gNeg gI := by decide
theorem bt3_Pr_2_0_3 : bt3_Pr 2 0 3 = (1 : Fin 4) := by decide
theorem bt3_Pc_2_0_3 : bt3_Pc 2 0 3 = gI := by decide
theorem bt3_PcT_2_0_3 : bt3_PcT 2 0 3 = gNeg gI := by decide
theorem bt3_Pr_2_1_0 : bt3_Pr 2 1 0 = (3 : Fin 4) := by decide
theorem bt3_Pc_2_1_0 : bt3_Pc 2 1 0 = gNeg gI := by decide
theorem bt3_PcT_2_1_0 : bt3_PcT 2 1 0 = gI := by decide
theorem bt3_Pr_2_1_1 : bt3_Pr 2 1 1 = (2 : Fin 4) := by decide
theorem bt3_Pc_2_1_1 : bt3_Pc 2 1 1 = gNeg gI := by decide
theorem bt3_PcT_2_1_1 : bt3_PcT 2 1 1 = gI := by decide
theorem bt3_Pr_2_1_2 : bt3_Pr 2 1 2 = (1 : Fin 4) := by decide
theorem bt3_Pc_2_1_2 : bt3_Pc 2 1 2 = gI := by decide
theorem bt3_PcT_2_1_2 : bt3_PcT 2 1 2 = gNeg gI := by decide
theorem bt3_Pr_2_1_3 : bt3_Pr 2 1 3 = (0 : Fin 4) := by decide
theorem bt3_Pc_2_1_3 : bt3_Pc 2 1 3 = gI := by decide
theorem bt3_PcT_2_1_3 : bt3_PcT 2 1 3 = gNeg gI := by decide
theorem bt3_Pr_2_2_0 : bt3_Pr 2 2 0 = (3 : Fin 4) := by decide
theorem bt3_Pc_2_2_0 : bt3_Pc 2 2 0 = gNeg gOne := by decide
theorem bt3_PcT_2_2_0 : bt3_PcT 2 2 0 = gNeg gOne := by decide
theorem bt3_Pr_2_2_1 : bt3_Pr 2 2 1 = (2 : Fin 4) := by decide
theorem bt3_Pc_2_2_1 : bt3_Pc 2 2 1 = gOne := by decide
theorem bt3_PcT_2_2_1 : bt3_PcT 2 2 1 = gOne := by decide
theorem bt3_Pr_2_2_2 : bt3_Pr 2 2 2 = (1 : Fin 4) := by decide
theorem bt3_Pc_2_2_2 : bt3_Pc 2 2 2 = gOne := by decide
theorem bt3_PcT_2_2_2 : bt3_PcT 2 2 2 = gOne := by decide
theorem bt3_Pr_2_2_3 : bt3_Pr 2 2 3 = (0 : Fin 4) := by decide
theorem bt3_Pc_2_2_3 : bt3_Pc 2 2 3 = gNeg gOne := by decide
theorem bt3_PcT_2_2_3 : bt3_PcT 2 2 3 = gNeg gOne := by decide
theorem bt3_Pr_2_3_0 : bt3_Pr 2 3 0 = (2 : Fin 4) := by decide
theorem bt3_Pc_2_3_0 : bt3_Pc 2 3 0 = gNeg gI := by decide
theorem bt3_PcT_2_3_0 : bt3_PcT 2 3 0 = gI := by decide
theorem bt3_Pr_2_3_1 : bt3_Pr 2 3 1 = (3 : Fin 4) := by decide
theorem bt3_Pc_2_3_1 : bt3_Pc 2 3 1 = gI := by decide
theorem bt3_PcT_2_3_1 : bt3_PcT 2 3 1 = gNeg gI := by decide
theorem bt3_Pr_2_3_2 : bt3_Pr 2 3 2 = (0 : Fin 4) := by decide
theorem bt3_Pc_2_3_2 : bt3_Pc 2 3 2 = gI := by decide
theorem bt3_PcT_2_3_2 : bt3_PcT 2 3 2 = gNeg gI := by decide
theorem bt3_Pr_2_3_3 : bt3_Pr 2 3 3 = (1 : Fin 4) := by decide
theorem bt3_Pc_2_3_3 : bt3_Pc 2 3 3 = gNeg gI := by decide
theorem bt3_PcT_2_3_3 : bt3_PcT 2 3 3 = gI := by decide
theorem bt3_Pr_3_0_0 : bt3_Pr 3 0 0 = (0 : Fin 4) := by decide
theorem bt3_Pc_3_0_0 : bt3_Pc 3 0 0 = gOne := by decide
theorem bt3_PcT_3_0_0 : bt3_PcT 3 0 0 = gOne := by decide
theorem bt3_Pr_3_0_1 : bt3_Pr 3 0 1 = (1 : Fin 4) := by decide
theorem bt3_Pc_3_0_1 : bt3_Pc 3 0 1 = gOne := by decide
theorem bt3_PcT_3_0_1 : bt3_PcT 3 0 1 = gOne := by decide
theorem bt3_Pr_3_0_2 : bt3_Pr 3 0 2 = (2 : Fin 4) := by decide
theorem bt3_Pc_3_0_2 : bt3_Pc 3 0 2 = gNeg gOne := by decide
theorem bt3_PcT_3_0_2 : bt3_PcT 3 0 2 = gNeg gOne := by decide
theorem bt3_Pr_3_0_3 : bt3_Pr 3 0 3 = (3 : Fin 4) := by decide
theorem bt3_Pc_3_0_3 : bt3_Pc 3 0 3 = gNeg gOne := by decide
theorem bt3_PcT_3_0_3 : bt3_PcT 3 0 3 = gNeg gOne := by decide
theorem bt3_Pr_3_1_0 : bt3_Pr 3 1 0 = (1 : Fin 4) := by decide
theorem bt3_Pc_3_1_0 : bt3_Pc 3 1 0 = gOne := by decide
theorem bt3_PcT_3_1_0 : bt3_PcT 3 1 0 = gOne := by decide
theorem bt3_Pr_3_1_1 : bt3_Pr 3 1 1 = (0 : Fin 4) := by decide
theorem bt3_Pc_3_1_1 : bt3_Pc 3 1 1 = gOne := by decide
theorem bt3_PcT_3_1_1 : bt3_PcT 3 1 1 = gOne := by decide
theorem bt3_Pr_3_1_2 : bt3_Pr 3 1 2 = (3 : Fin 4) := by decide
theorem bt3_Pc_3_1_2 : bt3_Pc 3 1 2 = gNeg gOne := by decide
theorem bt3_PcT_3_1_2 : bt3_PcT 3 1 2 = gNeg gOne := by decide
theorem bt3_Pr_3_1_3 : bt3_Pr 3 1 3 = (2 : Fin 4) := by decide
theorem bt3_Pc_3_1_3 : bt3_Pc 3 1 3 = gNeg gOne := by decide
theorem bt3_PcT_3_1_3 : bt3_PcT 3 1 3 = gNeg gOne := by decide
theorem bt3_Pr_3_2_0 : bt3_Pr 3 2 0 = (1 : Fin 4) := by decide
theorem bt3_Pc_3_2_0 : bt3_Pc 3 2 0 = gNeg gI := by decide
theorem bt3_PcT_3_2_0 : bt3_PcT 3 2 0 = gI := by decide
theorem bt3_Pr_3_2_1 : bt3_Pr 3 2 1 = (0 : Fin 4) := by decide
theorem bt3_Pc_3_2_1 : bt3_Pc 3 2 1 = gI := by decide
theorem bt3_PcT_3_2_1 : bt3_PcT 3 2 1 = gNeg gI := by decide
theorem bt3_Pr_3_2_2 : bt3_Pr 3 2 2 = (3 : Fin 4) := by decide
theorem bt3_Pc_3_2_2 : bt3_Pc 3 2 2 = gI := by decide
theorem bt3_PcT_3_2_2 : bt3_PcT 3 2 2 = gNeg gI := by decide
theorem bt3_Pr_3_2_3 : bt3_Pr 3 2 3 = (2 : Fin 4) := by decide
theorem bt3_Pc_3_2_3 : bt3_Pc 3 2 3 = gNeg gI := by decide
theorem bt3_PcT_3_2_3 : bt3_PcT 3 2 3 = gI := by decide
theorem bt3_Pr_3_3_0 : bt3_Pr 3 3 0 = (0 : Fin 4) := by decide
theorem bt3_Pc_3_3_0 : bt3_Pc 3 3 0 = gOne := by decide
theorem bt3_PcT_3_3_0 : bt3_PcT 3 3 0 = gOne := by decide
theorem bt3_Pr_3_3_1 : bt3_Pr 3 3 1 = (1 : Fin 4) := by decide
theorem bt3_Pc_3_3_1 : bt3_Pc 3 3 1 = gNeg gOne := by decide
theorem bt3_PcT_3_3_1 : bt3_PcT 3 3 1 = gNeg gOne := by decide
theorem bt3_Pr_3_3_2 : bt3_Pr 3 3 2 = (2 : Fin 4) := by decide
theorem bt3_Pc_3_3_2 : bt3_Pc 3 3 2 = gNeg gOne := by decide
theorem bt3_PcT_3_3_2 : bt3_PcT 3 3 2 = gNeg gOne := by decide
theorem bt3_Pr_3_3_3 : bt3_Pr 3 3 3 = (3 : Fin 4) := by decide
theorem bt3_Pc_3_3_3 : bt3_Pc 3 3 3 = gOne := by decide
theorem bt3_PcT_3_3_3 : bt3_PcT 3 3 3 = gOne := by decide

set_option maxHeartbeats 200000 in
/-- The scaled coefficient of a conjugated pair operator: the twirl weight times the two
signs of the surviving entry.  It is a closed Gaussian rational once the indices are
literals, which is what keeps every monomial in the final comparison down to two factors. -/
def bt3_coef (mu nu i j : Fin 4) : GaussianRat :=
  gMul gSixteenth (gMul (bt3_Pc mu nu i) (bt3_PcT mu nu j))
set_option maxHeartbeats 800000 in
/-- One conjugated pair operator at entry (i,j), with the scalar weight already isolated in
front of the single surviving share. -/
theorem bt3_term_T4 (rho : Mat4) (mu nu i j : Fin 4) :
    gEq (gMul gSixteenth (mMul (mMul (P mu nu) rho) (P mu nu) i j))
      (gMul (bt3_coef mu nu i j) (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j))) := by
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl gSixteenth) (bt3_term_T rho mu nu i j)) ?_
  exact bt3_gEq_symm (bt3_gMul_assoc_l gSixteenth (gMul (bt3_Pc mu nu i) (bt3_PcT mu nu j))
    (rho (bt3_Pr mu nu i) (bt3_Pr mu nu j)))
set_option maxHeartbeats 400000 in
/-- The entry of the twirl once each of the sixteen conjugated terms is reduced to its
single surviving share, with the weight of each term isolated in one factor. -/
def bt3_red (rho : Mat4) (i j : Fin 4) : GaussianRat :=
  gAdd (gMul (bt3_coef 0 0 i j) (rho (bt3_Pr 0 0 i) (bt3_Pr 0 0 j))) (gAdd (gMul (bt3_coef 0 1 i j) (rho (bt3_Pr 0 1 i) (bt3_Pr 0 1 j))) (gAdd (gMul (bt3_coef 0 2 i j) (rho (bt3_Pr 0 2 i) (bt3_Pr 0 2 j))) (gAdd (gMul (bt3_coef 0 3 i j) (rho (bt3_Pr 0 3 i) (bt3_Pr 0 3 j))) (gAdd (gMul (bt3_coef 1 0 i j) (rho (bt3_Pr 1 0 i) (bt3_Pr 1 0 j))) (gAdd (gMul (bt3_coef 1 1 i j) (rho (bt3_Pr 1 1 i) (bt3_Pr 1 1 j))) (gAdd (gMul (bt3_coef 1 2 i j) (rho (bt3_Pr 1 2 i) (bt3_Pr 1 2 j))) (gAdd (gMul (bt3_coef 1 3 i j) (rho (bt3_Pr 1 3 i) (bt3_Pr 1 3 j))) (gAdd (gMul (bt3_coef 2 0 i j) (rho (bt3_Pr 2 0 i) (bt3_Pr 2 0 j))) (gAdd (gMul (bt3_coef 2 1 i j) (rho (bt3_Pr 2 1 i) (bt3_Pr 2 1 j))) (gAdd (gMul (bt3_coef 2 2 i j) (rho (bt3_Pr 2 2 i) (bt3_Pr 2 2 j))) (gAdd (gMul (bt3_coef 2 3 i j) (rho (bt3_Pr 2 3 i) (bt3_Pr 2 3 j))) (gAdd (gMul (bt3_coef 3 0 i j) (rho (bt3_Pr 3 0 i) (bt3_Pr 3 0 j))) (gAdd (gMul (bt3_coef 3 1 i j) (rho (bt3_Pr 3 1 i) (bt3_Pr 3 1 j))) (gAdd (gMul (bt3_coef 3 2 i j) (rho (bt3_Pr 3 2 i) (bt3_Pr 3 2 j))) (gAdd (gMul (bt3_coef 3 3 i j) (rho (bt3_Pr 3 3 i) (bt3_Pr 3 3 j))) gZero)))))))))))))))
set_option maxHeartbeats 2000000 in
/-- The sixteen-term reduction of the twirl entry, term by term. -/
theorem bt3_reduce (rho : Mat4) (i j : Fin 4) :
    gEq (gAdd (gMul gSixteenth (mMul (mMul (P 0 0) rho) (P 0 0) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 0 1) rho) (P 0 1) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 0 2) rho) (P 0 2) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 0 3) rho) (P 0 3) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 1 0) rho) (P 1 0) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 1 1) rho) (P 1 1) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 1 2) rho) (P 1 2) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 1 3) rho) (P 1 3) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 2 0) rho) (P 2 0) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 2 1) rho) (P 2 1) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 2 2) rho) (P 2 2) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 2 3) rho) (P 2 3) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 3 0) rho) (P 3 0) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 3 1) rho) (P 3 1) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 3 2) rho) (P 3 2) i j)) (gAdd (gMul gSixteenth (mMul (mMul (P 3 3) rho) (P 3 3) i j)) gZero)))))))))))))))) (bt3_red rho i j) :=
  bt3_gAdd_congr (bt3_term_T4 rho 0 0 i j) (bt3_gAdd_congr (bt3_term_T4 rho 0 1 i j) (bt3_gAdd_congr (bt3_term_T4 rho 0 2 i j) (bt3_gAdd_congr (bt3_term_T4 rho 0 3 i j) (bt3_gAdd_congr (bt3_term_T4 rho 1 0 i j) (bt3_gAdd_congr (bt3_term_T4 rho 1 1 i j) (bt3_gAdd_congr (bt3_term_T4 rho 1 2 i j) (bt3_gAdd_congr (bt3_term_T4 rho 1 3 i j) (bt3_gAdd_congr (bt3_term_T4 rho 2 0 i j) (bt3_gAdd_congr (bt3_term_T4 rho 2 1 i j) (bt3_gAdd_congr (bt3_term_T4 rho 2 2 i j) (bt3_gAdd_congr (bt3_term_T4 rho 2 3 i j) (bt3_gAdd_congr (bt3_term_T4 rho 3 0 i j) (bt3_gAdd_congr (bt3_term_T4 rho 3 1 i j) (bt3_gAdd_congr (bt3_term_T4 rho 3 2 i j) (bt3_gAdd_congr (bt3_term_T4 rho 3 3 i j) (bt3_gEq_refl gZero))))))))))))))))
-- The remaining step (not yet closed): compare `bt3_red rho i j` with the right-hand
-- side per concrete (i, j).  The sixteen-term polynomial comparison is where the
-- normaliser currently diverges; see the notes sent to the lead.


/-! ### The weight bookkeeping of one summand -/

def bt3_S16 (x : GaussianRat) : GaussianRat := gMul gSixteenth x
def bt3_N16 (x : GaussianRat) : GaussianRat := gMul (gNeg gSixteenth) x
def bt3_T2 (x : GaussianRat) : GaussianRat := gMul (gOfRat qTwo) (bt3_S16 x)
def bt3_T4 (x : GaussianRat) : GaussianRat := gMul (gOfRat qFour) (bt3_S16 x)

set_option maxHeartbeats 800000 in
/-- The negative weight is the negation of the positive one. -/
theorem bt3_w_neg16 (x : GaussianRat) : gEq (bt3_N16 x) (gNeg (bt3_S16 x)) := by
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_symm (bt3_gMul_neg_one_l gSixteenth)) (bt3_gEq_refl x)) ?_
  refine bt3_gEq_trans (bt3_gMul_assoc_l (gNeg gOne) gSixteenth x) ?_
  exact bt3_gMul_neg_one_l (gMul gSixteenth x)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_swap4 (a b : GaussianRat) :
    gEq (gAdd a (gAdd b (gAdd b (gAdd a gZero)))) (gAdd (gAdd a a) (gAdd b b)) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_neg_swap4 (a b : GaussianRat) :
    gEq (gAdd (gNeg a) (gAdd (gNeg b) (gAdd (gNeg b) (gAdd (gNeg a) gZero))))
      (gNeg (gAdd (gAdd a a) (gAdd b b))) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_cancel_row1 (a b : GaussianRat) :
    gEq (gAdd a (gAdd b (gAdd (gNeg b) (gAdd (gNeg a) gZero)))) gZero := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_cancel_row2 (a b : GaussianRat) :
    gEq (gAdd (gNeg a) (gAdd (gNeg b) (gAdd b (gAdd a gZero)))) gZero := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_cancel4 (A B : GaussianRat) :
    gEq (gAdd A (gAdd B (gAdd (gNeg B) (gAdd (gNeg A) gZero)))) gZero := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_w_zero4 : gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero gZero)))) gZero := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option maxHeartbeats 800000 in
theorem bt3_w_dbl_pair (a b : GaussianRat) :
    gEq (gAdd (gAdd a a) (gAdd b b))
      (gAdd (gMul (gOfRat qTwo) a) (gAdd (gMul (gOfRat qTwo) b) gZero)) := by
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_self a) (bt3_gEq_refl _)) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_self b)) ?_
  exact bt3_gEq_symm (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _))

set_option maxHeartbeats 800000 in
theorem bt3_w_row_pos (x y : GaussianRat) :
    gEq (gAdd (bt3_S16 x) (gAdd (bt3_S16 y) (gAdd (bt3_S16 y) (gAdd (bt3_S16 x) gZero))))
      (gAdd (bt3_T2 x) (gAdd (bt3_T2 y) gZero)) :=
  bt3_gEq_trans (bt3_w_swap4 (bt3_S16 x) (bt3_S16 y))
    (bt3_w_dbl_pair (bt3_S16 x) (bt3_S16 y))

set_option maxHeartbeats 800000 in
theorem bt3_w_row_neg1 (x y : GaussianRat) :
    gEq (gAdd (bt3_S16 x) (gAdd (bt3_S16 y) (gAdd (bt3_N16 y) (gAdd (bt3_N16 x) gZero))))
      gZero :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gAdd_congr (bt3_w_neg16 y) (bt3_gAdd_congr (bt3_w_neg16 x) (bt3_gEq_refl gZero)))))
    (bt3_w_cancel_row1 (bt3_S16 x) (bt3_S16 y))

set_option maxHeartbeats 800000 in
theorem bt3_w_row_neg2 (x y : GaussianRat) :
    gEq (gAdd (bt3_N16 x) (gAdd (bt3_N16 y) (gAdd (bt3_S16 y) (gAdd (bt3_S16 x) gZero))))
      gZero :=
  bt3_gEq_trans
    (bt3_gAdd_congr (bt3_w_neg16 x) (bt3_gAdd_congr (bt3_w_neg16 y)
      (bt3_gEq_refl _)))
    (bt3_w_cancel_row2 (bt3_S16 x) (bt3_S16 y))

set_option maxHeartbeats 800000 in
theorem bt3_w_row_allneg (x y : GaussianRat) :
    gEq (gAdd (bt3_N16 x) (gAdd (bt3_N16 y) (gAdd (bt3_N16 y) (gAdd (bt3_N16 x) gZero))))
      (gNeg (gAdd (bt3_T2 x) (gAdd (bt3_T2 y) gZero))) := by
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_w_neg16 x) (bt3_gAdd_congr (bt3_w_neg16 y)
      (bt3_gAdd_congr (bt3_w_neg16 y) (bt3_gAdd_congr (bt3_w_neg16 x) (bt3_gEq_refl gZero))))) ?_
  refine bt3_gEq_trans (bt3_w_neg_swap4 (bt3_S16 x) (bt3_S16 y)) ?_
  exact bt3_gNeg_congr (bt3_w_dbl_pair (bt3_S16 x) (bt3_S16 y))

set_option maxHeartbeats 800000 in
/-- A doubled doubled share is a quadrupled share. -/
theorem bt3_w_two_two (x : GaussianRat) :
    gEq (gMul (gOfRat qTwo) (gMul (gOfRat qTwo) x)) (gMul (gOfRat qFour) x) := by
  refine bt3_gEq_trans (bt3_gEq_symm (bt3_gMul_assoc_l (gOfRat qTwo) (gOfRat qTwo) x)) ?_
  exact bt3_gMul_congr
    (by decide : gEq (gMul (gOfRat qTwo) (gOfRat qTwo)) (gOfRat qFour)) (bt3_gEq_refl x)


set_option maxHeartbeats 800000 in
/-- Negation distributes over a two-term sum. -/
theorem bt3_w_neg_add (x y : GaussianRat) :
    gEq (gNeg (gAdd x y)) (gAdd (gNeg x) (gNeg y)) :=
  ⟨bt2m_qNeg_add x.1 y.1, bt2m_qNeg_add x.2 y.2⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- A four-term sum whose two halves cancel, without a trailing zero. -/
theorem bt3_w_cancel4' (A B : GaussianRat) :
    gEq (gAdd A (gAdd B (gAdd (gNeg B) (gNeg A)))) gZero := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, qEq, qAdd, qMul, qSub,
    qNeg, qOne, qZero, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
    Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc,
    Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option maxHeartbeats 800000 in
/-- Twice the sum of a two-element list is the sum of its doubled row. -/
theorem bt3_gs_row4 (a b : GaussianRat) :
    gEq (bt3_gs [a, b, b, a]) (gMul (gOfRat qTwo) (bt3_gs [a, b])) := by
  refine bt3_gEq_trans (bt3_w_swap4 a b) ?_
  refine bt3_gEq_trans (bt3_w_dbl_pair a b) ?_
  exact bt3_gEq_symm (bt3_gEq_trans (bt3_gMul_distrib_l (gOfRat qTwo) a (gAdd b gZero))
    (bt3_gEq_trans
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gMul_distrib_l (gOfRat qTwo) b gZero))
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gMul_zero_r (gOfRat qTwo))))))

set_option maxHeartbeats 800000 in
/-- A row whose two middle and two outer summands cancel is zero. -/
theorem bt3_gs_cancel1 (a b : GaussianRat) :
    gEq (bt3_gs [a, b, gNeg b, gNeg a]) gZero :=
  bt3_w_cancel_row1 a b

set_option maxHeartbeats 800000 in
/-- The same row with the signs reversed. -/
theorem bt3_gs_cancel2 (a b : GaussianRat) :
    gEq (bt3_gs [gNeg a, gNeg b, b, a]) gZero :=
  bt3_w_cancel_row2 a b

set_option maxHeartbeats 800000 in
/-- Four zeros sum to zero. -/
theorem bt3_gs_zero4 : gEq (bt3_gs [gZero, gZero, gZero, gZero]) gZero :=
  bt3_w_zero4

set_option maxHeartbeats 800000 in
/-- Fourteens of four share slots collect into four times the pair of pairs. -/
theorem bt3_w_fold4 (P Q : GaussianRat) :
    gEq (gAdd (gMul (gOfRat qTwo) P)
          (gAdd (gMul (gOfRat qTwo) Q)
            (gAdd (gMul (gOfRat qTwo) Q) (gMul (gOfRat qTwo) P))))
        (gMul (gOfRat qFour) (gAdd P Q)) := by
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gAdd_congr (bt3_gEq_refl _)
        (bt3_gEq_symm (bt3_gAdd_zero_r _))))) ?_
  refine bt3_gEq_trans (bt3_w_swap4 (gMul (gOfRat qTwo) P) (gMul (gOfRat qTwo) Q)) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_self _) (bt3_gEq_refl _)) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_self _)) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_w_two_two P) (bt3_gEq_refl _)) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_w_two_two Q)) ?_
  exact bt3_gEq_symm (bt3_gMul_distrib_l (gOfRat qFour) P Q)

set_option maxHeartbeats 1200000 in
/-- The sixteen shares of a diagonal position collect into four times the trace word. -/
theorem bt3_w_shares_pos (x0 x1 x2 x3 : GaussianRat) :
    gEq (bt3_gs [x0, x1, x1, x0, x2, x3, x3, x2, x2, x3, x3, x2, x0, x1, x1, x0])
      (gMul (gOfRat qFour) (bt3_gs [x0, x1, x2, x3])) := by
  refine bt3_gEq_trans (bt3_gs_cat [x0, x1, x1, x0]
    ([x2, x3, x3, x2] ++ ([x2, x3, x3, x2] ++ [x0, x1, x1, x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gs_cat [x2, x3, x3, x2] ([x2, x3, x3, x2] ++ [x0, x1, x1, x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gs_cat [x2, x3, x3, x2] [x0, x1, x1, x0]))) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gs_row4 x0 x1)
      (bt3_gAdd_congr (bt3_gs_row4 x2 x3)
        (bt3_gAdd_congr (bt3_gs_row4 x2 x3) (bt3_gs_row4 x0 x1)))) ?_
  refine bt3_gEq_trans (bt3_w_fold4 (bt3_gs [x0, x1]) (bt3_gs [x2, x3])) ?_
  exact bt3_gMul_congr (bt3_gEq_refl (gOfRat qFour))
    (bt3_gEq_symm (bt3_gs_cat [x0, x1] [x2, x3]))

set_option maxHeartbeats 1200000 in
/-- The sixteen shares of a cancelling position sum to zero. -/
theorem bt3_w_shares_c1 (x0 x1 x2 x3 : GaussianRat) :
    gEq (bt3_gs [x0, x1, gNeg x1, gNeg x0, x2, x3, gNeg x3, gNeg x2,
                 x2, x3, gNeg x3, gNeg x2, x0, x1, gNeg x1, gNeg x0]) gZero := by
  refine bt3_gEq_trans (bt3_gs_cat [x0, x1, gNeg x1, gNeg x0]
    ([x2, x3, gNeg x3, gNeg x2] ++ ([x2, x3, gNeg x3, gNeg x2] ++ [x0, x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gs_cat [x2, x3, gNeg x3, gNeg x2] ([x2, x3, gNeg x3, gNeg x2] ++ [x0, x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gs_cat [x2, x3, gNeg x3, gNeg x2] [x0, x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gs_cancel1 x0 x1)
      (bt3_gAdd_congr (bt3_gs_cancel1 x2 x3)
        (bt3_gAdd_congr (bt3_gs_cancel1 x2 x3) (bt3_gs_cancel1 x0 x1)))) ?_
  exact bt3_gs_zero4

set_option maxHeartbeats 800000 in
/-- Negation distributes through a list sum. -/
theorem bt3_gs_neg (L : List GaussianRat) :
    gEq (bt3_gs (L.map (fun z => gNeg z))) (gNeg (bt3_gs L)) := by
  induction L with
  | nil => exact bt3_gEq_symm bt3_gNeg_zero
  | cons z L ih =>
    show gEq (gAdd (gNeg z) (bt3_gs (L.map (fun z => gNeg z))))
      (gNeg (gAdd z (bt3_gs L)))
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (bt3_gEq_symm (bt3_w_neg_add z (bt3_gs L)))

set_option maxHeartbeats 800000 in
/-- A row of four negative summands is the negation of the doubled pair. -/
theorem bt3_gs_negrow (a b : GaussianRat) :
    gEq (bt3_gs [gNeg a, gNeg b, gNeg b, gNeg a])
      (gNeg (gMul (gOfRat qTwo) (bt3_gs [a, b]))) :=
  bt3_gEq_trans (bt3_gs_neg [a, b, b, a]) (bt3_gNeg_congr (bt3_gs_row4 a b))

set_option maxHeartbeats 1200000 in
/-- The eight positive and eight negative shares of a cancelling position sum to zero. -/
theorem bt3_w_shares_c2 (x0 x1 x2 x3 : GaussianRat) :
    gEq (bt3_gs [x0, x1, x1, x0, x2, x3, x3, x2,
                 gNeg x2, gNeg x3, gNeg x3, gNeg x2, gNeg x0, gNeg x1, gNeg x1, gNeg x0]) gZero := by
  refine bt3_gEq_trans (bt3_gs_cat [x0, x1, x1, x0]
    ([x2, x3, x3, x2] ++ ([gNeg x2, gNeg x3, gNeg x3, gNeg x2] ++ [gNeg x0, gNeg x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gs_cat [x2, x3, x3, x2] ([gNeg x2, gNeg x3, gNeg x3, gNeg x2] ++ [gNeg x0, gNeg x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gs_cat [gNeg x2, gNeg x3, gNeg x3, gNeg x2] [gNeg x0, gNeg x1, gNeg x1, gNeg x0]))) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gs_row4 x0 x1)
      (bt3_gAdd_congr (bt3_gs_row4 x2 x3)
        (bt3_gAdd_congr (bt3_gs_negrow x2 x3) (bt3_gs_negrow x0 x1)))) ?_
  exact bt3_w_cancel4' (gMul (gOfRat qTwo) (bt3_gs [x0, x1])) (gMul (gOfRat qTwo) (bt3_gs [x2, x3]))

set_option maxHeartbeats 1200000 in
/-- The mixed-sign cancelling position also sums to zero. -/
theorem bt3_w_shares_c3 (x0 x1 x2 x3 : GaussianRat) :
    gEq (bt3_gs [x0, x1, gNeg x1, gNeg x0, x2, x3, gNeg x3, gNeg x2,
                 gNeg x2, gNeg x3, x3, x2, gNeg x0, gNeg x1, x1, x0]) gZero := by
  refine bt3_gEq_trans (bt3_gs_cat [x0, x1, gNeg x1, gNeg x0]
    ([x2, x3, gNeg x3, gNeg x2] ++ ([gNeg x2, gNeg x3, x3, x2] ++ [gNeg x0, gNeg x1, x1, x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gs_cat [x2, x3, gNeg x3, gNeg x2] ([gNeg x2, gNeg x3, x3, x2] ++ [gNeg x0, gNeg x1, x1, x0]))) ?_
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _)
    (bt3_gAdd_congr (bt3_gEq_refl _)
      (bt3_gs_cat [gNeg x2, gNeg x3, x3, x2] [gNeg x0, gNeg x1, x1, x0]))) ?_
  refine bt3_gEq_trans
    (bt3_gAdd_congr (bt3_gs_cancel1 x0 x1)
      (bt3_gAdd_congr (bt3_gs_cancel1 x2 x3)
        (bt3_gAdd_congr (bt3_gs_cancel2 x2 x3) (bt3_gs_cancel2 x0 x1)))) ?_
  exact bt3_gs_zero4

/-! ### The sixteen-summand sums, one lemma per sign pattern -/

set_option maxHeartbeats 1500000 in
/-- The diagonal sign pattern: all sixteen summands are positive. -/
theorem bt3_sum_pos (x0 x1 x2 x3 : GaussianRat) :
    gEq (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x0)) (gZero)))))))))))))))))
      (gMul (bt3_gs [x0, x1, x2, x3]) gQuarter) := by
  refine bt3_gEq_trans
    (bt3_gs_fac gSixteenth [x0, x1, x1, x0, x2, x3, x3, x2, x2, x3, x3, x2, x0, x1, x1, x0]) ?_
  refine bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gSixteenth) (bt3_w_shares_pos x0 x1 x2 x3)) ?_
  exact bt3_gMul_sixteenth_four_mul (bt3_gs [x0, x1, x2, x3])

set_option maxHeartbeats 1500000 in
/-- The first cancelling sign pattern. -/
theorem bt3_sum_c1 (x0 x1 x2 x3 : GaussianRat) :
    gEq (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (gNeg x0)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (gNeg x0)) (gZero))))))))))))))))) gZero := by
  refine bt3_gEq_trans
    (bt3_gs_fac gSixteenth [x0, x1, gNeg x1, gNeg x0, x2, x3, gNeg x3, gNeg x2,
                            x2, x3, gNeg x3, gNeg x2, x0, x1, gNeg x1, gNeg x0]) ?_
  exact bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gSixteenth) (bt3_w_shares_c1 x0 x1 x2 x3))
    (bt3_gMul_zero_r gSixteenth)

set_option maxHeartbeats 1500000 in
/-- The second cancelling sign pattern. -/
theorem bt3_sum_c2 (x0 x1 x2 x3 : GaussianRat) :
    gEq (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (gNeg x0)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (gNeg x0)) (gZero))))))))))))))))) gZero := by
  refine bt3_gEq_trans
    (bt3_gs_fac gSixteenth [x0, x1, x1, x0, x2, x3, x3, x2,
                            gNeg x2, gNeg x3, gNeg x3, gNeg x2, gNeg x0, gNeg x1, gNeg x1, gNeg x0]) ?_
  exact bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gSixteenth) (bt3_w_shares_c2 x0 x1 x2 x3))
    (bt3_gMul_zero_r gSixteenth)

set_option maxHeartbeats 1500000 in
/-- The third cancelling sign pattern. -/
theorem bt3_sum_c3 (x0 x1 x2 x3 : GaussianRat) :
    gEq (gAdd (gMul gSixteenth (x0)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (gNeg x0)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (gNeg x2)) (gAdd (gMul gSixteenth (gNeg x3)) (gAdd (gMul gSixteenth (x3)) (gAdd (gMul gSixteenth (x2)) (gAdd (gMul gSixteenth (gNeg x0)) (gAdd (gMul gSixteenth (gNeg x1)) (gAdd (gMul gSixteenth (x1)) (gAdd (gMul gSixteenth (x0)) (gZero))))))))))))))))) gZero := by
  refine bt3_gEq_trans
    (bt3_gs_fac gSixteenth [x0, x1, gNeg x1, gNeg x0, x2, x3, gNeg x3, gNeg x2,
                            gNeg x2, gNeg x3, x3, x2, gNeg x0, gNeg x1, x1, x0]) ?_
  exact bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl gSixteenth) (bt3_w_shares_c3 x0 x1 x2 x3))
    (bt3_gMul_zero_r gSixteenth)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- A negative coefficient can be carried by either factor. -/
theorem bt3_w_neg_in (a b : GaussianRat) : gEq (gMul (gNeg a) b) (gMul a (gNeg b)) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)
theorem bt3_cf_0_0_0_0 : gEq (bt3_coef 0 0 0 0) gSixteenth := by decide
theorem bt3_cf_0_0_0_1 : gEq (bt3_coef 0 0 0 1) gSixteenth := by decide
theorem bt3_cf_0_0_0_2 : gEq (bt3_coef 0 0 0 2) gSixteenth := by decide
theorem bt3_cf_0_0_0_3 : gEq (bt3_coef 0 0 0 3) gSixteenth := by decide
theorem bt3_cf_0_0_1_0 : gEq (bt3_coef 0 0 1 0) gSixteenth := by decide
theorem bt3_cf_0_0_1_1 : gEq (bt3_coef 0 0 1 1) gSixteenth := by decide
theorem bt3_cf_0_0_1_2 : gEq (bt3_coef 0 0 1 2) gSixteenth := by decide
theorem bt3_cf_0_0_1_3 : gEq (bt3_coef 0 0 1 3) gSixteenth := by decide
theorem bt3_cf_0_0_2_0 : gEq (bt3_coef 0 0 2 0) gSixteenth := by decide
theorem bt3_cf_0_0_2_1 : gEq (bt3_coef 0 0 2 1) gSixteenth := by decide
theorem bt3_cf_0_0_2_2 : gEq (bt3_coef 0 0 2 2) gSixteenth := by decide
theorem bt3_cf_0_0_2_3 : gEq (bt3_coef 0 0 2 3) gSixteenth := by decide
theorem bt3_cf_0_0_3_0 : gEq (bt3_coef 0 0 3 0) gSixteenth := by decide
theorem bt3_cf_0_0_3_1 : gEq (bt3_coef 0 0 3 1) gSixteenth := by decide
theorem bt3_cf_0_0_3_2 : gEq (bt3_coef 0 0 3 2) gSixteenth := by decide
theorem bt3_cf_0_0_3_3 : gEq (bt3_coef 0 0 3 3) gSixteenth := by decide
theorem bt3_cf_0_1_0_0 : gEq (bt3_coef 0 1 0 0) gSixteenth := by decide
theorem bt3_cf_0_1_0_1 : gEq (bt3_coef 0 1 0 1) gSixteenth := by decide
theorem bt3_cf_0_1_0_2 : gEq (bt3_coef 0 1 0 2) gSixteenth := by decide
theorem bt3_cf_0_1_0_3 : gEq (bt3_coef 0 1 0 3) gSixteenth := by decide
theorem bt3_cf_0_1_1_0 : gEq (bt3_coef 0 1 1 0) gSixteenth := by decide
theorem bt3_cf_0_1_1_1 : gEq (bt3_coef 0 1 1 1) gSixteenth := by decide
theorem bt3_cf_0_1_1_2 : gEq (bt3_coef 0 1 1 2) gSixteenth := by decide
theorem bt3_cf_0_1_1_3 : gEq (bt3_coef 0 1 1 3) gSixteenth := by decide
theorem bt3_cf_0_1_2_0 : gEq (bt3_coef 0 1 2 0) gSixteenth := by decide
theorem bt3_cf_0_1_2_1 : gEq (bt3_coef 0 1 2 1) gSixteenth := by decide
theorem bt3_cf_0_1_2_2 : gEq (bt3_coef 0 1 2 2) gSixteenth := by decide
theorem bt3_cf_0_1_2_3 : gEq (bt3_coef 0 1 2 3) gSixteenth := by decide
theorem bt3_cf_0_1_3_0 : gEq (bt3_coef 0 1 3 0) gSixteenth := by decide
theorem bt3_cf_0_1_3_1 : gEq (bt3_coef 0 1 3 1) gSixteenth := by decide
theorem bt3_cf_0_1_3_2 : gEq (bt3_coef 0 1 3 2) gSixteenth := by decide
theorem bt3_cf_0_1_3_3 : gEq (bt3_coef 0 1 3 3) gSixteenth := by decide
theorem bt3_cf_0_2_0_0 : gEq (bt3_coef 0 2 0 0) gSixteenth := by decide
theorem bt3_cf_0_2_0_1 : gEq (bt3_coef 0 2 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_0_2 : gEq (bt3_coef 0 2 0 2) gSixteenth := by decide
theorem bt3_cf_0_2_0_3 : gEq (bt3_coef 0 2 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_1_0 : gEq (bt3_coef 0 2 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_1_1 : gEq (bt3_coef 0 2 1 1) gSixteenth := by decide
theorem bt3_cf_0_2_1_2 : gEq (bt3_coef 0 2 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_1_3 : gEq (bt3_coef 0 2 1 3) gSixteenth := by decide
theorem bt3_cf_0_2_2_0 : gEq (bt3_coef 0 2 2 0) gSixteenth := by decide
theorem bt3_cf_0_2_2_1 : gEq (bt3_coef 0 2 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_2_2 : gEq (bt3_coef 0 2 2 2) gSixteenth := by decide
theorem bt3_cf_0_2_2_3 : gEq (bt3_coef 0 2 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_3_0 : gEq (bt3_coef 0 2 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_3_1 : gEq (bt3_coef 0 2 3 1) gSixteenth := by decide
theorem bt3_cf_0_2_3_2 : gEq (bt3_coef 0 2 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_2_3_3 : gEq (bt3_coef 0 2 3 3) gSixteenth := by decide
theorem bt3_cf_0_3_0_0 : gEq (bt3_coef 0 3 0 0) gSixteenth := by decide
theorem bt3_cf_0_3_0_1 : gEq (bt3_coef 0 3 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_0_2 : gEq (bt3_coef 0 3 0 2) gSixteenth := by decide
theorem bt3_cf_0_3_0_3 : gEq (bt3_coef 0 3 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_1_0 : gEq (bt3_coef 0 3 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_1_1 : gEq (bt3_coef 0 3 1 1) gSixteenth := by decide
theorem bt3_cf_0_3_1_2 : gEq (bt3_coef 0 3 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_1_3 : gEq (bt3_coef 0 3 1 3) gSixteenth := by decide
theorem bt3_cf_0_3_2_0 : gEq (bt3_coef 0 3 2 0) gSixteenth := by decide
theorem bt3_cf_0_3_2_1 : gEq (bt3_coef 0 3 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_2_2 : gEq (bt3_coef 0 3 2 2) gSixteenth := by decide
theorem bt3_cf_0_3_2_3 : gEq (bt3_coef 0 3 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_3_0 : gEq (bt3_coef 0 3 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_3_1 : gEq (bt3_coef 0 3 3 1) gSixteenth := by decide
theorem bt3_cf_0_3_3_2 : gEq (bt3_coef 0 3 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_0_3_3_3 : gEq (bt3_coef 0 3 3 3) gSixteenth := by decide
theorem bt3_cf_1_0_0_0 : gEq (bt3_coef 1 0 0 0) gSixteenth := by decide
theorem bt3_cf_1_0_0_1 : gEq (bt3_coef 1 0 0 1) gSixteenth := by decide
theorem bt3_cf_1_0_0_2 : gEq (bt3_coef 1 0 0 2) gSixteenth := by decide
theorem bt3_cf_1_0_0_3 : gEq (bt3_coef 1 0 0 3) gSixteenth := by decide
theorem bt3_cf_1_0_1_0 : gEq (bt3_coef 1 0 1 0) gSixteenth := by decide
theorem bt3_cf_1_0_1_1 : gEq (bt3_coef 1 0 1 1) gSixteenth := by decide
theorem bt3_cf_1_0_1_2 : gEq (bt3_coef 1 0 1 2) gSixteenth := by decide
theorem bt3_cf_1_0_1_3 : gEq (bt3_coef 1 0 1 3) gSixteenth := by decide
theorem bt3_cf_1_0_2_0 : gEq (bt3_coef 1 0 2 0) gSixteenth := by decide
theorem bt3_cf_1_0_2_1 : gEq (bt3_coef 1 0 2 1) gSixteenth := by decide
theorem bt3_cf_1_0_2_2 : gEq (bt3_coef 1 0 2 2) gSixteenth := by decide
theorem bt3_cf_1_0_2_3 : gEq (bt3_coef 1 0 2 3) gSixteenth := by decide
theorem bt3_cf_1_0_3_0 : gEq (bt3_coef 1 0 3 0) gSixteenth := by decide
theorem bt3_cf_1_0_3_1 : gEq (bt3_coef 1 0 3 1) gSixteenth := by decide
theorem bt3_cf_1_0_3_2 : gEq (bt3_coef 1 0 3 2) gSixteenth := by decide
theorem bt3_cf_1_0_3_3 : gEq (bt3_coef 1 0 3 3) gSixteenth := by decide
theorem bt3_cf_1_1_0_0 : gEq (bt3_coef 1 1 0 0) gSixteenth := by decide
theorem bt3_cf_1_1_0_1 : gEq (bt3_coef 1 1 0 1) gSixteenth := by decide
theorem bt3_cf_1_1_0_2 : gEq (bt3_coef 1 1 0 2) gSixteenth := by decide
theorem bt3_cf_1_1_0_3 : gEq (bt3_coef 1 1 0 3) gSixteenth := by decide
theorem bt3_cf_1_1_1_0 : gEq (bt3_coef 1 1 1 0) gSixteenth := by decide
theorem bt3_cf_1_1_1_1 : gEq (bt3_coef 1 1 1 1) gSixteenth := by decide
theorem bt3_cf_1_1_1_2 : gEq (bt3_coef 1 1 1 2) gSixteenth := by decide
theorem bt3_cf_1_1_1_3 : gEq (bt3_coef 1 1 1 3) gSixteenth := by decide
theorem bt3_cf_1_1_2_0 : gEq (bt3_coef 1 1 2 0) gSixteenth := by decide
theorem bt3_cf_1_1_2_1 : gEq (bt3_coef 1 1 2 1) gSixteenth := by decide
theorem bt3_cf_1_1_2_2 : gEq (bt3_coef 1 1 2 2) gSixteenth := by decide
theorem bt3_cf_1_1_2_3 : gEq (bt3_coef 1 1 2 3) gSixteenth := by decide
theorem bt3_cf_1_1_3_0 : gEq (bt3_coef 1 1 3 0) gSixteenth := by decide
theorem bt3_cf_1_1_3_1 : gEq (bt3_coef 1 1 3 1) gSixteenth := by decide
theorem bt3_cf_1_1_3_2 : gEq (bt3_coef 1 1 3 2) gSixteenth := by decide
theorem bt3_cf_1_1_3_3 : gEq (bt3_coef 1 1 3 3) gSixteenth := by decide
theorem bt3_cf_1_2_0_0 : gEq (bt3_coef 1 2 0 0) gSixteenth := by decide
theorem bt3_cf_1_2_0_1 : gEq (bt3_coef 1 2 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_0_2 : gEq (bt3_coef 1 2 0 2) gSixteenth := by decide
theorem bt3_cf_1_2_0_3 : gEq (bt3_coef 1 2 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_1_0 : gEq (bt3_coef 1 2 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_1_1 : gEq (bt3_coef 1 2 1 1) gSixteenth := by decide
theorem bt3_cf_1_2_1_2 : gEq (bt3_coef 1 2 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_1_3 : gEq (bt3_coef 1 2 1 3) gSixteenth := by decide
theorem bt3_cf_1_2_2_0 : gEq (bt3_coef 1 2 2 0) gSixteenth := by decide
theorem bt3_cf_1_2_2_1 : gEq (bt3_coef 1 2 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_2_2 : gEq (bt3_coef 1 2 2 2) gSixteenth := by decide
theorem bt3_cf_1_2_2_3 : gEq (bt3_coef 1 2 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_3_0 : gEq (bt3_coef 1 2 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_3_1 : gEq (bt3_coef 1 2 3 1) gSixteenth := by decide
theorem bt3_cf_1_2_3_2 : gEq (bt3_coef 1 2 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_2_3_3 : gEq (bt3_coef 1 2 3 3) gSixteenth := by decide
theorem bt3_cf_1_3_0_0 : gEq (bt3_coef 1 3 0 0) gSixteenth := by decide
theorem bt3_cf_1_3_0_1 : gEq (bt3_coef 1 3 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_0_2 : gEq (bt3_coef 1 3 0 2) gSixteenth := by decide
theorem bt3_cf_1_3_0_3 : gEq (bt3_coef 1 3 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_1_0 : gEq (bt3_coef 1 3 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_1_1 : gEq (bt3_coef 1 3 1 1) gSixteenth := by decide
theorem bt3_cf_1_3_1_2 : gEq (bt3_coef 1 3 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_1_3 : gEq (bt3_coef 1 3 1 3) gSixteenth := by decide
theorem bt3_cf_1_3_2_0 : gEq (bt3_coef 1 3 2 0) gSixteenth := by decide
theorem bt3_cf_1_3_2_1 : gEq (bt3_coef 1 3 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_2_2 : gEq (bt3_coef 1 3 2 2) gSixteenth := by decide
theorem bt3_cf_1_3_2_3 : gEq (bt3_coef 1 3 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_3_0 : gEq (bt3_coef 1 3 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_3_1 : gEq (bt3_coef 1 3 3 1) gSixteenth := by decide
theorem bt3_cf_1_3_3_2 : gEq (bt3_coef 1 3 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_1_3_3_3 : gEq (bt3_coef 1 3 3 3) gSixteenth := by decide
theorem bt3_cf_2_0_0_0 : gEq (bt3_coef 2 0 0 0) gSixteenth := by decide
theorem bt3_cf_2_0_0_1 : gEq (bt3_coef 2 0 0 1) gSixteenth := by decide
theorem bt3_cf_2_0_0_2 : gEq (bt3_coef 2 0 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_0_3 : gEq (bt3_coef 2 0 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_1_0 : gEq (bt3_coef 2 0 1 0) gSixteenth := by decide
theorem bt3_cf_2_0_1_1 : gEq (bt3_coef 2 0 1 1) gSixteenth := by decide
theorem bt3_cf_2_0_1_2 : gEq (bt3_coef 2 0 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_1_3 : gEq (bt3_coef 2 0 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_2_0 : gEq (bt3_coef 2 0 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_2_1 : gEq (bt3_coef 2 0 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_2_2 : gEq (bt3_coef 2 0 2 2) gSixteenth := by decide
theorem bt3_cf_2_0_2_3 : gEq (bt3_coef 2 0 2 3) gSixteenth := by decide
theorem bt3_cf_2_0_3_0 : gEq (bt3_coef 2 0 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_3_1 : gEq (bt3_coef 2 0 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_0_3_2 : gEq (bt3_coef 2 0 3 2) gSixteenth := by decide
theorem bt3_cf_2_0_3_3 : gEq (bt3_coef 2 0 3 3) gSixteenth := by decide
theorem bt3_cf_2_1_0_0 : gEq (bt3_coef 2 1 0 0) gSixteenth := by decide
theorem bt3_cf_2_1_0_1 : gEq (bt3_coef 2 1 0 1) gSixteenth := by decide
theorem bt3_cf_2_1_0_2 : gEq (bt3_coef 2 1 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_0_3 : gEq (bt3_coef 2 1 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_1_0 : gEq (bt3_coef 2 1 1 0) gSixteenth := by decide
theorem bt3_cf_2_1_1_1 : gEq (bt3_coef 2 1 1 1) gSixteenth := by decide
theorem bt3_cf_2_1_1_2 : gEq (bt3_coef 2 1 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_1_3 : gEq (bt3_coef 2 1 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_2_0 : gEq (bt3_coef 2 1 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_2_1 : gEq (bt3_coef 2 1 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_2_2 : gEq (bt3_coef 2 1 2 2) gSixteenth := by decide
theorem bt3_cf_2_1_2_3 : gEq (bt3_coef 2 1 2 3) gSixteenth := by decide
theorem bt3_cf_2_1_3_0 : gEq (bt3_coef 2 1 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_3_1 : gEq (bt3_coef 2 1 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_1_3_2 : gEq (bt3_coef 2 1 3 2) gSixteenth := by decide
theorem bt3_cf_2_1_3_3 : gEq (bt3_coef 2 1 3 3) gSixteenth := by decide
theorem bt3_cf_2_2_0_0 : gEq (bt3_coef 2 2 0 0) gSixteenth := by decide
theorem bt3_cf_2_2_0_1 : gEq (bt3_coef 2 2 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_0_2 : gEq (bt3_coef 2 2 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_0_3 : gEq (bt3_coef 2 2 0 3) gSixteenth := by decide
theorem bt3_cf_2_2_1_0 : gEq (bt3_coef 2 2 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_1_1 : gEq (bt3_coef 2 2 1 1) gSixteenth := by decide
theorem bt3_cf_2_2_1_2 : gEq (bt3_coef 2 2 1 2) gSixteenth := by decide
theorem bt3_cf_2_2_1_3 : gEq (bt3_coef 2 2 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_2_0 : gEq (bt3_coef 2 2 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_2_1 : gEq (bt3_coef 2 2 2 1) gSixteenth := by decide
theorem bt3_cf_2_2_2_2 : gEq (bt3_coef 2 2 2 2) gSixteenth := by decide
theorem bt3_cf_2_2_2_3 : gEq (bt3_coef 2 2 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_3_0 : gEq (bt3_coef 2 2 3 0) gSixteenth := by decide
theorem bt3_cf_2_2_3_1 : gEq (bt3_coef 2 2 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_3_2 : gEq (bt3_coef 2 2 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_2_3_3 : gEq (bt3_coef 2 2 3 3) gSixteenth := by decide
theorem bt3_cf_2_3_0_0 : gEq (bt3_coef 2 3 0 0) gSixteenth := by decide
theorem bt3_cf_2_3_0_1 : gEq (bt3_coef 2 3 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_0_2 : gEq (bt3_coef 2 3 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_0_3 : gEq (bt3_coef 2 3 0 3) gSixteenth := by decide
theorem bt3_cf_2_3_1_0 : gEq (bt3_coef 2 3 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_1_1 : gEq (bt3_coef 2 3 1 1) gSixteenth := by decide
theorem bt3_cf_2_3_1_2 : gEq (bt3_coef 2 3 1 2) gSixteenth := by decide
theorem bt3_cf_2_3_1_3 : gEq (bt3_coef 2 3 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_2_0 : gEq (bt3_coef 2 3 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_2_1 : gEq (bt3_coef 2 3 2 1) gSixteenth := by decide
theorem bt3_cf_2_3_2_2 : gEq (bt3_coef 2 3 2 2) gSixteenth := by decide
theorem bt3_cf_2_3_2_3 : gEq (bt3_coef 2 3 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_3_0 : gEq (bt3_coef 2 3 3 0) gSixteenth := by decide
theorem bt3_cf_2_3_3_1 : gEq (bt3_coef 2 3 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_3_2 : gEq (bt3_coef 2 3 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_2_3_3_3 : gEq (bt3_coef 2 3 3 3) gSixteenth := by decide
theorem bt3_cf_3_0_0_0 : gEq (bt3_coef 3 0 0 0) gSixteenth := by decide
theorem bt3_cf_3_0_0_1 : gEq (bt3_coef 3 0 0 1) gSixteenth := by decide
theorem bt3_cf_3_0_0_2 : gEq (bt3_coef 3 0 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_0_3 : gEq (bt3_coef 3 0 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_1_0 : gEq (bt3_coef 3 0 1 0) gSixteenth := by decide
theorem bt3_cf_3_0_1_1 : gEq (bt3_coef 3 0 1 1) gSixteenth := by decide
theorem bt3_cf_3_0_1_2 : gEq (bt3_coef 3 0 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_1_3 : gEq (bt3_coef 3 0 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_2_0 : gEq (bt3_coef 3 0 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_2_1 : gEq (bt3_coef 3 0 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_2_2 : gEq (bt3_coef 3 0 2 2) gSixteenth := by decide
theorem bt3_cf_3_0_2_3 : gEq (bt3_coef 3 0 2 3) gSixteenth := by decide
theorem bt3_cf_3_0_3_0 : gEq (bt3_coef 3 0 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_3_1 : gEq (bt3_coef 3 0 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_0_3_2 : gEq (bt3_coef 3 0 3 2) gSixteenth := by decide
theorem bt3_cf_3_0_3_3 : gEq (bt3_coef 3 0 3 3) gSixteenth := by decide
theorem bt3_cf_3_1_0_0 : gEq (bt3_coef 3 1 0 0) gSixteenth := by decide
theorem bt3_cf_3_1_0_1 : gEq (bt3_coef 3 1 0 1) gSixteenth := by decide
theorem bt3_cf_3_1_0_2 : gEq (bt3_coef 3 1 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_0_3 : gEq (bt3_coef 3 1 0 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_1_0 : gEq (bt3_coef 3 1 1 0) gSixteenth := by decide
theorem bt3_cf_3_1_1_1 : gEq (bt3_coef 3 1 1 1) gSixteenth := by decide
theorem bt3_cf_3_1_1_2 : gEq (bt3_coef 3 1 1 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_1_3 : gEq (bt3_coef 3 1 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_2_0 : gEq (bt3_coef 3 1 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_2_1 : gEq (bt3_coef 3 1 2 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_2_2 : gEq (bt3_coef 3 1 2 2) gSixteenth := by decide
theorem bt3_cf_3_1_2_3 : gEq (bt3_coef 3 1 2 3) gSixteenth := by decide
theorem bt3_cf_3_1_3_0 : gEq (bt3_coef 3 1 3 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_3_1 : gEq (bt3_coef 3 1 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_1_3_2 : gEq (bt3_coef 3 1 3 2) gSixteenth := by decide
theorem bt3_cf_3_1_3_3 : gEq (bt3_coef 3 1 3 3) gSixteenth := by decide
theorem bt3_cf_3_2_0_0 : gEq (bt3_coef 3 2 0 0) gSixteenth := by decide
theorem bt3_cf_3_2_0_1 : gEq (bt3_coef 3 2 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_0_2 : gEq (bt3_coef 3 2 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_0_3 : gEq (bt3_coef 3 2 0 3) gSixteenth := by decide
theorem bt3_cf_3_2_1_0 : gEq (bt3_coef 3 2 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_1_1 : gEq (bt3_coef 3 2 1 1) gSixteenth := by decide
theorem bt3_cf_3_2_1_2 : gEq (bt3_coef 3 2 1 2) gSixteenth := by decide
theorem bt3_cf_3_2_1_3 : gEq (bt3_coef 3 2 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_2_0 : gEq (bt3_coef 3 2 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_2_1 : gEq (bt3_coef 3 2 2 1) gSixteenth := by decide
theorem bt3_cf_3_2_2_2 : gEq (bt3_coef 3 2 2 2) gSixteenth := by decide
theorem bt3_cf_3_2_2_3 : gEq (bt3_coef 3 2 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_3_0 : gEq (bt3_coef 3 2 3 0) gSixteenth := by decide
theorem bt3_cf_3_2_3_1 : gEq (bt3_coef 3 2 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_3_2 : gEq (bt3_coef 3 2 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_2_3_3 : gEq (bt3_coef 3 2 3 3) gSixteenth := by decide
theorem bt3_cf_3_3_0_0 : gEq (bt3_coef 3 3 0 0) gSixteenth := by decide
theorem bt3_cf_3_3_0_1 : gEq (bt3_coef 3 3 0 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_0_2 : gEq (bt3_coef 3 3 0 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_0_3 : gEq (bt3_coef 3 3 0 3) gSixteenth := by decide
theorem bt3_cf_3_3_1_0 : gEq (bt3_coef 3 3 1 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_1_1 : gEq (bt3_coef 3 3 1 1) gSixteenth := by decide
theorem bt3_cf_3_3_1_2 : gEq (bt3_coef 3 3 1 2) gSixteenth := by decide
theorem bt3_cf_3_3_1_3 : gEq (bt3_coef 3 3 1 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_2_0 : gEq (bt3_coef 3 3 2 0) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_2_1 : gEq (bt3_coef 3 3 2 1) gSixteenth := by decide
theorem bt3_cf_3_3_2_2 : gEq (bt3_coef 3 3 2 2) gSixteenth := by decide
theorem bt3_cf_3_3_2_3 : gEq (bt3_coef 3 3 2 3) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_3_0 : gEq (bt3_coef 3 3 3 0) gSixteenth := by decide
theorem bt3_cf_3_3_3_1 : gEq (bt3_coef 3 3 3 1) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_3_2 : gEq (bt3_coef 3 3 3 2) (gNeg gSixteenth) := by decide
theorem bt3_cf_3_3_3_3 : gEq (bt3_coef 3 3 3 3) gSixteenth := by decide

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_gs_p1032 (a b c d : GaussianRat) :
    gEq (bt3_gs [b, a, d, c]) (bt3_gs [a, b, c, d]) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [bt3_gs, List.foldr, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_gs_p2301 (a b c d : GaussianRat) :
    gEq (bt3_gs [c, d, a, b]) (bt3_gs [a, b, c, d]) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [bt3_gs, List.foldr, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_gs_p3210 (a b c d : GaussianRat) :
    gEq (bt3_gs [d, c, b, a]) (bt3_gs [a, b, c, d]) := by
  (refine ⟨?_, ?_⟩) <;> (simp only [bt3_gs, List.foldr, gEq, gAdd, gMul, gNeg, gSub, gZero, gOne, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qOne, qZero, qHalf, qQuarter, Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul] <;> try omega)
set_option maxHeartbeats 2000000 in
theorem bt3_leaf_00 (rho : Mat4) :
    gEq (bt3_red rho 0 0) (mScale (gMul (tr4 rho) gQuarter) I4 0 0) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_0, bt3_Pr_0_1_0, bt3_Pr_0_2_0, bt3_Pr_0_3_0, bt3_Pr_1_0_0, bt3_Pr_1_1_0, bt3_Pr_1_2_0, bt3_Pr_1_3_0, bt3_Pr_2_0_0, bt3_Pr_2_1_0, bt3_Pr_2_2_0, bt3_Pr_2_3_0, bt3_Pr_3_0_0, bt3_Pr_3_1_0, bt3_Pr_3_2_0, bt3_Pr_3_3_0]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_0_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_0_0) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_pos (rho 0 0) (rho 1 1) (rho 2 2) (rho 3 3)) ?_
  rw [mScale, I4, mOne]
  rw [tr4, mTr, bt3_finRange4]
  exact bt3_gEq_symm (bt3_gMul_one_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_01 (rho : Mat4) :
    gEq (bt3_red rho 0 1) (mScale (gMul (tr4 rho) gQuarter) I4 0 1) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_0, bt3_Pr_0_0_1, bt3_Pr_0_1_0, bt3_Pr_0_1_1, bt3_Pr_0_2_0, bt3_Pr_0_2_1, bt3_Pr_0_3_0, bt3_Pr_0_3_1, bt3_Pr_1_0_0, bt3_Pr_1_0_1, bt3_Pr_1_1_0, bt3_Pr_1_1_1, bt3_Pr_1_2_0, bt3_Pr_1_2_1, bt3_Pr_1_3_0, bt3_Pr_1_3_1, bt3_Pr_2_0_0, bt3_Pr_2_0_1, bt3_Pr_2_1_0, bt3_Pr_2_1_1, bt3_Pr_2_2_0, bt3_Pr_2_2_1, bt3_Pr_2_3_0, bt3_Pr_2_3_1, bt3_Pr_3_0_0, bt3_Pr_3_0_1, bt3_Pr_3_1_0, bt3_Pr_3_1_1, bt3_Pr_3_2_0, bt3_Pr_3_2_1, bt3_Pr_3_3_0, bt3_Pr_3_3_1]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_0_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_0_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c1 (rho 0 1) (rho 1 0) (rho 2 3) (rho 3 2)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_02 (rho : Mat4) :
    gEq (bt3_red rho 0 2) (mScale (gMul (tr4 rho) gQuarter) I4 0 2) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_0, bt3_Pr_0_0_2, bt3_Pr_0_1_0, bt3_Pr_0_1_2, bt3_Pr_0_2_0, bt3_Pr_0_2_2, bt3_Pr_0_3_0, bt3_Pr_0_3_2, bt3_Pr_1_0_0, bt3_Pr_1_0_2, bt3_Pr_1_1_0, bt3_Pr_1_1_2, bt3_Pr_1_2_0, bt3_Pr_1_2_2, bt3_Pr_1_3_0, bt3_Pr_1_3_2, bt3_Pr_2_0_0, bt3_Pr_2_0_2, bt3_Pr_2_1_0, bt3_Pr_2_1_2, bt3_Pr_2_2_0, bt3_Pr_2_2_2, bt3_Pr_2_3_0, bt3_Pr_2_3_2, bt3_Pr_3_0_0, bt3_Pr_3_0_2, bt3_Pr_3_1_0, bt3_Pr_3_1_2, bt3_Pr_3_2_0, bt3_Pr_3_2_2, bt3_Pr_3_3_0, bt3_Pr_3_3_2]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_0_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_0_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c2 (rho 0 2) (rho 1 3) (rho 2 0) (rho 3 1)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_03 (rho : Mat4) :
    gEq (bt3_red rho 0 3) (mScale (gMul (tr4 rho) gQuarter) I4 0 3) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_0, bt3_Pr_0_0_3, bt3_Pr_0_1_0, bt3_Pr_0_1_3, bt3_Pr_0_2_0, bt3_Pr_0_2_3, bt3_Pr_0_3_0, bt3_Pr_0_3_3, bt3_Pr_1_0_0, bt3_Pr_1_0_3, bt3_Pr_1_1_0, bt3_Pr_1_1_3, bt3_Pr_1_2_0, bt3_Pr_1_2_3, bt3_Pr_1_3_0, bt3_Pr_1_3_3, bt3_Pr_2_0_0, bt3_Pr_2_0_3, bt3_Pr_2_1_0, bt3_Pr_2_1_3, bt3_Pr_2_2_0, bt3_Pr_2_2_3, bt3_Pr_2_3_0, bt3_Pr_2_3_3, bt3_Pr_3_0_0, bt3_Pr_3_0_3, bt3_Pr_3_1_0, bt3_Pr_3_1_3, bt3_Pr_3_2_0, bt3_Pr_3_2_3, bt3_Pr_3_3_0, bt3_Pr_3_3_3]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_0_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_0_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_0_3) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c3 (rho 0 3) (rho 1 2) (rho 2 1) (rho 3 0)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_10 (rho : Mat4) :
    gEq (bt3_red rho 1 0) (mScale (gMul (tr4 rho) gQuarter) I4 1 0) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_1, bt3_Pr_0_0_0, bt3_Pr_0_1_1, bt3_Pr_0_1_0, bt3_Pr_0_2_1, bt3_Pr_0_2_0, bt3_Pr_0_3_1, bt3_Pr_0_3_0, bt3_Pr_1_0_1, bt3_Pr_1_0_0, bt3_Pr_1_1_1, bt3_Pr_1_1_0, bt3_Pr_1_2_1, bt3_Pr_1_2_0, bt3_Pr_1_3_1, bt3_Pr_1_3_0, bt3_Pr_2_0_1, bt3_Pr_2_0_0, bt3_Pr_2_1_1, bt3_Pr_2_1_0, bt3_Pr_2_2_1, bt3_Pr_2_2_0, bt3_Pr_2_3_1, bt3_Pr_2_3_0, bt3_Pr_3_0_1, bt3_Pr_3_0_0, bt3_Pr_3_1_1, bt3_Pr_3_1_0, bt3_Pr_3_2_1, bt3_Pr_3_2_0, bt3_Pr_3_3_1, bt3_Pr_3_3_0]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_1_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_1_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c1 (rho 1 0) (rho 0 1) (rho 3 2) (rho 2 3)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_11 (rho : Mat4) :
    gEq (bt3_red rho 1 1) (mScale (gMul (tr4 rho) gQuarter) I4 1 1) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_1, bt3_Pr_0_1_1, bt3_Pr_0_2_1, bt3_Pr_0_3_1, bt3_Pr_1_0_1, bt3_Pr_1_1_1, bt3_Pr_1_2_1, bt3_Pr_1_3_1, bt3_Pr_2_0_1, bt3_Pr_2_1_1, bt3_Pr_2_2_1, bt3_Pr_2_3_1, bt3_Pr_3_0_1, bt3_Pr_3_1_1, bt3_Pr_3_2_1, bt3_Pr_3_3_1]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_1_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_1_1) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_pos (rho 1 1) (rho 0 0) (rho 3 3) (rho 2 2)) ?_
  rw [mScale, I4, mOne]
  rw [tr4, mTr, bt3_finRange4]
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gs_p1032 (rho 0 0) (rho 1 1) (rho 2 2) (rho 3 3)) (bt3_gEq_refl gQuarter)) ?_
  exact bt3_gEq_symm (bt3_gMul_one_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_12 (rho : Mat4) :
    gEq (bt3_red rho 1 2) (mScale (gMul (tr4 rho) gQuarter) I4 1 2) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_1, bt3_Pr_0_0_2, bt3_Pr_0_1_1, bt3_Pr_0_1_2, bt3_Pr_0_2_1, bt3_Pr_0_2_2, bt3_Pr_0_3_1, bt3_Pr_0_3_2, bt3_Pr_1_0_1, bt3_Pr_1_0_2, bt3_Pr_1_1_1, bt3_Pr_1_1_2, bt3_Pr_1_2_1, bt3_Pr_1_2_2, bt3_Pr_1_3_1, bt3_Pr_1_3_2, bt3_Pr_2_0_1, bt3_Pr_2_0_2, bt3_Pr_2_1_1, bt3_Pr_2_1_2, bt3_Pr_2_2_1, bt3_Pr_2_2_2, bt3_Pr_2_3_1, bt3_Pr_2_3_2, bt3_Pr_3_0_1, bt3_Pr_3_0_2, bt3_Pr_3_1_1, bt3_Pr_3_1_2, bt3_Pr_3_2_1, bt3_Pr_3_2_2, bt3_Pr_3_3_1, bt3_Pr_3_3_2]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_1_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_1_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_1_2) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c3 (rho 1 2) (rho 0 3) (rho 3 0) (rho 2 1)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_13 (rho : Mat4) :
    gEq (bt3_red rho 1 3) (mScale (gMul (tr4 rho) gQuarter) I4 1 3) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_1, bt3_Pr_0_0_3, bt3_Pr_0_1_1, bt3_Pr_0_1_3, bt3_Pr_0_2_1, bt3_Pr_0_2_3, bt3_Pr_0_3_1, bt3_Pr_0_3_3, bt3_Pr_1_0_1, bt3_Pr_1_0_3, bt3_Pr_1_1_1, bt3_Pr_1_1_3, bt3_Pr_1_2_1, bt3_Pr_1_2_3, bt3_Pr_1_3_1, bt3_Pr_1_3_3, bt3_Pr_2_0_1, bt3_Pr_2_0_3, bt3_Pr_2_1_1, bt3_Pr_2_1_3, bt3_Pr_2_2_1, bt3_Pr_2_2_3, bt3_Pr_2_3_1, bt3_Pr_2_3_3, bt3_Pr_3_0_1, bt3_Pr_3_0_3, bt3_Pr_3_1_1, bt3_Pr_3_1_3, bt3_Pr_3_2_1, bt3_Pr_3_2_3, bt3_Pr_3_3_1, bt3_Pr_3_3_3]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_1_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_1_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c2 (rho 1 3) (rho 0 2) (rho 3 1) (rho 2 0)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_20 (rho : Mat4) :
    gEq (bt3_red rho 2 0) (mScale (gMul (tr4 rho) gQuarter) I4 2 0) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_2, bt3_Pr_0_0_0, bt3_Pr_0_1_2, bt3_Pr_0_1_0, bt3_Pr_0_2_2, bt3_Pr_0_2_0, bt3_Pr_0_3_2, bt3_Pr_0_3_0, bt3_Pr_1_0_2, bt3_Pr_1_0_0, bt3_Pr_1_1_2, bt3_Pr_1_1_0, bt3_Pr_1_2_2, bt3_Pr_1_2_0, bt3_Pr_1_3_2, bt3_Pr_1_3_0, bt3_Pr_2_0_2, bt3_Pr_2_0_0, bt3_Pr_2_1_2, bt3_Pr_2_1_0, bt3_Pr_2_2_2, bt3_Pr_2_2_0, bt3_Pr_2_3_2, bt3_Pr_2_3_0, bt3_Pr_3_0_2, bt3_Pr_3_0_0, bt3_Pr_3_1_2, bt3_Pr_3_1_0, bt3_Pr_3_2_2, bt3_Pr_3_2_0, bt3_Pr_3_3_2, bt3_Pr_3_3_0]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_2_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_2_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c2 (rho 2 0) (rho 3 1) (rho 0 2) (rho 1 3)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_21 (rho : Mat4) :
    gEq (bt3_red rho 2 1) (mScale (gMul (tr4 rho) gQuarter) I4 2 1) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_2, bt3_Pr_0_0_1, bt3_Pr_0_1_2, bt3_Pr_0_1_1, bt3_Pr_0_2_2, bt3_Pr_0_2_1, bt3_Pr_0_3_2, bt3_Pr_0_3_1, bt3_Pr_1_0_2, bt3_Pr_1_0_1, bt3_Pr_1_1_2, bt3_Pr_1_1_1, bt3_Pr_1_2_2, bt3_Pr_1_2_1, bt3_Pr_1_3_2, bt3_Pr_1_3_1, bt3_Pr_2_0_2, bt3_Pr_2_0_1, bt3_Pr_2_1_2, bt3_Pr_2_1_1, bt3_Pr_2_2_2, bt3_Pr_2_2_1, bt3_Pr_2_3_2, bt3_Pr_2_3_1, bt3_Pr_3_0_2, bt3_Pr_3_0_1, bt3_Pr_3_1_2, bt3_Pr_3_1_1, bt3_Pr_3_2_2, bt3_Pr_3_2_1, bt3_Pr_3_3_2, bt3_Pr_3_3_1]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_2_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_2_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_2_1) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c3 (rho 2 1) (rho 3 0) (rho 0 3) (rho 1 2)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_22 (rho : Mat4) :
    gEq (bt3_red rho 2 2) (mScale (gMul (tr4 rho) gQuarter) I4 2 2) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_2, bt3_Pr_0_1_2, bt3_Pr_0_2_2, bt3_Pr_0_3_2, bt3_Pr_1_0_2, bt3_Pr_1_1_2, bt3_Pr_1_2_2, bt3_Pr_1_3_2, bt3_Pr_2_0_2, bt3_Pr_2_1_2, bt3_Pr_2_2_2, bt3_Pr_2_3_2, bt3_Pr_3_0_2, bt3_Pr_3_1_2, bt3_Pr_3_2_2, bt3_Pr_3_3_2]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_2_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_2_2) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_pos (rho 2 2) (rho 3 3) (rho 0 0) (rho 1 1)) ?_
  rw [mScale, I4, mOne]
  rw [tr4, mTr, bt3_finRange4]
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gs_p2301 (rho 0 0) (rho 1 1) (rho 2 2) (rho 3 3)) (bt3_gEq_refl gQuarter)) ?_
  exact bt3_gEq_symm (bt3_gMul_one_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_23 (rho : Mat4) :
    gEq (bt3_red rho 2 3) (mScale (gMul (tr4 rho) gQuarter) I4 2 3) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_2, bt3_Pr_0_0_3, bt3_Pr_0_1_2, bt3_Pr_0_1_3, bt3_Pr_0_2_2, bt3_Pr_0_2_3, bt3_Pr_0_3_2, bt3_Pr_0_3_3, bt3_Pr_1_0_2, bt3_Pr_1_0_3, bt3_Pr_1_1_2, bt3_Pr_1_1_3, bt3_Pr_1_2_2, bt3_Pr_1_2_3, bt3_Pr_1_3_2, bt3_Pr_1_3_3, bt3_Pr_2_0_2, bt3_Pr_2_0_3, bt3_Pr_2_1_2, bt3_Pr_2_1_3, bt3_Pr_2_2_2, bt3_Pr_2_2_3, bt3_Pr_2_3_2, bt3_Pr_2_3_3, bt3_Pr_3_0_2, bt3_Pr_3_0_3, bt3_Pr_3_1_2, bt3_Pr_3_1_3, bt3_Pr_3_2_2, bt3_Pr_3_2_3, bt3_Pr_3_3_2, bt3_Pr_3_3_3]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_2_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_2_3) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c1 (rho 2 3) (rho 3 2) (rho 0 1) (rho 1 0)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_30 (rho : Mat4) :
    gEq (bt3_red rho 3 0) (mScale (gMul (tr4 rho) gQuarter) I4 3 0) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_3, bt3_Pr_0_0_0, bt3_Pr_0_1_3, bt3_Pr_0_1_0, bt3_Pr_0_2_3, bt3_Pr_0_2_0, bt3_Pr_0_3_3, bt3_Pr_0_3_0, bt3_Pr_1_0_3, bt3_Pr_1_0_0, bt3_Pr_1_1_3, bt3_Pr_1_1_0, bt3_Pr_1_2_3, bt3_Pr_1_2_0, bt3_Pr_1_3_3, bt3_Pr_1_3_0, bt3_Pr_2_0_3, bt3_Pr_2_0_0, bt3_Pr_2_1_3, bt3_Pr_2_1_0, bt3_Pr_2_2_3, bt3_Pr_2_2_0, bt3_Pr_2_3_3, bt3_Pr_2_3_0, bt3_Pr_3_0_3, bt3_Pr_3_0_0, bt3_Pr_3_1_3, bt3_Pr_3_1_0, bt3_Pr_3_2_3, bt3_Pr_3_2_0, bt3_Pr_3_3_3, bt3_Pr_3_3_0]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 3)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_3_0) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 1)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_3_0) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_3_0) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c3 (rho 3 0) (rho 2 1) (rho 1 2) (rho 0 3)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_31 (rho : Mat4) :
    gEq (bt3_red rho 3 1) (mScale (gMul (tr4 rho) gQuarter) I4 3 1) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_3, bt3_Pr_0_0_1, bt3_Pr_0_1_3, bt3_Pr_0_1_1, bt3_Pr_0_2_3, bt3_Pr_0_2_1, bt3_Pr_0_3_3, bt3_Pr_0_3_1, bt3_Pr_1_0_3, bt3_Pr_1_0_1, bt3_Pr_1_1_3, bt3_Pr_1_1_1, bt3_Pr_1_2_3, bt3_Pr_1_2_1, bt3_Pr_1_3_3, bt3_Pr_1_3_1, bt3_Pr_2_0_3, bt3_Pr_2_0_1, bt3_Pr_2_1_3, bt3_Pr_2_1_1, bt3_Pr_2_2_3, bt3_Pr_2_2_1, bt3_Pr_2_3_3, bt3_Pr_2_3_1, bt3_Pr_3_0_3, bt3_Pr_3_0_1, bt3_Pr_3_1_3, bt3_Pr_3_1_1, bt3_Pr_3_2_3, bt3_Pr_3_2_1, bt3_Pr_3_3_3, bt3_Pr_3_3_1]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_3_1) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_0_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_1_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 2)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_0_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_1_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 0)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_3_1) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 1)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c2 (rho 3 1) (rho 2 0) (rho 1 3) (rho 0 2)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_32 (rho : Mat4) :
    gEq (bt3_red rho 3 2) (mScale (gMul (tr4 rho) gQuarter) I4 3 2) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_3, bt3_Pr_0_0_2, bt3_Pr_0_1_3, bt3_Pr_0_1_2, bt3_Pr_0_2_3, bt3_Pr_0_2_2, bt3_Pr_0_3_3, bt3_Pr_0_3_2, bt3_Pr_1_0_3, bt3_Pr_1_0_2, bt3_Pr_1_1_3, bt3_Pr_1_1_2, bt3_Pr_1_2_3, bt3_Pr_1_2_2, bt3_Pr_1_3_3, bt3_Pr_1_3_2, bt3_Pr_2_0_3, bt3_Pr_2_0_2, bt3_Pr_2_1_3, bt3_Pr_2_1_2, bt3_Pr_2_2_3, bt3_Pr_2_2_2, bt3_Pr_2_3_3, bt3_Pr_2_3_2, bt3_Pr_3_0_3, bt3_Pr_3_0_2, bt3_Pr_3_1_3, bt3_Pr_3_1_2, bt3_Pr_3_2_3, bt3_Pr_3_2_2, bt3_Pr_3_3_3, bt3_Pr_3_3_2]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_2_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_0_3_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_2_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_1_3_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_2_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 0 1)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_2_3_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 1 0)))) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_3_2) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_2_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 2 3)))) (bt3_gAdd_congr (bt3_gEq_trans (bt3_gMul_congr (bt3_cf_3_3_3_2) (bt3_gEq_refl _)) (bt3_w_neg_in gSixteenth ((rho 3 2)))) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_c1 (rho 3 2) (rho 2 3) (rho 1 0) (rho 0 1)) ?_
  rw [mScale, I4, mOne]
  show gEq gZero (gMul (gMul (tr4 rho) gQuarter) gZero)
  exact bt3_gEq_symm (bt3_gMul_zero_r _)

set_option maxHeartbeats 2000000 in
theorem bt3_leaf_33 (rho : Mat4) :
    gEq (bt3_red rho 3 3) (mScale (gMul (tr4 rho) gQuarter) I4 3 3) := by
  rw [bt3_red]
  rw [bt3_Pr_0_0_3, bt3_Pr_0_1_3, bt3_Pr_0_2_3, bt3_Pr_0_3_3, bt3_Pr_1_0_3, bt3_Pr_1_1_3, bt3_Pr_1_2_3, bt3_Pr_1_3_3, bt3_Pr_2_0_3, bt3_Pr_2_1_3, bt3_Pr_2_2_3, bt3_Pr_2_3_3, bt3_Pr_3_0_3, bt3_Pr_3_1_3, bt3_Pr_3_2_3, bt3_Pr_3_3_3]
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_0_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_1_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_2_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_0_3_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_0_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_1_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_2_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_1_3_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_0_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_1_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_2_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_2_3_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_0_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_1_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_2_3_3) (bt3_gEq_refl _)) (bt3_gAdd_congr (bt3_gMul_congr (bt3_cf_3_3_3_3) (bt3_gEq_refl _)) (bt3_gEq_refl gZero))))))))))))))))) ?_
  refine bt3_gEq_trans (bt3_sum_pos (rho 3 3) (rho 2 2) (rho 1 1) (rho 0 0)) ?_
  rw [mScale, I4, mOne]
  rw [tr4, mTr, bt3_finRange4]
  refine bt3_gEq_trans (bt3_gMul_congr (bt3_gs_p3210 (rho 0 0) (rho 1 1) (rho 2 2) (rho 3 3)) (bt3_gEq_refl gQuarter)) ?_
  exact bt3_gEq_symm (bt3_gMul_one_r _)

set_option maxHeartbeats 2000000 in
/-- The twirl entry is the reduced sixteen-term sum of the pair operators. -/
theorem bt3_twirl_entry (rho : Mat4) (i j : Fin 4) :
    gEq (twirl4 rho i j) (bt3_red rho i j) :=
  bt3_gEq_trans (bt3_mScale_mSum gSixteenth (pauliTerms rho) i j) (bt3_reduce rho i j)

set_option maxHeartbeats 2000000 in
/-- The exact finite Pauli twirl is the maximally mixed share of the trace. -/
theorem T_BT_3_3_twirl : T_BT_3_3_twirl_stmt := by
  intro rho i j
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha4 with h0 | h1 | h2 | h3 <;> rcases hb4 with k0 | k1 | k2 | k3
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 0 0) (bt3_leaf_00 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 0 1) (bt3_leaf_01 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 0 2) (bt3_leaf_02 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 0 := Fin.ext (by simp [h0] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 0 3) (bt3_leaf_03 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 1 0) (bt3_leaf_10 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 1 1) (bt3_leaf_11 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 1 2) (bt3_leaf_12 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 1 := Fin.ext (by simp [h1] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 1 3) (bt3_leaf_13 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 2 0) (bt3_leaf_20 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 2 1) (bt3_leaf_21 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 2 2) (bt3_leaf_22 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 2 := Fin.ext (by simp [h2] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 2 3) (bt3_leaf_23 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 0 := Fin.ext (by simp [k0] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 3 0) (bt3_leaf_30 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 1 := Fin.ext (by simp [k1] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 3 1) (bt3_leaf_31 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 2 := Fin.ext (by simp [k2] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 3 2) (bt3_leaf_32 rho)
  · have hi : (⟨a, ha⟩ : Fin 4) = 3 := Fin.ext (by simp [h3] <;> try decide)
    have hj : (⟨b, hb⟩ : Fin 4) = 3 := Fin.ext (by simp [k3] <;> try decide)
    rw [hi, hj]
    exact bt3_gEq_trans (bt3_twirl_entry rho 3 3) (bt3_leaf_33 rho)

end Qubiticks
