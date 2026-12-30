/-
Era 0 • Strata 0 (Bitic) — T.BT.3.4: the Bitic ceiling, continued.

T_BT_3_4_classical_span: the four diagonal pair directions span every diagonal
Hermitian 4×4 matrix over the rational shares.
T_BT_3_4_no_bit_attains: a classical {0,1} registration reaches only the vector
shares 0 and 1/2, never the circular 1/4.

The scalar identities are closed by the four-pass simp machine: unfold and
re-normalise, multiply out, re-normalise again, then cancel and pull the small
numerals back inside the denominator casts.
-/
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs

namespace Qubiticks

theorem bt3_tr4_expand (A : Mat4) :
    tr4 A = gAdd (A 0 0) (gAdd (A 1 1) (gAdd (A 2 2) (gAdd (A 3 3) gZero))) := by
  simp only [tr4, mTr, bt3_finRange4, List.foldr]

theorem bt3_muldiag_0 (A B : Mat4) (hB : IsDiag4 B) :
    gEq (mMul A B 0 0) (gMul (A 0 0) (B 0 0)) := by
  rw [bt3_mMul_expand]
  have hk1 : gEq (gMul (A 0 1) (B 1 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 1 0 (by decide))) (bt3_gMul_zero_r _)
  have hk2 : gEq (gMul (A 0 2) (B 2 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 2 0 (by decide))) (bt3_gMul_zero_r _)
  have hk3 : gEq (gMul (A 0 3) (B 3 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 3 0 (by decide))) (bt3_gMul_zero_r _)
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 0 0) (B 0 0))) (bt3_gAdd_congr (hk1) (bt3_gAdd_congr (hk2) (bt3_gAdd_congr (hk3) (bt3_gEq_refl (gZero)))))) ?_
  have hZ : gEq (gAdd gZero (gAdd gZero (gAdd gZero gZero))) gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gAdd_zero_l _))
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 0 0) (B 0 0))) hZ) ?_
  exact bt3_gAdd_zero_r _

theorem bt3_muldiag_1 (A B : Mat4) (hB : IsDiag4 B) :
    gEq (mMul A B 1 1) (gMul (A 1 1) (B 1 1)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 1 0) (B 0 1)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 0 1 (by decide))) (bt3_gMul_zero_r _)
  have hk2 : gEq (gMul (A 1 2) (B 2 1)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 2 1 (by decide))) (bt3_gMul_zero_r _)
  have hk3 : gEq (gMul (A 1 3) (B 3 1)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 3 1 (by decide))) (bt3_gMul_zero_r _)
  refine bt3_gEq_trans (bt3_gAdd_congr (hk0) (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 1 1) (B 1 1))) (bt3_gAdd_congr (hk2) (bt3_gAdd_congr (hk3) (bt3_gEq_refl (gZero)))))) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  have hZ : gEq (gAdd gZero (gAdd gZero gZero)) gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gAdd_zero_l _)
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 1 1) (B 1 1))) hZ) ?_
  exact bt3_gAdd_zero_r _

theorem bt3_muldiag_2 (A B : Mat4) (hB : IsDiag4 B) :
    gEq (mMul A B 2 2) (gMul (A 2 2) (B 2 2)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 2 0) (B 0 2)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 0 2 (by decide))) (bt3_gMul_zero_r _)
  have hk1 : gEq (gMul (A 2 1) (B 1 2)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 1 2 (by decide))) (bt3_gMul_zero_r _)
  have hk3 : gEq (gMul (A 2 3) (B 3 2)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 3 2 (by decide))) (bt3_gMul_zero_r _)
  refine bt3_gEq_trans (bt3_gAdd_congr (hk0) (bt3_gAdd_congr (hk1) (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 2 2) (B 2 2))) (bt3_gAdd_congr (hk3) (bt3_gEq_refl (gZero)))))) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  have hZ : gEq (gAdd gZero gZero) gZero := bt3_gAdd_zero_l _
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 2 2) (B 2 2))) hZ) ?_
  exact bt3_gAdd_zero_r _

theorem bt3_muldiag_3 (A B : Mat4) (hB : IsDiag4 B) :
    gEq (mMul A B 3 3) (gMul (A 3 3) (B 3 3)) := by
  rw [bt3_mMul_expand]
  have hk0 : gEq (gMul (A 3 0) (B 0 3)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 0 3 (by decide))) (bt3_gMul_zero_r _)
  have hk1 : gEq (gMul (A 3 1) (B 1 3)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 1 3 (by decide))) (bt3_gMul_zero_r _)
  have hk2 : gEq (gMul (A 3 2) (B 2 3)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB 2 3 (by decide))) (bt3_gMul_zero_r _)
  refine bt3_gEq_trans (bt3_gAdd_congr (hk0) (bt3_gAdd_congr (hk1) (bt3_gAdd_congr (hk2) (bt3_gAdd_congr (bt3_gEq_refl (gMul (A 3 3) (B 3 3))) (bt3_gEq_refl (gZero)))))) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  exact bt3_gAdd_zero_r _

theorem bt3_muldiag (A B : Mat4) (hB : IsDiag4 B) (i : Fin 4) :
    gEq (mMul A B i i) (gMul (A i i) (B i i)) :=
  Fin.cases (bt3_muldiag_0 A B hB)
    (fun i1 => Fin.cases (bt3_muldiag_1 A B hB)
      (fun i2 => Fin.cases (bt3_muldiag_2 A B hB)
        (fun i3 => Fin.cases (bt3_muldiag_3 A B hB) (fun i4 => Fin.elim0 i4) i3) i2) i1) i

theorem bt3_PiV_gEq_0 : gEq (PiV 0 0) gZero := by decide
theorem bt3_PiV_gEq_1 : gEq (PiV 1 1) gHalf := by decide
theorem bt3_PiV_gEq_2 : gEq (PiV 2 2) gHalf := by decide
theorem bt3_PiV_gEq_3 : gEq (PiV 3 3) gZero := by decide

theorem bt3_pV_diag (rho : Mat4) (h : IsDiag4 rho) :
    gEq (pV rho) (gAdd (gMul gHalf (rho 1 1)) (gMul gHalf (rho 2 2))) := by
  show gEq (tr4 (mMul PiV rho)) (gAdd (gMul gHalf (rho 1 1)) (gMul gHalf (rho 2 2)))
  have p0 := bt3_muldiag PiV rho h 0
  have p1 := bt3_muldiag PiV rho h 1
  have p2 := bt3_muldiag PiV rho h 2
  have p3 := bt3_muldiag PiV rho h 3
  rw [bt3_tr4_expand]
  refine bt3_gEq_trans (bt3_gAdd_congr (p0) (bt3_gAdd_congr (p1) (bt3_gAdd_congr (p2) (bt3_gAdd_congr (p3) (bt3_gEq_refl (gZero)))))) ?_
  have e0 : gEq (gMul (PiV 0 0) (rho 0 0)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_PiV_gEq_0) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)
  have e1 : gEq (gMul (PiV 1 1) (rho 1 1)) (gMul gHalf (rho 1 1)) :=
    bt3_gMul_congr (bt3_PiV_gEq_1) (bt3_gEq_refl _)
  have e2 : gEq (gMul (PiV 2 2) (rho 2 2)) (gMul gHalf (rho 2 2)) :=
    bt3_gMul_congr (bt3_PiV_gEq_2) (bt3_gEq_refl _)
  have e3 : gEq (gMul (PiV 3 3) (rho 3 3)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_PiV_gEq_3) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)
  refine bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl (gZero)))))) ?_
  refine bt3_gEq_trans (bt3_gAdd_zero_l _) ?_
  have hZ : gEq (gAdd gZero gZero) gZero := bt3_gAdd_zero_l _
  refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (hZ)))) ?_
  exact bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) hZ) (bt3_gAdd_zero_r _))

theorem bt3_tr_bits (rho : Mat4) (s0 s1 s2 s3 : GaussianRat)
    (h0 : gEq (rho 0 0) s0) (h1 : gEq (rho 1 1) s1) (h2 : gEq (rho 2 2) s2) (h3 : gEq (rho 3 3) s3) :
    gEq (tr4 rho) (gAdd s0 (gAdd s1 (gAdd s2 (gAdd s3 gZero)))) := by
  rw [bt3_tr4_expand]
  exact bt3_gAdd_congr (h0) (bt3_gAdd_congr (h1) (bt3_gAdd_congr (h2) (bt3_gAdd_congr (h3) (bt3_gEq_refl (gZero)))))

theorem bt3_pV_bits (rho : Mat4) (h : IsDiag4 rho) (s1 s2 : GaussianRat)
    (h1 : gEq (rho 1 1) s1) (h2 : gEq (rho 2 2) s2) :
    gEq (pV rho) (gAdd (gMul gHalf s1) (gMul gHalf s2)) :=
  bt3_gEq_trans (bt3_pV_diag rho h)
    (bt3_gAdd_congr (bt3_gMul_congr (bt3_gEq_refl _) (h1)) (bt3_gMul_congr (bt3_gEq_refl _) (h2)))


theorem T_BT_3_4_no_bit_attains : T_BT_3_4_no_bit_attains_stmt := by
  intro rho hst
  obtain ⟨hd, hb, htr⟩ := hst
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;>
    rcases hb 2 with h2 | h2 <;> rcases hb 3 with h3 | h3
  · exfalso
    exact (by decide : ¬ gEq (gAdd gZero (gAdd gZero (gAdd gZero (gAdd gZero gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gZero gZero gZero gZero h0 h1 h2 h3)) htr)
  · have hv : gEq (pV rho) gZero :=
      bt3_gEq_trans (bt3_pV_bits rho hd gZero gZero h1 h2) (by decide)
    refine ⟨Or.inl hv, ?_⟩
    intro hc
    exact (by decide : ¬ gEq gZero gQuarter)
      (bt3_gEq_trans (bt3_gEq_symm hv) (bt3_gEq_trans hc T_BT_3_3_pV_rho_circ))
  · have hv : gEq (pV rho) gHalf :=
      bt3_gEq_trans (bt3_pV_bits rho hd gZero gOne h1 h2) (by decide)
    refine ⟨Or.inr hv, ?_⟩
    intro hc
    exact (by decide : ¬ gEq gHalf gQuarter)
      (bt3_gEq_trans (bt3_gEq_symm hv) (bt3_gEq_trans hc T_BT_3_3_pV_rho_circ))
  · exfalso
    exact (by decide : ¬ gEq (gAdd gZero (gAdd gZero (gAdd gOne (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gZero gZero gOne gOne h0 h1 h2 h3)) htr)
  · have hv : gEq (pV rho) gHalf :=
      bt3_gEq_trans (bt3_pV_bits rho hd gOne gZero h1 h2) (by decide)
    refine ⟨Or.inr hv, ?_⟩
    intro hc
    exact (by decide : ¬ gEq gHalf gQuarter)
      (bt3_gEq_trans (bt3_gEq_symm hv) (bt3_gEq_trans hc T_BT_3_3_pV_rho_circ))
  · exfalso
    exact (by decide : ¬ gEq (gAdd gZero (gAdd gOne (gAdd gZero (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gZero gOne gZero gOne h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gZero (gAdd gOne (gAdd gOne (gAdd gZero gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gZero gOne gOne gZero h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gZero (gAdd gOne (gAdd gOne (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gZero gOne gOne gOne h0 h1 h2 h3)) htr)
  · have hv : gEq (pV rho) gZero :=
      bt3_gEq_trans (bt3_pV_bits rho hd gZero gZero h1 h2) (by decide)
    refine ⟨Or.inl hv, ?_⟩
    intro hc
    exact (by decide : ¬ gEq gZero gQuarter)
      (bt3_gEq_trans (bt3_gEq_symm hv) (bt3_gEq_trans hc T_BT_3_3_pV_rho_circ))
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gZero (gAdd gZero (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gZero gZero gOne h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gZero (gAdd gOne (gAdd gZero gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gZero gOne gZero h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gZero (gAdd gOne (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gZero gOne gOne h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gOne (gAdd gZero (gAdd gZero gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gOne gZero gZero h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gOne (gAdd gZero (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gOne gZero gOne h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gOne (gAdd gOne (gAdd gZero gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gOne gOne gZero h0 h1 h2 h3)) htr)
  · exfalso
    exact (by decide : ¬ gEq (gAdd gOne (gAdd gOne (gAdd gOne (gAdd gOne gZero)))) gOne)
      (bt3_gEq_trans (bt3_gEq_symm (bt3_tr_bits rho gOne gOne gOne gOne h0 h1 h2 h3)) htr)



theorem bt3_two_cast (k : Nat) : (2 : Int) * ((k : Nat) : Int) = (((2 * k) : Nat) : Int) := by
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul]

theorem bt3_four_cast (k : Nat) : (4 : Int) * ((k : Nat) : Int) = (((4 * k) : Nat) : Int) := by
  rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_mul]

theorem bt3_two_cast_r (k : Nat) : ((k : Nat) : Int) * 2 = (((2 * k) : Nat) : Int) := by
  rw [Int.mul_comm]; exact bt3_two_cast k

theorem bt3_four_cast_r (k : Nat) : ((k : Nat) : Int) * 4 = (((4 * k) : Nat) : Int) := by
  rw [Int.mul_comm]; exact bt3_four_cast k

theorem bt3_pull2 (c : Int) (k : Nat) :
    (2 : Int) * (c * ((k : Nat) : Int)) = c * (((2 * k) : Nat) : Int) := by
  rw [← Int.mul_left_comm c 2 ((k : Nat) : Int), bt3_two_cast]

theorem bt3_pull2b (c : Int) (k : Nat) :
    c * ((2 : Int) * ((k : Nat) : Int)) = c * (((2 * k) : Nat) : Int) := by
  rw [bt3_two_cast]

theorem bt3_pull4 (c : Int) (k : Nat) :
    (4 : Int) * (c * ((k : Nat) : Int)) = c * (((4 * k) : Nat) : Int) := by
  rw [← Int.mul_left_comm c 4 ((k : Nat) : Int), bt3_four_cast]

theorem bt3_pq (P Q : Int) : P + (Q + (Q + -P)) = (2 : Int) * Q := by omega

theorem bt3_pq2 (P Q : Int) : (P + Q) + (Q + -P) = (2 : Int) * Q := by omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_q_pair (p u : RatV3) : qEq (qAdd (qAdd p u) (qAdd p (qNeg u))) (qMul qTwo p) := by
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [bt3_pq, bt3_pq2, bt3_pull2, bt3_pull2b, bt3_pull4, bt3_four_cast_r, bt3_two_cast_r,
    ← Int.two_mul, Int.neg_mul, Int.mul_neg, Int.ofNat_eq_natCast,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.mul_zero, Nat.zero_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_q_pair_neg (p u : RatV3) : qEq (qAdd (qAdd p u) (qAdd (qNeg p) u)) (qMul qTwo u) := by
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [bt3_pq, bt3_pq2, bt3_pull2, bt3_pull2b, bt3_pull4, bt3_four_cast_r, bt3_two_cast_r,
    ← Int.two_mul, Int.neg_mul, Int.mul_neg, Int.ofNat_eq_natCast,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.mul_zero, Nat.zero_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_q_two_half (z : RatV3) : qEq (qMul qQuarter (qMul qTwo z)) (qMul qHalf z) := by
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [bt3_pq, bt3_pq2, bt3_pull2, bt3_pull2b, bt3_pull4, bt3_four_cast_r, bt3_two_cast_r,
    ← Int.two_mul, Int.neg_mul, Int.mul_neg, Int.ofNat_eq_natCast,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.mul_zero, Nat.zero_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_q_half_add (a b : RatV3) : qEq (qAdd (qMul qHalf (qAdd a b)) (qMul qHalf (qAdd a (qNeg b)))) a := by
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [bt3_pq, bt3_pq2, bt3_pull2, bt3_pull2b, bt3_pull4, bt3_four_cast_r, bt3_two_cast_r,
    ← Int.two_mul, Int.neg_mul, Int.mul_neg, Int.ofNat_eq_natCast,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.mul_zero, Nat.zero_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem bt3_q_half_sub (a b : RatV3) : qEq (qAdd (qMul qHalf (qAdd a b)) (qNeg (qMul qHalf (qAdd a (qNeg b))))) b := by
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  try simp only [qEq, qAdd, qMul, qNeg, qSub, qZero, qOne, qHalf, qQuarter, qFour, qTwo,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Int.natCast_one, Int.natCast_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_right_neg, Int.add_left_neg, ← Int.two_mul, Int.sub_eq_add_neg]
  try simp only [bt3_pq, bt3_pq2, bt3_pull2, bt3_pull2b, bt3_pull4, bt3_four_cast_r, bt3_two_cast_r,
    ← Int.two_mul, Int.neg_mul, Int.mul_neg, Int.ofNat_eq_natCast,
    Int.natCast_inj, Int.natCast_mul, ← Int.natCast_mul,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_one, Nat.one_mul,
    Nat.mul_zero, Nat.zero_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem bt3_qMul_neg_r (q s : RatV3) : qEq (qNeg (qMul q s)) (qMul q (qNeg s)) :=
  bt2_qEq_symm (bt2m_qMul_neg_right q s)

/-! ### The classical witness: the four diagonal pair directions -/

def bt3_cP (A : Mat4) : RatV3 := qAdd (A 0 0).1 (A 1 1).1

def bt3_cR (A : Mat4) : RatV3 := qAdd (A 0 0).1 (qNeg (A 1 1).1)

def bt3_cU (A : Mat4) : RatV3 := qAdd (A 2 2).1 (A 3 3).1

def bt3_cV (A : Mat4) : RatV3 := qAdd (A 2 2).1 (qNeg (A 3 3).1)

def bt3_c00 (A : Mat4) : RatV3 := qMul qQuarter (qAdd (bt3_cP A) (bt3_cU A))

def bt3_c01 (A : Mat4) : RatV3 := qMul qQuarter (qAdd (bt3_cR A) (bt3_cV A))

def bt3_c10 (A : Mat4) : RatV3 := qMul qQuarter (qAdd (bt3_cP A) (qNeg (bt3_cU A)))

def bt3_c11 (A : Mat4) : RatV3 := qMul qQuarter (qAdd (bt3_cR A) (qNeg (bt3_cV A)))

def bt3_cw (A : Mat4) : Fin 2 → Fin 2 → RatV3 :=
  fun mu nu =>
    if mu.val = 0 then (if nu.val = 0 then bt3_c00 A else bt3_c01 A)
    else (if nu.val = 0 then bt3_c10 A else bt3_c11 A)

theorem bt3_cw_00 (A : Mat4) : bt3_cw A 0 0 = bt3_c00 A := rfl
theorem bt3_cw_01 (A : Mat4) : bt3_cw A 0 1 = bt3_c01 A := rfl
theorem bt3_cw_10 (A : Mat4) : bt3_cw A 1 0 = bt3_c10 A := rfl
theorem bt3_cw_11 (A : Mat4) : bt3_cw A 1 1 = bt3_c11 A := rfl

theorem bt3_finRange2 : List.finRange 2 = [0, 1] := by decide

set_option linter.unusedSimpArgs false in
theorem bt3_dComb_entry (c : Fin 2 → Fin 2 → RatV3) (i j : Fin 4) :
    dComb c i j = gAdd (gMul (gOfRat (c 0 0)) (P 0 0 i j))
      (gAdd (gMul (gOfRat (c 0 1)) (P 0 3 i j))
        (gAdd (gMul (gOfRat (c 1 0)) (P 3 0 i j))
          (gAdd (gMul (gOfRat (c 1 1)) (P 3 3 i j)) gZero))) := by
  simp only [dComb, bt3_finRange2]
  simp only [List.map, List.foldr]
  show mSum 4 [mScale (gOfRat (c 0 0)) (P 0 0), mScale (gOfRat (c 0 1)) (P 0 3),
      mScale (gOfRat (c 1 0)) (P 3 0), mScale (gOfRat (c 1 1)) (P 3 3)] i j = _
  simp only [mSum, mAdd, mScale, mZero]

/-! ### The four classical pair directions are diagonal, so they die off the diagonal -/

theorem bt3_sigma0_off : ∀ a b : Fin 2, a ≠ b → gEq (sigma0 a b) gZero := by decide

theorem bt3_sigma3_off : ∀ a b : Fin 2, a ≠ b → gEq (sigma3 a b) gZero := by decide

theorem bt3_ki_kj_eq : ∀ i j : Fin 4, ki4 i = ki4 j → kj4 i = kj4 j → i = j := by decide

theorem bt3_kron_off (A B : Mat2) (i j : Fin 4) (hij : i ≠ j)
    (hA : ∀ a b : Fin 2, a ≠ b → gEq (A a b) gZero)
    (hB : ∀ a b : Fin 2, a ≠ b → gEq (B a b) gZero) :
    gEq (kron A B i j) gZero := by
  have h1 : ki4 i ≠ ki4 j ∨ kj4 i ≠ kj4 j := by
    by_cases hk : ki4 i = ki4 j
    · right
      intro hkj
      exact hij (bt3_ki_kj_eq i j hk hkj)
    · left
      exact hk
  rcases h1 with h1 | h1
  · exact bt3_gEq_trans (bt3_gMul_congr (hA _ _ h1) (bt3_gEq_refl _)) (bt3_gMul_zero_l _)
  · exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hB _ _ h1)) (bt3_gMul_zero_r _)

theorem bt3_P00_off (i j : Fin 4) (hij : i ≠ j) : gEq (P 0 0 i j) gZero :=
  bt3_kron_off (sigma 0) (sigma 0) i j hij bt3_sigma0_off bt3_sigma0_off

theorem bt3_P03_off (i j : Fin 4) (hij : i ≠ j) : gEq (P 0 3 i j) gZero :=
  bt3_kron_off (sigma 0) (sigma 3) i j hij bt3_sigma0_off bt3_sigma3_off

theorem bt3_P30_off (i j : Fin 4) (hij : i ≠ j) : gEq (P 3 0 i j) gZero :=
  bt3_kron_off (sigma 3) (sigma 0) i j hij bt3_sigma3_off bt3_sigma0_off

theorem bt3_P33_off (i j : Fin 4) (hij : i ≠ j) : gEq (P 3 3 i j) gZero :=
  bt3_kron_off (sigma 3) (sigma 3) i j hij bt3_sigma3_off bt3_sigma3_off

theorem bt3_entry_zero (c : Fin 2 → Fin 2 → RatV3) (i j : Fin 4)
    (h0 : gEq (P 0 0 i j) gZero) (h1 : gEq (P 0 3 i j) gZero)
    (h2 : gEq (P 3 0 i j) gZero) (h3 : gEq (P 3 3 i j) gZero) :
    gEq (dComb c i j) gZero := by
  rw [bt3_dComb_entry]
  have e0 : gEq (gMul (gOfRat (c 0 0)) (P 0 0 i j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) h0) (bt3_gMul_zero_r _)
  have e1 : gEq (gMul (gOfRat (c 0 1)) (P 0 3 i j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) h1) (bt3_gMul_zero_r _)
  have e2 : gEq (gMul (gOfRat (c 1 0)) (P 3 0 i j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) h2) (bt3_gMul_zero_r _)
  have e3 : gEq (gMul (gOfRat (c 1 1)) (P 3 3 i j)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) h3) (bt3_gMul_zero_r _)
  refine bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl _))))) ?_
  exact bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gEq_trans (bt3_gAdd_zero_l _) (bt3_gAdd_zero_l _)))

set_option linter.unusedSimpArgs false in
theorem bt3_qEq_neg_zero (z : RatV3) (h : qEq z (qNeg z)) : qEq z qZero := by
  have h2 : z.num * (z.den : Int) = 0 := by
    have h3 := h
    simp only [qEq, qNeg, Int.neg_mul, Int.natCast_one, Int.mul_one] at h3
    omega
  have hd : (z.den : Int) ≠ 0 := by have := z.den_pos; omega
  have hz : z.num = 0 := by
    rcases Int.mul_eq_zero.mp h2 with hz | hz
    · exact hz
    · exact absurd hz hd
  show z.num * ((1 : Nat) : Int) = (0 : Int) * (z.den : Int)
  rw [hz]
  simp

/-! ### The four pair combinations of the coefficients -/

theorem bt3_q_c00_add_c10 (A : Mat4) :
    qEq (qAdd (bt3_c00 A) (bt3_c10 A)) (qMul qHalf (bt3_cP A)) := by
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib qQuarter (qAdd (bt3_cP A) (bt3_cU A)) (qAdd (bt3_cP A) (qNeg (bt3_cU A))))) ?_
  refine bt2_qEq_trans (bt3_qMul_congr2 (bt2n_qEq_refl _) (bt3_q_pair (bt3_cP A) (bt3_cU A))) ?_
  exact bt3_q_two_half (bt3_cP A)

theorem bt3_q_c01_add_c11 (A : Mat4) :
    qEq (qAdd (bt3_c01 A) (bt3_c11 A)) (qMul qHalf (bt3_cR A)) := by
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib qQuarter (qAdd (bt3_cR A) (bt3_cV A)) (qAdd (bt3_cR A) (qNeg (bt3_cV A))))) ?_
  refine bt2_qEq_trans (bt3_qMul_congr2 (bt2n_qEq_refl _) (bt3_q_pair (bt3_cR A) (bt3_cV A))) ?_
  exact bt3_q_two_half (bt3_cR A)

theorem bt3_q_c00_sub_c10 (A : Mat4) :
    qEq (qAdd (bt3_c00 A) (qNeg (bt3_c10 A))) (qMul qHalf (bt3_cU A)) := by
  have hn : qEq (qNeg (bt3_c10 A)) (qMul qQuarter (qAdd (qNeg (bt3_cP A)) (bt3_cU A))) :=
    bt2_qEq_trans (bt3_qMul_neg_r qQuarter (qAdd (bt3_cP A) (qNeg (bt3_cU A))))
      (bt3_qMul_congr2 (bt2n_qEq_refl _)
        (bt2_qEq_trans (bt2m_qNeg_add (bt3_cP A) (qNeg (bt3_cU A)))
          (bt2_qAdd_congr_right (bt2_qNeg_neg (bt3_cU A)))))
  refine bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (bt3_c00 A)) hn) ?_
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib qQuarter (qAdd (bt3_cP A) (bt3_cU A)) (qAdd (qNeg (bt3_cP A)) (bt3_cU A)))) ?_
  refine bt2_qEq_trans (bt3_qMul_congr2 (bt2n_qEq_refl _) (bt3_q_pair_neg (bt3_cP A) (bt3_cU A))) ?_
  exact bt3_q_two_half (bt3_cU A)

theorem bt3_q_c01_sub_c11 (A : Mat4) :
    qEq (qAdd (bt3_c01 A) (qNeg (bt3_c11 A))) (qMul qHalf (bt3_cV A)) := by
  have hn : qEq (qNeg (bt3_c11 A)) (qMul qQuarter (qAdd (qNeg (bt3_cR A)) (bt3_cV A))) :=
    bt2_qEq_trans (bt3_qMul_neg_r qQuarter (qAdd (bt3_cR A) (qNeg (bt3_cV A))))
      (bt3_qMul_congr2 (bt2n_qEq_refl _)
        (bt2_qEq_trans (bt2m_qNeg_add (bt3_cR A) (qNeg (bt3_cV A)))
          (bt2_qAdd_congr_right (bt2_qNeg_neg (bt3_cV A)))))
  refine bt2_qEq_trans (bt3_qAdd_congr2 (bt2n_qEq_refl (bt3_c01 A)) hn) ?_
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib qQuarter (qAdd (bt3_cR A) (bt3_cV A)) (qAdd (qNeg (bt3_cR A)) (bt3_cV A)))) ?_
  refine bt2_qEq_trans (bt3_qMul_congr2 (bt2n_qEq_refl _) (bt3_q_pair_neg (bt3_cR A) (bt3_cV A))) ?_
  exact bt3_q_two_half (bt3_cV A)

theorem bt3_q_negc01_negc11 (A : Mat4) :
    qEq (qAdd (qNeg (bt3_c01 A)) (qNeg (bt3_c11 A))) (qNeg (qMul qHalf (bt3_cR A))) :=
  bt2_qEq_trans (bt2_qEq_symm (bt2m_qNeg_add (bt3_c01 A) (bt3_c11 A)))
    (bt2m_qNeg_congr (bt3_q_c01_add_c11 A))

theorem bt3_q_negc01_add_c11 (A : Mat4) :
    qEq (qAdd (qNeg (bt3_c01 A)) (bt3_c11 A)) (qNeg (qMul qHalf (bt3_cV A))) := by
  have h : qEq (qAdd (qNeg (bt3_c01 A)) (bt3_c11 A))
      (qNeg (qAdd (bt3_c01 A) (qNeg (bt3_c11 A)))) :=
    bt2_qEq_symm (bt2_qEq_trans (bt2m_qNeg_add (bt3_c01 A) (qNeg (bt3_c11 A)))
      (bt2_qAdd_congr_right (bt2_qNeg_neg (bt3_c11 A))))
  exact bt2_qEq_trans h (bt2m_qNeg_congr (bt3_q_c01_sub_c11 A))
theorem bt3_diag_entry_0 (A : Mat4) (hh : IsHerm4 A) :
    gEq (A 0 0) (dComb (bt3_cw A) 0 0) := by
  rw [bt3_dComb_entry]
  rw [bt3_cw_00 A, bt3_cw_01 A, bt3_cw_10 A, bt3_cw_11 A]
  have hp0 : gEq (P 0 0 0 0) gOne := by decide
  have hp1 : gEq (P 0 3 0 0) gOne := by decide
  have hp2 : gEq (P 3 0 0 0) gOne := by decide
  have hp3 : gEq (P 3 3 0 0) gOne := by decide
  have e0 : gEq (gMul (gOfRat (bt3_c00 A)) (P 0 0 0 0)) (gOfRat (bt3_c00 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp0) (bt3_gMul_one_r _)
  have e1 : gEq (gMul (gOfRat (bt3_c01 A)) (P 0 3 0 0)) (gOfRat (bt3_c01 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp1) (bt3_gMul_one_r _)
  have e2 : gEq (gMul (gOfRat (bt3_c10 A)) (P 3 0 0 0)) (gOfRat (bt3_c10 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp2) (bt3_gMul_one_r _)
  have e3 : gEq (gMul (gOfRat (bt3_c11 A)) (P 3 3 0 0)) (gOfRat (bt3_c11 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp3) (bt3_gMul_one_r _)
  have hreal : qEq (qAdd (bt3_c00 A) (qAdd (bt3_c01 A) (qAdd (bt3_c10 A) (bt3_c11 A)))) (A 0 0).1 := by
    refine bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (bt3_c00 A) (bt3_c01 A) (qAdd (bt3_c10 A) (bt3_c11 A)))) ?_
    refine bt2_qEq_trans (bt3_qAdd_quad (bt3_c00 A) (bt3_c01 A) (bt3_c10 A) (bt3_c11 A)) ?_
    refine bt2_qEq_trans (bt3_qAdd_congr2 (bt3_q_c00_add_c10 A) (bt3_q_c01_add_c11 A)) ?_
    exact bt3_q_half_add (A 0 0).1 (A 1 1).1
  have hval : gEq (A 0 0) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gOfRat (bt3_c01 A)) (gAdd (gOfRat (bt3_c10 A)) (gOfRat (bt3_c11 A))))) := by
    show qEq (A 0 0).1 (qAdd (bt3_c00 A) (qAdd (bt3_c01 A) (qAdd (bt3_c10 A) (bt3_c11 A)))) ∧ qEq (A 0 0).2 (qAdd qZero (qAdd qZero (qAdd qZero qZero)))
    exact ⟨bt2_qEq_symm hreal, bt3_qEq_neg_zero (A 0 0).2 (hh 0 0).2⟩
  have hgr : gEq (gAdd (gMul (gOfRat (bt3_c00 A)) (P 0 0 0 0)) (gAdd (gMul (gOfRat (bt3_c01 A)) (P 0 3 0 0)) (gAdd (gMul (gOfRat (bt3_c10 A)) (P 3 0 0 0)) (gAdd (gMul (gOfRat (bt3_c11 A)) (P 3 3 0 0)) gZero)))) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gOfRat (bt3_c01 A)) (gAdd (gOfRat (bt3_c10 A)) (gOfRat (bt3_c11 A))))) :=
    bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl (gZero)))))) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _))))
  exact bt3_gEq_trans hval (bt3_gEq_symm hgr)

theorem bt3_diag_entry_1 (A : Mat4) (hh : IsHerm4 A) :
    gEq (A 1 1) (dComb (bt3_cw A) 1 1) := by
  rw [bt3_dComb_entry]
  rw [bt3_cw_00 A, bt3_cw_01 A, bt3_cw_10 A, bt3_cw_11 A]
  have hp0 : gEq (P 0 0 1 1) gOne := by decide
  have hp1 : gEq (P 0 3 1 1) (gNeg gOne) := by decide
  have hp2 : gEq (P 3 0 1 1) gOne := by decide
  have hp3 : gEq (P 3 3 1 1) (gNeg gOne) := by decide
  have e0 : gEq (gMul (gOfRat (bt3_c00 A)) (P 0 0 1 1)) (gOfRat (bt3_c00 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp0) (bt3_gMul_one_r _)
  have e1 : gEq (gMul (gOfRat (bt3_c01 A)) (P 0 3 1 1)) (gNeg (gOfRat (bt3_c01 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp1) (bt3_gMul_neg_one_r _)
  have e2 : gEq (gMul (gOfRat (bt3_c10 A)) (P 3 0 1 1)) (gOfRat (bt3_c10 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp2) (bt3_gMul_one_r _)
  have e3 : gEq (gMul (gOfRat (bt3_c11 A)) (P 3 3 1 1)) (gNeg (gOfRat (bt3_c11 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp3) (bt3_gMul_neg_one_r _)
  have hreal : qEq (qAdd (bt3_c00 A) (qAdd (qNeg (bt3_c01 A)) (qAdd (bt3_c10 A) (qNeg (bt3_c11 A))))) (A 1 1).1 := by
    refine bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (bt3_c00 A) (qNeg (bt3_c01 A)) (qAdd (bt3_c10 A) (qNeg (bt3_c11 A))))) ?_
    refine bt2_qEq_trans (bt3_qAdd_quad (bt3_c00 A) (qNeg (bt3_c01 A)) (bt3_c10 A) (qNeg (bt3_c11 A))) ?_
    refine bt2_qEq_trans (bt3_qAdd_congr2 (bt3_q_c00_add_c10 A) (bt3_q_negc01_negc11 A)) ?_
    exact bt3_q_half_sub (A 0 0).1 (A 1 1).1
  have hval : gEq (A 1 1) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gNeg (gOfRat (bt3_c01 A))) (gAdd (gOfRat (bt3_c10 A)) (gNeg (gOfRat (bt3_c11 A)))))) := by
    show qEq (A 1 1).1 (qAdd (bt3_c00 A) (qAdd (qNeg (bt3_c01 A)) (qAdd (bt3_c10 A) (qNeg (bt3_c11 A))))) ∧ qEq (A 1 1).2 (qAdd qZero (qAdd (qNeg qZero) (qAdd qZero (qNeg qZero))))
    exact ⟨bt2_qEq_symm hreal, bt3_qEq_neg_zero (A 1 1).2 (hh 1 1).2⟩
  have hgr : gEq (gAdd (gMul (gOfRat (bt3_c00 A)) (P 0 0 1 1)) (gAdd (gMul (gOfRat (bt3_c01 A)) (P 0 3 1 1)) (gAdd (gMul (gOfRat (bt3_c10 A)) (P 3 0 1 1)) (gAdd (gMul (gOfRat (bt3_c11 A)) (P 3 3 1 1)) gZero)))) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gNeg (gOfRat (bt3_c01 A))) (gAdd (gOfRat (bt3_c10 A)) (gNeg (gOfRat (bt3_c11 A)))))) :=
    bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl (gZero)))))) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _))))
  exact bt3_gEq_trans hval (bt3_gEq_symm hgr)

theorem bt3_diag_entry_2 (A : Mat4) (hh : IsHerm4 A) :
    gEq (A 2 2) (dComb (bt3_cw A) 2 2) := by
  rw [bt3_dComb_entry]
  rw [bt3_cw_00 A, bt3_cw_01 A, bt3_cw_10 A, bt3_cw_11 A]
  have hp0 : gEq (P 0 0 2 2) gOne := by decide
  have hp1 : gEq (P 0 3 2 2) gOne := by decide
  have hp2 : gEq (P 3 0 2 2) (gNeg gOne) := by decide
  have hp3 : gEq (P 3 3 2 2) (gNeg gOne) := by decide
  have e0 : gEq (gMul (gOfRat (bt3_c00 A)) (P 0 0 2 2)) (gOfRat (bt3_c00 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp0) (bt3_gMul_one_r _)
  have e1 : gEq (gMul (gOfRat (bt3_c01 A)) (P 0 3 2 2)) (gOfRat (bt3_c01 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp1) (bt3_gMul_one_r _)
  have e2 : gEq (gMul (gOfRat (bt3_c10 A)) (P 3 0 2 2)) (gNeg (gOfRat (bt3_c10 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp2) (bt3_gMul_neg_one_r _)
  have e3 : gEq (gMul (gOfRat (bt3_c11 A)) (P 3 3 2 2)) (gNeg (gOfRat (bt3_c11 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp3) (bt3_gMul_neg_one_r _)
  have hreal : qEq (qAdd (bt3_c00 A) (qAdd (bt3_c01 A) (qAdd (qNeg (bt3_c10 A)) (qNeg (bt3_c11 A))))) (A 2 2).1 := by
    refine bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (bt3_c00 A) (bt3_c01 A) (qAdd (qNeg (bt3_c10 A)) (qNeg (bt3_c11 A))))) ?_
    refine bt2_qEq_trans (bt3_qAdd_quad (bt3_c00 A) (bt3_c01 A) (qNeg (bt3_c10 A)) (qNeg (bt3_c11 A))) ?_
    refine bt2_qEq_trans (bt3_qAdd_congr2 (bt3_q_c00_sub_c10 A) (bt3_q_c01_sub_c11 A)) ?_
    exact bt3_q_half_add (A 2 2).1 (A 3 3).1
  have hval : gEq (A 2 2) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gOfRat (bt3_c01 A)) (gAdd (gNeg (gOfRat (bt3_c10 A))) (gNeg (gOfRat (bt3_c11 A)))))) := by
    show qEq (A 2 2).1 (qAdd (bt3_c00 A) (qAdd (bt3_c01 A) (qAdd (qNeg (bt3_c10 A)) (qNeg (bt3_c11 A))))) ∧ qEq (A 2 2).2 (qAdd qZero (qAdd qZero (qAdd (qNeg qZero) (qNeg qZero))))
    exact ⟨bt2_qEq_symm hreal, bt3_qEq_neg_zero (A 2 2).2 (hh 2 2).2⟩
  have hgr : gEq (gAdd (gMul (gOfRat (bt3_c00 A)) (P 0 0 2 2)) (gAdd (gMul (gOfRat (bt3_c01 A)) (P 0 3 2 2)) (gAdd (gMul (gOfRat (bt3_c10 A)) (P 3 0 2 2)) (gAdd (gMul (gOfRat (bt3_c11 A)) (P 3 3 2 2)) gZero)))) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gOfRat (bt3_c01 A)) (gAdd (gNeg (gOfRat (bt3_c10 A))) (gNeg (gOfRat (bt3_c11 A)))))) :=
    bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl (gZero)))))) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _))))
  exact bt3_gEq_trans hval (bt3_gEq_symm hgr)

theorem bt3_diag_entry_3 (A : Mat4) (hh : IsHerm4 A) :
    gEq (A 3 3) (dComb (bt3_cw A) 3 3) := by
  rw [bt3_dComb_entry]
  rw [bt3_cw_00 A, bt3_cw_01 A, bt3_cw_10 A, bt3_cw_11 A]
  have hp0 : gEq (P 0 0 3 3) gOne := by decide
  have hp1 : gEq (P 0 3 3 3) (gNeg gOne) := by decide
  have hp2 : gEq (P 3 0 3 3) (gNeg gOne) := by decide
  have hp3 : gEq (P 3 3 3 3) gOne := by decide
  have e0 : gEq (gMul (gOfRat (bt3_c00 A)) (P 0 0 3 3)) (gOfRat (bt3_c00 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp0) (bt3_gMul_one_r _)
  have e1 : gEq (gMul (gOfRat (bt3_c01 A)) (P 0 3 3 3)) (gNeg (gOfRat (bt3_c01 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp1) (bt3_gMul_neg_one_r _)
  have e2 : gEq (gMul (gOfRat (bt3_c10 A)) (P 3 0 3 3)) (gNeg (gOfRat (bt3_c10 A))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp2) (bt3_gMul_neg_one_r _)
  have e3 : gEq (gMul (gOfRat (bt3_c11 A)) (P 3 3 3 3)) (gOfRat (bt3_c11 A)) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hp3) (bt3_gMul_one_r _)
  have hreal : qEq (qAdd (bt3_c00 A) (qAdd (qNeg (bt3_c01 A)) (qAdd (qNeg (bt3_c10 A)) (bt3_c11 A)))) (A 3 3).1 := by
    refine bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc (bt3_c00 A) (qNeg (bt3_c01 A)) (qAdd (qNeg (bt3_c10 A)) (bt3_c11 A)))) ?_
    refine bt2_qEq_trans (bt3_qAdd_quad (bt3_c00 A) (qNeg (bt3_c01 A)) (qNeg (bt3_c10 A)) (bt3_c11 A)) ?_
    refine bt2_qEq_trans (bt3_qAdd_congr2 (bt3_q_c00_sub_c10 A) (bt3_q_negc01_add_c11 A)) ?_
    exact bt3_q_half_sub (A 2 2).1 (A 3 3).1
  have hval : gEq (A 3 3) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gNeg (gOfRat (bt3_c01 A))) (gAdd (gNeg (gOfRat (bt3_c10 A))) (gOfRat (bt3_c11 A))))) := by
    show qEq (A 3 3).1 (qAdd (bt3_c00 A) (qAdd (qNeg (bt3_c01 A)) (qAdd (qNeg (bt3_c10 A)) (bt3_c11 A)))) ∧ qEq (A 3 3).2 (qAdd qZero (qAdd (qNeg qZero) (qAdd (qNeg qZero) qZero)))
    exact ⟨bt2_qEq_symm hreal, bt3_qEq_neg_zero (A 3 3).2 (hh 3 3).2⟩
  have hgr : gEq (gAdd (gMul (gOfRat (bt3_c00 A)) (P 0 0 3 3)) (gAdd (gMul (gOfRat (bt3_c01 A)) (P 0 3 3 3)) (gAdd (gMul (gOfRat (bt3_c10 A)) (P 3 0 3 3)) (gAdd (gMul (gOfRat (bt3_c11 A)) (P 3 3 3 3)) gZero)))) (gAdd (gOfRat (bt3_c00 A)) (gAdd (gNeg (gOfRat (bt3_c01 A))) (gAdd (gNeg (gOfRat (bt3_c10 A))) (gOfRat (bt3_c11 A))))) :=
    bt3_gEq_trans (bt3_gAdd_congr (e0) (bt3_gAdd_congr (e1) (bt3_gAdd_congr (e2) (bt3_gAdd_congr (e3) (bt3_gEq_refl (gZero)))))) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gAdd_zero_r _))))
  exact bt3_gEq_trans hval (bt3_gEq_symm hgr)

/-! ### The four classical directions span every diagonal Hermitian matrix -/

set_option maxHeartbeats 400000 in
theorem T_BT_3_4_classical_span : T_BT_3_4_classical_span_stmt := by
  intro A hd hh
  refine ⟨bt3_cw A, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun i3 => Fin.cases ?_ (fun i4 => Fin.elim0 i4) i3) i2) i1) i
    · exact bt3_diag_entry_0 A hh
    · exact bt3_diag_entry_1 A hh
    · exact bt3_diag_entry_2 A hh
    · exact bt3_diag_entry_3 A hh
  · exact bt3_gEq_trans (hd i j hij) (bt3_gEq_symm (bt3_entry_zero (bt3_cw A) i j (bt3_P00_off i j hij) (bt3_P03_off i j hij) (bt3_P30_off i j hij) (bt3_P33_off i j hij)))

end Qubiticks
