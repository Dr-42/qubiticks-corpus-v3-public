import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — PROOFS, part 1: the algebraic and finite statements.

Every statement below is a share identity, an integer cross product or a finite
count, so the file carries no analysis of its own; the two cut statements of the
tier live in the cut module.  The share identities are first put into a normal
form on the numerators and the denominators and then closed by the linear
decision procedure, except for the identities that are quadratic, which are
closed by the associativity-commutativity normaliser over the ring of integers.

The normalisation sets below are applied to goals of different shapes, so a
member of a list is occasionally redundant for the goal at hand; the linter that
reports the redundancy is off, as it already is in the rational tier of the
capacity stratum.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Qubiticks

namespace QB1

open Qubiticks.QB0

/-! ## The share kit: doubling, strict multiplication, finite sums and squares -/

/-- Every uniform addition can be replaced by a whole number of copies: two
copies of a share are twice that share.  The proof distributes two over the share
line and collapses each of the two unit coefficients. -/
theorem qb1_add_self (a : RatV3) : qEq (qAdd a a) (qMul qTwo a) := by
  have h2 : qEq qTwo (qAdd qOne qOne) := by decide
  have h1 : qEq (qMul qTwo a) (qMul (qAdd qOne qOne) a) := qEq_congr_mul h2 (qEq_refl a)
  have h3 : qEq (qMul (qAdd qOne qOne) a) (qAdd (qMul qOne a) (qMul qOne a)) :=
    bt2m_qAdd_mul qOne qOne a
  have h4 : qEq (qMul qOne a) a := qEq_trans (qMul_comm qOne a) (qMul_one a)
  have h5 : qEq (qAdd (qMul qOne a) (qMul qOne a)) (qAdd a a) := qEq_congr_add h4 h4
  exact qEq_trans (qEq_symm h5) (qEq_trans (qEq_symm h3) (qEq_symm h1))

/-- Multiplication by a positive share is strictly increasing on the right: the
cross products of the hypothesis are multiplied by the positive numerator of the
factor. -/
theorem qb1_qMul_lt_mul_right (a b c : RatV3) (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul a c) (qMul b c) := by
  have hcn : (0 : Int) < c.num := by
    dsimp only [qLt, qZero] at hc
    simpa only [Int.natCast_one, Int.zero_mul, Int.one_mul, Int.mul_one] using hc
  have hcpos : (0 : Int) < c.num * (c.den : Int) := Int.mul_pos hcn (qDen_pos c)
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int))
      < b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h hcpos
  dsimp only [qLt, qMul]
  simp only [Int.natCast_mul]
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int))
      = a.num * (b.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int))
      = b.num * (a.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact h1

/-- A sum of scaled shares is the scale times the sum. -/
theorem qb1_qSum_map_mul {α : Type} (c : RatV3) :
    ∀ (L : List α) (f : α → RatV3),
      qEq (qSum (L.map (fun t => qMul c (f t)))) (qMul c (qSum (L.map f)))
  | [], _ => qEq_symm (qMul_zero c)
  | x :: xs, f => by
    have hIH := qb1_qSum_map_mul c xs f
    have hsplit : qEq (qSum ((x :: xs).map (fun t => qMul c (f t))))
        (qAdd (qMul c (f x)) (qMul c (qSum (xs.map f)))) :=
      qEq_congr_add (qEq_refl _) hIH
    have hdist : qEq (qMul c (qAdd (f x) (qSum (xs.map f))))
        (qAdd (qMul c (f x)) (qMul c (qSum (xs.map f)))) := qMul_distrib c (f x) _
    exact qEq_trans hsplit (qEq_symm hdist)

/-- A pointwise share identity lifts to the finite sum. -/
theorem qb1_qSum_congr {α : Type} (f g : α → RatV3) :
    ∀ L : List α, (∀ x ∈ L, qEq (f x) (g x)) → qEq (qSum (L.map f)) (qSum (L.map g))
  | [], _ => qEq_refl qZero
  | x :: xs, h => by
    have hx : qEq (f x) (g x) := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, qEq (f y) (g y) := fun y hy => h y (List.mem_cons_of_mem x hy)
    exact qEq_congr_add hx (qb1_qSum_congr f g xs hxs)

/-- The conformal factor is a congruence of the share line. -/
theorem qb1_omegaSq_congr {a b : RatV3} (h : qEq a b) : qEq (omegaSq a) (omegaSq b) :=
  qEq_congr_sub (qEq_refl qOne) (qEq_congr_mul (qEq_refl qFour) h)

/-- An integer square is nonnegative. -/
theorem qb1_int_sq_nonneg (a : Int) : (0 : Int) ≤ a * a := by
  have h : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := Int.natAbs_mul_self (a := a)
  rw [← h]
  exact Int.natCast_nonneg _

/-- Two equal integer squares differ by a sign. -/
theorem qb1_int_sq_eq (a b : Int) (h : a * a = b * b) : a = b ∨ a = -b := by
  have e : (a - b) * (a + b) = a * a - b * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have h1 : (a - b) * (a + b) = 0 := by rw [e, h]; omega
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · left; omega
  · right; omega

/-- A sum of two integer squares vanishes only when both vanish. -/
theorem qb1_int_sqsum (a b : Int) (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : (0 : Int) ≤ a * a := qb1_int_sq_nonneg a
  have hb : (0 : Int) ≤ b * b := qb1_int_sq_nonneg b
  have ha0 : a * a = 0 := by omega
  have hb0 : b * b = 0 := by omega
  constructor
  · rcases Int.mul_eq_zero.mp ha0 with h' | h' <;> omega
  · rcases Int.mul_eq_zero.mp hb0 with h' | h' <;> omega

/-- The doubling law of the rung dimension. -/
theorem qb1_D_tau_succ (n : Nat) : D_tau (n + 1) = 2 * D_tau n := by
  dsimp only [D_tau]
  rw [Nat.pow_succ, Nat.mul_comm]

/-! ## T.QB.1.1 — the regimes of the field -/

theorem T_QB_1_1_regimes : T_QB_1_1_regimes_stmt := by
  unfold T_QB_1_1_regimes_stmt
  constructor
  · intro eps
    dsimp only [qLt, qEq, omegaSq, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour, qQuarter]
    constructor
    · constructor <;> intro h <;> omega
    · constructor
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
  · dsimp only [qEq, omegaSq, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour]
    decide

/-- Subtracting a sum subtracts each summand in turn. -/
theorem qb1_qSub_add_right (a b c : RatV3) : qEq (qSub a (qAdd b c)) (qSub (qSub a b) c) := by
  have h1 : qEq (qSub a (qAdd b c)) (qAdd a (qAdd (qNeg b) (qNeg c))) :=
    qEq_congr_add (qEq_refl a) (qNeg_add b c)
  have h2 : qEq (qAdd a (qAdd (qNeg b) (qNeg c))) (qAdd (qAdd a (qNeg b)) (qNeg c)) :=
    qEq_symm (qAdd_assoc a (qNeg b) (qNeg c))
  exact qEq_trans h1 h2

/-- A share minus the difference that it opens is the subtrahend. -/
theorem qb1_qSub_sub_self (a b : RatV3) : qEq (qSub a (qSub a b)) b := by
  have h1 : qEq (qSub a (qSub a b)) (qAdd a (qAdd (qNeg a) (qNeg (qNeg b)))) :=
    qEq_congr_add (qEq_refl a) (qNeg_add a (qNeg b))
  have h2 : qEq (qAdd a (qAdd (qNeg a) (qNeg (qNeg b))))
      (qAdd (qAdd a (qNeg a)) (qNeg (qNeg b))) :=
    qEq_symm (qAdd_assoc a (qNeg a) (qNeg (qNeg b)))
  have h3 : qEq (qAdd (qAdd a (qNeg a)) (qNeg (qNeg b))) (qAdd qZero (qNeg (qNeg b))) :=
    qEq_congr_add (qAdd_neg a) (qEq_refl (qNeg (qNeg b)))
  have h4 : qEq (qAdd qZero (qNeg (qNeg b))) (qNeg (qNeg b)) := qZero_add _
  have h5 : qEq (qNeg (qNeg b)) b := qNeg_neg b
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h4 h5)))

/-- The conformal factor of a sum: the scaled summand is subtracted, so the
dilation of a rising density is the projection band of the increment. -/
theorem qb1_omegaSq_add (a b : RatV3) :
    qEq (omegaSq (qAdd a b)) (qSub (omegaSq a) (qMul qFour b)) := by
  have hd : qEq (qMul qFour (qAdd a b)) (qAdd (qMul qFour a) (qMul qFour b)) :=
    qMul_distrib qFour a b
  have h1 : qEq (omegaSq (qAdd a b)) (qSub qOne (qAdd (qMul qFour a) (qMul qFour b))) :=
    qEq_congr_sub (qEq_refl qOne) hd
  have h2 : qEq (qSub qOne (qAdd (qMul qFour a) (qMul qFour b)))
      (qSub (qSub qOne (qMul qFour a)) (qMul qFour b)) :=
    qb1_qSub_add_right qOne (qMul qFour a) (qMul qFour b)
  exact qEq_trans h1 h2

/-- The projection band is exactly four times the share interval. -/
theorem qb1_projBand_id (eps0 delta : RatV3) :
    qEq (projBandWidth eps0 delta) (qMul qFour delta) := by
  have h1 : qEq (projBandWidth eps0 delta)
      (qSub (omegaSq eps0) (qSub (omegaSq eps0) (qMul qFour delta))) :=
    qEq_congr_sub (qEq_refl (omegaSq eps0)) (qb1_omegaSq_add eps0 delta)
  exact qEq_trans h1 (qb1_qSub_sub_self (omegaSq eps0) (qMul qFour delta))

/-! ## T.QB.1.1 — the projection band -/

theorem T_QB_1_1_projband : T_QB_1_1_projband_stmt := by
  unfold T_QB_1_1_projband_stmt
  constructor
  · exact qb1_projBand_id
  · intro eps0 delta hd
    have h4 : qLt qZero qFour := by decide
    have hstep : qLt (qMul qZero qFour) (qMul delta qFour) :=
      qb1_qMul_lt_mul_right qZero delta qFour hd h4
    have hzero : qEq (qMul qZero qFour) qZero :=
      qEq_trans (qMul_comm qZero qFour) (qMul_zero qZero)
    have hflip : qEq (qMul delta qFour) (qMul qFour delta) := qMul_comm delta qFour
    have hprod : qLt qZero (qMul qFour delta) := (qLt_congr hzero hflip).mp hstep
    exact (qLt_congr (qEq_refl qZero) (qEq_symm (qb1_projBand_id eps0 delta))).mp hprod

/-! ## T.QB.1.3 — the ladder and the register closure -/

theorem T_QB_1_3_ladder : T_QB_1_3_ladder_stmt := by
  unfold T_QB_1_3_ladder_stmt
  dsimp only [dimPair, dimAntisym, dimVacExt, dimColorExt, dimCarrier]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem T_QB_1_3_interface : T_QB_1_3_interface_stmt := by
  unfold T_QB_1_3_interface_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    dsimp only [interfaceDim]
    omega
  · decide
  · decide

theorem T_QB_1_3_register : T_QB_1_3_register_stmt := by
  unfold T_QB_1_3_register_stmt
  dsimp only [nMajorana, nLepton, nQuark, nDminus, nVac, nRegister, dimCarrier, E_int,
    nCrystal, nClosureBase, nClosureTotal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## T.QB.1.4 — the saturation identity -/

/-- Shifting the exponent by one doubles the power of two. -/
theorem qb1_pow2_shift (k : Nat) : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by
  rw [Nat.pow_succ]

/-- The cumulative node information is the level count times the rung dimension. -/
theorem qb1_cumInfo (n : Nat) : cumInfo n = n * D_tau n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show cumInfo k + levelInfo (k + 1) = (k + 1) * D_tau (k + 1)
    dsimp only [levelInfo, D_tau] at ih ⊢
    rw [ih, qb1_pow2_shift k, ← Nat.add_mul]
    rw [Nat.mul_comm (2 ^ (k + 1)) 2, ← Nat.mul_assoc]
    rw [show k + (k + 1 + 1) = (k + 1) * 2 by omega]

theorem T_QB_1_4_saturation : T_QB_1_4_saturation_stmt := by
  unfold T_QB_1_4_saturation_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qb1_cumInfo
  · decide
  · intro n hn
    have hC : C_q = 16 := by decide
    have h5 : 5 ≤ n + 1 := by omega
    have hpow : 2 ^ 5 ≤ 2 ^ (n + 1) := pow2_mono h5
    dsimp only [D_tau]
    omega
  · intro n
    dsimp only [D_tau, rungDim]
    rw [Nat.pow_succ, Nat.mul_comm]
  · decide
  · decide
  · decide
  · decide

/-! ## The Gaussian kit for the circle, the pole and the reflections -/

/-- Subtracting a negation is adding. -/
theorem qb1_qSub_neg (a b : RatV3) : qEq (qSub a (qNeg b)) (qAdd a b) :=
  qEq_congr_add (qEq_refl a) (qNeg_neg b)

/-- A vanishing share squares to zero. -/
theorem qb1_sq_zero (z : RatV3) (h : qEq z qZero) : qEq (qMul z z) qZero := by
  have hz : z.num = 0 := (qEq_zero_iff z).mp h
  exact (qEq_zero_iff (qMul z z)).mpr (by
    show z.num * z.num = 0
    rw [hz]
    decide)

/-- A sum of two squares vanishes only when both shares vanish. -/
theorem qb1_sqsum_zero (a b : RatV3) (h : qEq (qAdd (qMul a a) (qMul b b)) qZero) :
    qEq a qZero ∧ qEq b qZero := by
  have hnum : (qAdd (qMul a a) (qMul b b)).num = 0 := (qEq_zero_iff _).mp h
  have hsum : a.num * a.num * ((b.den * b.den : Nat) : Int)
      + b.num * b.num * ((a.den * a.den : Nat) : Int) = 0 := hnum
  have hbpos : (0 : Int) < ((b.den * b.den : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos b.den_pos b.den_pos)
  have hapos : (0 : Int) < ((a.den * a.den : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos a.den_pos a.den_pos)
  have h1 : (0 : Int) <= a.num * a.num * ((b.den * b.den : Nat) : Int) :=
    Int.mul_nonneg (qb1_int_sq_nonneg a.num) (Int.le_of_lt hbpos)
  have h2 : (0 : Int) <= b.num * b.num * ((a.den * a.den : Nat) : Int) :=
    Int.mul_nonneg (qb1_int_sq_nonneg b.num) (Int.le_of_lt hapos)
  have h1z : a.num * a.num * ((b.den * b.den : Nat) : Int) = 0 := by omega
  have h2z : b.num * b.num * ((a.den * a.den : Nat) : Int) = 0 := by omega
  have han : a.num = 0 := by
    have haa : a.num * a.num = 0 := by
      rcases Int.mul_eq_zero.mp h1z with h' | h'
      · exact h'
      · exact absurd h' (Int.ne_of_gt hbpos)
    rcases Int.mul_eq_zero.mp haa with h' | h' <;> exact h'
  have hbn : b.num = 0 := by
    have hbb : b.num * b.num = 0 := by
      rcases Int.mul_eq_zero.mp h2z with h' | h'
      · exact h'
      · exact absurd h' (Int.ne_of_gt hapos)
    rcases Int.mul_eq_zero.mp hbb with h' | h' <;> exact h'
  exact ⟨(qEq_zero_iff a).mpr han, (qEq_zero_iff b).mpr hbn⟩

/-- The product of a Gaussian share with its conjugation is the squared modulus
in the real component and zero in the imaginary component. -/
theorem qb1_gMul_conj_self (z : GaussianRat) :
    gEq (gMul z (gConj z)) (qAdd (qMul z.1 z.1) (qMul z.2 z.2), qZero) := by
  refine ⟨?_, ?_⟩
  · dsimp only [gMul, gConj]
    exact qEq_trans (qEq_congr_sub (qEq_refl (qMul z.1 z.1)) (bt2m_qMul_neg_right z.2 z.2))
      (qb1_qSub_neg (qMul z.1 z.1) (qMul z.2 z.2))
  · dsimp only [gMul, gConj]
    have h1 : qEq (qAdd (qMul z.1 (qNeg z.2)) (qMul z.2 z.1))
        (qAdd (qNeg (qMul z.1 z.2)) (qMul z.2 z.1)) :=
      qEq_congr_add (bt2m_qMul_neg_right z.1 z.2) (qEq_refl _)
    have h2 : qEq (qAdd (qNeg (qMul z.1 z.2)) (qMul z.2 z.1))
        (qAdd (qNeg (qMul z.1 z.2)) (qMul z.1 z.2)) :=
      qEq_congr_add (qEq_refl _) (qMul_comm z.2 z.1)
    have h3 : qEq (qAdd (qNeg (qMul z.1 z.2)) (qMul z.1 z.2)) qZero :=
      qEq_trans (qAdd_comm (qNeg (qMul z.1 z.2)) (qMul z.1 z.2))
        (qAdd_neg (qMul z.1 z.2))
    exact qEq_trans h1 (qEq_trans h2 h3)

/-- The squared modulus is the real component of the product with the conjugation. -/
theorem qb1_normSq_conj (z : GaussianRat) :
    qEq (qAdd (qMul z.1 z.1) (qMul z.2 z.2)) (gMul z (gConj z)).1 :=
  qEq_symm (qb1_gMul_conj_self z).1

/-- A share on the unit circle is a unit of the Gaussian shares: the product with
its conjugation is the Gaussian unit. -/
theorem qb1_unit_conj (z : GaussianRat) (h : OnUnitCircle z) :
    gEq (gMul z (gConj z)) gOne := by
  have hprod := qb1_gMul_conj_self z
  refine ⟨?_, ?_⟩
  · exact qEq_trans hprod.1 h
  · exact hprod.2

/-- The unit circle is multiplicative: the modulus of a product is the product of
the moduli, computed through the conjugation rather than through the cross terms. -/
theorem qb1_onCircle_mul (z1 z2 : GaussianRat) (h1 : OnUnitCircle z1)
    (h2 : OnUnitCircle z2) : OnUnitCircle (gMul z1 z2) := by
  have hc : gEq (gConj (gMul z1 z2)) (gMul (gConj z1) (gConj z2)) := qb0_gConj_mul z1 z2
  have hshuffle : gEq (gMul (gMul z1 z2) (gMul (gConj z1) (gConj z2)))
      (gMul (gMul z1 (gConj z1)) (gMul z2 (gConj z2))) := by
    refine bt3_gEq_trans (bt3_gMul_assoc_l z1 z2 (gMul (gConj z1) (gConj z2))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl z1)
      (bt3_gEq_symm (bt3_gMul_assoc_l z2 (gConj z1) (gConj z2)))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl z1)
      (bt3_gMul_congr (bt3_gMul_comm_l z2 (gConj z1)) (bt3_gEq_refl (gConj z2)))) ?_
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl z1)
      (bt3_gMul_assoc_l (gConj z1) z2 (gConj z2))) ?_
    exact bt3_gEq_symm (bt3_gMul_assoc_l z1 (gConj z1) (gMul z2 (gConj z2)))
  have hstep : gEq (gMul (gMul z1 z2) (gConj (gMul z1 z2)))
      (gMul (gMul z1 (gConj z1)) (gMul z2 (gConj z2))) :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl (gMul z1 z2)) hc) hshuffle
  have hleft : gEq (gMul (gMul z1 (gConj z1)) (gMul z2 (gConj z2))) gOne :=
    bt3_gEq_trans (bt3_gMul_congr (qb1_unit_conj z1 h1) (qb1_unit_conj z2 h2))
      (bt3_gMul_one_l gOne)
  have hunit : gEq (gMul (gMul z1 z2) (gConj (gMul z1 z2))) gOne :=
    bt3_gEq_trans hstep hleft
  exact qEq_trans (qb1_normSq_conj (gMul z1 z2)) hunit.1

/-! ## T.QB.1.4 — the pole and the circle -/

theorem T_QB_1_4_pole : T_QB_1_4_pole_stmt := by
  unfold T_QB_1_4_pole_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hstep : qEq (qMul qFour (qMul qQuarter (qSub qOne x)))
        (qMul (qMul qFour qQuarter) (qSub qOne x)) :=
      qEq_symm (qMul_assoc qFour qQuarter (qSub qOne x))
    have hq : qEq (qMul qFour qQuarter) qOne := by decide
    have hstep2 : qEq (qMul (qMul qFour qQuarter) (qSub qOne x))
        (qMul qOne (qSub qOne x)) := qEq_congr_mul hq (qEq_refl (qSub qOne x))
    have hstep3 : qEq (qMul qOne (qSub qOne x)) (qSub qOne x) :=
      qEq_trans (qMul_comm qOne (qSub qOne x)) (qMul_one (qSub qOne x))
    have hchain : qEq (qMul qFour (qMul qQuarter (qSub qOne x))) (qSub qOne x) :=
      qEq_trans hstep (qEq_trans hstep2 hstep3)
    dsimp only [poleEps, omegaSq]
    exact qEq_trans (qEq_congr_sub (qEq_refl qOne) hchain) (qb1_qSub_sub_self qOne x)
  · intro z
    dsimp only [IsMatter, poleEps, qLt, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour, qQuarter]
    constructor <;> intro h <;> omega
  · intro z
    dsimp only [IsVirtualPole, poleEps, qEq, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour, qQuarter]
    constructor <;> intro h <;> omega
  · intro z
    dsimp only [IsAntimatter, poleEps, qLt, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour, qQuarter]
    constructor <;> intro h <;> omega
  · intro z hunit hreal
    have hB : z.2.num = 0 := by
      dsimp only [IsRealPole, qEq, qZero] at hreal
      simpa using hreal
    have hbb : qEq (qMul z.2 z.2) qZero := qb1_sq_zero z.2 ((qEq_zero_iff z.2).mpr hB)
    have hsum : qEq (qAdd (qMul z.1 z.1) (qMul z.2 z.2)) (qMul z.1 z.1) :=
      qEq_trans (qEq_congr_add (qEq_refl (qMul z.1 z.1)) hbb) (qAdd_zero (qMul z.1 z.1))
    have hsq1 : qEq (qMul z.1 z.1) qOne := qEq_trans (qEq_symm hsum) hunit
    have hsq : z.1.num * z.1.num = (z.1.den : Int) * (z.1.den : Int) := by
      dsimp only [qEq, qMul, qOne] at hsq1
      simpa using hsq1
    rcases qb1_int_sq_eq z.1.num (z.1.den : Int) hsq with h | h
    · left
      dsimp only [poleEps, qEq, qSub, qAdd, qNeg, qMul, qOne, qZero, qQuarter]
      omega
    · right
      dsimp only [poleEps, qEq, qSub, qAdd, qNeg, qMul, qOne, qZero, qQuarter, qHalf]
      omega
  · intro v hsph
    constructor
    · intro hsq1
      have hc : qEq (qAdd (qMul v.1 v.1) (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2)))
          (qAdd qOne (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2))) :=
        qEq_congr_add hsq1 (qEq_refl _)
      have hstep : qEq (qAdd qOne (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2))) qOne :=
        qEq_trans (qEq_symm hc) hsph
      have hT : qEq (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2)) qZero := by
        dsimp only [qEq, qAdd, qOne, qZero] at hstep ⊢
        omega
      exact qb1_sqsum_zero v.2.1 v.2.2 hT
    · rintro ⟨h1, h2⟩
      have hB2 : qEq (qMul v.2.1 v.2.1) qZero := qb1_sq_zero v.2.1 h1
      have hC2 : qEq (qMul v.2.2 v.2.2) qZero := qb1_sq_zero v.2.2 h2
      have hT : qEq (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2)) qZero :=
        qEq_trans (qEq_congr_add hB2 hC2)
          (qEq_trans (qAdd_zero qZero) (qEq_symm (qZero_add qZero)))
      have hstep : qEq (qAdd (qMul v.1 v.1) (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2)))
          (qAdd (qMul v.1 v.1) qZero) := qEq_congr_add (qEq_refl (qMul v.1 v.1)) hT
      exact qEq_trans (qEq_symm (qAdd_zero (qMul v.1 v.1)))
        (qEq_trans (qEq_symm hstep) hsph)
/-- One less a share plus one more is two. -/
theorem qb1_inner_half (z : RatV3) : qEq (qAdd (qSub qOne z) (qAdd qOne z)) qTwo := by
  dsimp only [qEq, qAdd, qSub, qNeg, qOne, qTwo]
  simp only [Int.natCast_one, Int.natCast_mul, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.one_mul, Int.mul_one, Int.neg_mul]
  omega

/-- The signed pole charge of a negated share complements it to a half. -/
theorem qb1_poleEps_neg (z : RatV3) :
    qEq (qAdd (poleEps z) (poleEps (qNeg z))) qHalf := by
  have hpos : qEq (poleEps (qNeg z)) (qMul qQuarter (qAdd qOne z)) :=
    qEq_congr_mul (qEq_refl qQuarter) (qb1_qSub_neg qOne z)
  have h1 : qEq (qAdd (poleEps z) (poleEps (qNeg z)))
      (qAdd (qMul qQuarter (qSub qOne z)) (qMul qQuarter (qAdd qOne z))) :=
    qEq_congr_add (qEq_refl (poleEps z)) hpos
  have h2 : qEq (qAdd (qMul qQuarter (qSub qOne z)) (qMul qQuarter (qAdd qOne z)))
      (qMul qQuarter (qAdd (qSub qOne z) (qAdd qOne z))) :=
    qEq_symm (qMul_distrib qQuarter (qSub qOne z) (qAdd qOne z))
  have h3 : qEq (qMul qQuarter (qAdd (qSub qOne z) (qAdd qOne z))) (qMul qQuarter qTwo) :=
    qEq_congr_mul (qEq_refl qQuarter) (qb1_inner_half z)
  have h4 : qEq (qMul qQuarter qTwo) qHalf := by decide
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))

/-- The reflections preserve the unit circle. -/
theorem qb1_onCircle_reflLR (z : GaussianRat) (h : OnUnitCircle z) :
    OnUnitCircle (reflLR z) := by
  have hn : qEq (qMul (qNeg z.1) (qNeg z.1)) (qMul z.1 z.1) := qb0_qMul_neg_neg z.1 z.1
  exact qEq_trans (qEq_congr_add hn (qEq_refl (qMul z.2 z.2))) h

theorem qb1_onCircle_reflUD (z : GaussianRat) (h : OnUnitCircle z) :
    OnUnitCircle (reflUD z) := by
  have hn : qEq (qMul (qNeg z.2) (qNeg z.2)) (qMul z.2 z.2) := qb0_qMul_neg_neg z.2 z.2
  exact qEq_trans (qEq_congr_add (qEq_refl (qMul z.1 z.1)) hn) h

theorem qb1_onCircle_reflCPT (z : GaussianRat) (h : OnUnitCircle z) :
    OnUnitCircle (reflCPT z) := by
  have hn1 : qEq (qMul (qNeg z.1) (qNeg z.1)) (qMul z.1 z.1) := qb0_qMul_neg_neg z.1 z.1
  have hn2 : qEq (qMul (qNeg z.2) (qNeg z.2)) (qMul z.2 z.2) := qb0_qMul_neg_neg z.2 z.2
  exact qEq_trans (qEq_congr_add hn1 hn2) h

/-! ## T.QB.1.4 — the circle closure and the reflections -/

theorem T_QB_1_4_circle : T_QB_1_4_circle_stmt := by
  unfold T_QB_1_4_circle_stmt
  refine ⟨?_, ?_⟩
  · exact qb1_onCircle_mul
  · refine ⟨(⟨3, 5, by decide⟩, ⟨4, 5, by decide⟩), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem T_QB_1_4_cpt : T_QB_1_4_cpt_stmt := by
  unfold T_QB_1_4_cpt_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qb1_onCircle_reflLR
  · exact qb1_onCircle_reflUD
  · exact qb1_onCircle_reflCPT
  · intro z
    exact ⟨qNeg_neg z.1, qEq_refl z.2⟩
  · intro z
    exact ⟨qEq_refl z.1, qNeg_neg z.2⟩
  · intro z
    exact ⟨qNeg_neg z.1, qNeg_neg z.2⟩
  · intro z
    exact ⟨⟨qEq_refl _, qEq_refl _⟩, ⟨qEq_refl _, qEq_refl _⟩⟩
  · intro z
    refine ⟨?_, ?_⟩
    · exact qb1_poleEps_neg z.1
    · exact qb1_poleEps_neg z.1
  · intro z
    exact ⟨⟨qEq_refl _, qEq_refl _⟩, ⟨qEq_refl _, qEq_refl _⟩⟩
  · intro z hanti hleft
    refine ⟨?_, ?_⟩
    · dsimp only [IsMatter, IsAntimatter, reflLR, qLt, qNeg, qZero] at hanti ⊢
      omega
    · dsimp only [IsLeftHanded, reflLR]
      exact hleft
  · intro z hanti hright
    refine ⟨?_, ?_⟩
    · dsimp only [IsMatter, IsAntimatter, reflCPT, qLt, qNeg, qZero] at hanti ⊢
      omega
    · dsimp only [IsLeftHanded, IsRightHanded, reflCPT, qLt, qNeg, qZero] at hright ⊢
      omega
  · intro z
    refine ⟨?_, ?_⟩
    · intro h
      dsimp only [IsLeftHanded, IsRightHanded, reflUD, qLt, qNeg, qZero] at h ⊢
      omega
    · intro h
      dsimp only [IsLeftHanded, IsRightHanded, reflUD, qLt, qNeg, qZero] at h ⊢
      omega

/-! ## T.QB.1.1 — the tick dilation, the density and the signature -/

theorem qb1_omegaSq_zero : qEq (omegaSq qZero) qOne := by decide

/-- The tick dilation of n copies of a share is n times the share. -/
theorem qb1_tickEps (c : RatV3) :
    ∀ n : Nat, qEq (tickEps c n) (qMul (qOfInt (n : Int)) c)
  | 0 => by
    have h0 : tickEps c 0 = qZero := rfl
    rw [h0]
    dsimp only [qOfInt, qMul, qEq, qZero]
    omega
  | n + 1 => by
    have hIH := qb1_tickEps c n
    have h1 : qEq (tickEps c (n + 1)) (qAdd c (qMul (qOfInt (n : Int)) c)) :=
      qEq_congr_add (qEq_refl c) hIH
    have h2 : qEq (qAdd c (qMul (qOfInt (n : Int)) c))
        (qMul (qAdd qOne (qOfInt (n : Int))) c) := by
      have d1 : qEq (qMul (qAdd qOne (qOfInt (n : Int))) c)
          (qAdd (qMul qOne c) (qMul (qOfInt (n : Int)) c)) :=
        bt2m_qAdd_mul qOne (qOfInt (n : Int)) c
      have d2 : qEq (qMul qOne c) c := qEq_trans (qMul_comm qOne c) (qMul_one c)
      exact qEq_symm (qEq_trans d1 (qEq_congr_add d2 (qEq_refl _)))
    have h3 : qEq (qMul (qAdd qOne (qOfInt (n : Int))) c)
        (qMul (qOfInt ((n + 1 : Nat) : Int)) c) := by
      have e : qEq (qAdd qOne (qOfInt (n : Int))) (qOfInt ((n + 1 : Nat) : Int)) := by
        dsimp only [qEq, qAdd, qOfInt, qOne]
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
        omega
      exact qEq_congr_mul e (qEq_refl c)
    exact qEq_trans h1 (qEq_trans h2 h3)

/-- The density of an edge rises by the appended charge. -/
theorem qb1_appendExc_eps (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat)
    (r : Rung) (f : Family) :
    qEq (edgeEps tbl (appendExc cfg e (r, f)) e) (qAdd (tbl r f) (edgeEps tbl cfg e)) := by
  dsimp only [edgeEps, appendExc, qSum]
  rw [ite_eq_left rfl]
  exact qEq_refl _

/-- The emergent metric carries the Lorentzian signature below the quarter. -/
theorem qb1_metricDiag_zero (eps : RatV3) :
    qEq (metricDiag eps 0) (qNeg (omegaSq eps)) := by
  dsimp only [metricDiag]
  rw [show etaDiag (0 : Fin 4) = qNeg qOne from rfl]
  exact qEq_trans (bt2m_qMul_neg_right (omegaSq eps) qOne)
    (qEq_congr_neg (qMul_one (omegaSq eps)))

/-- The three space directions of the emergent metric carry the unit signature. -/
theorem qb1_etaDiag_pos (i : Fin 3) : etaDiag (succ3 i) = qOne := by
  have h : ¬ (succ3 i = (0 : Fin 4)) := by
    intro hh
    have hv : (succ3 i).val = 0 := by rw [hh]; rfl
    dsimp only [succ3] at hv
    omega
  dsimp only [etaDiag, etaOf]
  rw [ite_eq_right h]

/-- The interval of the emergent metric is the conformal factor times the flat
interval: the factor is distributed over the four directions of the sum. -/
theorem qb1_metricInterval_scale (eps_q : RatV3) (dx : Fin 4 → RatV3) :
    qEq (metricInterval eps_q dx) (qMul (omegaSq eps_q) (etaInterval dx)) := by
  have hpoint : ∀ mu ∈ List.finRange 4,
      qEq (qMul (metricDiag eps_q mu) (qMul (dx mu) (dx mu)))
          (qMul (omegaSq eps_q) (qMul (etaDiag mu) (qMul (dx mu) (dx mu)))) := by
    intro mu _
    dsimp only [metricDiag]
    exact qMul_assoc (omegaSq eps_q) (etaDiag mu) (qMul (dx mu) (dx mu))
  have hmap := qb1_qSum_congr
    (fun mu => qMul (metricDiag eps_q mu) (qMul (dx mu) (dx mu)))
    (fun mu => qMul (omegaSq eps_q) (qMul (etaDiag mu) (qMul (dx mu) (dx mu))))
    (List.finRange 4) hpoint
  have hdist := qb1_qSum_map_mul (omegaSq eps_q) (List.finRange 4)
    (fun mu => qMul (etaDiag mu) (qMul (dx mu) (dx mu)))
  dsimp only [metricInterval, etaInterval]
  exact qEq_trans hmap hdist

theorem T_QB_1_1_density : T_QB_1_1_density_stmt := by
  unfold T_QB_1_1_density_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0Sq lam0Sq tbl cfg e he
    have hE : edgeEps tbl cfg e = qZero := by
      dsimp only [edgeEps]
      rw [he]
      rfl
    have hw : qEq (omegaSq (edgeEps tbl cfg e)) qOne := by
      rw [hE]
      exact qb1_omegaSq_zero
    constructor
    · dsimp only [hSqField]
      exact qEq_trans (qEq_congr_mul hw (qEq_refl h0Sq))
        (qEq_trans (qMul_comm qOne h0Sq) (qMul_one h0Sq))
    · dsimp only [poissonRateSq]
      exact qEq_trans (qEq_congr_mul hw (qEq_refl lam0Sq))
        (qEq_trans (qMul_comm qOne lam0Sq) (qMul_one lam0Sq))
  · intro tbl cfg e r f hpos
    have hEq := qb1_appendExc_eps tbl cfg e r f
    have harg : qEq (edgeEps tbl (appendExc cfg e (r, f)) e)
        (qAdd (edgeEps tbl cfg e) (tbl r f)) :=
      qEq_trans hEq (qAdd_comm (tbl r f) (edgeEps tbl cfg e))
    constructor
    · exact (qLt_congr (qEq_refl (edgeEps tbl cfg e)) harg).mpr
        (bt2m_lt_add_pos hpos)
    · have h4 : qLt qZero qFour := by decide
      have hpos4 : qLt qZero (qMul (tbl r f) qFour) :=
        qb1_qMul_lt_mul_right qZero (tbl r f) qFour hpos h4
      have hpos4' : qLt qZero (qMul qFour (tbl r f)) :=
        (qLt_congr (qEq_refl qZero) (qMul_comm (tbl r f) qFour)).mp hpos4
      have hw : qEq (omegaSq (edgeEps tbl (appendExc cfg e (r, f)) e))
          (qSub (omegaSq (edgeEps tbl cfg e)) (qMul qFour (tbl r f))) :=
        qEq_trans (qb1_omegaSq_congr harg) (qb1_omegaSq_add (edgeEps tbl cfg e) (tbl r f))
      have hcross : qLt (qSub (omegaSq (edgeEps tbl cfg e)) (qMul qFour (tbl r f)))
          (omegaSq (edgeEps tbl cfg e)) := z_sub_lt_self hpos4'
      exact (qLt_congr hw (qEq_refl (omegaSq (edgeEps tbl cfg e)))).mpr hcross
  · intro h0Sq lam0Sq tbl cfg e r f hpos h0pos hlpos hl
    have hEq := qb1_appendExc_eps tbl cfg e r f
    have harg : qEq (edgeEps tbl (appendExc cfg e (r, f)) e)
        (qAdd (edgeEps tbl cfg e) (tbl r f)) :=
      qEq_trans hEq (qAdd_comm (tbl r f) (edgeEps tbl cfg e))
    have h4 : qLt qZero qFour := by decide
    have hpos4 : qLt qZero (qMul (tbl r f) qFour) :=
      qb1_qMul_lt_mul_right qZero (tbl r f) qFour hpos h4
    have hpos4' : qLt qZero (qMul qFour (tbl r f)) :=
      (qLt_congr (qEq_refl qZero) (qMul_comm (tbl r f) qFour)).mp hpos4
    have hw : qEq (omegaSq (edgeEps tbl (appendExc cfg e (r, f)) e))
        (qSub (omegaSq (edgeEps tbl cfg e)) (qMul qFour (tbl r f))) :=
      qEq_trans (qb1_omegaSq_congr harg) (qb1_omegaSq_add (edgeEps tbl cfg e) (tbl r f))
    have hcross : qLt (qSub (omegaSq (edgeEps tbl cfg e)) (qMul qFour (tbl r f)))
        (omegaSq (edgeEps tbl cfg e)) := z_sub_lt_self hpos4'
    have hcontract : qLt (omegaSq (edgeEps tbl (appendExc cfg e (r, f)) e))
        (omegaSq (edgeEps tbl cfg e)) :=
      (qLt_congr hw (qEq_refl (omegaSq (edgeEps tbl cfg e)))).mpr hcross
    constructor
    · dsimp only [hSqField]
      exact qb1_qMul_lt_mul_right _ _ h0Sq hcontract h0pos
    · dsimp only [poissonRateSq]
      exact qb1_qMul_lt_mul_right _ _ lam0Sq hcontract hlpos
  · intro c hc
    refine ⟨c.den, ?_⟩
    have hnum : (0 : Int) < c.num := (qLt_qZero_iff c).mp hc
    have hd : (0 : Int) < (c.den : Int) := qDen_pos c
    have he : qEq (tickEps c c.den) (qMul (qOfInt ((c.den : Nat) : Int)) c) := qb1_tickEps c c.den
    have hX : qLt qQuarter (qMul (qOfInt ((c.den : Nat) : Int)) c) := by
      dsimp only [qLt, qQuarter, qMul, qOfInt]
      simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
      have h2 : (c.den : Int) * 1 <= (c.den : Int) * c.num :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hd)
      have h4 : (c.den : Int) * 1 * 4 <= (c.den : Int) * c.num * 4 :=
        Int.mul_le_mul_of_nonneg_right h2 (by decide)
      omega
    exact (qLt_congr (qEq_refl qQuarter) he).mpr hX

theorem T_QB_1_1_signature : T_QB_1_1_signature_stmt := by
  unfold T_QB_1_1_signature_stmt
  constructor
  · intro eps h0 hlt
    have hreg := T_QB_1_1_regimes
    unfold T_QB_1_1_regimes_stmt at hreg
    have hposw : qLt qZero (omegaSq eps) := (hreg.1 eps).1.mp hlt
    constructor
    · exact (qLt_congr (qb1_metricDiag_zero eps) (qEq_refl qZero)).mpr (by
        dsimp only [qLt, qNeg, qZero] at hposw ⊢
        omega)
    · intro i
      have h1 : qEq (metricDiag eps (succ3 i)) (omegaSq eps) := by
        dsimp only [metricDiag]
        rw [qb1_etaDiag_pos i]
        exact qMul_one (omegaSq eps)
      exact (qLt_congr (qEq_refl qZero) h1).mpr hposw
  · intro eps dx
    exact qb1_metricInterval_scale eps dx

/-! ## The matrix kit — the finite sum over Gaussian shares -/

/-- The finite sum of a list of Gaussian shares. -/
def qb1_gsum (l : List GaussianRat) : GaussianRat := l.foldr (fun x acc => gAdd x acc) gZero

/-- A four-term exchange: the two inner summands are regrouped. -/
theorem qb1_gAdd4_swap (a b c d : GaussianRat) :
    gEq (gAdd (gAdd a b) (gAdd c d)) (gAdd (gAdd a c) (gAdd b d)) := by
  have h1 : gEq (gAdd (gAdd a b) (gAdd c d)) (gAdd a (gAdd b (gAdd c d))) :=
    bt3_gAdd_assoc_l a b (gAdd c d)
  have h2 : gEq (gAdd b (gAdd c d)) (gAdd c (gAdd b d)) := by
    refine bt3_gEq_trans (bt3_gEq_symm (bt3_gAdd_assoc_l b c d)) ?_
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gAdd_comm_l b c) (bt3_gEq_refl d))
      (bt3_gAdd_assoc_l c b d)
  have h3 : gEq (gAdd a (gAdd b (gAdd c d))) (gAdd a (gAdd c (gAdd b d))) :=
    bt3_gAdd_congr (bt3_gEq_refl a) h2
  have h4 : gEq (gAdd a (gAdd c (gAdd b d))) (gAdd (gAdd a c) (gAdd b d)) :=
    bt3_gEq_symm (bt3_gAdd_assoc_l a c (gAdd b d))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h3 h4)

/-- A pointwise identity lifts to the finite sum. -/
theorem qb1_gsum_congr {α : Type} (f g : α → GaussianRat) :
    ∀ l : List α, (∀ x ∈ l, gEq (f x) (g x)) → gEq (qb1_gsum (l.map f)) (qb1_gsum (l.map g))
  | [], _ => bt3_gEq_refl gZero
  | x :: xs, h => by
    have hx : gEq (f x) (g x) := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, gEq (f y) (g y) := fun y hy => h y (List.mem_cons_of_mem x hy)
    exact bt3_gAdd_congr hx (qb1_gsum_congr f g xs hxs)

/-- A sum of zeros vanishes. -/
theorem qb1_gsum_zero {α : Type} :
    ∀ l : List α, gEq (qb1_gsum (l.map (fun _ => gZero))) gZero
  | [] => bt3_gEq_refl gZero
  | x :: xs => by
    refine bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl gZero) (qb1_gsum_zero xs)) ?_
    exact bt3_gAdd_zero_l gZero

/-- A pointwise sum lifts to the finite sum. -/
theorem qb1_gsum_map_add {α : Type} (f g : α → GaussianRat) :
    ∀ l : List α, gEq (qb1_gsum (l.map (fun x => gAdd (f x) (g x))))
      (gAdd (qb1_gsum (l.map f)) (qb1_gsum (l.map g)))
  | [] => bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | x :: xs => by
    have hIH := qb1_gsum_map_add f g xs
    have h1 : gEq (qb1_gsum ((x :: xs).map (fun y => gAdd (f y) (g y))))
        (gAdd (gAdd (f x) (g x)) (gAdd (qb1_gsum (xs.map f)) (qb1_gsum (xs.map g)))) :=
      bt3_gAdd_congr (bt3_gEq_refl (gAdd (f x) (g x))) hIH
    have h2 : gEq (gAdd (gAdd (f x) (g x)) (gAdd (qb1_gsum (xs.map f)) (qb1_gsum (xs.map g))))
        (gAdd (gAdd (f x) (qb1_gsum (xs.map f))) (gAdd (g x) (qb1_gsum (xs.map g)))) :=
      qb1_gAdd4_swap (f x) (g x) (qb1_gsum (xs.map f)) (qb1_gsum (xs.map g))
    exact bt3_gEq_trans h1 h2

/-- A common left factor passes through the finite sum. -/
theorem qb1_gsum_distrib_left {α : Type} (c : GaussianRat) (f : α → GaussianRat) :
    ∀ l : List α, gEq (qb1_gsum (l.map (fun x => gMul c (f x)))) (gMul c (qb1_gsum (l.map f)))
  | [] => bt3_gEq_symm (bt3_gMul_zero_r c)
  | x :: xs => by
    have hIH := qb1_gsum_distrib_left c f xs
    have h1 : gEq (qb1_gsum ((x :: xs).map (fun y => gMul c (f y))))
        (gAdd (gMul c (f x)) (gMul c (qb1_gsum (xs.map f)))) :=
      bt3_gAdd_congr (bt3_gEq_refl (gMul c (f x))) hIH
    have h2 : gEq (gMul c (gAdd (f x) (qb1_gsum (xs.map f))))
        (gAdd (gMul c (f x)) (gMul c (qb1_gsum (xs.map f)))) :=
      bt3_gMul_distrib_l c (f x) (qb1_gsum (xs.map f))
    exact bt3_gEq_trans h1 (bt3_gEq_symm h2)

/-- A common right factor passes through the finite sum. -/
theorem qb1_gsum_distrib_right {α : Type} (c : GaussianRat) (f : α → GaussianRat) :
    ∀ l : List α, gEq (qb1_gsum (l.map (fun x => gMul (f x) c))) (gMul (qb1_gsum (l.map f)) c)
  | [] => bt3_gEq_symm (bt3_gMul_zero_l c)
  | x :: xs => by
    have hIH := qb1_gsum_distrib_right c f xs
    have h1 : gEq (qb1_gsum ((x :: xs).map (fun y => gMul (f y) c)))
        (gAdd (gMul (f x) c) (gMul (qb1_gsum (xs.map f)) c)) :=
      bt3_gAdd_congr (bt3_gEq_refl (gMul (f x) c)) hIH
    have h2 : gEq (gMul (gAdd (f x) (qb1_gsum (xs.map f))) c)
        (gAdd (gMul (f x) c) (gMul (qb1_gsum (xs.map f)) c)) :=
      bt3_gMul_distrib_r c (f x) (qb1_gsum (xs.map f))
    exact bt3_gEq_trans h1 (bt3_gEq_symm h2)

/-- The double sum does not depend on the order in which the two indices are read. -/
theorem qb1_gsum_swap {α β : Type} (l2 : List β) (f : α → β → GaussianRat) (l1 : List α) :
    gEq (qb1_gsum (l1.map (fun a => qb1_gsum (l2.map (fun b => f a b)))))
        (qb1_gsum (l2.map (fun b => qb1_gsum (l1.map (fun a => f a b))))) := by
  induction l1 with
  | nil => exact bt3_gEq_symm (qb1_gsum_zero l2)
  | cons a rest hIH =>
    have h2 : gEq (qb1_gsum (l2.map (fun b => qb1_gsum ((a :: rest).map (fun a' => f a' b)))))
        (gAdd (qb1_gsum (l2.map (fun b => f a b)))
          (qb1_gsum (l2.map (fun b => qb1_gsum (rest.map (fun a' => f a' b)))))) :=
      qb1_gsum_map_add (fun b => f a b) (fun b => qb1_gsum (rest.map (fun a' => f a' b))) l2
    have h3 : gEq (gAdd (qb1_gsum (l2.map (fun b => f a b)))
          (qb1_gsum (l2.map (fun b => qb1_gsum (rest.map (fun a' => f a' b))))))
        (gAdd (qb1_gsum (l2.map (fun b => f a b)))
          (qb1_gsum (rest.map (fun a' => qb1_gsum (l2.map (fun b => f a' b)))))) :=
      bt3_gAdd_congr (bt3_gEq_refl _) (bt3_gEq_symm hIH)
    exact bt3_gEq_symm (bt3_gEq_trans h2 h3)

/-- Matrix equality is transitive. -/
theorem qb1_mEq_trans {A B C : Mat4} (h1 : mEq A B) (h2 : mEq B C) : mEq A C :=
  fun i j => bt3_gEq_trans (h1 i j) (h2 i j)

/-- Matrix equality is reflexive. -/
theorem qb1_mEq_refl (A : Mat4) : mEq A A := fun i j => bt3_gEq_refl (A i j)

/-- Matrix equality is symmetric. -/
theorem qb1_mEq_symm {A B : Mat4} (h : mEq A B) : mEq B A := fun i j => bt3_gEq_symm (h i j)

/-- An entry of the product is the finite sum of its terms. -/
theorem qb1_mMul_entry (A B : Mat4) (i j : Fin 4) :
    mMul A B i j = qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (B k j))) := by
  dsimp only [mMul, qb1_gsum]
  exact (List.foldr_map).symm

/-- An entry of the trace is the finite sum of the diagonal. -/
theorem qb1_tr4_entry (A : Mat4) :
    tr4 A = qb1_gsum ((List.finRange 4).map (fun i => A i i)) := by
  dsimp only [tr4, mTr, qb1_gsum]
  exact (List.foldr_map).symm

/-- The product of matrices is associative. -/
theorem qb1_mMul_assoc (A B C : Mat4) : mEq (mMul (mMul A B) C) (mMul A (mMul B C)) := by
  intro i j
  rw [qb1_mMul_entry (mMul A B) C i j, qb1_mMul_entry A (mMul B C) i j]
  have h1 : gEq (qb1_gsum ((List.finRange 4).map (fun l => gMul ((mMul A B) i l) (C l j))))
      (qb1_gsum ((List.finRange 4).map
        (fun l => gMul (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (B k l)))) (C l j)))) :=
    qb1_gsum_congr _ _ _ (fun l _ => by
      rw [qb1_mMul_entry A B i l]
      exact bt3_gEq_refl _)
  have h2 : gEq (qb1_gsum ((List.finRange 4).map
        (fun l => gMul (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (B k l)))) (C l j))))
      (qb1_gsum ((List.finRange 4).map (fun l => qb1_gsum ((List.finRange 4).map
        (fun k => gMul (gMul (A i k) (B k l)) (C l j)))))) :=
    qb1_gsum_congr _ _ _ (fun l _ =>
      bt3_gEq_symm (qb1_gsum_distrib_right (C l j) (fun k => gMul (A i k) (B k l)) (List.finRange 4)))
  have h3 : gEq (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) ((mMul B C) k j))))
      (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k)
        (qb1_gsum ((List.finRange 4).map (fun l => gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ => by
      rw [qb1_mMul_entry B C k j]
      exact bt3_gEq_refl _)
  have h4 : gEq (qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k)
        (qb1_gsum ((List.finRange 4).map (fun l => gMul (B k l) (C l j)))))))
      (qb1_gsum ((List.finRange 4).map (fun k => qb1_gsum ((List.finRange 4).map
        (fun l => gMul (A i k) (gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      bt3_gEq_symm (qb1_gsum_distrib_left (A i k) (fun l => gMul (B k l) (C l j)) (List.finRange 4)))
  have h5 : gEq (qb1_gsum ((List.finRange 4).map (fun l => qb1_gsum ((List.finRange 4).map
        (fun k => gMul (gMul (A i k) (B k l)) (C l j))))))
      (qb1_gsum ((List.finRange 4).map (fun k => qb1_gsum ((List.finRange 4).map
        (fun l => gMul (gMul (A i k) (B k l)) (C l j)))))) :=
    qb1_gsum_swap (List.finRange 4) (fun l k => gMul (gMul (A i k) (B k l)) (C l j)) (List.finRange 4)
  have h6 : gEq (qb1_gsum ((List.finRange 4).map (fun k => qb1_gsum ((List.finRange 4).map
        (fun l => gMul (gMul (A i k) (B k l)) (C l j))))))
      (qb1_gsum ((List.finRange 4).map (fun k => qb1_gsum ((List.finRange 4).map
        (fun l => gMul (A i k) (gMul (B k l) (C l j))))))) :=
    qb1_gsum_congr _ _ _ (fun k _ => qb1_gsum_congr _ _ _
      (fun l _ => bt3_gMul_assoc_l (A i k) (B k l) (C l j)))
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h5
    (bt3_gEq_trans h6 (bt3_gEq_trans (bt3_gEq_symm h4) (bt3_gEq_symm h3)))))

/-- The trace of a product does not depend on the order of the two factors. -/
theorem qb1_tr4_mMul_comm (A B : Mat4) : gEq (tr4 (mMul A B)) (tr4 (mMul B A)) := by
  rw [qb1_tr4_entry (mMul A B), qb1_tr4_entry (mMul B A)]
  have h1 : gEq (qb1_gsum ((List.finRange 4).map (fun i => (mMul A B) i i)))
      (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (B k i)))))) :=
    qb1_gsum_congr _ _ _ (fun i _ => by
      rw [qb1_mMul_entry A B i i]
      exact bt3_gEq_refl _)
  have h2 : gEq (qb1_gsum ((List.finRange 4).map (fun i =>
        qb1_gsum ((List.finRange 4).map (fun k => gMul (A i k) (B k i))))))
      (qb1_gsum ((List.finRange 4).map (fun k =>
        qb1_gsum ((List.finRange 4).map (fun i => gMul (A i k) (B k i)))))) :=
    qb1_gsum_swap (List.finRange 4) (fun i k => gMul (A i k) (B k i)) (List.finRange 4)
  have h3 : gEq (qb1_gsum ((List.finRange 4).map (fun k =>
        qb1_gsum ((List.finRange 4).map (fun i => gMul (A i k) (B k i))))))
      (qb1_gsum ((List.finRange 4).map (fun k =>
        qb1_gsum ((List.finRange 4).map (fun i => gMul (B k i) (A i k)))))) :=
    qb1_gsum_congr _ _ _ (fun k _ =>
      qb1_gsum_congr _ _ _ (fun i _ => bt3_gMul_comm_l (A i k) (B k i)))
  have h4 : gEq (qb1_gsum ((List.finRange 4).map (fun k =>
        qb1_gsum ((List.finRange 4).map (fun i => gMul (B k i) (A i k))))))
      (qb1_gsum ((List.finRange 4).map (fun k => (mMul B A) k k))) :=
    qb1_gsum_congr _ _ _ (fun k _ => by
      rw [qb1_mMul_entry B A k k]
      exact bt3_gEq_refl _)
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 h4))

/-- The trace is a congruence of matrix equality. -/
theorem qb1_tr4_congr {A B : Mat4} (h : mEq A B) : gEq (tr4 A) (tr4 B) := by
  rw [qb1_tr4_entry A, qb1_tr4_entry B]
  exact qb1_gsum_congr _ _ _ (fun i _ => h i i)

/-- The conjugate transpose of the identity is the identity. -/
theorem qb1_dagger_I4 : mEq (dagger I4) I4 := (mEqB_iff (dagger I4) I4).mp (by decide)

/-- The conjugate transpose of a product reverses the two factors. -/
theorem qb1_dagger_mMul (A B : Mat4) :
    mEq (dagger (mMul A B)) (mMul (dagger B) (dagger A)) := dagger_mMul A B

/-- A product of unitary matrices is unitary. -/
theorem qb1_isUnitary_mul {U V : Mat4} (hU : IsUnitary4 U) (hV : IsUnitary4 V) :
    IsUnitary4 (mMul U V) := by
  constructor
  · have e1 : mEq (mMul (dagger (mMul U V)) (mMul U V))
        (mMul (mMul (dagger V) (dagger U)) (mMul U V)) :=
      qb0_mMul_congr (qb1_dagger_mMul U V) (qb1_mEq_refl (mMul U V))
    have e2 : mEq (mMul (mMul (dagger V) (dagger U)) (mMul U V))
        (mMul (dagger V) (mMul (dagger U) (mMul U V))) :=
      qb1_mMul_assoc (dagger V) (dagger U) (mMul U V)
    have e3 : mEq (mMul (dagger U) (mMul U V)) (mMul (mMul (dagger U) U) V) :=
      qb1_mEq_symm (qb1_mMul_assoc (dagger U) U V)
    have e5 : mEq (mMul (dagger V) (mMul (dagger U) (mMul U V)))
        (mMul (dagger V) (mMul (mMul (dagger U) U) V)) :=
      qb0_mMul_congr (qb1_mEq_refl (dagger V)) e3
    have e6 : mEq (mMul (dagger V) (mMul (mMul (dagger U) U) V))
        (mMul (dagger V) (mMul I4 V)) :=
      qb0_mMul_congr (qb1_mEq_refl (dagger V))
        (qb0_mMul_congr hU.1 (qb1_mEq_refl V))
    have e7 : mEq (mMul (dagger V) (mMul I4 V)) (mMul (dagger V) V) :=
      qb0_mMul_congr (qb1_mEq_refl (dagger V)) (qb0_mMul_I4_l V)
    exact qb1_mEq_trans e1 (qb1_mEq_trans e2 (qb1_mEq_trans e5
      (qb1_mEq_trans e6 (qb1_mEq_trans e7 hV.1))))
  · have e1 : mEq (mMul (mMul U V) (dagger (mMul U V)))
        (mMul (mMul U V) (mMul (dagger V) (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl (mMul U V)) (qb1_dagger_mMul U V)
    have e2 : mEq (mMul (mMul U V) (mMul (dagger V) (dagger U)))
        (mMul U (mMul V (mMul (dagger V) (dagger U)))) :=
      qb1_mMul_assoc U V (mMul (dagger V) (dagger U))
    have e3 : mEq (mMul V (mMul (dagger V) (dagger U))) (mMul (mMul V (dagger V)) (dagger U)) :=
      qb1_mEq_symm (qb1_mMul_assoc V (dagger V) (dagger U))
    have e6 : mEq (mMul U (mMul V (mMul (dagger V) (dagger U))))
        (mMul U (mMul (mMul V (dagger V)) (dagger U))) :=
      qb0_mMul_congr (qb1_mEq_refl U) e3
    have e7 : mEq (mMul U (mMul (mMul V (dagger V)) (dagger U))) (mMul U (dagger U)) :=
      qb0_mMul_congr (qb1_mEq_refl U)
        (qb1_mEq_trans (qb0_mMul_congr hV.2 (qb1_mEq_refl (dagger U)))
          (qb0_mMul_I4_l (dagger U)))
    exact qb1_mEq_trans e1 (qb1_mEq_trans e2 (qb1_mEq_trans e6 (qb1_mEq_trans e7 hU.2)))

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem qb1_isUnitary_dagger {U : Mat4} (h : IsUnitary4 U) : IsUnitary4 (dagger U) := by
  constructor
  · have e1 : mEq (dagger (mMul U (dagger U))) (mMul (dagger (dagger U)) (dagger U)) :=
      qb1_dagger_mMul U (dagger U)
    have e2 : mEq (dagger (mMul U (dagger U))) (dagger I4) := qb0_dagger_congr h.2
    exact qb1_mEq_trans (qb1_mEq_trans (qb1_mEq_symm e1) e2) qb1_dagger_I4
  · have e1 : mEq (dagger (mMul (dagger U) U)) (mMul (dagger U) (dagger (dagger U))) :=
      qb1_dagger_mMul (dagger U) U
    have e2 : mEq (dagger (mMul (dagger U) U)) (dagger I4) := qb0_dagger_congr h.1
    exact qb1_mEq_trans (qb1_mEq_trans (qb1_mEq_symm e1) e2) qb1_dagger_I4

/-- The identity is unitary. -/
theorem qb1_isUnitary_I4 : IsUnitary4 I4 :=
  ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩

/-- The holonomy of a chain of unitary links is unitary. -/
theorem qb1_holonomy_unitary (g : Chain4) (h : ∀ U : Mat4, U ∈ g → IsUnitary4 U) :
    IsUnitary4 (holonomy4 g) := by
  induction g with
  | nil => exact qb1_isUnitary_I4
  | cons W rest hIH =>
    have hW : IsUnitary4 W := h W List.mem_cons_self
    have hrest : ∀ U : Mat4, U ∈ rest → IsUnitary4 U :=
      fun U hU => h U (List.mem_cons_of_mem W hU)
    exact qb1_isUnitary_mul hW (hIH hrest)

/-! ## T.QB.1.2 — holonomy, backtracking and the Wilson loop -/

theorem T_QB_1_2_holonomy : T_QB_1_2_holonomy_stmt := by
  unfold T_QB_1_2_holonomy_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qb1_mEq_refl I4
  · intro a b
    induction a with
    | nil => exact qb1_mEq_symm (qb0_mMul_I4_l (holonomy4 b))
    | cons U rest hIH =>
      have e1 : mEq (holonomy4 ((U :: rest) ++ b)) (mMul U (holonomy4 (rest ++ b))) :=
        qb1_mEq_refl _
      have e2 : mEq (mMul U (holonomy4 (rest ++ b)))
          (mMul U (mMul (holonomy4 rest) (holonomy4 b))) :=
        qb0_mMul_congr (qb1_mEq_refl U) hIH
      have e3 : mEq (mMul U (mMul (holonomy4 rest) (holonomy4 b)))
          (mMul (mMul U (holonomy4 rest)) (holonomy4 b)) :=
        qb1_mEq_symm (qb1_mMul_assoc U (holonomy4 rest) (holonomy4 b))
      exact qb1_mEq_trans e1 (qb1_mEq_trans e2 e3)
  · exact qb1_isUnitary_I4
  · intro U hU
    exact qb1_isUnitary_dagger hU
  · intro U V hU hV
    exact qb1_isUnitary_mul hU hV
  · intro g
    exact qb1_holonomy_unitary g

theorem T_QB_1_2_backtrack : T_QB_1_2_backtrack_stmt := by
  unfold T_QB_1_2_backtrack_stmt
  intro U hU
  have e1 : mEq (holonomy4 [U, dagger U]) (mMul U (mMul (dagger U) I4)) := qb1_mEq_refl _
  have e2 : mEq (mMul U (mMul (dagger U) I4)) (mMul U (dagger U)) :=
    qb0_mMul_congr (qb1_mEq_refl U) (qb0_mMul_I4_r (dagger U))
  exact qb1_mEq_trans e1 (qb1_mEq_trans e2 hU.2)

/-- The Wilson loop of a link conjugated by a unitary is the loop of the link. -/
theorem qb1_wilson_conj (V U : Mat4) (hV : IsUnitary4 V) :
    gEq (tr4 (mMul (mMul V U) (dagger V))) (tr4 U) := by
  have s2 : gEq (tr4 (mMul (mMul V U) (dagger V))) (tr4 (mMul V (mMul U (dagger V)))) :=
    qb1_tr4_congr (qb1_mMul_assoc V U (dagger V))
  have s3 : gEq (tr4 (mMul V (mMul U (dagger V)))) (tr4 (mMul (mMul U (dagger V)) V)) :=
    qb1_tr4_mMul_comm V (mMul U (dagger V))
  have s4 : gEq (tr4 (mMul (mMul U (dagger V)) V)) (tr4 (mMul U (mMul (dagger V) V))) :=
    qb1_tr4_congr (qb1_mMul_assoc U (dagger V) V)
  have s5 : gEq (tr4 (mMul U (mMul (dagger V) V))) (tr4 (mMul U I4)) :=
    qb1_tr4_congr (qb0_mMul_congr (qb1_mEq_refl U) hV.1)
  have s6 : gEq (tr4 (mMul U I4)) (tr4 U) := qb1_tr4_congr (qb0_mMul_I4_r U)
  exact bt3_gEq_trans s2 (bt3_gEq_trans s3 (bt3_gEq_trans s4 (bt3_gEq_trans s5 s6)))

theorem T_QB_1_2_gauge : T_QB_1_2_gauge_stmt := by
  unfold T_QB_1_2_gauge_stmt
  refine ⟨?_, ?_⟩
  · intro V U hV
    have hH : mEq (holonomy4 [gaugeStep V V U]) (mMul (mMul V U) (dagger V)) :=
      qb0_mMul_I4_r (mMul (mMul V U) (dagger V))
    have s1 : gEq (tr4 (holonomy4 [gaugeStep V V U])) (tr4 (mMul (mMul V U) (dagger V))) :=
      qb1_tr4_congr hH
    have s7 : gEq (tr4 (holonomy4 [U])) (tr4 U) := qb1_tr4_congr (qb0_mMul_I4_r U)
    exact bt3_gEq_trans s1 (bt3_gEq_trans (qb1_wilson_conj V U hV) (bt3_gEq_symm s7))
  · intro V0 V1 U1 U2 h0 h1
    have hH : mEq (holonomy4 [gaugeStep V0 V1 U1, gaugeStep V1 V0 U2])
        (mMul (mMul (mMul V0 U1) (dagger V1)) (mMul (mMul V1 U2) (dagger V0))) :=
      qb0_mMul_congr (qb1_mEq_refl (gaugeStep V0 V1 U1)) (qb0_mMul_I4_r (gaugeStep V1 V0 U2))
    have c1 : mEq (mMul (mMul (mMul V0 U1) (dagger V1)) (mMul (mMul V1 U2) (dagger V0)))
        (mMul (mMul V0 U1) (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0)))) :=
      qb1_mMul_assoc (mMul V0 U1) (dagger V1) (mMul (mMul V1 U2) (dagger V0))
    have c2 : mEq (mMul (mMul V0 U1) (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0))))
        (mMul V0 (mMul U1 (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0))))) :=
      qb1_mMul_assoc V0 U1 (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0)))
    have c3 : mEq (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0)))
        (mMul (dagger V1) (mMul V1 (mMul U2 (dagger V0)))) :=
      qb0_mMul_congr (qb1_mEq_refl (dagger V1)) (qb1_mMul_assoc V1 U2 (dagger V0))
    have c4 : mEq (mMul (dagger V1) (mMul V1 (mMul U2 (dagger V0))))
        (mMul (mMul (dagger V1) V1) (mMul U2 (dagger V0))) :=
      qb1_mEq_symm (qb1_mMul_assoc (dagger V1) V1 (mMul U2 (dagger V0)))
    have c5 : mEq (mMul (mMul (dagger V1) V1) (mMul U2 (dagger V0)))
        (mMul I4 (mMul U2 (dagger V0))) :=
      qb0_mMul_congr h1.1 (qb1_mEq_refl (mMul U2 (dagger V0)))
    have c6 : mEq (mMul I4 (mMul U2 (dagger V0))) (mMul U2 (dagger V0)) :=
      qb0_mMul_I4_l (mMul U2 (dagger V0))
    have c7 : mEq (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0)))
        (mMul U2 (dagger V0)) :=
      qb1_mEq_trans c3 (qb1_mEq_trans c4 (qb1_mEq_trans c5 c6))
    have c8 : mEq (mMul V0 (mMul U1 (mMul (dagger V1) (mMul (mMul V1 U2) (dagger V0)))))
        (mMul V0 (mMul U1 (mMul U2 (dagger V0)))) :=
      qb0_mMul_congr (qb1_mEq_refl V0) (qb0_mMul_congr (qb1_mEq_refl U1) c7)
    have c9a : mEq (mMul U1 (mMul U2 (dagger V0))) (mMul (mMul U1 U2) (dagger V0)) :=
      qb1_mEq_symm (qb1_mMul_assoc U1 U2 (dagger V0))
    have c9 : mEq (mMul V0 (mMul U1 (mMul U2 (dagger V0))))
        (mMul (mMul V0 (mMul U1 U2)) (dagger V0)) :=
      qb1_mEq_trans (qb0_mMul_congr (qb1_mEq_refl V0) c9a)
        (qb1_mEq_symm (qb1_mMul_assoc V0 (mMul U1 U2) (dagger V0)))
    have s1 : gEq (tr4 (holonomy4 [gaugeStep V0 V1 U1, gaugeStep V1 V0 U2]))
        (tr4 (mMul (mMul V0 (mMul U1 U2)) (dagger V0))) :=
      qb1_tr4_congr (qb1_mEq_trans hH (qb1_mEq_trans c1 (qb1_mEq_trans c2
        (qb1_mEq_trans c8 c9))))
    have s2 : gEq (tr4 (mMul (mMul V0 (mMul U1 U2)) (dagger V0))) (tr4 (mMul U1 U2)) :=
      qb1_wilson_conj V0 (mMul U1 U2) h0
    have s3 : gEq (tr4 (holonomy4 [U1, U2])) (tr4 (mMul U1 U2)) :=
      qb1_tr4_congr (qb0_mMul_congr (qb1_mEq_refl U1) (qb0_mMul_I4_r U2))
    exact bt3_gEq_trans s1 (bt3_gEq_trans s2 (bt3_gEq_symm s3))

theorem T_QB_1_2_plaquette : T_QB_1_2_plaquette_stmt := by
  unfold T_QB_1_2_plaquette_stmt
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩
  · exact ⟨(mEqB_iff _ _).mp (by decide), (mEqB_iff _ _).mp (by decide)⟩
  · intro h
    have hf : mEqB (plaquette (kronSq U_c) (P 0 1) (kronSq U_c) (P 0 1)) I4 = false := by decide
    rw [(mEqB_iff _ _).mpr h] at hf
    exact absurd hf (by decide)

end QB1

end Qubiticks
