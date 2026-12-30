import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.1b — PROOFS.

T.BT.1.3 (ordered field of the rational shares), T.BT.1.4 (rational shares
forced) and T.BT.1.5 (flow join laws), proved against the locked statements of
BT1b_Flows_Spec.lean.  Axiom ceiling for this tier: {propext, Quot.sound}.
The helper block for the rational carrier is imported by the BT2 prover, so its
names are stable and public.
-/

set_option linter.unusedSimpArgs false

namespace Qubiticks

-- ---------------------------------------------------------------------------
-- Helper block: the rational carrier RatV3 (D.BT.1.1).
--
-- Statements about the carrier are phrased with cross-multiplied integer
-- identities, because the denominator is a proof field of the structure and
-- rewriting inside the structure itself is blocked.  Positivity of the
-- denominator is what licenses cancellation.  Imported by the BT2 prover.
-- ---------------------------------------------------------------------------

theorem qDen_pos (a : RatV3) : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos

theorem qDen_ne_zero (a : RatV3) : (a.den : Int) ≠ 0 := Int.ne_of_gt (qDen_pos a)

theorem qEq_refl (a : RatV3) : qEq a a := rfl

theorem qEq_symm {a b : RatV3} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : RatV3} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  have key : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (qDen_ne_zero b) key

theorem qEq_zero_iff (a : RatV3) : qEq a qZero ↔ a.num = 0 := by
  constructor
  · intro h
    simpa [qEq, qZero] using h
  · intro h
    simp [qEq, qZero, h]

theorem qEq_of_num_eq_of_den_eq {a b : RatV3} (h1 : a.num = b.num) (h2 : a.den = b.den) :
    qEq a b := by
  simp only [qEq, h1, h2]

theorem qEq_congr_add_left {a a' : RatV3} (h : qEq a a') (b : RatV3) :
    qEq (qAdd a b) (qAdd a' b) := by
  have hA : a.num * (a'.den : Int) = a'.num * (a.den : Int) := h
  have h1 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b.den : Int))
      = a.num * (a'.den : Int) * ((b.den : Int) * (b.den : Int))
        + b.num * (a.den : Int) * ((a'.den : Int) * (b.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.mul_add, Int.add_mul]
  have h2 : (a'.num * (b.den : Int) + b.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
      = a'.num * (a.den : Int) * ((b.den : Int) * (b.den : Int))
        + b.num * (a.den : Int) * ((a'.den : Int) * (b.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.mul_add, Int.add_mul]
  have h3 : a.num * (a'.den : Int) * ((b.den : Int) * (b.den : Int))
      = a'.num * (a.den : Int) * ((b.den : Int) * (b.den : Int)) := by rw [hA]
  have hfin : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b.den : Int))
      = (a'.num * (b.den : Int) + b.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [h1, h2, h3]
  simpa only [qEq, qAdd, Int.natCast_mul] using hfin

theorem qEq_congr_add_right (c : RatV3) {b b' : RatV3} (h : qEq b b') :
    qEq (qAdd c b) (qAdd c b') := by
  have hB : b.num * (b'.den : Int) = b'.num * (b.den : Int) := h
  have h1 : (c.num * (b.den : Int) + b.num * (c.den : Int)) * ((c.den : Int) * (b'.den : Int))
      = c.num * (b'.den : Int) * ((c.den : Int) * (b.den : Int))
        + b.num * (c.den : Int) * ((c.den : Int) * (b'.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.mul_add, Int.add_mul]
  have h2 : (c.num * (b'.den : Int) + b'.num * (c.den : Int)) * ((c.den : Int) * (b.den : Int))
      = c.num * (b'.den : Int) * ((c.den : Int) * (b.den : Int))
        + b'.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.mul_add, Int.add_mul]
  have h3 : b.num * (c.den : Int) * ((c.den : Int) * (b'.den : Int))
      = b'.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) := by
    have hm := congrArg (fun t : Int => t * ((c.den : Int) * (c.den : Int))) hB
    simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hm
  have hfin : (c.num * (b.den : Int) + b.num * (c.den : Int)) * ((c.den : Int) * (b'.den : Int))
      = (c.num * (b'.den : Int) + b'.num * (c.den : Int)) * ((c.den : Int) * (b.den : Int)) := by
    rw [h1, h2, h3]
  simpa only [qEq, qAdd, Int.natCast_mul] using hfin

theorem qEq_congr_add {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  have s1 : qEq (qAdd a b) (qAdd a' b) := qEq_congr_add_left h1 b
  have s2 : qEq (qAdd a' b) (qAdd a' b') := qEq_congr_add_right a' h2
  exact qEq_trans s1 s2

theorem qEq_congr_mul {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  have e1 : (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e2 : (a.num * (a'.den : Int)) * (b.num * (b'.den : Int))
      = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [h1, h2]
  have e3 : (a'.num * (a.den : Int)) * (b'.num * (b.den : Int))
      = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e4 : (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := e1.trans (e2.trans e3)
  simpa only [qEq, qMul, Int.natCast_mul] using e4

theorem qEq_congr_neg {a a' : RatV3} (h : qEq a a') : qEq (qNeg a) (qNeg a') := by
  have hA : a.num * (a'.den : Int) = a'.num * (a.den : Int) := h
  have e1 : (-a.num) * (a'.den : Int) = -(a.num * (a'.den : Int)) := Int.neg_mul _ _
  have e2 : -(a.num * (a'.den : Int)) = -(a'.num * (a.den : Int)) := by rw [hA]
  have e3 : -(a'.num * (a.den : Int)) = (-a'.num) * (a.den : Int) := (Int.neg_mul _ _).symm
  exact e1.trans (e2.trans e3)

theorem qEq_congr_sub {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  have s1 : qEq (qSub a b) (qSub a' b) := qEq_congr_add h1 (qEq_congr_neg (qEq_refl b))
  have s2 : qEq (qSub a' b) (qSub a' b') :=
    qEq_congr_add (qEq_refl a') (qEq_congr_neg h2)
  exact qEq_trans s1 s2

theorem qLe_qZero_iff (a : RatV3) : qLe qZero a ↔ 0 ≤ a.num := by
  simp [qLe, qZero]

theorem qLt_qZero_iff (a : RatV3) : qLt qZero a ↔ 0 < a.num := by
  simp [qLt, qZero]

theorem qEq_zero_of_qLe_of_not_qLt {a : RatV3} (hle : qLe qZero a) (hlt : ¬ qLt qZero a) :
    qEq a qZero := by
  rw [qEq_zero_iff]
  have h1 : 0 ≤ a.num := (qLe_qZero_iff a).mp hle
  have h2 : ¬ 0 < a.num := fun h => hlt ((qLt_qZero_iff a).mpr h)
  omega

theorem qLt_congr_left {x p q : RatV3} (h : qEq p q) (hx : qLt x p) : qLt x q := by
  show x.num * (q.den : Int) < q.num * (x.den : Int)
  have hp : (0 : Int) < (p.den : Int) := qDen_pos p
  have hq : (0 : Int) < (q.den : Int) := qDen_pos q
  have hmul : x.num * (p.den : Int) * (q.den : Int) < p.num * (x.den : Int) * (q.den : Int) :=
    Int.mul_lt_mul_of_pos_right hx hq
  have key : (x.num * (q.den : Int)) * (p.den : Int) < (q.num * (x.den : Int)) * (p.den : Int) := by
    calc (x.num * (q.den : Int)) * (p.den : Int)
        = x.num * (p.den : Int) * (q.den : Int) := by rw [Int.mul_right_comm]
      _ < p.num * (x.den : Int) * (q.den : Int) := hmul
      _ = (p.num * (q.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (q.num * (p.den : Int)) * (x.den : Int) := by rw [h]
      _ = (q.num * (x.den : Int)) * (p.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right key (Int.le_of_lt hp)

theorem qLt_congr_right {p q y : RatV3} (h : qEq p q) (hx : qLt p y) : qLt q y := by
  show q.num * (y.den : Int) < y.num * (q.den : Int)
  have hp : (0 : Int) < (p.den : Int) := qDen_pos p
  have hq : (0 : Int) < (q.den : Int) := qDen_pos q
  have hmul : p.num * (y.den : Int) * (q.den : Int) < y.num * (p.den : Int) * (q.den : Int) :=
    Int.mul_lt_mul_of_pos_right hx hq
  have key : (q.num * (y.den : Int)) * (p.den : Int) < (y.num * (q.den : Int)) * (p.den : Int) := by
    calc (q.num * (y.den : Int)) * (p.den : Int)
        = (p.num * (q.den : Int)) * (y.den : Int) := by
          rw [Int.mul_right_comm, h, Int.mul_right_comm]
      _ = p.num * (y.den : Int) * (q.den : Int) := by rw [Int.mul_right_comm]
      _ < y.num * (p.den : Int) * (q.den : Int) := hmul
      _ = (y.num * (q.den : Int)) * (p.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right key (Int.le_of_lt hp)

theorem qLe_congr_left {x p q : RatV3} (h : qEq p q) (hx : qLe x p) : qLe x q := by
  show x.num * (q.den : Int) ≤ q.num * (x.den : Int)
  have hp : (0 : Int) < (p.den : Int) := qDen_pos p
  have hq : (0 : Int) < (q.den : Int) := qDen_pos q
  have hmul : x.num * (p.den : Int) * (q.den : Int) ≤ p.num * (x.den : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hq)
  have key : (x.num * (q.den : Int)) * (p.den : Int) ≤ (q.num * (x.den : Int)) * (p.den : Int) := by
    calc (x.num * (q.den : Int)) * (p.den : Int)
        = x.num * (p.den : Int) * (q.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ p.num * (x.den : Int) * (q.den : Int) := hmul
      _ = (p.num * (q.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (q.num * (p.den : Int)) * (x.den : Int) := by rw [h]
      _ = (q.num * (x.den : Int)) * (p.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right key hp

theorem qLe_congr_right {p q y : RatV3} (h : qEq p q) (hx : qLe p y) : qLe q y := by
  show q.num * (y.den : Int) ≤ y.num * (q.den : Int)
  have hp : (0 : Int) < (p.den : Int) := qDen_pos p
  have hq : (0 : Int) < (q.den : Int) := qDen_pos q
  have hmul : p.num * (y.den : Int) * (q.den : Int) ≤ y.num * (p.den : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hq)
  have key : (q.num * (y.den : Int)) * (p.den : Int) ≤ (y.num * (q.den : Int)) * (p.den : Int) := by
    calc (q.num * (y.den : Int)) * (p.den : Int)
        = (p.num * (q.den : Int)) * (y.den : Int) := by
          rw [Int.mul_right_comm, h, Int.mul_right_comm]
      _ = p.num * (y.den : Int) * (q.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ y.num * (p.den : Int) * (q.den : Int) := hmul
      _ = (y.num * (q.den : Int)) * (p.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right key hp

theorem qLt_irrefl (a : RatV3) : ¬ qLt a a := by
  show ¬ a.num * (a.den : Int) < a.num * (a.den : Int)
  exact Int.lt_irrefl _

theorem qLt_congr {x y p q : RatV3} (h1 : qEq x p) (h2 : qEq y q) : qLt x y ↔ qLt p q := by
  constructor
  · intro hxy
    have s1 : qLt p y := qLt_congr_right h1 hxy
    exact qLt_congr_left h2 s1
  · intro hpq
    have s1 : qLt x q := qLt_congr_right (qEq_symm h1) hpq
    exact qLt_congr_left (qEq_symm h2) s1

theorem qLe_congr {x y p q : RatV3} (h1 : qEq x p) (h2 : qEq y q) : qLe x y ↔ qLe p q := by
  constructor
  · intro hxy
    have s1 : qLe p y := qLe_congr_right h1 hxy
    exact qLe_congr_left h2 s1
  · intro hpq
    have s1 : qLe x q := qLe_congr_right (qEq_symm h1) hpq
    exact qLe_congr_left (qEq_symm h2) s1

theorem qLt_qZero_qSub {a b : RatV3} (h : qLt a b) : qLt qZero (qSub b a) := by
  simp only [qLt, qZero, qSub, qAdd, qNeg, Int.zero_mul, Int.mul_one, Int.neg_mul] at h ⊢
  omega

theorem qLt_of_qLt_qZero_qSub {a b : RatV3} (h : qLt qZero (qSub b a)) : qLt a b := by
  simp only [qLt, qZero, qSub, qAdd, qNeg, Int.zero_mul, Int.mul_one, Int.neg_mul] at h ⊢
  omega

theorem qLe_of_qLe_qZero_qSub {a b : RatV3} (h : qLe qZero (qSub b a)) : qLe a b := by
  simp only [qLe, qZero, qSub, qAdd, qNeg, Int.zero_mul, Int.mul_one, Int.neg_mul] at h ⊢
  omega

theorem qSub_self (a : RatV3) : qEq (qSub a a) qZero := by
  have hnum : a.num * (a.den : Int) + -a.num * (a.den : Int) = 0 := by
    rw [Int.neg_mul, Int.add_right_neg]
  have hfin : (a.num * (a.den : Int) + -a.num * (a.den : Int)) * (1 : Int)
      = 0 * ((a.den : Int) * (a.den : Int)) := by
    rw [hnum]
    simp
  simpa only [qEq, qSub, qAdd, qNeg, qZero, Int.natCast_mul, Int.natCast_one] using hfin

theorem qNeg_add (a b : RatV3) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) := by
  have hnum : -(a.num * (b.den : Int) + b.num * (a.den : Int))
      = -a.num * (b.den : Int) + -b.num * (a.den : Int) := by
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
  have hfin : -(a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int))
      = (-a.num * (b.den : Int) + -b.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [hnum]
  simpa only [qEq, qNeg, qAdd, Int.natCast_mul] using hfin

theorem qNeg_neg (a : RatV3) : qEq (qNeg (qNeg a)) a := by
  have hnum : -(-a.num) = a.num := Int.neg_neg _
  simpa only [qEq, qNeg] using congrArg (fun t : Int => t * (a.den : Int)) hnum

theorem qMul_zero (a : RatV3) : qEq (qMul a qZero) qZero := by
  have hfin : a.num * 0 * (1 : Int) = 0 * ((a.den : Int) * 1) := by simp
  simpa only [qEq, qMul, qZero, Int.natCast_mul, Int.natCast_one] using hfin

theorem qZero_add (a : RatV3) : qEq (qAdd qZero a) a := by
  have hnum : 0 * (a.den : Int) + a.num * 1 = a.num := by simp
  have hfin : (0 * (a.den : Int) + a.num * 1) * (a.den : Int) = a.num * (1 * (a.den : Int)) := by
    rw [hnum]
    simp
  simpa only [qEq, qAdd, qZero, Int.natCast_mul, Int.natCast_one] using hfin

theorem qAdd_nonneg {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qAdd a b) := by
  rw [qLe_qZero_iff] at ha hb ⊢
  simp only [qAdd]
  exact Int.add_nonneg (Int.mul_nonneg ha (Int.le_of_lt (qDen_pos b)))
    (Int.mul_nonneg hb (Int.le_of_lt (qDen_pos a)))

-- ---------------------------------------------------------------------------
-- T.BT.1.3 — the ordered field of the rational shares
-- ---------------------------------------------------------------------------

theorem T_BT_1_3_add_comm (a b : RatV3) : T_BT_1_3_add_comm_stmt a b := by
  have hnum : (qAdd a b).num = (qAdd b a).num := by
    simp only [qAdd]
    exact Int.add_comm _ _
  have hden : (qAdd a b).den = (qAdd b a).den := by
    simp only [qAdd]
    exact Nat.mul_comm _ _
  have hcross : (qAdd a b).num * ((qAdd b a).den : Int) = (qAdd b a).num * ((qAdd a b).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_add_comm_stmt, qEq] using hcross

theorem T_BT_1_3_add_assoc (a b c : RatV3) : T_BT_1_3_add_assoc_stmt a b c := by
  have hnum : (qAdd (qAdd a b) c).num = (qAdd a (qAdd b c)).num := by
    simp only [qAdd]
    simp [Int.mul_comm, Int.mul_left_comm, Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul]
    ac_rfl
  have hden : (qAdd (qAdd a b) c).den = (qAdd a (qAdd b c)).den := by
    simp only [qAdd]
    exact Nat.mul_assoc _ _ _
  have hcross : (qAdd (qAdd a b) c).num * ((qAdd a (qAdd b c)).den : Int)
      = (qAdd a (qAdd b c)).num * ((qAdd (qAdd a b) c).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_add_assoc_stmt, qEq] using hcross

theorem T_BT_1_3_add_zero (a : RatV3) : T_BT_1_3_add_zero_stmt a := by
  have hnum : (qAdd a qZero).num = a.num := by simp [qAdd, qZero]
  have hden : (qAdd a qZero).den = a.den := by simp [qAdd, qZero]
  have hcross : (qAdd a qZero).num * (a.den : Int) = a.num * ((qAdd a qZero).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_add_zero_stmt, qEq] using hcross

theorem T_BT_1_3_add_neg (a : RatV3) : T_BT_1_3_add_neg_stmt a := by
  have hnum : (qAdd a (qNeg a)).num = 0 := by
    simp only [qAdd, qNeg, Int.neg_mul, Int.add_right_neg]
  have hcross : (qAdd a (qNeg a)).num * ((qZero.den : Nat) : Int)
      = qZero.num * ((qAdd a (qNeg a)).den : Int) := by
    rw [hnum]
    simp [qZero]
  simpa only [T_BT_1_3_add_neg_stmt, qEq] using hcross

theorem T_BT_1_3_mul_comm (a b : RatV3) : T_BT_1_3_mul_comm_stmt a b := by
  have hnum : (qMul a b).num = (qMul b a).num := by
    simp only [qMul]
    exact Int.mul_comm _ _
  have hden : (qMul a b).den = (qMul b a).den := by
    simp only [qMul]
    exact Nat.mul_comm _ _
  have hcross : (qMul a b).num * ((qMul b a).den : Int) = (qMul b a).num * ((qMul a b).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_mul_comm_stmt, qEq] using hcross

theorem T_BT_1_3_mul_assoc (a b c : RatV3) : T_BT_1_3_mul_assoc_stmt a b c := by
  have hnum : (qMul (qMul a b) c).num = (qMul a (qMul b c)).num := by
    simp only [qMul]
    exact Int.mul_assoc _ _ _
  have hden : (qMul (qMul a b) c).den = (qMul a (qMul b c)).den := by
    simp only [qMul]
    exact Nat.mul_assoc _ _ _
  have hcross : (qMul (qMul a b) c).num * ((qMul a (qMul b c)).den : Int)
      = (qMul a (qMul b c)).num * ((qMul (qMul a b) c).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_mul_assoc_stmt, qEq] using hcross

theorem T_BT_1_3_mul_one (a : RatV3) : T_BT_1_3_mul_one_stmt a := by
  have hnum : (qMul a qOne).num = a.num := by simp [qMul, qOne]
  have hden : (qMul a qOne).den = a.den := by simp [qMul, qOne]
  have hcross : (qMul a qOne).num * (a.den : Int) = a.num * ((qMul a qOne).den : Int) := by
    rw [hnum, hden]
  simpa only [T_BT_1_3_mul_one_stmt, qEq] using hcross

theorem T_BT_1_3_distrib (a b c : RatV3) : T_BT_1_3_distrib_stmt a b c := by
  have hnuml : (qMul a (qAdd b c)).num = a.num * (qAdd b c).num := rfl
  have hnumr : (qAdd (qMul a b) (qMul a c)).num
      = (qMul a b).num * ((qMul a c).den : Int) + (qMul a c).num * ((qMul a b).den : Int) := rfl
  have hdenl : (qMul a (qAdd b c)).den = a.den * (qAdd b c).den := rfl
  have hdenr : (qAdd (qMul a b) (qMul a c)).den = (qMul a b).den * (qMul a c).den := rfl
  have hcross : (qMul a (qAdd b c)).num * (((qAdd (qMul a b) (qMul a c)).den : Nat) : Int)
      = (qAdd (qMul a b) (qMul a c)).num * (((qMul a (qAdd b c)).den : Nat) : Int) := by
    rw [hnuml, hnumr, hdenl, hdenr]
    simp only [qMul, qAdd]
    simp [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]
  simpa only [T_BT_1_3_distrib_stmt, qEq] using hcross

theorem T_BT_1_3_mul_inv (a : RatV3) (h : a.num ≠ 0) : T_BT_1_3_mul_inv_stmt a h := by
  have hnum : (qMul a (qInv a h)).num
      = a.num * (if 0 < a.num then (a.den : Int) else -(a.den : Int)) := rfl
  have hden : (qMul a (qInv a h)).den = a.den * a.num.natAbs := rfl
  have hkey : (qMul a (qInv a h)).num * ((qOne.den : Nat) : Int)
      = qOne.num * (((qMul a (qInv a h)).den : Nat) : Int) := by
    simp only [hnum, hden, qOne, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    by_cases hp : 0 < a.num
    · simp only [hp, ↓reduceIte]
      rw [Int.natAbs_of_nonneg (Int.le_of_lt hp)]
      simp [Int.mul_comm]
    · simp only [hp, ↓reduceIte]
      have hd : (qInv a h).den = a.num.natAbs := rfl
      have hna : ((qInv a h).den : Int) = -a.num := by
        rw [hd, ← Int.natAbs_neg a.num]
        exact Int.natAbs_of_nonneg (by omega)
      rw [← hd, hna]
      simp [Int.natCast_mul, Int.mul_comm, Int.mul_neg, Int.neg_mul]
  simpa only [T_BT_1_3_mul_inv_stmt, qEq] using hkey

theorem T_BT_1_3_zero_ne_one : T_BT_1_3_zero_ne_one_stmt := by
  have hred : qEq qZero qOne ↔ (qZero.num * (qOne.den : Int) = qOne.num * (qZero.den : Int)) :=
    Iff.rfl
  have hnot : ¬ (qZero.num * (qOne.den : Int) = qOne.num * (qZero.den : Int)) := by decide
  exact fun hc => hnot (hred.mp hc)

theorem T_BT_1_3_add_lt (a b c : RatV3) : T_BT_1_3_add_lt_stmt a b c := by
  intro h
  have hleft : (qAdd a c).num * ((qAdd b c).den : Int)
      = a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int))
        + c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    simp only [qAdd]
    simp [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]
  have hright : (qAdd b c).num * ((qAdd a c).den : Int)
      = b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int))
        + c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    simp only [qAdd]
    simp [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]
  have hcross : (qAdd a c).num * ((qAdd b c).den : Int) < (qAdd b c).num * ((qAdd a c).den : Int) := by
    rw [hleft, hright]
    exact Int.add_lt_add_right
      (Int.mul_lt_mul_of_pos_right h (Int.mul_pos (qDen_pos c) (qDen_pos c))) _
  simpa only [qLt] using hcross

theorem T_BT_1_3_mul_nonneg (a b : RatV3) : T_BT_1_3_mul_nonneg_stmt a b := by
  intro h1 h2
  have hprod : (qMul a b).num = a.num * b.num := rfl
  have hnn : 0 ≤ (qMul a b).num := by
    rw [hprod]
    exact Int.mul_nonneg ((qLe_qZero_iff a).mp h1) ((qLe_qZero_iff b).mp h2)
  have hcross : qZero.num * (((qMul a b).den : Nat) : Int)
      ≤ (qMul a b).num * ((qZero.den : Nat) : Int) := by
    simpa [qZero] using hnn
  simpa only [qLe] using hcross

theorem T_BT_1_3_lt_trans (a b c : RatV3) : T_BT_1_3_lt_trans_stmt a b c := by
  intro h1 h2
  have hba : 0 < (qSub b a).num := (qLt_qZero_iff (qSub b a)).mp (qLt_qZero_qSub h1)
  have hcb : 0 < (qSub c b).num := (qLt_qZero_iff (qSub c b)).mp (qLt_qZero_qSub h2)
  have hsum : 0 < (qAdd (qSub b a) (qSub c b)).num := by
    simp only [qAdd]
    exact Int.add_pos (Int.mul_pos hba (qDen_pos (qSub c b)))
      (Int.mul_pos hcb (qDen_pos (qSub b a)))
  have htel : qEq (qAdd (qSub b a) (qSub c b)) (qSub c a) := by
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg]
    omega
  have hgoal : qLt a c := qLt_of_qLt_qZero_qSub
    (qLt_congr_left htel ((qLt_qZero_iff (qAdd (qSub b a) (qSub c b))).mpr hsum))
  simpa only [qLt] using hgoal

theorem T_BT_1_3_le_of_lt (a b : RatV3) : T_BT_1_3_le_of_lt_stmt a b := by
  intro h
  have hba : 0 < (qSub b a).num := (qLt_qZero_iff (qSub b a)).mp (qLt_qZero_qSub h)
  have hle : qLe qZero (qSub b a) := (qLe_qZero_iff (qSub b a)).mpr (Int.le_of_lt hba)
  have hgoal : qLe a b := qLe_of_qLe_qZero_qSub hle
  simpa only [qLe] using hgoal
-- ---------------------------------------------------------------------------
-- Carrier laws: the stable helper names imported by the BT2 prover.  The
-- ordered-field laws are the contents of T.BT.1.3 and are aliased here; the
-- remaining shuffles are derived from them (associativity, commutativity,
-- inverse and zero laws), never from a fresh cross-multiplication.
-- ---------------------------------------------------------------------------

theorem qAdd_comm (a b : RatV3) : qEq (qAdd a b) (qAdd b a) := T_BT_1_3_add_comm a b

theorem qAdd_assoc (a b c : RatV3) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) :=
  T_BT_1_3_add_assoc a b c

theorem qAdd_zero (a : RatV3) : qEq (qAdd a qZero) a := T_BT_1_3_add_zero a

theorem qAdd_neg (a : RatV3) : qEq (qAdd a (qNeg a)) qZero := T_BT_1_3_add_neg a

theorem qMul_comm (a b : RatV3) : qEq (qMul a b) (qMul b a) := T_BT_1_3_mul_comm a b

theorem qMul_assoc (a b c : RatV3) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) :=
  T_BT_1_3_mul_assoc a b c

theorem qMul_one (a : RatV3) : qEq (qMul a qOne) a := T_BT_1_3_mul_one a

theorem qMul_distrib (a b c : RatV3) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) :=
  T_BT_1_3_distrib a b c

theorem qMul_inv (a : RatV3) (h : a.num ≠ 0) : qEq (qMul a (qInv a h)) qOne :=
  T_BT_1_3_mul_inv a h

theorem zero_ne_one : ¬ qEq qZero qOne := T_BT_1_3_zero_ne_one

theorem qAdd_qLt (a b c : RatV3) : qLt a b → qLt (qAdd a c) (qAdd b c) :=
  T_BT_1_3_add_lt a b c

theorem qMul_nonneg (a b : RatV3) : qLe qZero a → qLe qZero b → qLe qZero (qMul a b) :=
  T_BT_1_3_mul_nonneg a b

theorem qLt_trans (a b c : RatV3) : qLt a b → qLt b c → qLt a c :=
  T_BT_1_3_lt_trans a b c

theorem qLe_of_qLt (a b : RatV3) : qLt a b → qLe a b := T_BT_1_3_le_of_lt a b

theorem qAdd_qLe (a b c : RatV3) : qLe a b → qLe (qAdd a c) (qAdd b c) := by
  intro h
  have hleft : (qAdd a c).num * ((qAdd b c).den : Int)
      = a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int))
        + c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    simp only [qAdd]
    simp [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]
  have hright : (qAdd b c).num * ((qAdd a c).den : Int)
      = b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int))
        + c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    simp only [qAdd]
    simp [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]
  have hcross : (qAdd a c).num * ((qAdd b c).den : Int) ≤ (qAdd b c).num * ((qAdd a c).den : Int) := by
    rw [hleft, hright]
    exact Int.add_le_add_right
      (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos (qDen_pos c) (qDen_pos c)))) _
  simpa only [qLe] using hcross

theorem qLe_trans (a b c : RatV3) : qLe a b → qLe b c → qLe a c := by
  intro h1 h2
  show a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have e1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (qDen_pos c))
  have e2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (qDen_pos a))
  have e3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have key : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := e1
      _ = b.num * (c.den : Int) * (a.den : Int) := e3
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := e2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right key (qDen_pos b)

theorem qLe_refl (a : RatV3) : qLe a a := by
  show a.num * (a.den : Int) ≤ a.num * (a.den : Int)
  exact Int.le_refl _

theorem qLt_of_qLe_of_qLt (a b c : RatV3) : qLe a b → qLt b c → qLt a c := by
  intro h1 h2
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  have e1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (qDen_pos c))
  have e2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (qDen_pos a)
  have e3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have key : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := e1
      _ = b.num * (c.den : Int) * (a.den : Int) := e3
      _ < c.num * (b.den : Int) * (a.den : Int) := e2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right key (Int.le_of_lt (qDen_pos b))

theorem qLt_of_qLt_of_qLe (a b c : RatV3) : qLt a b → qLe b c → qLt a c := by
  intro h1 h2
  show a.num * (c.den : Int) < c.num * (a.den : Int)
  have e1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (qDen_pos c)
  have e2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (qDen_pos a))
  have e3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have key : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ < b.num * (a.den : Int) * (c.den : Int) := e1
      _ = b.num * (c.den : Int) * (a.den : Int) := e3
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := e2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right key (Int.le_of_lt (qDen_pos b))

theorem qAdd_four (a b c d : RatV3) :
    qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
  have s1 : qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd a (qAdd b (qAdd c d))) :=
    qAdd_assoc a b (qAdd c d)
  have s2 : qEq (qAdd a (qAdd b (qAdd c d))) (qAdd a (qAdd (qAdd b c) d)) :=
    qEq_congr_add (qEq_refl a) (qEq_symm (qAdd_assoc b c d))
  have s3 : qEq (qAdd a (qAdd (qAdd b c) d)) (qAdd a (qAdd (qAdd c b) d)) :=
    qEq_congr_add (qEq_refl a) (qEq_congr_add_left (qAdd_comm b c) d)
  have s4 : qEq (qAdd a (qAdd (qAdd c b) d)) (qAdd a (qAdd c (qAdd b d))) :=
    qEq_congr_add (qEq_refl a) (qAdd_assoc c b d)
  have s5 : qEq (qAdd a (qAdd c (qAdd b d))) (qAdd (qAdd a c) (qAdd b d)) :=
    qEq_symm (qAdd_assoc a c (qAdd b d))
  exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 s5)))

theorem qSub_add (a b c d : RatV3) :
    qEq (qSub (qAdd a b) (qAdd c d)) (qAdd (qSub a c) (qSub b d)) := by
  have s1 : qEq (qSub (qAdd a b) (qAdd c d)) (qAdd (qAdd a b) (qAdd (qNeg c) (qNeg d))) :=
    qEq_congr_add (qEq_refl (qAdd a b)) (qNeg_add c d)
  have s2 : qEq (qAdd (qAdd a b) (qAdd (qNeg c) (qNeg d)))
      (qAdd (qAdd a (qNeg c)) (qAdd b (qNeg d))) :=
    qAdd_four a b (qNeg c) (qNeg d)
  have s3 : qEq (qAdd (qAdd a (qNeg c)) (qAdd b (qNeg d))) (qAdd (qSub a c) (qSub b d)) :=
    qEq_refl _
  exact qEq_trans s1 (qEq_trans s2 s3)

theorem qAdd_sub_cancel (a b : RatV3) : qEq (qAdd (qSub a b) b) a := by
  have s1 : qEq (qAdd (qSub a b) b) (qAdd a (qAdd (qNeg b) b)) := qAdd_assoc a (qNeg b) b
  have s2 : qEq (qAdd a (qAdd (qNeg b) b)) (qAdd a (qAdd b (qNeg b))) :=
    qEq_congr_add (qEq_refl a) (qAdd_comm (qNeg b) b)
  have s3 : qEq (qAdd a (qAdd b (qNeg b))) (qAdd a qZero) :=
    qEq_congr_add (qEq_refl a) (qAdd_neg b)
  have s4 : qEq (qAdd a qZero) a := qAdd_zero a
  exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))

theorem qLt_qZero_of_qLt_of_qEq {a b : RatV3} (ha : qLt qZero a) (hb : qEq b qZero) :
    qLt qZero (qAdd a b) := by
  have hzero : qLt qZero (qAdd a qZero) := qLt_congr_left (qEq_symm (qAdd_zero a)) ha
  exact qLt_congr_left (qEq_symm (qEq_congr_add_right a hb)) hzero

theorem qNeg_qEq_zero_of_qEq {a : RatV3} (h : qEq a qZero) : qEq (qNeg a) qZero := by
  have h1 : qEq (qNeg a) (qNeg qZero) := qEq_congr_neg h
  exact qEq_trans h1 (qSub_self qZero)

theorem qAdd_zero_of_qEq {a b : RatV3} (h : qEq b qZero) : qEq (qAdd a b) a := by
  have h1 : qEq (qAdd a b) (qAdd a qZero) := qEq_congr_add_right a h
  exact qEq_trans h1 (qAdd_zero a)



-- ---------------------------------------------------------------------------
-- T.BT.1.4 — the six-event diamond and the three-step direct path
-- ---------------------------------------------------------------------------

theorem fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have h : x ∈ List.finRange 6 := List.mem_finRange x
  simpa [List.finRange] using h

theorem natOut_six (w : Fin 6 → Fin 6 → Nat) (x : Fin 6) :
    natOut w x = w x 0 + (w x 1 + (w x 2 + (w x 3 + (w x 4 + w x 5)))) := by
  simp [natOut, List.finRange]

theorem natIn_six (w : Fin 6 → Fin 6 → Nat) (x : Fin 6) :
    natIn w x = w 0 x + (w 1 x + (w 2 x + (w 3 x + (w 4 x + w 5 x)))) := by
  simp [natIn, List.finRange]

theorem outFlow_six (w : Fin 6 → Fin 6 → RatV3) (x : Fin 6) :
    outFlow w x = qAdd (w x 0) (qAdd (w x 1) (qAdd (w x 2) (qAdd (w x 3) (qAdd (w x 4) (qAdd (w x 5) qZero))))) := by
  simp [outFlow, List.finRange]

theorem inFlow_six (w : Fin 6 → Fin 6 → RatV3) (x : Fin 6) :
    inFlow w x = qAdd (w 0 x) (qAdd (w 1 x) (qAdd (w 2 x) (qAdd (w 3 x) (qAdd (w 4 x) (qAdd (w 5 x) qZero))))) := by
  simp [inFlow, List.finRange]

theorem not_top_of_bot (x y : Fin 6) (hb : botChain x y) : ¬ topChain x y := by
  rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [topChain, botChain]

theorem diamondW_top (p : RatV3) (x y : Fin 6) (h : topChain x y) : diamondW p x y = p := by
  simp only [diamondW, h, ↓reduceIte]

theorem diamondW_bot (p : RatV3) (x y : Fin 6) (h : botChain x y) :
    diamondW p x y = qSub qOne p := by
  simp only [diamondW, not_top_of_bot x y h, h, ↓reduceIte]

theorem diamondW_boundary (p : RatV3) (x : Fin 6) :
    qEq (boundary (diamondW p) x) (boundary pathW x) := by
  rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [boundary, balance, qSub, qAdd, qNeg, diamondW, pathW, topChain, botChain, outFlow_six, inFlow_six,
      qEq, qZero, qOne, Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
      Int.add_comm, Int.add_left_comm, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add] <;>
     omega)

theorem T_BT_1_4_noNat : T_BT_1_4_noNat_stmt := by
  rintro ⟨w, hsupp, hpos, h0, -⟩
  have hz0 : ∀ y : Fin 6, ¬ chainEdge 0 y → w 0 y = 0 := by
    intro y hy
    by_cases hw : w 0 y = 0
    · exact hw
    · exact absurd (hsupp 0 y hw) hy
  have hz0' : ∀ y : Fin 6, ¬ chainEdge y 0 → w y 0 = 0 := by
    intro y hy
    by_cases hw : w y 0 = 0
    · exact hw
    · exact absurd (hsupp y 0 hw) hy
  have hp1 : chainEdge 0 1 ∧ 0 < w 0 1 := ⟨by decide, hpos 0 1 (by decide)⟩
  have hp2 : chainEdge 0 2 ∧ 0 < w 0 2 := ⟨by decide, hpos 0 2 (by decide)⟩
  have hout : 2 ≤ natOut w 0 := by
    rw [natOut_six w 0, hz0 0 (by decide), hz0 3 (by decide), hz0 4 (by decide), hz0 5 (by decide)]
    simp only [Nat.add_zero]
    omega
  have hin : natIn w 0 = 0 := by
    rw [natIn_six w 0, hz0' 0 (by decide), hz0' 1 (by decide), hz0' 2 (by decide),
      hz0' 3 (by decide), hz0' 4 (by decide), hz0' 5 (by decide)]
  have hne : natBalance w 0 ≠ 1 := by
    intro hb
    simp only [natBalance] at hb
    rw [hin] at hb
    omega
  exact hne h0

theorem T_BT_1_4_split (p : RatV3) : T_BT_1_4_split_stmt p := by
  intro hp hlt
  have htop : (diamondW p 0 1).num = p.num ∧ (diamondW p 1 3).num = p.num
      ∧ (diamondW p 3 5).num = p.num := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [diamondW, topChain]
  have hbot : (diamondW p 0 2).num = (qSub qOne p).num ∧ (diamondW p 2 4).num = (qSub qOne p).num
      ∧ (diamondW p 4 5).num = (qSub qOne p).num := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [diamondW, topChain, botChain]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [qEq]
      simp [diamondW, topChain, botChain, htop, hbot]

theorem T_BT_1_4_displacement (p : RatV3) : T_BT_1_4_displacement_stmt p := by
  intro hp hlt
  have hsrc : qEq (boundary pathW 0) qOne := by decide
  have hsnk : qEq (boundary pathW 5) (qNeg qOne) := by decide
  have hmid : ∀ x : Fin 6, x ≠ 0 → x ≠ 5 → qEq (boundary pathW x) qZero := by
    intro x h0 h5
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · decide
    · decide
    · decide
    · decide
    · exact absurd rfl h5
  refine ⟨diamondW_boundary p, ?_, ?_, ?_⟩
  · exact qEq_trans (diamondW_boundary p 0) hsrc
  · exact qEq_trans (diamondW_boundary p 5) hsnk
  · intro x h0 h5
    exact qEq_trans (diamondW_boundary p x) (hmid x h0 h5)

theorem T_BT_1_4_ledger (p : RatV3) : T_BT_1_4_ledger_stmt p := by
  intro hp hlt
  have hsub : qLt qZero (qSub qOne p) := qLt_qZero_qSub hlt
  have hzz : ¬ qLt qZero qZero := qLt_irrefl qZero
  have htop : edgeCount 6 pathW = 3 := by decide
  have hcar : edgeCount 6 (diamondW p) = 6 := by
    simp only [edgeCount, List.finRange]
    simp [diamondW, topChain, botChain, hp, hsub, hzz]
  rw [htop, hcar]

theorem T_BT_1_4_realises (p : RatV3) : T_BT_1_4_realises_stmt p := by
  intro hp hlt
  have hsub : qLt qZero (qSub qOne p) := qLt_qZero_qSub hlt
  have hnnp : qLe qZero p := qLe_of_qLt qZero p hp
  have hnns : qLe qZero (qSub qOne p) := qLe_of_qLt qZero (qSub qOne p) hsub
  have hnn : ∀ x y : Fin 6, qLe qZero (diamondW p x y) := by
    intro x y
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact hnnp
        | exact hnns
        | exact qLe_refl qZero
  have hacyc : ∀ x y : Fin 6, qLt qZero (diamondW p x y) →
      (if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else
        if x = 3 then 2 else if x = 4 then 2 else 3)
      < (if y = 0 then 0 else if y = 1 then 1 else if y = 2 then 1 else
        if y = 3 then 2 else if y = 4 then 2 else 3) := by
    intro x y hxy
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [diamondW, topChain, botChain]
  have hbal : ∀ x : Fin 6, x ≠ 0 → x ≠ 5 → qEq (balance (diamondW p) x) qZero := by
    intro x h0 h5
    have hpath : qEq (boundary pathW x) qZero := by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl h5
    exact qEq_trans (diamondW_boundary p x) hpath
  refine ⟨{ w := diamondW p
            w_nonneg := hnn
            rank := fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else
              if x = 3 then 2 else if x = 4 then 2 else 3
            acyclic := hacyc
            source := 0
            sink := 5
            src_ne_sink := by decide
            balanced := hbal
            displace_source := qEq_trans (diamondW_boundary p 0) (by decide)
            displace_sink := qEq_trans (diamondW_boundary p 5) (by decide) }, ?_, rfl, rfl⟩
  intro x y
  rfl

-- ---------------------------------------------------------------------------
-- T.BT.1.5 — flow join laws
-- ---------------------------------------------------------------------------

theorem qLt_qZero_of_qEq_of_qLt {x y : RatV3} (hx : qEq x qZero) (hy : qLt qZero y) :
    qLt qZero (qAdd x y) := by
  have hxy : qEq (qAdd x y) y := qEq_trans (qEq_congr_add_left hx y) (qZero_add y)
  exact qLt_congr_left (qEq_symm hxy) hy

theorem qLt_add_ind {x y : RatV3} (hx : qLe qZero x) (hy : qLe qZero y)
    (hd : ¬ (qLt qZero x ∧ qLt qZero y)) :
    (if qLt qZero (qAdd x y) then 1 else 0)
      = (if qLt qZero x then 1 else 0) + (if qLt qZero y then 1 else 0) := by
  by_cases hxa : qLt qZero x
  · have hya : ¬ qLt qZero y := fun h => hd ⟨hxa, h⟩
    have hy0 : qEq y qZero := qEq_zero_of_qLe_of_not_qLt hy hya
    have hsum : qLt qZero (qAdd x y) := qLt_qZero_of_qLt_of_qEq hxa hy0
    simp only [hxa, hya, hsum, ↓reduceIte]
  · have hx0 : qEq x qZero := qEq_zero_of_qLe_of_not_qLt hx hxa
    by_cases hya : qLt qZero y
    · have hsum : qLt qZero (qAdd x y) := qLt_qZero_of_qEq_of_qLt hx0 hya
      simp only [hxa, hya, hsum, ↓reduceIte]
    · have hxy0 : qEq (qAdd x y) qZero :=
        qEq_trans (qEq_congr_add hx0 (qEq_zero_of_qLe_of_not_qLt hy hya)) (qZero_add qZero)
      have hsum : ¬ qLt qZero (qAdd x y) := fun h => qLt_irrefl qZero (qLt_congr_left hxy0 h)
      simp only [hxa, hya, hsum, ↓reduceIte]

theorem qFoldr_congr {α : Type} (l : List α) (f g : α → RatV3) (h : ∀ x ∈ l, qEq (f x) (g x)) :
    qEq ((l.map f).foldr qAdd qZero) ((l.map g).foldr qAdd qZero) := by
  induction l with
  | nil => exact qEq_refl qZero
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact qEq_congr_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem qFoldr_add {α : Type} (l : List α) (f g : α → RatV3) :
    qEq ((l.map (fun y => qAdd (f y) (g y))).foldr qAdd qZero)
      (qAdd ((l.map f).foldr qAdd qZero) ((l.map g).foldr qAdd qZero)) := by
  induction l with
  | nil => exact qEq_symm (qZero_add qZero)
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact qEq_trans (qEq_congr_add (qEq_refl (qAdd (f a) (g a))) ih)
        (qAdd_four (f a) (g a) ((t.map f).foldr qAdd qZero) ((t.map g).foldr qAdd qZero))

theorem qFoldr_add_split {α : Type} (l : List α) (F G : α → Nat) :
    (l.map (fun x => F x + G x)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem qMap_congr {α : Type} (l : List α) (F G : α → Nat) (h : ∀ a ∈ l, F a = G a) :
    (l.map F).sum = (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem qSum_ind {α : Type} (l : List α) (f g : α → RatV3) (hf : ∀ y, qLe qZero (f y))
    (hg : ∀ y, qLe qZero (g y)) (hd : ∀ y, ¬ (qLt qZero (f y) ∧ qLt qZero (g y))) :
    (l.map (fun y => if qLt qZero (qAdd (f y) (g y)) then 1 else 0)).sum
      = (l.map (fun y => if qLt qZero (f y) then 1 else 0)).sum
        + (l.map (fun y => if qLt qZero (g y) then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, qLt_add_ind (hf a) (hg a) (hd a)]
      omega

theorem T_BT_1_5_join_displacement (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) :
    T_BT_1_5_join_displacement_stmt n w₁ w₂ := by
  intro x
  have hout : qEq (outFlow (flowJoin w₁ w₂) x) (qAdd (outFlow w₁ x) (outFlow w₂ x)) := by
    simp only [outFlow, flowJoin]
    exact qFoldr_add (List.finRange n) (fun y => w₁ x y) (fun y => w₂ x y)
  have hin : qEq (inFlow (flowJoin w₁ w₂) x) (qAdd (inFlow w₁ x) (inFlow w₂ x)) := by
    simp only [inFlow, flowJoin]
    exact qFoldr_add (List.finRange n) (fun y => w₁ y x) (fun y => w₂ y x)
  have hsub : qEq (balance (flowJoin w₁ w₂) x) (qAdd (balance w₁ x) (balance w₂ x)) :=
    qEq_trans (qEq_congr_sub hout hin)
      (qSub_add (outFlow w₁ x) (outFlow w₂ x) (inFlow w₁ x) (inFlow w₂ x))
  simpa only [boundary] using hsub

theorem T_BT_1_5_join_edges (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) :
    T_BT_1_5_join_edges_stmt n w₁ w₂ := by
  intro h1 h2 hdisj
  have hjoin : ∀ x y : Fin n, qEq (flowJoin w₁ w₂ x y) (qAdd (w₁ x y) (w₂ x y)) :=
    fun x y => qEq_refl _
  have hinner : ∀ x : Fin n,
      ((List.finRange n).map (fun y => if qLt qZero (flowJoin w₁ w₂ x y) then 1 else 0)).sum
        = ((List.finRange n).map (fun y => if qLt qZero (w₁ x y) then 1 else 0)).sum
          + ((List.finRange n).map (fun y => if qLt qZero (w₂ x y) then 1 else 0)).sum := by
    intro x
    exact qSum_ind (List.finRange n) (fun y => w₁ x y) (fun y => w₂ x y) (fun y => h1 x y)
      (fun y => h2 x y) (fun y => hdisj x y)
  simp only [edgeCount]
  simp only [hinner]
  rw [qFoldr_add_split]

theorem T_BT_1_5_join_equiv (n : Nat) (w₁ w₁' w₂ w₂' : Fin n → Fin n → RatV3) :
    T_BT_1_5_join_equiv_stmt n w₁ w₁' w₂ w₂' := by
  intro h1 h2 x
  have hs1 : qEq (balance (flowJoin w₁ w₂) x) (qAdd (balance w₁ x) (balance w₂ x)) :=
    T_BT_1_5_join_displacement n w₁ w₂ x
  have hs2 : qEq (balance (flowJoin w₁' w₂') x) (qAdd (balance w₁' x) (balance w₂' x)) :=
    T_BT_1_5_join_displacement n w₁' w₂' x
  have h3 : qEq (qAdd (balance w₁ x) (balance w₂ x)) (qAdd (balance w₁' x) (balance w₂' x)) :=
    qEq_congr_add (h1 x) (h2 x)
  exact qEq_trans hs1 (qEq_trans h3 (qEq_symm hs2))

theorem T_BT_1_5_join_balanced (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) (src snk : Fin n) :
    T_BT_1_5_join_balanced_stmt n w₁ w₂ src snk := by
  intro h1 h2 x hx0 hx5
  have hs : qEq (balance (flowJoin w₁ w₂) x) (qAdd (balance w₁ x) (balance w₂ x)) :=
    T_BT_1_5_join_displacement n w₁ w₂ x
  have hsum : qEq (qAdd (balance w₁ x) (balance w₂ x)) qZero :=
    qEq_trans (qEq_congr_add (h1 x hx0 hx5) (h2 x hx0 hx5)) (qZero_add qZero)
  exact qEq_trans hs hsum

theorem T_BT_1_5_join_nonneg (n : Nat) (w₁ w₂ : Fin n → Fin n → RatV3) :
    T_BT_1_5_join_nonneg_stmt n w₁ w₂ := by
  intro h1 h2 x y
  have hjoin : qEq (flowJoin w₁ w₂ x y) (qAdd (w₁ x y) (w₂ x y)) := qEq_refl _
  have hsum : qLe qZero (qAdd (w₁ x y) (w₂ x y)) := qAdd_nonneg (h1 x y) (h2 x y)
  exact (qLe_congr (qEq_refl qZero) (qEq_symm hjoin)).mp hsum
end Qubiticks