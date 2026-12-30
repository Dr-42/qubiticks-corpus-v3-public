import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs

/-!
Era 1 • Strata 2 (Bosonic) — BO.1 — PROOFS.

All ten theorems of the vacuum tier: the overflow onset, the admissible cutoff
and step, the Platonic dark densities, the two-fluid vacuum and its ambient
field, the dimension ledger, the scale invariance, the locked exclusion and the
graded supertrace.  Every share identity is closed with the reflective ring
normaliser; every finite test is decided; every order step is a named lemma.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace BO1

open Qubiticks.BO0
open Qubiticks.QB1
open Qubiticks.QB2

/-! ## Readable expression builders for the reflective ring -/

/-- A variable of the reflective ring language. -/
@[reducible] def rV (i : Nat) : RingKit.RExpr := RingKit.RExpr.var i

/-- An integer constant of the reflective ring language. -/
@[reducible] def rC (k : Int) : RingKit.RExpr := RingKit.RExpr.const k

/-- Addition of the reflective ring language. -/
@[reducible] def rA (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.add a b

/-- Subtraction of the reflective ring language. -/
@[reducible] def rS (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.sub a b

/-- Negation of the reflective ring language. -/
@[reducible] def rN (a : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.neg a

/-- Multiplication of the reflective ring language. -/
@[reducible] def rM (a b : RingKit.RExpr) : RingKit.RExpr := RingKit.RExpr.mul a b

/-- Natural powers of the reflective ring language. -/
@[reducible] def rP (e : RingKit.RExpr) : Nat -> RingKit.RExpr
  | 0 => RingKit.RExpr.const 1
  | k + 1 => RingKit.RExpr.mul e (rP e k)

/-! ## Generic ring helpers -/

/-- The negation of a difference is the difference with the negated minuend. -/
theorem bo1_neg_sub (a b : RatV3) : qEq (qNeg (qSub a b)) (qAdd (qNeg a) b) :=
  RingKit.qRing_eq (fun i => if i = 0 then a else b)
    (rN (rS (rV 0) (rV 1))) (rA (rN (rV 0)) (rV 1)) rfl

/-- The negation of a sum is the sum of the negations. -/
theorem bo1_neg_add (a b : RatV3) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) :=
  RingKit.qRing_eq (fun i => if i = 0 then a else b)
    (rN (rA (rV 0) (rV 1))) (rA (rN (rV 0)) (rN (rV 1))) rfl

/-- Cancelling a common left summand. -/
theorem bo1_cancel_left_add (x y : RatV3) :
    qEq (qAdd (qAdd x y) (qNeg x)) y :=
  RingKit.qRing_eq (fun i => if i = 0 then x else y)
    (rA (rA (rV 0) (rV 1)) (rN (rV 0))) (rV 1) rfl

/-- From a sum equal to one common value to the other summand vanishing. -/
theorem bo1_eq_zero_of_add_eq {x y z : RatV3} (h : qEq (qAdd x y) z) (hx : qEq x z) :
    qEq y qZero := by
  have h1 : qEq (qAdd x y) (qAdd x qZero) :=
    qEq_trans h (qEq_trans (qEq_symm hx) (qEq_symm (qAdd_zero x)))
  have h2 : qEq (qAdd (qAdd x y) (qNeg x)) (qAdd (qAdd x qZero) (qNeg x)) :=
    qEq_congr_add h1 (qEq_refl (qNeg x))
  have hleft : qEq (qAdd (qAdd x y) (qNeg x)) y := bo1_cancel_left_add x y
  have hright : qEq (qAdd (qAdd x qZero) (qNeg x)) qZero :=
    RingKit.qRing_eq (fun i => if i = 0 then x else qZero)
      (rA (rA (rV 0) (rC 0)) (rN (rV 0))) (rC 0) rfl
  exact qEq_trans (qEq_symm hleft) (qEq_trans h2 hright)

/-- From an equation between two products by a positive factor to the factor
equation itself. -/
theorem bo1_qEq_of_mul_eq {x y c : RatV3} (hc : qLt qZero c)
    (h : qEq (qMul x c) (qMul y c)) : qEq x y := by
  have hne : c.num ≠ 0 := bt2m_qNe_of_pos hc
  have hinv : qEq (qMul c (qInv c hne)) qOne := bt2m_qMul_inv c hne
  have hx : qEq x (qMul (qMul x c) (qInv c hne)) := by
    refine qEq_trans (qEq_symm (qMul_one x)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl x) (qEq_symm hinv)) ?_
    exact qEq_symm (qMul_assoc x c (qInv c hne))
  have hy : qEq y (qMul (qMul y c) (qInv c hne)) := by
    refine qEq_trans (qEq_symm (qMul_one y)) ?_
    refine qEq_trans (qEq_congr_mul (qEq_refl y) (qEq_symm hinv)) ?_
    exact qEq_symm (qMul_assoc y c (qInv c hne))
  exact qEq_trans hx (qEq_trans (qEq_congr_mul h (qEq_refl (qInv c hne)))
    (qEq_symm hy))

/-- The nonegative constant share. -/
theorem bo1_qOfNat_nonneg (k : Nat) : qLe qZero (qOfInt (k : Int)) := by
  simp only [qLe, qZero, qOfInt, Int.natCast_one, Int.zero_mul]
  omega

/-- Nonnegativity of a natural power of a nonnegative share. -/
theorem bo1_qPow_nonneg {x : RatV3} (hx : qLe qZero x) (k : Nat) :
    qLe qZero (qPow x k) := by
  induction k with
  | zero => show qLe qZero qOne; decide
  | succ k ih => exact qMul_nonneg x (qPow x k) hx ih

/-- The natural power of a share as a ring expression. -/
theorem bo1_qPow_add (x : RatV3) (m n : Nat) :
    qEq (qPow x (m + n)) (qMul (qPow x m) (qPow x n)) := by
  induction n with
  | zero => exact qEq_symm (qMul_one (qPow x m))
  | succ n ih =>
    refine qEq_trans (qEq_congr_mul (qEq_refl x) ih) ?_
    refine qEq_trans (qEq_symm (qMul_assoc x (qPow x m) (qPow x n))) ?_
    refine qEq_trans (qEq_congr_mul (qMul_comm x (qPow x m)) (qEq_refl (qPow x n))) ?_
    exact qMul_assoc (qPow x m) x (qPow x n)

/-- A strictly positive natural power of a positive share. -/
theorem bo1_qPow_pos {x : RatV3} (hx : qLt qZero x) (k : Nat) :
    qLt qZero (qPow x k) := by
  induction k with
  | zero => show qLt qZero qOne; decide
  | succ k ih => exact qb1_qMul_pos hx ih

/-! ## T.BO.1.1 — the overflow onset -/

theorem T_BO_1_1_overflow_onset : T_BO_1_1_overflow_onset_stmt := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro n hn
  have hpow : (32 : Nat) ≤ 2 ^ (n + 1) := by
    have h := pow2_mono (show 5 ≤ n + 1 by omega)
    have h5 : (2 : Nat) ^ 5 = 32 := by decide
    rwa [h5] at h
  unfold O D_tau
  constructor
  · rfl
  · omega

/-! ## T.BO.1.3 — the dimension ledger, scale invariance and locked exclusion -/

theorem T_BO_1_3_dim_ledger : T_BO_1_3_dim_ledger_stmt := by
  unfold T_BO_1_3_dim_ledger_stmt
  decide

theorem T_BO_1_3_scale_inv : T_BO_1_3_scale_inv_stmt := by
  intro lam lamInv h0 h0Inv l2inv r _h
  constructor
  · unfold QB2.gNewton
    exact RingKit.qRing_eq
      (fun i => if i = 0 then lam else if i = 1 then h0 else
        if i = 2 then l2inv else qQuarter)
      (rM (rV 3) (rM (rM (rM (rV 0) (rV 1)) (rM (rV 0) (rV 1))) (rV 2)))
      (rM (rM (rV 0) (rV 0))
        (rM (rV 3) (rM (rM (rV 1) (rV 1)) (rV 2)))) rfl
  · unfold eCrit
    exact RingKit.qRing_eq
      (fun i => if i = 0 then r else if i = 1 then h0Inv else
        if i = 2 then lamInv else qTwo)
      (rM (rV 3) (rM (rV 0) (rM (rV 2) (rV 1))))
      (rM (rV 2) (rM (rV 3) (rM (rV 0) (rV 1)))) rfl

theorem T_BO_1_3_locked_exclusion : T_BO_1_3_locked_exclusion_stmt := by
  refine ⟨by decide, ?_⟩
  intro n hn
  unfold suDim maxSectorRank
  have h16 : (16 : Nat) ≤ n * n := Nat.mul_le_mul hn hn
  have hle : (15 : Nat) ≤ n * n - 1 :=
    Nat.le_sub_of_add_le (a := 15) (b := 1) (c := n * n) h16
  exact ⟨Nat.lt_of_lt_of_le (by decide : 8 < 15) hle, hle⟩

/-! ## T.BO.1.1 — the admissible step -/

/-- The four-term list sum of the admissible fraction. -/
theorem bo1_qsum1 (a : RatV3) : qEq (QB1.qSum [a]) a := by
  show qEq (qAdd a qZero) a
  exact qAdd_zero a

theorem bo1_qsum2 (a b : RatV3) : qEq (QB1.qSum [a, b]) (qAdd a b) := by
  show qEq (qAdd a (qAdd b qZero)) (qAdd a b)
  exact qEq_congr_add (qEq_refl a) (qAdd_zero b)

theorem bo1_qsum3 (a b c : RatV3) :
    qEq (QB1.qSum [a, b, c]) (qAdd a (qAdd b c)) := by
  show qEq (qAdd a (qAdd b (qAdd c qZero))) (qAdd a (qAdd b c))
  exact qEq_congr_add (qEq_refl a)
    (qEq_congr_add (qEq_refl b) (qAdd_zero c))

theorem bo1_qsum4 (a b c d : RatV3) :
    qEq (QB1.qSum [a, b, c, d]) (qAdd a (qAdd b (qAdd c d))) := by
  show qEq (qAdd a (qAdd b (qAdd c (qAdd d qZero))))
    (qAdd a (qAdd b (qAdd c d)))
  exact qEq_congr_add (qEq_refl a)
    (qEq_congr_add (qEq_refl b)
      (qEq_congr_add (qEq_refl c) (qAdd_zero d)))

/-- The admissible fraction above the third rung as its four Pascal terms. -/
theorem bo1_fAdm_eq4 {n : Nat} (h : 3 ≤ n) (p : RatV3) :
    qEq (fAdm n p)
      (qAdd (binomTerm n 0 p)
        (qAdd (binomTerm n 1 p)
          (qAdd (binomTerm n 2 p) (binomTerm n 3 p)))) := by
  unfold fAdm
  have hmin : min 3 n = 3 := Nat.min_eq_left h
  rw [hmin]
  have hlist : (List.range (3 + 1)).map (fun k => binomTerm n k p)
      = [binomTerm n 0 p, binomTerm n 1 p, binomTerm n 2 p, binomTerm n 3 p] := rfl
  rw [hlist]
  exact bo1_qsum4 _ _ _ _

/-- Splitting the exponent of a power downward from n to n - 3. -/
theorem bo1_qPow_shift_down (x : RatV3) {n k : Nat} (h : 3 ≤ n) (hk : k ≤ 3) :
    qEq (qPow x (n - k)) (qMul (qPow x (n - 3)) (qPow x (3 - k))) := by
  have hnk : n - k = (n - 3) + (3 - k) := by omega
  rw [hnk]
  exact bo1_qPow_add x (n - 3) (3 - k)

/-- Splitting the exponent of a power upward from n to n + 1. -/
theorem bo1_qPow_shift_up (x : RatV3) {n k : Nat} (h : 3 ≤ n) (hk : k ≤ 3) :
    qEq (qPow x (n + 1 - k)) (qMul (qPow x (n - 3)) (qPow x (4 - k))) := by
  have hnk : n + 1 - k = (n - 3) + (4 - k) := by omega
  rw [hnk]
  exact bo1_qPow_add x (n - 3) (4 - k)

/-- The zero-th binomial coefficient is the unit share. -/
theorem bo1_chooseNat_zero (n : Nat) : qEq (qOfInt (chooseNat n 0)) qOne := by
  cases n with
  | zero =>
    change qEq (qOfInt (1 : Int)) qOne
    decide
  | succ n =>
    change qEq (qOfInt (1 : Int)) qOne
    decide

/-- The Pascal relation for the binomial coefficients. -/
theorem bo1_chooseNat_succ (n k : Nat) :
    qEq (qOfInt (chooseNat (n + 1) (k + 1)))
      (qAdd (qOfInt (chooseNat n k)) (qOfInt (chooseNat n (k + 1)))) := by
  have hunfold : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
  have hcast : ((chooseNat (n + 1) (k + 1) : Nat) : Int)
      = (chooseNat n k : Int) + (chooseNat n (k + 1) : Int) := by
    rw [hunfold]
    omega
  have hof : qEq (qOfInt (chooseNat (n + 1) (k + 1)))
      (qOfInt ((chooseNat n k : Int) + (chooseNat n (k + 1) : Int))) := by
    show qEq (qOfInt ((chooseNat (n + 1) (k + 1) : Nat) : Int)) _
    rw [hcast]
  exact qEq_trans hof (bt2n_ofInt_add (chooseNat n k : Int) (chooseNat n (k + 1) : Int))

/-- One Pascal term with its power at n split over n - 3. -/
theorem bo1_binomTerm_down {n k : Nat} (h : 3 ≤ n) (hk : k ≤ 3) (p : RatV3) :
    qEq (binomTerm n k p)
      (qMul (qOfInt (chooseNat n k))
        (qMul (qPow p k)
          (qMul (qPow (qSub qOne p) (n - 3)) (qPow (qSub qOne p) (3 - k))))) := by
  unfold binomTerm
  refine qEq_congr_mul (qEq_refl _) (qEq_congr_mul (qEq_refl _) ?_)
  exact bo1_qPow_shift_down (qSub qOne p) h hk

/-- One Pascal term with its power at n + 1 split over n - 3. -/
theorem bo1_binomTerm_up {n k : Nat} (h : 3 ≤ n) (hk : k ≤ 3) (p : RatV3) :
    qEq (binomTerm (n + 1) k p)
      (qMul (qOfInt (chooseNat (n + 1) k))
        (qMul (qPow p k)
          (qMul (qPow (qSub qOne p) (n - 3)) (qPow (qSub qOne p) (4 - k))))) := by
  unfold binomTerm
  refine qEq_congr_mul (qEq_refl _) (qEq_congr_mul (qEq_refl _) ?_)
  exact bo1_qPow_shift_up (qSub qOne p) h hk

/-- A product of a coefficient with a split Pascal term. -/
@[reducible] def bo1Term (c p Q q : RatV3) (k d : Nat) : RatV3 :=
  qMul c (qMul (qPow p k) (qMul Q (qPow q d)))

/-- Congruence of the coefficient of a split Pascal term. -/
theorem bo1_term_congr {c c' p Q q : RatV3} {k d : Nat} (h : qEq c c') :
    qEq (bo1Term c p Q q k d) (bo1Term c' p Q q k d) :=
  qEq_congr_mul h (qEq_refl _)

/-- q = 1 - p as a ring expression in the variable p at index 0. -/
@[reducible] def rQe : RingKit.RExpr := rS (rC 1) (rV 0)

/-- One term of the admissible step as a ring expression: p at 0, Q at 1,
and the coefficient expression passed in. -/
@[reducible] def rTermE (cE : RingKit.RExpr) (k d : Nat) : RingKit.RExpr :=
  rM cE (rM (rP (rV 0) k) (rM (rV 1) (rP rQe d)))

@[reducible] def rU0E : RingKit.RExpr := rTermE (rV 2) 0 3
@[reducible] def rU1E : RingKit.RExpr := rTermE (rV 3) 1 2
@[reducible] def rU2E : RingKit.RExpr := rTermE (rV 4) 2 1
@[reducible] def rU3E : RingKit.RExpr := rTermE (rV 5) 3 0
@[reducible] def rV0E : RingKit.RExpr := rTermE (rV 2) 0 4
@[reducible] def rV1E : RingKit.RExpr := rTermE (rA (rV 2) (rV 3)) 1 3
@[reducible] def rV2E : RingKit.RExpr := rTermE (rA (rV 3) (rV 4)) 2 2
@[reducible] def rV3E : RingKit.RExpr := rTermE (rA (rV 4) (rV 5)) 3 1

@[reducible] def rAdmStepL : RingKit.RExpr :=
  rA rV0E (rA rV1E (rA rV2E rV3E))

@[reducible] def rAdmStepR : RingKit.RExpr :=
  rS (rA rU0E (rA rU1E (rA rU2E rU3E)))
    (rM (rV 5) (rM (rP (rV 0) 4) (rV 1)))

theorem T_BO_1_1_adm_step : T_BO_1_1_adm_step_stmt := by
  intro n hn p
  have h3 : 3 ≤ n := hn
  have hq : qEq (qSub qOne p) (qSub qOne p) := qEq_refl _
  -- the four terms at n and at n + 1, with the exponent split at n - 3
  have hd0 : qEq (binomTerm n 0 p)
      (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 0 3) :=
    bo1_binomTerm_down h3 (by decide) p
  have hd1 : qEq (binomTerm n 1 p)
      (bo1Term (qOfInt (chooseNat n 1)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 1 2) :=
    bo1_binomTerm_down h3 (by decide) p
  have hd2 : qEq (binomTerm n 2 p)
      (bo1Term (qOfInt (chooseNat n 2)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 2 1) :=
    bo1_binomTerm_down h3 (by decide) p
  have hd3 : qEq (binomTerm n 3 p)
      (bo1Term (qOfInt (chooseNat n 3)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 3 0) :=
    bo1_binomTerm_down h3 (by decide) p
  have hu0 : qEq (binomTerm (n + 1) 0 p)
      (bo1Term (qOfInt (chooseNat (n + 1) 0)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 0 4) :=
    bo1_binomTerm_up h3 (by decide) p
  have hu1 : qEq (binomTerm (n + 1) 1 p)
      (bo1Term (qOfInt (chooseNat (n + 1) 1)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 1 3) :=
    bo1_binomTerm_up h3 (by decide) p
  have hu2 : qEq (binomTerm (n + 1) 2 p)
      (bo1Term (qOfInt (chooseNat (n + 1) 2)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 2 2) :=
    bo1_binomTerm_up h3 (by decide) p
  have hu3 : qEq (binomTerm (n + 1) 3 p)
      (bo1Term (qOfInt (chooseNat (n + 1) 3)) p (qPow (qSub qOne p) (n - 3))
        (qSub qOne p) 3 1) :=
    bo1_binomTerm_up h3 (by decide) p
  have hsumU : qEq
      (qAdd (binomTerm n 0 p)
        (qAdd (binomTerm n 1 p)
          (qAdd (binomTerm n 2 p) (binomTerm n 3 p))))
      (qAdd
        (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 3)
        (qAdd
          (bo1Term (qOfInt (chooseNat n 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 2)
          (qAdd
            (bo1Term (qOfInt (chooseNat n 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 1)
            (bo1Term (qOfInt (chooseNat n 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 0)))) :=
    qEq_congr_add hd0 (qEq_congr_add hd1 (qEq_congr_add hd2 hd3))
  have hsumV : qEq
      (qAdd (binomTerm (n + 1) 0 p)
        (qAdd (binomTerm (n + 1) 1 p)
          (qAdd (binomTerm (n + 1) 2 p) (binomTerm (n + 1) 3 p))))
      (qAdd
        (bo1Term (qOfInt (chooseNat (n + 1) 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (qAdd
          (bo1Term (qOfInt (chooseNat (n + 1) 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 3)
          (qAdd
            (bo1Term (qOfInt (chooseNat (n + 1) 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 2)
            (bo1Term (qOfInt (chooseNat (n + 1) 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 1)))) :=
    qEq_congr_add hu0 (qEq_congr_add hu1 (qEq_congr_add hu2 hu3))
  -- the coefficient step of the four terms at n + 1
  have hc1 : qEq (qOfInt (chooseNat (n + 1) 1))
      (qAdd (qOfInt (chooseNat n 0)) (qOfInt (chooseNat n 1))) :=
    bo1_chooseNat_succ n 0
  have hc2 : qEq (qOfInt (chooseNat (n + 1) 2))
      (qAdd (qOfInt (chooseNat n 1)) (qOfInt (chooseNat n 2))) :=
    bo1_chooseNat_succ n 1
  have hc3 : qEq (qOfInt (chooseNat (n + 1) 3))
      (qAdd (qOfInt (chooseNat n 2)) (qOfInt (chooseNat n 3))) :=
    bo1_chooseNat_succ n 2
  have hVcoeff : qEq
      (qAdd
        (bo1Term (qOfInt (chooseNat (n + 1) 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (qAdd
          (bo1Term (qOfInt (chooseNat (n + 1) 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 3)
          (qAdd
            (bo1Term (qOfInt (chooseNat (n + 1) 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 2)
            (bo1Term (qOfInt (chooseNat (n + 1) 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 1))))
      (qAdd
        (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (qAdd
          (bo1Term (qAdd (qOfInt (chooseNat n 0)) (qOfInt (chooseNat n 1)))
            p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 3)
          (qAdd
            (bo1Term (qAdd (qOfInt (chooseNat n 1)) (qOfInt (chooseNat n 2)))
              p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 2)
            (bo1Term (qAdd (qOfInt (chooseNat n 2)) (qOfInt (chooseNat n 3)))
              p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 1)))) := by
    have h0c : qEq (qOfInt (chooseNat (n + 1) 0)) (qOfInt (chooseNat n 0)) :=
      qEq_trans (bo1_chooseNat_zero (n + 1)) (qEq_symm (bo1_chooseNat_zero n))
    have h0 : qEq
        (bo1Term (qOfInt (chooseNat (n + 1) 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4) :=
      bo1_term_congr h0c
    exact qEq_congr_add h0
      (qEq_congr_add (bo1_term_congr hc1) (qEq_congr_add (bo1_term_congr hc2) (bo1_term_congr hc3)))
  -- the ring identity closing the step
  have hring : qEq
      (qAdd
        (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (qAdd
          (bo1Term (qAdd (qOfInt (chooseNat n 0)) (qOfInt (chooseNat n 1)))
            p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 3)
          (qAdd
            (bo1Term (qAdd (qOfInt (chooseNat n 1)) (qOfInt (chooseNat n 2)))
              p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 2)
            (bo1Term (qAdd (qOfInt (chooseNat n 2)) (qOfInt (chooseNat n 3)))
              p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 1))))
      (qSub
        (qAdd
          (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 3)
          (qAdd
            (bo1Term (qOfInt (chooseNat n 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 2)
            (qAdd
              (bo1Term (qOfInt (chooseNat n 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 1)
              (bo1Term (qOfInt (chooseNat n 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 0))))
        (qMul (qOfInt (chooseNat n 3))
          (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3))))) :=
    RingKit.qRing_eq
      (fun i => if i = 0 then p else if i = 1 then qPow (qSub qOne p) (n - 3) else
        if i = 2 then qOfInt (chooseNat n 0) else
        if i = 3 then qOfInt (chooseNat n 1) else
        if i = 4 then qOfInt (chooseNat n 2) else qOfInt (chooseNat n 3))
      rAdmStepL rAdmStepR rfl
  have hleft : qEq (fAdm (n + 1) p)
      (qAdd
        (bo1Term (qOfInt (chooseNat (n + 1) 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 4)
        (qAdd
          (bo1Term (qOfInt (chooseNat (n + 1) 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 3)
          (qAdd
            (bo1Term (qOfInt (chooseNat (n + 1) 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 2)
            (bo1Term (qOfInt (chooseNat (n + 1) 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 1)))) :=
    qEq_trans (bo1_fAdm_eq4 (by omega) p) hsumV
  have hright : qEq (fAdm n p)
      (qAdd
        (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 3)
        (qAdd
          (bo1Term (qOfInt (chooseNat n 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 2)
          (qAdd
            (bo1Term (qOfInt (chooseNat n 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 1)
            (bo1Term (qOfInt (chooseNat n 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 0)))) :=
    qEq_trans (bo1_fAdm_eq4 h3 p) hsumU
  have htarget : qEq (qSub (fAdm n p)
      (qMul (qOfInt (chooseNat n 3))
        (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3)))))
      (qSub
        (qAdd
          (bo1Term (qOfInt (chooseNat n 0)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 0 3)
          (qAdd
            (bo1Term (qOfInt (chooseNat n 1)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 1 2)
            (qAdd
              (bo1Term (qOfInt (chooseNat n 2)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 2 1)
              (bo1Term (qOfInt (chooseNat n 3)) p (qPow (qSub qOne p) (n - 3)) (qSub qOne p) 3 0))))
        (qMul (qOfInt (chooseNat n 3))
          (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3))))) :=
    qEq_congr_sub hright (qEq_refl _)
  exact qEq_trans hleft (qEq_trans hVcoeff (qEq_trans hring (qEq_symm htarget)))

/-! ## T.BO.1.1 — the admissible cutoff -/

/-- A coefficient times a small Pascal term as a ring expression. -/
@[reducible] def rSmallTerm (c : Int) (k d : Nat) : RingKit.RExpr :=
  rM (rC c) (rM (rP (rV 0) k) (rP rQe d))

@[reducible] def rP0 : RingKit.RExpr := rSmallTerm 1 0 0
@[reducible] def rP1 : RingKit.RExpr :=
  rA (rSmallTerm 1 0 1) (rSmallTerm 1 1 0)
@[reducible] def rP2 : RingKit.RExpr :=
  rA (rSmallTerm 1 0 2) (rA (rSmallTerm 2 1 1) (rSmallTerm 1 2 0))
@[reducible] def rP3 : RingKit.RExpr :=
  rA (rSmallTerm 1 0 3)
    (rA (rSmallTerm 3 1 2)
      (rA (rSmallTerm 3 2 1) (rSmallTerm 1 3 0)))
@[reducible] def rP4 : RingKit.RExpr :=
  rA (rSmallTerm 1 0 4)
    (rA (rSmallTerm 4 1 3)
      (rA (rSmallTerm 6 2 2) (rSmallTerm 4 3 1)))

theorem bo1_fAdm0 (p : RatV3) : qEq (fAdm 0 p) (binomTerm 0 0 p) := by
  unfold fAdm
  change qEq (QB1.qSum [binomTerm 0 0 p]) (binomTerm 0 0 p)
  exact bo1_qsum1 _

theorem bo1_fAdm1 (p : RatV3) :
    qEq (fAdm 1 p) (qAdd (binomTerm 1 0 p) (binomTerm 1 1 p)) := by
  unfold fAdm
  change qEq (QB1.qSum [binomTerm 1 0 p, binomTerm 1 1 p])
    (qAdd (binomTerm 1 0 p) (binomTerm 1 1 p))
  exact bo1_qsum2 _ _

theorem bo1_fAdm2 (p : RatV3) :
    qEq (fAdm 2 p)
      (qAdd (binomTerm 2 0 p)
        (qAdd (binomTerm 2 1 p) (binomTerm 2 2 p))) := by
  unfold fAdm
  change qEq (QB1.qSum [binomTerm 2 0 p, binomTerm 2 1 p, binomTerm 2 2 p])
    (qAdd (binomTerm 2 0 p)
      (qAdd (binomTerm 2 1 p) (binomTerm 2 2 p)))
  exact bo1_qsum3 _ _ _

theorem bo1_fAdm_small0 (p : RatV3) : qEq (fAdm 0 p) qOne :=
  qEq_trans (bo1_fAdm0 p)
    (RingKit.qRing_eq (fun _ => p) rP0 (rC 1) rfl)

theorem bo1_fAdm_small1 (p : RatV3) : qEq (fAdm 1 p) qOne :=
  qEq_trans (bo1_fAdm1 p)
    (RingKit.qRing_eq (fun _ => p) rP1 (rC 1) rfl)

theorem bo1_fAdm_small2 (p : RatV3) : qEq (fAdm 2 p) qOne :=
  qEq_trans (bo1_fAdm2 p)
    (RingKit.qRing_eq (fun _ => p) rP2 (rC 1) rfl)

theorem bo1_fAdm_small3 (p : RatV3) : qEq (fAdm 3 p) qOne :=
  qEq_trans (bo1_fAdm_eq4 (by decide) p)
    (RingKit.qRing_eq (fun _ => p) rP3 (rC 1) rfl)

/-- The complementary dark probability vanishes when the admissible fraction is
one. -/
theorem bo1_pDMinus_zero_of_one {n : Nat} {p : RatV3}
    (h : qEq (fAdm n p) qOne) : qEq (pDMinus n p) qZero := by
  unfold pDMinus
  exact qEq_trans (qEq_congr_sub (qEq_refl qOne) h) (qSub_self qOne)

/-- At the fourth rung the dark probability is the fourth power. -/
theorem bo1_pDMinus4 (p : RatV3) : qEq (pDMinus 4 p) (qPow p 4) := by
  have hf : qEq (fAdm 4 p) (qSub qOne (qPow p 4)) :=
    qEq_trans (bo1_fAdm_eq4 (by decide) p)
      (RingKit.qRing_eq (fun _ => p) rP4 (rS (rC 1) (rP (rV 0) 4)) rfl)
  unfold pDMinus
  refine qEq_trans (qEq_congr_sub (qEq_refl qOne) hf) ?_
  exact RingKit.qRing_eq (fun _ => p)
    (rS (rC 1) (rS (rC 1) (rP (rV 0) 4))) (rP (rV 0) 4) rfl

/-- The complement of a share no larger than one is nonnegative. -/
theorem bo1_qSub_one_nonneg {p : RatV3} (hp1 : qLe p qOne) :
    qLe qZero (qSub qOne p) := by
  simp only [qLe, qSub, qAdd, qNeg, qZero, qOne, Int.natCast_one,
    Int.one_mul, Int.mul_one, Int.zero_mul] at hp1 ⊢
  omega

theorem bo1_pDMinus4_pos {p : RatV3} (hp : qLt qZero p) (_hp1 : qLe p qOne) :
    qLt qZero (pDMinus 4 p) := by
  have hpow := bo1_qPow_pos hp 4
  exact (qLt_congr (qEq_refl qZero) (bo1_pDMinus4 p)).mpr hpow

/-- The admissible step expressed as additivity of the dark probability. -/
theorem bo1_pDMinus_step {n : Nat} (h3 : 3 ≤ n) (p : RatV3) :
    qEq (pDMinus (n + 1) p)
      (qAdd (pDMinus n p)
        (qMul (qOfInt (chooseNat n 3))
          (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3))))) := by
  have hs := T_BO_1_1_adm_step n h3 p
  unfold pDMinus
  refine qEq_trans  (qEq_congr_sub (qEq_refl qOne) hs) ?_
  exact RingKit.qRing_eq
    (fun i => if i = 0 then fAdm n p else
      qMul (qOfInt (chooseNat n 3))
        (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3))))
    (rS (rC 1) (rS (rV 0) (rV 1)))
    (rA (rS (rC 1) (rV 0)) (rV 1)) rfl

/-- The dark probability is strictly positive from the fourth rung on. -/
theorem bo1_pDMinus_pos : ∀ n : Nat, 4 ≤ n → ∀ p : RatV3,
    qLt qZero p → qLe p qOne → qLt qZero (pDMinus n p) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn p hp hp1
    by_cases h4 : n + 1 = 4
    · rw [h4]
      exact bo1_pDMinus4_pos hp hp1
    · have hn4 : 4 ≤ n := by omega
      have h3 : 3 ≤ n := by omega
      have hprev := ih hn4 p hp hp1
      have hstep := bo1_pDMinus_step h3 p
      have hc3 : qLe qZero (qOfInt (chooseNat n 3)) := bo1_qOfNat_nonneg _
      have hp4 : qLe qZero (qPow p 4) := qLe_of_qLt _ _ (bo1_qPow_pos hp 4)
      have hq : qLe qZero (qSub qOne p) := bo1_qSub_one_nonneg hp1
      have hqp : qLe qZero (qPow (qSub qOne p) (n - 3)) :=
        bo1_qPow_nonneg hq (n - 3)
      have hT : qLe qZero
          (qMul (qOfInt (chooseNat n 3))
            (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3)))) :=
        qMul_nonneg _ _ hc3 (qMul_nonneg _ _ hp4 hqp)
      have hadd : qLt qZero
          (qAdd (pDMinus n p)
            (qMul (qOfInt (chooseNat n 3))
              (qMul (qPow p 4) (qPow (qSub qOne p) (n - 3))))) :=
        qLt_of_qLt_of_qLe qZero (pDMinus n p) _ hprev (bt2m_qLe_self_add hT)
      exact (qLt_congr (qEq_refl qZero) hstep).mpr hadd

theorem T_BO_1_1_adm_cutoff : T_BO_1_1_adm_cutoff_stmt := by
  constructor
  · intro n hn p
    rcases le3_cases n hn with rfl | rfl | rfl | rfl
    · exact ⟨bo1_fAdm_small0 p, bo1_pDMinus_zero_of_one (bo1_fAdm_small0 p)⟩
    · exact ⟨bo1_fAdm_small1 p, bo1_pDMinus_zero_of_one (bo1_fAdm_small1 p)⟩
    · exact ⟨bo1_fAdm_small2 p, bo1_pDMinus_zero_of_one (bo1_fAdm_small2 p)⟩
    · exact ⟨bo1_fAdm_small3 p, bo1_pDMinus_zero_of_one (bo1_fAdm_small3 p)⟩
  · intro n hn p hp hp1
    exact bo1_pDMinus_pos n hn p hp hp1

/-! ## T.BO.1.1 — the Platonic dark densities -/

/-- Powers preserve equality of shares. -/
theorem bo1_qPow_congr {x y : RatV3} (h : qEq x y) (k : Nat) :
    qEq (qPow x k) (qPow y k) := by
  induction k with
  | zero => exact qEq_refl qOne
  | succ k ih => exact qEq_congr_mul h ih

theorem bo1_one_mul_left (x : RatV3) : qEq (qMul qOne x) x := bt2m_v_one_mul x

theorem bo1_mul_one_left (x : RatV3) : qEq (qMul x qOne) x :=
  qEq_trans (qMul_comm x qOne) (bt2m_v_one_mul x)

theorem bo1_qPow_one (k : Nat) : qEq (qPow qOne k) qOne := by
  induction k with
  | zero => exact qEq_refl qOne
  | succ k ih => exact qEq_trans (qEq_congr_mul (qEq_refl qOne) ih) (bt2m_v_one_mul qOne)

theorem bo1_qSub_one_zero : qEq (qSub qOne qZero) qOne := by decide

/-- A positive exponent of zero is zero. -/
theorem bo1_qPow_zero_pos (k : Nat) : qEq (qPow qZero (k + 1)) qZero :=
  bt2m_qMul_zero_left (qPow qZero k)

/-- A coefficient times a term with a vanishing factor is zero. -/
theorem bo1_mul_zero_left (a b : RatV3) : qEq (qMul a (qMul qZero b)) qZero :=
  qEq_trans (qEq_congr_mul (qEq_refl a) (bt2m_qMul_zero_left b)) (qMul_zero a)

/-- The k-th Pascal term at zero vanishes for every positive k. -/
theorem bo1_binomTerm_zero_pos (n : Nat) {k : Nat} (hk : k ≠ 0) :
    qEq (binomTerm n k qZero) qZero := by
  unfold binomTerm
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    have hz : qEq (qPow qZero (k + 1)) qZero := bo1_qPow_zero_pos k
    refine qEq_trans (qEq_congr_mul (qEq_refl (qOfInt (chooseNat n (k + 1))))
      (qEq_congr_mul hz (qEq_refl _))) ?_
    exact bo1_mul_zero_left _ _

/-- The zero-th Pascal term at zero is the unit. -/
theorem bo1_binomTerm_zero_zero (n : Nat) :
    qEq (binomTerm n 0 qZero) qOne := by
  unfold binomTerm
  have hc : qEq (qOfInt (chooseNat n 0)) qOne := bo1_chooseNat_zero n
  have hq : qEq (qPow (qSub qOne qZero) n) qOne :=
    qEq_trans (bo1_qPow_congr bo1_qSub_one_zero n) (bo1_qPow_one n)
  refine qEq_trans (qEq_congr_mul hc (qEq_congr_mul (qEq_refl qOne) hq)) ?_
  exact qEq_trans (bt2m_v_one_mul (qMul qOne qOne)) (bt2m_v_one_mul qOne)

/-- The admissible fraction at zero is one for every count. -/
theorem bo1_fAdm_zero (deg : Nat) : qEq (fAdm deg qZero) qOne := by
  by_cases hle : deg ≤ 3
  · rcases le3_cases deg hle with rfl | rfl | rfl | rfl
    · exact bo1_fAdm_small0 qZero
    · exact bo1_fAdm_small1 qZero
    · exact bo1_fAdm_small2 qZero
    · exact bo1_fAdm_small3 qZero
  · have h : 3 ≤ deg := by omega
    have hfour := bo1_fAdm_eq4 h qZero
    have h0 : qEq (binomTerm deg 0 qZero) qOne := bo1_binomTerm_zero_zero deg
    have h1 : qEq (binomTerm deg 1 qZero) qZero :=
      bo1_binomTerm_zero_pos deg (by decide)
    have h2 : qEq (binomTerm deg 2 qZero) qZero :=
      bo1_binomTerm_zero_pos deg (by decide)
    have h3 : qEq (binomTerm deg 3 qZero) qZero :=
      bo1_binomTerm_zero_pos deg (by decide)
    have hsum : qEq
        (qAdd (binomTerm deg 0 qZero)
          (qAdd (binomTerm deg 1 qZero)
            (qAdd (binomTerm deg 2 qZero) (binomTerm deg 3 qZero))))
        (qAdd (binomTerm deg 0 qZero) (qAdd qZero (qAdd qZero qZero))) :=
      qEq_congr_add (qEq_refl _)
        (qEq_congr_add h1 (qEq_congr_add h2 h3))
    have hzero : qEq (qAdd qZero (qAdd qZero qZero)) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl qZero) (qZero_add qZero)) (qZero_add qZero)
    have htail : qEq (qAdd (binomTerm deg 0 qZero) (qAdd qZero (qAdd qZero qZero)))
        (binomTerm deg 0 qZero) :=
      qEq_trans (qEq_congr_add (qEq_refl _) hzero) (qAdd_zero _)
    exact qEq_trans hfour (qEq_trans hsum (qEq_trans htail h0))

theorem T_BO_1_1_platonic_dark : T_BO_1_1_platonic_dark_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m p
    unfold polyDarkDensity regDarkDensity
    have hO4 : O 4 = 16 := by decide
    have hcoef : qEq (qOfInt (m * O 4)) (qOfInt (16 * m)) := by
      rw [hO4]
      change qEq (qOfInt ((m : Int) * (16 : Int))) (qOfInt (16 * (m : Int)))
      rw [Int.mul_comm (m : Int) (16 : Int)]
    exact qEq_trans (qEq_congr_mul hcoef (bo1_pDMinus4 p)) (qEq_refl _)
  · intro V deg
    unfold regDarkDensity
    have hpd : qEq (pDMinus deg qZero) qZero :=
      bo1_pDMinus_zero_of_one (bo1_fAdm_zero deg)
    exact qEq_trans (qEq_congr_mul (qEq_refl (qOfInt (V * O deg))) hpd)
      (qMul_zero _)
  · exact ⟨(QB0.qEqB_iff _ _).mp (by decide), (QB0.qEqB_iff _ _).mp (by decide),
      (QB0.qEqB_iff _ _).mp (by decide), (QB0.qEqB_iff _ _).mp (by decide),
      (QB0.qEqB_iff _ _).mp (by decide)⟩
  · exact ⟨(QB0.qEqB_iff _ _).mp (by decide), (QB0.qEqB_iff _ _).mp (by decide),
      (QB0.qEqB_iff _ _).mp (by decide), (QB0.qEqB_iff _ _).mp (by decide),
      (QB0.qEqB_iff _ _).mp (by decide)⟩

/-! ## T.BO.1.2 — the two-fluid vacuum and the ambient pole -/

theorem bo1_cancel_add_right (x y : RatV3) :
    qEq (qAdd (qAdd x y) (qNeg y)) x :=
  RingKit.qRing_eq (fun i => if i = 0 then x else y)
    (rA (rA (rV 0) (rV 1)) (rN (rV 1))) (rV 0) rfl

theorem bo1_eq_sub_of_add {x y z : RatV3} (h : qEq (qAdd x y) z) :
    qEq x (qSub z y) := by
  have h1 : qEq (qAdd (qAdd x y) (qNeg y)) (qAdd z (qNeg y)) :=
    qEq_congr_add h (qEq_refl (qNeg y))
  have h2 : qEq x (qAdd (qAdd x y) (qNeg y)) :=
    qEq_symm (bo1_cancel_add_right x y)
  exact qEq_trans h2 h1

theorem bo1_eq_sub_of_add' {x y z : RatV3} (h : qEq (qAdd x y) z) :
    qEq y (qSub z x) := by
  have hcomm : qEq (qAdd y x) z := qEq_trans (qEq_symm (qAdd_comm x y)) h
  exact bo1_eq_sub_of_add hcomm

theorem bo1_mul_eq_zero_of_pos_right {y c : RatV3} (hc : qLt qZero c)
    (h : qEq (qMul y c) qZero) : qEq y qZero := by
  have hnum : y.num * c.num = 0 := (qEq_zero_iff (qMul y c)).mp h
  have hcnum : c.num ≠ 0 := bt2m_qNe_of_pos hc
  have hy : y.num = 0 := by
    rcases Int.mul_eq_zero.mp hnum with h0 | h0
    · exact h0
    · exact absurd h0 hcnum
  exact (qEq_zero_iff y).mpr hy

theorem bo1_two_mul (x : RatV3) : qEq (qAdd x x) (qMul qTwo x) :=
  RingKit.qRing_eq (fun _ => x) (rA (rV 0) (rV 0)) (rM (rC 2) (rV 0)) rfl

theorem bo1_eq_of_neg_eq {x y : RatV3} (h : qEq (qNeg x) (qNeg y)) : qEq x y := by
  have h1 : qEq (qNeg (qNeg x)) (qNeg (qNeg y)) := qEq_congr_neg h
  exact qEq_trans (qEq_symm (qNeg_neg x)) (qEq_trans h1 (qNeg_neg y))

theorem T_BO_1_2_two_fluid : T_BO_1_2_two_fluid_stmt := by
  refine ⟨by decide, ?_⟩
  intro rhoDp rhoDm rhoVacInv hp hdm hprod
  have hVpos : qLt qZero (rhoVac rhoDp rhoDm) := by
    unfold rhoVac
    exact qLt_congr_left (qAdd_comm rhoDm rhoDp) (bt2m_add_pos hdm hp)
  have hprodpos : qLt qZero (qMul (rhoVac rhoDp rhoDm) rhoVacInv) :=
    (qLt_congr (qEq_refl qZero) (qEq_symm hprod)).mp bt2m_qOne_pos
  have hvpos : qLt qZero rhoVacInv := by
    have hlt : qLt (qMul (rhoVac rhoDp rhoDm) qZero)
        (qMul (rhoVac rhoDp rhoDm) rhoVacInv) :=
      (qLt_congr (qEq_symm (qMul_zero (rhoVac rhoDp rhoDm)))
        (qEq_refl _)).mp hprodpos
    have hlt' : qLt (qMul qZero (rhoVac rhoDp rhoDm))
        (qMul rhoVacInv (rhoVac rhoDp rhoDm)) :=
      (qLt_congr (qMul_comm (rhoVac rhoDp rhoDm) qZero)
        (qMul_comm (rhoVac rhoDp rhoDm) rhoVacInv)).mp hlt
    exact bt2m_qLt_of_mul_right hlt' hVpos
  have hsum : qEq
      (qAdd (xDPlus rhoDp rhoVacInv) (xDMinus rhoDm rhoVacInv)) qOne := by
    unfold xDPlus xDMinus
    exact qEq_trans (qEq_symm (bt2m_qAdd_mul rhoDp rhoDm rhoVacInv)) hprod
  have hpv : qEq (qMul (pVac rhoDp rhoDm) rhoVacInv) (wVac rhoDp rhoVacInv) := by
    unfold pVac wVac xDPlus
    exact bt2m_qMul_neg_left rhoDp rhoVacInv
  have hwneg : qEq (wVac rhoDp rhoVacInv)
      (qAdd (qNeg qOne) (xDMinus rhoDm rhoVacInv)) := by
    have hx : qEq (xDPlus rhoDp rhoVacInv) (qSub qOne (xDMinus rhoDm rhoVacInv)) :=
      bo1_eq_sub_of_add hsum
    unfold wVac
    exact qEq_trans (qEq_congr_neg hx)
      (bo1_neg_sub qOne (xDMinus rhoDm rhoVacInv))
  have hxmin_nonneg : qLe qZero (xDMinus rhoDm rhoVacInv) := by
    unfold xDMinus
    exact qMul_nonneg rhoDm rhoVacInv hdm (qLe_of_qLt _ _ hvpos)
  have hwle : qLe (qNeg qOne) (wVac rhoDp rhoVacInv) := by
    have hxle : qLe (xDPlus rhoDp rhoVacInv) qOne :=
      bt2m_qLe_congr (qEq_refl _) hsum
        (bt2m_qLe_self_add (a := xDPlus rhoDp rhoVacInv) hxmin_nonneg)
    have hn := bt2m_qLe_neg hxle
    exact hn
  have hxpos : qLt qZero (xDPlus rhoDp rhoVacInv) := by
    unfold xDPlus
    exact qb1_qMul_pos hp hvpos
  have hwlt : qLt (wVac rhoDp rhoVacInv) qZero := by
    have h := bt2_qNeg_lt_neg (a := qZero) (b := xDPlus rhoDp rhoVacInv) hxpos
    exact (qLt_congr (qEq_refl (qNeg (xDPlus rhoDp rhoVacInv)))
      bt2_qNeg_zero).mp h
  have hsum0 : qEq (qMul (rhoVac rhoDp rhoDm) rhoVacInv)
      (qAdd (qMul rhoDp rhoVacInv) (qMul rhoDm rhoVacInv)) :=
    bt2m_qAdd_mul rhoDp rhoDm rhoVacInv
  have hab : qEq (qAdd (qMul rhoDp rhoVacInv) (qMul rhoDm rhoVacInv)) qOne :=
    qEq_trans (qEq_symm hsum0) hprod
  have hzero_iff : qEq (wVac rhoDp rhoVacInv) (qNeg qOne) ↔ qEq rhoDm qZero := by
    constructor
    · intro h
      have hav : qEq (qMul rhoDp rhoVacInv) qOne := bo1_eq_of_neg_eq h
      have hbv : qEq (qMul rhoDm rhoVacInv) qZero :=
        bo1_eq_zero_of_add_eq hab hav
      exact bo1_mul_eq_zero_of_pos_right hvpos hbv
    · intro hb
      have hV : qEq (rhoVac rhoDp rhoDm) rhoDp := by
        unfold rhoVac
        exact qAdd_zero_of_qEq (a := rhoDp) hb
      have hmul : qEq (qMul (rhoVac rhoDp rhoDm) rhoVacInv)
          (qMul rhoDp rhoVacInv) :=
        qEq_congr_mul hV (qEq_refl rhoVacInv)
      have hav : qEq (qMul rhoDp rhoVacInv) qOne :=
        qEq_trans (qEq_symm hmul) hprod
      unfold wVac
      exact qEq_congr_neg hav
  have hhalf_iff : qEq (wVac rhoDp rhoVacInv) (qNeg qHalf) ↔
      qEq rhoDm rhoDp := by
    constructor
    · intro h
      have hav : qEq (qMul rhoDp rhoVacInv) qHalf := bo1_eq_of_neg_eq h
      have hbvsub : qEq (qMul rhoDm rhoVacInv)
          (qSub qOne (qMul rhoDp rhoVacInv)) := bo1_eq_sub_of_add' hab
      have hsubeq : qEq (qSub qOne (qMul rhoDp rhoVacInv))
          (qSub qOne qHalf) :=
        qEq_congr_sub (qEq_refl qOne) hav
      have hsubhalf : qEq (qSub qOne qHalf) qHalf := by decide
      have hbv : qEq (qMul rhoDm rhoVacInv) qHalf :=
        qEq_trans hbvsub (qEq_trans hsubeq hsubhalf)
      have hmul : qEq (qMul rhoDm rhoVacInv) (qMul rhoDp rhoVacInv) :=
        qEq_trans hbv (qEq_symm hav)
      exact bo1_qEq_of_mul_eq hvpos hmul
    · intro hba
      have hV : qEq (rhoVac rhoDp rhoDm) (qMul qTwo rhoDp) := by
        unfold rhoVac
        exact qEq_trans (qEq_congr_add (qEq_refl rhoDp) hba)
          (bo1_two_mul rhoDp)
      have hmul2a : qEq (qMul (qMul qTwo rhoDp) rhoVacInv) qOne :=
        qEq_trans (qEq_symm (qEq_congr_mul hV (qEq_refl rhoVacInv))) hprod
      have h2av : qEq (qMul qTwo (qMul rhoDp rhoVacInv)) qOne :=
        qEq_trans (qEq_symm (qMul_assoc qTwo rhoDp rhoVacInv)) hmul2a
      have hleft : qEq
          (qMul qHalf (qMul qTwo (qMul rhoDp rhoVacInv)))
          (qMul rhoDp rhoVacInv) := by
        refine qEq_trans (qEq_symm (qMul_assoc qHalf qTwo
          (qMul rhoDp rhoVacInv))) ?_
        exact qEq_trans (qEq_congr_mul (by decide : qEq (qMul qHalf qTwo) qOne)
          (qEq_refl _)) (bt2m_v_one_mul _)
      have hmul := qEq_congr_mul (qEq_refl qHalf) h2av
      have hright : qEq (qMul qHalf qOne) qHalf := bo1_mul_one_left qHalf
      have hav : qEq (qMul rhoDp rhoVacInv) qHalf :=
        qEq_trans (qEq_symm hleft) (qEq_trans hmul hright)
      unfold wVac
      exact qEq_congr_neg hav
  have hdouble : qEq (wVac rhoDp rhoVacInv) (qNeg qHalf) →
      qEq (rhoVac rhoDp rhoDm) (qMul qTwo rhoDp) := by
    intro h
    have hav : qEq (qMul rhoDp rhoVacInv) qHalf := bo1_eq_of_neg_eq h
    have h2av : qEq (qMul qTwo (qMul rhoDp rhoVacInv)) qOne :=
      qEq_trans (qEq_congr_mul (qEq_refl qTwo) hav)
        (by decide : qEq (qMul qTwo qHalf) qOne)
    have hV2 : qEq (qMul (rhoVac rhoDp rhoDm) rhoVacInv)
        (qMul qTwo (qMul rhoDp rhoVacInv)) :=
      qEq_trans hprod (qEq_symm h2av)
    have hV2' : qEq (qMul (rhoVac rhoDp rhoDm) rhoVacInv)
        (qMul (qMul qTwo rhoDp) rhoVacInv) :=
      qEq_trans hV2 (qEq_symm (qMul_assoc qTwo rhoDp rhoVacInv))
    exact bo1_qEq_of_mul_eq hvpos hV2'
  exact ⟨hsum, hpv, hwneg, hwle, hwlt, hzero_iff, hhalf_iff, hdouble⟩

/-! ## T.BO.1.4 — the Z_2-graded supertrace -/

theorem bo1_gSub_congr {a a' b b' : GaussianRat}
    (h1 : gEq a a') (h2 : gEq b b') : gEq (gSub a b) (gSub a' b') :=
  bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

theorem bo1_gAdd_zero_l (z : GaussianRat) : gEq (gAdd gZero z) z := bt3_gAdd_zero_l z
theorem bo1_gAdd_zero_r (z : GaussianRat) : gEq (gAdd z gZero) z := bt3_gAdd_zero_r z

theorem bo1_gMul_zero_l2 (a b : GaussianRat) (h : gEq a gZero) :
    gEq (gMul a b) gZero :=
  bt3_gEq_trans (bt3_gMul_congr h (bt3_gEq_refl b)) (bt3_gMul_zero_l b)

theorem bo1_gMul_zero_r2 (a b : GaussianRat) (h : gEq b gZero) :
    gEq (gMul a b) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl a) h) (bt3_gMul_zero_r a)

theorem bo1_gAdd_eq_left_zero {a b : GaussianRat} (h : gEq b gZero) :
    gEq (gAdd a b) a :=
  bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl a) h) (bt3_gAdd_zero_r a)

theorem bo1_gAdd_eq_right_zero {a b : GaussianRat} (h : gEq a gZero) :
    gEq (gAdd a b) b :=
  bt3_gEq_trans (bt3_gAdd_congr h (bt3_gEq_refl b)) (bt3_gAdd_zero_l b)

/-- A four-term Gaussian sum whose last two terms vanish. -/
theorem bo1_gadd4_first (t0 t1 t2 t3 : GaussianRat)
    (h2 : gEq t2 gZero) (h3 : gEq t3 gZero) :
    gEq (gAdd t0 (gAdd t1 (gAdd t2 (gAdd t3 gZero)))) (gAdd t0 t1) := by
  have h3z : gEq (gAdd t3 gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_r t3) h3
  have h2z : gEq (gAdd t2 (gAdd t3 gZero)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl t2) h3z)
      (bt3_gEq_trans (bt3_gAdd_zero_r t2) h2)
  have h1z : gEq (gAdd t1 (gAdd t2 (gAdd t3 gZero))) t1 :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl t1) h2z) (bt3_gAdd_zero_r t1)
  exact bt3_gAdd_congr (bt3_gEq_refl t0) h1z

/-- A four-term Gaussian sum whose first two terms vanish. -/
theorem bo1_gadd4_last (t0 t1 t2 t3 : GaussianRat)
    (h0 : gEq t0 gZero) (h1 : gEq t1 gZero) :
    gEq (gAdd t0 (gAdd t1 (gAdd t2 (gAdd t3 gZero))))
      (gAdd t2 t3) := by
  have htail : gEq (gAdd t2 (gAdd t3 gZero)) (gAdd t2 t3) :=
    bt3_gAdd_congr (bt3_gEq_refl t2) (bt3_gAdd_zero_r t3)
  have h1z : gEq (gAdd t1 (gAdd t2 (gAdd t3 gZero)))
      (gAdd t2 (gAdd t3 gZero)) :=
    bt3_gEq_trans (bt3_gAdd_congr h1 (bt3_gEq_refl _)) (bt3_gAdd_zero_l _)
  have h0z : gEq (gAdd t0 (gAdd t1 (gAdd t2 (gAdd t3 gZero))))
      (gAdd t1 (gAdd t2 (gAdd t3 gZero))) :=
    bt3_gEq_trans (bt3_gAdd_congr h0 (bt3_gEq_refl _)) (bt3_gAdd_zero_l _)
  exact bt3_gEq_trans h0z (bt3_gEq_trans h1z htail)

/-- A four-term Gaussian sum whose four terms vanish. -/
theorem bo1_gadd4_none (t0 t1 t2 t3 : GaussianRat)
    (h0 : gEq t0 gZero) (h1 : gEq t1 gZero)
    (h2 : gEq t2 gZero) (h3 : gEq t3 gZero) :
    gEq (gAdd t0 (gAdd t1 (gAdd t2 (gAdd t3 gZero)))) gZero := by
  have h3z : gEq (gAdd t3 gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_zero_r t3) h3
  have h2z : gEq (gAdd t2 (gAdd t3 gZero)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl t2) h3z)
      (bt3_gEq_trans (bt3_gAdd_zero_r t2) h2)
  have h1z : gEq (gAdd t1 (gAdd t2 (gAdd t3 gZero))) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl t1) h2z)
      (bt3_gEq_trans (bt3_gAdd_zero_r t1) h1)
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl t0) h1z)
    (bt3_gEq_trans (bt3_gAdd_zero_r t0) h0)

theorem bo1_grading_00 : gEq (gradingMat4 0 0) gOne := by decide
theorem bo1_grading_11 : gEq (gradingMat4 1 1) gOne := by decide
theorem bo1_grading_22 : gEq (gradingMat4 2 2) (gNeg gOne) := by decide
theorem bo1_grading_33 : gEq (gradingMat4 3 3) (gNeg gOne) := by decide

theorem bo1_grading_off (i j : Fin 4) (h : i ≠ j) :
    gEq (gradingMat4 i j) gZero := by
  unfold gradingMat4
  split
  · next heq => exact absurd heq h
  · exact bt3_gEq_refl gZero

theorem bo1_grading_left_0 (M : Mat4) :
    gEq (mMul gradingMat4 M 0 0) (M 0 0) := by
  rw [bt3_mMul_expand]
  have h1 : gEq (gMul (gradingMat4 0 1) (M 1 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 0 1 (by decide))
  have h2 : gEq (gMul (gradingMat4 0 2) (M 2 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 0 2 (by decide))
  have h3 : gEq (gMul (gradingMat4 0 3) (M 3 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 0 3 (by decide))
  have hz : gEq (gAdd (gMul (gradingMat4 0 0) (M 0 0))
      (gMul (gradingMat4 0 1) (M 1 0))) (gMul (gradingMat4 0 0) (M 0 0)) :=
    bo1_gAdd_eq_left_zero h1
  have h0 : gEq (gMul (gradingMat4 0 0) (M 0 0)) (M 0 0) :=
    bt3_gEq_trans (bt3_gMul_congr bo1_grading_00 (bt3_gEq_refl _))
      (bt3_gMul_one_l _)
  refine bt3_gEq_trans (bo1_gadd4_first _ _ _ _ h2 h3) ?_
  exact bt3_gEq_trans hz h0

theorem bo1_grading_left_1 (M : Mat4) :
    gEq (mMul gradingMat4 M 1 1) (M 1 1) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (gradingMat4 1 0) (M 0 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 1 0 (by decide))
  have h2 : gEq (gMul (gradingMat4 1 2) (M 2 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 1 2 (by decide))
  have h3 : gEq (gMul (gradingMat4 1 3) (M 3 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 1 3 (by decide))
  have hz : gEq (gAdd (gMul (gradingMat4 1 0) (M 0 1))
      (gMul (gradingMat4 1 1) (M 1 1))) (gMul (gradingMat4 1 1) (M 1 1)) :=
    bo1_gAdd_eq_right_zero h0
  have h1 : gEq (gMul (gradingMat4 1 1) (M 1 1)) (M 1 1) :=
    bt3_gEq_trans (bt3_gMul_congr bo1_grading_11 (bt3_gEq_refl _))
      (bt3_gMul_one_l _)
  refine bt3_gEq_trans (bo1_gadd4_first _ _ _ _ h2 h3) ?_
  exact bt3_gEq_trans hz h1

theorem bo1_grading_left_2 (M : Mat4) :
    gEq (mMul gradingMat4 M 2 2) (gNeg (M 2 2)) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (gradingMat4 2 0) (M 0 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 2 0 (by decide))
  have h1 : gEq (gMul (gradingMat4 2 1) (M 1 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 2 1 (by decide))
  have h3 : gEq (gMul (gradingMat4 2 3) (M 3 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 2 3 (by decide))
  have hz : gEq (gAdd (gMul (gradingMat4 2 2) (M 2 2))
      (gMul (gradingMat4 2 3) (M 3 2))) (gMul (gradingMat4 2 2) (M 2 2)) :=
    bo1_gAdd_eq_left_zero h3
  have h2 : gEq (gMul (gradingMat4 2 2) (M 2 2)) (gNeg (M 2 2)) :=
    bt3_gEq_trans (bt3_gMul_congr bo1_grading_22 (bt3_gEq_refl _))
      (bt3_gMul_neg_one_l _)
  refine bt3_gEq_trans (bo1_gadd4_last _ _ _ _ h0 h1) ?_
  exact bt3_gEq_trans hz h2

theorem bo1_grading_left_3 (M : Mat4) :
    gEq (mMul gradingMat4 M 3 3) (gNeg (M 3 3)) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (gradingMat4 3 0) (M 0 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 3 0 (by decide))
  have h1 : gEq (gMul (gradingMat4 3 1) (M 1 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 3 1 (by decide))
  have h2 : gEq (gMul (gradingMat4 3 2) (M 2 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (bo1_grading_off 3 2 (by decide))
  have hz : gEq (gAdd (gMul (gradingMat4 3 2) (M 2 3))
      (gMul (gradingMat4 3 3) (M 3 3))) (gMul (gradingMat4 3 3) (M 3 3)) :=
    bo1_gAdd_eq_right_zero h2
  have h3 : gEq (gMul (gradingMat4 3 3) (M 3 3)) (gNeg (M 3 3)) :=
    bt3_gEq_trans (bt3_gMul_congr bo1_grading_33 (bt3_gEq_refl _))
      (bt3_gMul_neg_one_l _)
  refine bt3_gEq_trans (bo1_gadd4_last _ _ _ _ h0 h1) ?_
  exact bt3_gEq_trans hz h3

theorem bo1_str4_add (A B : Mat4) :
    gEq (str4 (mAdd A B)) (gAdd (str4 A) (str4 B)) := by
  unfold str4 mAdd
  exact RingKit.gRing_eq
    (fun i => if i = 0 then A 0 0 else if i = 1 then A 1 1 else
      if i = 2 then A 2 2 else if i = 3 then A 3 3 else
      if i = 4 then B 0 0 else if i = 5 then B 1 1 else
      if i = 6 then B 2 2 else B 3 3)
    (rS (rA (rA (rV 0) (rV 4)) (rA (rV 1) (rV 5)))
      (rA (rA (rV 2) (rV 6)) (rA (rV 3) (rV 7))))
    (rA (rS (rA (rV 0) (rV 1)) (rA (rV 2) (rV 3)))
      (rS (rA (rV 4) (rV 5)) (rA (rV 6) (rV 7)))) rfl

theorem bo1_str4_sub (A B : Mat4) :
    gEq (str4 (mSub A B)) (gSub (str4 A) (str4 B)) := by
  unfold str4 mSub
  exact RingKit.gRing_eq
    (fun i => if i = 0 then A 0 0 else if i = 1 then A 1 1 else
      if i = 2 then A 2 2 else if i = 3 then A 3 3 else
      if i = 4 then B 0 0 else if i = 5 then B 1 1 else
      if i = 6 then B 2 2 else B 3 3)
    (rS (rA (rS (rV 0) (rV 4)) (rS (rV 1) (rV 5)))
      (rA (rS (rV 2) (rV 6)) (rS (rV 3) (rV 7))))
    (rS (rS (rA (rV 0) (rV 1)) (rA (rV 2) (rV 3)))
      (rS (rA (rV 4) (rV 5)) (rA (rV 6) (rV 7)))) rfl

theorem bo1_str4_zero_of_diag (M : Mat4)
    (h0 : gEq (M 0 0) gZero) (h1 : gEq (M 1 1) gZero)
    (h2 : gEq (M 2 2) gZero) (h3 : gEq (M 3 3) gZero) :
    gEq (str4 M) gZero := by
  unfold str4
  have hA : gEq (gAdd (M 0 0) (M 1 1)) (gAdd gZero gZero) :=
    bt3_gAdd_congr h0 h1
  have hB : gEq (gAdd (M 2 2) (M 3 3)) (gAdd gZero gZero) :=
    bt3_gAdd_congr h2 h3
  have hs : gEq (gSub (gAdd (M 0 0) (M 1 1)) (gAdd (M 2 2) (M 3 3)))
      (gSub (gAdd gZero gZero) (gAdd gZero gZero)) :=
    bo1_gSub_congr hA hB
  refine bt3_gEq_trans hs ?_
  have hz : gEq (gAdd gZero gZero) gZero := bt3_gAdd_zero_l gZero
  exact bt3_gEq_trans (bo1_gSub_congr hz hz) (bt3_gSub_self gZero)

theorem bo1_gSub_zero_of_eq {a b : GaussianRat} (h : gEq a b) :
    gEq (gSub a b) gZero :=
  bt3_gEq_trans (bo1_gSub_congr (bt3_gEq_refl a) (bt3_gEq_symm h)) (bt3_gSub_self a)

theorem bo1_gAdd_neg_left (z : GaussianRat) :
    gEq (gAdd (gNeg z) z) gZero :=
  RingKit.gRing_eq (fun _ => z) (rA (rN (rV 0)) (rV 0)) (rC 0) rfl

/-! ## T.BO.1.2 — the ambient pole -/

theorem bo1_omegaSq_nonneg {eps : RatV3} (h1 : qLe eps qQuarter) :
    qLe qZero (omegaSq eps) := by
  simp only [qLe, omegaSq, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour, qQuarter,
    Int.natCast_one, Int.one_mul, Int.mul_one, Int.zero_mul] at h1 ⊢
  omega

theorem bo1_omegaSq_le_one {eps : RatV3} (h0 : qLe qZero eps) :
    qLe (omegaSq eps) qOne := by
  simp only [qLe, omegaSq, qSub, qAdd, qNeg, qMul, qOne, qZero, qFour,
    Int.natCast_one, Int.one_mul, Int.mul_one, Int.zero_mul] at h0 ⊢
  omega

theorem T_BO_1_2_ambient_pole : T_BO_1_2_ambient_pole_stmt := by
  intro theta0 htheta
  have htheta_nonneg : qLe qZero theta0 := qLe_of_qLt _ _ htheta
  refine ⟨?_, ?_, ?_⟩
  · unfold thetaStar
    exact qEq_trans (qEq_congr_mul qb1_omegaSq_zero (qEq_refl theta0))
      (bt2m_v_one_mul theta0)
  · intro eps h0 h1
    have hω0 : qLe qZero (omegaSq eps) := bo1_omegaSq_nonneg h1
    have hω1 : qLe (omegaSq eps) qOne := bo1_omegaSq_le_one h0
    constructor
    · unfold thetaStar
      exact qMul_nonneg (omegaSq eps) theta0 hω0 htheta_nonneg
    · unfold thetaStar
      have hm := bt2m_qLe_mul_right hω1 htheta_nonneg
      exact bt2m_qLe_congr (qEq_refl _) (bt2m_v_one_mul theta0) hm
  · intro eps h0 h1
    have hωpos : qLt qZero (omegaSq eps) := qb2_omegaSq_pos h1
    have hωlt : qLt (omegaSq eps) qOne := qb2_omegaSq_lt_one h0
    constructor
    · unfold thetaStar
      exact qb1_qMul_pos hωpos htheta
    · unfold thetaStar
      have hm := bt2_qMul_lt_mul_right_pos hωlt htheta
      exact (qLt_congr (qEq_refl _) (bt2m_v_one_mul theta0)).mp hm

theorem bo1_gSub_zero_zero : gEq (gSub gZero gZero) gZero := bt3_gSub_self gZero

theorem bo1_even_mul_00 (X Y : Mat4) (hX : IsEvenMat4 X) :
    gEq (mMul X Y 0 0)
      (gAdd (gMul (X 0 0) (Y 0 0)) (gMul (X 0 1) (Y 1 0))) := by
  rw [bt3_mMul_expand]
  have h2 : gEq (gMul (X 0 2) (Y 2 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 0 2 (by decide))
  have h3 : gEq (gMul (X 0 3) (Y 3 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 0 3 (by decide))
  exact bo1_gadd4_first _ _ _ _ h2 h3

theorem bo1_even_mul_11 (X Y : Mat4) (hX : IsEvenMat4 X) :
    gEq (mMul X Y 1 1)
      (gAdd (gMul (X 1 0) (Y 0 1)) (gMul (X 1 1) (Y 1 1))) := by
  rw [bt3_mMul_expand]
  have h2 : gEq (gMul (X 1 2) (Y 2 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 1 2 (by decide))
  have h3 : gEq (gMul (X 1 3) (Y 3 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 1 3 (by decide))
  exact bo1_gadd4_first _ _ _ _ h2 h3

theorem bo1_even_mul_22 (X Y : Mat4) (hX : IsEvenMat4 X) :
    gEq (mMul X Y 2 2)
      (gAdd (gMul (X 2 2) (Y 2 2)) (gMul (X 2 3) (Y 3 2))) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (X 2 0) (Y 0 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 2 0 (by decide))
  have h1 : gEq (gMul (X 2 1) (Y 1 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 2 1 (by decide))
  exact bo1_gadd4_last _ _ _ _ h0 h1

theorem bo1_even_mul_33 (X Y : Mat4) (hX : IsEvenMat4 X) :
    gEq (mMul X Y 3 3)
      (gAdd (gMul (X 3 2) (Y 2 3)) (gMul (X 3 3) (Y 3 3))) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (X 3 0) (Y 0 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 3 0 (by decide))
  have h1 : gEq (gMul (X 3 1) (Y 1 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 3 1 (by decide))
  exact bo1_gadd4_last _ _ _ _ h0 h1

theorem bo1_odd_mul_00 (X Y : Mat4) (hX : IsOddMat4 X) :
    gEq (mMul X Y 0 0)
      (gAdd (gMul (X 0 2) (Y 2 0)) (gMul (X 0 3) (Y 3 0))) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (X 0 0) (Y 0 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 0 0 (by decide))
  have h1 : gEq (gMul (X 0 1) (Y 1 0)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 0 1 (by decide))
  exact bo1_gadd4_last _ _ _ _ h0 h1

theorem bo1_odd_mul_11 (X Y : Mat4) (hX : IsOddMat4 X) :
    gEq (mMul X Y 1 1)
      (gAdd (gMul (X 1 2) (Y 2 1)) (gMul (X 1 3) (Y 3 1))) := by
  rw [bt3_mMul_expand]
  have h0 : gEq (gMul (X 1 0) (Y 0 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 1 0 (by decide))
  have h1 : gEq (gMul (X 1 1) (Y 1 1)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 1 1 (by decide))
  exact bo1_gadd4_last _ _ _ _ h0 h1

theorem bo1_odd_mul_22 (X Y : Mat4) (hX : IsOddMat4 X) :
    gEq (mMul X Y 2 2)
      (gAdd (gMul (X 2 0) (Y 0 2)) (gMul (X 2 1) (Y 1 2))) := by
  rw [bt3_mMul_expand]
  have h2 : gEq (gMul (X 2 2) (Y 2 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 2 2 (by decide))
  have h3 : gEq (gMul (X 2 3) (Y 3 2)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 2 3 (by decide))
  exact bo1_gadd4_first _ _ _ _ h2 h3

theorem bo1_odd_mul_33 (X Y : Mat4) (hX : IsOddMat4 X) :
    gEq (mMul X Y 3 3)
      (gAdd (gMul (X 3 0) (Y 0 3)) (gMul (X 3 1) (Y 1 3))) := by
  rw [bt3_mMul_expand]
  have h2 : gEq (gMul (X 3 2) (Y 2 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 3 2 (by decide))
  have h3 : gEq (gMul (X 3 3) (Y 3 3)) gZero :=
    bo1_gMul_zero_l2 _ _ (hX 3 3 (by decide))
  exact bo1_gadd4_first _ _ _ _ h2 h3

theorem bo1_even_odd_mul_00 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul X Y 0 0) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_r2 _ _ (hY 0 0 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 1 0 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 0 2 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 0 3 (by decide)))

theorem bo1_even_odd_mul_11 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul X Y 1 1) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_r2 _ _ (hY 0 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 1 1 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 1 2 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 1 3 (by decide)))

theorem bo1_even_odd_mul_22 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul X Y 2 2) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_l2 _ _ (hX 2 0 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 2 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 2 2 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 3 2 (by decide)))

theorem bo1_even_odd_mul_33 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul X Y 3 3) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_l2 _ _ (hX 3 0 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hX 3 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 2 3 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hY 3 3 (by decide)))

theorem bo1_odd_even_mul_00 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul Y X 0 0) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_l2 _ _ (hY 0 0 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 0 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 2 0 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 3 0 (by decide)))

theorem bo1_odd_even_mul_11 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul Y X 1 1) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_l2 _ _ (hY 1 0 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 1 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 2 1 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 3 1 (by decide)))

theorem bo1_odd_even_mul_22 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul Y X 2 2) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_r2 _ _ (hX 0 2 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 1 2 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 2 2 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 2 3 (by decide)))

theorem bo1_odd_even_mul_33 (X Y : Mat4) (hX : IsEvenMat4 X) (hY : IsOddMat4 Y) :
    gEq (mMul Y X 3 3) gZero := by
  rw [bt3_mMul_expand]
  exact bo1_gadd4_none _ _ _ _
    (bo1_gMul_zero_r2 _ _ (hX 0 3 (by decide)))
    (bo1_gMul_zero_r2 _ _ (hX 1 3 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 3 2 (by decide)))
    (bo1_gMul_zero_l2 _ _ (hY 3 3 (by decide)))

@[reducible] def rEvenEvenL : RingKit.RExpr :=
  rS (rA (rA (rM (rV 0) (rV 8)) (rM (rV 1) (rV 10)))
        (rA (rM (rV 2) (rV 9)) (rM (rV 3) (rV 11))))
    (rA (rA (rM (rV 4) (rV 12)) (rM (rV 5) (rV 14)))
        (rA (rM (rV 6) (rV 13)) (rM (rV 7) (rV 15))))

@[reducible] def rEvenEvenR : RingKit.RExpr :=
  rS (rA (rA (rM (rV 8) (rV 0)) (rM (rV 9) (rV 2)))
        (rA (rM (rV 10) (rV 1)) (rM (rV 11) (rV 3))))
    (rA (rA (rM (rV 12) (rV 4)) (rM (rV 13) (rV 6)))
        (rA (rM (rV 14) (rV 5)) (rM (rV 15) (rV 7))))

@[reducible] def rOddOddL : RingKit.RExpr :=
  rS (rA (rA (rM (rV 0) (rV 12)) (rM (rV 1) (rV 14)))
        (rA (rM (rV 2) (rV 13)) (rM (rV 3) (rV 15))))
    (rA (rA (rM (rV 4) (rV 8)) (rM (rV 5) (rV 10)))
        (rA (rM (rV 6) (rV 9)) (rM (rV 7) (rV 11))))

@[reducible] def rOddOddR : RingKit.RExpr :=
  rS (rA (rA (rM (rV 8) (rV 4)) (rM (rV 9) (rV 6)))
        (rA (rM (rV 10) (rV 5)) (rM (rV 11) (rV 7))))
    (rA (rA (rM (rV 12) (rV 0)) (rM (rV 13) (rV 2)))
        (rA (rM (rV 14) (rV 1)) (rM (rV 15) (rV 3))))

theorem T_BO_1_4_supertrace : T_BO_1_4_supertrace_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    have htr : gEq (tr4 (mMul gradingMat4 M))
        (gAdd (M 0 0) (gAdd (M 1 1) (gAdd (gNeg (M 2 2))
          (gAdd (gNeg (M 3 3)) gZero)))) := by
      rw [bt3_tr4_expand]
      exact bt3_gAdd_congr (bo1_grading_left_0 M)
        (bt3_gAdd_congr (bo1_grading_left_1 M)
          (bt3_gAdd_congr (bo1_grading_left_2 M)
            (bt3_gAdd_congr (bo1_grading_left_3 M) (bt3_gEq_refl gZero))))
    have hring : gEq
        (gSub (gAdd (M 0 0) (M 1 1)) (gAdd (M 2 2) (M 3 3)))
        (gAdd (M 0 0) (gAdd (M 1 1) (gAdd (gNeg (M 2 2))
          (gAdd (gNeg (M 3 3)) gZero)))) :=
      RingKit.gRing_eq
        (fun i => if i = 0 then M 0 0 else if i = 1 then M 1 1 else
          if i = 2 then M 2 2 else M 3 3)
        (rS (rA (rV 0) (rV 1)) (rA (rV 2) (rV 3)))
        (rA (rV 0) (rA (rV 1) (rA (rN (rV 2)) (rA (rN (rV 3)) (rC 0))))) rfl
    unfold str4
    exact bt3_gEq_trans hring (bt3_gEq_symm htr)
  · unfold str4 I4 mOne
    decide
  · unfold str4 gradingMat4
    decide
  · intro X Y hX hY
    have h00x := bo1_even_mul_00 X Y hX
    have h11x := bo1_even_mul_11 X Y hX
    have h22x := bo1_even_mul_22 X Y hX
    have h33x := bo1_even_mul_33 X Y hX
    have h00y := bo1_even_mul_00 Y X hY
    have h11y := bo1_even_mul_11 Y X hY
    have h22y := bo1_even_mul_22 Y X hY
    have h33y := bo1_even_mul_33 Y X hY
    have hAx : gEq (gAdd (mMul X Y 0 0) (mMul X Y 1 1))
        (gAdd (gAdd (gMul (X 0 0) (Y 0 0)) (gMul (X 0 1) (Y 1 0)))
          (gAdd (gMul (X 1 0) (Y 0 1)) (gMul (X 1 1) (Y 1 1)))) :=
      bt3_gAdd_congr h00x h11x
    have hBx : gEq (gAdd (mMul X Y 2 2) (mMul X Y 3 3))
        (gAdd (gAdd (gMul (X 2 2) (Y 2 2)) (gMul (X 2 3) (Y 3 2)))
          (gAdd (gMul (X 3 2) (Y 2 3)) (gMul (X 3 3) (Y 3 3)))) :=
      bt3_gAdd_congr h22x h33x
    have hAy : gEq (gAdd (mMul Y X 0 0) (mMul Y X 1 1))
        (gAdd (gAdd (gMul (Y 0 0) (X 0 0)) (gMul (Y 0 1) (X 1 0)))
          (gAdd (gMul (Y 1 0) (X 0 1)) (gMul (Y 1 1) (X 1 1)))) :=
      bt3_gAdd_congr h00y h11y
    have hBy : gEq (gAdd (mMul Y X 2 2) (mMul Y X 3 3))
        (gAdd (gAdd (gMul (Y 2 2) (X 2 2)) (gMul (Y 2 3) (X 3 2)))
          (gAdd (gMul (Y 3 2) (X 2 3)) (gMul (Y 3 3) (X 3 3)))) :=
      bt3_gAdd_congr h22y h33y
    have hstrX : gEq (str4 (mMul X Y))
        (gSub
          (gAdd (gAdd (gMul (X 0 0) (Y 0 0)) (gMul (X 0 1) (Y 1 0)))
            (gAdd (gMul (X 1 0) (Y 0 1)) (gMul (X 1 1) (Y 1 1))))
          (gAdd (gAdd (gMul (X 2 2) (Y 2 2)) (gMul (X 2 3) (Y 3 2)))
            (gAdd (gMul (X 3 2) (Y 2 3)) (gMul (X 3 3) (Y 3 3))))) := by
      unfold str4
      exact bo1_gSub_congr hAx hBx
    have hstrY : gEq (str4 (mMul Y X))
        (gSub
          (gAdd (gAdd (gMul (Y 0 0) (X 0 0)) (gMul (Y 0 1) (X 1 0)))
            (gAdd (gMul (Y 1 0) (X 0 1)) (gMul (Y 1 1) (X 1 1))))
          (gAdd (gAdd (gMul (Y 2 2) (X 2 2)) (gMul (Y 2 3) (X 3 2)))
            (gAdd (gMul (Y 3 2) (X 2 3)) (gMul (Y 3 3) (X 3 3))))) := by
      unfold str4
      exact bo1_gSub_congr hAy hBy
    have hring : gEq
        (gSub
          (gAdd (gAdd (gMul (X 0 0) (Y 0 0)) (gMul (X 0 1) (Y 1 0)))
            (gAdd (gMul (X 1 0) (Y 0 1)) (gMul (X 1 1) (Y 1 1))))
          (gAdd (gAdd (gMul (X 2 2) (Y 2 2)) (gMul (X 2 3) (Y 3 2)))
            (gAdd (gMul (X 3 2) (Y 2 3)) (gMul (X 3 3) (Y 3 3)))))
        (gSub
          (gAdd (gAdd (gMul (Y 0 0) (X 0 0)) (gMul (Y 0 1) (X 1 0)))
            (gAdd (gMul (Y 1 0) (X 0 1)) (gMul (Y 1 1) (X 1 1))))
          (gAdd (gAdd (gMul (Y 2 2) (X 2 2)) (gMul (Y 2 3) (X 3 2)))
            (gAdd (gMul (Y 3 2) (X 2 3)) (gMul (Y 3 3) (X 3 3))))) :=
      RingKit.gRing_eq
        (fun i => if i = 0 then X 0 0 else if i = 1 then X 0 1 else
          if i = 2 then X 1 0 else if i = 3 then X 1 1 else
          if i = 4 then X 2 2 else if i = 5 then X 2 3 else
          if i = 6 then X 3 2 else if i = 7 then X 3 3 else
          if i = 8 then Y 0 0 else if i = 9 then Y 0 1 else
          if i = 10 then Y 1 0 else if i = 11 then Y 1 1 else
          if i = 12 then Y 2 2 else if i = 13 then Y 2 3 else
          if i = 14 then Y 3 2 else Y 3 3)
        rEvenEvenL rEvenEvenR rfl
    have hEq : gEq (str4 (mMul X Y)) (str4 (mMul Y X)) :=
      bt3_gEq_trans hstrX (bt3_gEq_trans hring (bt3_gEq_symm hstrY))
    have hsub : gEq (str4 (superComm4 false false X Y))
        (gSub (str4 (mMul X Y)) (str4 (mMul Y X))) := by
      unfold superComm4
      exact bo1_str4_sub (mMul X Y) (mMul Y X)
    exact ⟨hEq, bt3_gEq_trans hsub (bo1_gSub_zero_of_eq hEq)⟩
  · intro X Y hX hY
    have hxy : gEq (str4 (mMul X Y)) gZero :=
      bo1_str4_zero_of_diag (mMul X Y)
        (bo1_even_odd_mul_00 X Y hX hY)
        (bo1_even_odd_mul_11 X Y hX hY)
        (bo1_even_odd_mul_22 X Y hX hY)
        (bo1_even_odd_mul_33 X Y hX hY)
    have hyx : gEq (str4 (mMul Y X)) gZero :=
      bo1_str4_zero_of_diag (mMul Y X)
        (bo1_odd_even_mul_00 X Y hX hY)
        (bo1_odd_even_mul_11 X Y hX hY)
        (bo1_odd_even_mul_22 X Y hX hY)
        (bo1_odd_even_mul_33 X Y hX hY)
    have hsub1 : gEq (str4 (superComm4 false true X Y))
        (gSub (str4 (mMul X Y)) (str4 (mMul Y X))) := by
      unfold superComm4
      exact bo1_str4_sub (mMul X Y) (mMul Y X)
    have h0a : gEq (str4 (superComm4 false true X Y)) gZero :=
      bt3_gEq_trans hsub1
        (bt3_gEq_trans (bo1_gSub_congr hxy hyx) bo1_gSub_zero_zero)
    have hsub2 : gEq (str4 (superComm4 true false Y X))
        (gSub (str4 (mMul Y X)) (str4 (mMul X Y))) := by
      unfold superComm4
      exact bo1_str4_sub (mMul Y X) (mMul X Y)
    have h0b : gEq (str4 (superComm4 true false Y X)) gZero :=
      bt3_gEq_trans hsub2
        (bt3_gEq_trans (bo1_gSub_congr hyx hxy) bo1_gSub_zero_zero)
    exact ⟨hxy, hyx, h0a, h0b⟩
  · intro X Y hX hY
    have h00x := bo1_odd_mul_00 X Y hX
    have h11x := bo1_odd_mul_11 X Y hX
    have h22x := bo1_odd_mul_22 X Y hX
    have h33x := bo1_odd_mul_33 X Y hX
    have h00y := bo1_odd_mul_00 Y X hY
    have h11y := bo1_odd_mul_11 Y X hY
    have h22y := bo1_odd_mul_22 Y X hY
    have h33y := bo1_odd_mul_33 Y X hY
    have hAx : gEq (gAdd (mMul X Y 0 0) (mMul X Y 1 1))
        (gAdd (gAdd (gMul (X 0 2) (Y 2 0)) (gMul (X 0 3) (Y 3 0)))
          (gAdd (gMul (X 1 2) (Y 2 1)) (gMul (X 1 3) (Y 3 1)))) :=
      bt3_gAdd_congr h00x h11x
    have hBx : gEq (gAdd (mMul X Y 2 2) (mMul X Y 3 3))
        (gAdd (gAdd (gMul (X 2 0) (Y 0 2)) (gMul (X 2 1) (Y 1 2)))
          (gAdd (gMul (X 3 0) (Y 0 3)) (gMul (X 3 1) (Y 1 3)))) :=
      bt3_gAdd_congr h22x h33x
    have hAy : gEq (gAdd (mMul Y X 0 0) (mMul Y X 1 1))
        (gAdd (gAdd (gMul (Y 0 2) (X 2 0)) (gMul (Y 0 3) (X 3 0)))
          (gAdd (gMul (Y 1 2) (X 2 1)) (gMul (Y 1 3) (X 3 1)))) :=
      bt3_gAdd_congr h00y h11y
    have hBy : gEq (gAdd (mMul Y X 2 2) (mMul Y X 3 3))
        (gAdd (gAdd (gMul (Y 2 0) (X 0 2)) (gMul (Y 2 1) (X 1 2)))
          (gAdd (gMul (Y 3 0) (X 0 3)) (gMul (Y 3 1) (X 1 3)))) :=
      bt3_gAdd_congr h22y h33y
    have hstrX : gEq (str4 (mMul X Y))
        (gSub
          (gAdd (gAdd (gMul (X 0 2) (Y 2 0)) (gMul (X 0 3) (Y 3 0)))
            (gAdd (gMul (X 1 2) (Y 2 1)) (gMul (X 1 3) (Y 3 1))))
          (gAdd (gAdd (gMul (X 2 0) (Y 0 2)) (gMul (X 2 1) (Y 1 2)))
            (gAdd (gMul (X 3 0) (Y 0 3)) (gMul (X 3 1) (Y 1 3))))) := by
      unfold str4
      exact bo1_gSub_congr hAx hBx
    have hstrY : gEq (str4 (mMul Y X))
        (gSub
          (gAdd (gAdd (gMul (Y 0 2) (X 2 0)) (gMul (Y 0 3) (X 3 0)))
            (gAdd (gMul (Y 1 2) (X 2 1)) (gMul (Y 1 3) (X 3 1))))
          (gAdd (gAdd (gMul (Y 2 0) (X 0 2)) (gMul (Y 2 1) (X 1 2)))
            (gAdd (gMul (Y 3 0) (X 0 3)) (gMul (Y 3 1) (X 1 3))))) := by
      unfold str4
      exact bo1_gSub_congr hAy hBy
    have hring : gEq
        (gSub
          (gAdd (gAdd (gMul (X 0 2) (Y 2 0)) (gMul (X 0 3) (Y 3 0)))
            (gAdd (gMul (X 1 2) (Y 2 1)) (gMul (X 1 3) (Y 3 1))))
          (gAdd (gAdd (gMul (X 2 0) (Y 0 2)) (gMul (X 2 1) (Y 1 2)))
            (gAdd (gMul (X 3 0) (Y 0 3)) (gMul (X 3 1) (Y 1 3)))))
        (gNeg
          (gSub
            (gAdd (gAdd (gMul (Y 0 2) (X 2 0)) (gMul (Y 0 3) (X 3 0)))
              (gAdd (gMul (Y 1 2) (X 2 1)) (gMul (Y 1 3) (X 3 1))))
            (gAdd (gAdd (gMul (Y 2 0) (X 0 2)) (gMul (Y 2 1) (X 1 2)))
              (gAdd (gMul (Y 3 0) (X 0 3)) (gMul (Y 3 1) (X 1 3)))))) :=
      RingKit.gRing_eq
        (fun i => if i = 0 then X 0 2 else if i = 1 then X 0 3 else
          if i = 2 then X 1 2 else if i = 3 then X 1 3 else
          if i = 4 then X 2 0 else if i = 5 then X 2 1 else
          if i = 6 then X 3 0 else if i = 7 then X 3 1 else
          if i = 8 then Y 0 2 else if i = 9 then Y 0 3 else
          if i = 10 then Y 1 2 else if i = 11 then Y 1 3 else
          if i = 12 then Y 2 0 else if i = 13 then Y 2 1 else
          if i = 14 then Y 3 0 else Y 3 1)
        rOddOddL (rN rOddOddR) rfl
    have hEqNeg : gEq (str4 (mMul X Y)) (gNeg (str4 (mMul Y X))) :=
      bt3_gEq_trans hstrX
        (bt3_gEq_trans hring (bt3_gNeg_congr (bt3_gEq_symm hstrY)))
    have hadd : gEq (str4 (superComm4 true true X Y))
        (gAdd (str4 (mMul X Y)) (str4 (mMul Y X))) := by
      unfold superComm4
      exact bo1_str4_add (mMul X Y) (mMul Y X)
    exact ⟨hEqNeg, bt3_gEq_trans hadd
      (bt3_gEq_trans (bt3_gAdd_congr hEqNeg (bt3_gEq_refl (str4 (mMul Y X))))
        (bo1_gAdd_neg_left (str4 (mMul Y X))))⟩

end BO1

end Qubiticks
