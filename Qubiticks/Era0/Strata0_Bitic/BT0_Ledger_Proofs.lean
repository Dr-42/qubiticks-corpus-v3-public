import Qubiticks.Era0.Strata0_Bitic.BT0_Ledger_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.0 — PROOFS.

Every theorem exposes its derivation as named milestones (have steps) whose
propositional types are the mathematical steps; the monograph renders those
types through the Expr-to-Typst renderer, never the tactic text.
-/

namespace Qubiticks

theorem T_BT_0_1_sd_empty_left {Ω : Type} (a : Ω → Bool) :
    T_BT_0_1_sd_empty_left_stmt a := by
  have hpt : ∀ x, symmDiff (empty Ω) a x = a x := by
    intro x
    change (false != a x) = a x
    cases h : a x <;> decide
  exact hpt

theorem T_BT_0_1_sd_empty_right {Ω : Type} (a : Ω → Bool) :
    T_BT_0_1_sd_empty_right_stmt a := by
  have hpt : ∀ x, symmDiff a (empty Ω) x = a x := by
    intro x
    change (a x != false) = a x
    cases h : a x <;> decide
  exact hpt

theorem T_BT_0_1_sd_comm {Ω : Type} (a b : Ω → Bool) :
    T_BT_0_1_sd_comm_stmt a b := by
  have hpt : ∀ x, symmDiff a b x = symmDiff b a x := by
    intro x
    change (a x != b x) = (b x != a x)
    cases h1 : a x <;> cases h2 : b x <;> decide
  exact hpt

theorem T_BT_0_1_sd_assoc {Ω : Type} (a b c : Ω → Bool) :
    T_BT_0_1_sd_assoc_stmt a b c := by
  have hpt : ∀ x, symmDiff (symmDiff a b) c x = symmDiff a (symmDiff b c) x := by
    intro x
    change ((a x != b x) != c x) = (a x != (b x != c x))
    cases h1 : a x <;> cases h2 : b x <;> cases h3 : c x <;> decide
  exact hpt

theorem T_BT_0_1_sd_self {Ω : Type} (a : Ω → Bool) :
    T_BT_0_1_sd_self_stmt a := by
  have hpt : ∀ x, symmDiff a a x = false := by
    intro x
    change (a x != a x) = false
    cases h : a x <;> decide
  exact hpt

theorem T_BT_0_1_inter_comm {Ω : Type} (a b : Ω → Bool) :
    T_BT_0_1_inter_comm_stmt a b := by
  have hpt : ∀ x, inter a b x = inter b a x := by
    intro x
    change (a x && b x) = (b x && a x)
    cases h1 : a x <;> cases h2 : b x <;> decide
  exact hpt

theorem T_BT_0_1_inter_empty {Ω : Type} (a : Ω → Bool) :
    T_BT_0_1_inter_empty_stmt a := by
  have hpt : ∀ x, inter a (empty Ω) x = false := by
    intro x
    change (a x && false) = false
    cases h : a x <;> decide
  exact hpt

-- cumulativity is derived from the A.3 step law, never assumed
theorem T_BT_0_1_ledger_monotone {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) :
    T_BT_0_1_ledger_monotone_stmt u h t := by
  have hstep : ∀ x, h.L (t + 1) x = symmDiff (h.L t) (inter (h.R t) (Future u.K h.L t)) x :=
    fun x => h.step t x
  have hunfold : ∀ x, h.L (t + 1) x = (h.L t x != (h.R t x && (u.K x != h.L t x))) := by
    intro x
    rw [hstep x]
    rfl
  intro x hx
  rw [hunfold x, hx, u.K_whole x]
  cases hb : h.R t x <;> decide

theorem T_BT_0_1_ledger_bounded {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) :
    T_BT_0_1_ledger_bounded_stmt u h t := by
  have hb : ∀ x, h.L t x = true → u.K x = true := fun x _ => u.K_whole x
  exact hb

theorem T_BT_0_1_present_disjoint {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) :
    T_BT_0_1_present_disjoint_stmt u h t := by
  have hpt : ∀ x, inter (h.L t) (Future u.K h.L t) x = false := by
    intro x
    change (h.L t x && (u.K x != h.L t x)) = false
    cases hk : u.K x with
    | false =>
        exfalso
        exact (by decide : ¬ (false = true)) (Eq.trans (Eq.symm hk) (u.K_whole x))
    | true =>
        cases hl : h.L t x <;> decide
  exact hpt

theorem T_BT_0_1_present_cover {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) :
    T_BT_0_1_present_cover_stmt u h t := by
  have hpt : ∀ x, union (h.L t) (Future u.K h.L t) x = u.K x := by
    intro x
    change (h.L t x || (u.K x != h.L t x)) = u.K x
    cases hk : u.K x with
    | false =>
        exfalso
        exact (by decide : ¬ (false = true)) (Eq.trans (Eq.symm hk) (u.K_whole x))
    | true =>
        cases hl : h.L t x <;> decide
  exact hpt

theorem T_BT_0_1_future_antitone {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) :
    T_BT_0_1_future_antitone_stmt u h t := by
  intro x hx
  change (u.K x != h.L (t + 1) x) = true at hx
  change (u.K x != h.L t x) = true
  rw [u.K_whole x] at hx ⊢
  cases hb : h.L t x with
  | false => rfl
  | true =>
      exfalso
      have h2 : h.L (t + 1) x = true := T_BT_0_1_ledger_monotone u h t x hb
      rw [h2] at hx
      exact (by decide : ¬ (true != true) = true) hx

-- upward propagation of registration (helper; constructive)
theorem ledger_le_trans {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) {s t : Nat}
    (hst : s ≤ t) : ∀ x, h.L s x = true → h.L t x = true := by
  induction hst with
  | refl => intro x hx; exact hx
  | step hst ih => intro x hx; exact T_BT_0_1_ledger_monotone u h _ x (ih x hx)

-- the first tick at which a registered quantum appears (helper; constructive)
theorem ledger_first_exists {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (x : Ω) :
    ∀ t, h.L t x = true → ∃ m, m ≤ t ∧ h.L m x = true ∧ ∀ k, k < m → h.L k x = false := by
  intro t
  induction t with
  | zero =>
      intro hx
      exact absurd (Eq.trans (Eq.symm (h.L0 x)) hx) (by decide : ¬ (false = true))
  | succ t ih =>
      intro hx
      by_cases ht : h.L t x = true
      · rcases ih ht with ⟨m, hmle, hmtrue, hmmin⟩
        exact ⟨m, Nat.le_trans hmle (Nat.le_succ t), hmtrue, hmmin⟩
      · refine ⟨t + 1, Nat.le.refl, hx, ?_⟩
        intro k hk
        have hkt : k ≤ t := Nat.le_of_lt_succ hk
        cases hkL : h.L k x with
        | false => rfl
        | true => exact absurd (ledger_le_trans u h hkt x hkL) ht

-- A.4 derived from A.3: unique first registration follows from the step law
theorem first_registration_of_ledger {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) :
    FirstRegistration Ω u.K h.L := by
  refine ⟨?_⟩
  intro x hx
  rcases hx with ⟨t, ht⟩
  rcases ledger_first_exists u h x t ht with ⟨m, hmle, hmtrue, hmmin⟩
  have hmne : m ≠ 0 := by
    intro h0
    rw [h0] at hmtrue
    exact absurd (Eq.trans (Eq.symm (h.L0 x)) hmtrue) (by decide : ¬ (false = true))
  rcases Nat.exists_eq_succ_of_ne_zero hmne with ⟨j, hj⟩
  have hj' : j + 1 = m := Eq.symm hj
  have hjm : j < m := by rw [← hj']; exact Nat.lt_succ_self j
  have hLj : h.L (j + 1) x = true := by rw [hj']; exact hmtrue
  refine ⟨j, ⟨?_, ?_⟩, ?_⟩
  · intro hjtrue
    rw [hmmin j hjm] at hjtrue
    exact (by decide : ¬ (false = true)) hjtrue
  · exact hLj
  · intro t' ht'
    rcases ht' with ⟨ht'1, ht'2⟩
    have hle : m ≤ t' + 1 := by
      cases Nat.lt_or_ge (t' + 1) m with
      | inl hlt => exact absurd ht'2 (by rw [hmmin (t' + 1) hlt]; decide)
      | inr hge => exact hge
    have hltm : t' < m := by
      cases Nat.lt_or_ge t' m with
      | inl h => exact h
      | inr hge => exact absurd (ledger_le_trans u h hge x hmtrue) ht'1
    have heq : t' + 1 = m := Nat.le_antisymm (Nat.succ_le_of_lt hltm) hle
    exact Nat.succ.inj (Eq.trans heq (Eq.symm hj'))

-- T.BT.0.2 degree census
theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
      calc
        (a + (m + 1)) * c = (a + m + 1) * c := by rw [← Nat.add_assoc]
        _ = (a + m) * c + c := by rw [Nat.succ_mul]
        _ = a * c + m * c + c := by rw [ih]
        _ = a * c + (m * c + c) := by rw [Nat.add_assoc]
        _ = a * c + (m + 1) * c := by rw [Nat.succ_mul]

theorem mul_assoc' (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ k ih =>
      calc
        ((k + 1) * b) * c = (k * b + b) * c := by rw [Nat.succ_mul]
        _ = (k * b) * c + b * c := by rw [add_mul']
        _ = k * (b * c) + b * c := by rw [ih]
        _ = (k + 1) * (b * c) := by rw [Nat.succ_mul]

theorem shift_sum (k X : Nat) : k * X + (k + 2) * X = (k + 1) * (X * 2) := by
  calc
    k * X + (k + 2) * X = (k + (k + 2)) * X := by rw [← add_mul']
    _ = (k + k + 2) * X := by rw [← Nat.add_assoc]
    _ = (2 * k + 2) * X := by congr 1; rw [← Nat.two_mul]
    _ = (k * 2 + 2) * X := by congr 1; rw [Nat.mul_comm]
    _ = ((k + 1) * 2) * X := by congr 1; rw [Nat.succ_mul]
    _ = (k + 1) * (X * 2) := by rw [mul_assoc']; rw [Nat.mul_comm X 2]

theorem T_BT_0_2_census (n : Nat) : T_BT_0_2_census_stmt n := by
  have hbase : S_Xi 0 = 0 * 2 ^ (0 + 1) := by
    change S_Xi 0 = 0 * 2 ^ (0 + 1)
    rw [Nat.zero_mul]
    rfl
  have hstep : ∀ k, S_Xi (k + 1) = S_Xi k + (k + 2) * 2 ^ (k + 1) := by
    intro k
    change (S_Xi k + summand (k + 1)) = S_Xi k + (k + 2) * 2 ^ (k + 1)
    rfl
  have hclose : ∀ k, S_Xi k = k * 2 ^ (k + 1) →
      S_Xi k + (k + 2) * 2 ^ (k + 1) = (k + 1) * 2 ^ ((k + 1) + 1) := by
    intro k hk
    rw [hk]
    change k * 2 ^ (k + 1) + (k + 2) * 2 ^ (k + 1) = (k + 1) * (2 ^ (k + 1) * 2)
    exact shift_sum k (2 ^ (k + 1))
  induction n with
  | zero => exact hbase
  | succ k ih =>
      change S_Xi (k + 1) = (k + 1) * 2 ^ ((k + 1) + 1)
      rw [hstep k]
      exact hclose k ih

end Qubiticks
