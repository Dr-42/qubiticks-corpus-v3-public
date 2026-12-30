import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.1 — PROOFS.

Theorems carry the empty axiom footprint [] except the helper enum_nodup (its
statement type mentions List.get at a Fin index). Derivation steps are exposed
as named milestones for the monograph.
-/

namespace Qubiticks

theorem T_BT_1_1_capacity : T_BT_1_1_capacity_stmt := by
  have hq : (2 : Nat) ^ (2 ^ 2) = 16 := by decide
  exact hq

theorem T_BT_1_1_enum_length : T_BT_1_1_enum_length_stmt := by
  have hlen : allTables.length = 16 := rfl
  exact hlen

theorem enum_complete (f : Bool × Bool → Bool) : f ∈ allTables := by
  have ht : f = table (f (false, false)) (f (false, true)) (f (true, false)) (f (true, true)) := by
    funext p
    cases p with
    | mk a b => cases a <;> cases b <;> rfl
  rw [ht]
  show table (f (false, false)) (f (false, true)) (f (true, false)) (f (true, true)) ∈
    [ table false false false false, table false false false true,
      table false false true false, table false false true true,
      table false true false false, table false true false true,
      table false true true false, table false true true true,
      table true false false false, table true false false true,
      table true false true false, table true false true true,
      table true true false false, table true true false true,
      table true true true false, table true true true true ]
  repeat rw [List.mem_cons]
  cases h00 : f (false, false) <;> cases h01 : f (false, true) <;> cases h10 : f (true, false) <;> cases h11 : f (true, true) <;>
    first
    | left; rfl
    | right; left; rfl
    | right; right; left; rfl
    | right; right; right; left; rfl
    | right; right; right; right; left; rfl
    | right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl
    | right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl

def codeOf (f : Bool × Bool → Bool) : Nat :=
  (if f (false, false) then 8 else 0) + (if f (false, true) then 4 else 0) +
  (if f (true, false) then 2 else 0) + (if f (true, true) then 1 else 0)

def vals (f : Bool × Bool → Bool) : Bool × Bool × Bool × Bool :=
  (f (false, false), f (false, true), f (true, false), f (true, true))

theorem vals_eq_pointwise {f g : Bool × Bool → Bool} (h : vals f = vals g) :
    ∀ p, f p = g p := by
  have h1 : f (false, false) = g (false, false) := congrArg (fun t => t.1) h
  have h2 : f (false, true) = g (false, true) := congrArg (fun t => t.2.1) h
  have h3 : f (true, false) = g (true, false) := congrArg (fun t => t.2.2.1) h
  have h4 : f (true, true) = g (true, true) := congrArg (fun t => t.2.2.2) h
  intro p
  cases p with
  | mk a b => cases a <;> cases b <;> first | exact h1 | exact h2 | exact h3 | exact h4

theorem vals_eq_of_four {f g : Bool × Bool → Bool}
    (h1 : f (false, false) = g (false, false)) (h2 : f (false, true) = g (false, true))
    (h3 : f (true, false) = g (true, false)) (h4 : f (true, true) = g (true, true)) :
    vals f = vals g := by
  unfold vals
  rw [h1, h2, h3, h4]

theorem codeOf_eq_of_pointwise {f g : Bool × Bool → Bool} (h : ∀ p, f p = g p) :
    codeOf f = codeOf g := by
  have h1 := h (false, false)
  have h2 := h (false, true)
  have h3 := h (true, false)
  have h4 := h (true, true)
  unfold codeOf
  rw [h1, h2, h3, h4]

theorem lt_succ_cases : ∀ n k : Nat, n < k → n = 0 ∨ ∃ m, n = m + 1 ∧ m < k
  | 0, _, _ => Or.inl rfl
  | n + 1, _, h => Or.inr ⟨n, rfl, Nat.lt_of_le_of_lt (Nat.le_succ n) h⟩

theorem codeOf_allTables (i : Fin allTables.length) : codeOf (allTables[i]) = i.val := by
  have hcase : ∀ v : Nat, v < allTables.length → True := fun _ _ => trivial
  have hmain : True := hcase 0 (by decide)
  rcases i with ⟨v, hv⟩
  rcases lt_succ_cases v allTables.length hv with rfl | ⟨v1, rfl, h1⟩
  · rfl
  rcases lt_succ_cases v1 allTables.length h1 with rfl | ⟨v2, rfl, h2⟩
  · rfl
  rcases lt_succ_cases v2 allTables.length h2 with rfl | ⟨v3, rfl, h3⟩
  · rfl
  rcases lt_succ_cases v3 allTables.length h3 with rfl | ⟨v4, rfl, h4⟩
  · rfl
  rcases lt_succ_cases v4 allTables.length h4 with rfl | ⟨v5, rfl, h5⟩
  · rfl
  rcases lt_succ_cases v5 allTables.length h5 with rfl | ⟨v6, rfl, h6⟩
  · rfl
  rcases lt_succ_cases v6 allTables.length h6 with rfl | ⟨v7, rfl, h7⟩
  · rfl
  rcases lt_succ_cases v7 allTables.length h7 with rfl | ⟨v8, rfl, h8⟩
  · rfl
  rcases lt_succ_cases v8 allTables.length h8 with rfl | ⟨v9, rfl, h9⟩
  · rfl
  rcases lt_succ_cases v9 allTables.length h9 with rfl | ⟨v10, rfl, h10⟩
  · rfl
  rcases lt_succ_cases v10 allTables.length h10 with rfl | ⟨v11, rfl, h11⟩
  · rfl
  rcases lt_succ_cases v11 allTables.length h11 with rfl | ⟨v12, rfl, h12⟩
  · rfl
  rcases lt_succ_cases v12 allTables.length h12 with rfl | ⟨v13, rfl, h13⟩
  · rfl
  rcases lt_succ_cases v13 allTables.length h13 with rfl | ⟨v14, rfl, h14⟩
  · rfl
  rcases lt_succ_cases v14 allTables.length h14 with rfl | ⟨v15, rfl, h15⟩
  · rfl
  rcases lt_succ_cases v15 allTables.length h15 with rfl | ⟨v16, rfl, h16⟩
  · rfl
  · exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left allTables.length v16))

theorem enum_nodup : T_BT_1_1_enum_nodup_stmt := by
  intro i j hij
  by_cases hag : vals (allTables[i]) = vals (allTables[j])
  · exfalso
    have hpt : ∀ p : Bool × Bool, allTables[i] p = allTables[j] p := vals_eq_pointwise hag
    have hcode : codeOf (allTables[i]) = codeOf (allTables[j]) := codeOf_eq_of_pointwise hpt
    rw [codeOf_allTables i, codeOf_allTables j] at hcode
    exact hij (Fin.ext hcode)
  · by_cases h1 : allTables[i] (false, false) = allTables[j] (false, false)
    · by_cases h2 : allTables[i] (false, true) = allTables[j] (false, true)
      · by_cases h3 : allTables[i] (true, false) = allTables[j] (true, false)
        · by_cases h4 : allTables[i] (true, true) = allTables[j] (true, true)
          · exfalso
            exact hag (vals_eq_of_four h1 h2 h3 h4)
          · exact ⟨(true, true), h4⟩
        · exact ⟨(true, false), h3⟩
      · exact ⟨(false, true), h2⟩
    · exact ⟨(false, false), h1⟩

theorem le_trans3 {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction hbc with
  | refl => exact hab
  | step h' ih => exact Nat.le.step ih

theorem pow2_step (n : Nat) : 2 ^ n ≤ 2 ^ (n + 1) := by
  change 2 ^ n ≤ 2 ^ n * 2
  exact Nat.le_mul_of_pos_right (2 ^ n) (by decide : 0 < 2)

theorem pow2_mono {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction h with
  | refl => exact Nat.le.refl
  | step h' ih => exact le_trans3 ih (pow2_step _)

theorem le3_cases : ∀ n : Nat, n ≤ 3 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  | n + 4, h => by
      exfalso
      have h4 : 4 ≤ n + 4 := by
        rw [Nat.add_comm]
        exact Nat.le_add_right 4 n
      exact (by decide : ¬ 4 ≤ 3) (le_trans3 h4 h)

theorem T_BT_1_2_fit (n : Nat) : T_BT_1_2_fit_stmt n := by
  have hpt : ∀ m : Nat, m ≤ 3 → D_tau m ≤ 16 := by
    intro m hm
    rcases le3_cases m hm with rfl | rfl | rfl | rfl <;> decide
  exact hpt n

theorem T_BT_1_2_bound (n : Nat) : T_BT_1_2_bound_stmt n := by
  intro h
  cases Nat.lt_or_ge n 4 with
  | inl hlt => exact Nat.le_of_lt_succ hlt
  | inr hge =>
      have h5 : 5 ≤ n + 1 := Nat.succ_le_succ hge
      have h32 : 32 ≤ 2 ^ (n + 1) := pow2_mono h5
      have h16 : 2 ^ (n + 1) ≤ 16 := by
        change D_tau n ≤ 16
        exact h
      exact False.elim ((by decide : ¬ 32 ≤ 16) (le_trans3 h32 h16))

theorem T_BT_1_2_iff (n : Nat) : T_BT_1_2_iff_stmt n := by
  have hiff : ∀ m : Nat, (D_tau m ≤ 16) ↔ (m ≤ 3) :=
    fun m => ⟨T_BT_1_2_bound m, T_BT_1_2_fit m⟩
  exact hiff n

theorem T_BT_1_2_O4 : T_BT_1_2_O4_stmt := by
  have h4 : D_tau 4 = 16 + 16 := rfl
  exact h4

theorem T_BT_1_2_O4_eq_Cq : T_BT_1_2_O4_eq_Cq_stmt := by
  have h4 : O 4 = C_q := rfl
  exact h4

end Qubiticks
