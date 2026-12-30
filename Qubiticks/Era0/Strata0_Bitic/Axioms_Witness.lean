import Qubiticks.Era0.Strata0_Bitic.BT0_Ledger_Proofs

/-!
Era 0 • Strata 0 (Bitic) — Axioms A.1..A.6 — WITNESS.

Non-degenerate models over Nat satisfying A.1–A.6: modelA registers the even
quanta 2k at tick k+1 while the odd quanta stay in the open future forever;
modelB registers the quanta 4k at tick k+1. Plus the proved A.2 bit facts.
Proof discipline: cases / rfl / rw / decide / structural induction only.
-/

namespace Qubiticks

namespace A2

theorem xor_comm (a b : Bit) : xor_comm_stmt a b := by
  have hall : ∀ a' b' : Bit, xorBit a' b' = xorBit b' a' := by
    intro a' b'
    cases a' <;> cases b' <;> decide
  exact hall a b

theorem xor_assoc (a b c : Bit) : xor_assoc_stmt a b c := by
  have hall : ∀ a' b' c' : Bit, xorBit (xorBit a' b') c' = xorBit a' (xorBit b' c') := by
    intro a' b' c'
    cases a' <;> cases b' <;> cases c' <;> decide
  exact hall a b c

theorem xor_self (a : Bit) : xor_self_stmt a := by
  have hall : ∀ a' : Bit, xorBit a' a' = zero := by
    intro a'
    cases a' <;> decide
  exact hall a

theorem xor_zero (a : Bit) : xor_zero_stmt a := by
  have hall : ∀ a' : Bit, xorBit zero a' = a' := by
    intro a'
    cases a' <;> decide
  exact hall a

theorem sigma_zero : sigma_zero_stmt := by
  have h : sigma (zero : Bit) = 1 := by decide
  exact h

theorem sigma_one : sigma_one_stmt := by
  have h : sigma (one : Bit) = -1 := by decide
  exact h

theorem sigma_hom (a b : Bit) : sigma_hom_stmt a b := by
  have hall : ∀ a' b' : Bit, sigma (xorBit a' b') = sigma a' * sigma b' := by
    intro a' b'
    cases a' <;> cases b' <;> decide
  exact hall a b

theorem sigma_ne_zero (a : Bit) : sigma_ne_zero_stmt a := by
  have hall : ∀ a' : Bit, sigma a' ≠ 0 := by
    intro a'
    cases a' <;> decide
  exact hall a

theorem bits_distinct : bits_distinct_stmt := by
  have h : (zero : Bit) ≠ one := by decide
  exact h

end A2

namespace Witness

-- parity / quarter classification by structural recursion (no Nat.mod, no quotient)
def evenQ : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => evenQ n

def halfQ : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfQ n + 1

def quadQ : Nat → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => false
  | n + 4 => quadQ n

def qidx : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => qidx n + 1

def worldNat : Universe Nat :=
  { K := fun _ => true, K_whole := fun _ => rfl }

-- the tick registration maps: R t x is true at the tick x is meant to register
def regA (t x : Nat) : Bool := evenQ x && (halfQ x == t)

def regB (t x : Nat) : Bool := quadQ x && (qidx x == t)

-- the cumulative ledgers; the A.3 step law holds definitionally for these
def LA : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, x => LA t x || regA t x

def LB : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, x => LB t x || regB t x

theorem LA_L0 : ∀ x, LA 0 x = false := fun _ => rfl

theorem LB_L0 : ∀ x, LB 0 x = false := fun _ => rfl

theorem LA_step : ∀ t x,
    LA (t + 1) x = symmDiff (LA t) (inter (regA t) (Future (fun _ => true) LA t)) x := by
  intro t x
  cases t with
  | zero =>
      change (false || regA 0 x) = (false != (regA 0 x && (true != false)))
      cases h : regA 0 x <;> rfl
  | succ k =>
      change (LA (k + 1) x || regA (k + 1) x) =
        (LA (k + 1) x != (regA (k + 1) x && (true != LA (k + 1) x)))
      cases h1 : LA (k + 1) x <;> cases h2 : regA (k + 1) x <;> rfl

theorem LB_step : ∀ t x,
    LB (t + 1) x = symmDiff (LB t) (inter (regB t) (Future (fun _ => true) LB t)) x := by
  intro t x
  cases t with
  | zero =>
      change (false || regB 0 x) = (false != (regB 0 x && (true != false)))
      cases h : regB 0 x <;> rfl
  | succ k =>
      change (LB (k + 1) x || regB (k + 1) x) =
        (LB (k + 1) x != (regB (k + 1) x && (true != LB (k + 1) x)))
      cases h1 : LB (k + 1) x <;> cases h2 : regB (k + 1) x <;> rfl

-- quantum 1 is odd / not a multiple of four: it never enters either ledger
theorem LA_one_false : ∀ t, LA t 1 = false := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
      change (LA k 1 || regA k 1) = false
      rw [ih]
      rfl

theorem LB_one_false : ∀ t, LB t 1 = false := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
      change (LB k 1 || regB k 1) = false
      rw [ih]
      rfl

theorem LA_one_open : ¬ TotalLedger LA 1 := by
  rintro ⟨t, ht⟩
  rw [LA_one_false t] at ht
  exact (by decide : ¬ (false = true)) ht

theorem LB_one_open : ¬ TotalLedger LB 1 := by
  rintro ⟨t, ht⟩
  rw [LB_one_false t] at ht
  exact (by decide : ¬ (false = true)) ht

def ledgerA : Ledger Nat (fun _ => true) :=
  { L := LA, R := regA, L0 := LA_L0, step := LA_step }

def ledgerB : Ledger Nat (fun _ => true) :=
  { L := LB, R := regB, L0 := LB_L0, step := LB_step }

def modelA : LedgerModel :=
  { Ω := Nat,
    world := worldNat,
    ledger := ledgerA,
    firstReg := first_registration_of_ledger worldNat ledgerA,
    top := { open_top := ⟨1, ⟨rfl, LA_one_open⟩⟩ } }

def modelB : LedgerModel :=
  { Ω := Nat,
    world := worldNat,
    ledger := ledgerB,
    firstReg := first_registration_of_ledger worldNat ledgerB,
    top := { open_top := ⟨1, ⟨rfl, LB_one_open⟩⟩ } }

end Witness

theorem A6_two_models : A6_two_models_stmt := by
  unfold A6_two_models_stmt
  refine ⟨Witness.modelA, Witness.modelB, ?_⟩
  intro h
  injection h with hΩ hworld hledger
  have hledL := congrArg (fun l : Ledger Nat (fun _ => true) => l.L) hledger
  have hx := congrFun (congrFun hledL 2) 4
  have hL : Witness.LA 2 4 = false := by decide
  have hR : Witness.LB 2 4 = true := by decide
  have hx' : Witness.LA 2 4 = Witness.LB 2 4 := hx
  rw [hL, hR] at hx'
  exact (by decide : ¬ (false = true)) hx'

theorem A6_satisfiable : Nonempty LedgerModel := ⟨Witness.modelA⟩

end Qubiticks
