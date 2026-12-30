import Challenge_Era0.S02

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 3, generated from Qubiticks/Era0/Strata0_Bitic/BT1_Capacity_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 0 (Bitic) — T.BT.1 — SPEC (definitions, structures, statements).

Statements avoid Nat truncated subtraction (no bare minus in identities): the
overflow is stated additively. Locked by spec.sha256; proofs live in
BT1_Capacity_Proofs.lean.
-/

namespace Qubiticks

/-!
@block T.BT.1.1 | Pair-Channel Capacity | Theorem | Math
@stmt cal(T) = (cal(T)_w)_(w in bb(B)^4) ; C_q = 2^(2^2) = 16 ; abs(cal(T)) = 16 ; forall f : bb(B) times bb(B) -> bb(B) : f in cal(T) ; forall i, j in tau : i < 16 ==> j < 16 ==> i != j ==> exists p : cal(T)_i (p) != cal(T)_j (p)
@math The pair-channel capacity of the bitic universe is the number of Boolean functions on two bits, C_q = 2^{2^2}: the sixteen truth-table channels are enumerated in lexicographic order, every Boolean function of two bits occurs in the enumeration (upper bound) and distinct positions carry tables that differ at some pair (lower bound), which pins the cardinality at 16 = C_q. Only the distinctness claim is a helper rather than a zero-axiom theorem, because its statement refers to list entries at an index typed by the list length, whose compiled form carries {propext, Quot.sound}.
@phys Two quanta jointly carry sixteen distinct pair-channels; the ledger algebra fits exactly one universe of sixteen channels.
@proof abs(bb(B) times bb(B)) = 4 ; abs(bb(B)^(bb(B) times bb(B))) = 2^4 ; C_q = 2^(2^2) | [A.2]
@proof 2^4 = 2^(2 dot.c 2) = 2^(2^2) = C_q = 16 | [A.2]
@proof cal(T) = (cal(T)_w)_(w in bb(B)^4) ; abs(bb(B)^4) = 2^4 ==> abs(cal(T)) = 16 | [A.2]
@proof f = cal(T)_(f(0,0), f(0,1), f(1,0), f(1,1)) ; (f(0,0), f(0,1), f(1,0), f(1,1)) in bb(B)^4 ==> f in cal(T) | [A.2]
@proof i != j ==> (cal(T)_i (0,0), cal(T)_i (0,1), cal(T)_i (1,0), cal(T)_i (1,1)) != (cal(T)_j (0,0), cal(T)_j (0,1), cal(T)_j (1,0), cal(T)_j (1,1)) ==> exists p : cal(T)_i (p) != cal(T)_j (p) | [A.2]
@proof abs(cal(T)) = 16 ; 16 = C_q ==> abs(cal(T)) = C_q | [A.2, A.4]
@decl Qubiticks.C_q
@decl Qubiticks.table
@decl Qubiticks.allTables
@decl Qubiticks.T_BT_1_1_capacity
@decl Qubiticks.T_BT_1_1_enum_length
@decl Qubiticks.enum_complete
@decl Qubiticks.enum_nodup
-/

def C_q : Nat := 2 ^ (2 ^ 2)

-- the truth-table function of a pair channel
def table (b00 b01 b10 b11 : Bool) : Bool × Bool → Bool
  | (false, false) => b00
  | (false, true) => b01
  | (true, false) => b10
  | (true, true) => b11

-- the sixteen pair channels, in lexicographic value order
def allTables : List (Bool × Bool → Bool) :=
  [ table false false false false, table false false false true,
    table false false true false, table false false true true,
    table false true false false, table false true false true,
    table false true true false, table false true true true,
    table true false false false, table true false false true,
    table true false true false, table true false true true,
    table true true false false, table true true false true,
    table true true true false, table true true true true ]

def T_BT_1_1_capacity_stmt : Prop := C_q = 16
def T_BT_1_1_enum_length_stmt : Prop := allTables.length = 16

def T_BT_1_1_enum_nodup_stmt : Prop :=
  ∀ i j : Fin allTables.length, i ≠ j → ∃ p : Bool × Bool, allTables[i] p ≠ allTables[j] p

-- behavioral checks (definitional)
example : C_q = 16 := rfl
example : allTables.length = 16 := rfl

/-!
@block T.BT.1.2 | Rung Bound and Overflow | Theorem | Math
@stmt D(n) = 2^(n+1) ; O(n) = D(n) minus 16 ; (forall n in tau : D(n) <= 16 <=> n <= 3) ; (forall n in tau : n <= 3 ==> D(n) <= 16) ; (forall n in tau : D(n) <= 16 ==> n <= 3) ; D(4) = 16 + 16 ; O(4) = C_q
@math The mean rung count D(n) = 2^{n+1} fits the sixteen channels exactly while n ≤ 3, and the overflow is stated additively: the rung count is complemented inside 16, and at n = 4 the fourth rung overflows the whole capacity, D(4) = 16 + 16.
@phys Three rungs exhaust the pair channel; a fourth rung overflows the whole universe.
@proof forall n in tau : D(n) = 2^(n+1) ; D(n+1) = 2 dot.c D(n) | [A.2]
@proof forall j, k in tau : j <= k ==> 2^j <= 2^k ; D(n) <= 16 = 2^4 ==> n + 1 <= 4 ==> n <= 3 | [A.2]
@proof D(0) = 2 ; D(1) = 4 ; D(2) = 8 ; D(3) = 16 ==> forall n in tau : n <= 3 ==> D(n) <= 16 | [A.2, A.4]
@proof ((forall n in tau : D(n) <= 16 ==> n <= 3) ; (forall n in tau : n <= 3 ==> D(n) <= 16)) ==> forall n in tau : (D(n) <= 16 <=> n <= 3) | [A.2]
@proof D(4) = 2^5 = 32 = 16 + 16 | [A.2, T.BT.1.1]
@proof O(4) = D(4) minus 16 = 16 = C_q | [T.BT.1.1, A.2]
@decl Qubiticks.D_tau
@decl Qubiticks.O
@decl Qubiticks.T_BT_1_2_iff
@decl Qubiticks.T_BT_1_2_fit
@decl Qubiticks.T_BT_1_2_bound
@decl Qubiticks.T_BT_1_2_O4
@decl Qubiticks.T_BT_1_2_O4_eq_Cq
-/

def D_tau (n : Nat) : Nat := 2 ^ (n + 1)

-- the overflow datum; statements below use additive forms to avoid Nat truncation
def O (n : Nat) : Nat := D_tau n - 16

def T_BT_1_2_iff_stmt (n : Nat) : Prop := D_tau n ≤ 16 ↔ n ≤ 3
def T_BT_1_2_fit_stmt (n : Nat) : Prop := n ≤ 3 → D_tau n ≤ 16
def T_BT_1_2_bound_stmt (n : Nat) : Prop := D_tau n ≤ 16 → n ≤ 3
def T_BT_1_2_O4_stmt : Prop := D_tau 4 = 16 + 16
def T_BT_1_2_O4_eq_Cq_stmt : Prop := O 4 = C_q

-- behavioral checks (definitional)
example : D_tau 1 ≤ 16 := by decide
example : D_tau 2 ≤ 16 := by decide
example : D_tau 3 ≤ 16 := by decide
example : D_tau 4 = 16 + 16 := rfl

end Qubiticks
