import Challenge_Era0.S01

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 2, generated from Qubiticks/Era0/Strata0_Bitic/BT0_Ledger_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 0 (Bitic) — T.BT.0 — SPEC (definitions, structures, statements).

Statements are pointwise def ... : Prop contracts (no function extensionality
needed), locked by spec.sha256; proofs live in BT0_Ledger_Proofs.lean.
-/

namespace Qubiticks

/-!
@block T.BT.0.1 | Growth and Present Split | Theorem | Phys
@stmt (forall A, B, C in cal(P)(Omega) : emptyset bDelta A = A bDelta emptyset = A ; A bDelta B = B bDelta A ; (A bDelta B) bDelta C = A bDelta (B bDelta C) ; A bDelta A = emptyset ; A inter B = B inter A ; A inter emptyset = emptyset) ; (Lambda_0 = emptyset ; cal(K) = Omega ; forall t in tau : Lambda_(t+1) = Lambda_t bDelta (rho_t inter Upsilon_t) ; forall t in tau : Upsilon_t = cal(K) bDelta Lambda_t) ==> forall t in tau : (Lambda_t subset.eq Lambda_(t+1) ; Lambda_t subset.eq cal(K) ; Lambda_t inter Upsilon_t = emptyset ; Lambda_t union Upsilon_t = cal(K) ; Upsilon_(t+1) subset.eq Upsilon_t)
@math Symmetric difference makes the subsets of Ω a commutative monoid with identity ∅ and self-inverse elements, and ∩ commutes and is absorbed by ∅. The locked past grows monotonically inside the whole K, the Present (Λ_t, Υ_t) is a disjoint cover of K whose unregistered remainder shrinks, and this cumulativity follows from the A.3 step law rather than being assumed.
@phys The Present partitions the undecided total into locked past and unregistered future; unregistered events never enter the ledger.
@proof forall x in Omega : A(x) in bb(B) ; (A bDelta B)(x) = (A(x) + B(x)) mod 2 ; (A inter B)(x) = A(x) dot.c B(x) ; emptyset(x) = 0 | [A.1, A.2]
@proof emptyset bDelta A = A bDelta emptyset = A ; A bDelta B = B bDelta A ; (A bDelta B) bDelta C = A bDelta (B bDelta C) ; A bDelta A = emptyset | [A.2]
@proof A inter B = B inter A ; A inter emptyset = emptyset | [A.2]
@proof forall x in Omega : Upsilon_t(x) = not Lambda_t(x) ==> (Lambda_t inter Upsilon_t = emptyset ; Lambda_t union Upsilon_t = cal(K)) | [A.1, A.3]
@proof Lambda_(t+1) = Lambda_t bDelta (rho_t inter Upsilon_t) ; Lambda_t inter Upsilon_t = emptyset ==> Lambda_t subset.eq Lambda_(t+1) ; Lambda_0 = emptyset ; (forall t in tau : Lambda_t subset.eq Lambda_(t+1)) ==> forall t in tau : Lambda_t subset.eq cal(K) | [A.3, A.1]
@proof Lambda_t subset.eq Lambda_(t+1) ==> Upsilon_(t+1) = cal(K) bDelta Lambda_(t+1) subset.eq cal(K) bDelta Lambda_t = Upsilon_t | [A.3, A.2]
@decl Qubiticks.T_BT_0_1_sd_empty_left
@decl Qubiticks.T_BT_0_1_sd_empty_right
@decl Qubiticks.T_BT_0_1_sd_comm
@decl Qubiticks.T_BT_0_1_sd_assoc
@decl Qubiticks.T_BT_0_1_sd_self
@decl Qubiticks.T_BT_0_1_inter_comm
@decl Qubiticks.T_BT_0_1_inter_empty
@decl Qubiticks.T_BT_0_1_ledger_monotone
@decl Qubiticks.T_BT_0_1_ledger_bounded
@decl Qubiticks.T_BT_0_1_present_disjoint
@decl Qubiticks.T_BT_0_1_present_cover
@decl Qubiticks.T_BT_0_1_future_antitone
-/

def T_BT_0_1_sd_empty_left_stmt {Ω : Type} (a : Ω → Bool) : Prop :=
  ∀ x, symmDiff (empty Ω) a x = a x

def T_BT_0_1_sd_empty_right_stmt {Ω : Type} (a : Ω → Bool) : Prop :=
  ∀ x, symmDiff a (empty Ω) x = a x

def T_BT_0_1_sd_comm_stmt {Ω : Type} (a b : Ω → Bool) : Prop :=
  ∀ x, symmDiff a b x = symmDiff b a x

def T_BT_0_1_sd_assoc_stmt {Ω : Type} (a b c : Ω → Bool) : Prop :=
  ∀ x, symmDiff (symmDiff a b) c x = symmDiff a (symmDiff b c) x

def T_BT_0_1_sd_self_stmt {Ω : Type} (a : Ω → Bool) : Prop :=
  ∀ x, symmDiff a a x = false

def T_BT_0_1_inter_comm_stmt {Ω : Type} (a b : Ω → Bool) : Prop :=
  ∀ x, inter a b x = inter b a x

def T_BT_0_1_inter_empty_stmt {Ω : Type} (a : Ω → Bool) : Prop :=
  ∀ x, inter a (empty Ω) x = false

def T_BT_0_1_ledger_monotone_stmt {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) : Prop :=
  subset (h.L t) (h.L (t + 1))

def T_BT_0_1_ledger_bounded_stmt {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) : Prop :=
  subset (h.L t) u.K

def T_BT_0_1_present_disjoint_stmt {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) : Prop :=
  ∀ x, inter (h.L t) (Future u.K h.L t) x = false

def T_BT_0_1_present_cover_stmt {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) : Prop :=
  ∀ x, union (h.L t) (Future u.K h.L t) x = u.K x

def T_BT_0_1_future_antitone_stmt {Ω : Type} (u : Universe Ω) (h : Ledger Ω u.K) (t : Nat) : Prop :=
  subset (Future u.K h.L (t + 1)) (Future u.K h.L t)

/-!
@block T.BT.0.2 | Degree Census | Theorem | Math
@stmt forall n in tau : S_Xi(n) = sum_(k=1)^n (k + 1) 2^k = n dot.c 2^(n+1)
@math The census S(n) is the recursive sum of the degree summands s(k) = (k+1)·2^k, defined combinatorially and never pre-baked as a closed form; the closed form S(n) = n·2^{n+1} is a theorem proved by induction. Its values S(1) = 4, S(2) = 16 and S(3) = 48 are checked definitionally.
@phys Each further degree registers (k+1)·2^k new configurations, so the census after n degrees is n·2^{n+1}: growth is graded, and no degree re-registers what an earlier one already locked.
@proof S_Xi(0) = 0 = 0 dot.c 2^(0+1) ; S_Xi(1) = (1+1) dot.c 2^1 = 4 = 1 dot.c 2^(1+1) | [A.2, A.3]
@proof S_Xi(n) = n dot.c 2^(n+1) ==> S_Xi(n+1) = n dot.c 2^(n+1) + (n+2) dot.c 2^(n+1) | [A.3]
@proof = (2n + 2) dot.c 2^(n+1) = (n+1) dot.c 2^(n+2) ==> forall n in tau : S_Xi(n) = n dot.c 2^(n+1) | [A.3]
@decl Qubiticks.summand
@decl Qubiticks.S_Xi
@decl Qubiticks.T_BT_0_2_census
-/

-- the k-th degree summand of the census
def summand (k : Nat) : Nat := (k + 1) * 2 ^ k

-- the census is the actual recursive sum of the summands
def S_Xi : Nat → Nat
  | 0 => 0
  | n + 1 => S_Xi n + summand (n + 1)

-- behavioral checks of the summand recursion (definitional)
example : S_Xi 1 = 4 := rfl
example : S_Xi 2 = 16 := rfl
example : S_Xi 3 = 48 := rfl

def T_BT_0_2_census_stmt (n : Nat) : Prop := S_Xi n = n * 2 ^ (n + 1)

end Qubiticks
