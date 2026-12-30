/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 1, generated from Qubiticks/Era0/Strata0_Bitic/Axioms_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/

/-!
Era 0 • Strata 0 (Bitic) — Axioms A.1..A.6 — SPEC (definitions, structures, statements).

Init-only: no Mathlib. Statements are structures and def ... : Prop contracts,
locked by spec.sha256; proofs live in the *_Proofs / *_Witness files and may
never edit this file. English rests exclusively in block titles and the
@math / @phys cards.
-/

namespace Qubiticks

-- Unique-existence binder (Init only: define it by hand).
def ExistsUnique {α : Type} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

-- A.1 infrastructure: Boolean-ring operations on subsystems.
def empty (Ω : Type) : Ω → Bool := fun _ => false

def symmDiff {Ω : Type} (a b : Ω → Bool) : Ω → Bool := fun x => a x != b x

def inter {Ω : Type} (a b : Ω → Bool) : Ω → Bool := fun x => a x && b x

def union {Ω : Type} (a b : Ω → Bool) : Ω → Bool := fun x => a x || b x

def subset {Ω : Type} (a b : Ω → Bool) : Prop := ∀ x, a x = true → b x = true

/-!
@block A.1 | Realm | Axiom | Phys
@stmt Omega ; cal(K) in 2^Omega ; forall x in Omega : cal(K)(x) = 1
@type Omega ; cal(K), emptyset in 2^Omega ; Delta, inter, union : 2^Omega times 2^Omega -> 2^Omega ; subset.eq : 2^Omega times 2^Omega -> bb(B)
@semantics (a Delta b)(x) := a(x) plus.o b(x) ; (a inter b)(x) := a(x) and b(x) ; (a union b)(x) := a(x) or b(x) ; emptyset(x) := 0 ; (a subset.eq b) <=> forall x in Omega : a(x) = 1 ==> b(x) = 1 ; cal(K)(x) = 1 (forall x in Omega)
@basis -
@math The realm is a Boolean ring over atomic spacetime quanta Ω: subsystems close under symmetric difference, intersection, union and relative complement, and K is the atomic whole (top) of the ring.
@phys K is the atomic wholeness: every spacetime quantum lies in the whole, and nothing outside K can ever be registered.
@decl Qubiticks.Universe
-/

structure Universe (Ω : Type) where
  K : Ω → Bool
  K_whole : ∀ x, K x = true

/-!
@block A.2 | Capacity | Axiom | Math
@stmt bb(B) := {0, 1}, 0 != 1 ; a plus.o b := (a != b) ; sigma : bb(B) -> bb(Z), sigma(0) = 1, sigma(1) = -1, sigma(a plus.o b) = sigma(a) dot.c sigma(b) ; cal(B)(Omega) := { p in Omega times Omega : p_1 != p_2 } -> bb(B)
@type bb(B) := {0, 1} ; 0, 1 in bb(B) ; plus.o : bb(B) times bb(B) -> bb(B) ; sigma : bb(B) -> bb(Z) ; cal(B)(Omega) := { p in Omega times Omega : p_1 != p_2 } -> bb(B)
@semantics bb(B) := {0, 1}, 0 != 1 ; a plus.o b := (a != b) ; a plus.o b = b plus.o a ; (a plus.o b) plus.o c = a plus.o (b plus.o c) ; a plus.o a = 0 ; 0 plus.o a = a ; sigma(0) := 1, sigma(1) := -1 ; sigma(a plus.o b) = sigma(a) dot.c sigma(b) ; sigma(a) != 0
@basis A.1
@math The capacity is a two-element carrier (false, true) with XOR addition, making it the group Z₂: commutative, associative, self-inverse, with identity false. The sign character maps the carrier to the integers, with value 1 at false and −1 at true, and it is a group homomorphism into (ℤ, ×). The bridge capacity Ω carries one bit per ordered pair of distinct spacetime quanta — the 1-bit bridge capacity of the realm.
@phys Two and only two states per quantum — unregistered or registered; whether a pair of quanta is distinct is itself one bit, the smallest capacity that can separate two quanta.
@decl Qubiticks.A2.Bit
@decl Qubiticks.A2.zero
@decl Qubiticks.A2.one
@decl Qubiticks.A2.xorBit
@decl Qubiticks.A2.sigma
@decl Qubiticks.A2.BridgeCap
@decl Qubiticks.A2.xor_comm
@decl Qubiticks.A2.xor_assoc
@decl Qubiticks.A2.xor_self
@decl Qubiticks.A2.xor_zero
@decl Qubiticks.A2.sigma_zero
@decl Qubiticks.A2.sigma_one
@decl Qubiticks.A2.sigma_hom
@decl Qubiticks.A2.sigma_ne_zero
@decl Qubiticks.A2.bits_distinct
-/

namespace A2

@[reducible] def Bit : Type := Bool

def zero : Bit := false

def one : Bit := true

def xorBit (a b : Bit) : Bit := a != b

def sigma : Bit → Int
  | false => 1
  | true => -1

def BridgeCap (Ω : Type) : Type := { p : Ω × Ω // p.1 ≠ p.2 } → Bit

-- A.2 statement bundle (proved in Axioms_Witness.lean).
def xor_comm_stmt (a b : Bit) : Prop := xorBit a b = xorBit b a

def xor_assoc_stmt (a b c : Bit) : Prop := xorBit (xorBit a b) c = xorBit a (xorBit b c)

def xor_self_stmt (a : Bit) : Prop := xorBit a a = zero

def xor_zero_stmt (a : Bit) : Prop := xorBit zero a = a

def sigma_zero_stmt : Prop := sigma zero = 1

def sigma_one_stmt : Prop := sigma one = -1

def sigma_hom_stmt (a b : Bit) : Prop := sigma (xorBit a b) = sigma a * sigma b

def sigma_ne_zero_stmt (a : Bit) : Prop := sigma a ≠ 0

def bits_distinct_stmt : Prop := zero ≠ one

end A2

/-!
@block A.3 | Registration | Axiom | Phys
@stmt Lambda, rho : bb(N) -> 2^Omega ; forall x in Omega : Lambda_0(x) = 0 ; forall t in bb(N), x in Omega : Lambda_(t+1)(x) = (Lambda_t Delta (rho_t inter Upsilon_t))(x) ; Upsilon_t := cal(K) Delta Lambda_t
@type Lambda, rho : bb(N) -> 2^Omega ; Upsilon : bb(N) -> 2^Omega
@semantics Upsilon_t := cal(K) Delta Lambda_t ; Lambda_0(x) = 0 (forall x in Omega) ; Lambda_(t+1)(x) = (Lambda_t Delta (rho_t inter Upsilon_t))(x) (forall t in bb(N), x in Omega)
@basis A.1
@math Time is the sequence of Peano ticks. Λ_{t} is the cumulative locked-past ledger at tick t and ρ_{t} is the tick registration map; the unregistered future is Υ_{t} = K Δ Λ_{t}. The exact update law is a step equation: the ledger at tick t+1 is the symmetric difference of the ledger at t with the registration ρ_{t} intersected into the present future. Cumulativity is not assumed — it is proved (T.BT.0.1).
@phys The Present at tick t is the pair (L t, Future t) — locked past versus unregistered future; an event can only enter the ledger through the registration map acting on the future, so unregistered events never enter it.
@decl Qubiticks.Future
@decl Qubiticks.Ledger
-/

def Future {Ω : Type} (K : Ω → Bool) (L : Nat → Ω → Bool) (t : Nat) : Ω → Bool :=
  symmDiff K (L t)

structure Ledger (Ω : Type) (K : Ω → Bool) where
  L : Nat → Ω → Bool
  R : Nat → Ω → Bool
  L0 : ∀ x, L 0 x = false
  step : ∀ t x, L (t + 1) x = symmDiff (L t) (inter (R t) (Future K L t)) x

/-!
@block A.4 | Counting | Axiom | Math
@stmt forall x in Omega : (exists t in bb(N) : Lambda_t(x) = 1) ==> exists! t in bb(N) : (Lambda_t(x) = 0 and Lambda_(t+1)(x) = 1)
@type op("first") : { x in Omega : exists t in bb(N) : Lambda_t(x) = 1 } -> bb(N)
@semantics op("first")(x) := Iota t. (Lambda_t(x) = 0 and Lambda_(t+1)(x) = 1) ; forall x in Omega : (exists t in bb(N) : Lambda_t(x) = 1) ==> exists! t in bb(N) : (Lambda_t(x) = 0 and Lambda_(t+1)(x) = 1)
@basis A.1, A.3
@math Every quantum that is ever registered enters the ledger at one and only one first tick: existence and uniqueness of the first-registration count per quantum. This is not an independent axiom of the ledger: it is derived constructively from A.3, which is what the witness models use.
@phys Each spacetime quantum is counted exactly once, at its registration; the locked past is a count of distinct first entries.
@decl Qubiticks.FirstRegistration
@decl Qubiticks.first_registration_of_ledger
-/

structure FirstRegistration (Ω : Type) (K : Ω → Bool) (L : Nat → Ω → Bool) where
  unique_first : ∀ x, (∃ t, L t x = true) →
    ExistsUnique (fun t => ¬ L t x = true ∧ L (t + 1) x = true)

/-!
@block A.5 | Completion | Axiom | Math
@stmt cal(T)(Lambda) := union.big_(t in bb(N)) Lambda_t ; cal(U)(Lambda) := cal(K) without cal(T)(Lambda) ; exists x in Omega : x in cal(U)(Lambda)
@type cal(T) : (bb(N) -> 2^Omega) -> 2^Omega ; cal(U) : (bb(N) -> 2^Omega) -> 2^Omega
@semantics cal(T)(Lambda) := union.big_(t in bb(N)) Lambda_t ; cal(U)(Lambda) := cal(K) without cal(T)(Lambda) ; cal(U)(Lambda) != emptyset
@basis A.1, A.3
@math The cumulative registered ledger collects every quantum registered at any tick. The open complement at a quantum x holds exactly when x lies in K and never enters the cumulative ledger at any tick. The open-top axiom says at least one quantum of K stays unregistered forever — the flow is genuinely open, not exhausted in finite time.
@phys The universe is never finished: there is always content that no registration ever locks into the past.
@decl Qubiticks.TotalLedger
@decl Qubiticks.FutureTotal
@decl Qubiticks.OpenTop
-/

def TotalLedger {Ω : Type} (L : Nat → Ω → Bool) (x : Ω) : Prop :=
  ∃ t : Nat, L t x = true

def FutureTotal {Ω : Type} (K : Ω → Bool) (L : Nat → Ω → Bool) (x : Ω) : Prop :=
  K x = true ∧ ¬ TotalLedger L x

structure OpenTop (Ω : Type) (K : Ω → Bool) (L : Nat → Ω → Bool) where
  open_top : ∃ x : Ω, FutureTotal K L x

/-!
@block A.6 | Realisation | Axiom | Phys
@stmt exists M_1, M_2 in cal(M) : M_1 != M_2
@type cal(M) := { (Omega, cal(K), L) } ; |cal(M)| >= 2
@semantics cal(M) := { (Omega, cal(K), Lambda) : (forall x in Omega : cal(K)(x) = 1) and Lambda_0 = emptyset and (forall t in bb(N), x in Omega : Lambda_(t+1)(x) = (Lambda_t Delta (rho_t inter Upsilon_t))(x)) and (forall x in Omega : (exists t in bb(N) : Lambda_t(x) = 1) ==> exists! t in bb(N) : (Lambda_t(x) = 0 and Lambda_(t+1)(x) = 1)) and cal(U)(Lambda) != emptyset } ; exists M_1, M_2 in cal(M) : M_1 != M_2
@basis A.1, A.3, A.4, A.5
@math At least two distinct ledgers satisfy A.1..A.5: the concrete non-degenerate witnesses over ℕ certify that the axiom chain is consistent and does not collapse to a single model.
@phys The chain admits more than one valid universe: the axioms do not over-determine the flow, and physics is selected by the further strata.
@decl Qubiticks.LedgerModel
@decl Qubiticks.A6_two_models
@decl Qubiticks.A6_satisfiable
-/

structure LedgerModel where
  Ω : Type
  world : Universe Ω
  ledger : Ledger Ω world.K
  firstReg : FirstRegistration Ω world.K ledger.L
  top : OpenTop Ω world.K ledger.L

-- A.6 statement (proved in Axioms_Witness.lean).
def A6_two_models_stmt : Prop := ∃ M1 M2 : LedgerModel, M1 ≠ M2

end Qubiticks
