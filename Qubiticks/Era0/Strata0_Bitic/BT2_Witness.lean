import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — WITNESS.

Non-vacuity of the three carriers of the continuum tier: concrete bounded events
over the quanta Nat (a finite one, a co-finite one, their symmetric difference and
their intersection), the two Stone points uAtom and uInf evaluated on them, the
degenerate cuts (always-false and always-true lower set) together with the rational
cuts ofRat 0 and ofRat 1, and the kernel-reduced component values of the chiral
complex arithmetic.

Proof discipline: rfl / decide only.  Every equality that would need a real
argument about cuts — the cut identity iUnit · iUnit = − cpxOne, the located
chirality dichotomy, the norm square of a sign — is a *statement* in
BT2_Continuum_Spec.lean (T.BT.2.3) and is deliberately NOT proved here; the facts
below are projections and closed Boolean computations, so they witness that the
definitions compute and that the carriers are inhabited, nothing more.
-/

namespace Qubiticks

-- ---------------------------------------------------------------------------
-- bounded events over the quanta Nat
-- ---------------------------------------------------------------------------

/-- the finite event {0, 1} -/
def evFin : BoundedEvent Nat := ⟨A2.zero, [0, 1]⟩

/-- the co-finite event: every quantum except 2 -/
def evCofin : BoundedEvent Nat := ⟨A2.one, [2]⟩

/-- the empty event -/
def evEmptyN : BoundedEvent Nat := eventEmpty Nat

/-- the whole event -/
def evWholeN : BoundedEvent Nat := eventWhole Nat

-- membership in the concrete events (kernel-reduced)

example : mem evFin 0 = A2.one := by decide

example : mem evFin 2 = A2.zero := by decide

example : mem evCofin 2 = A2.zero := by decide

example : mem evCofin 0 = A2.one := by decide

example : mem evEmptyN 0 = A2.zero := by decide

example : mem evWholeN 0 = A2.one := by decide

-- the symmetric difference: co-finite with support {0, 1, 2}, i.e. membership is
-- exactly "in evFin or in evCofin but not both"

example : (evSymmDiff evFin evCofin).cofinite = A2.one := by decide

example : (evSymmDiff evFin evCofin).support = [0, 1, 2] := by decide

example : mem (evSymmDiff evFin evCofin) 0 = A2.zero := by decide

example : mem (evSymmDiff evFin evCofin) 3 = A2.one := by decide

-- the intersection: finite with support {0, 1}

example : (evInter evFin evCofin).cofinite = A2.zero := by decide

example : (evInter evFin evCofin).support = [0, 1] := by decide

example : mem (evInter evFin evCofin) 1 = A2.one := by decide

example : mem (evInter evFin evCofin) 2 = A2.zero := by decide

-- the two basic events are finite resp. co-finite, and the two carriers are
-- inhabited together with an event that is neither

theorem BoundedEvent_inhabited : ∃ b : BoundedEvent Nat, finite b ∧ ¬ finite (evSymmDiff b evCofin) :=
  ⟨evFin, by decide, by decide⟩

-- the atomic and the co-finite Stone point on the concrete events

example : uAtom (Ω := Nat) 0 evFin = A2.one := by decide

example : uAtom (Ω := Nat) 2 evFin = A2.zero := by decide

example : uAtom (Ω := Nat) 0 evCofin = A2.one := by decide

example : uAtom (Ω := Nat) 0 evWholeN = A2.one := by decide

example : uInf (Ω := Nat) evFin = A2.zero := rfl

example : uInf (Ω := Nat) evCofin = A2.one := rfl

example : uInf (Ω := Nat) evWholeN = A2.one := rfl

-- the two points are already distinct on the finite event: a concrete instance of
-- the pointwise form of T.BT.2.1(b)

example : ∃ b : BoundedEvent Nat, uInf (Ω := Nat) b ≠ uAtom (Ω := Nat) 0 b :=
  ⟨evFin, by decide⟩

-- ---------------------------------------------------------------------------
-- concrete cuts
-- ---------------------------------------------------------------------------

/-- the always-false lower set -/
def cutBot : Cut := ⟨fun _ => False⟩

/-- the always-true lower set -/
def cutTop : Cut := ⟨fun _ => True⟩

-- the degenerate cuts are not vacuous objects: cutBot is empty, cutTop contains
-- every share and respects the share equality

example : ¬ cutBot.L qZero := fun h => h

example : cutTop.L qZero := trivial

example : ¬ nonempty cutBot := fun h => h.elim (fun _ hq => hq)

example : nonempty cutTop := ⟨qZero, trivial⟩

example : respects cutTop := fun _ _ _ => Iff.rfl

-- the rational cuts ofRat 0 and ofRat 1

example : ¬ (zero : Cut).L qZero := by decide

example : ¬ (zero : Cut).L qOne := by decide

example : (zero : Cut).L (qNeg qOne) := by decide

example : (ofRat qOne).L qZero := by decide

example : (ofRat qOne).L (qNeg qOne) := by decide

example : ¬ (ofRat qOne).L qOne := by decide

example : (one : Cut).L qZero := by decide

-- the two rational cuts are distinct cuts, decided on a concrete share

example : (ofRat qOne).L qZero := by decide

example : ¬ (zero : Cut).L qZero := by decide

-- ---------------------------------------------------------------------------
-- the chiral complex numbers
-- ---------------------------------------------------------------------------

/-- the complex number 1 + 0 i -/
def zed : ComplexV3 := ⟨ofRat qOne, zero⟩

example : ofReal qOne = zed := rfl

example : zed.re = ofRat qOne := rfl

example : zed.im = zero := rfl

example : iUnit.re = zero := rfl

example : iUnit.im = ofRat qOne := rfl

example : cpxI = iUnit := rfl

-- the conjugation of a concrete complex number

example : (conj zed).re = ofRat qOne := rfl

example : (conj zed).im = cNeg zero := rfl

example : (conj (conj zed)).re = ofRat qOne := rfl

-- the imaginary unit squared, component by component: the cut-level identity
-- iUnit · iUnit = − cpxOne is statement T.BT.2.3(i), not a computation here

example : (cpxMul iUnit iUnit).re = cSub (cMul zero zero) (cMul (ofRat qOne) (ofRat qOne)) := rfl

example : (cpxMul iUnit iUnit).im = cAdd (cMul zero (ofRat qOne)) (cMul (ofRat qOne) zero) := rfl

example : (cpxNeg cpxOne).re = cNeg (ofRat qOne) := rfl

example : (cpxNeg cpxOne).im = cNeg zero := rfl

-- the norm square of the real unit, as a term

example : normSq (ofReal qOne) = cAdd (cMul (ofRat qOne) (ofRat qOne)) (cMul zero zero) := rfl

-- addition against the zero of the algebra

example : (cpxAdd zed cpxZero).re = cAdd (ofRat qOne) zero := rfl

example : (cpxAdd zed cpxZero).im = cAdd zero zero := rfl

-- the two signs of A.2 are the two real units, at the level of the shares

example : A2.sigma A2.zero = 1 := rfl

example : A2.sigma A2.one = -1 := rfl

example : (ofReal (qOfInt (A2.sigma A2.zero))).re = ofRat qOne := rfl

example : cpxEq cpxZero cpxZero := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end Qubiticks
