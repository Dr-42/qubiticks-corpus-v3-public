import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.1b — WITNESS.

Non-vacuity of the rational shares and of the flow structure: two distinct
shares, an inhabited unit flow on two events, and the kernel-reduced behavioural
facts of the six-event diamond (rational split, displacement, flow equivalence,
ledger difference, and the failure of constant natural weightings).

Proof discipline: cases / rfl / decide only.
-/

namespace Qubiticks

-- the rational carrier carries at least two distinct shares
theorem RatV3_two_shares : ∃ a b : RatV3, ¬ qEq a b := ⟨qZero, qOne, by decide⟩

-- the reciprocal inverts without any quotient: half is the inverse of two
theorem RatV3_inv_two : qEq (qInv qTwo (by decide)) qHalf := by decide

-- a unit of registration on two events is a flow
def unitW2 : Fin 2 → Fin 2 → RatV3 :=
  fun x y => if (decide (x = (0 : Fin 2)) && decide (y = (1 : Fin 2))) then qOne else qZero

def unitFlowTwo : Flow 2 where
  w := unitW2
  w_nonneg := fun x y => by revert x y; decide
  rank := fun x => if decide (x = (0 : Fin 2)) then 0 else 1
  acyclic := fun x y h => by revert x y; decide
  source := 0
  sink := 1
  src_ne_sink := by decide
  balanced := fun x _ _ => by revert x; decide
  displace_source := by decide
  displace_sink := by decide

-- the flow structure is inhabited, and it carries exactly one positive edge
theorem Flow_two_inhabited : ∃ G : Flow 2, edgeCount 2 G.w = 1 := ⟨unitFlowTwo, by decide⟩

-- behavioral checks of the six-event diamond (kernel-reduced)
example : qEq (diamondW qHalf 0 1) qHalf := by decide

example : qEq (diamondW qHalf 0 2) qHalf := by decide

example : qEq (boundary (diamondW qHalf) 0) qOne := by decide

example : qEq (boundary (diamondW qHalf) 5) (qNeg qOne) := by decide

example : flowEquiv (diamondW qHalf) pathW := by decide

example : edgeCount 6 pathW + 3 = edgeCount 6 (diamondW qHalf) := by decide

-- constant natural weightings do not balance the diamond
example : ¬ NatDiamond (fun _ _ => 0) := by decide

example : ¬ NatDiamond (fun _ _ => 1) := by decide

end Qubiticks
