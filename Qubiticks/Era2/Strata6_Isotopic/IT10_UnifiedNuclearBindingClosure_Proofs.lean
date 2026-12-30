import Qubiticks.Era2.Strata6_Isotopic.IT10_UnifiedNuclearBindingClosure_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 6 (Isotopic) - IT.10 - unified nuclear binding closure:
PROOFS.

The lattice expansion, the volume-surface law, the shell-modulation
identities and the isotope pairing laws are certified by the RingKit
reflection `qRing_eq`; the concrete brackets, magic lists, A = 5 stride
closures and unbound predicates are kernel-decided.  No choice, no division,
no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace IT10

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private theorem qEq_iff_qSub_zero (a b : RatV3) :
    qEq a b ↔ qEq (qSub a b) qZero := by
  constructor
  · intro h
    exact qEq_trans (qEq_congr_sub h (qEq_refl b)) (qSub_self b)
  · intro h
    have h1 : qEq (qAdd (qSub a b) b) (qAdd qZero b) :=
      qEq_congr_add h (qEq_refl b)
    have h2 : qEq (qAdd (qSub a b) b) a := qAdd_sub_cancel a b
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)

private theorem qEq_zero_mul (x : RatV3) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

private theorem qEq_zero_mul_of_left {a : RatV3} (h : qEq a qZero) (x : RatV3) :
    qEq (qMul a x) qZero := by
  have hm : qEq (qMul a x) (qMul qZero x) := qEq_congr_mul h (qEq_refl x)
  exact qEq_trans hm (qEq_zero_mul x)

/-! ## Section 1: the lattice bond count -/

private theorem e3DL_expand (L : RatV3) :
    qEq (e3DL L)
      (qSub (qMul (qOfInt 3) (qMul (qMul L L) L))
        (qMul (qOfInt 3) (qMul L L))) := by
  unfold e3DL
  exact qRing_eq (qenv1 L)
    (RExpr.mul (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0)))
      (RExpr.sub (rV 0) (rC 1)))
    (RExpr.sub
      (RExpr.mul (rC 3) (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0)))
      (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0))))
    rfl

private theorem e3DL_vol_surf (L u v : RatV3) :
    qEq
      (qSub
        (qMul (qMul (qOfInt 3) (qMul (qMul L L) L)) (qMul u qThird))
        (qMul (qMul (qOfInt 3) (qMul L L)) (qMul v qThird)))
      (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L))) := by
  have hfact : qEq
      (qSub
        (qSub
          (qMul (qMul (qOfInt 3) (qMul (qMul L L) L)) (qMul u qThird))
          (qMul (qMul (qOfInt 3) (qMul L L)) (qMul v qThird)))
        (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L))))
      (qMul
        (qSub (qMul (qOfInt 3) qThird) qOne)
        (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L)))) := by
    exact qRing_eq (qenv4 L u v qThird)
      (RExpr.sub
        (RExpr.sub
          (RExpr.mul
            (RExpr.mul (rC 3)
              (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0)))
            (RExpr.mul (rV 1) (rV 3)))
          (RExpr.mul
            (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0)))
            (RExpr.mul (rV 2) (rV 3))))
        (RExpr.sub
          (RExpr.mul (rV 1) (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0)))
          (RExpr.mul (rV 2) (RExpr.mul (rV 0) (rV 0)))))
      (RExpr.mul
        (RExpr.sub (RExpr.mul (rC 3) (rV 3)) (rC 1))
        (RExpr.sub
          (RExpr.mul (rV 1) (RExpr.mul (RExpr.mul (rV 0) (rV 0)) (rV 0)))
          (RExpr.mul (rV 2) (RExpr.mul (rV 0) (rV 0)))))
      rfl
  have hz : qEq (qSub (qMul (qOfInt 3) qThird) qOne) qZero := by decide
  have hprod : qEq
      (qMul
        (qSub (qMul (qOfInt 3) qThird) qOne)
        (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L))))
      qZero := by
    exact qEq_zero_mul_of_left hz _
  have hsub : qEq
      (qSub
        (qSub
          (qMul (qMul (qOfInt 3) (qMul (qMul L L) L)) (qMul u qThird))
          (qMul (qMul (qOfInt 3) (qMul L L)) (qMul v qThird)))
        (qSub (qMul u (qMul (qMul L L) L)) (qMul v (qMul L L))))
      qZero := qEq_trans hfact hprod
  exact (qEq_iff_qSub_zero _ _).mpr hsub

/-- **`T.IT.10.1`** the lattice bond count, the 4^(2/3) bracket and the K4
topological excess. -/
theorem IT10_lattice_bonds_and_k4_topological_excess :
    IT10_lattice_bonds_and_k4_topological_excess_stmt := by
  unfold IT10_lattice_bonds_and_k4_topological_excess_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    exact e3DL_expand L
  · intro L u v
    exact e3DL_vol_surf L u v
  · decide
  · decide

/-! ## Section 2: the Kerr-shell modulation and the magic ladder -/

private theorem shMod_reflect (f : RatV3) :
    qEq (shMod (qSub qOne f)) (shMod f) := by
  unfold shMod wPair
  exact qRing_eq (qenv2 f qHalf)
    (RExpr.sub (rV 1)
      (RExpr.mul
        (RExpr.mul (rC 4) (RExpr.sub (rC 1) (rV 0)))
        (RExpr.sub (rC 1) (RExpr.sub (rC 1) (rV 0)))))
    (RExpr.sub (rV 1)
      (RExpr.mul
        (RExpr.mul (rC 4) (rV 0))
        (RExpr.sub (rC 1) (rV 0))))
    rfl

private theorem shMod_square (f : RatV3) :
    qEq (shMod f)
      (qSub
        (qMul (qOfInt 4)
          (qMul (qSub f qHalf) (qSub f qHalf)))
        qHalf) := by
  unfold shMod wPair
  have hfact : qEq
      (qSub
        (qSub qHalf (qMul (qMul (qOfInt 4) f) (qSub qOne f)))
        (qSub
          (qMul (qOfInt 4)
            (qMul (qSub f qHalf) (qSub f qHalf)))
          qHalf))
      (qMul
        (qSub qOne (qMul (qOfInt 2) qHalf))
        (qSub (qMul (qOfInt 2) qHalf) (qMul (qOfInt 4) f))) := by
    exact qRing_eq (qenv2 f qHalf)
      (RExpr.sub
        (RExpr.sub (rV 1)
          (RExpr.mul
            (RExpr.mul (rC 4) (rV 0))
            (RExpr.sub (rC 1) (rV 0))))
        (RExpr.sub
          (RExpr.mul (rC 4)
            (RExpr.mul (RExpr.sub (rV 0) (rV 1)) (RExpr.sub (rV 0) (rV 1))))
          (rV 1)))
      (RExpr.mul
        (RExpr.sub (rC 1) (RExpr.mul (rC 2) (rV 1)))
        (RExpr.sub (RExpr.mul (rC 2) (rV 1)) (RExpr.mul (rC 4) (rV 0))))
      rfl
  have hz : qEq (qSub qOne (qMul (qOfInt 2) qHalf)) qZero := by decide
  have hprod : qEq
      (qMul
        (qSub qOne (qMul (qOfInt 2) qHalf))
        (qSub (qMul (qOfInt 2) qHalf) (qMul (qOfInt 4) f)))
      qZero := by
    exact qEq_zero_mul_of_left hz _
  have hsub : qEq
      (qSub
        (qSub qHalf (qMul (qMul (qOfInt 4) f) (qSub qOne f)))
        (qSub
          (qMul (qOfInt 4)
            (qMul (qSub f qHalf) (qSub f qHalf)))
          qHalf))
      qZero := qEq_trans hfact hprod
  exact (qEq_iff_qSub_zero _ _).mpr hsub

/-- **`T.IT.10.2`** the shell-modulation identities and the magic ladder. -/
theorem IT10_kerr_qb7_shell_modulation_and_magic_ladder :
    IT10_kerr_qb7_shell_modulation_and_magic_ladder_stmt := by
  unfold IT10_kerr_qb7_shell_modulation_and_magic_ladder_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    exact shMod_reflect f
  · intro f
    exact shMod_square f
  · decide
  · decide

/-! ## Section 3: the A = 5 stride closure and the pairing isolation -/

private theorem pair_even (B0 dB Dp : RatV3) :
    qEq
      (qAdd
        (qSub (qAdd B0 Dp) (qMul (qOfInt 2) (qAdd B0 dB)))
        (qAdd (qAdd B0 (qMul (qOfInt 2) dB)) Dp))
      (qMul (qOfInt 2) Dp) := by
  exact qRing_eq (qenv3 B0 dB Dp)
    (RExpr.add
      (RExpr.sub
        (RExpr.add (rV 0) (rV 2))
        (RExpr.mul (rC 2) (RExpr.add (rV 0) (rV 1))))
      (RExpr.add
        (RExpr.add (rV 0) (RExpr.mul (rC 2) (rV 1)))
        (rV 2)))
    (RExpr.mul (rC 2) (rV 2))
    rfl

private theorem pair_odd (B0 dB Dp : RatV3) :
    qEq
      (qAdd
        (qSub (qSub B0 Dp) (qMul (qOfInt 2) (qAdd B0 dB)))
        (qSub (qAdd B0 (qMul (qOfInt 2) dB)) Dp))
      (qNeg (qMul (qOfInt 2) Dp)) := by
  exact qRing_eq (qenv3 B0 dB Dp)
    (RExpr.add
      (RExpr.sub
        (RExpr.sub (rV 0) (rV 2))
        (RExpr.mul (rC 2) (RExpr.add (rV 0) (rV 1))))
      (RExpr.sub
        (RExpr.add (rV 0) (RExpr.mul (rC 2) (rV 1)))
        (rV 2)))
    (RExpr.neg (RExpr.mul (rC 2) (rV 2)))
    rfl

private theorem qLt_qSub_qZero_iff (a b : RatV3) :
    qLt (qSub a b) qZero ↔ qLt a b := by
  constructor
  · intro h
    have h1 : qLt (qAdd (qSub a b) b) (qAdd qZero b) :=
      qAdd_qLt (qSub a b) qZero b h
    have h2 : qEq (qAdd (qSub a b) b) a := qAdd_sub_cancel a b
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact (qLt_congr h2 h3).mp h1
  · intro h
    have h1 : qLt (qAdd a (qNeg b)) (qAdd b (qNeg b)) :=
      qAdd_qLt a b (qNeg b) h
    have h2 : qEq (qAdd a (qNeg b)) (qSub a b) := qEq_refl _
    have h3 : qEq (qAdd b (qNeg b)) qZero := qAdd_neg b
    exact (qLt_congr h2 h3).mp h1

private theorem sNeut_unbound (BA Bprev : RatV3) :
    (qLt (sNeut BA Bprev) qZero ↔ qLt BA Bprev) := by
  unfold sNeut
  exact qLt_qSub_qZero_iff BA Bprev

private theorem qTwoAlpha_unbound (B8 B4 : RatV3) :
    (qLt qZero (qTwoAlpha B8 B4) ↔
      qLt B8 (qMul (qOfInt 2) B4)) := by
  unfold qTwoAlpha
  constructor
  · intro h
    exact qLt_of_qLt_qZero_qSub h
  · intro h
    exact qLt_qZero_qSub h

/-- **`T.IT.10.3`** the A = 5 stride closure, the pairing isolation and the
unbound-gap predicates. -/
theorem IT10_open_floodgates_asymptotics_and_pairing_isolation :
    IT10_open_floodgates_asymptotics_and_pairing_isolation_stmt := by
  unfold IT10_open_floodgates_asymptotics_and_pairing_isolation_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro B0 dB Dp
    exact pair_even B0 dB Dp
  · intro B0 dB Dp
    exact pair_odd B0 dB Dp
  · intro BA Bprev
    exact sNeut_unbound BA Bprev
  · intro B8 B4
    exact qTwoAlpha_unbound B8 B4

end IT10

end Qubiticks
