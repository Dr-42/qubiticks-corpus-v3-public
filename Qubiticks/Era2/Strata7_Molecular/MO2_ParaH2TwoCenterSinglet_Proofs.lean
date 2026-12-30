import Qubiticks.Era2.Strata7_Molecular.MO2_ParaH2TwoCenterSinglet_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 - Strata 7 (Molecular) - MO.2 - the para-H2 two-center singlet:
PROOFS.

The Weinbaum secular algebra, the united-atom numerator expansions and the
isotopologue locks are certified by the RingKit reflection `qRing_eq`; the
variational dominations and the isotopologue consequences are assembled by
share congruence; every concrete closure, root, reduced mass, witness and
bracket is kernel-decided.  No choice, no division, no floats.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace MO2

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments and helpers -/

private def qenv1 (a : RatV3) : Nat → RatV3 := fun _ => a

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else e

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

private def rSq (e : RExpr) : RExpr := RExpr.mul e e

/-- The share equality `a = b` is the zero equality of the difference. -/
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

/-- From `W + K = 0`, infer `W = -K`. -/
private theorem qEq_neg_of_qAdd_eq_zero {W K : RatV3}
    (h : qEq (qAdd W K) qZero) : qEq W (qNeg K) := by
  have h1 : qEq (qAdd (qAdd W K) (qNeg K)) (qAdd qZero (qNeg K)) :=
    qEq_congr_add h (qEq_refl (qNeg K))
  have h2 : qEq (qAdd (qAdd W K) (qNeg K)) W :=
    qEq_trans (qAdd_assoc W K (qNeg K))
      (qEq_trans (qEq_congr_add (qEq_refl W) (qAdd_neg K)) (qAdd_zero W))
  have h3 : qEq (qAdd qZero (qNeg K)) (qNeg K) := qZero_add (qNeg K)
  have h4 : qEq (qAdd qZero (qNeg K)) W := qEq_trans (qEq_symm h1) h2
  exact qEq_trans (qEq_symm h4) h3

/-- A left zero product vanishes. -/
private theorem qEq_zero_mul (x : RatV3) : qEq (qMul qZero x) qZero :=
  qEq_trans (qMul_comm qZero x) (qMul_zero x)

/-- `A (x - y) = A x - A y` universally. -/
private theorem qEq_mul_sub (A x y : RatV3) :
    qEq (qMul A (qSub x y)) (qSub (qMul A x) (qMul A y)) := by
  exact qRing_eq (qenv3 A x y)
    (RExpr.mul (rV 0) (RExpr.sub (rV 1) (rV 2)))
    (RExpr.sub (RExpr.mul (rV 0) (rV 1)) (RExpr.mul (rV 0) (rV 2)))
    rfl

/-! ## A. the Weinbaum secular algebra -/

/-- The Weinbaum overlap components as ring expressions, with `S0` the
variable `0`, `H11` the variable `1`, `H12` the variable `2`, `H22` the
variable `3` and `E` the variable `4`. -/
private def rS11 : RExpr := RExpr.add (rC 1) (rSq (rV 0))

private def rS12 : RExpr := RExpr.mul (rC 2) (rV 0)

private def rDetS : RExpr :=
  RExpr.sub (RExpr.mul rS11 rS11) (RExpr.mul rS12 rS12)

private def rH11 : RExpr := rV 1

private def rH12 : RExpr := rV 2

private def rH22 : RExpr := rV 3

private def rE : RExpr := rV 4

private def rSecP : RExpr :=
  RExpr.sub
    (RExpr.mul (RExpr.sub rH11 (RExpr.mul rS11 rE))
      (RExpr.sub rH22 (RExpr.mul rS11 rE)))
    (rSq (RExpr.sub rH12 (RExpr.mul rS12 rE)))

private def rHgg : RExpr :=
  RExpr.add (RExpr.add rH11 (RExpr.mul (rC 2) rH12)) rH22

private def rHuu : RExpr :=
  RExpr.add (RExpr.sub rH11 (RExpr.mul (rC 2) rH12)) rH22

private def rSgg : RExpr :=
  RExpr.mul (rC 2) (rSq (RExpr.add (rC 1) (rV 0)))

private def rSuu : RExpr :=
  RExpr.mul (rC 2) (rSq (RExpr.sub (rC 1) (rV 0)))

private def rK : RExpr :=
  RExpr.sub (RExpr.mul rS11 rH12) (RExpr.mul rS12 rH11)

private def rHL : RExpr :=
  RExpr.sub
    (RExpr.mul (RExpr.mul rS11 rE) rDetS)
    (RExpr.sub
      (RExpr.add
        (RExpr.mul (rSq rS12) rH11)
        (RExpr.mul (rSq rS11) rH22))
      (RExpr.mul (rC 2)
        (RExpr.mul (RExpr.mul rS11 rS12) rH12)))

/-- The overlap determinant collapses to `(1 - S0^2)^2`. -/
private theorem detS_sq (S0 : RatV3) :
    qEq (detS S0)
      (qMul (qSub qOne (qMul S0 S0)) (qSub qOne (qMul S0 S0))) := by
  unfold detS S11 S12
  exact qRing_eq (qenv1 S0)
    rDetS
    (rSq (RExpr.sub (rC 1) (rSq (rV 0))))
    rfl

/-- The overlap determinant factors as `(1 - S0)^2 (1 + S0)^2`. -/
private theorem detS_factor (S0 : RatV3) :
    qEq (detS S0)
      (qMul
        (qMul (qSub qOne S0) (qSub qOne S0))
        (qMul (qAdd qOne S0) (qAdd qOne S0))) := by
  unfold detS S11 S12
  exact qRing_eq (qenv1 S0)
    rDetS
    (RExpr.mul
      (rSq (RExpr.sub (rC 1) (rV 0)))
      (rSq (RExpr.add (rC 1) (rV 0))))
    rfl

/-- The orthogonal `g/u` secular identity. -/
private theorem gu_identity (S0 H11 H12 H22 E : RatV3) :
    qEq (qMul (qOfInt 4) (secP S0 H11 H12 H22 E))
      (qSub
        (qMul
          (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E))
          (qSub (Huu H11 H12 H22) (qMul (Suu S0) E)))
        (qMul (qSub H11 H22) (qSub H11 H22))) := by
  unfold secP Sgg Suu Hgg Huu
  exact qRing_eq (qenv5 S0 H11 H12 H22 E)
    (RExpr.mul (rC 4) rSecP)
    (RExpr.sub
      (RExpr.mul
        (RExpr.sub rHgg (RExpr.mul rSgg rE))
        (RExpr.sub rHuu (RExpr.mul rSuu rE)))
      (rSq (RExpr.sub rH11 rH22)))
    rfl

/-- The pure molecular-orbital domination. -/
private theorem mo_domination (S0 H11 H12 H22 E : RatV3)
    (h : qEq (qMul (Sgg S0) E) (Hgg H11 H12 H22)) :
    qEq (qMul (qOfInt 4) (secP S0 H11 H12 H22 E))
      (qNeg (qMul (qSub H11 H22) (qSub H11 H22))) := by
  have hA : qEq (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E)) qZero :=
    (qEq_iff_qSub_zero (Hgg H11 H12 H22) (qMul (Sgg S0) E)).mp
      (qEq_symm h)
  have hB : qEq
      (qMul
        (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E))
        (qSub (Huu H11 H12 H22) (qMul (Suu S0) E))) qZero := by
    have h1 : qEq
        (qMul
          (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E))
          (qSub (Huu H11 H12 H22) (qMul (Suu S0) E)))
        (qMul qZero
          (qSub (Huu H11 H12 H22) (qMul (Suu S0) E))) :=
      qEq_congr_mul hA (qEq_refl _)
    exact qEq_trans h1 (qEq_zero_mul _)
  have hsub : qEq
      (qSub
        (qMul
          (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E))
          (qSub (Huu H11 H12 H22) (qMul (Suu S0) E)))
        (qMul (qSub H11 H22) (qSub H11 H22)))
      (qSub qZero (qMul (qSub H11 H22) (qSub H11 H22))) :=
    qEq_congr_sub hB (qEq_refl _)
  have hz : qEq
      (qSub qZero (qMul (qSub H11 H22) (qSub H11 H22)))
      (qNeg (qMul (qSub H11 H22) (qSub H11 H22))) :=
    qZero_add (qNeg (qMul (qSub H11 H22) (qSub H11 H22)))
  exact qEq_trans (gu_identity S0 H11 H12 H22 E) (qEq_trans hsub hz)

/-- The strict sign law: the pure-MO secular value is negative whenever the
diagonal excess does not vanish. -/
private theorem qLt_zero_mul_self_of_pos (D : RatV3) (h : qLt qZero D) :
    qLt qZero (qMul D D) := by
  have hm : qLt (qMul qZero D) (qMul D D) :=
    bt2_qMul_lt_mul_right_pos h h
  have hz : qEq (qMul qZero D) qZero :=
    qEq_trans (qMul_comm qZero D) (qMul_zero D)
  exact qLt_congr_right hz hm

private theorem qLt_zero_mul_self_of_neg (D : RatV3) (h : qLt D qZero) :
    qLt qZero (qMul D D) := by
  have hpos : qLt qZero (qNeg D) := bt2_qNeg_lt_zero h
  have hsq : qLt qZero (qMul (qNeg D) (qNeg D)) :=
    qLt_zero_mul_self_of_pos (qNeg D) hpos
  have heq : qEq (qMul (qNeg D) (qNeg D)) (qMul D D) := by
    exact qRing_eq (qenv1 D)
      (RExpr.mul (RExpr.neg (rV 0)) (RExpr.neg (rV 0)))
      (RExpr.mul (rV 0) (rV 0))
      rfl
  exact qLt_congr_left heq hsq

private theorem qLt_neg_sq_of_ne (D : RatV3) (h : ¬ qEq D qZero) :
    qLt (qNeg (qMul D D)) qZero := by
  have hn : D.num ≠ 0 := by
    intro h0
    apply h
    unfold qEq qZero
    simp [h0]
  have hpos : qLt qZero (qMul D D) := by
    rcases Int.lt_trichotomy D.num 0 with hlt | heq | hgt
    · have hD : qLt D qZero := by
        unfold qLt qZero
        simp only [Int.mul_one, Int.zero_mul, Int.natCast_one]
        exact hlt
      exact qLt_zero_mul_self_of_neg D hD
    · exact absurd heq hn
    · exact qLt_zero_mul_self_of_pos D ((qLt_qZero_iff D).mpr hgt)
  have hneg : qLt (qNeg (qMul D D)) (qNeg qZero) :=
    bt2_qNeg_lt_neg hpos
  exact qLt_congr_left bt2_qNeg_zero hneg

private theorem mo_strict (S0 H11 H12 H22 E : RatV3)
    (h : qEq (qMul (Sgg S0) E) (Hgg H11 H12 H22))
    (hne : ¬ qEq H11 H22) :
    qLt (qMul (qOfInt 4) (secP S0 H11 H12 H22 E)) qZero := by
  have hD : ¬ qEq (qSub H11 H22) qZero := by
    intro h0
    exact hne ((qEq_iff_qSub_zero H11 H22).mpr h0)
  have hneg : qLt (qNeg (qMul (qSub H11 H22) (qSub H11 H22))) qZero :=
    qLt_neg_sq_of_ne (qSub H11 H22) hD
  exact qLt_congr_right (qEq_symm (mo_domination S0 H11 H12 H22 E h)) hneg

/-- The Heitler-London polynomial certificate. -/
private theorem hl_certificate (S0 H11 H12 H22 E : RatV3) :
    qEq
      (qAdd
        (qMul (qMul (S11 S0) (S11 S0)) (secP S0 H11 H12 H22 E))
        (qMul
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))))
      (qMul (qSub (qMul (S11 S0) E) H11) (qHL S0 H11 H12 H22 E)) := by
  unfold secP S11 S12
  unfold qHL
  unfold detS S11 S12
  exact qRing_eq (qenv5 S0 H11 H12 H22 E)
    (RExpr.add (RExpr.mul (rSq rS11) rSecP) (rSq rK))
    (RExpr.mul (RExpr.sub (RExpr.mul rS11 rE) rH11) rHL)
    rfl

/-- The Heitler-London domination. -/
private theorem hl_domination (S0 H11 H12 H22 E : RatV3)
    (h : qEq (qMul (S11 S0) E) H11) :
    qEq
      (qMul (qMul (S11 S0) (S11 S0)) (secP S0 H11 H12 H22 E))
      (qNeg
        (qMul
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11)))) := by
  have hX : qEq (qSub (qMul (S11 S0) E) H11) qZero :=
    (qEq_iff_qSub_zero (qMul (S11 S0) E) H11).mp h
  have hXq : qEq
      (qMul (qSub (qMul (S11 S0) E) H11) (qHL S0 H11 H12 H22 E)) qZero := by
    have h1 : qEq
        (qMul (qSub (qMul (S11 S0) E) H11) (qHL S0 H11 H12 H22 E))
        (qMul qZero (qHL S0 H11 H12 H22 E)) :=
      qEq_congr_mul hX (qEq_refl _)
    exact qEq_trans h1 (qEq_zero_mul _)
  have hsum : qEq
      (qAdd
        (qMul (qMul (S11 S0) (S11 S0)) (secP S0 H11 H12 H22 E))
        (qMul
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))))
      qZero :=
    qEq_trans (hl_certificate S0 H11 H12 H22 E) hXq
  exact qEq_neg_of_qAdd_eq_zero hsum

/-- **`T.MO.2.1`** the Weinbaum secular and variational theorem. -/
theorem MO2_weinbaum_singlet_secular_variational :
    MO2_weinbaum_singlet_secular_variational_stmt := by
  unfold MO2_weinbaum_singlet_secular_variational_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S0
    exact detS_sq S0
  · intro S0
    exact detS_factor S0
  · intro S0 H11 H12 H22 E
    exact gu_identity S0 H11 H12 H22 E
  · intro S0 H11 H12 H22 E h
    exact mo_domination S0 H11 H12 H22 E h
  · intro S0 H11 H12 H22 E h hne
    exact mo_strict S0 H11 H12 H22 E h hne
  · intro S0 H11 H12 H22 E
    exact hl_certificate S0 H11 H12 H22 E
  · intro S0 H11 H12 H22 E h
    exact hl_domination S0 H11 H12 H22 E h

/-! ## B. the united-atom and dissociated-atom closures -/

private def rRho : RExpr := rV 0

private def rR2 : RExpr := rSq rRho

private def rR3 : RExpr := RExpr.mul rRho rR2

private def rR4 : RExpr := RExpr.mul rRho rR3

private def rR5 : RExpr := RExpr.mul rRho rR4

private def rR6 : RExpr := RExpr.mul rRho rR5

private def rNumL3 : RExpr :=
  RExpr.sub
    (RExpr.mul
      (RExpr.add
        (RExpr.add (RExpr.mul (rC 16) rR2) (RExpr.mul (rC 2) rRho))
        (rC 5))
      (RExpr.sub
        (RExpr.add
          (RExpr.sub (rC 6) (RExpr.mul (rC 6) rRho))
          (RExpr.mul (rC 3) rR2))
        rR3))
    (RExpr.mul
      (RExpr.add (RExpr.mul (rC 2) rRho) (rC 5))
      (RExpr.sub
        (RExpr.add
          (RExpr.sub (rC 6) (RExpr.mul (rC 18) rRho))
          (RExpr.mul (rC 27) rR2))
        (RExpr.mul (rC 27) rR3)))

private def rNumL3Rhs : RExpr :=
  RExpr.sub
    (RExpr.add
      (RExpr.sub (RExpr.mul (rC 60) rRho) (RExpr.mul (rC 14) rR3))
      (RExpr.mul (rC 100) rR4))
    (RExpr.mul (rC 16) rR5)

private def rNumJ3 : RExpr :=
  RExpr.sub (rC 72)
    (RExpr.mul
      (RExpr.sub
        (RExpr.add
          (RExpr.sub (rC 3) (RExpr.mul (rC 6) rRho))
          (RExpr.mul (rC 6) rR2))
        (RExpr.mul (rC 4) rR3))
      (RExpr.add
        (RExpr.add
          (RExpr.add (rC 24) (RExpr.mul (rC 33) rRho))
          (RExpr.mul (rC 18) rR2))
        (RExpr.mul (rC 4) rR3)))

private def rNumJ3Rhs : RExpr :=
  RExpr.add
    (RExpr.add
      (RExpr.add
        (RExpr.sub (RExpr.mul (rC 45) rRho) (RExpr.mul (rC 6) rR3))
        (RExpr.mul (rC 48) rR4))
      (RExpr.mul (rC 48) rR5))
    (RExpr.mul (rC 16) rR6)

/-- The united-atom hybrid numerator expansion. -/
private theorem numL3_expansion (rho : RatV3) :
    qEq (numL3 rho)
      (qSub
        (qAdd
          (qSub (qMul (qOfInt 60) rho)
            (qMul (qOfInt 14) (qMul rho (qMul rho rho))))
          (qMul (qOfInt 100) (qMul rho (qMul rho (qMul rho rho)))))
        (qMul (qOfInt 16)
          (qMul rho (qMul rho (qMul rho (qMul rho rho)))))) := by
  unfold numL3
  exact qRing_eq (qenv1 rho) rNumL3 rNumL3Rhs rfl

/-- The united-atom Coulomb numerator expansion. -/
private theorem numJ3_expansion (rho : RatV3) :
    qEq (numJ3 rho)
      (qAdd
        (qAdd
          (qAdd
            (qSub (qMul (qOfInt 45) rho)
              (qMul (qOfInt 6) (qMul rho (qMul rho rho))))
            (qMul (qOfInt 48) (qMul rho (qMul rho (qMul rho rho)))))
          (qMul (qOfInt 48)
            (qMul rho (qMul rho (qMul rho (qMul rho rho))))))
        (qMul (qOfInt 16)
          (qMul rho (qMul rho (qMul rho (qMul rho (qMul rho rho))))))) := by
  unfold numJ3
  exact qRing_eq (qenv1 rho) rNumJ3 rNumJ3Rhs rfl

/-- The dissociated-atom secular factorization. -/
private theorem dissociated_secP (E : RatV3) :
    qEq (secP qZero (qNeg qOne) qZero (qNeg q3_8) E)
      (qMul (qSub (qNeg qOne) E) (qSub (qNeg q3_8) E)) := by
  unfold secP S11 S12
  exact qRing_eq (qenv2 E (qNeg q3_8))
    (RExpr.sub
      (RExpr.mul
        (RExpr.sub (RExpr.neg (rC 1))
          (RExpr.mul (RExpr.add (rC 1) (RExpr.mul (rC 0) (rC 0))) (rV 0)))
        (RExpr.sub (rV 1)
          (RExpr.mul (RExpr.add (rC 1) (RExpr.mul (rC 0) (rC 0))) (rV 0))))
      (rSq
        (RExpr.sub (rC 0)
          (RExpr.mul (RExpr.mul (rC 2) (rC 0)) (rV 0)))))
    (RExpr.mul
      (RExpr.sub (RExpr.neg (rC 1)) (rV 0))
      (RExpr.sub (rV 1) (rV 0)))
    rfl

/-- **`T.MO.2.2`** the united-atom and dissociated-atom closures. -/
theorem MO2_united_atom_and_dissociation_closures :
    MO2_united_atom_and_dissociation_closures_stmt := by
  unfold MO2_united_atom_and_dissociation_closures_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rho
    exact numL3_expansion rho
  · intro rho
    exact numJ3_expansion rho
  · intro E
    exact dissociated_secP E
  · decide

/-! ## C. the isotopologue scaling and the zero-point dissociation -/

/-- The rotational rearrangement `((2 mu) re^2) B = (2 re^2)(mu B)`. -/
private theorem isoRot_rearr (mu B re : RatV3) :
    qEq
      (qMul (qMul (qMul (qOfInt 2) mu) (qMul re re)) B)
      (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu B)) := by
  exact qRing_eq (qenv3 mu B re)
    (RExpr.mul
      (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (RExpr.mul (rV 2) (rV 2)))
      (rV 1))
    (RExpr.mul
      (RExpr.mul (rC 2) (RExpr.mul (rV 2) (rV 2)))
      (RExpr.mul (rV 0) (rV 1)))
    rfl

/-- The universal rotational isotopologue lock. -/
private theorem rot_lock (mu1 mu2 B1 B2 re me Ha : RatV3)
    (h1 : isoRotEq mu1 re B1 me Ha) (h2 : isoRotEq mu2 re B2 me Ha) :
    qEq
      (qMul (qMul (qOfInt 2) (qMul re re))
        (qSub (qMul mu1 B1) (qMul mu2 B2))) qZero := by
  have h1' : qEq
      (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu1 B1))
      (qMul me Ha) :=
    qEq_trans (qEq_symm (isoRot_rearr mu1 B1 re)) h1
  have h2' : qEq
      (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu2 B2))
      (qMul me Ha) :=
    qEq_trans (qEq_symm (isoRot_rearr mu2 B2 re)) h2
  have heq : qEq
      (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu1 B1))
      (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu2 B2)) :=
    qEq_trans h1' (qEq_symm h2')
  have hdiff : qEq
      (qSub
        (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu1 B1))
        (qMul (qMul (qOfInt 2) (qMul re re)) (qMul mu2 B2))) qZero :=
    (qEq_iff_qSub_zero _ _).mp heq
  exact qEq_trans (qEq_mul_sub (qMul (qOfInt 2) (qMul re re)) (qMul mu1 B1) (qMul mu2 B2)) hdiff

/-- The universal vibrational isotopologue lock. -/
private theorem vib_lock (mu1 mu2 w1sq w2sq cv me Ha : RatV3)
    (h1 : isoVibEq mu1 w1sq cv me Ha) (h2 : isoVibEq mu2 w2sq cv me Ha) :
    qEq (qMul mu1 w1sq) (qMul mu2 w2sq) :=
  qEq_trans h1 (qEq_symm h2)

/-- The square-root-free zero-point dissociation law. -/
private theorem zpe_lock (mu1 mu2 w1sq w2sq De D01 D02 : RatV3)
    (h : qEq (qMul mu1 w1sq) (qMul mu2 w2sq))
    (hD1 : zpeEq De D01 w1sq) (hD2 : zpeEq De D02 w2sq) :
    qEq
      (qMul mu1 (qMul (qOfInt 4) (qMul (qSub De D01) (qSub De D01))))
      (qMul mu2 (qMul (qOfInt 4) (qMul (qSub De D02) (qSub De D02)))) := by
  have ha : qEq
      (qMul mu1 w1sq)
      (qMul mu1 (qMul (qOfInt 4) (qMul (qSub De D01) (qSub De D01)))) :=
    qEq_congr_mul (qEq_refl mu1) (qEq_symm hD1)
  have hb : qEq
      (qMul mu2 w2sq)
      (qMul mu2 (qMul (qOfInt 4) (qMul (qSub De D02) (qSub De D02)))) :=
    qEq_congr_mul (qEq_refl mu2) (qEq_symm hD2)
  exact qEq_trans (qEq_symm ha) (qEq_trans h hb)

/-- **`T.MO.2.3`** the isotopologue scaling and zero-point dissociation
theorem. -/
theorem MO2_isotopologue_scaling_and_zpe_dissociation :
    MO2_isotopologue_scaling_and_zpe_dissociation_stmt := by
  unfold MO2_isotopologue_scaling_and_zpe_dissociation_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mu1 mu2 B1 B2 re me Ha h1 h2
    exact rot_lock mu1 mu2 B1 B2 re me Ha h1 h2
  · intro mu1 mu2 w1sq w2sq cv me Ha h1 h2
    exact vib_lock mu1 mu2 w1sq w2sq cv me Ha h1 h2
  · intro mu1 mu2 w1sq w2sq De D01 D02 h hD1 hD2
    exact zpe_lock mu1 mu2 w1sq w2sq De D01 D02 h hD1 hD2
  · unfold MO1.vibScaleEq MO1.rotScaleEq isoVibEq isoRotEq
    decide
