import Qubiticks.Era0.Strata1_Qubitic.QB13_ConstructiveTrigAndKoideCutClosure_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.CutTrigKit

/-!
Era 0 - Stratum 1 (Qubitic) - QB.13 - constructive trigonometry and the Koide
cut closure: PROOFS.

The algebraic addition, double-angle and 120-degree certificates are certified
by the RingKit reflection `qRing_eq`; the pi/4 and pi/3 enclosures are
kernel-decided rational truncations and the cut lifts are the committed
`BT3a` alternating truncation brackets `btsr_cos_low` / `btsr_cos_high`.
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace QB13

open Qubiticks

open Qubiticks.RingKit

/-! ## Reflection environments, RExpr abbreviations and helpers -/

private def qenv2 (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

private def qenv4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def qenv5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else e

private def rV (i : Nat) : RExpr := RExpr.var i

private def rC (k : Int) : RExpr := RExpr.const k

/-- A slot expression for `c0`. -/
private def eC0 : RExpr := rV 0

/-- A slot expression for `c1` (with `qHalf` at variable 4). -/
private def eC1 : RExpr :=
  RExpr.mul (rV 4) (RExpr.sub (RExpr.neg (rV 0)) (RExpr.mul (rV 2) (rV 1)))

/-- A slot expression for `c2`. -/
private def eC2 : RExpr :=
  RExpr.mul (rV 4) (RExpr.add (RExpr.neg (rV 0)) (RExpr.mul (rV 2) (rV 1)))

/-- A slot expression for `s0`. -/
private def eS0 : RExpr := rV 1

/-- A slot expression for `s1`. -/
private def eS1 : RExpr :=
  RExpr.mul (rV 4) (RExpr.add (RExpr.neg (rV 1)) (RExpr.mul (rV 2) (rV 0)))

/-- A slot expression for `s2`. -/
private def eS2 : RExpr :=
  RExpr.mul (rV 4) (RExpr.sub (RExpr.neg (rV 1)) (RExpr.mul (rV 2) (rV 0)))

private def eSumSq3 (a b d : RExpr) : RExpr :=
  RExpr.add (RExpr.add (RExpr.mul a a) (RExpr.mul b b)) (RExpr.mul d d)

private def eDesiredC : RExpr :=
  RExpr.add
    (RExpr.mul (rC 3)
      (RExpr.sub
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
        (rC 1)))
    (RExpr.mul
      (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))
      (RExpr.mul (rV 1) (rV 1)))

private def eDesiredS : RExpr :=
  RExpr.add
    (RExpr.mul (rC 3)
      (RExpr.sub
        (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
        (rC 1)))
    (RExpr.mul
      (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))
      (RExpr.mul (rV 0) (rV 0)))

private def eH2Sub : RExpr :=
  RExpr.sub (RExpr.mul (rC 4) (RExpr.mul (rV 4) (rV 4))) (rC 1)

private def eExtraH : RExpr :=
  RExpr.mul eH2Sub
    (RExpr.add (RExpr.mul (rV 0) (rV 0))
      (RExpr.mul (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 1) (rV 1))))

private def eExtraS : RExpr :=
  RExpr.mul eH2Sub
    (RExpr.add (RExpr.mul (rV 1) (rV 1))
      (RExpr.mul (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 0) (rV 0))))

private def eZ0 : RExpr := RExpr.add (rC 1) (RExpr.mul (rV 3) eC0)

private def eZ1 : RExpr := RExpr.add (rC 1) (RExpr.mul (rV 3) eC1)

private def eZ2 : RExpr := RExpr.add (rC 1) (RExpr.mul (rV 3) eC2)

private def eDesiredZ : RExpr :=
  RExpr.add
    (RExpr.mul (rC 3) (RExpr.sub (RExpr.mul (rV 3) (rV 3)) (rC 2)))
    (RExpr.mul (RExpr.mul (rV 3) (rV 3))
      (RExpr.add
        (RExpr.mul (rC 3)
          (RExpr.sub
            (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
            (rC 1)))
        (RExpr.mul
          (RExpr.sub (RExpr.mul (rV 2) (rV 2)) (rC 3))
          (RExpr.mul (rV 1) (rV 1)))))

private def eExtraZ : RExpr :=
  RExpr.add
    (RExpr.mul (RExpr.mul (rC 4) (rV 3))
      (RExpr.mul
        (RExpr.sub (rC 1) (RExpr.mul (rC 2) (rV 4)))
        (rV 0)))
    (RExpr.mul eH2Sub
      (RExpr.mul (RExpr.mul (rV 3) (rV 3))
        (RExpr.add (RExpr.mul (rV 0) (rV 0))
          (RExpr.mul (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 1) (rV 1))))))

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

private theorem qEq_zero_mul_of_right (x : RatV3) {a : RatV3} (h : qEq a qZero) :
    qEq (qMul x a) qZero := by
  have hm : qEq (qMul x a) (qMul x qZero) := qEq_congr_mul (qEq_refl x) h
  exact qEq_trans hm (qMul_zero x)

private theorem qEq_of_two_mul_eq_three (x : RatV3)
    (h : qEq (qMul (qOfInt 2) x) (qOfInt 3)) : qEq x q3_2 := by
  unfold qEq qMul qOfInt at h
  unfold qEq q3_2 at ⊢
  dsimp at h ⊢
  omega

private theorem qEq_of_two_mul_eq_twelve (x : RatV3)
    (h : qEq (qMul (qOfInt 2) x) (qOfInt 12)) : qEq x (qOfInt 6) := by
  unfold qEq qMul qOfInt at h
  unfold qEq qOfInt at ⊢
  dsimp at h ⊢
  omega

/-! ## Section 1: the cosine-triple and Koide algebra -/

private theorem trig_add (ca sa cb sb : RatV3) :
    qEq
      (qAdd
        (qMul (qSub (qMul ca cb) (qMul sa sb))
          (qSub (qMul ca cb) (qMul sa sb)))
        (qMul (qAdd (qMul sa cb) (qMul ca sb))
          (qAdd (qMul sa cb) (qMul ca sb))))
      (qMul (qAdd (qMul ca ca) (qMul sa sa))
        (qAdd (qMul cb cb) (qMul sb sb))) := by
  exact qRing_eq (qenv4 ca sa cb sb)
    (RExpr.add
      (RExpr.mul
        (RExpr.sub (RExpr.mul (rV 0) (rV 2)) (RExpr.mul (rV 1) (rV 3)))
        (RExpr.sub (RExpr.mul (rV 0) (rV 2)) (RExpr.mul (rV 1) (rV 3))))
      (RExpr.mul
        (RExpr.add (RExpr.mul (rV 1) (rV 2)) (RExpr.mul (rV 0) (rV 3)))
        (RExpr.add (RExpr.mul (rV 1) (rV 2)) (RExpr.mul (rV 0) (rV 3)))))
    (RExpr.mul
      (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
      (RExpr.add (RExpr.mul (rV 2) (rV 2)) (RExpr.mul (rV 3) (rV 3))))
    rfl

private theorem trig_double (ca sa : RatV3) :
    qEq
      (qAdd
        (qMul (qSub (qMul ca ca) (qMul sa sa))
          (qSub (qMul ca ca) (qMul sa sa)))
        (qMul (qMul (qOfInt 2) (qMul ca sa))
          (qMul (qOfInt 2) (qMul ca sa))))
      (qMul (qAdd (qMul ca ca) (qMul sa sa))
        (qAdd (qMul ca ca) (qMul sa sa))) := by
  exact qRing_eq (qenv2 ca sa)
    (RExpr.add
      (RExpr.mul
        (RExpr.sub (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
        (RExpr.sub (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
      (RExpr.mul
        (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 1)))
        (RExpr.mul (rC 2) (RExpr.mul (rV 0) (rV 1)))))
    (RExpr.mul
      (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1)))
      (RExpr.add (RExpr.mul (rV 0) (rV 0)) (RExpr.mul (rV 1) (rV 1))))
    rfl

private theorem one_sub_two_half_zero :
    qEq (qSub qOne (qMul (qOfInt 2) qHalf)) qZero := by
  decide

private theorem four_half_sq_sub_one_zero :
    qEq (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne) qZero := by
  decide

private theorem c_sum_gen (c s r3 : RatV3) :
    qEq (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3))
      (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c) := by
  unfold c0 c1 c2
  exact qRing_eq (qenv5 c s r3 qZero qHalf)
    (RExpr.add (RExpr.add (rV 0) eC1) eC2)
    (RExpr.mul (RExpr.sub (rC 1) (RExpr.mul (rC 2) (rV 4))) (rV 0))
    rfl

private theorem s_sum_gen (c s r3 : RatV3) :
    qEq (qAdd (qAdd (s0 s) (s1 c s r3)) (s2 c s r3))
      (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) s) := by
  unfold s0 s1 s2
  exact qRing_eq (qenv5 c s r3 qZero qHalf)
    (RExpr.add (RExpr.add (rV 1) eS1) eS2)
    (RExpr.mul (RExpr.sub (rC 1) (RExpr.mul (rC 2) (rV 4))) (rV 1))
    rfl

private theorem z_sum_gen (c s r3 r2 : RatV3) :
    qEq (qAdd (qAdd (zk (c0 c) r2) (zk (c1 c s r3) r2)) (zk (c2 c s r3) r2))
      (qAdd (qOfInt 3)
        (qMul r2 (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3)))) := by
  unfold zk c0 c1 c2
  exact qRing_eq (qenv5 c s r3 r2 qHalf)
    (RExpr.add (RExpr.add eZ0 eZ1) eZ2)
    (RExpr.add (rC 3)
      (RExpr.mul (rV 3) (RExpr.add (RExpr.add (rV 0) eC1) eC2)))
    rfl

private theorem c_quad_gen (c s r3 : RatV3) :
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3))) (qOfInt 3))
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
          (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))
        (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
          (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s))))) := by
  unfold sumSq3 c0 c1 c2
  exact qRing_eq (qenv5 c s r3 qZero qHalf)
    (RExpr.sub (RExpr.mul (rC 2) (eSumSq3 eC0 eC1 eC2)) (rC 3))
    (RExpr.add eDesiredC eExtraH)
    rfl

private theorem s_quad_gen (c s r3 : RatV3) :
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (s0 s) (s1 c s r3) (s2 c s r3))) (qOfInt 3))
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
          (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c)))
        (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
          (qAdd (qMul s s) (qMul (qMul r3 r3) (qMul c c))))) := by
  unfold sumSq3 s0 s1 s2
  exact qRing_eq (qenv5 c s r3 qZero qHalf)
    (RExpr.sub (RExpr.mul (rC 2) (eSumSq3 eS0 eS1 eS2)) (rC 3))
    (RExpr.add eDesiredS eExtraS)
    rfl

private theorem c_expand_gen (c s r3 : RatV3) :
    qEq
      (qAdd
        (qAdd
          (qSub (qMul (qOfInt 2) (qMul (c0 c) (c0 c))) qOne)
          (qSub (qMul (qOfInt 2) (qMul (c1 c s r3) (c1 c s r3))) qOne))
        (qSub (qMul (qOfInt 2) (qMul (c2 c s r3) (c2 c s r3))) qOne))
      (qSub (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3))) (qOfInt 3)) := by
  unfold sumSq3 c0 c1 c2
  exact qRing_eq (qenv5 c s r3 qZero qHalf)
    (RExpr.add
      (RExpr.add
        (RExpr.sub (RExpr.mul (rC 2) (RExpr.mul eC0 eC0)) (rC 1))
        (RExpr.sub (RExpr.mul (rC 2) (RExpr.mul eC1 eC1)) (rC 1)))
      (RExpr.sub (RExpr.mul (rC 2) (RExpr.mul eC2 eC2)) (rC 1)))
    (RExpr.sub (RExpr.mul (rC 2) (eSumSq3 eC0 eC1 eC2)) (rC 3))
    rfl

private theorem koide_gen (c s r3 r2 : RatV3) :
    qEq
      (qSub
        (qMul (qOfInt 2)
          (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2) (zk (c2 c s r3) r2)))
        (qOfInt 12))
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
          (qMul (qMul r2 r2)
            (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
              (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))))
        (qAdd
          (qMul (qMul (qOfInt 4) r2)
            (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c))
          (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
            (qMul (qMul r2 r2)
              (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s))))))) := by
  unfold sumSq3 zk c0 c1 c2
  exact qRing_eq (qenv5 c s r3 r2 qHalf)
    (RExpr.sub (RExpr.mul (rC 2) (eSumSq3 eZ0 eZ1 eZ2)) (rC 12))
    (RExpr.add eDesiredZ eExtraZ)
    rfl

private theorem c_sum_zero (c s r3 : RatV3) :
    qEq (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3)) qZero := by
  have h0 : qEq (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c) qZero :=
    qEq_zero_mul_of_left one_sub_two_half_zero c
  exact qEq_trans (c_sum_gen c s r3) h0

private theorem s_sum_zero (c s r3 : RatV3) :
    qEq (qAdd (qAdd (s0 s) (s1 c s r3)) (s2 c s r3)) qZero := by
  have h0 : qEq (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) s) qZero :=
    qEq_zero_mul_of_left one_sub_two_half_zero s
  exact qEq_trans (s_sum_gen c s r3) h0

private theorem z_sum_three (c s r3 r2 : RatV3) :
    qEq (qAdd (qAdd (zk (c0 c) r2) (zk (c1 c s r3) r2)) (zk (c2 c s r3) r2))
      (qOfInt 3) := by
  have hprod : qEq
      (qMul r2 (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3))) qZero :=
    qEq_zero_mul_of_right r2 (c_sum_zero c s r3)
  have h3 : qEq
      (qAdd (qOfInt 3)
        (qMul r2 (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3)))) (qOfInt 3) := by
    have h := qEq_congr_add (qEq_refl (qOfInt 3)) hprod
    exact qEq_trans h (qAdd_zero (qOfInt 3))
  exact qEq_trans (z_sum_gen c s r3 r2) h3

private theorem c_quad (c s r3 : RatV3) :
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3))) (qOfInt 3))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))) := by
  have hextra : qEq
      (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
        (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s)))) qZero :=
    qEq_zero_mul_of_left four_half_sq_sub_one_zero _
  have hdesired : qEq
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
          (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))
        (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
          (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s)))))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))) := by
    have h := qEq_congr_add
      (qEq_refl (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))) hextra
    exact qEq_trans h (qAdd_zero _)
  exact qEq_trans (c_quad_gen c s r3) hdesired

private theorem s_quad (c s r3 : RatV3) :
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (s0 s) (s1 c s r3) (s2 c s r3))) (qOfInt 3))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c))) := by
  have hextra : qEq
      (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
        (qAdd (qMul s s) (qMul (qMul r3 r3) (qMul c c)))) qZero :=
    qEq_zero_mul_of_left four_half_sq_sub_one_zero _
  have hdesired : qEq
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
          (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c)))
        (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
          (qAdd (qMul s s) (qMul (qMul r3 r3) (qMul c c)))))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c))) := by
    have h := qEq_congr_add
      (qEq_refl (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c)))) hextra
    exact qEq_trans h (qAdd_zero _)
  exact qEq_trans (s_quad_gen c s r3) hdesired

private theorem c_expand (c s r3 : RatV3) :
    qEq
      (qAdd
        (qAdd
          (qSub (qMul (qOfInt 2) (qMul (c0 c) (c0 c))) qOne)
          (qSub (qMul (qOfInt 2) (qMul (c1 c s r3) (c1 c s r3))) qOne))
        (qSub (qMul (qOfInt 2) (qMul (c2 c s r3) (c2 c s r3))) qOne))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))) := by
  exact qEq_trans (c_expand_gen c s r3) (c_quad c s r3)

private theorem koide (c s r3 r2 : RatV3) :
    qEq
      (qSub
        (qMul (qOfInt 2)
          (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2) (zk (c2 c s r3) r2)))
        (qOfInt 12))
      (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
        (qMul (qMul r2 r2)
          (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
            (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))))) := by
  have hterm1 : qEq
      (qMul (qMul (qOfInt 4) r2)
        (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c)) qZero := by
    have h0 : qEq (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c) qZero :=
      qEq_zero_mul_of_left one_sub_two_half_zero c
    exact qEq_zero_mul_of_right (qMul (qOfInt 4) r2) h0
  have hterm2 : qEq
      (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
        (qMul (qMul r2 r2)
          (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s))))) qZero :=
    qEq_zero_mul_of_left four_half_sq_sub_one_zero _
  have hextra : qEq
      (qAdd
        (qMul (qMul (qOfInt 4) r2)
          (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c))
        (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
          (qMul (qMul r2 r2)
            (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s)))))) qZero :=
    qEq_trans (qEq_congr_add hterm1 hterm2) (qZero_add qZero)
  have hdesired : qEq
      (qAdd
        (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
          (qMul (qMul r2 r2)
            (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
              (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))))
        (qAdd
          (qMul (qMul (qOfInt 4) r2)
            (qMul (qSub qOne (qMul (qOfInt 2) qHalf)) c))
          (qMul (qSub (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne)
            (qMul (qMul r2 r2)
              (qAdd (qMul c c) (qMul (qMul r3 r3) (qMul s s)))))))
      (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
        (qMul (qMul r2 r2)
          (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
            (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))))) := by
    have h := qEq_congr_add
      (qEq_refl (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
        (qMul (qMul r2 r2)
          (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
            (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))))) hextra
    exact qEq_trans h (qAdd_zero _)
  exact qEq_trans (koide_gen c s r3 r2) hdesired

/-- **`T.QB.13.1`** the constructive addition, double-angle and Koide Q = 2/3
certificates. -/
theorem QB13_trig_addition_and_koide_triple :
    QB13_trig_addition_and_koide_triple_stmt := by
  unfold QB13_trig_addition_and_koide_triple_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ca sa cb sb
    exact trig_add ca sa cb sb
  · intro ca sa
    exact trig_double ca sa
  · intro c s r3
    exact c_sum_zero c s r3
  · intro c s r3
    exact s_sum_zero c s r3
  · intro c s r3 r2
    exact z_sum_three c s r3 r2
  · intro c s r3
    exact c_quad c s r3
  · intro c s r3
    exact s_quad c s r3
  · intro c s r3
    exact c_expand c s r3
  · intro c s r3 r2
    exact koide c s r3 r2
  · intro c s r3 r2 hcs hr3 hr2
    have hcs0 : qEq (qSub (qAdd (qMul c c) (qMul s s)) qOne) qZero :=
      (qEq_iff_qSub_zero _ _).mp hcs
    have hr30 : qEq (qSub (qMul r3 r3) (qOfInt 3)) qZero :=
      (qEq_iff_qSub_zero _ _).mp hr3
    have hr20 : qEq (qSub (qMul r2 r2) (qOfInt 2)) qZero :=
      (qEq_iff_qSub_zero _ _).mp hr2
    let inner : RatV3 :=
      qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s))
    have hinner0 : qEq inner qZero := by
      have h1 : qEq
          (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne)) qZero :=
        qEq_zero_mul_of_right (qOfInt 3) hcs0
      have h2 : qEq
          (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)) qZero :=
        qEq_zero_mul_of_left hr30 (qMul s s)
      exact qEq_trans (qEq_congr_add h1 h2) (qZero_add qZero)
    have hsum32 : qEq (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3)) q3_2 := by
      have hDz : qEq
          (qSub (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3)))
            (qOfInt 3)) qZero :=
        qEq_trans (c_quad c s r3) hinner0
      have h2c : qEq
          (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3)))
          (qOfInt 3) :=
        (qEq_iff_qSub_zero _ _).mpr hDz
      exact qEq_of_two_mul_eq_three _ h2c
    have hsum6 : qEq
        (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2) (zk (c2 c s r3) r2))
        (qOfInt 6) := by
      have h3r20 : qEq
          (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2))) qZero :=
        qEq_zero_mul_of_right (qOfInt 3) hr20
      have hr2inner : qEq (qMul (qMul r2 r2) inner) qZero :=
        qEq_zero_mul_of_right (qMul r2 r2) hinner0
      have hdesiredZ0 : qEq
          (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
            (qMul (qMul r2 r2) inner)) qZero :=
        qEq_trans (qEq_congr_add h3r20 hr2inner) (qZero_add qZero)
      have hDz : qEq
          (qSub
            (qMul (qOfInt 2)
              (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2)
                (zk (c2 c s r3) r2)))
            (qOfInt 12)) qZero :=
        qEq_trans (koide c s r3 r2) hdesiredZ0
      have h2z : qEq
          (qMul (qOfInt 2)
            (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2)
              (zk (c2 c s r3) r2))) (qOfInt 12) :=
        (qEq_iff_qSub_zero _ _).mpr hDz
      exact qEq_of_two_mul_eq_twelve _ h2z
    exact ⟨hsum32, hsum6⟩

/-! ## Section 2: the pi/4 cut sandwich -/

private theorem pi_bounds :
    cLt (ofRat q314_100) piCut ∧ cLt piCut (ofRat q315_100) := by
  have h := T_BT_3_2_pi_isReal
  unfold T_BT_3_2_pi_isReal_stmt at h
  exact ⟨h.2.1, h.2.2⟩

private theorem x4Lo_sq_le :
    qLe (qMul x4Lo x4Lo) (qOfInt (16 : Int)) := by
  decide

/-- **`T.QB.13.2`** the constructive pi/4 cosine-square and epsilon sandwich. -/
theorem QB13_pi_quarter_cut_sandwich :
    QB13_pi_quarter_cut_sandwich_stmt := by
  unfold QB13_pi_quarter_cut_sandwich_stmt
  constructor
  · exact pi_bounds
  · constructor
    · decide
    · constructor
      · decide
      · constructor
        · decide
        · constructor
          · decide
          · constructor
            · decide
            · constructor
              · decide
              · constructor
                · decide
                · constructor
                  · decide
                  · constructor
                    · decide
                    · constructor
                      · decide
                      · constructor
                        · decide
                        · constructor
                          · decide
                          · constructor
                            · exact btsr_cos_low 1 x4Hi
                            · constructor
                              · exact btsr_cos_high 1 x4Lo x4Lo_sq_le
                              · exact CutTrigKit.cosCut_piQuarter_sq

/-! ## Section 3: the pi/3 - delta Koide ceilings -/

private theorem aLLo_sq_le :
    qLe (qMul aLLo aLLo) (qOfInt (16 : Int)) := by
  decide

private theorem aDLo_sq_le :
    qLe (qMul aDLo aDLo) (qOfInt (16 : Int)) := by
  decide

private theorem aULo_sq_le :
    qLe (qMul aULo aULo) (qOfInt (16 : Int)) := by
  decide

/-- **`T.QB.13.3`** the actual pi/3 - delta positivity ceilings in all three
Koide channels. -/
theorem QB13_pi_third_koide_ceilings :
    QB13_pi_third_koide_ceilings_stmt := by
  unfold QB13_pi_third_koide_ceilings_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pi_bounds
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact btsr_cos_low 1 aLHi
  · exact btsr_cos_high 1 aLLo aLLo_sq_le
  · exact btsr_cos_low 1 aDHi
  · exact btsr_cos_high 1 aDLo aDLo_sq_le
  · exact btsr_cos_low 1 aUHi
  · exact btsr_cos_high 1 aULo aULo_sq_le


private theorem channel_bounds (d : RatV3) (termLo termHi : RatV3)
    (haq : qEq termHi (qSub pi3Hi d)) (haqL : qEq (qSub pi3Lo d) termLo)
    (hsq : qLe (qMul termLo termLo) (qOfInt 16))
    (hlo0 : qLt qZero termLo) (hhi2 : qLe termHi qTwo) :
    cLe (ofRat (cosSum 3 termHi)) (cosCut (cSub CutTrigKit.piThird (ofRat d))) /\
    cLe (cosCut (cSub CutTrigKit.piThird (ofRat d))) (ofRat (cosSum 4 termLo)) := by
  let theta : Cut := cSub CutTrigKit.piThird (ofRat d)
  have thetaReal : IsReal theta := CutTrigKit.piThird_sub_delta_isReal d
  have hhi : cLe theta (ofRat termHi) := by
    have hsub : cLe (cSub CutTrigKit.piThird (ofRat d)) (ofRat (qSub pi3Hi d)) :=
      CutTrigKit.cSub_ofRat_le (Y := CutTrigKit.piThird) (hi := pi3Hi) (d := d) CutTrigKit.piThird_upper_21_20
    have heq : cEq (ofRat (qSub pi3Hi d)) (ofRat termHi) := bt2m_ofRat_congr (bt2n_qEq_symm _ _ haq)
    exact bt2_cLe_of_cEq_right heq hsub
  have hlo : cLe (ofRat termLo) theta := by
    have hsub : cLe (ofRat (qSub pi3Lo d)) (cSub CutTrigKit.piThird (ofRat d)) :=
      CutTrigKit.ofRat_le_cSub (Y := CutTrigKit.piThird) (lo := pi3Lo) (d := d) CutTrigKit.piThird_lower_157_150
    have heq : cEq (ofRat (qSub pi3Lo d)) (ofRat termLo) := bt2m_ofRat_congr haqL
    exact bt2_cLe_of_cEq heq hsub
  have htr := CutTrigKit.cosCut_between_of_rat_bounds theta thetaReal termLo termHi hlo0 hhi2 hlo hhi
  exact ⟨btl2_cLe_trans (btsr_cos_low 1 termHi) htr.1,
    btl2_cLe_trans htr.2 (btsr_cos_high 1 termLo hsq)⟩

/-- **`T.QB.13.4`** the pi/3 - delta Koide ceilings at the actual cut arguments. -/
theorem QB13_pi_third_cut_ceilings :
    QB13_pi_third_cut_ceilings_stmt := by
  unfold QB13_pi_third_cut_ceilings_stmt
  constructor
  · exact channel_bounds q2_9 aLLo aLHi (by decide : qEq aLHi (qSub pi3Hi q2_9))
      (by decide : qEq (qSub pi3Lo q2_9) aLLo) aLLo_sq_le (by decide : qLt qZero aLLo)
      (by decide : qLe aLHi qTwo)
  · constructor
    · exact channel_bounds q1_9 aDLo aDHi (by decide : qEq aDHi (qSub pi3Hi q1_9))
        (by decide : qEq (qSub pi3Lo q1_9) aDLo) aDLo_sq_le (by decide : qLt qZero aDLo)
        (by decide : qLe aDHi qTwo)
    · exact channel_bounds q2_27 aULo aUHi (by decide : qEq aUHi (qSub pi3Hi q2_27))
        (by decide : qEq (qSub pi3Lo q2_27) aULo) aULo_sq_le (by decide : qLt qZero aULo)
        (by decide : qLe aUHi qTwo)



end QB13

end Qubiticks