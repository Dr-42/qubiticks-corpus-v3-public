import Qubiticks.Era2.Strata6_Isotopic.IT12_DiscreteWeizsackerFromQB2_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.OrderKit

/-!
# IT.12 proofs — the discrete Weizsaecker chain from QB.2

Every universal statement of IT.12 is proved by qRing_eq reflection or by
kernel decide on closed rational claims.  No lemma, no Mathlib, no qInv and no
decimal literal enters; the axiom footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT12

open Qubiticks
open Qubiticks.RingKit

private def rV (i : Nat) : RExpr := RExpr.var i
private def rC (k : Int) : RExpr := RExpr.const k

private def env3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def env7 (a b c d e f g : RatV3) : Nat → RatV3 :=
  fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else if i = 4 then e else if i = 5 then f else g

theorem T_IT_12_1_isospin : T_IT_12_1_isospin_stmt := by
  intro A N Z
  unfold isoDS2Clear
  exact qRing_eq (env3 A N Z)
    (RExpr.sub (RExpr.mul (rC 2)
        (RExpr.add (RExpr.mul (RExpr.sub (RExpr.mul (rC 2) (rV 2)) (rV 0))
            (RExpr.sub (RExpr.mul (rC 2) (rV 2)) (rV 0)))
          (RExpr.mul (RExpr.sub (RExpr.mul (rC 2) (rV 1)) (rV 0))
            (RExpr.sub (RExpr.mul (rC 2) (rV 1)) (rV 0)))))
      (RExpr.mul (rC 4) (RExpr.mul (RExpr.sub (rV 1) (rV 2)) (RExpr.sub (rV 1) (rV 2)))))
    (RExpr.mul (rC 4) (RExpr.mul (RExpr.sub (rV 0) (RExpr.add (rV 1) (rV 2)))
        (RExpr.sub (rV 0) (RExpr.add (rV 1) (rV 2)))))
    (by decide)

theorem T_IT_12_1_mass_line : ∀ A N Z : RatV3,
    qEq A (qAdd N Z) → qEq (isoDS2Clear A N Z) (qMul (qOfInt 4) (qMul (qSub N Z) (qSub N Z))) := by
  intro A N Z h
  have hid := T_IT_12_1_isospin A N Z
  have hs : qEq (qSub A (qAdd N Z)) qZero := OrderKit.qSub_zero_of_eq h
  have hsq : qEq (qMul (qSub A (qAdd N Z)) (qSub A (qAdd N Z))) qZero :=
    qEq_trans (qEq_congr_mul hs hs) (qMul_zero _)
  have h4 : qEq (qMul (qOfInt 4) (qMul (qSub A (qAdd N Z)) (qSub A (qAdd N Z)))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl (qOfInt 4)) hsq) (qMul_zero _)
  exact OrderKit.qEq_of_sub_zero (qEq_trans hid h4)

/-- The cleared ratio identity: 6 h0 (av - aa ln2) = (6 h0 av - ln2) - ln2 (6 h0 aa - 1). -/
private theorem ratio_bridge_ident (h0 av aa ln2 : RatV3) :
    qEq (qMul (qMul (qOfInt 6) h0) (qSub av (qMul aa ln2)))
      (qSub (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)
        (qMul ln2 (qSub (qMul (qMul (qOfInt 6) h0) aa) qOne))) := by
  exact qRing_eq (fun i => if i = 0 then h0 else if i = 1 then av else if i = 2 then aa else ln2)
    (RExpr.mul (RExpr.mul (rC 6) (rV 0))
      (RExpr.sub (rV 1) (RExpr.mul (rV 2) (rV 3))))
    (RExpr.sub
      (RExpr.sub (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 1)) (rV 3))
      (RExpr.mul (rV 3) (RExpr.sub (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 2)) (rC 1))))
    (by decide)

/-- The cleared ratio bridge: the identity 6 h0 (av - aa ln2) =
(6 h0 av - ln2) - ln2 (6 h0 aa - 1), and the division-free implication that
0 < h0 with the two h0 relations forces av = aa ln2 (a_a/a_v = 1/ln 2). -/
theorem T_IT_12_1_ratio_bridge : T_IT_12_1_ratio_bridge_stmt := by
  unfold T_IT_12_1_ratio_bridge_stmt
  refine ⟨?_, ?_⟩
  · intro h0 av aa ln2
    exact ratio_bridge_ident h0 av aa ln2
  · intro h0 av aa ln2 h0pos h1 h2
    let c : RatV3 := qMul (qOfInt 6) h0
    have hcpos : qLt qZero c := by
      unfold c
      have h6 : qLt qZero (qOfInt 6) := by decide
      exact OrderKit.qMul_pos h6 h0pos
    -- the residual RHS vanishes: (6 h0 av - ln2) - ln2 (6 h0 aa - 1) = 0
    have hr1 : qEq (qSub (qMul (qMul (qOfInt 6) h0) av) ln2) qZero :=
      OrderKit.qSub_zero_of_eq h1
    have hsubo : qEq (qSub (qMul (qMul (qOfInt 6) h0) aa) qOne) qZero :=
      OrderKit.qSub_zero_of_eq h2
    have hln : qEq (qMul ln2 (qSub (qMul (qMul (qOfInt 6) h0) aa) qOne)) qZero :=
      qEq_trans (qEq_congr_mul (qEq_refl ln2) hsubo) (qMul_zero _)
    have hrhs : qEq (qSub (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)
        (qMul ln2 (qSub (qMul (qMul (qOfInt 6) h0) aa) qOne))) qZero := by
      exact qEq_trans (qEq_congr_sub hr1 hln) (qSub_self _)
    -- from the identity, the left product 6 h0 (av - aa ln2) = 0
    have hid := ratio_bridge_ident h0 av aa ln2
    have hzero : qEq (qMul (qMul (qOfInt 6) h0) (qSub av (qMul aa ln2))) qZero :=
      qEq_trans hid hrhs
    -- the product distributes: qEq (qSub (qMul c av) (qMul c (aa ln2))) (qMul c (av - aa ln2))
    have hdist : qEq (qSub (qMul c av) (qMul c (qMul aa ln2)))
        (qMul c (qSub av (qMul aa ln2))) := by
      unfold c
      exact qRing_eq (env3 h0 av (qMul aa ln2))
        (RExpr.sub (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 1))
          (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 2)))
        (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (RExpr.sub (rV 1) (rV 2)))
        (by decide)
    have hsubc : qEq (qSub (qMul c av) (qMul c (qMul aa ln2))) qZero :=
      qEq_trans hdist hzero
    have hEqMul : qEq (qMul c av) (qMul c (qMul aa ln2)) :=
      OrderKit.qEq_of_sub_zero hsubc
    exact OrderKit.qEq_cancel_mul_left hcpos hEqMul

theorem T_IT_12_2_radius : T_IT_12_2_radius_stmt := by
  unfold T_IT_12_2_radius_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro av aS ac ln2 invA h0 rho
    exact qRing_eq (env7 av aS ac ln2 invA h0 rho)
      (RExpr.sub (RExpr.mul (RExpr.mul (rC 45) (rV 3)) (rV 6)) (RExpr.mul (rC 26) (rV 5)))
      (RExpr.add (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (rC 45) (rV 6))
            (RExpr.sub (RExpr.mul (RExpr.mul (rC 6) (rV 5)) (rV 0)) (rV 3))))
          (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (rC 10) (rV 5)) (rV 6))
            (RExpr.sub (RExpr.mul (rC 26) (rV 1)) (RExpr.mul (rC 27) (rV 0))))))
        (RExpr.mul (RExpr.mul (rC 26) (rV 5)) (RExpr.sub (RExpr.mul (RExpr.mul (rC 10) (rV 1)) (rV 6)) (rC 1))))
      (by decide)
  · intro av aS ac ln2 invA h0 rho
    exact qRing_eq (env7 av aS ac ln2 invA h0 rho)
      (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.mul (rC 5) (rV 6)) (rV 4)) (rV 2)) (rC 3))
      (RExpr.add (RExpr.mul (RExpr.mul (rC 5) (rV 6))
            (RExpr.sub (RExpr.mul (rV 2) (rV 4)) (RExpr.mul (rC 6) (rV 1))))
        (RExpr.mul (rC 3) (RExpr.sub (RExpr.mul (RExpr.mul (rC 10) (rV 1)) (rV 6)) (rC 1))))
      (by decide)
  · decide
  · decide
  · intro L
    unfold IT10.e3DL
    exact qRing_eq (fun _ => L)
      (RExpr.mul (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0))) (RExpr.sub (rV 0) (rC 1)))
      (RExpr.sub (RExpr.mul (rC 3) (RExpr.mul (rV 0) (RExpr.mul (rV 0) (rV 0))))
        (RExpr.mul (rC 3) (RExpr.mul (rV 0) (rV 0))))
      (by decide)

theorem T_IT_12_2_automatic : ∀ av aS ac ln2 invA h0 rho : RatV3,
    qEq (qMul (qMul (qOfInt 6) h0) av) ln2 →
    qEq (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av) →
    qEq (qMul (qMul (qOfInt 10) aS) rho) qOne →
    qEq (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0) := by
  intro av aS ac ln2 invA h0 rho h1 h2 h3
  have hid := (T_IT_12_2_radius.1 av aS ac ln2 invA h0 rho)
  -- each residual bracket vanishes
  have hz1 : qEq (qMul (qMul (qOfInt 45) rho) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)) qZero := by
    have hb : qEq (qSub (qMul (qMul (qOfInt 6) h0) av) ln2) qZero := OrderKit.qSub_zero_of_eq h1
    exact qEq_trans (qEq_congr_mul (qEq_refl _) hb) (qMul_zero _)
  have hz2 : qEq (qMul (qMul (qMul (qOfInt 10) h0) rho) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av))) qZero := by
    have hb : qEq (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)) qZero := OrderKit.qSub_zero_of_eq h2
    exact qEq_trans (qEq_congr_mul (qEq_refl _) hb) (qMul_zero _)
  have hz3 : qEq (qMul (qMul (qOfInt 26) h0) (qSub (qMul (qMul (qOfInt 10) aS) rho) qOne)) qZero := by
    have hb : qEq (qSub (qMul (qMul (qOfInt 10) aS) rho) qOne) qZero := OrderKit.qSub_zero_of_eq h3
    exact qEq_trans (qEq_congr_mul (qEq_refl _) hb) (qMul_zero _)
  -- the three residuals are zero, so their sum vanishes and the identity gives
  -- 45 ln2 rho - 26 h0 exactly equal to zero.
  have hazL : ∀ {u v : RatV3}, qEq u qZero → qEq v qZero → qEq (qAdd u v) qZero := by
    intro u v hu hv
    have hu' : u.num = 0 := by simpa [qEq, qZero] using hu
    have hv' : v.num = 0 := by simpa [qEq, qZero] using hv
    simp [qEq, qAdd, qZero]
    rw [hu', hv']
    simp
  have hneg1 : qEq (qNeg (qMul (qMul (qOfInt 45) rho) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2))) qZero := by
    simpa [qNeg, qZero] using (qEq_congr_neg hz1)
  have hneg2 : qEq (qNeg (qMul (qMul (qMul (qOfInt 10) h0) rho) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))) qZero := by
    simpa [qNeg, qZero] using (qEq_congr_neg hz2)
  have hsum : qEq (qAdd (qAdd (qNeg (qMul (qMul (qOfInt 45) rho) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)))
        (qNeg (qMul (qMul (qMul (qOfInt 10) h0) rho) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))))
      (qMul (qMul (qOfInt 26) h0) (qSub (qMul (qMul (qOfInt 10) aS) rho) qOne))) qZero :=
    hazL (hazL hneg1 hneg2) hz3
  exact OrderKit.qEq_of_sub_zero (qEq_trans hid hsum)

theorem T_IT_12_3_valley : T_IT_12_3_valley_stmt := by
  unfold T_IT_12_3_valley_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro aa cA invA Z A
    unfold weizLeft
    rfl
  · intro aa ln2 invA r Z A
    unfold weizRight
    rfl
  · intro av aa aS ac ln2 invA r cA Z A
    unfold IT11.valleyRedL weizLeft weizRight
    exact qRing_eq (fun i => if i = 0 then aa else if i = 1 then cA else if i = 2 then invA
        else if i = 3 then Z else if i = 4 then A else if i = 5 then r else ln2)
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rC 26) (rV 2))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 4) (rV 0)) (rV 1)) (rV 3))
            (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 4))))
        (RExpr.mul (RExpr.mul (rC 2) (rV 0))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 52) (rV 2)) (RExpr.mul (RExpr.mul (rC 81) (rV 6)) (rV 5))) (rV 3))
            (RExpr.mul (RExpr.mul (rC 26) (rV 2)) (rV 4)))))
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rC 26) (rV 2))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 4) (rV 0)) (rV 1)) (rV 3))
            (RExpr.mul (RExpr.mul (rC 2) (rV 0)) (rV 4))))
        (RExpr.mul (RExpr.mul (rC 2) (rV 0))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 52) (rV 2)) (RExpr.mul (RExpr.mul (rC 81) (rV 6)) (rV 5))) (rV 3))
            (RExpr.mul (RExpr.mul (rC 26) (rV 2)) (rV 4)))))
      (by decide)



/-- The valley implication: under the five discrete relations six h0 av = ln2,
six h0 aa = one, twenty-six aS = twenty-seven av, ac invA = six aS and cA = ac r,
the difference of the two sides of the eighty-one/fifty-two/twenty-six valley
equation is exactly zero (weizLeft = weizRight).  The difference is decomposed
by reflection into the four residual brackets of IT.11, each bracket vanishes by
a certificate OrderKit.qSub_zero_of_eq (with av = aa ln2 derived division-free
from the two h0 relations), the sum of the four zero products is closed hit by
hit, then OrderKit.qEq_of_sub_zero yields the equality.  Axiom footprint:
{propext, Quot.sound}. -/
theorem T_IT_12_3_valley_implication :
    ∀ (h0 aa aS av ln2 invA ac cA r Z A : RatV3),
      qEq (qMul (qMul (qOfInt 6) h0) av) ln2 →
      qEq (qMul (qMul (qOfInt 6) h0) aa) qOne →
      qEq (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av) →
      qEq (qMul ac invA) (qMul (qOfInt 6) aS) →
      qEq cA (qMul ac r) →
      qEq (qSub (weizLeft aa cA invA Z A) (weizRight aa ln2 invA r Z A)) qZero := by
  intro h0 aa aS av ln2 invA ac cA r Z A h1 h2 h3 h4 h5
  let env : Nat → RatV3 := fun i =>
    if i = 0 then av else if i = 1 then aa else if i = 2 then aS else if i = 3 then ac
    else if i = 4 then ln2 else if i = 5 then invA else if i = 6 then r
    else if i = 7 then cA else if i = 8 then Z else A
  -- av = aa ln2, division-free from six h0 av = ln2 and six h0 aa = one.
  have hAvLn : qEq av (qMul aa ln2) := by
    have hL : qEq (qMul aa ln2) (qMul aa (qMul (qMul (qOfInt 6) h0) av)) :=
      qEq_congr_mul (qEq_refl aa) (qEq_symm h1)
    have hSwap : qEq (qMul aa (qMul (qMul (qOfInt 6) h0) av))
        (qMul (qMul (qMul (qOfInt 6) h0) aa) av) :=
      qRing_eq (fun j => if j = 0 then h0 else if j = 1 then aa else if j = 2 then av else av)
        (RExpr.mul (rV 1) (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 2)))
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 6) (rV 0)) (rV 1)) (rV 2))
        (by decide)
    have h2' : qEq (qMul (qMul (qMul (qOfInt 6) h0) aa) av) (qMul qOne av) :=
      qEq_congr_mul h2 (qEq_refl av)
    have hOne : qEq (qMul qOne av) av :=
      qRing_eq (fun _ => av) (RExpr.mul (rC 1) (rV 0)) (rV 0) (by decide)
    exact qEq_symm (qEq_trans (qEq_trans (qEq_trans hL hSwap) h2') hOne)
  -- the four residual brackets vanish
  have b1 : qEq (qSub cA (qMul ac r)) qZero := OrderKit.qSub_zero_of_eq h5
  have b2 : qEq (qSub (qMul ac invA) (qMul (qOfInt 6) aS)) qZero := OrderKit.qSub_zero_of_eq h4
  have b3 : qEq (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)) qZero := OrderKit.qSub_zero_of_eq h3
  have b4 : qEq (qSub av (qMul aa ln2)) qZero := OrderKit.qSub_zero_of_eq hAvLn
  -- residual products are zero
  have z1 : qEq (qMul (qMul (qMul (qOfInt 26) invA) Z) (qSub cA (qMul ac r))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl _) b1) (qMul_zero _)
  have z2 : qEq (qMul (qMul (qMul (qOfInt 26) r) Z) (qSub (qMul ac invA) (qMul (qOfInt 6) aS))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl _) b2) (qMul_zero _)
  have z3 : qEq (qMul (qMul (qMul (qOfInt 6) r) Z) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl _) b3) (qMul_zero _)
  have z4 : qEq (qMul (qMul (qMul (qOfInt 162) r) Z) (qSub av (qMul aa ln2))) qZero :=
    qEq_trans (qEq_congr_mul (qEq_refl _) b4) (qMul_zero _)
  -- sum of zero products is zero
  have hazL : ∀ {u v : RatV3}, qEq u qZero → qEq v qZero → qEq (qAdd u v) qZero := by
    intro u v hu hv
    have hu' : u.num = 0 := by simpa [qEq, qZero] using hu
    have hv' : v.num = 0 := by simpa [qEq, qZero] using hv
    simp [qEq, qAdd, qZero]
    rw [hu', hv']
    simp
  have s12 : qEq (qAdd (qMul (qMul (qMul (qOfInt 26) invA) Z) (qSub cA (qMul ac r)))
      (qMul (qMul (qMul (qOfInt 26) r) Z) (qSub (qMul ac invA) (qMul (qOfInt 6) aS)))) qZero :=
    hazL z1 z2
  have s34 : qEq (qAdd (qMul (qMul (qMul (qOfInt 6) r) Z) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))
      (qMul (qMul (qMul (qOfInt 162) r) Z) (qSub av (qMul aa ln2)))) qZero :=
    hazL z3 z4
  have sAll : qEq (qAdd (qAdd (qMul (qMul (qMul (qOfInt 26) invA) Z) (qSub cA (qMul ac r)))
        (qMul (qMul (qMul (qOfInt 26) r) Z) (qSub (qMul ac invA) (qMul (qOfInt 6) aS))))
        (qAdd (qMul (qMul (qMul (qOfInt 6) r) Z) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))
          (qMul (qMul (qMul (qOfInt 162) r) Z) (qSub av (qMul aa ln2))))) qZero :=
    hazL s12 s34
  -- the reflected decomposition of the difference
  have hd : qEq (qSub (weizLeft aa cA invA Z A) (weizRight aa ln2 invA r Z A))
      (qAdd (qAdd (qMul (qMul (qMul (qOfInt 26) invA) Z) (qSub cA (qMul ac r)))
          (qMul (qMul (qMul (qOfInt 26) r) Z) (qSub (qMul ac invA) (qMul (qOfInt 6) aS))))
          (qAdd (qMul (qMul (qMul (qOfInt 6) r) Z) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))
            (qMul (qMul (qMul (qOfInt 162) r) Z) (qSub av (qMul aa ln2))))) := by
    unfold weizLeft weizRight
    exact qRing_eq env
      (RExpr.sub
        (RExpr.mul (RExpr.mul (rC 26) (rV 5))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 4) (rV 1)) (rV 7)) (rV 8))
            (RExpr.mul (RExpr.mul (rC 2) (rV 1)) (rV 9))))
        (RExpr.mul (RExpr.mul (rC 2) (rV 1))
          (RExpr.sub (RExpr.mul (RExpr.add (RExpr.mul (rC 52) (rV 5)) (RExpr.mul (RExpr.mul (rC 81) (rV 4)) (rV 6))) (rV 8))
            (RExpr.mul (RExpr.mul (rC 26) (rV 5)) (rV 9)))))
      (RExpr.add (RExpr.add
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 26) (rV 5)) (rV 8)) (RExpr.sub (rV 7) (RExpr.mul (rV 3) (rV 6))))
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 26) (rV 6)) (rV 8)) (RExpr.sub (RExpr.mul (rV 3) (rV 5)) (RExpr.mul (rC 6) (rV 2)))))
        (RExpr.add
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 6) (rV 6)) (rV 8)) (RExpr.sub (RExpr.mul (rC 26) (rV 2)) (RExpr.mul (rC 27) (rV 0))))
        (RExpr.mul (RExpr.mul (RExpr.mul (rC 162) (rV 6)) (rV 8)) (RExpr.sub (rV 0) (RExpr.mul (rV 1) (rV 4))))))
      (by decide)
  exact qEq_trans hd sAll

end IT12

end Qubiticks
