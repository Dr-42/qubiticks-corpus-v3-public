import Qubiticks.Era1.Strata3_Leptonic.LP8_QuarkSoupProjectionAndOrientationA_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs

/-!
# LP.8 proofs - the quark-soup projection and Orientation A

Every universal statement of LP.8 is proved by reflection (qRing_eq on the
rational shares), by ordered-field algebra over the share line (simplified
coordinates plus the corpus q-lemma library, omega on natural arithmetic), or
by kernel decide on closed natural/rational claims.  No lemma, no Mathlib, no
qInv and no decimal literal enters; the axiom footprint of the module stays
inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace LP8

open Qubiticks
open Qubiticks.RingKit

/-! ## Reflection environments and the share-line order toolkit -/

private def qenv3 (a b c : RatV3) : Nat → RatV3
  | 0 => a
  | 1 => b
  | _ => c

private def qenv4 (a b c d : RatV3) : Nat → RatV3
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def v (i : Nat) : RExpr := RExpr.var i

private def ck (k : Int) : RExpr := RExpr.const k

/-- Trichotomy of the share line, constructively. -/
private theorem trich (x : RatV3) : qLt x qZero ∨ qEq x qZero ∨ qLt qZero x := by
  have hNum : x.num < 0 ∨ x.num = 0 ∨ 0 < x.num := by omega
  rcases hNum with h | h | h
  · exact Or.inl (by
      rw [qLt]
      change x.num * (1 : Int) < (0 : Int) * x.den
      omega)
  · exact Or.inr (Or.inl (by
      rw [qEq]
      change x.num * (1 : Int) = (0 : Int) * x.den
      omega))
  · exact Or.inr (Or.inr (by
      rw [qLt]
      change (0 : Int) * x.den < x.num * (1 : Int)
      omega))

/-- The negation of a positive share is negative, and conversely. -/
private theorem neg_lt_zero_iff (x : RatV3) : qLt (qNeg x) qZero ↔ qLt qZero x := by
  constructor
  · intro h
    rw [qLt] at h ⊢
    change (-x.num) * (1 : Int) < (0 : Int) * x.den at h
    change (0 : Int) * x.den < x.num * (1 : Int)
    omega
  · intro h
    rw [qLt] at h ⊢
    change (0 : Int) * x.den < x.num * (1 : Int) at h
    change (-x.num) * (1 : Int) < (0 : Int) * x.den
    omega

/-- The difference of an ordered pair is negative. -/
private theorem sub_lt_zero {a b : RatV3} (h : qLt a b) : qLt (qSub a b) qZero := by
  rw [qLt] at h ⊢
  change (a.num * b.den + (-b.num) * a.den) * (1 : Int) < (0 : Int) * (a.den * b.den)
  have hLink : (-b.num) * a.den = -(b.num * a.den) := Int.neg_mul b.num a.den
  rw [hLink]
  omega

/-- A negative sum forces each summand below the other's negation. -/
private theorem add_lt_zero_right {a b : RatV3} (h : qLt (qAdd a b) qZero) : qLt b (qNeg a) := by
  rw [qLt] at h ⊢
  change (a.num * b.den + b.num * a.den) * (1 : Int) < (0 : Int) * (a.den * b.den) at h
  change b.num * a.den < (-a.num) * b.den
  have hLink : (-a.num) * b.den = -(a.num * b.den) := Int.neg_mul a.num b.den
  rw [hLink]
  omega

/-- Fourfold scaling preserves positivity. -/
private theorem const4_pos (x : RatV3) : qLt qZero (qMul (qOfInt 4) x) ↔ qLt qZero x := by
  constructor
  · intro h
    rw [qLt] at h ⊢
    change (0 : Int) * (1 * x.den) < (4 * x.num) * (1 : Int) at h
    change (0 : Int) * x.den < x.num * (1 : Int)
    omega
  · intro h
    rw [qLt] at h ⊢
    change (0 : Int) * x.den < x.num * (1 : Int) at h
    change (0 : Int) * (1 * x.den) < (4 * x.num) * (1 : Int)
    omega

/-- Fourfold scaling preserves negativity. -/
private theorem const4_neg (x : RatV3) : qLt (qMul (qOfInt 4) x) qZero ↔ qLt x qZero := by
  constructor
  · intro h
    rw [qLt] at h ⊢
    change (4 * x.num) * (1 : Int) < (0 : Int) * (1 * x.den) at h
    change x.num * (1 : Int) < (0 : Int) * x.den
    omega
  · intro h
    rw [qLt] at h ⊢
    change x.num * (1 : Int) < (0 : Int) * x.den at h
    change (4 * x.num) * (1 : Int) < (0 : Int) * (1 * x.den)
    omega

/-- A zero difference forces equality. -/
private theorem sub_eq_zero {a b : RatV3} (h : qEq (qSub a b) qZero) : qEq a b := by
  rw [qEq] at h ⊢
  change (a.num * b.den + (-b.num) * a.den) * (1 : Int) = (0 : Int) * (a.den * b.den) at h
  have hLink : (-b.num) * a.den = -(b.num * a.den) := Int.neg_mul b.num a.den
  rw [hLink] at h
  omega

/-- Equality forces a zero difference. -/
private theorem eq_sub_zero {a b : RatV3} (h : qEq a b) : qEq (qSub a b) qZero := by
  have h1 : qEq (qAdd a (qNeg b)) (qAdd a (qNeg a)) :=
    qEq_congr_add_right a (qEq_symm (qEq_congr_neg h))
  exact qEq_trans h1 (qAdd_neg a)

/-- Left-zero absorption of a product. -/
private theorem mul_zero_left {a b : RatV3} (h : qEq a qZero) : qEq (qMul a b) qZero := by
  have h1 : qEq (qMul a b) (qMul qZero b) := qEq_congr_mul h (qEq_refl b)
  have h2 : qEq (qMul qZero b) qZero := by
    rw [qEq_zero_iff]
    simp only [qMul, qZero, Int.zero_mul]
  exact qEq_trans h1 h2

/-- Right-zero absorption of a product. -/
private theorem mul_zero_right {a b : RatV3} (h : qEq b qZero) : qEq (qMul a b) qZero := by
  have h1 : qEq (qMul a b) (qMul a qZero) := qEq_congr_mul (qEq_refl a) h
  have h2 : qEq (qMul a qZero) qZero := qMul_zero a
  exact qEq_trans h1 h2

/-- The product of two positive shares is positive. -/
private theorem mul_pos {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b) :
    qLt qZero (qMul a b) := by
  have ha' : 0 < a.num := (qLt_qZero_iff a).mp ha
  have hb' : 0 < b.num := (qLt_qZero_iff b).mp hb
  rw [qLt]
  change (0 : Int) * (a.den * b.den) < (a.num * b.num) * (1 : Int)
  simpa [Int.mul_one, Int.zero_mul] using (Int.mul_pos ha' hb')

/-- The product of a positive and a negative share is negative. -/
private theorem mul_neg_of_pos_of_neg {a b : RatV3} (ha : qLt qZero a) (hb : qLt b qZero) :
    qLt (qMul a b) qZero := by
  have ha' : 0 < a.num := (qLt_qZero_iff a).mp ha
  have hb' : b.num < 0 := by
    rw [qLt] at hb
    change b.num * (1 : Int) < (0 : Int) * b.den at hb
    omega
  rw [qLt]
  change (a.num * b.num) * (1 : Int) < (0 : Int) * (a.den * b.den)
  simpa [Int.mul_one, Int.zero_mul] using (Int.mul_neg_of_pos_of_neg ha' hb')

/-- The product of two negative shares is positive. -/
private theorem mul_pos_of_neg_of_neg {a b : RatV3} (ha : qLt a qZero) (hb : qLt b qZero) :
    qLt qZero (qMul a b) := by
  have ha' : a.num < 0 := by
    rw [qLt] at ha
    change a.num * (1 : Int) < (0 : Int) * a.den at ha
    omega
  have hb' : b.num < 0 := by
    rw [qLt] at hb
    change b.num * (1 : Int) < (0 : Int) * b.den at hb
    omega
  rw [qLt]
  change (0 : Int) * (a.den * b.den) < (a.num * b.num) * (1 : Int)
  simpa [Int.mul_one, Int.zero_mul] using (Int.mul_pos_of_neg_of_neg ha' hb')

/-- The product of a negative and a positive share is negative. -/
private theorem mul_neg_of_neg_of_pos {a b : RatV3} (ha : qLt a qZero) (hb : qLt qZero b) :
    qLt (qMul a b) qZero := by
  have ha' : a.num < 0 := by
    rw [qLt] at ha
    change a.num * (1 : Int) < (0 : Int) * a.den at ha
    omega
  have hb' : 0 < b.num := (qLt_qZero_iff b).mp hb
  rw [qLt]
  change (a.num * b.num) * (1 : Int) < (0 : Int) * (a.den * b.den)
  simpa [Int.mul_one, Int.zero_mul] using (Int.mul_neg_of_neg_of_pos ha' hb')

/-- Claim A: a positive product with a negative sum forces both factors negative. -/
private theorem claim_a {a b : RatV3} (hP : qLt qZero (qMul a b)) (hS : qLt (qAdd a b) qZero) :
    qLt a qZero ∧ qLt b qZero := by
  have hna : ¬ qLt qZero a := by
    intro ha
    have hbneg : qLt b (qNeg a) := add_lt_zero_right hS
    have hnegA : qLt (qNeg a) qZero := (neg_lt_zero_iff a).mpr ha
    have hb0 : qLt b qZero := qLt_trans b (qNeg a) qZero hbneg hnegA
    have hPneg : qLt (qMul a b) qZero := mul_neg_of_pos_of_neg ha hb0
    exact (qLt_irrefl qZero) (qLt_trans qZero (qMul a b) qZero hP hPneg)
  have hna' : ¬ qEq a qZero := by
    intro hz
    have hz' : qEq (qMul a b) qZero := mul_zero_left hz
    have hzz : qLt qZero qZero := (qLt_congr (qEq_refl qZero) hz').mp hP
    exact (qLt_irrefl qZero) hzz
  have hnb : ¬ qLt qZero b := by
    intro hb
    have hb' : qLt (qAdd b a) qZero := (qLt_congr (qAdd_comm b a) (qEq_refl qZero)).mpr hS
    have ha_neg : qLt a (qNeg b) := add_lt_zero_right hb'
    have hnegB : qLt (qNeg b) qZero := (neg_lt_zero_iff b).mpr hb
    have ha0 : qLt a qZero := qLt_trans a (qNeg b) qZero ha_neg hnegB
    have hPneg : qLt (qMul b a) qZero := mul_neg_of_pos_of_neg hb ha0
    have hPneg' : qLt (qMul a b) qZero := (qLt_congr (qMul_comm a b) (qEq_refl qZero)).mpr hPneg
    exact (qLt_irrefl qZero) (qLt_trans qZero (qMul a b) qZero hP hPneg')
  have hnb' : ¬ qEq b qZero := by
    intro hz
    have hz' : qEq (qMul a b) qZero := mul_zero_right hz
    have hzz : qLt qZero qZero := (qLt_congr (qEq_refl qZero) hz').mp hP
    exact (qLt_irrefl qZero) hzz
  constructor
  · rcases trich a with ha | haz | hap
    · exact ha
    · exact False.elim (hna' haz)
    · exact False.elim (hna hap)
  · rcases trich b with hb | hbz | hbp
    · exact hb
    · exact False.elim (hnb' hbz)
    · exact False.elim (hnb hbp)

/-- Claim B: a negative product forces at least one positive factor. -/
private theorem claim_b {a b : RatV3} (hN : qLt (qMul a b) qZero) :
    qLt qZero a ∨ qLt qZero b := by
  rcases trich a with ha | haz | hap
  · rcases trich b with hb | hbz | hbp
    · have hpp : qLt qZero (qMul a b) := mul_pos_of_neg_of_neg ha hb
      exact False.elim ((qLt_irrefl qZero) (qLt_trans qZero (qMul a b) qZero hpp hN))
    · have hz : qEq (qMul a b) qZero := mul_zero_right hbz
      exact False.elim ((qLt_irrefl qZero) ((qLt_congr hz (qEq_refl qZero)).mp hN))
    · exact Or.inr hbp
  · have hz : qEq (qMul a b) qZero := mul_zero_left haz
    exact False.elim ((qLt_irrefl qZero) ((qLt_congr hz (qEq_refl qZero)).mp hN))
  · exact Or.inl hap

/-! ## Section 1: the triple-product pre-reduction -/

/-- The cleared two-body product W(c, s, r3) = c^2 - r3^2 s^2. -/
private def lp8W (c s r3 : RatV3) : RatV3 :=
  qSub (qMul c c) (qMul (qMul r3 r3) (qMul s s))

/-- c1 dot.c c2 = (qHalf dot.c qHalf) dot.c W: the exact half-square lifting. -/
private theorem pair_red {c s r3 : RatV3} :
    qEq (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))
      (qMul (qMul qHalf qHalf) (lp8W c s r3)) := by
  have hA : qEq (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))
      (qMul (qMul qHalf qHalf) (qMul (qAdd c (qMul r3 s)) (qSub c (qMul r3 s)))) := by
    unfold QB13.c1 QB13.c2
    exact qRing_eq (qenv4 qHalf c s r3)
      (RExpr.mul (RExpr.mul (v 0) (RExpr.sub (RExpr.neg (v 1)) (RExpr.mul (v 3) (v 2))))
        (RExpr.mul (v 0) (RExpr.add (RExpr.neg (v 1)) (RExpr.mul (v 3) (v 2)))))
      (RExpr.mul (RExpr.mul (v 0) (v 0)) (RExpr.mul (RExpr.add (v 1) (RExpr.mul (v 3) (v 2)))
        (RExpr.sub (v 1) (RExpr.mul (v 3) (v 2)))))
      rfl
  have hB : qEq (qMul (qAdd c (qMul r3 s)) (qSub c (qMul r3 s))) (lp8W c s r3) := by
    unfold lp8W
    exact qRing_eq (qenv3 c s r3)
      (RExpr.mul (RExpr.add (v 0) (RExpr.mul (v 2) (v 1))) (RExpr.sub (v 0) (RExpr.mul (v 2) (v 1))))
      (RExpr.sub (RExpr.mul (v 0) (v 0)) (RExpr.mul (RExpr.mul (v 2) (v 2)) (RExpr.mul (v 1) (v 1))))
      rfl
  have hC : qEq (qMul (qMul qHalf qHalf) (qMul (qAdd c (qMul r3 s)) (qSub c (qMul r3 s))))
      (qMul (qMul qHalf qHalf) (lp8W c s r3)) :=
    qEq_congr_mul (qEq_refl (qMul qHalf qHalf)) hB
  exact qEq_trans hA hC

/-- The fourfold half-square share collapses to one. -/
private theorem four_halfsq : qEq (qMul (qOfInt 4) (qMul qHalf qHalf)) qOne := by
  decide

/-- The fourfold qHalf-square annihilates on any share: 4 dot.c (qHalf^2 dot.c x) = x. -/
private theorem fourA_cancel (x : RatV3) : qEq (qMul (qOfInt 4) (qMul (qMul qHalf qHalf) x)) x := by
  have h1 : qEq (qMul (qMul (qOfInt 4) (qMul qHalf qHalf)) x) (qMul qOne x) :=
    qEq_congr_mul four_halfsq (qEq_refl x)
  have h2 : qEq (qMul (qOfInt 4) (qMul (qMul qHalf qHalf) x))
      (qMul (qMul (qOfInt 4) (qMul qHalf qHalf)) x) := by
    exact qRing_eq (qenv3 (qMul qHalf qHalf) x qZero)
      (RExpr.mul (ck 4) (RExpr.mul (v 0) (v 1)))
      (RExpr.mul (RExpr.mul (ck 4) (v 0)) (v 1))
      rfl
  exact qEq_trans h2 (qEq_trans h1 (qEq_trans (qMul_comm qOne x) (qMul_one x)))

/-- The associativity rearrangement c dot.c (A dot.c W) = A dot.c (c dot.c W). -/
private theorem cA_assoc {c s r3 : RatV3} :
    qEq (qMul c (qMul (qMul qHalf qHalf) (lp8W c s r3)))
      (qMul (qMul qHalf qHalf) (qMul c (lp8W c s r3))) := by
  exact qRing_eq (qenv3 (qMul qHalf qHalf) c (lp8W c s r3))
    (RExpr.mul (v 1) (RExpr.mul (v 0) (v 2)))
    (RExpr.mul (v 0) (RExpr.mul (v 1) (v 2)))
    rfl

/-- The main off-circle identity with the qHalf-square already cleared. -/
private theorem off_main {c s r3 : RatV3} :
    qEq (qSub (qMul c (lp8W c s r3))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3))))
      (qNeg (qAdd
        (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3))))) := by
  unfold lp8W
  exact qRing_eq (qenv3 c s r3)
    (RExpr.sub (RExpr.mul (v 0)
        (RExpr.sub (RExpr.mul (v 0) (v 0)) (RExpr.mul (RExpr.mul (v 2) (v 2)) (RExpr.mul (v 1) (v 1)))))
      (RExpr.mul (v 0) (RExpr.sub (RExpr.mul (ck 4) (RExpr.mul (v 0) (v 0))) (ck 3))))
    (RExpr.neg (RExpr.add
      (RExpr.mul (RExpr.mul (ck 3) (v 0)) (RExpr.sub (RExpr.add (RExpr.mul (v 0) (v 0)) (RExpr.mul (v 1) (v 1))) (ck 1)))
      (RExpr.mul (RExpr.mul (RExpr.mul (v 0) (v 1)) (v 1)) (RExpr.sub (RExpr.mul (v 2) (v 2)) (ck 3)))))
    rfl

/-- The universal triple-product identity (clause 1 of T.LP.8.3). -/
private theorem triple_ident (c s r3 : RatV3) :
    qEq (qSub (qMul (qOfInt 4) (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3))))
      (qNeg (qAdd
        (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3))))) := by
  have hLeft0 : qEq (qMul (qOfInt 4) (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
      (qMul c (lp8W c s r3)) := by
    unfold QB13.c0
    have hPair := pair_red (c := c) (s := s) (r3 := r3)
    have h1 : qEq (qMul (qOfInt 4) (qMul c (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul (qOfInt 4) (qMul c (qMul (qMul qHalf qHalf) (lp8W c s r3)))) :=
      qEq_congr_mul (qEq_refl (qOfInt 4)) (qEq_congr_mul (qEq_refl c) hPair)
    have h2 : qEq (qMul (qOfInt 4) (qMul c (qMul (qMul qHalf qHalf) (lp8W c s r3))))
        (qMul (qOfInt 4) (qMul (qMul qHalf qHalf) (qMul c (lp8W c s r3)))) :=
      qEq_congr_mul (qEq_refl (qOfInt 4)) (cA_assoc (c := c) (s := s) (r3 := r3))
    have h3 : qEq (qMul (qOfInt 4) (qMul (qMul qHalf qHalf) (qMul c (lp8W c s r3))))
        (qMul c (lp8W c s r3)) := fourA_cancel (qMul c (lp8W c s r3))
    exact qEq_trans h1 (qEq_trans h2 h3)
  have hSub : qEq (qSub (qMul (qOfInt 4) (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3))))
      (qSub (qMul c (lp8W c s r3)) (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3)))) :=
    qEq_congr_sub hLeft0 (qEq_refl (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3))))
  exact qEq_trans hSub (off_main (c := c) (s := s) (r3 := r3))

/-! ## Section 2: the three theorems -/

/-- **`T.LP.8.1`** the rung 1-4 tensor/algebraic split, the soup ladder, the
Kuratowski non-planarity bounds and the F_core geography. -/
theorem LP8_tensor_algebraic_gap_and_fcore_layering :
    LP8_tensor_algebraic_gap_and_fcore_layering_stmt := by
  unfold LP8_tensor_algebraic_gap_and_fcore_layering_stmt
  unfold tenDim algDim freeOps soupOps BO0.su3Dim BO0.u3Dim
  decide

/-- **`T.LP.8.2`** the exact tr_3 projection census of u(8)[64] onto u(4)[16]
and the CKM/Koide ratio locks. -/
theorem LP8_u8_tr3_quark_soup_and_ckm_projection :
    LP8_u8_tr3_quark_soup_and_ckm_projection_stmt := by
  unfold LP8_u8_tr3_quark_soup_and_ckm_projection_stmt
  unfold soupOps
  unfold LP6.s12 LP6.q2_9 LP6.s23 LP6.s13 LP6.q5_6 LP6.q2_5
  unfold QB2.deltaL QB2.deltaQ QB7.sin2Delta QB7.cosThetaB
  decide

/-- **`T.LP.8.2`** the computed Fin 4^3 census: the 64 Pauli-triple counters
agree with the body-weight projection census and close the img/ker and soup
totals. -/
theorem LP8_tr3_computed_census : LP8_tr3_computed_census_stmt := by
  unfold LP8_tr3_computed_census_stmt
  decide

/-- **`T.LP.8.3`** the universal triple-product identity, the circle lock,
the exact Orientation A/B sign trichotomy and the certified four-fermion-channel
witnesses. -/
theorem LP8_orientation_a_uniqueness_and_sign_trichotomy :
    LP8_orientation_a_uniqueness_and_sign_trichotomy_stmt := by
  unfold LP8_orientation_a_uniqueness_and_sign_trichotomy_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c s r3
    exact triple_ident c s r3
  · intro c s r3 h
    rcases h with ⟨h1, h2⟩
    unfold QB13.c0
    have hOff := triple_ident c s r3
    have hA0 : qEq (qSub (qAdd (qMul c c) (qMul s s)) qOne) qZero := eq_sub_zero h1
    have hB0 : qEq (qSub (qMul r3 r3) (qOfInt 3)) qZero := eq_sub_zero h2
    have hAm : qEq (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qOfInt 3) c) qZero) :=
      qEq_congr_mul (qEq_refl (qMul (qOfInt 3) c)) hA0
    have hAz : qEq (qMul (qMul (qOfInt 3) c) qZero) qZero := qMul_zero (qMul (qOfInt 3) c)
    have hA' : qEq (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne)) qZero :=
      qEq_trans hAm hAz
    have hBm : qEq (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3)))
        (qMul (qMul (qMul c s) s) qZero) :=
      qEq_congr_mul (qEq_refl (qMul (qMul c s) s)) hB0
    have hBz : qEq (qMul (qMul (qMul c s) s) qZero) qZero := qMul_zero (qMul (qMul c s) s)
    have hB' : qEq (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3))) qZero :=
      qEq_trans hBm hBz
    have hAB : qEq (qAdd (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3)))) (qAdd qZero qZero) :=
      qEq_congr_add hA' hB'
    have hZ : qEq (qAdd qZero qZero) qZero := qAdd_neg qZero
    have hD : qEq (qNeg (qAdd (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3))))) qZero :=
      qEq_trans (qEq_congr_neg hAB) hZ
    have hD0 : qEq (qSub (qMul (qOfInt 4)
        (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3)))) qZero :=
      qEq_trans hOff hD
    exact sub_eq_zero hD0
  · intro c0 c1 c2 h
    rcases h with ⟨h0, hc, hp, hA⟩
    have hS1 : qLt qZero (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) := qLt_qZero_qSub hA
    have hS2 : qLt qZero (qMul (qOfInt 4) (qMul c1 c2)) :=
      (qLt_congr (qEq_refl qZero) hp).mpr hS1
    have hS3 : qLt qZero (qMul c1 c2) := (const4_pos (qMul c1 c2)).mp hS2
    have hNeg : qLt (qNeg c0) qZero := (neg_lt_zero_iff c0).mpr h0
    have hS4 : qLt (qAdd c1 c2) qZero := (qLt_congr hc (qEq_refl qZero)).mpr hNeg
    exact claim_a hS3 hS4
  · intro c0 c1 c2 h
    rcases h with ⟨h0, hc, hp, hB⟩
    have hB1 : qLt (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) qZero := sub_lt_zero hB
    have hB2 : qLt (qMul (qOfInt 4) (qMul c1 c2)) qZero :=
      (qLt_congr hp (qEq_refl qZero)).mpr hB1
    have hB3 : qLt (qMul c1 c2) qZero := (const4_neg (qMul c1 c2)).mp hB2
    exact claim_b hB3
  · decide
  · unfold cALo cBHi thPiHi6 thPiLo6
    decide

end LP8

end Qubiticks
