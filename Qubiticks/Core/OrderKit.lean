import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib

/-!
# OrderKit — a constructive ordered-field and certificate-implication library over RatV3

Reusable Stratum-0 support module (mapped to Stratum 0 in the percolation DAG,
matching Core/RingKit).  All theorems are theorem's over the rational shares
with the cross-multiplied Int order; nothing imports Mathlib and the axiom
footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Qubiticks

namespace OrderKit

open Qubiticks

theorem qEq_of_sub_zero {a b : RatV3} (h : qEq (qSub a b) qZero) : qEq a b := by
  have hs : (qSub a b).num = 0 := by
    simpa [qEq, qZero] using h
  have hs' : a.num * (b.den : Int) + -b.num * (a.den : Int) = 0 := by
    simpa [qSub, qAdd, qNeg] using hs
  have hlin : a.num * (b.den : Int) - b.num * (a.den : Int) = 0 := by
    rw [Int.neg_mul] at hs'
    exact hs'
  unfold qEq
  exact Int.eq_of_sub_eq_zero hlin

theorem qSub_zero_of_eq {a b : RatV3} (h : qEq a b) : qEq (qSub a b) qZero := by
  have heq : a.num * (b.den : Int) = b.num * (a.den : Int) := by
    simpa [qEq] using h
  have hs' : a.num * (b.den : Int) - b.num * (a.den : Int) = 0 := by
    rw [heq]
    exact Int.sub_self _
  simp [qEq, qSub, qAdd, qNeg, qZero]
  rw [Int.neg_mul]
  exact hs'

theorem qLt_qZero_congr {A B : RatV3} (h : qEq A B) : qLt qZero A ↔ qLt qZero B := by
  rw [Qubiticks.qLt_qZero_iff, Qubiticks.qLt_qZero_iff]
  have h2 : A.num * (B.den : Int) = B.num * (A.den : Int) := by
    simpa [qEq] using h
  constructor
  · intro hA
    have hB : 0 < B.num * (A.den : Int) := by
      rw [← h2]
      exact Int.mul_pos hA (qDen_pos B)
    exact Int.pos_of_mul_pos_left hB (qDen_pos A)
  · intro hB
    have hA : 0 < A.num * (B.den : Int) := by
      rw [h2]
      exact Int.mul_pos hB (qDen_pos A)
    exact Int.pos_of_mul_pos_left hA (qDen_pos B)

theorem qLt_congr {x y p q : RatV3} (h1 : qEq x p) (h2 : qEq y q) :
    qLt x y ↔ qLt p q := by
  have hsub : qEq (qSub y x) (qSub q p) := Qubiticks.qEq_congr_sub h2 h1
  have hmid : qLt qZero (qSub y x) ↔ qLt qZero (qSub q p) := qLt_qZero_congr hsub
  have hl : qLt x y ↔ qLt qZero (qSub y x) :=
    ⟨Qubiticks.qLt_qZero_qSub, Qubiticks.qLt_of_qLt_qZero_qSub⟩
  have hr : qLt qZero (qSub q p) ↔ qLt p q :=
    ⟨Qubiticks.qLt_of_qLt_qZero_qSub, Qubiticks.qLt_qZero_qSub⟩
  exact (hl.trans hmid).trans hr

theorem qLt_trans {a b c : RatV3} (h1 : qLt a b) (h2 : qLt b c) : qLt a c :=
  Qubiticks.qLt_trans a b c h1 h2

theorem qLt_irrefl (a : RatV3) : ¬ qLt a a :=
  Qubiticks.qLt_irrefl a

theorem qLt_asymm {a b : RatV3} (h : qLt a b) : ¬ qLt b a := by
  simp [qLt] at h ⊢
  omega

theorem qTrichotomy (a b : RatV3) : qLt a b ∨ qEq a b ∨ qLt b a := by
  haveI : Decidable (qLt a b) := bt3a_dec_qLt a b
  haveI : Decidable (qEq a b) := by unfold qEq; infer_instance
  by_cases h1 : qLt a b
  · exact Or.inl h1
  · by_cases h2 : qEq a b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by simp [qLt, qEq] at h1 h2 ⊢; omega))

theorem qAdd_pos {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b) : qLt qZero (qAdd a b) := by
  rw [Qubiticks.qLt_qZero_iff] at ha hb ⊢
  simp only [qAdd]
  exact Int.add_pos (Int.mul_pos ha (qDen_pos b)) (Int.mul_pos hb (qDen_pos a))

theorem qLt_add_left {a b c : RatV3} (h : qLt b c) : qLt (qAdd a b) (qAdd a c) :=
  (qLt_congr (qAdd_comm a b) (qAdd_comm a c)).mpr (Qubiticks.qAdd_qLt b c a h)

theorem qLt_add_right {a b c : RatV3} (h : qLt a b) : qLt (qAdd a c) (qAdd b c) :=
  Qubiticks.qAdd_qLt a b c h

theorem qSub_pos_iff (a b : RatV3) : qLt qZero (qSub b a) ↔ qLt a b :=
  ⟨Qubiticks.qLt_of_qLt_qZero_qSub, Qubiticks.qLt_qZero_qSub⟩

theorem qNeg_lt_zero_iff (a : RatV3) : qLt (qNeg a) qZero ↔ qLt qZero a := by
  simp [qLt, qNeg, qZero]

theorem qMul_pos {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b) : qLt qZero (qMul a b) := by
  rw [Qubiticks.qLt_qZero_iff] at ha hb ⊢
  simp only [qMul]
  exact Int.mul_pos ha hb

theorem qMul_neg_of_pos_neg {a b : RatV3} (ha : qLt qZero a) (hb : qLt b qZero) :
    qLt (qMul a b) qZero := by
  rw [show qLt (qMul a b) qZero ↔ (qMul a b).num < 0 by simp [qLt, qZero]]
  have ha' : 0 < a.num := (Qubiticks.qLt_qZero_iff a).mp ha
  have hb' : b.num < 0 := by
    simp [qLt, qZero] at hb ⊢
    omega
  exact Int.mul_neg_of_pos_of_neg ha' hb'

theorem qMul_neg_of_neg_pos {a b : RatV3} (ha : qLt a qZero) (hb : qLt qZero b) :
    qLt (qMul a b) qZero := by
  rw [show qLt (qMul a b) qZero ↔ (qMul a b).num < 0 by simp [qLt, qZero]]
  have hb' : 0 < b.num := (Qubiticks.qLt_qZero_iff b).mp hb
  have ha' : a.num < 0 := by
    simp [qLt, qZero] at ha ⊢
    omega
  exact Int.mul_neg_of_neg_of_pos ha' hb'

theorem qMul_pos_of_neg_neg {a b : RatV3} (ha : qLt a qZero) (hb : qLt b qZero) :
    qLt qZero (qMul a b) := by
  rw [show qLt qZero (qMul a b) ↔ 0 < (qMul a b).num by simp [qLt, qZero]]
  have ha2 : 0 < -a.num := by
    simp [qLt, qZero] at ha
    omega
  have hb2 : 0 < -b.num := by
    simp [qLt, qZero] at hb
    omega
  have hm : 0 < (-a.num) * (-b.num) := Int.mul_pos ha2 hb2
  simp only [qMul]
  simpa [Int.neg_mul_neg] using hm

theorem qLt_mul_pos_right {a b c : RatV3} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul a c) (qMul b c) := by
  have ha1 : a.num * (b.den : Int) < b.num * (a.den : Int) := by simpa [qLt] using h
  have hcn : 0 < c.num := (Qubiticks.qLt_qZero_iff c).mp hc
  have hm : 0 < c.num * (c.den : Int) := Int.mul_pos hcn (qDen_pos c)
  have hmid : a.num * (b.den : Int) * (c.num * (c.den : Int))
      < b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right ha1 hm
  unfold qLt
  simp [qMul, Int.mul_assoc, Int.natCast_mul]
  simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hmid

theorem qLt_mul_pos_left {a b c : RatV3} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul c a) (qMul c b) := by
  have ha1 : a.num * (b.den : Int) < b.num * (a.den : Int) := by simpa [qLt] using h
  have hcn : 0 < c.num := (Qubiticks.qLt_qZero_iff c).mp hc
  have hm : 0 < c.num * (c.den : Int) := Int.mul_pos hcn (qDen_pos c)
  have hmid : c.num * (c.den : Int) * (a.num * (b.den : Int))
      < c.num * (c.den : Int) * (b.num * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_left ha1 hm
  unfold qLt
  simp [qMul, Int.mul_comm, Int.mul_assoc, Int.natCast_mul]
  simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hmid

theorem qSq_nonneg (a : RatV3) : qLe qZero (qMul a a) := by
  rw [Qubiticks.qLe_qZero_iff]
  simp only [qMul]
  have h := Int.le_total 0 a.num
  rcases h with hge | hle
  · exact Int.mul_nonneg hge hge
  · have hneg : 0 ≤ -a.num := Int.neg_nonneg.mpr hle
    have hm : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg hneg hneg
    rw [← Int.neg_mul_neg]
    exact hm

theorem qSq_pos_of_pos {a : RatV3} (ha : qLt qZero a) : qLt qZero (qMul a a) := by
  rw [Qubiticks.qLt_qZero_iff] at ha ⊢
  simp only [qMul]
  exact Int.mul_pos ha ha

theorem qLt_sq_of_lt {a b : RatV3} (ha : qLt qZero a) (h : qLt a b) : qLt (qMul a a) (qMul b b) := by
  have hb0 : qLt qZero b := qLt_trans ha h
  have hX : 0 < a.num * (b.den : Int) :=
    Int.mul_pos ((Qubiticks.qLt_qZero_iff a).mp ha) (qDen_pos b)
  have h1 : a.num * (b.den : Int) * (a.num * (b.den : Int))
      < b.num * (a.den : Int) * (a.num * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right (by simpa [qLt] using h) hX
  have hY : 0 < b.num * (a.den : Int) :=
    Int.mul_pos ((Qubiticks.qLt_qZero_iff b).mp hb0) (qDen_pos a)
  have h2 : b.num * (a.den : Int) * (a.num * (b.den : Int))
      < (b.num * (a.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_left (by simpa [qLt] using h) hY
  have hsq : a.num * (b.den : Int) * (a.num * (b.den : Int))
      < (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := Int.lt_trans h1 h2
  unfold qLt
  simp [qMul, Int.mul_assoc, Int.natCast_mul]
  simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hsq

theorem qLt_of_sq_lt {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b)
    (h : qLt (qMul a a) (qMul b b)) : qLt a b := by
  rcases qTrichotomy a b with hab | heq | hba
  · exact hab
  · exfalso
    have hsq : qEq (qMul a a) (qMul b b) := Qubiticks.qEq_congr_mul heq heq
    exact qLt_irrefl (qMul b b) ((qLt_congr hsq (Qubiticks.qEq_refl (qMul b b))).mp h)
  · exfalso
    have hsq' : qLt (qMul b b) (qMul a a) := qLt_sq_of_lt hb hba
    exact qLt_asymm h hsq'





/-- Cancellative factors: from c > 0 and c a < c b follows a < b. -/
theorem qLt_cancel_mul_left {a b c : RatV3} (hc : qLt qZero c) (h : qLt (qMul c a) (qMul c b)) :
    qLt a b := by
  rcases qTrichotomy a b with hab | heq | hba
  · exact hab
  · exfalso
    have hsq : qEq (qMul c a) (qMul c b) := qEq_congr_mul (qEq_refl c) heq
    exact qLt_irrefl (qMul c b) ((qLt_congr hsq (qEq_refl (qMul c b))).mp h)
  · exfalso
    have h1 : qLt (qMul b c) (qMul a c) := qLt_mul_pos_right hba hc
    have h1' : qLt (qMul c b) (qMul c a) := (qLt_congr (qMul_comm c b) (qMul_comm c a)).mpr h1
    exact qLt_asymm h h1'

/- Cancellative factors: from c > 0 and a c < b c follows a < b. -/
theorem qLt_cancel_mul_right {a b c : RatV3} (hc : qLt qZero c) (h : qLt (qMul a c) (qMul b c)) :
    qLt a b := by
  have h' : qLt (qMul c a) (qMul c b) := (qLt_congr (qMul_comm c a) (qMul_comm c b)).mpr h
  exact qLt_cancel_mul_left hc h'

/-- Cancellative factors over equality: from c > 0 and c a = c b follows a = b. -/
theorem qEq_cancel_mul_left {a b c : RatV3} (hc : qLt qZero c) (h : qEq (qMul c a) (qMul c b)) :
    qEq a b := by
  rcases qTrichotomy a b with hab | heq | hba
  · exfalso
    have hlt : qLt (qMul c a) (qMul c b) := qLt_mul_pos_left hab hc
    exact qLt_irrefl (qMul c b) ((qLt_congr h (qEq_refl (qMul c b))).mp hlt)
  · exact heq
  · exfalso
    have hlt : qLt (qMul c b) (qMul c a) := qLt_mul_pos_left hba hc
    exact qLt_irrefl (qMul c b) ((qLt_congr (qEq_refl (qMul c b)) h).mp hlt)

/-- Cancellative factors over equality: from c > 0 and a c = b c follows a = b. -/
theorem qEq_cancel_mul_right {a b c : RatV3} (hc : qLt qZero c) (h : qEq (qMul a c) (qMul b c)) :
    qEq a b := by
  have h' : qEq (qMul c a) (qMul c b) := by
    refine qEq_trans (qMul_comm c a) ?_
    refine qEq_trans h (qEq_symm (qMul_comm c b))
  exact qEq_cancel_mul_left hc h'

end OrderKit

end Qubiticks
