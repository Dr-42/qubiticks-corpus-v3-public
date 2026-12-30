import Qubiticks.Era1.Strata3_Leptonic.LP2_Koide_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP2_Alg_Proofs
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

set_option maxHeartbeats 4000000

namespace Qubiticks
namespace LP2
open Qubiticks.RingKit
open Qubiticks.QB0
open Qubiticks.QB1


theorem lp2_qHalf_pos : qLt qZero qHalf := by decide
theorem lp2_qHalf_lt_one : qLt qHalf qOne := by decide

theorem lp2_qSplit {p q x : RatV3} (hp : qLt qZero p) (hq : qLt qZero q)
    (hx : qLt qZero x) (hxpq : qLt x (qAdd p q)) :
    ∃ x1 x2 : RatV3, qLt qZero x1 ∧ qLt x1 p ∧ qLt qZero x2 ∧ qLt x2 q ∧
      qEq (qAdd x1 x2) x := by
  have hpqpos : qLt qZero (qAdd p q) := bt2m_add_pos (qLe_of_qLt qZero p hp) hq
  have hne : (qAdd p q).num ≠ 0 := by
    have h1 : (0 : Int) < (qAdd p q).num := (bt2_qLt_zero_iff (qAdd p q)).mp hpqpos
    omega
  let sinv := qInv (qAdd p q) hne
  have hsinvpos : qLt qZero sinv := bt2m_qInv_pos hpqpos hne
  let x1 := qMul (qMul x p) sinv
  let x2 := qMul (qMul x q) sinv
  have hx1pos : qLt qZero x1 := qb1_qMul_pos (qb1_qMul_pos hx hp) hsinvpos
  have hx2pos : qLt qZero x2 := qb1_qMul_pos (qb1_qMul_pos hx hq) hsinvpos
  have hx1p : qLt x1 p := by
    have h1 := qb1_qMul_lt_mul_right x (qAdd p q) p hxpq hp
    have hcomm : qEq (qMul (qAdd p q) p) (qMul p (qAdd p q)) := qMul_comm _ _
    have hmul : qLt (qMul x p) (qMul p (qAdd p q)) :=
      (qLt_congr (qEq_refl (qMul x p)) hcomm).mp h1
    exact (bt2m_qLt_div_left_iff hpqpos hne).mpr hmul
  have hx2q : qLt x2 q := by
    have h1 := qb1_qMul_lt_mul_right x (qAdd p q) q hxpq hq
    have hcomm : qEq (qMul (qAdd p q) q) (qMul q (qAdd p q)) := qMul_comm _ _
    have hmul : qLt (qMul x q) (qMul q (qAdd p q)) :=
      (qLt_congr (qEq_refl (qMul x q)) hcomm).mp h1
    exact (bt2m_qLt_div_left_iff hpqpos hne).mpr hmul
  have hsum : qEq (qAdd x1 x2) x := by
    have h1 : qEq (qAdd x1 x2)
        (qMul (qAdd (qMul x p) (qMul x q)) sinv) := by
      exact qRing_eq (fun k => if k = 0 then x else if k = 1 then p else
          if k = 2 then q else sinv)
        (rA (rM (rM (rV 0) (rV 1)) (rV 3))
            (rM (rM (rV 0) (rV 2)) (rV 3)))
        (rM (rA (rM (rV 0) (rV 1)) (rM (rV 0) (rV 2))) (rV 3)) (by decide)
    have h2 : qEq (qMul (qAdd (qMul x p) (qMul x q)) sinv)
        (qMul (qMul x (qAdd p q)) sinv) := by
      exact qRing_eq (fun k => if k = 0 then x else if k = 1 then p else
          if k = 2 then q else sinv)
        (rM (rA (rM (rV 0) (rV 1)) (rM (rV 0) (rV 2))) (rV 3))
        (rM (rM (rV 0) (rA (rV 1) (rV 2))) (rV 3)) (by decide)
    have h3 : qEq (qMul (qMul x (qAdd p q)) sinv)
        (qMul x (qMul (qAdd p q) sinv)) := qMul_assoc x (qAdd p q) sinv
    have h4 : qEq (qMul x (qMul (qAdd p q) sinv)) (qMul x qOne) :=
      qEq_congr_mul (qEq_refl x) (bt2m_qMul_inv (qAdd p q) hne)
    have h5 : qEq (qMul x qOne) x := qMul_one x
    exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_trans h4 h5)))
  exact ⟨x1, x2, hx1pos, hx1p, hx2pos, hx2q, hsum⟩



theorem lp2_qMul_lt_left_pos {a b c : RatV3} (h : qLt b c) (ha : qLt qZero a) :
    qLt (qMul a b) (qMul a c) := by
  have h1 := qb1_qMul_lt_mul_right b c a h ha
  exact (qLt_congr (qMul_comm a b) (qMul_comm a c)).mpr h1

theorem lp2_qMul_lt_one_mul {b : RatV3} (h : qLt qHalf qOne) (hb : qLt qZero b) :
    qLt (qMul qHalf b) b := by
  have h1 := qb1_qMul_lt_mul_right qHalf qOne b h hb
  have h2 : qEq (qMul qOne b) b :=
    qEq_trans (qMul_comm qOne b) (qMul_one b)
  exact (qLt_congr (qEq_refl (qMul qHalf b)) h2).mp h1

theorem lp2_cMulNonneg_has_pos (p : RatV3) (hp : qLt qZero p) (A : Cut)
    (hA : IsCut A) (hAp : cLt zero A) :
    ∃ a : RatV3, qLt qZero a ∧ (cMulNonneg (ofRat p) A).L a := by
  obtain ⟨q0, hq0A, hq0n⟩ := hAp
  have hq0nn : qLe qZero q0 := bt2_qLe_of_not_lt hq0n
  obtain ⟨y0, hy0A, hq0y0⟩ := hA.2.2.2.2 q0 hq0A
  have hy0pos : qLt qZero y0 := qLt_of_qLe_of_qLt qZero q0 y0 hq0nn hq0y0
  let x := qMul qHalf p
  have hxpos : qLt qZero x := qb1_qMul_pos lp2_qHalf_pos hp
  have hxlt : qLt x p := by
    have h1 := qb1_qMul_lt_mul_right qHalf qOne p lp2_qHalf_lt_one hp
    have h2 : qEq (qMul qOne p) p := qEq_trans (qMul_comm qOne p) (qMul_one p)
    exact (qLt_congr (qEq_refl (qMul qHalf p)) h2).mp h1
  have hxypos : qLt qZero (qMul x y0) := qb1_qMul_pos hxpos hy0pos
  let a := qMul qHalf (qMul x y0)
  have hapos : qLt qZero a := qb1_qMul_pos lp2_qHalf_pos hxypos
  have halt : qLt a (qMul x y0) := lp2_qMul_lt_one_mul lp2_qHalf_lt_one hxypos
  exact ⟨a, hapos, Or.inr ⟨x, y0, hxlt, hy0A, hxpos, hy0pos, halt⟩⟩

theorem lp2_cMulNonneg_zero_mem (p : RatV3) (hp : qLt qZero p) (A : Cut)
    (hA : IsCut A) (hAp : cLt zero A) :
    (cMulNonneg (ofRat p) A).L qZero := by
  obtain ⟨q0, hq0A, hq0n⟩ := hAp
  have hq0nn : qLe qZero q0 := bt2_qLe_of_not_lt hq0n
  obtain ⟨y0, hy0A, hq0y0⟩ := hA.2.2.2.2 q0 hq0A
  have hy0pos : qLt qZero y0 := qLt_of_qLe_of_qLt qZero q0 y0 hq0nn hq0y0
  let x := qMul qHalf p
  have hxpos : qLt qZero x := qb1_qMul_pos lp2_qHalf_pos hp
  have hxlt : qLt x p := by
    have h1 := qb1_qMul_lt_mul_right qHalf qOne p lp2_qHalf_lt_one hp
    have h2 : qEq (qMul qOne p) p := qEq_trans (qMul_comm qOne p) (qMul_one p)
    exact (qLt_congr (qEq_refl (qMul qHalf p)) h2).mp h1
  have hxypos : qLt qZero (qMul x y0) := qb1_qMul_pos hxpos hy0pos
  exact Or.inr ⟨x, y0, hxlt, hy0A, hxpos, hy0pos, hxypos⟩



theorem lp2_qLt_add_right_pos {a b : RatV3} (hb : qLt qZero b) :
    qLt a (qAdd a b) := by
  have h0 : qLt (qAdd qZero a) (qAdd b a) := qAdd_qLt qZero b a hb
  have h1 : qEq (qAdd qZero a) a := qZero_add a
  have h2 : qEq (qAdd b a) (qAdd a b) := qAdd_comm b a
  exact (qLt_congr h1 h2).mp h0

theorem lp2_qLt_add_left_pos {a b : RatV3} (hb : qLt qZero b) :
    qLt a (qAdd b a) := by
  have h0 : qLt (qAdd qZero a) (qAdd b a) := qAdd_qLt qZero b a hb
  exact (qLt_congr (qZero_add a) (qEq_refl (qAdd b a))).mp h0

theorem lp2_cMulNonneg_rat_add (p q : RatV3) (hp : qLt qZero p) (hq : qLt qZero q)
    (A : Cut) (hA : IsCut A) (hAp : cLt zero A) :
    cEq (cAdd (cMulNonneg (ofRat p) A) (cMulNonneg (ofRat q) A))
        (cMulNonneg (ofRat (qAdd p q)) A) := by
  have hp_lt_pq : qLt p (qAdd p q) := lp2_qLt_add_right_pos hq
  have hq_lt_pq : qLt q (qAdd p q) := lp2_qLt_add_left_pos hp
  have hpq : qLt qZero (qAdd p q) := bt2m_add_pos (qLe_of_qLt qZero p hp) hq
  intro w
  constructor
  · rintro ⟨a, b, ha, hb, hwab⟩
    rcases bt2n_qLt_trichotomy w qZero with hwneg | hweq | hwpos
    · exact Or.inl hwneg
    · obtain ⟨q0, hq0A, hq0n⟩ := hAp
      have hq0nn : qLe qZero q0 := bt2_qLe_of_not_lt hq0n
      obtain ⟨y0, hy0A, hq0y0⟩ := hA.2.2.2.2 q0 hq0A
      have hy0pos : qLt qZero y0 := qLt_of_qLe_of_qLt qZero q0 y0 hq0nn hq0y0
      let xx := qMul qHalf (qAdd p q)
      have hxpos : qLt qZero xx := qb1_qMul_pos lp2_qHalf_pos hpq
      have hxlt : qLt xx (qAdd p q) := by
        have h1 := qb1_qMul_lt_mul_right qHalf qOne (qAdd p q) lp2_qHalf_lt_one hpq
        have h2 : qEq (qMul qOne (qAdd p q)) (qAdd p q) :=
          qEq_trans (qMul_comm qOne (qAdd p q)) (qMul_one (qAdd p q))
        exact (qLt_congr (qEq_refl (qMul qHalf (qAdd p q))) h2).mp h1
      have hprodpos : qLt qZero (qMul xx y0) := qb1_qMul_pos hxpos hy0pos
      have hwprod : qLt w (qMul xx y0) :=
        (qLt_congr hweq (qEq_refl (qMul xx y0))).mpr hprodpos
      exact Or.inr ⟨xx, y0, hxlt, hy0A, hxpos, hy0pos, hwprod⟩
    · rcases ha with ha_neg | ⟨x1, y1, hx1p, hy1A, hx1pos, hy1pos, ha_lt⟩
      · rcases hb with hb_neg | ⟨x2, y2, hx2q, hy2A, hx2pos, hy2pos, hb_lt⟩
        · have hsum : qLt (qAdd a b) qZero := by
            have h0 := bt2_qAdd_lt_add ha_neg hb_neg
            exact (qLt_congr (qEq_refl (qAdd a b)) (qAdd_zero qZero)).mp h0
          have hwlt0 : qLt w qZero := qLt_trans w (qAdd a b) qZero hwab hsum
          exact absurd hwpos (bt2n_qLt_asymm w qZero hwlt0)
        · have hwb : qLt w b := by
            have h0 : qLt (qAdd a b) b := by
              have h1 := qAdd_qLt a qZero b ha_neg
              have h2 : qEq (qAdd qZero b) b := qZero_add b
              exact (qLt_congr (qEq_refl (qAdd a b)) h2).mp h1
            exact qLt_trans w (qAdd a b) b hwab h0
          have hwx2 : qLt w (qMul x2 y2) := qLt_trans w b (qMul x2 y2) hwb hb_lt
          have hx2pq : qLt x2 (qAdd p q) := qLt_trans x2 q (qAdd p q) hx2q hq_lt_pq
          exact Or.inr ⟨x2, y2, hx2pq, hy2A, hx2pos, hy2pos, hwx2⟩
      · rcases hb with hb_neg | ⟨x2, y2, hx2q, hy2A, hx2pos, hy2pos, hb_lt⟩
        · have hwa : qLt w a := by
            have h0 : qLt (qAdd a b) a := by
              have h1 := qAdd_qLt b qZero a hb_neg
              have h2 : qEq (qAdd b a) (qAdd a b) := qAdd_comm b a
              have h3 : qEq (qAdd qZero a) a := qZero_add a
              exact (qLt_congr h2 h3).mp h1
            exact qLt_trans w (qAdd a b) a hwab h0
          have hwx1 : qLt w (qMul x1 y1) := qLt_trans w a (qMul x1 y1) hwa ha_lt
          have hx1pq : qLt x1 (qAdd p q) := qLt_trans x1 p (qAdd p q) hx1p hp_lt_pq
          exact Or.inr ⟨x1, y1, hx1pq, hy1A, hx1pos, hy1pos, hwx1⟩
        · rcases bt2n_qLt_trichotomy y1 y2 with hy12 | hy12eq | hy21
          · have h1 : qLt (qMul x1 y1) (qMul x1 y2) := lp2_qMul_lt_left_pos hy12 hx1pos
            have ha2 : qLt a (qMul x1 y2) := qLt_trans a (qMul x1 y1) (qMul x1 y2) ha_lt h1
            have hsumlt : qLt (qAdd a b) (qAdd (qMul x1 y2) (qMul x2 y2)) :=
              bt2_qAdd_lt_add ha2 hb_lt
            have hEqR : qEq (qAdd (qMul x1 y2) (qMul x2 y2)) (qMul (qAdd x1 x2) y2) :=
              qRing_eq (fun k => if k = 0 then x1 else if k = 1 then x2 else y2)
                (rA (rM (rV 0) (rV 2)) (rM (rV 1) (rV 2)))
                (rM (rA (rV 0) (rV 1)) (rV 2)) (by decide)
            have hlt : qLt (qAdd a b) (qMul (qAdd x1 x2) y2) :=
              (qLt_congr (qEq_refl (qAdd a b)) hEqR).mp hsumlt
            have hwlt : qLt w (qMul (qAdd x1 x2) y2) :=
              qLt_trans w (qAdd a b) (qMul (qAdd x1 x2) y2) hwab hlt
            have hxsumpos : qLt qZero (qAdd x1 x2) := by
              have h0 := bt2_qAdd_lt_add hx1pos hx2pos
              exact (qLt_congr (qEq_symm (qAdd_zero qZero)) (qEq_refl (qAdd x1 x2))).mp h0
            have hxsumlt : qLt (qAdd x1 x2) (qAdd p q) := bt2_qAdd_lt_add hx1p hx2q
            exact Or.inr ⟨qAdd x1 x2, y2, hxsumlt, hy2A, hxsumpos, hy2pos, hwlt⟩
          · have hy2eq : qEq y2 y1 := qEq_symm hy12eq
            have hb1 : qLt b (qMul x2 y1) :=
              (qLt_congr (qEq_refl b) (qEq_congr_mul (qEq_refl x2) hy2eq)).mp hb_lt
            have hsumlt : qLt (qAdd a b) (qAdd (qMul x1 y1) (qMul x2 y1)) :=
              bt2_qAdd_lt_add ha_lt hb1
            have hEqR : qEq (qAdd (qMul x1 y1) (qMul x2 y1)) (qMul (qAdd x1 x2) y1) :=
              qRing_eq (fun k => if k = 0 then x1 else if k = 1 then x2 else y1)
                (rA (rM (rV 0) (rV 2)) (rM (rV 1) (rV 2)))
                (rM (rA (rV 0) (rV 1)) (rV 2)) (by decide)
            have hlt : qLt (qAdd a b) (qMul (qAdd x1 x2) y1) :=
              (qLt_congr (qEq_refl (qAdd a b)) hEqR).mp hsumlt
            have hwlt : qLt w (qMul (qAdd x1 x2) y1) :=
              qLt_trans w (qAdd a b) (qMul (qAdd x1 x2) y1) hwab hlt
            have hxsumpos : qLt qZero (qAdd x1 x2) := by
              have h0 := bt2_qAdd_lt_add hx1pos hx2pos
              exact (qLt_congr (qEq_symm (qAdd_zero qZero)) (qEq_refl (qAdd x1 x2))).mp h0
            have hxsumlt : qLt (qAdd x1 x2) (qAdd p q) := bt2_qAdd_lt_add hx1p hx2q
            exact Or.inr ⟨qAdd x1 x2, y1, hxsumlt, hy1A, hxsumpos, hy1pos, hwlt⟩
          · have h1 : qLt (qMul x2 y2) (qMul x2 y1) := lp2_qMul_lt_left_pos hy21 hx2pos
            have hb1 : qLt b (qMul x2 y1) := qLt_trans b (qMul x2 y2) (qMul x2 y1) hb_lt h1
            have hsumlt : qLt (qAdd a b) (qAdd (qMul x1 y1) (qMul x2 y1)) :=
              bt2_qAdd_lt_add ha_lt hb1
            have hEqR : qEq (qAdd (qMul x1 y1) (qMul x2 y1)) (qMul (qAdd x1 x2) y1) :=
              qRing_eq (fun k => if k = 0 then x1 else if k = 1 then x2 else y1)
                (rA (rM (rV 0) (rV 2)) (rM (rV 1) (rV 2)))
                (rM (rA (rV 0) (rV 1)) (rV 2)) (by decide)
            have hlt : qLt (qAdd a b) (qMul (qAdd x1 x2) y1) :=
              (qLt_congr (qEq_refl (qAdd a b)) hEqR).mp hsumlt
            have hwlt : qLt w (qMul (qAdd x1 x2) y1) :=
              qLt_trans w (qAdd a b) (qMul (qAdd x1 x2) y1) hwab hlt
            have hxsumpos : qLt qZero (qAdd x1 x2) := by
              have h0 := bt2_qAdd_lt_add hx1pos hx2pos
              exact (qLt_congr (qEq_symm (qAdd_zero qZero)) (qEq_refl (qAdd x1 x2))).mp h0
            have hxsumlt : qLt (qAdd x1 x2) (qAdd p q) := bt2_qAdd_lt_add hx1p hx2q
            exact Or.inr ⟨qAdd x1 x2, y1, hxsumlt, hy1A, hxsumpos, hy1pos, hwlt⟩
  · intro hw
    rcases bt2n_qLt_trichotomy w qZero with hwneg | hweq | hwpos
    · rcases lp2_cMulNonneg_has_pos p hp A hA hAp with ⟨a, hapos, hamem⟩
      have hlt : qLt w (qAdd a w) := lp2_qLt_add_left_pos hapos
      exact ⟨a, w, hamem, Or.inl hwneg, hlt⟩
    · have hzp := lp2_cMulNonneg_zero_mem p hp A hA hAp
      rcases lp2_cMulNonneg_has_pos q hq A hA hAp with ⟨b, hbpos, hbmem⟩
      have hltw : qLt w b := (qLt_congr hweq (qEq_refl b)).mpr hbpos
      have hEq : qEq (qAdd qZero b) b := qZero_add b
      have hwlt : qLt w (qAdd qZero b) :=
        (qLt_congr (qEq_refl w) hEq).mpr hltw
      exact ⟨qZero, b, hzp, hbmem, hwlt⟩
    · rcases hw with hwneg | ⟨x, y, hxltpq, hyA, hxpos, hypos, hwxy⟩
      · exact absurd hwneg (bt2n_qLt_asymm qZero w hwpos)
      · rcases lp2_qSplit hp hq hxpos hxltpq with ⟨x1, x2, hx1pos, hx1p, hx2pos, hx2q, hxsum⟩
        obtain ⟨x1', hx1x1', hx1'p⟩ := bt2_qLt_mid hx1p
        obtain ⟨x2', hx2x2', hx2'q⟩ := bt2_qLt_mid hx2q
        have hx1'pos : qLt qZero x1' := qLt_trans qZero x1 x1' hx1pos hx1x1'
        have hx2'pos : qLt qZero x2' := qLt_trans qZero x2 x2' hx2pos hx2x2'
        have ha_mem : (cMulNonneg (ofRat p) A).L (qMul x1 y) := by
          have hlt := qb1_qMul_lt_mul_right x1 x1' y hx1x1' hypos
          exact Or.inr ⟨x1', y, hx1'p, hyA, hx1'pos, hypos, hlt⟩
        have hb_mem : (cMulNonneg (ofRat q) A).L (qMul x2 y) := by
          have hlt := qb1_qMul_lt_mul_right x2 x2' y hx2x2' hypos
          exact Or.inr ⟨x2', y, hx2'q, hyA, hx2'pos, hypos, hlt⟩
        have hwlt : qLt w (qAdd (qMul x1 y) (qMul x2 y)) := by
          have hEq1 : qEq (qMul x y) (qMul (qAdd x1 x2) y) :=
            qEq_congr_mul (qEq_symm hxsum) (qEq_refl y)
          have hEq2 : qEq (qMul (qAdd x1 x2) y) (qAdd (qMul x1 y) (qMul x2 y)) :=
            qRing_eq (fun k => if k = 0 then x1 else if k = 1 then x2 else y)
              (rM (rA (rV 0) (rV 1)) (rV 2))
              (rA (rM (rV 0) (rV 2)) (rM (rV 1) (rV 2))) (by decide)
          have hEq : qEq (qMul x y) (qAdd (qMul x1 y) (qMul x2 y)) :=
            qEq_trans hEq1 hEq2
          exact (qLt_congr (qEq_refl w) hEq).mp hwxy
        exact ⟨qMul x1 y, qMul x2 y, ha_mem, hb_mem, hwlt⟩



theorem lp2_cMulNonneg_respects (p : RatV3) (A : Cut) (_hAr : respects A) :
    respects (cMulNonneg (ofRat p) A) := by
  intro q1 q2 hq
  constructor
  · intro h
    rcases h with hneg | ⟨x, y, hx, hy, hx0, hy0, hlt⟩
    · exact Or.inl ((qLt_congr hq (qEq_refl qZero)).mp hneg)
    · exact Or.inr ⟨x, y, hx, hy, hx0, hy0,
        (qLt_congr hq (qEq_refl (qMul x y))).mp hlt⟩
  · intro h
    rcases h with hneg | ⟨x, y, hx, hy, hx0, hy0, hlt⟩
    · exact Or.inl ((qLt_congr (qEq_symm hq) (qEq_refl qZero)).mp hneg)
    · exact Or.inr ⟨x, y, hx, hy, hx0, hy0,
        (qLt_congr (qEq_symm hq) (qEq_refl (qMul x y))).mp hlt⟩



theorem lp2_qInv_pos_of_pos {p : RatV3} (hp : qLt qZero p) (hne : p.num ≠ 0) :
    qLt qZero (qInv p hne) := bt2m_qInv_pos hp hne

theorem lp2_cMul_rat_isReal (p : RatV3) (hp : qLt qZero p) (A : Cut)
    (hA : IsReal A) (hAp : cLt zero A) :
    IsReal (cMul (ofRat p) A) := by
  have hcut : IsCut (cMul (ofRat p) A) :=
    T_BT_2_2_cMul_isCut (ofRat p) A (T_BT_2_2_ofRat_isCut p) hA.1
  refine ⟨hcut, ?_⟩
  have hred : cEq (cMul (ofRat p) A) (cMulNonneg (ofRat p) A) :=
    qb1_cMul_pos_eq p hp A hA.1 hAp
  have hne : p.num ≠ 0 := by
    have h1 : (0 : Int) < p.num := (bt2_qLt_zero_iff p).mp hp
    omega
  have hpinvpos : qLt qZero (qInv p hne) := bt2m_qInv_pos hp hne
  intro q1 q2 h12
  have hshown : (cMulNonneg (ofRat p) A).L q1 ∨ ¬ (cMulNonneg (ofRat p) A).L q2 := by
    rcases bt2n_qLt_trichotomy q2 qZero with hq2neg | hq2eq | hq2pos
    · have hq1neg : qLt q1 qZero := qLt_trans q1 q2 qZero h12 hq2neg
      exact Or.inl (Or.inl hq1neg)
    · have hq1neg : qLt q1 qZero :=
        (qLt_congr (qEq_refl q1) (qEq_symm hq2eq)).mpr h12
      exact Or.inl (Or.inl hq1neg)
    · rcases bt2n_qLt_trichotomy q1 qZero with hq1neg | hq1eq | hq1pos
      · exact Or.inl (Or.inl hq1neg)
      · have hzmem : (cMulNonneg (ofRat p) A).L qZero :=
          lp2_cMulNonneg_zero_mem p hp A hA.1 hAp
        have hresp := lp2_cMulNonneg_respects p A hA.1.1
        exact Or.inl ((hresp qZero q1 (qEq_symm hq1eq)).mp hzmem)
      · let pinv := qInv p hne
        let r1 := qMul q1 pinv
        let r2 := qMul q2 pinv
        have hr12 : qLt r1 r2 := by
          have h1 := qb1_qMul_lt_mul_right q1 q2 pinv h12 hpinvpos
          exact h1
        rcases hA.2 r1 r2 hr12 with hr1A | hr2not
        · -- A.L r1
          have hr1pos : qLt qZero r1 := qb1_qMul_pos hq1pos hpinvpos
          obtain ⟨y, hyA, hr1y⟩ := hA.1.2.2.2.2 r1 hr1A
          have hypos : qLt qZero y := qLt_trans qZero r1 y hr1pos hr1y
          have hq1py : qLt q1 (qMul p y) := by
            have h1 := lp2_qMul_lt_left_pos hr1y hp
            have hEq : qEq q1 (qMul p r1) :=
              qEq_symm (bt2m_qMul_div_self hp hne)
            exact (qLt_congr hEq (qEq_refl (qMul p y))).mpr h1
          obtain ⟨z, hq1z, hzpy⟩ := bt2_qLt_mid hq1py
          have hyne : y.num ≠ 0 := by
            have h1 : (0 : Int) < y.num := (bt2_qLt_zero_iff y).mp hypos
            omega
          let x := qMul z (qInv y hyne)
          have hxltp : qLt x p :=
            (bt2m_qLt_div_left_iff hypos hyne).mpr hzpy
          have hxpos : qLt qZero x :=
            qb1_qMul_pos (qLt_trans qZero q1 z hq1pos hq1z)
              (bt2m_qInv_pos hypos hyne)
          have hxy : qEq (qMul x y) z := by
            have h1 := bt2m_qMul_div_self (b := z) hypos hyne
            exact qEq_trans (qMul_comm x y) h1
          have hq1xy : qLt q1 (qMul x y) :=
            (qLt_congr (qEq_refl q1) (qEq_symm hxy)).mp hq1z
          exact Or.inl (Or.inr ⟨x, y, hxltp, hyA, hxpos, hypos, hq1xy⟩)
        · exact Or.inr (fun hq2N => by
            rcases hq2N with hq2neg | ⟨x, y, hxltp, hyA, hxpos, hypos, hq2xy⟩
            · exact absurd hq2pos (bt2n_qLt_asymm q2 qZero hq2neg)
            · have hltpy : qLt (qMul x y) (qMul p y) :=
                qb1_qMul_lt_mul_right x p y hxltp hypos
              have hq2py : qLt q2 (qMul p y) := qLt_trans q2 (qMul x y) (qMul p y) hq2xy hltpy
              have hq2yp : qLt q2 (qMul y p) :=
                (qLt_congr (qEq_refl q2) (qMul_comm p y)).mp hq2py
              have hr2y : qLt r2 y := (bt2m_qLt_div_left_iff hp hne).mpr hq2yp
              exact hr2not (hA.1.2.2.2.1 y r2 hyA hr2y))
  rcases hshown with h1 | h2
  · exact Or.inl ((hred q1).mpr h1)
  · exact Or.inr (fun hcq2 => h2 ((hred q2).mp hcq2))



theorem lp2_cMul_rat_congr_left {p q : RatV3} (h : qEq p q) (A : Cut) :
    cEq (cMul (ofRat p) A) (cMul (ofRat q) A) :=
  bt2n_cMul_congr _ _ _ _ (bt2m_ofRat_congr h) (bt2_cEq_refl A)

theorem lp2_pi_pos : cLt zero piCut := by
  have hlow : cLt (ofRat qb1_q314c) piCut := T_BT_3_2_pi_isReal.2.1
  exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) (T_BT_2_2_ofRat_isCut qb1_q314c)
    (T_BT_2_2_ofRat_lt qZero qb1_q314c (by decide)) hlow

theorem lp2_pi_isReal : IsReal piCut := btl11_piCut_isReal

theorem lp2_scaled_pi_pos (p : RatV3) (hp : qLt qZero p) :
    cLt zero (cMul (ofRat p) piCut) := by
  obtain ⟨a, hapos, hamem⟩ :=
    lp2_cMulNonneg_has_pos p hp piCut lp2_pi_isReal.1 lp2_pi_pos
  have hred : cEq (cMul (ofRat p) piCut) (cMulNonneg (ofRat p) piCut) :=
    qb1_cMul_pos_eq p hp piCut lp2_pi_isReal.1 lp2_pi_pos
  refine ⟨a, (hred a).mpr hamem, ?_⟩
  exact fun h => bt2n_qLt_asymm qZero a hapos h

theorem lp2_piTwelfth_pos : cLt zero piTwelfthCut :=
  lp2_scaled_pi_pos QB2.qTwelfth (by decide)
theorem lp2_piSixth_pos : cLt zero piSixthCut :=
  lp2_scaled_pi_pos QB1.qSixth (by decide)
theorem lp2_piQuarter_pos : cLt zero piQuarterCut :=
  lp2_scaled_pi_pos qQuarter (by decide)
theorem lp2_piHalf_pos : cLt zero piHalfCutLP :=
  lp2_scaled_pi_pos qHalf (by decide)
theorem lp2_threePiQuarter_pos : cLt zero threePiQuarterCut :=
  lp2_scaled_pi_pos QB2.qThreeQuarters (by decide)
theorem lp2_fivePiSixth_pos : cLt zero fivePiSixthCut :=
  lp2_scaled_pi_pos qFiveSixths (by decide)

theorem lp2_piTwelfth_isReal : IsReal piTwelfthCut :=
  lp2_cMul_rat_isReal QB2.qTwelfth (by decide) piCut lp2_pi_isReal lp2_pi_pos
theorem lp2_piSixth_isReal : IsReal piSixthCut :=
  lp2_cMul_rat_isReal QB1.qSixth (by decide) piCut lp2_pi_isReal lp2_pi_pos
theorem lp2_piQuarter_isReal : IsReal piQuarterCut :=
  lp2_cMul_rat_isReal qQuarter (by decide) piCut lp2_pi_isReal lp2_pi_pos
theorem lp2_piHalf_isReal : IsReal piHalfCutLP :=
  lp2_cMul_rat_isReal qHalf (by decide) piCut lp2_pi_isReal lp2_pi_pos
theorem lp2_threePiQuarter_isReal : IsReal threePiQuarterCut :=
  lp2_cMul_rat_isReal QB2.qThreeQuarters (by decide) piCut lp2_pi_isReal lp2_pi_pos
theorem lp2_fivePiSixth_isReal : IsReal fivePiSixthCut :=
  lp2_cMul_rat_isReal qFiveSixths (by decide) piCut lp2_pi_isReal lp2_pi_pos



theorem lp2_not_mem_upper {A : Cut} (hresp : respects A) (hdown : downward A)
    {q : RatV3} (hq : ¬ A.L q) : upper A q := by
  intro s hs
  rcases bt2n_qLt_trichotomy s q with hlt | heq | hgt
  · exact hlt
  · exact absurd ((hresp s q heq).mp hs) hq
  · exact absurd (hdown s q hs hgt) hq

theorem lp2_cLt_cAdd_right {A B C : Cut} (hA : IsCut A) (hB : IsCut B)
    (hC : IsReal C) (h : cLt A B) : cLt (cAdd A C) (cAdd B C) := by
  obtain ⟨q, hqB, hqA⟩ := h
  obtain ⟨q', hq'B, hqq'⟩ := hB.2.2.2.2 q hqB
  have hε : qLt qZero (qSub q' q) := bt2_qSub_pos hqq'
  obtain ⟨x, r, hxC, hrUp, hgap⟩ := bt2n_upper_close C hC (qSub q' q) hε
  have hqUp : upper A q := lp2_not_mem_upper hA.1 hA.2.2.2.1 hqA
  refine ⟨qAdd q r, ?_, ?_⟩
  · have hlt : qLt (qAdd q r) (qAdd q' x) := by
      have h1 := qAdd_qLt (qSub r x) (qSub q' q) (qAdd x q) hgap
      have hL : qEq (qAdd (qSub r x) (qAdd x q)) (qAdd q r) :=
        qRing_eq (fun k => if k = 0 then r else if k = 1 then x else q)
          (rA (rS (rV 0) (rV 1)) (rA (rV 1) (rV 2)))
          (rA (rV 2) (rV 0)) (by decide)
      have hR : qEq (qAdd (qSub q' q) (qAdd x q)) (qAdd q' x) :=
        qRing_eq (fun k => if k = 0 then q' else if k = 1 then q else x)
          (rA (rS (rV 0) (rV 1)) (rA (rV 2) (rV 1)))
          (rA (rV 0) (rV 2)) (by decide)
      exact (qLt_congr hL hR).mp h1
    exact ⟨q', x, hq'B, hxC, hlt⟩
  · intro hmem
    obtain ⟨a, c, haA, hcC, hwlt⟩ := hmem
    have haq : qLt a q := hqUp a haA
    have hcr : qLt c r := hrUp c hcC
    have hlt1 : qLt (qAdd a c) (qAdd q c) := qAdd_qLt a q c haq
    have hlt2 : qLt (qAdd q c) (qAdd q r) :=
      (qLt_congr (qAdd_comm c q) (qAdd_comm r q)).mp (qAdd_qLt c r q hcr)
    have hsumlt : qLt (qAdd a c) (qAdd q r) := qLt_trans _ _ _ hlt1 hlt2
    exact qLt_irrefl (qAdd q r) (qLt_trans _ _ _ hwlt hsumlt)

theorem lp2_cLt_cAdd_left {A B C : Cut} (hA : IsCut A) (hB : IsCut B)
    (hC : IsReal C) (h : cLt A B) : cLt (cAdd C A) (cAdd C B) := by
  have h1 := lp2_cLt_cAdd_right hA hB hC h
  have h2 := qb1_cLt_congr_left (T_BT_2_2_cAdd_comm A C) h1
  exact qb1_cLt_congr_right (T_BT_2_2_cAdd_comm B C) h2

theorem lp2_cAdd_cancel_plus_neg (A C : Cut) (hA : IsCut A) (hC : IsReal C) :
    cEq (cAdd (cAdd A C) (cNeg C)) A := by
  have h1 : cEq (cAdd (cAdd A C) (cNeg C)) (cAdd A (cAdd C (cNeg C))) :=
    T_BT_2_2_cAdd_assoc A C (cNeg C)
  have h2 : cEq (cAdd C (cNeg C)) zero := T_BT_2_2_cAdd_neg C hC
  have h3 : cEq (cAdd A (cAdd C (cNeg C))) (cAdd A zero) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) h2
  have h4 : cEq (cAdd A zero) A := T_BT_2_2_cAdd_zero A hA
  exact bt2_cEq_trans _ _ _ h1 (bt2_cEq_trans _ _ _ h3 h4)

theorem lp2_cAdd_cancel_neg_plus (A C : Cut) (hA : IsCut A) (hC : IsReal C) :
    cEq (cAdd (cAdd A (cNeg C)) C) A := by
  have h1 : cEq (cAdd (cAdd A (cNeg C)) C) (cAdd A (cAdd (cNeg C) C)) :=
    T_BT_2_2_cAdd_assoc A (cNeg C) C
  have h2 : cEq (cAdd (cNeg C) C) zero :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm (cNeg C) C) (T_BT_2_2_cAdd_neg C hC)
  have h3 : cEq (cAdd A (cAdd (cNeg C) C)) (cAdd A zero) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) h2
  have h4 : cEq (cAdd A zero) A := T_BT_2_2_cAdd_zero A hA
  exact bt2_cEq_trans _ _ _ h1 (bt2_cEq_trans _ _ _ h3 h4)

theorem lp2_isReal_cNeg_ofRat (r : RatV3) : IsReal (cNeg (ofRat r)) := by
  have hcut : IsCut (cNeg (ofRat r)) :=
    T_BT_2_2_cNeg_isCut (ofRat r) (T_BT_2_2_ofRat_isCut r)
  have hceq : cEq (cNeg (ofRat r)) (ofRat (qNeg r)) := bt2m_cNeg_ofRat r
  have hlocR : Located (ofRat (qNeg r)) := (qb1_ofRat_isReal (qNeg r)).2
  refine ⟨hcut, ?_⟩
  intro p q hpq
  rcases hlocR p q hpq with h1 | h2
  · exact Or.inl ((hceq p).mpr h1)
  · exact Or.inr (fun h => h2 ((hceq q).mp h))

theorem lp2_cLt_cSub_iff {a b : Cut} {r : RatV3} (ha : IsCut a) (hb : IsCut b) :
    cLt a (cSub b (ofRat r)) ↔ cLt (cAdd a (ofRat r)) b := by
  have hrR : IsReal (ofRat r) := qb1_ofRat_isReal r
  have hrCut : IsCut (ofRat r) := T_BT_2_2_ofRat_isCut r
  constructor
  · intro h
    have hnegcut : IsCut (cNeg (ofRat r)) :=
      T_BT_2_2_cNeg_isCut (ofRat r) hrCut
    have hcsub : IsCut (cSub b (ofRat r)) :=
      T_BT_2_2_cAdd_isCut b (cNeg (ofRat r)) hb hnegcut
    have h1 := lp2_cLt_cAdd_right ha hcsub hrR h
    have hcancel := lp2_cAdd_cancel_neg_plus b (ofRat r) hb hrR
    exact qb1_cLt_congr_right hcancel h1
  · intro h
    have hacut : IsCut (cAdd a (ofRat r)) :=
      T_BT_2_2_cAdd_isCut a (ofRat r) ha hrCut
    have h1 := lp2_cLt_cAdd_right hacut hb (lp2_isReal_cNeg_ofRat r) h
    have hcancel := lp2_cAdd_cancel_plus_neg a (ofRat r) ha hrR
    exact qb1_cLt_congr_left hcancel h1



theorem lp2_cMul_rat_add (p q : RatV3) (hp : qLt qZero p) (hq : qLt qZero q)
    (A : Cut) (hA : IsCut A) (hAp : cLt zero A) :
    cEq (cAdd (cMul (ofRat p) A) (cMul (ofRat q) A))
        (cMul (ofRat (qAdd p q)) A) := by
  have hpA := qb1_cMul_pos_eq p hp A hA hAp
  have hqA := qb1_cMul_pos_eq q hq A hA hAp
  have hpq := bt2m_add_pos (qLe_of_qLt qZero p hp) hq
  have hpqA := qb1_cMul_pos_eq (qAdd p q) hpq A hA hAp
  have hmain := lp2_cMulNonneg_rat_add p q hp hq A hA hAp
  have hleft : cEq (cAdd (cMul (ofRat p) A) (cMul (ofRat q) A))
      (cAdd (cMulNonneg (ofRat p) A) (cMulNonneg (ofRat q) A)) :=
    bt2_cAdd_congr_cEq hpA hqA
  have hright : cEq (cMulNonneg (ofRat (qAdd p q)) A) (cMul (ofRat (qAdd p q)) A) :=
    T_BT_2_2_cEq_symm _ _ hpqA
  exact bt2_cEq_trans _ _ _ hleft (bt2_cEq_trans _ _ _ hmain hright)


theorem lp2_pi_add_eq (p q r : RatV3) (hp : qLt qZero p) (hq : qLt qZero q)
    (hr : qEq (qAdd p q) r) :
    cEq (cAdd (cMul (ofRat p) piCut) (cMul (ofRat q) piCut))
        (cMul (ofRat r) piCut) := by
  have h1 := lp2_cMul_rat_add p q hp hq piCut lp2_pi_isReal.1 lp2_pi_pos
  have h2 := lp2_cMul_rat_congr_left hr piCut
  exact bt2_cEq_trans _ _ _ h1 h2

theorem lp2_piSixth_eq :
    cEq (cAdd piTwelfthCut piTwelfthCut) piSixthCut :=
  lp2_pi_add_eq QB2.qTwelfth QB2.qTwelfth QB1.qSixth (by decide) (by decide) (by decide)

theorem lp2_piQuarter_eq :
    cEq (cAdd piSixthCut piTwelfthCut) piQuarterCut :=
  lp2_pi_add_eq QB1.qSixth QB2.qTwelfth qQuarter (by decide) (by decide) (by decide)

theorem lp2_piHalf_eq :
    cEq (cAdd piQuarterCut piQuarterCut) piHalfCutLP :=
  lp2_pi_add_eq qQuarter qQuarter qHalf (by decide) (by decide) (by decide)

theorem lp2_threePiQuarter_eq :
    cEq (cAdd piQuarterCut piHalfCutLP) threePiQuarterCut :=
  lp2_pi_add_eq qQuarter qHalf QB2.qThreeQuarters (by decide) (by decide) (by decide)

theorem lp2_fivePiSixth_eq :
    cEq (cAdd threePiQuarterCut piTwelfthCut) fivePiSixthCut :=
  lp2_pi_add_eq QB2.qThreeQuarters QB2.qTwelfth qFiveSixths (by decide) (by decide) (by decide)

theorem lp2_piTwelfth_lt_piSixth : cLt piTwelfthCut piSixthCut := by
  have h0 := lp2_cLt_cAdd_right (T_BT_2_2_ofRat_isCut qZero)
    lp2_piTwelfth_isReal.1 lp2_piTwelfth_isReal lp2_piTwelfth_pos
  have hzero : cEq (cAdd (ofRat qZero) piTwelfthCut) piTwelfthCut :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm (ofRat qZero) piTwelfthCut)
      (T_BT_2_2_cAdd_zero piTwelfthCut lp2_piTwelfth_isReal.1)
  have h1 := qb1_cLt_congr_left hzero h0
  exact qb1_cLt_congr_right lp2_piSixth_eq h1

theorem lp2_piSixth_lt_piQuarter : cLt piSixthCut piQuarterCut := by
  have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero)
    lp2_piTwelfth_isReal.1 lp2_piSixth_isReal lp2_piTwelfth_pos
  have hzero : cEq (cAdd piSixthCut (ofRat qZero)) piSixthCut :=
    T_BT_2_2_cAdd_zero piSixthCut lp2_piSixth_isReal.1
  have h1 := qb1_cLt_congr_left hzero h0
  exact qb1_cLt_congr_right lp2_piQuarter_eq h1

theorem lp2_piQuarter_lt_piHalf : cLt piQuarterCut piHalfCutLP := by
  have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero)
    lp2_piQuarter_isReal.1 lp2_piQuarter_isReal lp2_piQuarter_pos
  have hzero : cEq (cAdd piQuarterCut (ofRat qZero)) piQuarterCut :=
    T_BT_2_2_cAdd_zero piQuarterCut lp2_piQuarter_isReal.1
  have h1 := qb1_cLt_congr_left hzero h0
  exact qb1_cLt_congr_right lp2_piHalf_eq h1

theorem lp2_piHalf_lt_threePiQuarter : cLt piHalfCutLP threePiQuarterCut := by
  have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero)
    lp2_piQuarter_isReal.1 lp2_piHalf_isReal lp2_piQuarter_pos
  have hzero : cEq (cAdd piHalfCutLP (ofRat qZero)) piHalfCutLP :=
    T_BT_2_2_cAdd_zero piHalfCutLP lp2_piHalf_isReal.1
  have h1 := qb1_cLt_congr_left hzero h0
  have hcomm : cEq (cAdd piHalfCutLP piQuarterCut) (cAdd piQuarterCut piHalfCutLP) :=
    T_BT_2_2_cAdd_comm piHalfCutLP piQuarterCut
  have h2 := qb1_cLt_congr_right hcomm h1
  exact qb1_cLt_congr_right lp2_threePiQuarter_eq h2

theorem lp2_threePiQuarter_lt_fivePiSixth : cLt threePiQuarterCut fivePiSixthCut := by
  have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero)
    lp2_piTwelfth_isReal.1 lp2_threePiQuarter_isReal lp2_piTwelfth_pos
  have hzero : cEq (cAdd threePiQuarterCut (ofRat qZero)) threePiQuarterCut :=
    T_BT_2_2_cAdd_zero threePiQuarterCut lp2_threePiQuarter_isReal.1
  have h1 := qb1_cLt_congr_left hzero h0
  exact qb1_cLt_congr_right lp2_fivePiSixth_eq h1

theorem lp2_piSixth_eq_piQuarter_minus :
    cEq piCut (cAdd fivePiSixthCut piSixthCut) := by
  have h1 : cEq (cAdd fivePiSixthCut piSixthCut) (cMul (ofRat qOne) piCut) :=
    lp2_cMul_rat_add qFiveSixths QB1.qSixth (by decide) (by decide)
      piCut lp2_pi_isReal.1 lp2_pi_pos |> fun h =>
        bt2_cEq_trans _ _ _ h
          (lp2_cMul_rat_congr_left (by decide : qEq (qAdd qFiveSixths QB1.qSixth) qOne) piCut)
  have h2 : cEq (cMul (ofRat qOne) piCut) piCut :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cMul_comm (ofRat qOne) piCut)
      (T_BT_2_2_cMul_one piCut lp2_pi_isReal)
  exact T_BT_2_2_cEq_symm _ _ (bt2_cEq_trans _ _ _ h1 h2)

theorem lp2_fivePiSixth_lt_pi : cLt fivePiSixthCut piCut := by
  have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero)
    lp2_piSixth_isReal.1 lp2_fivePiSixth_isReal lp2_piSixth_pos
  have hzero : cEq (cAdd fivePiSixthCut (ofRat qZero)) fivePiSixthCut :=
    T_BT_2_2_cAdd_zero fivePiSixthCut lp2_fivePiSixth_isReal.1
  have h1 := qb1_cLt_congr_left hzero h0
  exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ lp2_piSixth_eq_piQuarter_minus) h1



theorem lp2_cLt_le_trans {A B C : Cut} (h1 : cLt A B) (h2 : cLe B C) : cLt A C := by
  obtain ⟨q, hqB, hqA⟩ := h1
  exact ⟨q, h2 q hqB, hqA⟩

theorem lp2_ofRat_lt_scaled_pi (p Lb U : RatV3) (hp : qLt qZero p)
    (hLb : qLe qZero Lb) (h1 : cLt (ofRat Lb) piCut)
    (hU : qLt U (qMul p Lb)) :
    cLt (ofRat U) (cMul (ofRat p) piCut) := by
  have h := qb1_cMulNonneg_lower p Lb U hp hLb piCut lp2_pi_isReal.1 h1 hU
  have hred : cEq (cMul (ofRat p) piCut) (cMulNonneg (ofRat p) piCut) :=
    qb1_cMul_pos_eq p hp piCut lp2_pi_isReal.1 lp2_pi_pos
  exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hred) h

theorem lp2_quarter_lt_piTwelfth : cLt (ofRat qQuarter) piTwelfthCut := by
  have h1 : cLt (ofRat qb1_q314c) piCut := T_BT_3_2_pi_isReal.2.1
  have hLb : qLe qZero qb1_q314c := qLe_of_qLt qZero qb1_q314c (by decide)
  have hU : qLt qQuarter (qMul QB2.qTwelfth qb1_q314c) := by decide
  exact lp2_ofRat_lt_scaled_pi QB2.qTwelfth qb1_q314c qQuarter (by decide) hLb h1 hU

theorem T_LP_2_4_three_zones_cut : T_LP_2_4_three_zones_cut_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro delta hpos hlt
    have hrR : IsReal (ofRat delta) := qb1_ofRat_isReal delta
    have hrCut : IsCut (ofRat delta) := T_BT_2_2_ofRat_isCut delta
    have htheta0cut : IsCut (theta0Cut delta) :=
      T_BT_2_2_cAdd_isCut piSixthCut (cNeg (ofRat delta))
        lp2_piSixth_isReal.1 (T_BT_2_2_cNeg_isCut (ofRat delta) hrCut)
    have htheta1cut : IsCut (theta1Cut delta) :=
      T_BT_2_2_cAdd_isCut fivePiSixthCut (cNeg (ofRat delta))
        lp2_fivePiSixth_isReal.1 (T_BT_2_2_cNeg_isCut (ofRat delta) hrCut)
    have h1 : cLt zero (theta0Cut delta) := by
      have hpi6 : cLt (ofRat delta) piSixthCut :=
        qb1_cLt_trans hrCut lp2_piTwelfth_isReal.1 hlt lp2_piTwelfth_lt_piSixth
      have hzero : cEq (cAdd (ofRat qZero) (ofRat delta)) (ofRat delta) :=
        bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm (ofRat qZero) (ofRat delta))
          (T_BT_2_2_cAdd_zero (ofRat delta) hrCut)
      have h2 : cLt (cAdd (ofRat qZero) (ofRat delta)) piSixthCut :=
        qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hzero) hpi6
      exact (lp2_cLt_cSub_iff (T_BT_2_2_ofRat_isCut qZero) lp2_piSixth_isReal.1).mpr h2
    have h2 : cLt (theta0Cut delta) piQuarterCut := by
      have hle4 : cLe piQuarterCut (cAdd piQuarterCut (ofRat delta)) := by
        have hmono : cLe (cAdd piQuarterCut (ofRat qZero))
            (cAdd piQuarterCut (ofRat delta)) :=
          bt2m_cAdd_mono (T_BT_2_2_cLe_refl piQuarterCut)
            (T_BT_2_2_ofRat_le qZero delta (qLe_of_qLt qZero delta hpos))
        exact bt2_cLe_of_cEq (T_BT_2_2_cAdd_zero piQuarterCut lp2_piQuarter_isReal.1) hmono
      have hpi6lt : cLt piSixthCut (cAdd piQuarterCut (ofRat delta)) :=
        lp2_cLt_le_trans lp2_piSixth_lt_piQuarter hle4
      have htheta0add : cEq (cAdd (theta0Cut delta) (ofRat delta)) piSixthCut :=
        lp2_cAdd_cancel_neg_plus piSixthCut (ofRat delta) lp2_piSixth_isReal.1 hrR
      have h1' : cLt (cAdd (theta0Cut delta) (ofRat delta))
          (cAdd piQuarterCut (ofRat delta)) :=
        qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ htheta0add) hpi6lt
      have h2' : cLt (cAdd (cAdd (theta0Cut delta) (ofRat delta)) (cNeg (ofRat delta)))
          (cAdd (cAdd piQuarterCut (ofRat delta)) (cNeg (ofRat delta))) :=
        lp2_cLt_cAdd_right
          (T_BT_2_2_cAdd_isCut (theta0Cut delta) (ofRat delta) htheta0cut hrCut)
          (T_BT_2_2_cAdd_isCut piQuarterCut (ofRat delta) lp2_piQuarter_isReal.1 hrCut)
          (lp2_isReal_cNeg_ofRat delta) h1'
      have hlc := lp2_cAdd_cancel_plus_neg (theta0Cut delta) (ofRat delta) htheta0cut hrR
      have hrc := lp2_cAdd_cancel_plus_neg piQuarterCut (ofRat delta) lp2_piQuarter_isReal.1 hrR
      exact qb1_cLt_congr_right hrc (qb1_cLt_congr_left hlc h2')
    have h3 : cLt threePiQuarterCut (theta1Cut delta) := by
      have h0 := lp2_cLt_cAdd_left hrCut lp2_piTwelfth_isReal.1
        lp2_threePiQuarter_isReal hlt
      have h1' := qb1_cLt_congr_right lp2_fivePiSixth_eq h0
      exact (lp2_cLt_cSub_iff lp2_threePiQuarter_isReal.1 lp2_fivePiSixth_isReal.1).mpr h1'
    have h4 : cLt (theta1Cut delta) piCut := by
      let B0 := cAdd fivePiSixthCut (ofRat delta)
      have hB0cut : IsCut B0 :=
        T_BT_2_2_cAdd_isCut fivePiSixthCut (ofRat delta)
          lp2_fivePiSixth_isReal.1 hrCut
      have hself : cLt fivePiSixthCut B0 := by
        have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero) hrCut
          lp2_fivePiSixth_isReal (T_BT_2_2_ofRat_lt qZero delta hpos)
        have hzero : cEq (cAdd fivePiSixthCut (ofRat qZero)) fivePiSixthCut :=
          T_BT_2_2_cAdd_zero fivePiSixthCut lp2_fivePiSixth_isReal.1
        exact qb1_cLt_congr_left hzero h0
      have htheta1add : cEq (cAdd (theta1Cut delta) (ofRat delta)) fivePiSixthCut :=
        lp2_cAdd_cancel_neg_plus fivePiSixthCut (ofRat delta)
          lp2_fivePiSixth_isReal.1 hrR
      have hRHS : cLt (cAdd (theta1Cut delta) (ofRat delta)) B0 :=
        qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ htheta1add) hself
      have hL : cLt (theta1Cut delta) (cSub B0 (ofRat delta)) :=
        (lp2_cLt_cSub_iff htheta1cut hB0cut).mpr hRHS
      have hcancel : cEq (cSub B0 (ofRat delta)) fivePiSixthCut :=
        lp2_cAdd_cancel_plus_neg fivePiSixthCut (ofRat delta)
          lp2_fivePiSixth_isReal.1 hrR
      have hlt5 : cLt (theta1Cut delta) fivePiSixthCut :=
        qb1_cLt_congr_right hcancel hL
      exact qb1_cLt_trans htheta1cut lp2_fivePiSixth_isReal.1 hlt5 lp2_fivePiSixth_lt_pi
    have h5 : cLt piHalfCutLP (theta2PolarCut delta) := by
      have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero) hrCut
        lp2_piHalf_isReal (T_BT_2_2_ofRat_lt qZero delta hpos)
      have hzero : cEq (cAdd piHalfCutLP (ofRat qZero)) piHalfCutLP :=
        T_BT_2_2_cAdd_zero piHalfCutLP lp2_piHalf_isReal.1
      exact qb1_cLt_congr_left hzero h0
    have h6 : cLt (theta2PolarCut delta) threePiQuarterCut := by
      have hlt12_4 : cLt piTwelfthCut piQuarterCut :=
        qb1_cLt_trans lp2_piTwelfth_isReal.1 lp2_piSixth_isReal.1
          lp2_piTwelfth_lt_piSixth lp2_piSixth_lt_piQuarter
      have hltq : cLt (ofRat delta) piQuarterCut :=
        qb1_cLt_trans hrCut lp2_piTwelfth_isReal.1 hlt hlt12_4
      have h0 := lp2_cLt_cAdd_left hrCut lp2_piQuarter_isReal.1
        lp2_piHalf_isReal hltq
      have hcomm : cEq (cAdd piHalfCutLP piQuarterCut)
          (cAdd piQuarterCut piHalfCutLP) :=
        T_BT_2_2_cAdd_comm piHalfCutLP piQuarterCut
      have hEq : cEq (cAdd piHalfCutLP piQuarterCut) threePiQuarterCut :=
        bt2_cEq_trans _ _ _ hcomm lp2_threePiQuarter_eq
      exact qb1_cLt_congr_right hEq h0
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have h1 : cLt (ofRat QB2.deltaQ) (ofRat qQuarter) :=
      T_BT_2_2_ofRat_lt QB2.deltaQ qQuarter (by decide)
    exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut QB2.deltaQ)
      (T_BT_2_2_ofRat_isCut qQuarter) h1 lp2_quarter_lt_piTwelfth
  · have h1 : cLt (ofRat QB2.deltaNu) (ofRat qQuarter) :=
      T_BT_2_2_ofRat_lt QB2.deltaNu qQuarter (by decide)
    exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut QB2.deltaNu)
      (T_BT_2_2_ofRat_isCut qQuarter) h1 lp2_quarter_lt_piTwelfth
  · have h1 : cLt (ofRat QB2.deltaL) (ofRat qQuarter) :=
      T_BT_2_2_ofRat_lt QB2.deltaL qQuarter (by decide)
    exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut QB2.deltaL)
      (T_BT_2_2_ofRat_isCut qQuarter) h1 lp2_quarter_lt_piTwelfth
  · intro k
    refine Fin.cases ?_ (fun k1 => ?_) k
    · decide
    · refine Fin.cases ?_ (fun k2 => ?_) k1
      · decide
      · refine Fin.cases ?_ (fun k3 => Fin.elim0 k3) k2
        decide
  · exact (qEqB_iff _ _).mp (by decide)



theorem lp2_scaled_pi_lt_ofRat_four (p : RatV3) (hp : qLt qZero p)
    (h : qLt (qMul p qb1_q315c) qFour) :
    cLt (cMul (ofRat p) piCut) (ofRat qFour) := by
  have hup : cLt piCut (ofRat qb1_q315c) := T_BT_3_2_pi_isReal.2.2
  have h1 : cLt (cMulNonneg (ofRat p) piCut) (ofRat qFour) :=
    qb1_cMulNonneg_upper p qb1_q315c qFour hp (by decide) piCut lp2_pi_isReal.1 hup h
  have hred : cEq (cMul (ofRat p) piCut) (cMulNonneg (ofRat p) piCut) :=
    qb1_cMul_pos_eq p hp piCut lp2_pi_isReal.1 lp2_pi_pos
  exact qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hred) h1

theorem lp2_ofRat_four_lt_scaled_pi (p : RatV3) (hp : qLt qZero p)
    (h : qLt qFour (qMul p qb1_q314c)) :
    cLt (ofRat qFour) (cMul (ofRat p) piCut) := by
  have hlo : cLt (ofRat qb1_q314c) piCut := T_BT_3_2_pi_isReal.2.1
  have hLb : qLe qZero qb1_q314c := qLe_of_qLt qZero qb1_q314c (by decide)
  exact lp2_ofRat_lt_scaled_pi p qb1_q314c qFour hp hLb hlo h

theorem lp2_cLt_asymm {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (h1 : cLt A B) (h2 : cLt B A) : False := by
  obtain ⟨q, hqB, hqA⟩ := h1
  obtain ⟨r, hrA, hrB⟩ := h2
  rcases bt2n_qLt_trichotomy q r with hqr | hqeq | hrq
  · exact hqA (hA.2.2.2.1 r q hrA hqr)
  · exact hqA ((hA.1 r q (qEq_symm hqeq)).mp hrA)
  · exact hrB (hB.2.2.2.1 q r hqB hrq)

theorem lp2_not_cEq_of_cLt {A B : Cut} (h : cLt A B) : ¬ cEq A B := by
  intro heq
  obtain ⟨q, hqB, hqA⟩ := h
  exact hqA ((heq q).mpr hqB)

theorem lp2_not_cEq_of_cLt_right {A B : Cut} (h : cLt A B) : ¬ cEq B A :=
  fun heq => lp2_not_cEq_of_cLt h (T_BT_2_2_cEq_symm _ _ heq)

theorem lp2_negBand_one : inNegBandCut 1 := by
  refine ⟨?_, ?_⟩
  · have hp : qLt qZero (qMul (qOfInt (1 : Nat)) qHalf) := by decide
    have hU : qLt (qMul (qMul (qOfInt (1 : Nat)) qHalf) qb1_q315c) qFour := by decide
    exact lp2_scaled_pi_lt_ofRat_four (qMul (qOfInt (1 : Nat)) qHalf) hp hU
  · have hp : qLt qZero (qMul (qOfInt (1 : Nat)) qb1_q315c) := by decide
    -- wait need p = qMul (qOfInt 1) qThreeHalves for the second band
    have hp' : qLt qZero (qMul (qOfInt (1 : Nat)) QB0.qThreeHalves) := by decide
    have hU : qLt qFour (qMul (qMul (qOfInt (1 : Nat)) QB0.qThreeHalves) qb1_q314c) := by decide
    exact lp2_ofRat_four_lt_scaled_pi (qMul (qOfInt (1 : Nat)) QB0.qThreeHalves) hp' hU

theorem lp2_not_negBand_three : ¬ inNegBandCut 3 := by
  intro h
  have hp : qLt qZero (qMul (qOfInt (3 : Nat)) qHalf) := by decide
  have hU : qLt qFour (qMul (qMul (qOfInt (3 : Nat)) qHalf) qb1_q314c) := by decide
  have h4 : cLt (ofRat qFour) (cMul (ofRat (qMul (qOfInt (3 : Nat)) qHalf)) piCut) :=
    lp2_ofRat_four_lt_scaled_pi _ hp hU
  have hcut1 : IsCut (cMul (ofRat (qMul (qOfInt (3 : Nat)) qHalf)) piCut) :=
    T_BT_2_2_cMul_isCut (ofRat _) piCut (T_BT_2_2_ofRat_isCut _)
      lp2_pi_isReal.1
  exact lp2_cLt_asymm (T_BT_2_2_ofRat_isCut qFour) hcut1 h4 h.1

theorem lp2_not_negBand_five : ¬ inNegBandCut 5 := by
  intro h
  have hp : qLt qZero (qMul (qOfInt (5 : Nat)) qHalf) := by decide
  have hU : qLt qFour (qMul (qMul (qOfInt (5 : Nat)) qHalf) qb1_q314c) := by decide
  have h4 : cLt (ofRat qFour) (cMul (ofRat (qMul (qOfInt (5 : Nat)) qHalf)) piCut) :=
    lp2_ofRat_four_lt_scaled_pi _ hp hU
  have hcut1 : IsCut (cMul (ofRat (qMul (qOfInt (5 : Nat)) qHalf)) piCut) :=
    T_BT_2_2_cMul_isCut (ofRat _) piCut (T_BT_2_2_ofRat_isCut _)
      lp2_pi_isReal.1
  exact lp2_cLt_asymm (T_BT_2_2_ofRat_isCut qFour) hcut1 h4 h.1

theorem lp2_not_negBand_eight : ¬ inNegBandCut 8 := by
  intro h
  have hp : qLt qZero (qMul (qOfInt (8 : Nat)) qHalf) := by decide
  have hU : qLt qFour (qMul (qMul (qOfInt (8 : Nat)) qHalf) qb1_q314c) := by decide
  have h4 : cLt (ofRat qFour) (cMul (ofRat (qMul (qOfInt (8 : Nat)) qHalf)) piCut) :=
    lp2_ofRat_four_lt_scaled_pi _ hp hU
  have hcut1 : IsCut (cMul (ofRat (qMul (qOfInt (8 : Nat)) qHalf)) piCut) :=
    T_BT_2_2_cMul_isCut (ofRat _) piCut (T_BT_2_2_ofRat_isCut _)
      lp2_pi_isReal.1
  exact lp2_cLt_asymm (T_BT_2_2_ofRat_isCut qFour) hcut1 h4 h.1



theorem lp2_seal_neq_1 :
    ¬ cEq (cMul (ofRat (qMul (qOfInt (1 : Nat)) qHalf)) piCut) (ofRat qFour) ∧
    ¬ cEq (cMul (ofRat (qOfInt (1 : Nat))) piCut) (ofRat qFour) := by
  constructor
  · have hp : qLt qZero (qMul (qOfInt (1 : Nat)) qHalf) := by decide
    have hU : qLt (qMul (qMul (qOfInt (1 : Nat)) qHalf) qb1_q315c) qFour := by decide
    exact lp2_not_cEq_of_cLt (lp2_scaled_pi_lt_ofRat_four _ hp hU)
  · have hp : qLt qZero (qOfInt (1 : Nat)) := by decide
    have hU : qLt (qMul (qOfInt (1 : Nat)) qb1_q315c) qFour := by decide
    exact lp2_not_cEq_of_cLt (lp2_scaled_pi_lt_ofRat_four (qOfInt (1 : Nat)) hp hU)

theorem lp2_seal_neq_3 :
    ¬ cEq (cMul (ofRat (qMul (qOfInt (3 : Nat)) qHalf)) piCut) (ofRat qFour) ∧
    ¬ cEq (cMul (ofRat (qOfInt (3 : Nat))) piCut) (ofRat qFour) := by
  constructor
  · have hp : qLt qZero (qMul (qOfInt (3 : Nat)) qHalf) := by decide
    have hU : qLt qFour (qMul (qMul (qOfInt (3 : Nat)) qHalf) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi _ hp hU)
  · have hp : qLt qZero (qOfInt (3 : Nat)) := by decide
    have hU : qLt qFour (qMul (qOfInt (3 : Nat)) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi (qOfInt (3 : Nat)) hp hU)

theorem lp2_seal_neq_5 :
    ¬ cEq (cMul (ofRat (qMul (qOfInt (5 : Nat)) qHalf)) piCut) (ofRat qFour) ∧
    ¬ cEq (cMul (ofRat (qOfInt (5 : Nat))) piCut) (ofRat qFour) := by
  constructor
  · have hp : qLt qZero (qMul (qOfInt (5 : Nat)) qHalf) := by decide
    have hU : qLt qFour (qMul (qMul (qOfInt (5 : Nat)) qHalf) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi _ hp hU)
  · have hp : qLt qZero (qOfInt (5 : Nat)) := by decide
    have hU : qLt qFour (qMul (qOfInt (5 : Nat)) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi (qOfInt (5 : Nat)) hp hU)

theorem lp2_seal_neq_8 :
    ¬ cEq (cMul (ofRat (qMul (qOfInt (8 : Nat)) qHalf)) piCut) (ofRat qFour) ∧
    ¬ cEq (cMul (ofRat (qOfInt (8 : Nat))) piCut) (ofRat qFour) := by
  constructor
  · have hp : qLt qZero (qMul (qOfInt (8 : Nat)) qHalf) := by decide
    have hU : qLt qFour (qMul (qMul (qOfInt (8 : Nat)) qHalf) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi _ hp hU)
  · have hp : qLt qZero (qOfInt (8 : Nat)) := by decide
    have hU : qLt qFour (qMul (qOfInt (8 : Nat)) qb1_q314c) := by decide
    exact lp2_not_cEq_of_cLt_right (lp2_ofRat_four_lt_scaled_pi (qOfInt (8 : Nat)) hp hU)

theorem T_LP_2_4_negativity_seal : T_LP_2_4_negativity_seal_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    cases A with
    | Jp =>
        change inNegBandCut 3 ↔ 3 = 1
        exact ⟨fun h => (lp2_not_negBand_three h).elim,
          fun h => absurd h (by decide)⟩
    | Jm =>
        change inNegBandCut 3 ↔ 3 = 1
        exact ⟨fun h => (lp2_not_negBand_three h).elim,
          fun h => absurd h (by decide)⟩
    | G =>
        change inNegBandCut 5 ↔ 5 = 1
        exact ⟨fun h => (lp2_not_negBand_five h).elim,
          fun h => absurd h (by decide)⟩
    | W =>
        change inNegBandCut 3 ↔ 3 = 1
        exact ⟨fun h => (lp2_not_negBand_three h).elim,
          fun h => absurd h (by decide)⟩
    | H =>
        change inNegBandCut 1 ↔ 1 = 1
        exact ⟨fun _ => rfl, fun _ => lp2_negBand_one⟩
    | Dp =>
        change inNegBandCut 1 ↔ 1 = 1
        exact ⟨fun _ => rfl, fun _ => lp2_negBand_one⟩
    | EM =>
        change inNegBandCut 1 ↔ 1 = 1
        exact ⟨fun _ => rfl, fun _ => lp2_negBand_one⟩
    | S =>
        change inNegBandCut 8 ↔ 8 = 1
        exact ⟨fun h => (lp2_not_negBand_eight h).elim,
          fun h => absurd h (by decide)⟩
    | Dm =>
        change inNegBandCut 1 ↔ 1 = 1
        exact ⟨fun _ => rfl, fun _ => lp2_negBand_one⟩
  · intro A
    cases A with
    | Jp => exact lp2_seal_neq_3
    | Jm => exact lp2_seal_neq_3
    | G => exact lp2_seal_neq_5
    | W => exact lp2_seal_neq_3
    | H => exact lp2_seal_neq_1
    | Dp => exact lp2_seal_neq_1
    | EM => exact lp2_seal_neq_1
    | S => exact lp2_seal_neq_8
    | Dm => exact lp2_seal_neq_1
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)



theorem s_cAdd_rot (A C E : Cut) : cEq (cAdd A (cAdd C E)) (cAdd (cAdd A E) C) := by
  have h0 : cEq (cAdd A (cAdd C E)) (cAdd (cAdd A C) E) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc A C E)
  have h2 : cEq (cAdd (cAdd A C) E) (cAdd (cAdd C A) E) :=
    bt2_cAdd_congr_cEq (T_BT_2_2_cAdd_comm A C) (bt2_cEq_refl E)
  have h3 : cEq (cAdd (cAdd C A) E) (cAdd C (cAdd A E)) := T_BT_2_2_cAdd_assoc C A E
  have h4 : cEq (cAdd C (cAdd A E)) (cAdd (cAdd A E) C) := T_BT_2_2_cAdd_comm C (cAdd A E)
  exact bt2_cEq_trans _ _ _ h0 (bt2_cEq_trans _ _ _ h2 (bt2_cEq_trans _ _ _ h3 h4))

theorem s_cAdd_absorb (A E : Cut) (hA : IsReal A) (hE : IsCut E) :
    cEq (cAdd (cAdd A E) (cNeg A)) E := by
  have h1 : cEq (cAdd (cAdd A E) (cNeg A)) (cAdd A (cAdd E (cNeg A))) :=
    T_BT_2_2_cAdd_assoc A E (cNeg A)
  have h2 : cEq (cAdd E (cNeg A)) (cAdd (cNeg A) E) :=
    T_BT_2_2_cAdd_comm E (cNeg A)
  have h3 : cEq (cAdd A (cAdd E (cNeg A))) (cAdd A (cAdd (cNeg A) E)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) h2
  have h4 : cEq (cAdd A (cAdd (cNeg A) E)) (cAdd (cAdd A (cNeg A)) E) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc A (cNeg A) E)
  have h5 : cEq (cAdd (cAdd A (cNeg A)) E) (cAdd zero E) :=
    bt2_cAdd_congr_cEq (T_BT_2_2_cAdd_neg A hA) (bt2_cEq_refl E)
  have h6 : cEq (cAdd zero E) E :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm zero E) (T_BT_2_2_cAdd_zero E hE)
  exact bt2_cEq_trans _ _ _ h1 (bt2_cEq_trans _ _ _ h3 (bt2_cEq_trans _ _ _ h4 (bt2_cEq_trans _ _ _ h5 h6)))

theorem s_familyRearr (A C E : Cut) (hA : IsReal A) (hC : IsReal C) (hE : IsCut E) :
    cEq (cAdd (cAdd A (cAdd C E)) (cAdd (cNeg C) (cAdd (cNeg A) (cNeg A))))
        (cAdd E (cNeg A)) := by
  let R : Cut := cAdd (cNeg A) (cNeg A)
  have hRcut : IsCut R :=
    T_BT_2_2_cAdd_isCut (cNeg A) (cNeg A)
      (T_BT_2_2_cNeg_isCut A hA.1) (T_BT_2_2_cNeg_isCut A hA.1)
  have hrot := s_cAdd_rot A C E
  have hX : cEq (cAdd (cAdd A (cAdd C E)) (cAdd (cNeg C) R))
      (cAdd (cAdd (cAdd A E) C) (cAdd (cNeg C) R)) :=
    bt2_cAdd_congr_cEq hrot (bt2_cEq_refl _)
  have hAssoc1 : cEq (cAdd (cAdd (cAdd A E) C) (cAdd (cNeg C) R))
      (cAdd (cAdd A E) (cAdd C (cAdd (cNeg C) R))) :=
    T_BT_2_2_cAdd_assoc (cAdd A E) C (cAdd (cNeg C) R)
  have hInner0 : cEq (cAdd C (cAdd (cNeg C) R)) (cAdd (cAdd C (cNeg C)) R) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc C (cNeg C) R)
  have hInner1 : cEq (cAdd (cAdd C (cNeg C)) R) (cAdd zero R) :=
    bt2_cAdd_congr_cEq (T_BT_2_2_cAdd_neg C hC) (bt2_cEq_refl R)
  have hInner2 : cEq (cAdd zero R) R :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm zero R) (T_BT_2_2_cAdd_zero R hRcut)
  have hInner : cEq (cAdd C (cAdd (cNeg C) R)) R :=
    bt2_cEq_trans _ _ _ hInner0 (bt2_cEq_trans _ _ _ hInner1 hInner2)
  have hY : cEq (cAdd (cAdd A E) (cAdd C (cAdd (cNeg C) R)))
      (cAdd (cAdd A E) R) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) hInner
  have hZ : cEq (cAdd (cAdd A E) R)
      (cAdd (cAdd (cAdd A E) (cNeg A)) (cNeg A)) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc (cAdd A E) (cNeg A) (cNeg A))
  have hAbsorb : cEq (cAdd (cAdd A E) (cNeg A)) E := s_cAdd_absorb A E hA hE
  have hFinal : cEq (cAdd (cAdd (cAdd A E) (cNeg A)) (cNeg A))
      (cAdd E (cNeg A)) :=
    bt2_cAdd_congr_cEq hAbsorb (bt2_cEq_refl (cNeg A))
  exact bt2_cEq_trans _ _ _ hX (bt2_cEq_trans _ _ _ hAssoc1
    (bt2_cEq_trans _ _ _ hY (bt2_cEq_trans _ _ _ hZ hFinal)))

theorem s_familyCancel (A C E D : Cut) (hA : IsReal A) (hC : IsReal C) (hE : IsReal E)
    (hD : cEq D (cAdd A A)) :
    cEq (cSub (cAdd A (cAdd C E)) (cAdd C D)) (cSub E A) := by
  unfold cSub
  have hCD : cEq (cAdd C D) (cAdd C (cAdd A A)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl C) hD
  have hNegCD : cEq (cNeg (cAdd C D)) (cNeg (cAdd C (cAdd A A))) :=
    bt2n_cNeg_congr _ _ hCD
  have hL1 : cEq (cAdd (cAdd A (cAdd C E)) (cNeg (cAdd C D)))
      (cAdd (cAdd A (cAdd C E)) (cNeg (cAdd C (cAdd A A)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) hNegCD
  have hNegC : cEq (cNeg (cAdd C (cAdd A A)))
      (cAdd (cNeg C) (cNeg (cAdd A A))) :=
    bt2n_cNeg_cAdd C (cAdd A A) hC
  have hNegAA : cEq (cNeg (cAdd A A)) (cAdd (cNeg A) (cNeg A)) :=
    bt2n_cNeg_cAdd A A hA
  have hNegFull : cEq (cNeg (cAdd C (cAdd A A)))
      (cAdd (cNeg C) (cAdd (cNeg A) (cNeg A))) :=
    bt2_cEq_trans _ _ _ hNegC
      (bt2_cAdd_congr_cEq (bt2_cEq_refl (cNeg C)) hNegAA)
  have hL2 : cEq (cAdd (cAdd A (cAdd C E)) (cNeg (cAdd C (cAdd A A))))
      (cAdd (cAdd A (cAdd C E)) (cAdd (cNeg C) (cAdd (cNeg A) (cNeg A)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) hNegFull
  have hRearr := s_familyRearr A C E hA hC hE.1
  exact bt2_cEq_trans _ _ _ hL1 (bt2_cEq_trans _ _ _ hL2 hRearr)

theorem s_familyCancelB (A C E B D : Cut) (hA : IsReal A) (hC : IsReal C)
    (hE : IsReal E) (hB : cEq B (cAdd C E)) (hD : cEq D (cAdd A A)) :
    cEq (cSub (cAdd A B) (cAdd C D)) (cSub E A) := by
  have h1 : cEq (cAdd A B) (cAdd A (cAdd C E)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) hB
  have h2 : cEq (cSub (cAdd A B) (cAdd C D))
      (cSub (cAdd A (cAdd C E)) (cAdd C D)) := by
    unfold cSub
    exact bt2_cAdd_congr_cEq h1 (bt2_cEq_refl (cNeg (cAdd C D)))
  exact bt2_cEq_trans _ _ _ h2 (s_familyCancel A C E D hA hC hE hD)

theorem s_familyCancelTau (A H D : Cut) (hA : IsReal A) (hH : IsReal H)
    (hD : cEq D (cAdd A A)) :
    cEq (cSub A (cAdd H D)) (cNeg (cAdd H A)) := by
  unfold cSub
  have hHD : cEq (cAdd H D) (cAdd H (cAdd A A)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl H) hD
  have hNegHD : cEq (cNeg (cAdd H D)) (cNeg (cAdd H (cAdd A A))) :=
    bt2n_cNeg_congr _ _ hHD
  have hL1 : cEq (cAdd A (cNeg (cAdd H D)))
      (cAdd A (cNeg (cAdd H (cAdd A A)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) hNegHD
  have hNegH : cEq (cNeg (cAdd H (cAdd A A)))
      (cAdd (cNeg H) (cNeg (cAdd A A))) :=
    bt2n_cNeg_cAdd H (cAdd A A) hH
  have hNegAA : cEq (cNeg (cAdd A A)) (cAdd (cNeg A) (cNeg A)) :=
    bt2n_cNeg_cAdd A A hA
  have hNegFull : cEq (cNeg (cAdd H (cAdd A A)))
      (cAdd (cNeg H) (cAdd (cNeg A) (cNeg A))) :=
    bt2_cEq_trans _ _ _ hNegH
      (bt2_cAdd_congr_cEq (bt2_cEq_refl (cNeg H)) hNegAA)
  have hL2 : cEq (cAdd A (cNeg (cAdd H (cAdd A A))))
      (cAdd A (cAdd (cNeg H) (cAdd (cNeg A) (cNeg A)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) hNegFull
  -- Now reduce A + (-H + (-A + -A)) to -H + -A.
  let R : Cut := cAdd (cNeg A) (cNeg A)
  have hRcut : IsCut R :=
    T_BT_2_2_cAdd_isCut (cNeg A) (cNeg A)
      (T_BT_2_2_cNeg_isCut A hA.1) (T_BT_2_2_cNeg_isCut A hA.1)
  have hRcut2 : IsCut (cAdd (cNeg H) R) :=
    T_BT_2_2_cAdd_isCut (cNeg H) R
      (T_BT_2_2_cNeg_isCut H hH.1) hRcut
  have hInnerAssoc : cEq (cAdd (cNeg H) (cAdd (cNeg A) (cNeg A)))
      (cAdd (cAdd (cNeg H) (cNeg A)) (cNeg A)) := by
    exact bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc (cNeg H) (cNeg A) (cNeg A))
  have hSwap : cEq (cAdd (cNeg H) (cNeg A)) (cAdd (cNeg A) (cNeg H)) :=
    T_BT_2_2_cAdd_comm (cNeg H) (cNeg A)
  -- Direct chain for A + (-H + (-A + -A)) = (-H + -A).
  have hStep1 : cEq (cAdd A (cAdd (cNeg H) (cAdd (cNeg A) (cNeg A))))
      (cAdd A (cAdd (cAdd (cNeg H) (cNeg A)) (cNeg A))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A) hInnerAssoc
  have hStep2 : cEq (cAdd A (cAdd (cAdd (cNeg H) (cNeg A)) (cNeg A)))
      (cAdd A (cAdd (cAdd (cNeg A) (cNeg H)) (cNeg A))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A)
      (bt2_cAdd_congr_cEq hSwap (bt2_cEq_refl (cNeg A)))
  have hStep3 : cEq (cAdd A (cAdd (cAdd (cNeg A) (cNeg H)) (cNeg A)))
      (cAdd A (cAdd (cNeg A) (cAdd (cNeg H) (cNeg A)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl A)
      (T_BT_2_2_cAdd_assoc (cNeg A) (cNeg H) (cNeg A))
  have hStep4 : cEq (cAdd A (cAdd (cNeg A) (cAdd (cNeg H) (cNeg A))))
      (cAdd (cAdd A (cNeg A)) (cAdd (cNeg H) (cNeg A))) :=
    bt2n_cEq_symm _ _ (T_BT_2_2_cAdd_assoc A (cNeg A) (cAdd (cNeg H) (cNeg A)))
  have hStep5 : cEq (cAdd (cAdd A (cNeg A)) (cAdd (cNeg H) (cNeg A)))
      (cAdd zero (cAdd (cNeg H) (cNeg A))) :=
    bt2_cAdd_congr_cEq (T_BT_2_2_cAdd_neg A hA) (bt2_cEq_refl _)
  have hRcut3 : IsCut (cAdd (cNeg H) (cNeg A)) :=
    T_BT_2_2_cAdd_isCut (cNeg H) (cNeg A)
      (T_BT_2_2_cNeg_isCut H hH.1) (T_BT_2_2_cNeg_isCut A hA.1)
  have hStep6 : cEq (cAdd zero (cAdd (cNeg H) (cNeg A))) (cAdd (cNeg H) (cNeg A)) :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm zero _)
      (T_BT_2_2_cAdd_zero _ hRcut3)
  have hStep7 : cEq (cAdd (cNeg H) (cNeg A)) (cNeg (cAdd H A)) :=
    bt2n_cEq_symm _ _ (bt2n_cNeg_cAdd H A hH)
  have hRed : cEq (cAdd A (cAdd (cNeg H) (cAdd (cNeg A) (cNeg A))))
      (cNeg (cAdd H A)) :=
    bt2_cEq_trans _ _ _ hStep1 (bt2_cEq_trans _ _ _ hStep2
      (bt2_cEq_trans _ _ _ hStep3 (bt2_cEq_trans _ _ _ hStep4
        (bt2_cEq_trans _ _ _ hStep5 (bt2_cEq_trans _ _ _ hStep6 hStep7)))))
  exact bt2_cEq_trans _ _ _ hL1 (bt2_cEq_trans _ _ _ hL2 hRed)


theorem s_familyRead0_eq (delta : RatV3) :
    cEq (familyRead 0 delta) (theta0Cut delta) := by
  have hR0 : cEq (familyRead 0 delta)
      (cSub (cAdd (ofRat delta) (cMul (ofRat qTwoThirds) piCut))
        (cAdd piHalfCutLP (ofRat (qAdd delta delta)))) := by
    unfold familyRead familyReadPerm familyReadRaw phiCut BO0.perm3
    intro q
    rfl
  have hA : IsReal (ofRat delta) := QB1.qb1_ofRat_isReal delta
  have hC : IsReal piHalfCutLP := lp2_piHalf_isReal
  have hE : IsReal piSixthCut := lp2_piSixth_isReal
  have hAdd : cEq
      (cAdd (cMul (ofRat qHalf) piCut) (cMul (ofRat QB1.qSixth) piCut))
      (cMul (ofRat qTwoThirds) piCut) :=
    lp2_pi_add_eq qHalf QB1.qSixth qTwoThirds (by decide) (by decide) (by decide)
  have hB : cEq (cMul (ofRat qTwoThirds) piCut)
      (cAdd piHalfCutLP piSixthCut) := bt2n_cEq_symm _ _ hAdd
  have hD : cEq (ofRat (qAdd delta delta))
      (cAdd (ofRat delta) (ofRat delta)) := T_BT_2_2_ofRat_add delta delta
  have hCancel := s_familyCancelB (ofRat delta) piHalfCutLP piSixthCut
    (cMul (ofRat qTwoThirds) piCut) (ofRat (qAdd delta delta)) hA hC hE hB hD
  have hTheta : cEq (cSub piSixthCut (ofRat delta)) (theta0Cut delta) := by
    unfold theta0Cut
    exact bt2_cEq_refl _
  exact bt2_cEq_trans _ _ _ hR0 (bt2_cEq_trans _ _ _ hCancel hTheta)

theorem s_familyRead1_eq (delta : RatV3) :
    cEq (familyRead 1 delta) (theta1Cut delta) := by
  have hR1 : cEq (familyRead 1 delta)
      (cSub (cAdd (ofRat delta) (cMul (ofRat qFourThirdsLP) piCut))
        (cAdd piHalfCutLP (ofRat (qAdd delta delta)))) := by
    unfold familyRead familyReadPerm familyReadRaw phiCut BO0.perm3
    intro q
    rfl
  have hA : IsReal (ofRat delta) := QB1.qb1_ofRat_isReal delta
  have hC : IsReal piHalfCutLP := lp2_piHalf_isReal
  have hE : IsReal fivePiSixthCut := lp2_fivePiSixth_isReal
  have hAdd : cEq (cAdd fivePiSixthCut piHalfCutLP)
      (cMul (ofRat qFourThirdsLP) piCut) :=
    lp2_pi_add_eq qFiveSixths qHalf qFourThirdsLP (by decide) (by decide) (by decide)
  have hComm : cEq (cAdd piHalfCutLP fivePiSixthCut)
      (cAdd fivePiSixthCut piHalfCutLP) :=
    T_BT_2_2_cAdd_comm piHalfCutLP fivePiSixthCut
  have hB : cEq (cMul (ofRat qFourThirdsLP) piCut)
      (cAdd piHalfCutLP fivePiSixthCut) :=
    bt2_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hAdd) (bt2n_cEq_symm _ _ hComm)
  have hD : cEq (ofRat (qAdd delta delta))
      (cAdd (ofRat delta) (ofRat delta)) := T_BT_2_2_ofRat_add delta delta
  have hCancel := s_familyCancelB (ofRat delta) piHalfCutLP fivePiSixthCut
    (cMul (ofRat qFourThirdsLP) piCut) (ofRat (qAdd delta delta)) hA hC hE hB hD
  have hTheta : cEq (cSub fivePiSixthCut (ofRat delta)) (theta1Cut delta) := by
    unfold theta1Cut
    exact bt2_cEq_refl _
  exact bt2_cEq_trans _ _ _ hR1 (bt2_cEq_trans _ _ _ hCancel hTheta)

theorem s_familyRead2_eq (delta : RatV3) :
    cEq (familyRead 2 delta) (cNeg (cAdd piHalfCutLP (ofRat delta))) := by
  have hR2 : cEq (familyRead 2 delta)
      (cSub (ofRat delta) (cAdd piHalfCutLP (ofRat (qAdd delta delta)))) := by
    unfold familyRead familyReadPerm familyReadRaw phiCut BO0.perm3
    intro q
    rfl
  have hA : IsReal (ofRat delta) := QB1.qb1_ofRat_isReal delta
  have hC : IsReal piHalfCutLP := lp2_piHalf_isReal
  have hD : cEq (ofRat (qAdd delta delta))
      (cAdd (ofRat delta) (ofRat delta)) := T_BT_2_2_ofRat_add delta delta
  have hCancel := s_familyCancelTau (ofRat delta) piHalfCutLP
    (ofRat (qAdd delta delta)) hA hC hD
  exact bt2_cEq_trans _ _ _ hR2 hCancel

theorem T_LP_2_4_orientation : T_LP_2_4_orientation_stmt := by
  unfold T_LP_2_4_orientation_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · exact (T_LP_2_1_c3_commutant).2.1
  · unfold causalOrder causalWord phaseSteps; decide
  · unfold causalOrder nontrivialFamilyTransfer causalWord phaseSteps; decide
  · decide
  · decide
  · decide
  · decide
  · unfold causalOrder causalWord phaseSteps; decide
  · decide
  · unfold causalOrder causalWord phaseSteps; decide
  · exact s_familyRead0_eq QB2.deltaL
  · exact s_familyRead1_eq QB2.deltaL
  · exact s_familyRead2_eq QB2.deltaL


end LP2
end Qubiticks
