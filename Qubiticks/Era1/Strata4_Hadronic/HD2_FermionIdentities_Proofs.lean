import Qubiticks.Era1.Strata4_Hadronic.HD2_FermionIdentities_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Pi_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_LipUncond_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_UnitCircleUncond_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_CutIsCut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs
import Qubiticks.Era1.Strata3_Leptonic.LP2_Alg_Proofs
import Qubiticks.Era1.Strata3_Leptonic.LP2_Cut_Proofs
import Qubiticks.Era1.Strata4_Hadronic.HD0_Quark_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs
import Qubiticks.Core.RingKit

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace HD2

open Qubiticks LP2
open Qubiticks.QB1
open Qubiticks.QB0
open Qubiticks.RingKit

/-! ## Small rational and cut helpers -/

def hd2_qMin (a b : RatV3) : RatV3 := if qLeB a b then a else b

theorem hd2_qLe_of_qLeB {a b : RatV3} (h : qLeB a b = true) : qLe a b :=
  (qLeB_iff a b).mp h

theorem hd2_not_qLe_of_qLeB {a b : RatV3} (h : qLeB a b = false) : ¬ qLe a b := by
  intro hq
  have htrue : qLeB a b = true := (qLeB_iff a b).mpr hq
  rw [h] at htrue
  exact Bool.false_ne_true htrue

theorem hd2_qLt_of_qLtB {a b : RatV3} (h : qLtB a b = true) : qLt a b :=
  (qLtB_iff a b).mp h

theorem hd2_not_qLt_of_qLtB {a b : RatV3} (h : qLtB a b = false) : ¬ qLt a b := by
  intro hq
  have htrue : qLtB a b = true := (qLtB_iff a b).mpr hq
  rw [h] at htrue
  exact Bool.false_ne_true htrue

theorem hd2_qMin_pos {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b) :
    qLt qZero (hd2_qMin a b) := by
  unfold hd2_qMin
  cases h : qLeB a b
  · exact hb
  · exact ha

theorem hd2_qMin_le_left (a b : RatV3) : qLe (hd2_qMin a b) a := by
  unfold hd2_qMin
  cases h : qLeB a b
  · have hnot : ¬ qLe a b := hd2_not_qLe_of_qLeB h
    exact qLe_of_qLt b a (btsq_qLt_of_not_qLe hnot)
  · exact qLe_refl a

theorem hd2_qMin_le_right (a b : RatV3) : qLe (hd2_qMin a b) b := by
  unfold hd2_qMin
  cases h : qLeB a b
  · exact qLe_refl b
  · exact hd2_qLe_of_qLeB h

theorem hd2_qMul_lt_self {a b : RatV3} (ha1 : qLt a qOne) (hb : qLt qZero b) :
    qLt (qMul a b) b := by
  have h1 := qb1_qMul_lt_mul_right a qOne b ha1 hb
  have h2 : qEq (qMul qOne b) b := qEq_trans (qMul_comm qOne b) (qMul_one b)
  exact (qLt_congr (qEq_refl (qMul a b)) h2).mp h1

theorem hd2_qEq_mul_assoc_symm (a b c : RatV3) :
    qEq (qMul a (qMul b c)) (qMul (qMul a b) c) := qEq_symm (qMul_assoc a b c)

theorem hd2_cAdd_isReal (A B : Cut) (hA : IsReal A) (hB : IsReal B) :
    IsReal (cAdd A B) :=
  ⟨T_BT_2_2_cAdd_isCut A B hA.1 hB.1, HD0.hd0_cAdd_located A B hA hB⟩

theorem hd2_cNeg_isReal (A : Cut) (hA : IsReal A) : IsReal (cNeg A) :=
  ⟨T_BT_2_2_cNeg_isCut A hA.1, HD0.hd0_cNeg_located A hA⟩

theorem hd2_cSub_isReal (A B : Cut) (hA : IsReal A) (hB : IsReal B) :
    IsReal (cSub A B) := hd2_cAdd_isReal A (cNeg B) hA (hd2_cNeg_isReal B hB)

theorem hd2_pos_mem {X : Cut} (hX : IsCut X) (hpos : cLt zero X) :
    ∃ x : RatV3, X.L x ∧ qLt qZero x := by
  obtain ⟨z, hzX, hnz⟩ := hpos
  cases hzb : qLtB qZero z
  · have hnot : ¬ qLt qZero z := hd2_not_qLt_of_qLtB hzb
    have hzeq : qEq z qZero := bt2_qLt_trichotomy hnz hnot
    have hz0 : X.L qZero := (hX.1 z qZero hzeq).mp hzX
    obtain ⟨x, hxX, hq0x⟩ := hX.2.2.2.2 qZero hz0
    exact ⟨x, hxX, hq0x⟩
  · have hzpos : qLt qZero z := hd2_qLt_of_qLtB hzb
    exact ⟨z, hzX, hzpos⟩

theorem hd2_upper_of_not_mem {X : Cut} (hX : IsCut X) {q : RatV3} (hq : ¬ X.L q) :
    upper X q := by
  intro s hs
  rcases bt2n_qLt_trichotomy s q with hlt | heq | hgt
  · exact hlt
  · exact absurd ((hX.1 s q heq).mp hs) hq
  · exact absurd (hX.2.2.2.1 s q hs hgt) hq

theorem hd2_mem_lt_of_not_mem {X : Cut} (hX : IsCut X) {a r : RatV3}
    (ha : X.L a) (hnr : ¬ X.L r) : qLt a r :=
  hd2_upper_of_not_mem hX hnr a ha

theorem hd2_cLe_of_cLt {A B : Cut} (hA : IsCut A) (hB : IsCut B) (h : cLt A B) :
    cLe A B := by
  obtain ⟨w, hwB, hnwA⟩ := h
  intro q hq
  have hqw : qLt q w := hd2_mem_lt_of_not_mem hA hq hnwA
  exact hB.2.2.2.1 w q hwB hqw

theorem hd2_zero_mem_of_pos {A : Cut} (hA : IsReal A) (hpos : cLt zero A) : A.L qZero := by
  obtain ⟨z, hzA, hnz⟩ := hpos
  cases hzb : qLtB qZero z
  · have hnot : ¬ qLt qZero z := hd2_not_qLt_of_qLtB hzb
    have hzeq : qEq z qZero := bt2_qLt_trichotomy hnz hnot
    exact (hA.1.1 z qZero hzeq).mp hzA
  · have hzpos : qLt qZero z := hd2_qLt_of_qLtB hzb
    exact hA.1.2.2.2.1 z qZero hzA hzpos

/-! ## Cut accumulation and bracket lemmas for the Q1 strict decrease -/

theorem hd2_cAdd_le_left {A B C : Cut} (h : cLe A B) : cLe (cAdd A C) (cAdd B C) := by
  intro q hq
  rcases hq with ⟨x, y, hx, hy, hqxy⟩
  exact ⟨x, y, h x hx, hy, hqxy⟩

theorem hd2_mem_of_shift_le {A B : Cut} {d : RatV3}
    (h : cLe (cAdd A (ofRat d)) B) {u t : RatV3} (hu : A.L u)
    (ht : qLt t d) : B.L (qAdd u t) := by
  obtain ⟨y, hty, hyd⟩ := bt2_qLt_mid ht
  have hcomm : qLt (qAdd u t) (qAdd u y) := by
    have h1 := qAdd_qLt t y u hty
    have hc : qEq (qAdd t u) (qAdd u t) := qAdd_comm t u
    have hc2 : qEq (qAdd y u) (qAdd u y) := qAdd_comm y u
    exact (qLt_congr hc hc2).mp h1
  exact h (qAdd u t) ⟨u, y, hu, hyd, hcomm⟩

theorem hd2_cosRatCut_anti {p q : RatV3} (hp0 : qLe qZero p)
    (hq2 : qLe q qTwo) (hpq : qLe p q) :
    cLe (cosRatCut q) (cosRatCut p) := by
  cases hltb : qLtB p q
  · have hlt : ¬ qLt p q := hd2_not_qLt_of_qLtB hltb
    have hqp : ¬ qLt q p := bt2m_not_qLt_of_qLe hpq
    have heq : qEq p q := bt2_qLt_trichotomy hlt hqp
    have hresp := btlr_cosRatCut_respects heq
    intro x hx
    exact (hresp x).mpr hx
  · have hlt : qLt p q := hd2_qLt_of_qLtB hltb
    obtain ⟨d, hd0, hincl⟩ := btl10_cos_strict p q hp0 hq2 hlt
    have hhalfpos : qLt qZero (qMul qHalf d) := btl2_half_pos hd0
    have hhalflt : qLt (qMul qHalf d) d := lp2_qMul_lt_one_mul lp2_qHalf_lt_one hd0
    have hshift : cLe (cosRatCut q) (cAdd (cosRatCut q) (ofRat d)) := by
      intro x hx
      exact ⟨x, qMul qHalf d, hx, hhalflt, lp2_qLt_add_right_pos hhalfpos⟩
    exact T_BT_2_2_cLe_trans _ _ _ hshift hincl

theorem hd2_bracket_A_zero (A : Cut) (hA : IsReal A) (h0A : A.L qZero)
    (e : RatV3) (he : qLt qZero e) :
    ∃ x r : RatV3, A.L x ∧ upper A r ∧ qLt (qSub r x) e ∧ qLe qZero x := by
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close A hA e he
  cases hxb : qLeB qZero x
  · have hxnn : ¬ qLe qZero x := hd2_not_qLe_of_qLeB hxb
    have hxneg : qLt x qZero := btsq_qLt_of_not_qLe hxnn
    refine ⟨qZero, r, h0A, hr, ?_, bt3a_qLe_refl qZero⟩
    have hsub : qLt (qSub r qZero) (qSub r x) :=
      bt2n_qSub_lt_sub_left r x qZero hxneg
    exact bt2_qLt_trans hsub hgap
  · have hxnn : qLe qZero x := hd2_qLe_of_qLeB hxb
    exact ⟨x, r, hx, hr, hgap, hxnn⟩

theorem hd2_bracket_B (B : Cut) (hB : IsReal B) (y0 : RatV3) (hy0 : B.L y0)
    (e : RatV3) (he : qLt qZero e) :
    ∃ x r : RatV3, B.L x ∧ upper B r ∧ qLt (qSub r x) e ∧ qLe y0 x := by
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close B hB e he
  cases hb : qLtB x y0
  · have hnot : ¬ qLt x y0 := hd2_not_qLt_of_qLtB hb
    exact ⟨x, r, hx, hr, hgap, bt2_qLe_of_not_lt hnot⟩
  · have h : qLt x y0 := hd2_qLt_of_qLtB hb
    refine ⟨y0, r, hy0, hr, ?_, bt3a_qLe_refl y0⟩
    have hsub : qLt (qSub r y0) (qSub r x) := bt2n_qSub_lt_sub_left r x y0 h
    exact bt2_qLt_trans hsub hgap

theorem hd2_cosRatCut_tail_upper (theta : RatV3)
    (h16 : qLe (qMul theta theta) (qOfInt (16 : Int)))
    (e : RatV3) (he : qLt qZero e) :
    ∃ u R : RatV3, (cosRatCut theta).L u ∧ upper (cosRatCut theta) R ∧
      qLe (qSub R u) (qAdd e e) := by
  obtain ⟨N, hN⟩ := btsr_cos_arch theta h16 e he
  let T : RatV3 := cosSum (2 * N + 1) theta
  have hu_lt_T : qLt (qSub T e) T := bt2_qSub_lt_self he
  have hu_mem : (cosRatCut theta).L (qSub T e) :=
    btsr_cos_low N theta (qSub T e) hu_lt_T
  have hup : upper (cosRatCut theta) (qAdd T e) := by
    intro s hs
    rcases hs with ⟨c, ⟨⟨n, hc⟩, hsc⟩⟩
    subst hc
    have hse : qLt s (cosSum (2 * n + 1) theta) := hsc
    by_cases hle : n ≤ N
    · obtain ⟨k, hk⟩ := Nat.le.dest hle
      have hmono : qLe (cosSum (2 * n + 1) theta) (cosSum (2 * N + 1) theta) := by
        have h := btsr_cosSum_odd_up_mono n k theta h16
        rw [show n + k = N by omega] at h
        exact h
      have h1 : qLt s T := bt2_qLt_of_lt_le hse hmono
      have h2 : qLt T (qAdd T e) := lp2_qLt_add_right_pos he
      exact bt2_qLt_of_lt_le h1 (qLe_of_qLt T (qAdd T e) h2)
    · have hle' : N ≤ n := Nat.le_of_lt (Nat.lt_of_not_le hle)
      obtain ⟨k, hk⟩ := Nat.le.dest hle'
      have htail := btsr_cos_tail N k theta h16
      have hrew : 2 * (N + k) + 1 = 2 * n + 1 := by omega
      rw [hrew] at htail
      have h1 : qLt s (qAdd T (btsr_Tc N theta)) := bt2_qLt_of_lt_le hse htail
      have h2 : qLt (qAdd T (btsr_Tc N theta)) (qAdd T e) :=
        bt2_qLt_add_left (c := T) hN
      exact bt2_qLt_trans h1 h2
  have hRu : qEq (qSub (qAdd T e) (qSub T e)) (qAdd e e) := by
    exact qRing_eq (fun k => if k = 0 then T else e)
      (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1))
        (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
      (RExpr.add (RExpr.var 1) (RExpr.var 1)) (by decide)
  refine ⟨qSub T e, qAdd T e, hu_mem, hup, ?_⟩
  exact bt2m_qLe_of_qEq hRu

/-! ## A. Strict decrease of the cut cosine -/

theorem hd2_cosCut_strict {A B : Cut} (hA : IsReal A) (hB : IsReal B)
    (hA0 : cLt zero A) (hAB : cLt A B) (hB2 : cLe B (ofRat qTwo)) :
    cLt (cosCut B) (cosCut A) := by
  have hABle : cLe A B := hd2_cLe_of_cLt hA.1 hB.1 hAB
  obtain ⟨r0, hr0B, hnr0A⟩ := hAB
  have h0A : A.L qZero := hd2_zero_mem_of_pos hA hA0
  obtain ⟨z0, hz0A, hnz0⟩ := hA0
  have hz0nonneg : qLe qZero z0 := bt2_qLe_of_not_lt hnz0
  have hz0_lt_r0 : qLt z0 r0 := by
    rcases bt2n_qLt_trichotomy z0 r0 with hlt | heq | hgt
    · exact hlt
    · exact absurd ((hA.1.1 z0 r0 heq).mp hz0A) hnr0A
    · exact absurd (hA.1.2.2.2.1 z0 r0 hz0A hgt) hnr0A
  have hr0pos : qLt qZero r0 := qLt_of_qLe_of_qLt qZero z0 r0 hz0nonneg hz0_lt_r0
  obtain ⟨y0, hy0B, hr0y0⟩ := hB.1.2.2.2.2 r0 hr0B
  have hy0lt2 : qLt y0 qTwo := hB2 y0 hy0B
  obtain ⟨d0, hd0pos, hshift0⟩ :=
    btl10_cos_strict r0 y0 (qLe_of_qLt qZero r0 hr0pos)
      (bt2m_qLe_of_lt hy0lt2) hr0y0
  have hy0pos : qLt qZero y0 := qLt_trans qZero r0 y0 hr0pos hr0y0
  have hy0le2 : qLe y0 qTwo := bt2m_qLe_of_lt hy0lt2
  let epsT : RatV3 := qMul qSixteenth d0
  have hepsTpos : qLt qZero epsT := qb1_qMul_pos (by decide : qLt qZero qSixteenth) hd0pos
  let g : RatV3 := hd2_qMin epsT qOne
  have hgpos : qLt qZero g := hd2_qMin_pos hepsTpos (by decide : qLt qZero qOne)
  have hgle : qLe g epsT := hd2_qMin_le_left epsT qOne
  have hgle1 : qLe g qOne := hd2_qMin_le_right epsT qOne
  obtain ⟨xA, rA, hxA, hrA, hgapA, hxAnn⟩ := hd2_bracket_A_zero A hA h0A g hgpos
  obtain ⟨xB, rB, hxB, hrB, hgapB, hy0xB⟩ := hd2_bracket_B B hB y0 hy0B g hgpos
  have hxA_lt_r0 : qLt xA r0 := hd2_mem_lt_of_not_mem hA.1 hxA hnr0A
  have hxB_lt2 : qLt xB qTwo := hB2 xB hxB
  have hxB_le2 : qLe xB qTwo := bt2m_qLe_of_lt hxB_lt2
  have hxAle_r0 : qLe xA r0 := qLe_of_qLt xA r0 hxA_lt_r0
  have hr0_le2 : qLe r0 qTwo :=
    bt2_qLe_trans (qLe_of_qLt r0 y0 hr0y0) hy0le2
  have hxy0 : cLe (cosRatCut xB) (cosRatCut y0) :=
    hd2_cosRatCut_anti (qLe_of_qLt qZero y0 hy0pos) hxB_le2 hy0xB
  have hr0xA : cLe (cosRatCut r0) (cosRatCut xA) :=
    hd2_cosRatCut_anti hxAnn hr0_le2 hxAle_r0
  have hshiftXB : cLe (cAdd (cosRatCut xB) (ofRat d0)) (cosRatCut xA) := by
    intro q hq
    rcases hq with ⟨u, v, hu, hv, hquv⟩
    have hu' : (cosRatCut y0).L u := hxy0 u hu
    exact hr0xA q (hshift0 q ⟨u, v, hu', hv, hquv⟩)
  have hxg4 : qLe (qOfInt (-4 : Int)) xA :=
    bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) hxAnn
  have hxBnn : qLe qZero xB :=
    bt2_qLe_trans (qLe_of_qLt qZero y0 hy0pos) hy0xB
  have hxg4B : qLe (qOfInt (-4 : Int)) xB :=
    bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero) hxBnn
  have hg2 : qLt g qTwo := qLt_of_qLe_of_qLt g qOne qTwo hgle1 (by decide)
  have hxA2 : qLt xA qTwo := hB2 xA (hABle xA hxA)
  have hrA_lt4 : qLt rA (qOfInt (4 : Int)) := by
    have h1 : qLt rA (qAdd xA g) := btl2_qLt_of_sub_lt hgapA
    have hadd : qLt (qAdd xA g) (qAdd qTwo qTwo) := bt2_qAdd_lt_add hxA2 hg2
    have h3 : qEq (qAdd qTwo qTwo) (qOfInt (4 : Int)) := by decide
    exact bt2_qLt_trans h1 ((qLt_congr (qEq_refl (qAdd xA g)) h3).mp hadd)
  have hrB_lt4 : qLt rB (qOfInt (4 : Int)) := by
    have h1 : qLt rB (qAdd xB g) := btl2_qLt_of_sub_lt hgapB
    have hadd : qLt (qAdd xB g) (qAdd qTwo qTwo) := bt2_qAdd_lt_add hxB_lt2 hg2
    have h3 : qEq (qAdd qTwo qTwo) (qOfInt (4 : Int)) := by decide
    exact bt2_qLt_trans h1 ((qLt_congr (qEq_refl (qAdd xB g)) h3).mp hadd)
  have hrAw4 : qLe rA (qOfInt (4 : Int)) := qLe_of_qLt rA (qOfInt (4 : Int)) hrA_lt4
  have hrBw4 : qLe rB (qOfInt (4 : Int)) := qLe_of_qLt rB (qOfInt (4 : Int)) hrB_lt4
  have hxb4 : qLe xB (qOfInt (4 : Int)) :=
    bt2_qLe_trans hxB_le2 (by decide : qLe qTwo (qOfInt (4 : Int)))
  have h16B : qLe (qMul xB xB) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen xB hxg4B hxb4
  obtain ⟨u, R, hu, hupR, hRu_le⟩ := hd2_cosRatCut_tail_upper xB h16B epsT hepsTpos
  let t3 : RatV3 := ⟨3, 4, by decide⟩
  let t3d0 : RatV3 := qMul t3 d0
  have ht3_1 : qLt t3 qOne := by decide
  have ht3d0_lt : qLt t3d0 d0 := hd2_qMul_lt_self ht3_1 hd0pos
  have hmem_v : (cosRatCut xA).L (qAdd u t3d0) :=
    hd2_mem_of_shift_le hshiftXB hu ht3d0_lt
  rcases hmem_v with ⟨c, ⟨⟨n, hc⟩, hmem_n⟩⟩
  subst hc
  let w : RatV3 := cosSum (2 * n + 1) xA
  have hvw : qLt (qAdd u t3d0) w := hmem_n
  have hgapBltT : qLt (qSub rB xB) epsT :=
    bt2_qLt_of_lt_le hgapB hgle
  have hR_le : qLe R (qAdd u (qAdd epsT epsT)) := bt2m_qLe_of_sub hRu_le
  have hUB_lt : qLt (qAdd R (qSub rB xB)) (qAdd u (qAdd epsT (qAdd epsT epsT))) := by
    have h1 : qLe (qAdd R (qSub rB xB)) (qAdd (qAdd u (qAdd epsT epsT)) (qSub rB xB)) :=
      bt2m_qLe_add_right (a := R) (b := qAdd u (qAdd epsT epsT)) (c := qSub rB xB) hR_le
    have h2 : qLt (qAdd (qAdd u (qAdd epsT epsT)) (qSub rB xB))
        (qAdd (qAdd u (qAdd epsT epsT)) epsT) :=
      bt2_qLt_add_left (c := qAdd u (qAdd epsT epsT)) hgapBltT
    have h3 : qLt (qAdd R (qSub rB xB)) (qAdd (qAdd u (qAdd epsT epsT)) epsT) :=
      bt2m_qLt_of_le_lt h1 h2
    have hre : qEq (qAdd (qAdd u (qAdd epsT epsT)) epsT)
        (qAdd u (qAdd epsT (qAdd epsT epsT))) := by
      exact qRing_eq (fun k => if k = 0 then u else epsT)
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 1))) (RExpr.var 1))
        (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.add (RExpr.var 1) (RExpr.var 1)))) (by decide)
    exact (qLt_congr (qEq_refl (qAdd R (qSub rB xB))) hre).mp h3
  have h4eps_eq : qEq (qAdd (qAdd epsT (qAdd epsT epsT)) epsT) (qMul qQuarter d0) := by
    have h1 : qEq (qAdd (qAdd epsT (qAdd epsT epsT)) epsT) (qMul (qOfInt (4 : Int)) epsT) := by
      exact qRing_eq (fun _ => epsT)
        (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 0) (RExpr.var 0))) (RExpr.var 0))
        (RExpr.mul (RExpr.const 4) (RExpr.var 0)) (by decide)
    have h2 : qEq (qMul (qOfInt (4 : Int)) epsT) (qMul qQuarter d0) := by
      show qEq (qMul (qOfInt (4 : Int)) (qMul qSixteenth d0)) (qMul qQuarter d0)
      have hassoc := hd2_qEq_mul_assoc_symm (qOfInt (4 : Int)) qSixteenth d0
      have hcoef : qEq (qMul (qOfInt (4 : Int)) qSixteenth) qQuarter := by decide
      exact qEq_trans hassoc (qEq_congr_mul hcoef (qEq_refl d0))
    exact qEq_trans h1 h2
  have hthree_lt : qLt (qAdd (qAdd epsT (qAdd epsT epsT)) g) t3d0 := by
    have hle1 : qLe (qAdd (qAdd epsT (qAdd epsT epsT)) g)
        (qAdd (qAdd epsT (qAdd epsT epsT)) epsT) :=
      bt2m_qLe_add_left (a := g) (b := epsT) (c := qAdd epsT (qAdd epsT epsT)) hgle
    have h2 : qLt (qAdd (qAdd epsT (qAdd epsT epsT)) epsT) t3d0 := by
      have h4 : qLt (qMul qQuarter d0) t3d0 :=
        qb1_qMul_lt_mul_right qQuarter t3 d0 (by decide : qLt qQuarter t3) hd0pos
      exact (qLt_congr h4eps_eq (qEq_refl t3d0)).mpr h4
    exact bt2m_qLt_of_le_lt hle1 h2
  have hUB_lt_vsub : qLt (qAdd R (qSub rB xB)) (qSub (qAdd u t3d0) g) := by
    have h2 : qLt (qAdd (qAdd R (qSub rB xB)) g)
        (qAdd (qAdd u (qAdd epsT (qAdd epsT epsT))) g) :=
      bt2_qLt_add_right (c := g) hUB_lt
    have hre : qEq (qAdd (qAdd u (qAdd epsT (qAdd epsT epsT))) g)
        (qAdd u (qAdd (qAdd epsT (qAdd epsT epsT)) g)) := qAdd_assoc u (qAdd epsT (qAdd epsT epsT)) g
    have h3 : qLt (qAdd (qAdd R (qSub rB xB)) g)
        (qAdd u (qAdd (qAdd epsT (qAdd epsT epsT)) g)) :=
      (qLt_congr (qEq_refl (qAdd (qAdd R (qSub rB xB)) g)) hre).mp h2
    have h4 : qLt (qAdd u (qAdd (qAdd epsT (qAdd epsT epsT)) g)) (qAdd u t3d0) :=
      bt2_qLt_add_left (c := u) hthree_lt
    have h5 : qLt (qAdd (qAdd R (qSub rB xB)) g) (qAdd u t3d0) :=
      bt2_qLt_trans h3 h4
    exact (bt2_qLt_sub_right_iff (a := qAdd R (qSub rB xB)) (b := qAdd u t3d0) (c := g)).mpr h5
  have hLA_gt : qLt (qSub (qAdd u t3d0) g) (qSub w (qSub rA xA)) := by
    have hneg : qLt (qNeg g) (qNeg (qSub rA xA)) := bt2_qNeg_lt_neg hgapA
    exact bt2_qAdd_lt_add hvw hneg
  have hUB_lt_LA : qLt (qAdd R (qSub rB xB)) (qSub w (qSub rA xA)) :=
    bt2_qLt_trans hUB_lt_vsub hLA_gt
  refine ⟨qAdd R (qSub rB xB), ?_, ?_⟩
  · have hle := btl_cosCut_ge A xA rA hxA hrA hxg4 hrAw4 n
    exact hle (qAdd R (qSub rB xB)) hUB_lt_LA
  · intro hmem
    have hle := btl2_cosCut_le_of_upper B xB rB R hxB hrB hxg4B hrBw4
      (qLe_of_qLt xB rB (hrB xB hxB)) btl8_lip_cos hupR
    have hmem2 := hle (qAdd R (qSub rB xB)) hmem
    exact qLt_irrefl (qAdd R (qSub rB xB)) hmem2

theorem HD2_cosCut_strict : HD2_cosCut_strict_stmt := by
  intro A B hA hB h0 hAB h2
  exact hd2_cosCut_strict hA hB h0 hAB h2

/-! ## Pi ordering helpers -/

theorem hd2_piThird_pos : cLt zero piThirdCut := lp2_scaled_pi_pos qThird (by decide)

theorem hd2_piThird_isReal : IsReal piThirdCut :=
  lp2_cMul_rat_isReal qThird (by decide) piCut lp2_pi_isReal lp2_pi_pos

theorem hd2_piThird_eq_add : cEq (cAdd piSixthCut piSixthCut) piThirdCut :=
  lp2_pi_add_eq QB1.qSixth QB1.qSixth qThird (by decide) (by decide) (by decide)

theorem hd2_piQuarter_eq_add : cEq (cAdd piQuarterCut piTwelfthCut) piThirdCut :=
  lp2_pi_add_eq qQuarter QB2.qTwelfth qThird (by decide) (by decide) (by decide)

theorem hd2_piThird_add_piSixth : cEq (cAdd piThirdCut piSixthCut) piHalfCutLP :=
  lp2_pi_add_eq qThird QB1.qSixth qHalf (by decide) (by decide) (by decide)

theorem hd2_piHalfLeTwo : cLe piHalfCut (ofRat qTwo) := by
  intro q hq
  have hq' : qLe q qZero ∨ (qLt q qTwo ∧
      ∀ r : RatV3, qLt qZero r → qLe r q → cutPos (cosRatCut r)) := hq
  rcases hq' with hle | ⟨h2, _⟩
  · exact qLt_of_qLe_of_qLt q qZero qTwo hle (by decide : qLt qZero qTwo)
  · exact h2

theorem hd2_piHalfPos : cLt zero piHalfCut := by
  refine ⟨btl12Y, btl12Y_mem, ?_⟩
  intro h
  exact bt2n_qLt_asymm qZero btl12Y btl12Y_pos h

theorem hd2_piHalfLP_eq : cEq piHalfCutLP piHalfCut := by
  have hhalfR : IsReal piHalfCut := btl12_piHalf_isReal
  have hself : cEq (cAdd piHalfCut piHalfCut) (cMul (ofRat qTwo) piHalfCut) :=
    qb1_cAdd_self_eq_mul_two piHalfCut hhalfR.1 hd2_piHalfPos
  have hstep1 : cEq (cMul (ofRat qHalf) (cAdd piHalfCut piHalfCut))
      (cMul (ofRat qHalf) (cMul (ofRat qTwo) piHalfCut)) :=
    bt2n_cMul_congr (ofRat qHalf) (ofRat qHalf)
      (cAdd piHalfCut piHalfCut) (cMul (ofRat qTwo) piHalfCut)
      (bt2_cEq_refl (ofRat qHalf)) hself
  exact bt2_cEq_trans _ _ _ hstep1 (qb1_half_absorb piHalfCut hhalfR)

theorem hd2_piHalf_eq_third_add_sixth : cEq (cAdd piThirdCut piSixthCut) piHalfCut :=
  bt2_cEq_trans _ _ _ hd2_piThird_add_piSixth hd2_piHalfLP_eq

theorem hd2_piTwelfth_lt_piQuarter : cLt piTwelfthCut piQuarterCut :=
  qb1_cLt_trans lp2_piTwelfth_isReal.1 lp2_piSixth_isReal.1
    lp2_piTwelfth_lt_piSixth lp2_piSixth_lt_piQuarter

theorem hd2_piQuarter_lt_piHalf : cLt piQuarterCut piHalfCut :=
  qb1_cLt_congr_right hd2_piHalfLP_eq lp2_piQuarter_lt_piHalf

theorem hd2_piSixth_lt_piHalf : cLt piSixthCut piHalfCut :=
  qb1_cLt_trans lp2_piSixth_isReal.1 lp2_piQuarter_isReal.1
    lp2_piSixth_lt_piQuarter hd2_piQuarter_lt_piHalf

theorem hd2_piTwelfth_lt_piHalf : cLt piTwelfthCut piHalfCut :=
  qb1_cLt_trans lp2_piTwelfth_isReal.1 lp2_piQuarter_isReal.1
    hd2_piTwelfth_lt_piQuarter hd2_piQuarter_lt_piHalf

theorem hd2_piFiveTwelfths_lt_piHalf :
    cLt (cMul (ofRat (⟨5, 12, by decide⟩ : RatV3)) piCut) piHalfCut := by
  have hpi : IsReal piCut := lp2_pi_isReal
  have hU : cLt piCut (ofRat qb1_q315c) := T_BT_3_2_pi_isReal.2.2
  have hUbpos : qLt qZero qb1_q315c := by decide
  have hqpos : qLt qZero (⟨5, 12, by decide⟩ : RatV3) := by decide
  have hred := qb1_cMul_pos_eq (⟨5, 12, by decide⟩ : RatV3) hqpos piCut hpi.1 lp2_pi_pos
  have hup := qb1_cMulNonneg_upper (⟨5, 12, by decide⟩ : RatV3) qb1_q315c
    (⟨4, 3, by decide⟩ : RatV3) hqpos hUbpos piCut hpi.1 hU
    (by decide : qLt (qMul (⟨5, 12, by decide⟩ : RatV3) qb1_q315c) (⟨4, 3, by decide⟩ : RatV3))
  have hscaled : cLt (cMul (ofRat (⟨5, 12, by decide⟩ : RatV3)) piCut)
      (ofRat (⟨4, 3, by decide⟩ : RatV3)) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hred) hup
  have hq43 : cLt (ofRat (⟨4, 3, by decide⟩ : RatV3)) piHalfCut := by
    refine ⟨btl12Y, btl12Y_mem, ?_⟩
    exact (by decide : ¬ qLt btl12Y (⟨4, 3, by decide⟩ : RatV3))
  exact qb1_cLt_trans
    (T_BT_2_2_cMul_isCut (ofRat (⟨5, 12, by decide⟩ : RatV3)) piCut
      (T_BT_2_2_ofRat_isCut _) hpi.1)
    (T_BT_2_2_ofRat_isCut (⟨4, 3, by decide⟩ : RatV3)) hscaled hq43

theorem hd2_piThird_lt_piHalf : cLt piThirdCut piHalfCut := by
  have hpi : IsReal piCut := lp2_pi_isReal
  have hU : cLt piCut (ofRat qb1_q315c) := T_BT_3_2_pi_isReal.2.2
  have hUbpos : qLt qZero qb1_q315c := by decide
  have hqpos : qLt qZero qThird := by decide
  have hred := qb1_cMul_pos_eq qThird hqpos piCut hpi.1 lp2_pi_pos
  have hup := qb1_cMulNonneg_upper qThird qb1_q315c (⟨4, 3, by decide⟩ : RatV3) hqpos hUbpos
    piCut hpi.1 hU
    (by decide : qLt (qMul qThird qb1_q315c) (⟨4, 3, by decide⟩ : RatV3))
  have hscaled : cLt piThirdCut (ofRat (⟨4, 3, by decide⟩ : RatV3)) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hred) hup
  have hq43 : cLt (ofRat (⟨4, 3, by decide⟩ : RatV3)) piHalfCut := by
    refine ⟨btl12Y, btl12Y_mem, ?_⟩
    exact (by decide : ¬ qLt btl12Y (⟨4, 3, by decide⟩ : RatV3))
  exact qb1_cLt_trans
    (T_BT_2_2_cMul_isCut (ofRat qThird) piCut (T_BT_2_2_ofRat_isCut qThird) hpi.1)
    (T_BT_2_2_ofRat_isCut (⟨4, 3, by decide⟩ : RatV3)) hscaled hq43

theorem hd2_cLt_ofRat_two_of_lt_piHalf {T : Cut} (hT : IsReal T) (hT0 : cLt zero T)
    (hTpi : cLt T piHalfCut) : cLt T (ofRat qTwo) := by
  obtain ⟨q, hqpi, hnqT⟩ := hTpi
  have h0T : T.L qZero := hd2_zero_mem_of_pos hT hT0
  have hqpos : qLt qZero q := by
    rcases bt2n_qLt_trichotomy q qZero with hneg | heq | hpos
    · exact absurd (hT.1.2.2.2.1 qZero q h0T hneg) hnqT
    · exact absurd ((hT.1.1 q qZero heq).mpr h0T) hnqT
    · exact hpos
  have hqpi' : qLe q qZero ∨ (qLt q qTwo ∧
      ∀ r : RatV3, qLt qZero r → qLe r q → cutPos (cosRatCut r)) := hqpi
  rcases hqpi' with hle | ⟨h2, _⟩
  · exact absurd hqpos (bt2m_not_qLt_of_qLe hle)
  · exact ⟨q, h2, hnqT⟩

/-! ## Cut order and negation strictness -/

theorem hd2_cNeg_strict {X Y : Cut} (hX : IsCut X) (hY : IsCut Y) (h : cLt X Y) :
    cLt (cNeg Y) (cNeg X) := by
  obtain ⟨q, hqY, hnqX⟩ := h
  have hupX : upper X q := hd2_upper_of_not_mem hX hnqX
  obtain ⟨q', hq'Y, hqq'⟩ := hY.2.2.2.2 q hqY
  refine ⟨qNeg q', ?_, ?_⟩
  · exact ⟨q, hupX, bt2_qNeg_lt_neg hqq'⟩
  · rintro ⟨r, hr, hlt⟩
    have hrq' : qLt r q' := by
      have h1 := (bt2n_qNeg_lt_iff (qNeg q') r).mp hlt
      have hq : qEq (qNeg (qNeg q')) q' := bt2_qNeg_neg q'
      exact (qLt_congr (qEq_refl r) hq).mp h1
    exact bt2n_qLt_asymm r q' hrq' (hr q' hq'Y)

theorem hd2_cSub_one_pos_of_lt_one {C : Cut} (hC : IsCut C)
    (hlt : cLt C (ofRat qOne)) : cLt zero (cSub (ofRat qOne) C) := by
  have h1R : IsReal (ofRat qOne) := qb1_ofRat_isReal qOne
  have hneg : cLt (cNeg (ofRat qOne)) (cNeg C) := hd2_cNeg_strict hC h1R.1 hlt
  have hnegR : IsReal (cNeg (ofRat qOne)) := hd2_cNeg_isReal (ofRat qOne) h1R
  have hadd := lp2_cLt_cAdd_left hnegR.1 (T_BT_2_2_cNeg_isCut C hC) h1R hneg
  have hcancel : cEq (cAdd (ofRat qOne) (cNeg (ofRat qOne))) zero :=
    T_BT_2_2_cAdd_neg (ofRat qOne) h1R
  exact qb1_cLt_congr_left hcancel hadd

theorem hd2_cSub_one_lt_one_of_pos {C : Cut} (hC : IsCut C) (hpos : cLt zero C) :
    cLt (cSub (ofRat qOne) C) (ofRat qOne) := by
  have h0R : IsReal zero := qb1_ofRat_isReal qZero
  have h1R : IsReal (ofRat qOne) := qb1_ofRat_isReal qOne
  have hneg : cLt (cNeg C) (cNeg zero) := hd2_cNeg_strict h0R.1 hC hpos
  have hnegzero : cEq (cNeg zero) zero := by
    have h := bt2m_cNeg_ofRat qZero
    have hq : qEq (qNeg qZero) qZero := by decide
    exact bt2_cEq_trans _ _ _ h (bt2m_ofRat_congr hq)
  have hneg' : cLt (cNeg C) zero := qb1_cLt_congr_right hnegzero hneg
  have hadd := lp2_cLt_cAdd_left (T_BT_2_2_cNeg_isCut C hC)
    (T_BT_2_2_ofRat_isCut qZero) h1R hneg'
  exact qb1_cLt_congr_right (T_BT_2_2_cAdd_zero (ofRat qOne) h1R.1) hadd

/-! ## Strict scaling of positive cuts by positive rationals -/

theorem hd2_scale_between {r q q' : RatV3} (hr : qLt qZero r)
    (hq0 : qLt qZero q) (hq'0 : qLt qZero q') (hqq' : qLt q q') :
    ∃ a : RatV3, qLt qZero a ∧ qLt a r ∧ qLt (qMul r q) (qMul a q') := by
  have hq'ne : q'.num ≠ 0 := bt2m_qNe_of_pos hq'0
  let ratio : RatV3 := qMul q (qInv q' hq'ne)
  have hratio0 : qLt qZero ratio := qb1_qMul_pos hq0 (bt2m_qInv_pos hq'0 hq'ne)
  have hratio_lt1 : qLt ratio qOne := by
    have hiff := bt2m_qLt_div_left_iff (a := qOne) (b := q) (c := q') hq'0 hq'ne
    have hq1 : qLt q (qMul qOne q') := by
      have heq : qEq (qMul qOne q') q' := qEq_trans (qMul_comm qOne q') (qMul_one q')
      exact (qLt_congr (qEq_refl q) heq).mpr hqq'
    exact hiff.mpr hq1
  let rg : RatV3 := qMul r ratio
  have hrg_pos : qLt qZero rg := qb1_qMul_pos hr hratio0
  have hrg_lt_r : qLt rg r := by
    have h1 := bt2_qMul_lt_mul_right_pos hratio_lt1 hr
    have hr1 : qEq (qMul qOne r) r := qEq_trans (qMul_comm qOne r) (qMul_one r)
    have h2 : qLt (qMul ratio r) r := (qLt_congr (qEq_refl (qMul ratio r)) hr1).mp h1
    have hcomm : qEq (qMul r ratio) (qMul ratio r) := qMul_comm r ratio
    exact (qLt_congr hcomm (qEq_refl r)).mpr h2
  obtain ⟨a, hra, har⟩ := bt2_qLt_mid hrg_lt_r
  have hapos : qLt qZero a := bt2_qLt_trans hrg_pos hra
  have hprod : qLt (qMul r q) (qMul a q') := by
    have h1 := bt2_qMul_lt_mul_right_pos hra hq'0
    have heq : qEq (qMul rg q') (qMul r q) := by
      have hassoc : qEq (qMul (qMul r ratio) q') (qMul r (qMul ratio q')) := qMul_assoc r ratio q'
      have h2 : qEq (qMul ratio q') q := by
        have hcomm : qEq (qMul ratio q') (qMul q' ratio) := qMul_comm ratio q'
        have h3 : qEq (qMul q' ratio) q := bt2m_qMul_div_self hq'0 hq'ne (b := q)
        exact qEq_trans hcomm h3
      have h4 : qEq (qMul r (qMul ratio q')) (qMul r q) := qEq_congr_mul (qEq_refl r) h2
      exact qEq_trans hassoc h4
    exact (qLt_congr heq (qEq_refl (qMul a q'))).mp h1
  exact ⟨a, hapos, har, hprod⟩

theorem hd2_cMulNonneg_lt {r : RatV3} (hr : qLt qZero r)
    {X Y : Cut} (hX : IsCut X) (hY : IsCut Y)
    (hXpos : cLt zero X) (hXY : cLt X Y) :
    cLt (cMulNonneg (ofRat r) X) (cMulNonneg (ofRat r) Y) := by
  obtain ⟨x0, hx0X, hx0pos⟩ := hd2_pos_mem hX hXpos
  obtain ⟨q, hqY, hnqX⟩ := hXY
  have hupX : upper X q := hd2_upper_of_not_mem hX hnqX
  have hqpos : qLt qZero q := bt2_qLt_trans hx0pos (hupX x0 hx0X)
  obtain ⟨q', hq'Y, hqq'⟩ := hY.2.2.2.2 q hqY
  have hq'pos : qLt qZero q' := bt2_qLt_trans hqpos hqq'
  obtain ⟨a, hapos, har, hprod⟩ := hd2_scale_between hr hqpos hq'pos hqq'
  refine ⟨qMul r q, ?_, ?_⟩
  · exact Or.inr ⟨a, q', har, hq'Y, hapos, hq'pos, hprod⟩
  · intro hmem
    rcases hmem with hneg | ⟨b, y, hb, hy, hbpos, hypos, hlt⟩
    · exact bt2n_qLt_asymm qZero (qMul r q) (qb1_qMul_pos hr hqpos) hneg
    · have hyq : qLt y q := hupX y hy
      have hby : qLt (qMul b y) (qMul r q) := by
        have h1 := bt2_qMul_lt_mul_right_pos hb hypos
        have h2 := bt2_qMul_lt_mul_right_pos hyq hr
        have h2' : qLt (qMul r y) (qMul r q) :=
          (qLt_congr (qMul_comm r y) (qMul_comm r q)).mpr h2
        exact bt2_qLt_trans h1 h2'
      exact bt2n_qLt_asymm (qMul r q) (qMul b y) hlt hby

theorem hd2_cMul_rat_pos {r : RatV3} (hr : qLt qZero r)
    {X : Cut} (hX : IsCut X) (hXpos : cLt zero X) :
    cLt zero (cMul (ofRat r) X) := by
  obtain ⟨x0, hx0X, hx0pos⟩ := hd2_pos_mem hX hXpos
  have hbracket : cLt (ofRat x0) X := ⟨x0, hx0X, qLt_irrefl x0⟩
  have hrhalfpos : qLt qZero (qMul qHalf r) := btl2_half_pos hr
  have hrhalf_lt_r : qLt (qMul qHalf r) r := lp2_qMul_lt_one_mul lp2_qHalf_lt_one hr
  have hU : qLt (qMul (qMul qHalf r) x0) (qMul r x0) :=
    bt2_qMul_lt_mul_right_pos hrhalf_lt_r hx0pos
  have hlow := qb1_cMulNonneg_lower r x0 (qMul (qMul qHalf r) x0) hr
    (qLe_of_qLt qZero x0 hx0pos) X hX hbracket hU
  have hred : cEq (cMul (ofRat r) X) (cMulNonneg (ofRat r) X) :=
    qb1_cMul_pos_eq r hr X hX hXpos
  have hlow' : cLt (ofRat (qMul (qMul qHalf r) x0)) (cMul (ofRat r) X) :=
    qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hred) hlow
  have hUpos : qLt qZero (qMul (qMul qHalf r) x0) := qb1_qMul_pos hrhalfpos hx0pos
  have h0lt : cLt zero (ofRat (qMul (qMul qHalf r) x0)) :=
    T_BT_2_2_ofRat_lt qZero (qMul (qMul qHalf r) x0) hUpos
  exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) (T_BT_2_2_ofRat_isCut _) h0lt hlow'

/-! ## Cosine bounds on (0, pi/2) -/

theorem hd2_cosCut_isCut_of_pos_lt_two {A : Cut} (hA : IsReal A)
    (hA0 : cLt zero A) (hA2 : cLt A (ofRat qTwo)) : IsCut (cosCut A) := by
  have hwin : InWindow (bt3Ratio 4 1 (by decide)) A := by
    refine ⟨hA, ?_, ?_⟩
    · have h40 : cLt (ofRat (bt3Ratio (-4) 1 (by decide))) zero :=
        qb1_cLt_congr_left
          (bt2m_ofRat_congr (by decide : qEq (bt3Ratio (-4) 1 (by decide)) (qOfInt (-4 : Int))))
          (T_BT_2_2_ofRat_lt (qOfInt (-4 : Int)) qZero (by decide))
      exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut (bt3Ratio (-4) 1 (by decide)))
        (T_BT_2_2_ofRat_isCut qZero) h40 hA0
    · have h24 : cLt (ofRat qTwo) (ofRat (bt3Ratio 4 1 (by decide))) :=
        T_BT_2_2_ofRat_lt qTwo (bt3Ratio 4 1 (by decide)) (by decide)
      exact qb1_cLt_trans hA.1 (T_BT_2_2_ofRat_isCut qTwo) hA2 h24
  exact btl5_cosCut_isCut A hwin

theorem hd2_cosCut_pos_of_lt_piHalf {T : Cut} (hT : IsReal T) (hT0 : cLt zero T)
    (hTlt : cLt T piHalfCut) : cLt zero (cosCut T) := by
  have hstrict := hd2_cosCut_strict hT btl12_piHalf_isReal hT0 hTlt hd2_piHalfLeTwo
  exact qb1_cLt_congr_left btl12_cos_eq hstrict

theorem hd2_cosCut_lt_one_of_pos {T : Cut} (hT : IsReal T) (hT0 : cLt zero T)
    (hT2 : cLe T (ofRat qTwo)) : cLt (cosCut T) (ofRat qOne) := by
  obtain ⟨z0, hz0T, hz0pos⟩ := hd2_pos_mem hT.1 hT0
  let zh : RatV3 := qMul qHalf z0
  have hzhpos : qLt qZero zh := btl2_half_pos hz0pos
  have hzh_lt_z0 : qLt zh z0 := lp2_qMul_lt_one_mul lp2_qHalf_lt_one hz0pos
  have hz0_lt2 : qLt z0 qTwo := hT2 z0 hz0T
  have hzh2 : qLe zh qTwo := qLe_of_qLt zh qTwo (bt2_qLt_trans hzh_lt_z0 hz0_lt2)
  obtain ⟨d0, hd0pos, hshift0⟩ :=
    btl10_cos_strict qZero zh (bt3a_qLe_refl qZero) hzh2 hzhpos
  have hcos0 : cEq (cosRatCut qZero) (ofRat qOne) := (T_BT_3_2_origin_rat).1
  have hshift1 : cLe (cAdd (cosRatCut zh) (ofRat d0)) (ofRat qOne) := by
    intro q hq
    exact (hcos0 q).mp (hshift0 q hq)
  let t : RatV3 := qMul qHalf d0
  have htlt : qLt t d0 := lp2_qMul_lt_one_mul lp2_qHalf_lt_one hd0pos
  let r0 : RatV3 := qSub qOne t
  have hup_r0 : upper (cosRatCut zh) r0 := by
    intro s hs
    have hmem := hd2_mem_of_shift_le hshift1 hs htlt
    exact (bt2_qLt_sub_right_iff (a := s) (b := qOne) (c := t)).mpr hmem
  let e1 : RatV3 := hd2_qMin (qMul qHalf z0) (qMul qSixteenth d0)
  let e : RatV3 := hd2_qMin e1 qOne
  have he1pos : qLt qZero e1 :=
    hd2_qMin_pos (btl2_half_pos hz0pos)
      (qb1_qMul_pos (by decide : qLt qZero qSixteenth) hd0pos)
  have hepos : qLt qZero e := hd2_qMin_pos he1pos (by decide : qLt qZero qOne)
  have he_le_z : qLe e (qMul qHalf z0) :=
    bt2_qLe_trans (hd2_qMin_le_left e1 qOne)
      (hd2_qMin_le_left (qMul qHalf z0) (qMul qSixteenth d0))
  have he_le_d : qLe e (qMul qSixteenth d0) :=
    bt2_qLe_trans (hd2_qMin_le_left e1 qOne)
      (hd2_qMin_le_right (qMul qHalf z0) (qMul qSixteenth d0))
  have he_le_one : qLe e qOne := hd2_qMin_le_right e1 qOne
  obtain ⟨x, r, hxT, hrT, hgap⟩ := bt2n_upper_close T hT e hepos
  have hgap_lt_zh : qLt (qSub r x) zh :=
    bt2_qLt_of_lt_le hgap he_le_z
  have hz0_lt_r : qLt z0 r := hrT z0 hz0T
  have hsum_lt : qLt r (qAdd x zh) := (bt2_qLt_sub_iff (q := r) (u := x) (y := zh)).mp hgap_lt_zh
  have hz0_lt_xzh : qLt z0 (qAdd x zh) := bt2_qLt_trans hz0_lt_r hsum_lt
  have hzhsum : qEq z0 (qAdd zh zh) := by
    have hmul := bt2m_qAdd_mul qHalf qHalf z0
    have hcoef : qEq (qAdd qHalf qHalf) qOne := by decide
    have h1 : qEq (qMul (qAdd qHalf qHalf) z0) (qMul qOne z0) :=
      qEq_congr_mul hcoef (qEq_refl z0)
    have h2 : qEq (qMul qOne z0) z0 := qEq_trans (qMul_comm qOne z0) (qMul_one z0)
    have h3 : qEq (qAdd zh zh) z0 := qEq_trans (qEq_symm hmul) (qEq_trans h1 h2)
    exact qEq_symm h3
  have hz0_lt_xzh' : qLt z0 (qAdd zh x) :=
    (qLt_congr (qEq_refl z0) (qAdd_comm x zh)).mp hz0_lt_xzh
  have hzhzh_lt : qLt (qAdd zh zh) (qAdd zh x) :=
    (qLt_congr hzhsum (qEq_refl (qAdd zh x))).mp hz0_lt_xzh'
  have hzh_lt_x : qLt zh x :=
    (bt2_qAdd_lt_iff (a := zh) (x := zh) (y := x)).mp hzhzh_lt
  have hx2 : qLt x qTwo := hT2 x hxT
  have hxw4 : qLe x (qOfInt (4 : Int)) :=
    bt2_qLe_trans (qLe_of_qLt x qTwo hx2) (by decide : qLe qTwo (qOfInt (4 : Int)))
  have hxwneg4 : qLe (qOfInt (-4 : Int)) x :=
    bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) qZero)
      (qLe_of_qLt qZero x (bt2_qLt_trans hzhpos hzh_lt_x))
  have h16x : qLe (qMul x x) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen x hxwneg4 hxw4
  have hanti : cLe (cosRatCut x) (cosRatCut zh) :=
    hd2_cosRatCut_anti (qLe_of_qLt qZero zh hzhpos) (qLe_of_qLt x qTwo hx2) (qLe_of_qLt zh x hzh_lt_x)
  have hup_r0_x : upper (cosRatCut x) r0 :=
    fun s hs => hup_r0 s (hanti s hs)
  have hr_lt4 : qLt r (qOfInt (4 : Int)) := by
    have h1 : qLt r (qAdd x e) := btl2_qLt_of_sub_lt hgap
    have he2 : qLt e qTwo := qLt_of_qLe_of_qLt e qOne qTwo he_le_one (by decide)
    have hadd : qLt (qAdd x e) (qAdd qTwo qTwo) := bt2_qAdd_lt_add hx2 he2
    have h3 : qEq (qAdd qTwo qTwo) (qOfInt (4 : Int)) := by decide
    exact bt2_qLt_trans h1 ((qLt_congr (qEq_refl (qAdd x e)) h3).mp hadd)
  have hrw4 : qLe r (qOfInt (4 : Int)) := qLe_of_qLt r (qOfInt (4 : Int)) hr_lt4
  have hle := btl2_cosCut_le_of_upper T x r r0 hxT hrT hxwneg4 hrw4
    (qLe_of_qLt x r (hrT x hxT)) btl8_lip_cos hup_r0_x
  let U : RatV3 := qAdd r0 (qSub r x)
  have hgap_lt_d16 : qLt (qSub r x) (qMul qSixteenth d0) :=
    bt2_qLt_of_lt_le hgap he_le_d
  have h1 : qLt U (qAdd r0 (qMul qSixteenth d0)) :=
    bt2_qLt_add_left (c := r0) hgap_lt_d16
  have hBltA : qLt (qMul qSixteenth d0) (qMul qHalf d0) :=
    qb1_qMul_lt_mul_right qSixteenth qHalf d0 (by decide) hd0pos
  have h2 := bt2_qLt_add_left (c := qSub qOne (qMul qHalf d0)) hBltA
  have hcancel : qEq (qAdd (qSub qOne (qMul qHalf d0)) (qMul qHalf d0)) qOne :=
    qEq_trans (qAdd_comm _ _) (bt2_qAdd_sub_self (qMul qHalf d0) qOne)
  have h2' : qLt (qAdd (qSub qOne (qMul qHalf d0)) (qMul qSixteenth d0)) qOne :=
    (qLt_congr (qEq_refl _) hcancel).mp h2
  have hU_lt : qLt U qOne := bt2_qLt_trans h1 h2'
  refine ⟨U, hU_lt, ?_⟩
  intro hmem
  have hmemU := hle U hmem
  exact qLt_irrefl U hmemU

/-! ## Epsilon bounds and monotonicity -/

theorem hd2_epsCut_pos_of_coslt {A : Cut} (hA : IsReal A)
    (hA0 : cLt zero A) (hA2 : cLt A (ofRat qTwo))
    (hcoslt : cLt (cosCut A) (ofRat qOne)) :
    cLt zero (epsCut A) := by
  have hc := hd2_cosCut_isCut_of_pos_lt_two hA hA0 hA2
  have hXcut : IsCut (cSub (ofRat qOne) (cosCut A)) :=
    T_BT_2_2_cAdd_isCut (ofRat qOne) (cNeg (cosCut A))
      (T_BT_2_2_ofRat_isCut qOne) (T_BT_2_2_cNeg_isCut (cosCut A) hc)
  have hXpos : cLt zero (cSub (ofRat qOne) (cosCut A)) :=
    hd2_cSub_one_pos_of_lt_one hc hcoslt
  exact hd2_cMul_rat_pos (by decide : qLt qZero qQuarter) hXcut hXpos

theorem hd2_epsCut_lt_quarter {A : Cut} (hA : IsReal A)
    (hA0 : cLt zero A) (hA2 : cLt A (ofRat qTwo))
    (hcospos : cLt zero (cosCut A)) (hcoslt : cLt (cosCut A) (ofRat qOne)) :
    cLt (epsCut A) (ofRat qQuarter) := by
  have hc := hd2_cosCut_isCut_of_pos_lt_two hA hA0 hA2
  have hXcut : IsCut (cSub (ofRat qOne) (cosCut A)) :=
    T_BT_2_2_cAdd_isCut (ofRat qOne) (cNeg (cosCut A))
      (T_BT_2_2_ofRat_isCut qOne) (T_BT_2_2_cNeg_isCut (cosCut A) hc)
  have hXpos : cLt zero (cSub (ofRat qOne) (cosCut A)) :=
    hd2_cSub_one_pos_of_lt_one hc hcoslt
  have hXlt1 : cLt (cSub (ofRat qOne) (cosCut A)) (ofRat qOne) :=
    hd2_cSub_one_lt_one_of_pos hc hcospos
  have h1R : IsCut (ofRat qOne) := T_BT_2_2_ofRat_isCut qOne
  have hscale := hd2_cMulNonneg_lt (by decide : qLt qZero qQuarter) hXcut h1R hXpos hXlt1
  have hredX : cEq (cMul (ofRat qQuarter) (cSub (ofRat qOne) (cosCut A)))
      (cMulNonneg (ofRat qQuarter) (cSub (ofRat qOne) (cosCut A))) :=
    qb1_cMul_pos_eq qQuarter (by decide) _ hXcut hXpos
  have hred1 : cEq (cMul (ofRat qQuarter) (ofRat qOne))
      (cMulNonneg (ofRat qQuarter) (ofRat qOne)) :=
    qb1_cMul_pos_eq qQuarter (by decide) (ofRat qOne) h1R
      (T_BT_2_2_ofRat_lt qZero qOne (by decide))
  have hscale' : cLt (cMul (ofRat qQuarter) (cSub (ofRat qOne) (cosCut A)))
      (cMul (ofRat qQuarter) (ofRat qOne)) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hredX)
      (qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hred1) hscale)
  have hmul1 : cEq (cMul (ofRat qQuarter) (ofRat qOne)) (ofRat qQuarter) := by
    have hmul := T_BT_2_2_ofRat_mul qQuarter qOne
    have hqeq : qEq (qMul qQuarter qOne) qQuarter := by decide
    exact bt2_cEq_trans _ _ _ (T_BT_2_2_cEq_symm _ _ hmul) (bt2m_ofRat_congr hqeq)
  exact qb1_cLt_congr_right hmul1 hscale'

theorem hd2_epsCut_strict_of_cos {A B : Cut} (hA : IsReal A) (hB : IsReal B)
    (hA0 : cLt zero A) (hA2 : cLt A (ofRat qTwo))
    (hB0 : cLt zero B) (hB2 : cLt B (ofRat qTwo))
    (hcosAlt : cLt (cosCut A) (ofRat qOne)) (hcosBlt : cLt (cosCut B) (ofRat qOne))
    (hcos : cLt (cosCut B) (cosCut A)) :
    cLt (epsCut A) (epsCut B) := by
  have hcA := hd2_cosCut_isCut_of_pos_lt_two hA hA0 hA2
  have hcB := hd2_cosCut_isCut_of_pos_lt_two hB hB0 hB2
  let X := cSub (ofRat qOne) (cosCut A)
  let Y := cSub (ofRat qOne) (cosCut B)
  have hXcut : IsCut X := T_BT_2_2_cAdd_isCut (ofRat qOne) (cNeg (cosCut A))
      (T_BT_2_2_ofRat_isCut qOne) (T_BT_2_2_cNeg_isCut (cosCut A) hcA)
  have hYcut : IsCut Y := T_BT_2_2_cAdd_isCut (ofRat qOne) (cNeg (cosCut B))
      (T_BT_2_2_ofRat_isCut qOne) (T_BT_2_2_cNeg_isCut (cosCut B) hcB)
  have hXY : cLt X Y := by
    have hneg : cLt (cNeg (cosCut A)) (cNeg (cosCut B)) := hd2_cNeg_strict hcB hcA hcos
    have h1R : IsReal (ofRat qOne) := qb1_ofRat_isReal qOne
    exact lp2_cLt_cAdd_left (T_BT_2_2_cNeg_isCut (cosCut A) hcA)
      (T_BT_2_2_cNeg_isCut (cosCut B) hcB) h1R hneg
  have hXpos : cLt zero X := hd2_cSub_one_pos_of_lt_one hcA hcosAlt
  have hYpos : cLt zero Y := hd2_cSub_one_pos_of_lt_one hcB hcosBlt
  have hscale := hd2_cMulNonneg_lt (by decide : qLt qZero qQuarter) hXcut hYcut hXpos hXY
  have hredX : cEq (cMul (ofRat qQuarter) X) (cMulNonneg (ofRat qQuarter) X) :=
    qb1_cMul_pos_eq qQuarter (by decide) X hXcut hXpos
  have hredY : cEq (cMul (ofRat qQuarter) Y) (cMulNonneg (ofRat qQuarter) Y) :=
    qb1_cMul_pos_eq qQuarter (by decide) Y hYcut hYpos
  exact qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hredX)
    (qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hredY) hscale)

/-! ## A. Q1 angle ordering and epsilon chain -/

theorem hd2_q1_angle_order {Theta : Cut} (hT : IsReal Theta)
    (hpos : cLt zero Theta) (hlt : cLt Theta piSixthCut) :
    cLt zero Theta ∧ cLt Theta (cSub piThirdCut Theta) ∧
      cLt (cSub piThirdCut Theta) (cAdd piThirdCut Theta) ∧
      cLt (cAdd piThirdCut Theta) piHalfCut := by
  have hThirdR := hd2_piThird_isReal
  have hSixR := lp2_piSixth_isReal
  have hPmR := hd2_cSub_isReal piThirdCut Theta hThirdR hT
  have hPpR := hd2_cAdd_isReal piThirdCut Theta hThirdR hT
  have h1 : cLt (cAdd Theta Theta) (cAdd piSixthCut Theta) :=
    lp2_cLt_cAdd_right hT.1 hSixR.1 hT hlt
  have h2 : cLt (cAdd piSixthCut Theta) (cAdd piSixthCut piSixthCut) :=
    lp2_cLt_cAdd_left hT.1 hSixR.1 hSixR hlt
  have h12 : cLt (cAdd Theta Theta) (cAdd piSixthCut piSixthCut) :=
    qb1_cLt_trans (hd2_cAdd_isReal Theta Theta hT hT).1
      (hd2_cAdd_isReal piSixthCut Theta hSixR hT).1 h1 h2
  have hTwoTheta : cLt (cAdd Theta Theta) piThirdCut :=
    qb1_cLt_congr_right hd2_piThird_eq_add h12
  have hThetaPm : cLt Theta (cSub piThirdCut Theta) := by
    have hstep := lp2_cLt_cAdd_right (hd2_cAdd_isReal Theta Theta hT hT).1
      hThirdR.1 (hd2_cNeg_isReal Theta hT) hTwoTheta
    have hcancel : cEq (cAdd (cAdd Theta Theta) (cNeg Theta)) Theta :=
      lp2_cAdd_cancel_plus_neg Theta Theta hT.1 hT
    exact qb1_cLt_congr_left hcancel hstep
  have hP_lt_Pp : cLt piThirdCut (cAdd piThirdCut Theta) := by
    have h0 := lp2_cLt_cAdd_left (T_BT_2_2_ofRat_isCut qZero) hT.1 hThirdR hpos
    have hz : cEq (cAdd piThirdCut zero) piThirdCut := T_BT_2_2_cAdd_zero piThirdCut hThirdR.1
    exact qb1_cLt_congr_left hz h0
  have hPm_lt_P : cLt (cSub piThirdCut Theta) piThirdCut := by
    have hstep := lp2_cLt_cAdd_right hThirdR.1
      (hd2_cAdd_isReal piThirdCut Theta hThirdR hT).1 (hd2_cNeg_isReal Theta hT) hP_lt_Pp
    have hcancel : cEq (cAdd (cAdd piThirdCut Theta) (cNeg Theta)) piThirdCut :=
      lp2_cAdd_cancel_plus_neg piThirdCut Theta hThirdR.1 hT
    exact qb1_cLt_congr_right hcancel hstep
  have hPmPp : cLt (cSub piThirdCut Theta) (cAdd piThirdCut Theta) :=
    qb1_cLt_trans hPmR.1 hThirdR.1 hPm_lt_P hP_lt_Pp
  have hPp_lt_half : cLt (cAdd piThirdCut Theta) piHalfCut := by
    have hmono := lp2_cLt_cAdd_left hT.1 hSixR.1 hThirdR hlt
    exact qb1_cLt_congr_right hd2_piHalf_eq_third_add_sixth hmono
  exact ⟨hpos, hThetaPm, hPmPp, hPp_lt_half⟩

theorem HD2_q1_reflection : HD2_q1_reflection_stmt := by
  intro Theta hT hpos hlt
  obtain ⟨hT0, hTPm, hPmPp, hPpHi⟩ := hd2_q1_angle_order hT hpos hlt
  have hThirdR := hd2_piThird_isReal
  have hPmR := hd2_cSub_isReal piThirdCut Theta hThirdR hT
  have hPpR := hd2_cAdd_isReal piThirdCut Theta hThirdR hT
  have hThetaPp : cLt Theta (cAdd piThirdCut Theta) :=
    qb1_cLt_trans hT.1 hPmR.1 hTPm hPmPp
  have hPm0 : cLt zero (cSub piThirdCut Theta) :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) hT.1 hT0 hTPm
  have hPp0 : cLt zero (cAdd piThirdCut Theta) :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) hT.1 hT0 hThetaPp
  have hPmHi : cLt (cSub piThirdCut Theta) piHalfCut :=
    qb1_cLt_trans hPmR.1 hPpR.1 hPmPp hPpHi
  have hThetaHi : cLt Theta piHalfCut := qb1_cLt_trans hT.1 hPmR.1 hTPm hPmHi
  have hT2 := hd2_cLt_ofRat_two_of_lt_piHalf hT hT0 hThetaHi
  have hPm2 := hd2_cLt_ofRat_two_of_lt_piHalf hPmR hPm0 hPmHi
  have hPp2 := hd2_cLt_ofRat_two_of_lt_piHalf hPpR hPp0 hPpHi
  have hcosTpos := hd2_cosCut_pos_of_lt_piHalf hT hT0 hThetaHi
  have hcosTlt := hd2_cosCut_lt_one_of_pos hT hT0 (hd2_cLe_of_cLt hT.1 (T_BT_2_2_ofRat_isCut qTwo) hT2)
  have hcosPmpos := hd2_cosCut_pos_of_lt_piHalf hPmR hPm0 hPmHi
  have hcosPmlt := hd2_cosCut_lt_one_of_pos hPmR hPm0 (hd2_cLe_of_cLt hPmR.1 (T_BT_2_2_ofRat_isCut qTwo) hPm2)
  have hcosPppos := hd2_cosCut_pos_of_lt_piHalf hPpR hPp0 hPpHi
  have hcosPplt := hd2_cosCut_lt_one_of_pos hPpR hPp0 (hd2_cLe_of_cLt hPpR.1 (T_BT_2_2_ofRat_isCut qTwo) hPp2)
  have hETpos := hd2_epsCut_pos_of_coslt hT hT0 hT2 hcosTlt
  have hETlt := hd2_epsCut_lt_quarter hT hT0 hT2 hcosTpos hcosTlt
  have hEPmpos := hd2_epsCut_pos_of_coslt hPmR hPm0 hPm2 hcosPmlt
  have hEPmlt := hd2_epsCut_lt_quarter hPmR hPm0 hPm2 hcosPmpos hcosPmlt
  have hEPppos := hd2_epsCut_pos_of_coslt hPpR hPp0 hPp2 hcosPplt
  have hEPplt := hd2_epsCut_lt_quarter hPpR hPp0 hPp2 hcosPppos hcosPplt
  have hcosTPm : cLt (cosCut (cSub piThirdCut Theta)) (cosCut Theta) :=
    hd2_cosCut_strict hT hPmR hT0 hTPm (hd2_cLe_of_cLt hPmR.1 (T_BT_2_2_ofRat_isCut qTwo) hPm2)
  have hcosPmPp : cLt (cosCut (cAdd piThirdCut Theta)) (cosCut (cSub piThirdCut Theta)) :=
    hd2_cosCut_strict hPmR hPpR hPm0 hPmPp (hd2_cLe_of_cLt hPpR.1 (T_BT_2_2_ofRat_isCut qTwo) hPp2)
  have hETPm := hd2_epsCut_strict_of_cos hT hPmR hT0 hT2 hPm0 hPm2 hcosTlt hcosPmlt hcosTPm
  have hEPmPp := hd2_epsCut_strict_of_cos hPmR hPpR hPm0 hPm2 hPp0 hPp2 hcosPmlt hcosPplt hcosPmPp
  exact ⟨hT0, hTPm, hPmPp, hPpHi, hETpos, hETlt, hEPmpos, hEPmlt, hEPppos, hEPplt, hETPm, hEPmPp⟩

/-! ## B. Exact 45-degree share and cut ordering -/

theorem HD2_eps45_algebra : HD2_eps45_algebra_stmt := by
  unfold HD2_eps45_algebra_stmt
  refine ⟨?_, ?_, ?_⟩
  · unfold s2Lt s2Pos s2Sub s2Zero eps45; decide
  · unfold s2Lt s2Pos s2Sub s2OfRat epsCrit eps45; decide
  · unfold s2Eq s2OfRat epsCrit eps45; decide

theorem HD2_eps45_cut : HD2_eps45_cut_stmt := by
  intro Theta hT hpos hlt12
  have hlt6 : cLt Theta piSixthCut :=
    qb1_cLt_trans hT.1 lp2_piTwelfth_isReal.1 hlt12 lp2_piTwelfth_lt_piSixth
  obtain ⟨hT0, hTPm, hPmPp, hPpHi⟩ := hd2_q1_angle_order hT hpos hlt6
  have hThirdR := hd2_piThird_isReal
  have hPmR := hd2_cSub_isReal piThirdCut Theta hThirdR hT
  have hPpR := hd2_cAdd_isReal piThirdCut Theta hThirdR hT
  have hQR := lp2_piQuarter_isReal
  have hThetaQ : cLt Theta piQuarterCut :=
    qb1_cLt_trans hT.1 lp2_piTwelfth_isReal.1 hlt12 hd2_piTwelfth_lt_piQuarter
  have hQ_lt_Pm : cLt piQuarterCut (cSub piThirdCut Theta) := by
    have hQplusT_lt : cLt (cAdd piQuarterCut Theta) (cAdd piQuarterCut piTwelfthCut) :=
      lp2_cLt_cAdd_left hT.1 lp2_piTwelfth_isReal.1 hQR hlt12
    have hQplusT_ltP : cLt (cAdd piQuarterCut Theta) piThirdCut :=
      qb1_cLt_congr_right hd2_piQuarter_eq_add hQplusT_lt
    have hstep := lp2_cLt_cAdd_right (hd2_cAdd_isReal piQuarterCut Theta hQR hT).1
      hThirdR.1 (hd2_cNeg_isReal Theta hT) hQplusT_ltP
    have hcancel : cEq (cAdd (cAdd piQuarterCut Theta) (cNeg Theta)) piQuarterCut :=
      lp2_cAdd_cancel_plus_neg piQuarterCut Theta hQR.1 hT
    exact qb1_cLt_congr_left hcancel hstep
  have hQpos : cLt zero piQuarterCut := lp2_piQuarter_pos
  have hPmHi : cLt (cSub piThirdCut Theta) piHalfCut :=
    qb1_cLt_trans hPmR.1 hPpR.1 hPmPp hPpHi
  have hQHi : cLt piQuarterCut piHalfCut :=
    qb1_cLt_trans hQR.1 hPmR.1 hQ_lt_Pm hPmHi
  have hThetaHi : cLt Theta piHalfCut := qb1_cLt_trans hT.1 hQR.1 hThetaQ hQHi
  have hPm0 : cLt zero (cSub piThirdCut Theta) :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) hT.1 hT0 hTPm
  have hThetaPp : cLt Theta (cAdd piThirdCut Theta) :=
    qb1_cLt_trans hT.1 hPmR.1 hTPm hPmPp
  have hPp0 : cLt zero (cAdd piThirdCut Theta) :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) hT.1 hT0 hThetaPp
  have hT2 := hd2_cLt_ofRat_two_of_lt_piHalf hT hT0 hThetaHi
  have hQ2 := hd2_cLt_ofRat_two_of_lt_piHalf hQR hQpos hQHi
  have hPm2 := hd2_cLt_ofRat_two_of_lt_piHalf hPmR hPm0 hPmHi
  have hPp2 := hd2_cLt_ofRat_two_of_lt_piHalf hPpR hPp0 hPpHi
  have hcosTpos := hd2_cosCut_pos_of_lt_piHalf hT hT0 hThetaHi
  have hcosTlt := hd2_cosCut_lt_one_of_pos hT hT0 (hd2_cLe_of_cLt hT.1 (T_BT_2_2_ofRat_isCut qTwo) hT2)
  have hcosQpos := hd2_cosCut_pos_of_lt_piHalf hQR hQpos hQHi
  have hcosQlt := hd2_cosCut_lt_one_of_pos hQR hQpos (hd2_cLe_of_cLt hQR.1 (T_BT_2_2_ofRat_isCut qTwo) hQ2)
  have hcosPmpos := hd2_cosCut_pos_of_lt_piHalf hPmR hPm0 hPmHi
  have hcosPmlt := hd2_cosCut_lt_one_of_pos hPmR hPm0 (hd2_cLe_of_cLt hPmR.1 (T_BT_2_2_ofRat_isCut qTwo) hPm2)
  have hcosPppos := hd2_cosCut_pos_of_lt_piHalf hPpR hPp0 hPpHi
  have hcosPplt := hd2_cosCut_lt_one_of_pos hPpR hPp0 (hd2_cLe_of_cLt hPpR.1 (T_BT_2_2_ofRat_isCut qTwo) hPp2)
  have hETpos := hd2_epsCut_pos_of_coslt hT hT0 hT2 hcosTlt
  have hEQpos := hd2_epsCut_pos_of_coslt hQR hQpos hQ2 hcosQlt
  have hEPmpos := hd2_epsCut_pos_of_coslt hPmR hPm0 hPm2 hcosPmlt
  have hEPppos := hd2_epsCut_pos_of_coslt hPpR hPp0 hPp2 hcosPplt
  have hcosTQ : cLt (cosCut piQuarterCut) (cosCut Theta) :=
    hd2_cosCut_strict hT hQR hT0 hThetaQ (hd2_cLe_of_cLt hQR.1 (T_BT_2_2_ofRat_isCut qTwo) hQ2)
  have hcosQPm : cLt (cosCut (cSub piThirdCut Theta)) (cosCut piQuarterCut) :=
    hd2_cosCut_strict hQR hPmR hQpos hQ_lt_Pm (hd2_cLe_of_cLt hPmR.1 (T_BT_2_2_ofRat_isCut qTwo) hPm2)
  have hcosPmPp : cLt (cosCut (cAdd piThirdCut Theta)) (cosCut (cSub piThirdCut Theta)) :=
    hd2_cosCut_strict hPmR hPpR hPm0 hPmPp (hd2_cLe_of_cLt hPpR.1 (T_BT_2_2_ofRat_isCut qTwo) hPp2)
  have hETQ := hd2_epsCut_strict_of_cos hT hQR hT0 hT2 hQpos hQ2 hcosTlt hcosQlt hcosTQ
  have hEQPm := hd2_epsCut_strict_of_cos hQR hPmR hQpos hQ2 hPm0 hPm2 hcosQlt hcosPmlt hcosQPm
  have hEPmPp := hd2_epsCut_strict_of_cos hPmR hPpR hPm0 hPm2 hPp0 hPp2 hcosPmlt hcosPplt hcosPmPp
  have hEPplt := hd2_epsCut_lt_quarter hPpR hPp0 hPp2 hcosPppos hcosPplt
  exact ⟨hThetaQ, hQ_lt_Pm, hPmPp, hPpHi, hETQ, hEQPm, hEPmPp, hEPplt⟩

/-! ## C. Weak neutral-current ratio -/

theorem HD2_weak_ratio : HD2_weak_ratio_stmt := by
  unfold HD2_weak_ratio_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gLu qUpCharge LP2.qTwoThirds qThird qQuarter; decide
  · unfold gLd qDownCharge qNegFiveTwelfths qThird qQuarter; decide
  · unfold gLu gLd qUpCharge qDownCharge gLAbsRatio LP2.qAbs qQuarter LP2.qTwoThirds qThird; decide
  · unfold gLAbsRatio qInv; decide

/-! ## D. Symbolic Koide circle sum -/

theorem HD2_koide_circle_symbolic : HD2_koide_circle_symbolic_stmt := by
  intro c0 c1 c2 hC1 hC2
  exact (LP2.lp2_s2_zero_defect c0 c1 c2 hC1 hC2).2.1

/-! ## E. K4 baryon invariants and combinatorics -/

theorem HD2_k4_invariants : HD2_k4_invariants_stmt := by
  unfold HD2_k4_invariants_stmt sumSq3 coulombPair3 qUpCharge qDownCharge LP2.qTwoThirds qThird
  decide

theorem HD2_k4_combinatorics : HD2_k4_combinatorics_stmt := by
  unfold HD2_k4_combinatorics_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold uudAssignmentCount allBool3 countTrue; decide
  · unfold uddAssignmentCount allBool3 countTrue; decide
  · unfold typeSqWeight slotChargeSq uudPattern qUpCharge qDownCharge LP2.qTwoThirds qThird; decide
  · unfold typeSqWeight slotChargeSq uddPattern qUpCharge qDownCharge LP2.qTwoThirds qThird; decide
  · unfold k4BranchingCheck k4TwoStepPaths k4DirectEdges k4Adj; decide

/-! ## F. Threshold bridge to T.HD.0.4 -/

theorem hd2_npWindow_isReal : IsReal npWindowCut := by
  unfold npWindowCut cSub
  exact hd2_cAdd_isReal (ofRat qTwo) (cNeg (log2Cut 3))
    (qb1_ofRat_isReal qTwo) (hd2_cNeg_isReal (log2Cut 3) T_BT_3_1_log2_isReal)

theorem HD2_threshold_bridge : HD2_threshold_bridge_stmt := by
  unfold HD2_threshold_bridge_stmt
  have hp := HD0.T_HD_0_4_pole_reads
  have hpoleN : HD0.poleN = 1280 := hp.2.2.2.2.1
  have hpoleP : HD0.poleP = 960 := hp.2.2.2.2.2.1
  have hratio : HD0.poleN * 3 = HD0.poleP * 4 := hp.2.2.2.2.2.2
  have h3N4P : 3 * HD0.poleN = 4 * HD0.poleP := by
    rw [Nat.mul_comm 3 HD0.poleN, Nat.mul_comm 4 HD0.poleP]
    exact hratio
  have hW : IsReal npWindowCut := hd2_npWindow_isReal
  have hpN := HD0.T_HD_0_4_np_threshold
  have hlowT : cLt (ofRat HD0.qTwoFifteenths) HD0.npThresholdCut := hpN.2.2.2.2.2.1
  have hupT : cLt HD0.npThresholdCut (ofRat QB1.qSixth) := hpN.2.2.2.2.2.2.2
  have h0low : cLt zero (ofRat HD0.qTwoFifteenths) :=
    T_BT_2_2_ofRat_lt qZero HD0.qTwoFifteenths (by decide)
  have hNTpos : cLt zero HD0.npThresholdCut :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero)
      (T_BT_2_2_ofRat_isCut HD0.qTwoFifteenths) h0low hlowT
  have hNTcut : IsCut HD0.npThresholdCut :=
    T_BT_2_2_cMul_isCut (ofRat qThird) npWindowCut
      (T_BT_2_2_ofRat_isCut qThird) hW.1
  have h18R : IsReal (ofRat qOneEighteenth) := qb1_ofRat_isReal qOneEighteenth
  have h18cut : IsCut (ofRat qOneEighteenth) := T_BT_2_2_ofRat_isCut qOneEighteenth
  have hWdef : cEq HD0.npThresholdCut (cMul (ofRat qThird) npWindowCut) := by
    unfold HD0.npThresholdCut npWindowCut
    exact bt2_cEq_refl _
  have hEpsEq54 : cEq (epsCritC 9) (cMul (ofRat qOneFiftyFourth) npWindowCut) := by
    unfold epsCritC
    exact lp2_cMul_rat_congr_left (by decide) npWindowCut
  have hchain : cEq (cMul (ofRat qOneEighteenth) HD0.npThresholdCut)
      (cMul (ofRat qOneFiftyFourth) npWindowCut) := by
    have h1 : cEq (cMul (ofRat qOneEighteenth) HD0.npThresholdCut)
        (cMul (ofRat qOneEighteenth) (cMul (ofRat qThird) npWindowCut)) :=
      bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl (ofRat qOneEighteenth)) hWdef
    have hassoc := T_BT_2_2_cMul_assoc (ofRat qOneEighteenth) (ofRat qThird) npWindowCut
      h18R (qb1_ofRat_isReal qThird) hW
    have h2 : cEq (cMul (ofRat qOneEighteenth) (cMul (ofRat qThird) npWindowCut))
        (cMul (cMul (ofRat qOneEighteenth) (ofRat qThird)) npWindowCut) :=
      T_BT_2_2_cEq_symm _ _ hassoc
    have hmul := T_BT_2_2_ofRat_mul qOneEighteenth qThird
    have hcoef : qEq (qMul qOneEighteenth qThird) qOneFiftyFourth := by decide
    have hcoefEq : cEq (cMul (ofRat qOneEighteenth) (ofRat qThird)) (ofRat qOneFiftyFourth) :=
      bt2_cEq_trans _ _ _ (T_BT_2_2_cEq_symm _ _ hmul) (bt2m_ofRat_congr hcoef)
    have h3 : cEq (cMul (cMul (ofRat qOneEighteenth) (ofRat qThird)) npWindowCut)
        (cMul (ofRat qOneFiftyFourth) npWindowCut) :=
      bt2n_cMul_congr _ _ _ _ hcoefEq (bt2_cEq_refl npWindowCut)
    exact bt2_cEq_trans _ _ _ h1 (bt2_cEq_trans _ _ _ h2 h3)
  have hEpsEq18 : cEq (epsCritC 9) (cMul (ofRat qOneEighteenth) HD0.npThresholdCut) :=
    bt2_cEq_trans _ _ _ hEpsEq54 (T_BT_2_2_cEq_symm _ _ hchain)
  have hpos18 : cLt zero (cMul (ofRat qOneEighteenth) HD0.npThresholdCut) :=
    hd2_cMul_rat_pos (by decide : qLt qZero qOneEighteenth) hNTcut hNTpos
  have hEpsPos : cLt zero (epsCritC 9) := qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hEpsEq18) hpos18
  have hsixR : IsReal (ofRat QB1.qSixth) := qb1_ofRat_isReal QB1.qSixth
  have hsixPos : cLt zero (ofRat QB1.qSixth) :=
    T_BT_2_2_ofRat_lt qZero QB1.qSixth (by decide)
  have hscale := hd2_cMulNonneg_lt (by decide : qLt qZero qOneEighteenth)
    hNTcut (T_BT_2_2_ofRat_isCut QB1.qSixth) hNTpos hupT
  have hredX : cEq (cMul (ofRat qOneEighteenth) HD0.npThresholdCut)
      (cMulNonneg (ofRat qOneEighteenth) HD0.npThresholdCut) :=
    qb1_cMul_pos_eq qOneEighteenth (by decide) HD0.npThresholdCut hNTcut hNTpos
  have hredY : cEq (cMul (ofRat qOneEighteenth) (ofRat QB1.qSixth))
      (cMulNonneg (ofRat qOneEighteenth) (ofRat QB1.qSixth)) :=
    qb1_cMul_pos_eq qOneEighteenth (by decide) (ofRat QB1.qSixth)
      (T_BT_2_2_ofRat_isCut QB1.qSixth) hsixPos
  have hscaled : cLt (cMul (ofRat qOneEighteenth) HD0.npThresholdCut)
      (cMul (ofRat qOneEighteenth) (ofRat QB1.qSixth)) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hredX)
      (qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hredY) hscale)
  have hmul6 : cEq (cMul (ofRat qOneEighteenth) (ofRat QB1.qSixth))
      (ofRat (qMul qOneEighteenth QB1.qSixth)) :=
    T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_mul qOneEighteenth QB1.qSixth)
  have hprodlt : cLt (ofRat (qMul qOneEighteenth QB1.qSixth)) (ofRat QB1.qSixth) :=
    T_BT_2_2_ofRat_lt _ _ (by decide)
  have hEpsUpper0 : cLt (cMul (ofRat qOneEighteenth) HD0.npThresholdCut)
      (ofRat QB1.qSixth) :=
    qb1_cLt_trans (T_BT_2_2_cMul_isCut (ofRat qOneEighteenth) HD0.npThresholdCut
        h18cut hNTcut)
      (T_BT_2_2_ofRat_isCut (qMul qOneEighteenth QB1.qSixth))
      (qb1_cLt_congr_right hmul6 hscaled) hprodlt
  have hEpsUpper : cLt (epsCritC 9) (ofRat QB1.qSixth) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hEpsEq18) hEpsUpper0
  exact ⟨hpoleN, hpoleP, h3N4P, hEpsEq54, hEpsEq18, hEpsPos, hEpsUpper⟩

end HD2

end Qubiticks
