import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB1_Alg_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — PROOFS, part 2: the three calibration statements.

The statements of this file compare cuts, so it carries the cut comparison kit
the tier needs: the transitivity of the strict order, strictness of the rational
brackets under addition, the scaling of a positive rational bracket by a
positive rational share, and the doubling of a positive cut.  The calibration
constants come from the transcendental tier already located, and every gap is
closed by a finite rational comparison of shares, never by an evaluation.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Qubiticks

namespace QB1

open Qubiticks.QB0

/-! ## The rational shares used by the brackets -/

/-- The share one and nine hundredths. -/
def qb1_q109c : RatV3 := ⟨109, 100, by decide⟩

/-- The share one and ten hundredths. -/
def qb1_q110c : RatV3 := ⟨110, 100, by decide⟩

/-- The share six and twenty-eight hundredths. -/
def qb1_q628c : RatV3 := ⟨628, 100, by decide⟩

/-- The share six and thirty hundredths. -/
def qb1_q630c : RatV3 := ⟨630, 100, by decide⟩

/-! ## The cut comparison kit -/

/-- The strict order of cuts is transitive: the second witness is above every
element of the middle cut, and the first cut is downward closed. -/
theorem qb1_cLt_trans {a b c : Cut} (ha : IsCut a) (hb : IsCut b)
    (h1 : cLt a b) (h2 : cLt b c) : cLt a c := by
  obtain ⟨q1, hq1, hn1⟩ := h1
  obtain ⟨q2, hq2, hn2⟩ := h2
  have hda : downward a := ha.2.2.2.1
  have hdb : downward b := hb.2.2.2.1
  have hra : respects a := ha.1
  have haq : ∀ x, a.L x → qLe x q1 :=
    fun x hx => bt2_qLe_of_not_lt (fun hlt => hn1 (hda x q1 hx hlt))
  have hbq : ∀ y, b.L y → qLe y q2 :=
    fun y hy => bt2_qLe_of_not_lt (fun hlt => hn2 (hdb y q2 hy hlt))
  refine ⟨q2, hq2, ?_⟩
  intro hmem
  have h1le : qLe q1 q2 := hbq q1 hq1
  have h2le : qLe q2 q1 := haq q2 hmem
  have hqe : qEq q2 q1 := by
    dsimp only [qLe, qEq] at h1le h2le ⊢
    omega
  exact hn1 ((hra q2 q1 hqe).mp hmem)

/-- Strictness of the right comparison is a congruence. -/
theorem qb1_cLt_congr_left {A A' X : Cut} (h : cEq A A') (hx : cLt A X) : cLt A' X := by
  obtain ⟨q, hq, hn⟩ := hx
  exact ⟨q, hq, fun hmem => hn ((h q).mpr hmem)⟩

/-- Strictness of the left comparison is a congruence. -/
theorem qb1_cLt_congr_right {X Y Y' : Cut} (h : cEq Y Y') (hx : cLt X Y) : cLt X Y' := by
  obtain ⟨q, hq, hn⟩ := hx
  exact ⟨q, (h q).mp hq, hn⟩

/-- Adding two strict rational brackets is strict in the sum. -/
theorem qb1_cLt_cAdd_left (L1 L2 : RatV3) (A B : Cut) (hA : IsCut A) (hB : IsCut B)
    (h1 : cLt (ofRat L1) A) (h2 : cLt (ofRat L2) B) :
    cLt (ofRat (qAdd L1 L2)) (cAdd A B) := by
  obtain ⟨q1, hq1, hn1⟩ := h1
  obtain ⟨q2, hq2, hn2⟩ := h2
  have hle1 : qLe L1 q1 := bt2_qLe_of_not_lt hn1
  have hle2 : qLe L2 q2 := bt2_qLe_of_not_lt hn2
  obtain ⟨x, hx, hqx⟩ := hA.2.2.2.2 q1 hq1
  obtain ⟨y, hy, hqy⟩ := hB.2.2.2.2 q2 hq2
  have hleA : qLe (qAdd L1 L2) (qAdd q1 q2) :=
    qLe_trans _ _ _ (qAdd_qLe L1 q1 L2 hle1)
      ((qLe_congr (qAdd_comm q1 L2) (qAdd_comm q1 q2)).mpr (qAdd_qLe L2 q2 q1 hle2))
  refine ⟨qAdd q1 q2, ⟨x, y, hx, hy, ?_⟩, ?_⟩
  · have s1 : qLt (qAdd q1 q2) (qAdd x q2) := qAdd_qLt q1 x q2 hqx
    have s2 : qLt (qAdd x q2) (qAdd x y) :=
      (qLt_congr (qAdd_comm x q2) (qAdd_comm x y)).mpr (qAdd_qLt q2 y x hqy)
    exact qLt_trans _ _ _ s1 s2
  · exact fun hmem => bt2m_not_qLt_of_qLe hleA hmem

/-- Adding two strict rational upper brackets is strict in the sum. -/
theorem qb1_cLt_cAdd_right (U1 U2 : RatV3) (A B : Cut) (hA : IsCut A) (hB : IsCut B)
    (h1 : cLt A (ofRat U1)) (h2 : cLt B (ofRat U2)) :
    cLt (cAdd A B) (ofRat (qAdd U1 U2)) := by
  obtain ⟨q1, hq1, hn1⟩ := h1
  obtain ⟨q2, hq2, hn2⟩ := h2
  have hlt : qLt (qAdd q1 q2) (qAdd U1 U2) :=
    qLt_trans _ _ _ (qAdd_qLt q1 U1 q2 hq1)
      ((qLt_congr (qAdd_comm U1 q2) (qAdd_comm U1 U2)).mpr (qAdd_qLt q2 U2 U1 hq2))
  refine ⟨qAdd q1 q2, hlt, ?_⟩
  intro hmem
  obtain ⟨x, y, hx, hy, hxy⟩ := hmem
  by_cases hxq : qLe x q1
  · have hstep : qLt (qAdd q1 q2) (qAdd q1 y) :=
      qLt_of_qLt_of_qLe _ _ _ hxy
        (qAdd_qLe x q1 y hxq)
    have hgy : qLt q2 y :=
      y_qLt_of_add_lt_add ((qLt_congr (qAdd_comm q1 q2) (qAdd_comm q1 y)).mp hstep)
    exact hn2 (hB.2.2.2.1 y q2 hy hgy)
  · have hltx : qLt q1 x := by
      dsimp only [qLe, qLt] at hxq ⊢
      omega
    exact hn1 (hA.2.2.2.1 x q1 hx hltx)

/-- The double of a located cut is a located cut. -/
theorem qb1_cAdd_isReal (A : Cut) (hA : IsReal A) : IsReal (cAdd A A) :=
  ⟨T_BT_2_2_cAdd_isCut A A hA.1 hA.1, btl11_cAdd_located A hA⟩

/-! ## T.QB.1.1 — the action constant -/

theorem T_QB_1_1_action : T_QB_1_1_action_stmt := by
  unfold T_QB_1_1_action_stmt
  have hL : IsReal ln3Cut := bt3a_ln3_isReal
  have hbr := T_BT_3_1_ln3_bracket
  have hlow : cLt (ofRat qb1_q109c) ln3Cut := hbr.1
  have hupp : cLt ln3Cut (ofRat qb1_q110c) := hbr.2
  refine ⟨qb1_cAdd_isReal ln3Cut hL, ?_, ?_⟩
  · have hsum : cLt (ofRat (qAdd qb1_q109c qb1_q109c)) (cAdd ln3Cut ln3Cut) :=
      qb1_cLt_cAdd_left qb1_q109c qb1_q109c ln3Cut ln3Cut hL.1 hL.1 hlow hlow
    have hof : cEq (ofRat (qAdd qb1_q109c qb1_q109c)) (ofRat q218c) := by
      refine bt2m_ofRat_congr ?_
      dsimp only [qEq, qAdd, qb1_q109c, q218c]
      omega
    exact qb1_cLt_congr_left hof hsum
  · have hsum : cLt (cAdd ln3Cut ln3Cut) (ofRat (qAdd qb1_q110c qb1_q110c)) :=
      qb1_cLt_cAdd_right qb1_q110c qb1_q110c ln3Cut ln3Cut hL.1 hL.1 hupp hupp
    have hof : cEq (ofRat (qAdd qb1_q110c qb1_q110c)) (ofRat q220c) := by
      refine bt2m_ofRat_congr ?_
      dsimp only [qEq, qAdd, qb1_q110c, q220c]
      omega
    exact qb1_cLt_congr_right hof hsum

/-- Adding the rational zero on the right does not change a cut. -/
theorem qb1_cAdd_zero_right (A : Cut) (hdown : downward A) (hnm : no_max A) :
    cEq (cAdd A (ofRat qZero)) A := by
  intro q
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    have hstep : qLt (qAdd x y) (qAdd x qZero) :=
      (qLt_congr (qAdd_comm x y) (qEq_symm (qAdd_comm qZero x))).mpr (qAdd_qLt y qZero x hy)
    have hlt : qLt (qAdd x y) x :=
      (qLt_congr (qEq_refl (qAdd x y)) (qAdd_zero x)).mp hstep
    exact hdown x q hx (qLt_trans _ _ _ hq hlt)
  · intro hq
    obtain ⟨x, hx, hqx⟩ := hnm q hq
    have hpos : qLt qZero (qSub x q) := qLt_qZero_qSub hqx
    have hneg : qLt (qSub q x) qZero :=
      (qLt_congr (qb0_qSub_neg_swap q x) (qEq_refl qZero)).mpr (by
        simp only [qLt, qNeg, qZero, Int.natCast_one, Int.one_mul, Int.zero_mul] at hpos ⊢
        omega)
    obtain ⟨y, hy1, hy2⟩ := bt2_qLt_mid hneg
    exact ⟨x, y, hx, hy2, (bt2_qLt_lt_add_iff (a := x) (x := y) (b := q)).mpr hy1⟩

/-- Adding the rational zero on the left does not change a cut. -/
theorem qb1_cAdd_zero_left (A : Cut) (hcut : IsCut A) : cEq (cAdd (ofRat qZero) A) A :=
  bt2_cEq_trans _ _ _ (T_BT_2_2_cAdd_comm (ofRat qZero) A)
    (qb1_cAdd_zero_right A hcut.2.2.2.1 hcut.2.2.2.2)

/-- The product in the non-negative quadrant is downward closed. -/
theorem qb1_cMulNonneg_downward (U V : Cut) : downward (cMulNonneg U V) := by
  intro q r hq hqr
  rcases hq with hq0 | ⟨x, y, hx, hy, hx0, hy0, hqxy⟩
  · exact Or.inl (qLt_trans _ _ _ hqr hq0)
  · exact Or.inr ⟨x, y, hx, hy, hx0, hy0, qLt_trans _ _ _ hqr hqxy⟩

/-- The positive part of a positive cut is the cut itself. -/
theorem qb1_cPosPart_of_pos (b : Cut) (hb : IsCut b) (hpb : cLt zero b) :
    cEq (cPosPart b) b := by
  obtain ⟨q0, hq0, hn0⟩ := hpb
  have hq0nn : qLe qZero q0 := bt2_qLe_of_not_lt hn0
  have hdown : downward b := hb.2.2.2.1
  have hnm : no_max b := hb.2.2.2.2
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hqneg)
    · exact hdown x q hx hqx
    · exact hdown q0 q hq0 (qLt_of_qLt_of_qLe q qZero q0 hqneg hq0nn)
  · intro hq
    by_cases hqpos : qLt qZero q
    · obtain ⟨x, hx, hqx⟩ := hnm q hq
      exact Or.inl ⟨x, hx, qLt_trans qZero q x hqpos hqx, hqx⟩
    · by_cases hqneg : qLt q qZero
      · exact Or.inr hqneg
      · have hqeq : qEq q qZero := by
          refine (qEq_zero_iff q).mpr ?_
          simp only [qLt, qZero, Int.natCast_one, Int.one_mul, Int.mul_one] at hqpos hqneg
          omega
        obtain ⟨x, hx, hqx⟩ := hnm q0 hq0
        have hxpos : qLt qZero x := qLt_of_qLe_of_qLt qZero q0 x hq0nn hqx
        exact Or.inl ⟨x, hx, hxpos, (qLt_congr hqeq (qEq_refl x)).mpr hxpos⟩

/-- The positive part of the negation of a positive cut is the rational zero. -/
theorem qb1_cPosPart_cNeg_of_pos (b : Cut) (_hb : IsCut b) (hpb : cLt zero b) :
    cEq (cPosPart (cNeg b)) (ofRat qZero) := by
  obtain ⟨q0, hq0, hn0⟩ := hpb
  have hq0nn : qLe qZero q0 := bt2_qLe_of_not_lt hn0
  have hnq0 : qLe (qNeg q0) qZero := by
    simp only [qLe, qNeg, qZero, Int.natCast_one, Int.neg_mul, Int.one_mul, Int.zero_mul,
      Int.mul_zero] at hq0nn ⊢
    omega
  intro q
  constructor
  · rintro (⟨x, ⟨r, hup, hxr⟩, hx0, _⟩ | hqneg)
    · have hqr : qLt q0 r := hup q0 hq0
      have hneg : qLt (qNeg r) (qNeg q0) := by
        simp only [qLt, qNeg, Int.neg_mul] at hqr ⊢
        omega
      have hxneg : qLt x (qNeg q0) := qLt_trans _ _ _ hxr hneg
      exact absurd (qLt_trans qZero x (qNeg q0) hx0 hxneg) (bt2m_not_qLt_of_qLe hnq0)
    · exact hqneg
  · intro hq
    exact Or.inr hq

/-- The product of two positive shares is positive. -/
theorem qb1_qMul_pos {a b : RatV3} (ha : qLt qZero a) (hb : qLt qZero b) :
    qLt qZero (qMul a b) := by
  have h := qb1_qMul_lt_mul_right qZero a b ha hb
  have hz : qEq (qMul qZero b) qZero := qEq_trans (qMul_comm qZero b) (qMul_zero b)
  exact (qLt_congr hz (qEq_refl (qMul a b))).mp h

/-- A product with a positive rational factor is the product in the
non-negative quadrant: the two negative quadrants collapse to the rational zero. -/
theorem qb1_cMul_pos_eq (r : RatV3) (hr : qLt qZero r) (b : Cut) (hb : IsCut b)
    (hpb : cLt zero b) : cEq (cMul (ofRat r) b) (cMulNonneg (ofRat r) b) := by
  have hpa : cEq (cPosPart (ofRat r)) (ofRat r) := bt2m_cPosPart_ofRat_pos hr
  have hna : cEq (cPosPart (cNeg (ofRat r))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2m_cPosPart_congr (bt2m_cNeg_ofRat r))
      (bt2m_cPosPart_ofRat_nonpos (p := qNeg r) (fun hgt =>
        absurd (qLt_trans _ _ _ hr ((bt2m_qNeg_pos_iff).mp hgt)) (qLt_irrefl qZero)))
  have hpb' : cEq (cPosPart b) b := qb1_cPosPart_of_pos b hb hpb
  have hnb : cEq (cPosPart (cNeg b)) (ofRat qZero) := qb1_cPosPart_cNeg_of_pos b hb hpb
  have e1 : cEq (cMul (ofRat r) b)
      (cAdd (cMulNonneg (ofRat r) b)
        (cAdd (cNeg (cMulNonneg (ofRat r) (ofRat qZero)))
          (cAdd (cNeg (cMulNonneg (ofRat qZero) b))
            (cMulNonneg (ofRat qZero) (ofRat qZero))))) :=
    bt2_cAdd_congr_cEq (bt2_cMulNonneg_congr hpa hpb')
      (bt2_cAdd_congr_cEq (bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr hpa hnb))
        (bt2_cAdd_congr_cEq (bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr hna hpb'))
          (bt2_cMulNonneg_congr hna hnb)))
  have z1 : cEq (cMulNonneg (ofRat r) (ofRat qZero)) (ofRat qZero) :=
    bt2_cMulNonneg_zero_right (ofRat r)
  have z2 : cEq (cNeg (cMulNonneg (ofRat r) (ofRat qZero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq z1) bt2_cNeg_zero_cut
  have z3 : cEq (cMulNonneg (ofRat qZero) b) (ofRat qZero) := bt2_cMulNonneg_zero_left b
  have z4 : cEq (cNeg (cMulNonneg (ofRat qZero) b)) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq z3) bt2_cNeg_zero_cut
  have z5 : cEq (cMulNonneg (ofRat qZero) (ofRat qZero)) (ofRat qZero) :=
    bt2_cMulNonneg_zero_left (ofRat qZero)
  have e2 : cEq (cAdd (cMulNonneg (ofRat r) b)
        (cAdd (cNeg (cMulNonneg (ofRat r) (ofRat qZero)))
          (cAdd (cNeg (cMulNonneg (ofRat qZero) b))
            (cMulNonneg (ofRat qZero) (ofRat qZero)))))
      (cAdd (cMulNonneg (ofRat r) b)
        (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _)
      (bt2_cAdd_congr_cEq z2 (bt2_cAdd_congr_cEq z4 z5))
  have zinner : cEq (cAdd (ofRat qZero) (ofRat qZero)) (ofRat qZero) := bt2_cAdd_zero_self
  have zall : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cAdd_congr_cEq (bt2_cEq_refl _) zinner)
      (qb1_cAdd_zero_left (ofRat qZero) (T_BT_2_2_ofRat_isCut qZero))
  have e3 : cEq (cAdd (cMulNonneg (ofRat r) b)
        (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))))
      (cAdd (cMulNonneg (ofRat r) b) (ofRat qZero)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) zall
  have e4 : cEq (cAdd (cMulNonneg (ofRat r) b) (ofRat qZero)) (cMulNonneg (ofRat r) b) :=
    qb1_cAdd_zero_right (cMulNonneg (ofRat r) b)
      (qb1_cMulNonneg_downward (ofRat r) b) (bt2_cMulNonneg_no_max (ofRat r) b)
  exact bt2_cEq_trans _ _ _ e1 (bt2_cEq_trans _ _ _ e2 (bt2_cEq_trans _ _ _ e3 e4))

/-- A positive product stays below the product of its upper bracket. -/
theorem qb1_cMulNonneg_upper (r Ub U : RatV3) (hr : qLt qZero r) (hu : qLt qZero Ub)
    (b : Cut) (hb : IsCut b) (h1 : cLt b (ofRat Ub)) (hU : qLt (qMul r Ub) U) :
    cLt (cMulNonneg (ofRat r) b) (ofRat U) := by
  obtain ⟨qb, hqb, hnb⟩ := h1
  have hbq : ∀ y, b.L y → qLe y qb :=
    fun y hy => bt2_qLe_of_not_lt (fun hlt => hnb (hb.2.2.2.1 y qb hy hlt))
  have hq0 : qLt qZero (qMul r Ub) := qb1_qMul_pos hr hu
  refine ⟨qMul r Ub, hU, ?_⟩
  intro hmem
  rcases hmem with hneg | ⟨x, y, hx, hy, hx0, hy0, hq⟩
  · exact absurd (qLt_trans (qMul r Ub) qZero (qMul r Ub) hneg hq0) (qLt_irrefl (qMul r Ub))
  · have hyle : qLe y qb := hbq y hy
    have hyU : qLt y Ub := qLt_of_qLe_of_qLt y qb Ub hyle hqb
    have s1 : qLt (qMul x y) (qMul r y) := qb1_qMul_lt_mul_right x r y hx hy0
    have s2 : qLt (qMul r y) (qMul r Ub) :=
      (qLt_congr (qMul_comm y r) (qMul_comm Ub r)).mp (qb1_qMul_lt_mul_right y Ub r hyU hr)
    exact absurd (qLt_trans _ _ _ hq (qLt_trans _ _ _ s1 s2)) (qLt_irrefl (qMul r Ub))

/-- A positive product exceeds the product of its lower bracket. -/
theorem qb1_cMulNonneg_lower (r Lb U : RatV3) (hr : qLt qZero r) (hLb : qLe qZero Lb)
    (b : Cut) (hb : IsCut b) (h1 : cLt (ofRat Lb) b)
    (hU : qLt U (qMul r Lb)) : cLt (ofRat U) (cMulNonneg (ofRat r) b) := by
  obtain ⟨qb, hqb, hnb⟩ := h1
  have hLbq : qLe Lb qb := bt2_qLe_of_not_lt hnb
  have hnm : no_max b := hb.2.2.2.2
  obtain ⟨q1, hq1, hq1gt⟩ := hnm qb hqb
  obtain ⟨y1, hy1, hy1gt⟩ := hnm q1 hq1
  obtain ⟨y2, hy2, hy2gt⟩ := hnm y1 hy1
  have h0qb : qLe qZero qb := qLe_trans qZero Lb qb hLb hLbq
  have h0q1 : qLt qZero q1 := qLt_of_qLe_of_qLt qZero qb q1 h0qb hq1gt
  have hq1y2 : qLt q1 y2 := qLt_trans q1 y1 y2 hy1gt hy2gt
  have hy0 : qLt qZero y2 := qLt_trans qZero q1 y2 h0q1 hq1y2
  have hqby2 : qLt qb y2 := qLt_trans qb q1 y2 hq1gt hq1y2
  have hLby : qLt Lb y2 := qLt_of_qLe_of_qLt Lb qb y2 hLbq hqby2
  have hry : qLt (qMul r Lb) (qMul r y2) :=
    (qLt_congr (qMul_comm Lb r) (qMul_comm y2 r)).mp (qb1_qMul_lt_mul_right Lb y2 r hLby hr)
  refine ⟨qMul r Lb, ?_, fun hlt =>
    absurd (qLt_trans _ _ _ hU hlt) (qLt_irrefl U)⟩
  by_cases hqneg : qLt (qMul r Lb) qZero
  · exact Or.inl hqneg
  · have hqnn : qLe qZero (qMul r Lb) := bt2_qLe_of_not_lt hqneg
    obtain ⟨x', y', hx'r, hy'y, hx'0, hy'0, hfin⟩ :=
      bt2m_density hqnn hy0 hry
    exact Or.inr ⟨x', y', hx'r, hb.2.2.2.1 y2 y' hy2 hy'y, hx'0, hy'0, hfin⟩

/-- The share one and eight hundredths. -/
def qb1_q108c : RatV3 := ⟨108, 100, by decide⟩

/-- The share three and fourteen hundredths. -/
def qb1_q314c : RatV3 := ⟨314, 100, by decide⟩

/-- The share three and fifteen hundredths. -/
def qb1_q315c : RatV3 := ⟨315, 100, by decide⟩

/-! ## T.QB.1.1 — the two certified non-closure brackets -/

theorem T_QB_1_1_bracket : T_QB_1_1_bracket_stmt := by
  unfold T_QB_1_1_bracket_stmt
  have hpi : IsReal piCut := btl11_piCut_isReal
  have htwo : IsCut twoPiCut := T_BT_2_2_cAdd_isCut piCut piCut hpi.1 hpi.1
  have hln : IsReal ln3Cut := bt3a_ln3_isReal
  have hpibr := T_BT_3_2_pi_isReal
  have hlnbr := T_BT_3_1_ln3_bracket
  have hTwoUpp : cLt twoPiCut (ofRat qb1_q630c) := by
    have hsum := qb1_cLt_cAdd_right qb1_q315c qb1_q315c piCut piCut hpi.1 hpi.1
      hpibr.2.2 hpibr.2.2
    exact qb1_cLt_congr_right
      (bt2m_ofRat_congr (by dsimp only [qEq, qAdd, qb1_q315c, qb1_q630c]; omega)) hsum
  have hTwoLow : cLt (ofRat qb1_q628c) twoPiCut := by
    have hsum := qb1_cLt_cAdd_left qb1_q314c qb1_q314c piCut piCut hpi.1 hpi.1
      hpibr.2.1 hpibr.2.1
    exact qb1_cLt_congr_left
      (bt2m_ofRat_congr (by dsimp only [qEq, qAdd, qb1_q314c, qb1_q628c]; omega)) hsum
  have hTwoPos : cLt zero twoPiCut :=
    qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) (T_BT_2_2_ofRat_isCut qb1_q628c)
      (T_BT_2_2_ofRat_lt qZero qb1_q628c (by decide)) hTwoLow
  have below : ∀ (r Ub U : RatV3) (hr : qLt qZero r) (hu : qLt qZero Ub),
      cLt twoPiCut (ofRat Ub) → qLt (qMul r Ub) U →
      cLt (cMul (ofRat r) twoPiCut) (ofRat U) := by
    intro r Ub U hr hu hbnd hU
    have hp : cLt (cMulNonneg (ofRat r) twoPiCut) (ofRat U) :=
      qb1_cMulNonneg_upper r Ub U hr hu twoPiCut htwo hbnd hU
    exact qb1_cLt_congr_left
      (fun q => (qb1_cMul_pos_eq r hr twoPiCut htwo hTwoPos q).symm) hp
  have above : ∀ (r Lb U : RatV3) (hr : qLt qZero r) (hLb : qLe qZero Lb),
      cLt (ofRat Lb) twoPiCut → qLt U (qMul r Lb) →
      cLt (ofRat U) (cMul (ofRat r) twoPiCut) := by
    intro r Lb U hr hLb hbl hU
    have hp : cLt (ofRat U) (cMulNonneg (ofRat r) twoPiCut) :=
      qb1_cMulNonneg_lower r Lb U hr hLb twoPiCut htwo hbl hU
    exact qb1_cLt_congr_right
      (fun q => (qb1_cMul_pos_eq r hr twoPiCut htwo hTwoPos q).symm) hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have s1 : cLt (cMul (ofRat qSixth) twoPiCut) (ofRat qb1_q108c) :=
      below qSixth qb1_q630c qb1_q108c (by decide) (by decide) hTwoUpp (by decide)
    have s2 : cLt (ofRat qb1_q108c) (ofRat qb1_q109c) := T_BT_2_2_ofRat_lt qb1_q108c qb1_q109c (by decide)
    have hcut : IsCut (cMul (ofRat qSixth) twoPiCut) :=
      T_BT_2_2_cMul_isCut _ _ (T_BT_2_2_ofRat_isCut qSixth) htwo
    exact qb1_cLt_trans hcut (T_BT_2_2_ofRat_isCut qb1_q108c) s1
      (qb1_cLt_trans (T_BT_2_2_ofRat_isCut qb1_q108c)
        (T_BT_2_2_ofRat_isCut qb1_q109c) s2 hlnbr.1)
  · have s1 : cLt (ofRat qb1_q110c) (cMul (ofRat qFifth) twoPiCut) :=
      above qFifth qb1_q628c qb1_q110c (by decide) (by decide) hTwoLow (by decide)
    exact qb1_cLt_trans hln.1 (T_BT_2_2_ofRat_isCut qb1_q110c) hlnbr.2 s1
  · have s1 : cLt (cMul (ofRat q17c) twoPiCut) (ofRat qb1_q108c) :=
      below q17c qb1_q630c qb1_q108c (by decide) (by decide) hTwoUpp (by decide)
    have s2 : cLt (ofRat qb1_q108c) (ofRat qb1_q109c) := T_BT_2_2_ofRat_lt qb1_q108c qb1_q109c (by decide)
    have hcut : IsCut (cMul (ofRat q17c) twoPiCut) :=
      T_BT_2_2_cMul_isCut _ _ (T_BT_2_2_ofRat_isCut q17c) htwo
    exact qb1_cLt_trans hcut (T_BT_2_2_ofRat_isCut qb1_q108c) s1
      (qb1_cLt_trans (T_BT_2_2_ofRat_isCut qb1_q108c)
        (T_BT_2_2_ofRat_isCut qb1_q109c) s2 hlnbr.1)
  · have s1 : cLt (ofRat qb1_q110c) (cMul (ofRat q18c) twoPiCut) :=
      above q18c qb1_q628c qb1_q110c (by decide) (by decide) hTwoLow (by decide)
    exact qb1_cLt_trans hln.1 (T_BT_2_2_ofRat_isCut qb1_q110c) hlnbr.2 s1

/-! ## The doubling of a positive cut -/

/-- The rational cut is located. -/
theorem qb1_ofRat_located (r : RatV3) : Located (ofRat r) := by
  intro p q hpq
  by_cases hp : qLt p r
  · exact Or.inl hp
  · refine Or.inr ?_
    intro hq
    have hrp : qLe r p := bt2_qLe_of_not_lt hp
    have hlt : qLt q p := qLt_of_qLt_of_qLe q r p hq hrp
    exact absurd (qLt_trans p q p hpq hlt) (qLt_irrefl p)

/-- The rational cut is a located real. -/
theorem qb1_ofRat_isReal (r : RatV3) : IsReal (ofRat r) :=
  ⟨T_BT_2_2_ofRat_isCut r, qb1_ofRat_located r⟩

/-- A positive share times the rational two is positive. -/
theorem qb1_qLt_zero_of_mul_two {m : RatV3} (h : qLt qZero (qMul qTwo m)) :
    qLt qZero m := by
  simp only [qLt, qMul, qTwo, qZero, Int.natCast_one, Int.one_mul, Int.zero_mul] at h ⊢
  omega

/-- Twice a positive cut is the share two times the cut. -/
theorem qb1_cAdd_self_eq_mul_two (a : Cut) (ha : IsCut a) (hpos : cLt zero a) :
    cEq (cAdd a a) (cMul (ofRat qTwo) a) := by
  obtain ⟨p0, hp0, hnp0⟩ := hpos
  have hp0nn : qLe qZero p0 := bt2_qLe_of_not_lt hnp0
  have hred : cEq (cMul (ofRat qTwo) a) (cMulNonneg (ofRat qTwo) a) :=
    qb1_cMul_pos_eq qTwo (by decide) a ha ⟨p0, hp0, hnp0⟩
  have hnm : no_max a := ha.2.2.2.2
  have hdown : downward a := ha.2.2.2.1
  have hmain : cEq (cAdd a a) (cMulNonneg (ofRat qTwo) a) := by
    intro q
    constructor
    · rintro ⟨x, y, hx, hy, hq⟩
      by_cases hqneg : qLt q qZero
      · exact Or.inl hqneg
      · have hqnn : qLe qZero q := bt2_qLe_of_not_lt hqneg
        by_cases hxy : qLe x y
        · have hb : qLt q (qAdd y y) :=
            qLt_of_qLt_of_qLe q (qAdd x y) (qAdd y y) hq (qAdd_qLe x y y hxy)
          have hq2m : qLt q (qMul qTwo y) := (qLt_congr (qEq_refl q) (qb1_add_self y)).mp hb
          have hypos : qLt qZero y :=
            qb1_qLt_zero_of_mul_two (qLt_of_qLe_of_qLt qZero q (qMul qTwo y) hqnn hq2m)
          obtain ⟨t, z, ht, hzy, ht0, hz0, hqz⟩ := bt2m_density hqnn hypos hq2m
          exact Or.inr ⟨t, z, ht, hdown y z hy hzy, ht0, hz0, hqz⟩
        · have hyx : qLt y x := by
            simp only [qLe, qLt] at hxy ⊢
            omega
          have hb : qLt q (qAdd x x) :=
            qLt_of_qLt_of_qLe q (qAdd x y) (qAdd x x) hq
              ((qLe_congr (qAdd_comm x y) (qEq_refl (qAdd x x))).mpr (qAdd_qLe y x x (qLe_of_qLt y x hyx)))
          have hq2m : qLt q (qMul qTwo x) := (qLt_congr (qEq_refl q) (qb1_add_self x)).mp hb
          have hxpos : qLt qZero x :=
            qb1_qLt_zero_of_mul_two (qLt_of_qLe_of_qLt qZero q (qMul qTwo x) hqnn hq2m)
          obtain ⟨t, z, ht, hzx, ht0, hz0, hqz⟩ := bt2m_density hqnn hxpos hq2m
          exact Or.inr ⟨t, z, ht, hdown x z hx hzx, ht0, hz0, hqz⟩
    · rintro (hneg | ⟨t, y, ht, hy, ht0, hy0, hqty⟩)
      · exact ⟨p0, p0, hp0, hp0, qLt_of_qLt_of_qLe q qZero (qAdd p0 p0) hneg
          (qAdd_nonneg hp0nn hp0nn)⟩
      · obtain ⟨m, hm, hym⟩ := hnm y hy
        have h2y : qLt (qMul qTwo y) (qMul qTwo m) :=
          (qLt_congr (qMul_comm y qTwo) (qMul_comm m qTwo)).mp
            (qb1_qMul_lt_mul_right y m qTwo hym (by decide))
        have hty : qLt (qMul t y) (qMul qTwo y) := qb1_qMul_lt_mul_right t qTwo y ht hy0
        have hchain : qLt q (qMul qTwo m) :=
          qLt_trans q (qMul t y) (qMul qTwo m) hqty (qLt_trans _ _ _ hty h2y)
        exact ⟨m, m, hm, hm, (qLt_congr (qEq_refl q) (qEq_symm (qb1_add_self m))).mp hchain⟩
  exact bt2_cEq_trans _ _ _ hmain (fun q => (hred q).symm)

/-! ## T.QB.1.1 — the minimum-uncertainty relation -/

/-- Two pi is positive. -/
theorem qb1_twoPi_pos : cLt zero twoPiCut := by
  have hpibr := T_BT_3_2_pi_isReal
  have hpi : IsReal piCut := btl11_piCut_isReal
  have hsum := qb1_cLt_cAdd_left qb1_q314c qb1_q314c piCut piCut hpi.1 hpi.1
    hpibr.2.1 hpibr.2.1
  have hTwoLow : cLt (ofRat qb1_q628c) twoPiCut :=
    qb1_cLt_congr_left
      (bt2m_ofRat_congr (by dsimp only [qEq, qAdd, qb1_q314c, qb1_q628c]; omega)) hsum
  exact qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) (T_BT_2_2_ofRat_isCut qb1_q628c)
    (T_BT_2_2_ofRat_lt qZero qb1_q628c (by decide)) hTwoLow

/-- The logarithm of three is positive. -/
theorem qb1_ln3_pos : cLt zero ln3Cut :=
  qb1_cLt_trans (T_BT_2_2_ofRat_isCut qZero) (T_BT_2_2_ofRat_isCut qb1_q109c)
    (T_BT_2_2_ofRat_lt qZero qb1_q109c (by decide)) (T_BT_3_1_ln3_bracket.1)

/-- Four pi is positive. -/
theorem qb1_fourPi_pos (htwo : IsReal twoPiCut) : cLt zero fourPiCut := by
  have hsum := qb1_cLt_cAdd_left qZero qZero twoPiCut twoPiCut htwo.1 htwo.1
    qb1_twoPi_pos qb1_twoPi_pos
  exact qb1_cLt_congr_left
    (bt2m_ofRat_congr (by decide : qEq (qAdd qZero qZero) qZero)) hsum

/-- The half of a cut absorbs the rational two in front of it. -/
theorem qb1_half_absorb (c : Cut) (hc : IsReal c) :
    cEq (cMul (ofRat qHalf) (cMul (ofRat qTwo) c)) c := by
  have hhalfR : IsReal (ofRat qHalf) := qb1_ofRat_isReal qHalf
  have htwoR : IsReal (ofRat qTwo) := qb1_ofRat_isReal qTwo
  have f1 : cEq (cMul (ofRat qHalf) (cMul (ofRat qTwo) c)) (cMul (ofRat qHalf) (cMul (ofRat qTwo) c)) :=
    bt2_cEq_refl _
  have f2 : cEq (cMul (ofRat qHalf) (cMul (ofRat qTwo) c))
      (cMul (cMul (ofRat qHalf) (ofRat qTwo)) c) :=
    T_BT_2_2_cEq_symm _ _ (T_BT_2_2_cMul_assoc (ofRat qHalf) (ofRat qTwo) c hhalfR htwoR hc)
  have f3 : cEq (cMul (cMul (ofRat qHalf) (ofRat qTwo)) c) (cMul (ofRat (qMul qHalf qTwo)) c) :=
    bt2n_cMul_congr _ _ _ _
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_mul qHalf qTwo)) (bt2_cEq_refl c)
  have f4 : cEq (cMul (ofRat (qMul qHalf qTwo)) c) (cMul (ofRat qOne) c) :=
    bt2n_cMul_congr _ _ _ _
      (bt2m_ofRat_congr (by decide : qEq (qMul qHalf qTwo) qOne)) (bt2_cEq_refl c)
  have f5 : cEq (cMul (ofRat qOne) c) (cMul one c) :=
    bt2n_cMul_congr _ _ _ _ (T_BT_2_2_ofRat_one) (bt2_cEq_refl c)
  have f6 : cEq (cMul one c) c :=
    bt2_cEq_trans _ _ _ (T_BT_2_2_cMul_comm one c) (T_BT_2_2_cMul_one c hc)
  exact bt2_cEq_trans _ _ _ f2 (bt2_cEq_trans _ _ _ f3
    (bt2_cEq_trans _ _ _ f4 (bt2_cEq_trans _ _ _ f5 f6)))

theorem T_QB_1_1_minunc : T_QB_1_1_minunc_stmt := by
  unfold T_QB_1_1_minunc_stmt
  intro u hu
  have hpi : IsReal piCut := btl11_piCut_isReal
  have htwoR : IsReal twoPiCut := qb1_cAdd_isReal piCut hpi
  have hlnR : IsReal ln3Cut := bt3a_ln3_isReal
  have hfourR : IsReal fourPiCut := qb1_cAdd_isReal twoPiCut htwoR
  have hhalfR : IsReal (ofRat qHalf) := qb1_ofRat_isReal qHalf
  have htwoR' : IsReal (ofRat qTwo) := qb1_ofRat_isReal qTwo
  have hfour : cEq fourPiCut (cMul (ofRat qTwo) twoPiCut) :=
    qb1_cAdd_self_eq_mul_two twoPiCut htwoR.1 qb1_twoPi_pos
  have hact : cEq hActionCut (cMul (ofRat qTwo) ln3Cut) :=
    qb1_cAdd_self_eq_mul_two ln3Cut hlnR.1 qb1_ln3_pos
  have hhalfFour : cEq (cMul (ofRat qHalf) fourPiCut) twoPiCut :=
    bt2_cEq_trans _ _ _
      (bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) hfour)
      (qb1_half_absorb twoPiCut htwoR)
  have hhalfAct : cEq (cMul (ofRat qHalf) hActionCut) ln3Cut :=
    bt2_cEq_trans _ _ _
      (bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) hact)
      (qb1_half_absorb ln3Cut hlnR)
  constructor
  · intro hmin
    have a1 : cEq (cMul twoPiCut u) (cMul (cMul (ofRat qHalf) fourPiCut) u) :=
      bt2n_cMul_congr _ _ _ _ (T_BT_2_2_cEq_symm _ _ hhalfFour) (bt2_cEq_refl u)
    have b1 : cEq (cMul (cMul (ofRat qHalf) fourPiCut) u)
        (cMul (ofRat qHalf) (cMul fourPiCut u)) :=
      T_BT_2_2_cMul_assoc (ofRat qHalf) fourPiCut u hhalfR hfourR hu
    have c1 : cEq (cMul (ofRat qHalf) (cMul fourPiCut u)) (cMul (ofRat qHalf) hActionCut) :=
      bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) hmin
    exact bt2_cEq_trans _ _ _ a1 (bt2_cEq_trans _ _ _ b1 (bt2_cEq_trans _ _ _ c1 hhalfAct))
  · intro heq
    have s1 : cEq (cMul fourPiCut u) (cMul (cMul (ofRat qTwo) twoPiCut) u) :=
      bt2n_cMul_congr _ _ _ _ hfour (bt2_cEq_refl u)
    have s2 : cEq (cMul (cMul (ofRat qTwo) twoPiCut) u)
        (cMul (ofRat qTwo) (cMul twoPiCut u)) :=
      T_BT_2_2_cMul_assoc (ofRat qTwo) twoPiCut u htwoR' htwoR hu
    have s3 : cEq (cMul (ofRat qTwo) (cMul twoPiCut u)) (cMul (ofRat qTwo) ln3Cut) :=
      bt2n_cMul_congr _ _ _ _ (bt2_cEq_refl _) heq
    exact bt2_cEq_trans _ _ _ s1 (bt2_cEq_trans _ _ _ s2 (bt2_cEq_trans _ _ _ s3
      (T_BT_2_2_cEq_symm _ _ hact)))

end QB1

end Qubiticks