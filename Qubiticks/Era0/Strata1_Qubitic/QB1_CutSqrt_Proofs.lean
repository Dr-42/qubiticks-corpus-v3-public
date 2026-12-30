import Qubiticks.Era0.Strata1_Qubitic.QB1_CutSqrt_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB1_RatSquare_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_Complex_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

open Qubiticks
open Qubiticks.QB1
open Qubiticks.QB1RatSq
namespace Qubiticks.QB1CutSqrt

theorem cPosPart_eq_of_nonneg (a : Cut) (ha : IsCut a) (ha0 : cLe zero a) :
    cEq (cPosPart a) a := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, hqx⟩ | hqneg)
    · exact ha.2.2.2.1 x q hx hqx
    · exact ha0 q hqneg
  · intro hq
    by_cases hqneg : qLt q qZero
    · exact Or.inr hqneg
    · have hqnn : qLe qZero q := bt2_qLe_of_not_lt hqneg
      obtain ⟨x, hx, hqx⟩ := ha.2.2.2.2 q hq
      have hxpos : qLt qZero x := qLt_of_qLe_of_qLt qZero q x hqnn hqx
      exact Or.inl ⟨x, hx, hxpos, hqx⟩

theorem cPosPart_cNeg_eq_zero_of_nonneg (a : Cut) (_ha : IsCut a) (ha0 : cLe zero a) :
    cEq (cPosPart (cNeg a)) (ofRat qZero) := by
  intro q
  constructor
  · rintro (⟨x, hx, hx0, _⟩ | hqneg)
    · rcases hx with ⟨r, hr, hxr⟩
      have hrneg : qLt r qZero := by
        -- x > 0 and x < -r imply r < 0
        have hxpos : qLt qZero x := hx0
        have hxneg : qLt x (qNeg r) := hxr
        have hx_neg : qLt qZero (qNeg r) := qLt_trans qZero x (qNeg r) hxpos hxneg
        exact bt2m_qNeg_pos_iff.mp hx_neg
      obtain ⟨s, hrs, hs0⟩ := bt2n_qLt_dense r qZero hrneg
      have hsA : a.L s := ha0 s hs0
      exfalso
      exact bt2m_not_qLt_of_qLe (qLe_of_qLt r s hrs) (hr s hsA)
    · exact hqneg
  · intro hq
    exact Or.inr hq

theorem cMul_nonneg_eq (a b : Cut) (ha : IsCut a) (hb : IsCut b)
    (ha0 : cLe zero a) (hb0 : cLe zero b) :
    cEq (cMul a b) (cMulNonneg a b) := by
  have hpa : cEq (cPosPart a) a := cPosPart_eq_of_nonneg a ha ha0
  have hna : cEq (cPosPart (cNeg a)) (ofRat qZero) :=
    cPosPart_cNeg_eq_zero_of_nonneg a ha ha0
  have hpb : cEq (cPosPart b) b := cPosPart_eq_of_nonneg b hb hb0
  have hnb : cEq (cPosPart (cNeg b)) (ofRat qZero) :=
    cPosPart_cNeg_eq_zero_of_nonneg b hb hb0
  have e1 : cEq (cMul a b)
      (cAdd (cMulNonneg a b)
        (cAdd (cNeg (cMulNonneg a (ofRat qZero)))
          (cAdd (cNeg (cMulNonneg (ofRat qZero) b))
            (cMulNonneg (ofRat qZero) (ofRat qZero))))) :=
    bt2_cAdd_congr_cEq (bt2_cMulNonneg_congr hpa hpb)
      (bt2_cAdd_congr_cEq (bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr hpa hnb))
        (bt2_cAdd_congr_cEq (bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr hna hpb))
          (bt2_cMulNonneg_congr hna hnb)))
  have z1 : cEq (cMulNonneg a (ofRat qZero)) (ofRat qZero) :=
    bt2_cMulNonneg_zero_right a
  have z2 : cEq (cNeg (cMulNonneg a (ofRat qZero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq z1) bt2_cNeg_zero_cut
  have z3 : cEq (cMulNonneg (ofRat qZero) b) (ofRat qZero) :=
    bt2_cMulNonneg_zero_left b
  have z4 : cEq (cNeg (cMulNonneg (ofRat qZero) b)) (ofRat qZero) :=
    bt2_cEq_trans _ _ _ (bt2_cNeg_congr_cEq z3) bt2_cNeg_zero_cut
  have z5 : cEq (cMulNonneg (ofRat qZero) (ofRat qZero)) (ofRat qZero) :=
    bt2_cMulNonneg_zero_left (ofRat qZero)
  have e2 : cEq (cAdd (cMulNonneg a b)
        (cAdd (cNeg (cMulNonneg a (ofRat qZero)))
          (cAdd (cNeg (cMulNonneg (ofRat qZero) b))
            (cMulNonneg (ofRat qZero) (ofRat qZero)))))
      (cAdd (cMulNonneg a b)
        (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero)))) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _)
      (bt2_cAdd_congr_cEq z2 (bt2_cAdd_congr_cEq z4 z5))
  have zinner : cEq (cAdd (ofRat qZero) (ofRat qZero)) (ofRat qZero) := bt2_cAdd_zero_self
  have zall : cEq (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))) (ofRat qZero) :=
    bt2_cEq_trans _ _ _
      (bt2_cAdd_congr_cEq (bt2_cEq_refl _) zinner)
      (qb1_cAdd_zero_left (ofRat qZero) (T_BT_2_2_ofRat_isCut qZero))
  have e3 : cEq (cAdd (cMulNonneg a b)
        (cAdd (ofRat qZero) (cAdd (ofRat qZero) (ofRat qZero))))
      (cAdd (cMulNonneg a b) (ofRat qZero)) :=
    bt2_cAdd_congr_cEq (bt2_cEq_refl _) zall
  have e4 : cEq (cAdd (cMulNonneg a b) (ofRat qZero)) (cMulNonneg a b) :=
    qb1_cAdd_zero_right (cMulNonneg a b)
      (qb1_cMulNonneg_downward a b) (bt2_cMulNonneg_no_max a b)
  exact bt2_cEq_trans _ _ _ e1 (bt2_cEq_trans _ _ _ e2 (bt2_cEq_trans _ _ _ e3 e4))


theorem qLt_of_mem_of_not_mem {A : Cut} (hA : IsCut A) {x q : RatV3}
    (hx : A.L x) (hqnot : ¬ A.L q) : qLt x q := by
  by_cases hlt : qLt x q
  · exact hlt
  · have hle : qLe q x := bt2_qLe_of_not_lt hlt
    by_cases hqx : qLt q x
    · exact False.elim (hqnot (hA.2.2.2.1 x q hx hqx))
    · have hqe : qEq q x := by
        dsimp only [qLe, qLt, qEq] at hle hqx ⊢
        omega
      exact False.elim (hqnot ((hA.1 q x hqe).mpr hx))

theorem exists_pos_of_cLt_of_nonneg {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (h : cLt A B) :
    ∃ q, qLt qZero q ∧ B.L q ∧ ¬ A.L q := by
  rcases h with ⟨q0, hq0B, hq0notA⟩
  have hq0notneg : ¬ qLt q0 qZero := fun hneg => hq0notA (hA0 q0 hneg)
  have hq0nn : qLe qZero q0 := bt2n_qLe_of_not_qLt q0 qZero hq0notneg
  by_cases hpos : qLt qZero q0
  · exact ⟨q0, hpos, hq0B, hq0notA⟩
  · obtain ⟨q1, hq1B, hq1gt⟩ := hB.2.2.2.2 q0 hq0B
    have hq1pos : qLt qZero q1 := qLt_of_qLe_of_qLt qZero q0 q1 hq0nn hq1gt
    have hq1notA : ¬ A.L q1 := fun hmem =>
      hq0notA (hA.2.2.2.1 q1 q0 hmem hq1gt)
    exact ⟨q1, hq1pos, hq1B, hq1notA⟩

theorem cLt_sq_of_cLt {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (hB0 : cLe zero B) (h : cLt A B) :
    cLt (cMul A A) (cMul B B) := by
  have hAEq : cEq (cMul A A) (cMulNonneg A A) := cMul_nonneg_eq A A hA hA hA0 hA0
  have hBEq : cEq (cMul B B) (cMulNonneg B B) := cMul_nonneg_eq B B hB hB hB0 hB0
  have hC : cLt (cMulNonneg A A) (cMulNonneg B B) := by
    obtain ⟨q, hqpos, hqB, hqnotA⟩ := exists_pos_of_cLt_of_nonneg hA hB hA0 h
    have hAupper : ∀ x, A.L x → qLt x q := fun x hx => qLt_of_mem_of_not_mem hA hx hqnotA
    obtain ⟨s, hsB, hqs⟩ := hB.2.2.2.2 q hqB
    have hs0 : qLt qZero s := qLt_trans qZero q s hqpos hqs
    have hq2 : qLt qZero (qMul q q) := qb1_qMul_pos hqpos hqpos
    have hmemB : (cMulNonneg B B).L (qMul q q) := by
      refine Or.inr ⟨q, s, hqB, hsB, hqpos, hs0, ?_⟩
      have h' : qLt (qMul q q) (qMul s q) := bt2_qMul_lt_mul_right_pos hqs hqpos
      exact (qLt_congr (qEq_refl _) (qMul_comm s q)).mp h'
    have hnotA : ¬ (cMulNonneg A A).L (qMul q q) := by
      intro hmem
      rcases hmem with hneg | ⟨x, y, hxA, hyA, hx0, hy0, hqxy⟩
      · exfalso
        exact bt2m_not_qLt_of_qLe (qLe_of_qLt qZero (qMul q q) hq2) hneg
      · have hxq : qLt x q := hAupper x hxA
        have hyq : qLt y q := hAupper y hyA
        have h1 : qLt (qMul x y) (qMul q y) := bt2_qMul_lt_mul_right_pos hxq hy0
        have h2' : qLt (qMul y q) (qMul q q) := bt2_qMul_lt_mul_right_pos hyq hqpos
        have h2 : qLt (qMul q y) (qMul q q) :=
          (qLt_congr (qMul_comm q y) (qEq_refl _)).mpr h2'
        have hxy_lt : qLt (qMul x y) (qMul q q) := qLt_trans _ _ _ h1 h2
        exfalso
        exact bt2m_not_qLt_of_qLe (qLe_of_qLt (qMul x y) (qMul q q) hxy_lt) hqxy
    exact ⟨qMul q q, hmemB, hnotA⟩
  have h1 : cLt (cMul A A) (cMulNonneg B B) :=
    qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hAEq) hC
  exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hBEq) h1

theorem cLt_of_sq_lt {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (hB0 : cLe zero B)
    (h : cLt (cMul A A) (cMul B B)) : cLt A B := by
  have hAEq : cEq (cMul A A) (cMulNonneg A A) := cMul_nonneg_eq A A hA hA hA0 hA0
  have hBEq : cEq (cMul B B) (cMulNonneg B B) := cMul_nonneg_eq B B hB hB hB0 hB0
  have hC : cLt (cMulNonneg A A) (cMulNonneg B B) := by
    have h1 : cLt (cMulNonneg A A) (cMul B B) := qb1_cLt_congr_left hAEq h
    exact qb1_cLt_congr_right hBEq h1
  rcases hC with ⟨q, hqB2, hqnotA2⟩
  have hqnn : qLe qZero q := by
    have hn : ¬ qLt q qZero := fun hneg => hqnotA2 (Or.inl hneg)
    exact bt2n_qLe_of_not_qLt q qZero hn
  rcases hqB2 with hqneg | ⟨x, y, hxB, hyB, hx0, hy0, hqxy⟩
  · exfalso
    exact bt2m_not_qLt_of_qLe hqnn hqneg
  · obtain ⟨e, heB, hxe, hye⟩ : ∃ e, B.L e ∧ qLt x e ∧ qLt y e := by
      obtain ⟨e1, he1, hx1⟩ := hB.2.2.2.2 x hxB
      by_cases hy1 : qLt y e1
      · exact ⟨e1, he1, hx1, hy1⟩
      · have he1y : qLe e1 y := bt2_qLe_of_not_lt hy1
        obtain ⟨e2, he2, hy2⟩ := hB.2.2.2.2 y hyB
        have he12 : qLt e1 e2 := qLt_of_qLe_of_qLt e1 y e2 he1y hy2
        exact ⟨e2, he2, qLt_trans x e1 e2 hx1 he12, hy2⟩
    have he0 : qLt qZero e := qLt_trans qZero y e hy0 hye
    have h1 : qLt (qMul x y) (qMul e y) := bt2_qMul_lt_mul_right_pos hxe hy0
    have h2' : qLt (qMul y e) (qMul e e) := bt2_qMul_lt_mul_right_pos hye he0
    have h2 : qLt (qMul e y) (qMul e e) :=
      (qLt_congr (qMul_comm e y) (qEq_refl _)).mpr h2'
    have hq_e2 : qLt q (qMul e e) :=
      qLt_trans q (qMul x y) (qMul e e) hqxy (qLt_trans _ _ _ h1 h2)
    have heNotA : ¬ A.L e := fun heA => by
      have hmem : (cMulNonneg A A).L q :=
        Or.inr ⟨e, e, heA, heA, he0, he0, hq_e2⟩
      exact hqnotA2 hmem
    exact ⟨e, heB, heNotA⟩

theorem cLe_of_sq_eq {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (hB0 : cLe zero B)
    (h : cEq (cMul A A) (cMul B B)) : cLe A B := by
  have hAEq : cEq (cMul A A) (cMulNonneg A A) := cMul_nonneg_eq A A hA hA hA0 hA0
  have hBEq : cEq (cMul B B) (cMulNonneg B B) := cMul_nonneg_eq B B hB hB hB0 hB0
  have hC : cEq (cMulNonneg A A) (cMulNonneg B B) := by
    have h1 : cEq (cMulNonneg A A) (cMul B B) :=
      T_BT_2_2_cEq_trans _ _ _ (T_BT_2_2_cEq_symm _ _ hAEq) h
    exact T_BT_2_2_cEq_trans _ _ _ h1 hBEq
  intro q hqA
  by_cases hqneg : qLt q qZero
  · exact hB0 q hqneg
  · have hqnn : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hqneg
    have hq2A : (cMulNonneg A A).L (qMul q q) := by
      obtain ⟨s, hsA, hqs⟩ := hA.2.2.2.2 q hqA
      by_cases hqpos : qLt qZero q
      · refine Or.inr ⟨q, s, hqA, hsA, hqpos, qLt_trans qZero q s hqpos hqs, ?_⟩
        have h' : qLt (qMul q q) (qMul s q) := bt2_qMul_lt_mul_right_pos hqs hqpos
        exact (qLt_congr (qEq_refl _) (qMul_comm s q)).mp h'
      · have hq0 : qEq q qZero := by
          have hle0 : qLe q qZero := bt2_qLe_of_not_lt hqpos
          dsimp only [qLe, qEq, qLt, qZero] at hqnn hle0 ⊢
          omega
        have hs0 : qLt qZero s := qLt_of_qLe_of_qLt qZero q s hqnn hqs
        have hq2zero : qEq (qMul q q) qZero := by
          have h1 : qEq (qMul q q) (qMul qZero qZero) := qEq_congr_mul hq0 hq0
          exact qEq_trans h1 (qMul_zero qZero)
        have hss : qLt qZero (qMul s s) := qb1_qMul_pos hs0 hs0
        have hq2s : qLt (qMul q q) (qMul s s) :=
          (qLt_congr hq2zero (qEq_refl (qMul s s))).mpr hss
        exact Or.inr ⟨s, s, hsA, hsA, hs0, hs0, hq2s⟩
    have hq2B : (cMulNonneg B B).L (qMul q q) := (hC (qMul q q)).mp hq2A
    rcases hq2B with hqneg2 | ⟨x, y, hxB, hyB, hx0, hy0, hqxy⟩
    · exfalso
      have hq2nn : qLe qZero (qMul q q) := bt2m_qLe_mul_nonneg hqnn hqnn
      exact bt2m_not_qLt_of_qLe hq2nn hqneg2
    · by_cases hqx : qLt q x
      · exact hB.2.2.2.1 x q hxB hqx
      · by_cases hqy : qLt q y
        · exact hB.2.2.2.1 y q hyB hqy
        · have hxq : qLe x q := bt2_qLe_of_not_lt hqx
          have hyq : qLe y q := bt2_qLe_of_not_lt hqy
          have hprod : qLe (qMul x y) (qMul q q) :=
            bt2m_prod_bound hqnn hxq (qLe_of_qLt qZero y hy0) hyq
          exfalso
          exact bt2m_not_qLt_of_qLe hprod hqxy

theorem cEq_of_sq_eq {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (hB0 : cLe zero B)
    (h : cEq (cMul A A) (cMul B B)) : cEq A B := by
  have hleAB : cLe A B := cLe_of_sq_eq hA hB hA0 hB0 h
  have hleBA : cLe B A := cLe_of_sq_eq hB hA hB0 hA0 (T_BT_2_2_cEq_symm _ _ h)
  exact fun q => ⟨hleAB q, hleBA q⟩


theorem qSq_lt_of_lt {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b)
    (h : qLt a b) : qLt (qMul a a) (qMul b b) := by
  by_cases hlt : qLt (qMul a a) (qMul b b)
  · exact hlt
  · exfalso
    have hle : qLe (qMul b b) (qMul a a) := bt2_qLe_of_not_lt hlt
    have hba : qLe b a := bt2n_qLe_of_sq_le_sq a b ha hb hle
    exact bt2m_not_qLt_of_qLe hba h

theorem qLt_of_sq_lt {a b : RatV3} (ha : qLe qZero a) (hb : qLe qZero b)
    (h : qLt (qMul a a) (qMul b b)) : qLt a b := by
  by_cases hlt : qLt a b
  · exact hlt
  · exfalso
    have hle : qLe b a := bt2_qLe_of_not_lt hlt
    have hba : qLe (qMul b b) (qMul a a) := bt2m_prod_bound ha hle hb hle
    exact bt2m_not_qLt_of_qLe hba h

theorem sqrtCut_respects (x : Cut) (hx : IsReal x) : respects (sqrtCut x) := by
  intro p q hpq
  have hmove : ∀ a b, qEq a b → (sqrtCut x).L a → (sqrtCut x).L b := by
    intro a b hab ha
    rcases ha with haneg | ⟨hann, hax⟩
    · exact Or.inl ((qLt_congr hab (qEq_refl qZero)).mp haneg)
    · refine Or.inr ⟨(qLe_congr (qEq_refl qZero) hab).mp hann, ?_⟩
      exact (hx.1.1 (qMul a a) (qMul b b) (qEq_congr_mul hab hab)).mp hax
  exact ⟨hmove p q hpq, hmove q p (qEq_symm hpq)⟩

theorem sqrtCut_nonempty (x : Cut) : nonempty (sqrtCut x) :=
  ⟨qNeg qOne, Or.inl (by decide : qLt (qNeg qOne) qZero)⟩

theorem sqrtCut_downward (x : Cut) (hx : IsReal x) : downward (sqrtCut x) := by
  intro q r hq hqr
  rcases hq with hqneg | ⟨hqnn, hqx⟩
  · exact Or.inl (qLt_trans r q qZero hqr hqneg)
  · by_cases hrneg : qLt r qZero
    · exact Or.inl hrneg
    · have hrnn : qLe qZero r := bt2n_qLe_of_not_qLt r qZero hrneg
      have hsq : qLt (qMul r r) (qMul q q) := qSq_lt_of_lt hrnn hqnn hqr
      exact Or.inr ⟨hrnn, hx.1.2.2.2.1 (qMul q q) (qMul r r) hqx hsq⟩

theorem sqrtCut_no_max (x : Cut) (hx : IsReal x) : no_max (sqrtCut x) := by
  intro q hq
  rcases hq with hqneg | ⟨hqnn, hqx⟩
  · exact ⟨bt2n_qMid q qZero, Or.inl (bt2n_qMid_lt_right q qZero hqneg),
      bt2n_qMid_lt_left q qZero hqneg⟩
  · obtain ⟨s, hsx, hqs⟩ := hx.1.2.2.2.2 (qMul q q) hqx
    have hq2nn : qLe qZero (qMul q q) := bt2m_qLe_mul_nonneg hqnn hqnn
    obtain ⟨a, hapos, hqa2, ha2s⟩ := rat_sq_between hq2nn hqs
    have ha0 : qLe qZero a := qLe_of_qLt qZero a hapos
    have hqa : qLt q a := qLt_of_sq_lt hqnn ha0 hqa2
    have ha2x : x.L (qMul a a) := hx.1.2.2.2.1 s (qMul a a) hsx ha2s
    exact ⟨a, Or.inr ⟨ha0, ha2x⟩, hqa⟩

theorem sqrtCut_located (x : Cut) (hx : IsReal x) : Located (sqrtCut x) := by
  intro p q hpq
  by_cases hpneg : qLt p qZero
  · exact Or.inl (Or.inl hpneg)
  · have hpnn : qLe qZero p := bt2n_qLe_of_not_qLt p qZero hpneg
    have hqpos : qLt qZero q := qLt_of_qLe_of_qLt qZero p q hpnn hpq
    have hqnn : qLe qZero q := qLe_of_qLt qZero q hqpos
    have hsq : qLt (qMul p p) (qMul q q) := qSq_lt_of_lt hpnn hqnn hpq
    rcases hx.2 (qMul p p) (qMul q q) hsq with hpx | hnqx
    · exact Or.inl (Or.inr ⟨hpnn, hpx⟩)
    · refine Or.inr (fun hmem => ?_)
      rcases hmem with hqneg | ⟨_, hqx⟩
      · exact hpneg (qLt_trans p q qZero hpq hqneg)
      · exact hnqx hqx

theorem sqrtCut_bounded (x : Cut) (hx : IsReal x) : bounded (sqrtCut x) := by
  obtain ⟨U, hU⟩ := hx.1.2.2.1
  by_cases hUneg : qLt U qZero
  · refine ⟨qZero, ?_⟩
    intro r hr
    rcases hr with hrneg | ⟨hrnn, hrx⟩
    · exact hrneg
    · exfalso
      have hsq : qLe qZero (qMul r r) := bt2n_sq_nonneg r
      exact bt2m_not_qLt_of_qLe hsq (qLt_trans _ _ _ (hU _ hrx) hUneg)
  · have hU0 : qLe qZero U := bt2n_qLe_of_not_qLt U qZero hUneg
    let M : RatV3 := qAdd U qOne
    refine ⟨M, ?_⟩
    intro r hr
    have hUM : qLt U M := bt2n_qAdd_self_lt U qOne (by decide : qLt qZero qOne)
    have hM0 : qLt qZero M := qLt_of_qLe_of_qLt qZero U M hU0 hUM
    rcases hr with hrneg | ⟨hrnn, hrx⟩
    · exact qLt_trans r qZero M hrneg hM0
    · have hsq : qLt (qMul r r) U := hU _ hrx
      have hM1 : qLe qOne M := by
        have h := qAdd_qLe qZero U qOne hU0
        exact bt2m_qLe_congr (qZero_add qOne) (qEq_refl M) h
      have hMM : qLe M (qMul M M) := by
        have h := bt2m_qLe_mul_right hM1 (qLe_of_qLt qZero M hM0)
        have hleft : qEq (qMul qOne M) M :=
          qEq_trans (qMul_comm qOne M) (qMul_one M)
        exact bt2m_qLe_congr hleft (qEq_refl (qMul M M)) h
      have hUMM : qLt U (qMul M M) :=
        qLt_of_qLt_of_qLe U M (qMul M M) hUM hMM
      exact qLt_of_sq_lt hrnn (qLe_of_qLt qZero M hM0)
        (qLt_trans _ _ _ hsq hUMM)

theorem sqrtCut_isCut (x : Cut) (hx : IsReal x) : IsCut (sqrtCut x) :=
  ⟨sqrtCut_respects x hx, sqrtCut_nonempty x, sqrtCut_bounded x hx,
    sqrtCut_downward x hx, sqrtCut_no_max x hx⟩

theorem sqrtCut_isReal (x : Cut) (hx : IsReal x) : IsReal (sqrtCut x) :=
  ⟨sqrtCut_isCut x hx, sqrtCut_located x hx⟩

theorem sqrtCut_nonneg (x : Cut) : cLe zero (sqrtCut x) :=
  fun _ hq => Or.inl hq

theorem sqrtCut_sq (x : Cut) (hx : IsReal x) (hx0 : cLe zero x) :
    cEq (cMul (sqrtCut x) (sqrtCut x)) x := by
  have hS : IsCut (sqrtCut x) := sqrtCut_isCut x hx
  have hS0 : cLe zero (sqrtCut x) := sqrtCut_nonneg x
  have hEq : cEq (cMul (sqrtCut x) (sqrtCut x))
      (cMulNonneg (sqrtCut x) (sqrtCut x)) :=
    cMul_nonneg_eq (sqrtCut x) (sqrtCut x) hS hS hS0 hS0
  have hSub : cEq (cMulNonneg (sqrtCut x) (sqrtCut x)) x := by
    intro q
    constructor
    · intro hq
      rcases hq with hqneg | ⟨a, b, haS, hbS, ha0, hb0, hqab⟩
      · exact hx0 q hqneg
      · have ha2x : x.L (qMul a a) := by
          rcases haS with haneg | ⟨_, ha2x⟩
          · exfalso
            exact bt2m_not_qLt_of_qLe (qLe_of_qLt qZero a ha0) haneg
          · exact ha2x
        have hb2x : x.L (qMul b b) := by
          rcases hbS with hbneg | ⟨_, hb2x⟩
          · exfalso
            exact bt2m_not_qLt_of_qLe (qLe_of_qLt qZero b hb0) hbneg
          · exact hb2x
        by_cases hle : qLe a b
        · have hab : qLe (qMul a b) (qMul b b) :=
            bt2m_qLe_mul_right hle (qLe_of_qLt qZero b hb0)
          have hqlt : qLt q (qMul b b) :=
            qLt_of_qLt_of_qLe q (qMul a b) (qMul b b) hqab hab
          exact hx.1.2.2.2.1 (qMul b b) q hb2x hqlt
        · have hba : qLe b a := by
            dsimp only [qLe] at hle ⊢
            omega
          have h1 : qLe (qMul b a) (qMul a a) :=
            bt2m_qLe_mul_right hba (qLe_of_qLt qZero a ha0)
          have hab : qLe (qMul a b) (qMul a a) :=
            bt2m_qLe_congr (qMul_comm b a) (qEq_refl (qMul a a)) h1
          have hqlt : qLt q (qMul a a) :=
            qLt_of_qLt_of_qLe q (qMul a b) (qMul a a) hqab hab
          exact hx.1.2.2.2.1 (qMul a a) q ha2x hqlt
    · intro hq
      by_cases hqneg : qLt q qZero
      · exact Or.inl hqneg
      · have hqnn : qLe qZero q := bt2n_qLe_of_not_qLt q qZero hqneg
        obtain ⟨r, hrx, hqr⟩ := hx.1.2.2.2.2 q hq
        obtain ⟨a, hapos, hqa2, ha2r⟩ := rat_sq_between hqnn hqr
        have ha0 : qLe qZero a := qLe_of_qLt qZero a hapos
        have ha2x : x.L (qMul a a) := hx.1.2.2.2.1 r (qMul a a) hrx ha2r
        have haS : (sqrtCut x).L a := Or.inr ⟨ha0, ha2x⟩
        exact Or.inr ⟨a, a, haS, haS, hapos, hapos, hqa2⟩
  exact T_BT_2_2_cEq_trans _ _ _ hEq hSub

theorem sqrtCut_pos {x : Cut} (hx : IsReal x) (hxpos : cLt zero x) :
    cLt zero (sqrtCut x) := by
  have hx0 : cLe zero x := by
    intro r hr
    rcases hxpos with ⟨q0, hxq0, hq0notzero⟩
    have hq0nn : qLe qZero q0 := bt2n_qLe_of_not_qLt q0 qZero hq0notzero
    have hrle : qLe r qZero := qLe_of_qLt r qZero hr
    have hrq0 : qLt r q0 := qLt_of_qLt_of_qLe r qZero q0 hr hq0nn
    exact hx.1.2.2.2.1 q0 r hxq0 hrq0
  have hSreal : IsReal (sqrtCut x) := sqrtCut_isReal x hx
  have hS0 : cLe zero (sqrtCut x) := sqrtCut_nonneg x
  have hSsq : cEq (cMul (sqrtCut x) (sqrtCut x)) x := sqrtCut_sq x hx hx0
  have hzeroSq : cEq (cMul zero zero) zero :=
    T_BT_2_2_cMul_zero zero (T_BT_2_2_ofRat_isCut qZero)
  have hsq : cLt (cMul zero zero) (cMul (sqrtCut x) (sqrtCut x)) := by
    have h1 : cLt (cMul zero zero) x :=
      qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hzeroSq) hxpos
    exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hSsq) h1
  have hzeroCut : IsCut zero := T_BT_2_2_ofRat_isCut qZero
  have hzeroNonneg : cLe zero zero := fun q hq => hq
  exact cLt_of_sq_lt hzeroCut hSreal.1 hzeroNonneg hS0 hsq

theorem sqrtCut_le_one {x : Cut} (hx1 : cLe x (ofRat qOne)) :
    cLe (sqrtCut x) (ofRat qOne) := by
  intro q hq
  rcases hq with hqneg | ⟨hqnn, hqx⟩
  · exact qLt_trans q qZero qOne hqneg (by decide : qLt qZero qOne)
  · have hq2one : (ofRat qOne).L (qMul q q) := hx1 _ hqx
    have hq2sq : qLt (qMul q q) (qMul qOne qOne) := by
      have h1 : qEq qOne (qMul qOne qOne) := qEq_symm (qMul_one qOne)
      exact (qLt_congr (qEq_refl (qMul q q)) h1).mp hq2one
    exact qLt_of_sq_lt hqnn (qLe_of_qLt qZero qOne (by decide)) hq2sq

theorem sqrtCut_strict_mono {x y : Cut} (hx : IsReal x) (hy : IsReal y)
    (hx0 : cLe zero x) (hy0 : cLe zero y) (hxy : cLt x y) :
    cLt (sqrtCut x) (sqrtCut y) := by
  have hsx : IsReal (sqrtCut x) := sqrtCut_isReal x hx
  have hsy : IsReal (sqrtCut y) := sqrtCut_isReal y hy
  have hsx0 : cLe zero (sqrtCut x) := sqrtCut_nonneg x
  have hsy0 : cLe zero (sqrtCut y) := sqrtCut_nonneg y
  have hxEq : cEq (cMul (sqrtCut x) (sqrtCut x)) x := sqrtCut_sq x hx hx0
  have hyEq : cEq (cMul (sqrtCut y) (sqrtCut y)) y := sqrtCut_sq y hy hy0
  have hsq : cLt (cMul (sqrtCut x) (sqrtCut x))
      (cMul (sqrtCut y) (sqrtCut y)) := by
    have h1 : cLt (cMul (sqrtCut x) (sqrtCut x)) y :=
      qb1_cLt_congr_left (T_BT_2_2_cEq_symm _ _ hxEq) hxy
    exact qb1_cLt_congr_right (T_BT_2_2_cEq_symm _ _ hyEq) h1
  exact cLt_of_sq_lt hsx.1 hsy.1 hsx0 hsy0 hsq


theorem cLe_of_cLt {A B : Cut} (hA : IsCut A) (hB : IsCut B) (h : cLt A B) : cLe A B := by
  rcases h with ⟨q, hqB, hqnotA⟩
  intro x hxA
  have hxq : qLt x q := qLt_of_mem_of_not_mem hA hxA hqnotA
  exact hB.2.2.2.1 q x hqB hxq

theorem cMul_congr_cEq {a a' b b' : Cut} (ha : cEq a a') (hb : cEq b b') :
    cEq (cMul a b) (cMul a' b') := by
  unfold cMul
  refine bt2_cAdd_congr_cEq ?_ ?_
  · exact bt2_cMulNonneg_congr (bt2m_cPosPart_congr ha) (bt2m_cPosPart_congr hb)
  · refine bt2_cAdd_congr_cEq ?_ ?_
    · exact bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr (bt2m_cPosPart_congr ha)
        (bt2m_cPosPart_congr (bt2_cNeg_congr_cEq hb)))
    · refine bt2_cAdd_congr_cEq ?_ ?_
      · exact bt2_cNeg_congr_cEq (bt2_cMulNonneg_congr
          (bt2m_cPosPart_congr (bt2_cNeg_congr_cEq ha)) (bt2m_cPosPart_congr hb))
      · exact bt2_cMulNonneg_congr (bt2m_cPosPart_congr (bt2_cNeg_congr_cEq ha))
          (bt2m_cPosPart_congr (bt2_cNeg_congr_cEq hb))

theorem cSub_congr_cEq {a a' b b' : Cut} (ha : cEq a a') (hb : cEq b b') :
    cEq (cSub a b) (cSub a' b') :=
  bt2_cAdd_congr_cEq ha (bt2_cNeg_congr_cEq hb)

theorem sqrtCut_congr {x y : Cut} (h : cEq x y) :
    cEq (sqrtCut x) (sqrtCut y) := by
  intro q
  constructor
  · intro hq
    rcases hq with hneg | ⟨hqnn, hqx⟩
    · exact Or.inl hneg
    · exact Or.inr ⟨hqnn, (h (qMul q q)).mp hqx⟩
  · intro hq
    rcases hq with hneg | ⟨hqnn, hqy⟩
    · exact Or.inl hneg
    · exact Or.inr ⟨hqnn, (h (qMul q q)).mpr hqy⟩

theorem exists_pos_mem_of_cLt_zero {A : Cut} (hA : IsCut A) (h : cLt zero A) :
    ∃ a, qLt qZero a ∧ A.L a := by
  rcases h with ⟨q0, hq0A, hq0notzero⟩
  have hq0nn : qLe qZero q0 := bt2n_qLe_of_not_qLt q0 qZero hq0notzero
  by_cases hpos : qLt qZero q0
  · exact ⟨q0, hpos, hq0A⟩
  · obtain ⟨s, hsA, hq0s⟩ := hA.2.2.2.2 q0 hq0A
    have hspos : qLt qZero s := qLt_of_qLe_of_qLt qZero q0 s hq0nn hq0s
    exact ⟨s, hspos, hsA⟩

theorem cLt_zero_cMul {A B : Cut} (hA : IsReal A) (hB : IsReal B)
    (hApos : cLt zero A) (hBpos : cLt zero B) :
    cLt zero (cMul A B) := by
  obtain ⟨a, hapos, haA⟩ := exists_pos_mem_of_cLt_zero hA.1 hApos
  obtain ⟨b, hbpos, hbB⟩ := exists_pos_mem_of_cLt_zero hB.1 hBpos
  have hA0 : cLe zero A := by
    intro q hq
    exact hA.1.2.2.2.1 a q haA (qLt_trans q qZero a hq hapos)
  have hB0 : cLe zero B := by
    intro q hq
    exact hB.1.2.2.2.1 b q hbB (qLt_trans q qZero b hq hbpos)
  have hEq : cEq (cMul A B) (cMulNonneg A B) :=
    cMul_nonneg_eq A B hA.1 hB.1 hA0 hB0
  have hmem : (cMulNonneg A B).L qZero := by
    exact Or.inr ⟨a, b, haA, hbB, hapos, hbpos, qb1_qMul_pos hapos hbpos⟩
  have hmemMul : (cMul A B).L qZero := (hEq qZero).mpr hmem
  exact ⟨qZero, hmemMul, qLt_irrefl qZero⟩


theorem cLt_sq_iff {A B : Cut} (hA : IsCut A) (hB : IsCut B)
    (hA0 : cLe zero A) (hB0 : cLe zero B) :
    cLt A B ↔ cLt (cMul A A) (cMul B B) :=
  ⟨cLt_sq_of_cLt hA hB hA0 hB0, cLt_of_sq_lt hA hB hA0 hB0⟩

end Qubiticks.QB1CutSqrt
