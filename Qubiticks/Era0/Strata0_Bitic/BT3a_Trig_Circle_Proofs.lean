import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs

set_option linter.unusedSimpArgs false

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: the cut-level transfer kit and the upper half of
|cos| <= 1, from the phase-addition identity (taken as a hypothesis).

The sine enters the circle identity as cMul sa (cNeg sa), which is non-positive; that shape is
why cos <= 1 is reachable WITHOUT the mixed-product sign identity cMul a (cNeg a) = -(cMul a a).
-/

namespace Qubiticks

theorem btl2_qLt_half_mul {q : RatV3} (hq : qLt q qZero) : qLt q (qMul qHalf q) := by
  have h1 : qLt (qMul qOne q) (qMul qHalf q) :=
    bt2m_mul_lt_mul_neg (a := qHalf) (b := qOne) (c := q)
      (by decide : qLt qHalf qOne) hq
  exact (bt2n_qLt_congr_left (qMul qOne q) q (qMul qHalf q) (bt2m_v_one_mul q)).mp h1

/-- One half of a strictly negative share is strictly negative. -/
theorem btl2_half_mul_neg {q : RatV3} (hq : qLt q qZero) : qLt (qMul qHalf q) qZero := by
  have hp : qLt qZero qHalf := by decide
  have hn : qLt qZero (qNeg q) := bt2_qNeg_lt_zero hq
  have h1 : qLt qZero (qMul qHalf (qNeg q)) := bt2n_qMul_pos qHalf (qNeg q) hp hn
  have h2 : qEq (qMul qHalf (qNeg q)) (qNeg (qMul qHalf q)) := bt2m_qMul_neg_right qHalf q
  exact bt2m_qNeg_pos_iff.mp
    ((bt2_qLt_congr_right (a := qZero) (b := qMul qHalf (qNeg q))
      (c := qNeg (qMul qHalf q)) h2).mp h1)

/-- Strict order transfers across a subtraction:  a - b < c  gives  a < b + c. -/
theorem btl2_qLt_of_sub_lt {a b c : RatV3} (h : qLt (qSub a b) c) : qLt a (qAdd b c) := by
  have h1 : qLt (qAdd (qSub a b) b) (qAdd c b) := bt2n_qAdd_lt_mono_right (qSub a b) c b h
  have h2 : qLt a (qAdd c b) :=
    (bt2n_qLt_congr_left (qAdd (qSub a b) b) a (qAdd c b) (bt2n_qAdd_qSub_cancel a b)).mp h1
  exact (bt2_qLt_congr_right (a := a) (b := qAdd c b) (c := qAdd b c)
    (bt2_qAdd_comm c b)).mp h2

/-- A sum of two non-positive cuts is non-positive. -/
theorem btl2_cAdd_nonpos (P R : Cut) (hP : cLe P (ofRat qZero))
    (hR : cLe R (ofRat qZero)) : cLe (cAdd P R) (ofRat qZero) := by
  intro q hq
  obtain ⟨p, r, hp, hr, hqpr⟩ := hq
  have hpp : qLe p qZero := bt2m_qLe_of_lt (show qLt p qZero from hP p hp)
  have hrr : qLe r qZero := bt2m_qLe_of_lt (show qLt r qZero from hR r hr)
  have hpr : qLe (qAdd p r) r :=
    bt2_qLe_trans (bt2m_qLe_add_right (a := p) (b := qZero) (c := r) hpp)
      (bt2m_qLe_of_qEq (bt2_qEq_symm (bt2n_zero_add r)))
  exact bt2n_qLt_of_qLt_of_qLe q (qAdd p r) qZero hqpr (bt2_qLe_trans hpr hrr)

/-- A sum of two cuts that both contain every negative rational contains every negative rational. -/
theorem btl2_cAdd_mem_neg (P R : Cut) (hP : ∀ q, qLt q qZero → P.L q)
    (hR : ∀ q, qLt q qZero → R.L q) : ∀ q, qLt q qZero → (cAdd P R).L q := by
  intro q hq
  have h1 : qLt (qMul qHalf q) qZero := btl2_half_mul_neg hq
  have h2 : qLt (qMul qHalf (qMul qHalf q)) qZero := btl2_half_mul_neg h1
  refine ⟨qMul qHalf (qMul qHalf q), qMul qHalf (qMul qHalf q), hP _ h2, hR _ h2, ?_⟩
  have he : qEq (qAdd (qMul qHalf (qMul qHalf q)) (qMul qHalf (qMul qHalf q)))
      (qMul qHalf q) := bt2_qAdd_half_sum (qMul qHalf q)
  exact (bt2_qLt_congr_right (a := q)
    (b := qMul qHalf q) (c := qAdd (qMul qHalf (qMul qHalf q)) (qMul qHalf (qMul qHalf q)))
    (bt2_qEq_symm he)).mp (btl2_qLt_half_mul hq)

/-- A cut with no maximum is contained in its sum with a cut holding every negative rational. -/
theorem btl2_cLe_cAdd_left (P R : Cut) (hP : no_max P)
    (hR : ∀ q, qLt q qZero → R.L q) : cLe P (cAdd P R) := by
  intro q hq
  obtain ⟨p, hp, hqp⟩ := hP q hq
  have hneg : qLt (qSub q p) qZero :=
    (bt2_qLt_congr_right (a := qSub q p) (b := qAdd p (qNeg p)) (c := qZero)
      (bt2_qAdd_neg p)).mp
      (show qLt (qAdd q (qNeg p)) (qAdd p (qNeg p)) from
        bt2n_qAdd_lt_mono_right q p (qNeg p) hqp)
  obtain ⟨r, hr1, hr2⟩ := bt2n_qLt_dense (qSub q p) qZero hneg
  exact ⟨p, r, hp, hR r hr2, btl2_qLt_of_sub_lt hr1⟩

/-- The upper bound of a sum bounds its left summand. -/
theorem btl2_cLe_one_of_cAdd_le_one (X Y : Cut) (hX : no_max X)
    (hY : ∀ q, qLt q qZero → Y.L q) (h : cLe (cAdd X Y) (ofRat qOne)) :
    cLe X (ofRat qOne) :=
  btl_cLe_trans X (cAdd X Y) (ofRat qOne) (btl2_cLe_cAdd_left X Y hX hY) h

/-- A cut contained in the non-positive shares has a negation containing every negative rational:
zero is then an upper bound, so every q < 0 is below -0. -/
theorem btl2_ofRat_zero_le_cNeg {U : Cut} (h : cLe U (ofRat qZero)) :
    cLe (ofRat qZero) (cNeg U) := by
  intro q hq
  exact ⟨qZero, (fun s hs => h s hs),
    (bt2_qLt_congr_right (a := q) (b := qNeg qZero) (c := qZero)
      (bt2n_qNeg_qZero)).mpr hq⟩

/-- The negation of a cut that contains every negative rational is non-positive. -/
theorem btl2_cNeg_nonpos {U : Cut} (hneg : ∀ q, qLt q qZero → U.L q) :
    cLe (cNeg U) (ofRat qZero) := by
  intro q hq
  obtain ⟨rho, hup, hqrho⟩ := hq
  have hrho : qLe qZero rho := by
    refine bt2n_qLe_of_not_qLt rho qZero ?_
    intro hlt
    obtain ⟨s, hs1, hs2⟩ := bt2n_qLt_dense rho qZero hlt
    exact (bt2n_qLt_asymm rho s hs1) (hup s (hneg s hs2))
  have hrho' : qLe (qNeg rho) qZero :=
    bt2m_qLe_congr (bt2n_qEq_refl (qNeg rho)) (bt2_qEq_symm (bt2n_qNeg_qZero))
      (bt2n_qLe_neg qZero rho hrho)
  exact bt2n_qLt_of_qLt_of_qLe q (qNeg rho) qZero hqrho hrho'

/-- The positive parts of a cut and of its negation never both contain a positive share, so their
non-negative-quadrant product is non-positive. -/
theorem btl2_cMulNonneg_cPosPart_cNeg_nonpos (a : Cut) :
    cLe (cMulNonneg (cPosPart a) (cPosPart (cNeg a))) (ofRat qZero) := by
  intro q hq
  rcases hq with hq0 | ⟨x, y, hx, hy, hx0, hy0, _hqxy⟩
  · exact hq0
  · exfalso
    have hx' : ∃ x', a.L x' ∧ qLt qZero x' := by
      rcases hx with hpos | hxneg
      · obtain ⟨x', hx'l, hx'pos, _⟩ := hpos
        exact ⟨x', hx'l, hx'pos⟩
      · exact absurd hxneg (bt2n_qLt_asymm qZero x hx0)
    have hy' : ∃ y', (cNeg a).L y' ∧ qLt qZero y' := by
      rcases hy with hpos | hyneg
      · obtain ⟨y', hy'l, hy'pos, _⟩ := hpos
        exact ⟨y', hy'l, hy'pos⟩
      · exact absurd hyneg (bt2n_qLt_asymm qZero y hy0)
    obtain ⟨x', hxl, hx'pos⟩ := hx'
    obtain ⟨y', hyl, hypos⟩ := hy'
    obtain ⟨rho, hup, hyrho⟩ := hyl
    have h1 : qLt x' rho := hup x' hxl
    have h2 : qLt rho (qNeg y') := (bt2n_qNeg_lt_iff y' rho).mp hyrho
    have h3 : qLt (qNeg y') qZero :=
      (bt2_qLt_congr_right (a := qNeg y') (b := qNeg qZero) (c := qZero)
        (bt2n_qNeg_qZero)).mp (bt2n_qNeg_lt qZero y' hypos)
    have h4 : qLt x' qZero :=
      bt2n_qLt_trans x' rho qZero h1 (bt2n_qLt_trans rho (qNeg y') qZero h2 h3)
    exact absurd h4 (bt2n_qLt_asymm qZero x' hx'pos)

/-- The square of any cut contains every negative rational. -/
theorem btl2_ofRat_zero_le_cMul_self (a : Cut) : cLe (ofRat qZero) (cMul a a) := by
  have hquad : cEq (cMul a a)
      (cAdd (cMulNonneg (cPosPart a) (cPosPart a))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))))) :=
    bt2n_cMul_quad a a _ _ _ _ (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
      (bt2n_cEq_refl _)
  have h23 : cLe (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)) (ofRat qZero) := by
    intro q hq
    exact btl2_cMulNonneg_cPosPart_cNeg_nonpos a q
      ((bt2_cMulNonneg_comm (cPosPart (cNeg a)) (cPosPart a) q).mp hq)
  have hsum : cLe (ofRat qZero)
      (cAdd (cMulNonneg (cPosPart a) (cPosPart a))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))))) :=
    btl2_cAdd_mem_neg _ _
      (fun q hq => Or.inl hq)
      (btl2_cAdd_mem_neg _ _
        (btl2_ofRat_zero_le_cNeg (btl2_cMulNonneg_cPosPart_cNeg_nonpos a))
        (btl2_cAdd_mem_neg _ _
          (btl2_ofRat_zero_le_cNeg h23)
          (fun q hq => Or.inl hq)))
  intro q hq
  exact (hquad q).mpr (hsum q hq)

/-- A cut times its own negation is non-positive. -/
theorem btl2_cMul_self_neg_nonpos (a : Cut) :
    cLe (cMul a (cNeg a)) (ofRat qZero) := by
  have hquad : cEq (cMul a (cNeg a))
      (cAdd (cMulNonneg (cPosPart a) (cPosPart (cNeg a)))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg (cNeg a)))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a))))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg (cNeg a))))))) :=
    bt2n_cMul_quad a (cNeg a) _ _ _ _ (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
      (bt2n_cEq_refl _)
  have hA : cLe (cMulNonneg (cPosPart a) (cPosPart (cNeg a))) (ofRat qZero) :=
    btl2_cMulNonneg_cPosPart_cNeg_nonpos a
  have hB : cLe (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg (cNeg a))))) (ofRat qZero) :=
    btl2_cNeg_nonpos (fun q hq => Or.inl hq)
  have hC : cLe (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))) (ofRat qZero) :=
    btl2_cNeg_nonpos (fun q hq => Or.inl hq)
  have hD : cLe (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg (cNeg a)))) (ofRat qZero) :=
    btl2_cMulNonneg_cPosPart_cNeg_nonpos (cNeg a)
  have hsum : cLe
      (cAdd (cMulNonneg (cPosPart a) (cPosPart (cNeg a)))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg (cNeg a)))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a))))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg (cNeg a))))))) (ofRat qZero) :=
    btl2_cAdd_nonpos _ _ hA (btl2_cAdd_nonpos _ _ hB (btl2_cAdd_nonpos _ _ hC hD))
  intro q hq
  exact hsum q ((hquad q).mp hq)


/-! ## 3. The circle identity at a share, from the mixed (x, -x) instance -/

/-- The non-negative quadrant of a square is contained in the square itself. -/
theorem btl2_cMulNonneg_cPosPart_le_cMul_self (a : Cut) :
    cLe (cMulNonneg (cPosPart a) (cPosPart a)) (cMul a a) := by
  have hquad : cEq (cMul a a)
      (cAdd (cMulNonneg (cPosPart a) (cPosPart a))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))))) :=
    bt2n_cMul_quad a a _ _ _ _ (bt2n_cEq_refl _) (bt2n_cEq_refl _) (bt2n_cEq_refl _)
      (bt2n_cEq_refl _)
  have h23 : cLe (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)) (ofRat qZero) := by
    intro q hq
    exact btl2_cMulNonneg_cPosPart_cNeg_nonpos a q
      ((bt2_cMulNonneg_comm (cPosPart (cNeg a)) (cPosPart a) q).mp hq)
  have hrest : ∀ q, qLt q qZero →
      (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
        (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
          (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a))))).L q :=
    btl2_cAdd_mem_neg _ _
      (btl2_ofRat_zero_le_cNeg (btl2_cMulNonneg_cPosPart_cNeg_nonpos a))
      (btl2_cAdd_mem_neg _ _
        (btl2_ofRat_zero_le_cNeg h23)
        (fun q hq => Or.inl hq))
  have hinc : cLe (cMulNonneg (cPosPart a) (cPosPart a))
      (cAdd (cMulNonneg (cPosPart a) (cPosPart a))
        (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg a))))
          (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart a)))
            (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg a)))))) :=
    btl2_cLe_cAdd_left _ _ (bt2n_no_max_cMulNonneg _ _) hrest
  intro q hq
  exact (hquad q).mpr (hinc q hq)

/-- A positive member of a cut whose square exceeds it is a member of the square. -/
theorem btl2_cMul_self_mem_of_pos {a : Cut} {p : RatV3} (hp : (cPosPart a).L p)
    (hp0 : qLt qZero p) (hpp : qLt p (qMul p p)) : (cMul a a).L p :=
  btl2_cMulNonneg_cPosPart_le_cMul_self a p (Or.inr ⟨p, p, hp, hp, hp0, hp0, hpp⟩)

/-- A positive difference means strict increase. -/
theorem btl2_qLt_of_zero_sub {a b : RatV3} (h : qLt qZero (qSub b a)) : qLt a b := by
  have hc : qEq (qAdd a (qSub b a)) b :=
    bt2_qEq_trans (bt2_qAdd_comm a (qSub b a)) (bt2n_qAdd_qSub_cancel b a)
  have h1 : qLt (qAdd a qZero) (qAdd a (qSub b a)) := bt2n_qAdd_lt_mono_left qZero (qSub b a) a h
  have h2 : qLt a (qAdd a (qSub b a)) :=
    (bt2n_qLt_congr_left (qAdd a qZero) a (qAdd a (qSub b a)) (bt2_qAdd_zero a)).mp h1
  exact (bt2_qLt_congr_right (a := a) (b := qAdd a (qSub b a)) (c := b) hc).mp h2

/-- One is strictly below a share exactly when the share minus one is positive. -/
theorem btl2_zero_lt_sub_one {p : RatV3} (h1 : qLt qOne p) : qLt qZero (qSub p qOne) := by
  have h2 : qLt qOne (qNeg (qNeg p)) :=
    (bt2_qLt_congr_right (a := qOne) (b := p) (c := qNeg (qNeg p))
      (bt2_qEq_symm (bt2_qNeg_neg p))).mp h1
  have h3 : qLt qZero (qSub (qNeg (qNeg p)) qOne) := bt2n_qLt_qZero_qSub (qNeg p) qOne h2
  exact (bt2_qLt_congr_right (a := qZero) (b := qSub (qNeg (qNeg p)) qOne) (c := qSub p qOne)
    (bt2n_qSub_congr_left (qNeg (qNeg p)) p qOne (bt2_qNeg_neg p))).mp h3

/-- A share above one is below its own square. -/
theorem btl2_lt_mul_self {p : RatV3} (h1 : qLt qOne p) : qLt p (qMul p p) := by
  have hp0 : qLt qZero p := bt2n_qLt_trans qZero qOne p bt2n_qZero_lt_qOne h1
  have hsp : qLt qZero (qSub p qOne) := btl2_zero_lt_sub_one h1
  have hprod : qLt qZero (qMul (qSub p qOne) p) := bt2n_qMul_pos (qSub p qOne) p hsp hp0
  have he : qEq (qSub (qMul p p) (qMul qOne p)) (qMul (qSub p qOne) p) :=
    bt2m_v_mul_sub_right p qOne p
  have he2 : qEq (qSub (qMul p p) (qMul qOne p)) (qSub (qMul p p) p) :=
    bt2n_qSub_congr_right (qMul p p) (qMul qOne p) p (bt2m_v_one_mul p)
  have h1 : qLt qZero (qSub (qMul p p) (qMul qOne p)) :=
    (bt2_qLt_congr_right (a := qZero) (b := qMul (qSub p qOne) p)
      (c := qSub (qMul p p) (qMul qOne p)) (bt2_qEq_symm he)).mp hprod
  have hdiff : qLt qZero (qSub (qMul p p) p) :=
    (bt2_qLt_congr_right (a := qZero) (b := qSub (qMul p p) (qMul qOne p))
      (c := qSub (qMul p p) p) he2).mp h1
  exact btl2_qLt_of_zero_sub hdiff

/-- **The circle identity at a share.**  Applying the addition identity to the pair (x, -x) and
both parities gives  cos x * cos x - sin x * sin (-x) = 1  as cuts. -/
theorem btl2_circle (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) →
    qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
    cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cEq (cSub (cMul (cosRatCut x) (cosRatCut x))
      (cMul (sinRatCut x) (cNeg (sinRatCut x)))) (ofRat qOne) := by
  have hneg16 : qLe (qMul (qNeg x) (qNeg x)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2n_qMul_neg_neg x)) (bt2n_qEq_refl _) h16
  have hsz : qEq (qAdd x (qNeg x)) qZero := bt2n_qAdd_neg x
  have hxx : qEq (qMul (qAdd x (qNeg x)) (qAdd x (qNeg x))) (qMul qZero qZero) :=
    bt2_qEq_trans (bt2_qMul_congr_left hsz) (bt2_qMul_congr_right hsz)
  have hqz : qEq (qMul qZero qZero) qZero := bt2m_qMul_zero_left qZero
  have hz16 : qLe qZero (qOfInt (16 : Int)) :=
    bt2m_qLe_of_lt (by decide : qLt qZero (qOfInt (16 : Int)))
  have hsum16 : qLe (qMul (qAdd x (qNeg x)) (qAdd x (qNeg x))) (qOfInt (16 : Int)) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hxx) (bt2_qLe_trans (bt2m_qLe_of_qEq hqz) hz16)
  have hre := (hadd x (qNeg x) h16 hneg16 hsum16).1
  have hA : cEq (cosRatCut (qAdd x (qNeg x))) (ofRat qOne) :=
    bt2n_cEq_trans _ _ _ (btlr_cosRatCut_respects hsz) bt3t_cosRatCut_zero
  have hc : cEq (cosRatCut (qNeg x)) (cosRatCut x) := btl_cosRatCut_neg x
  have hs : cEq (sinRatCut (qNeg x)) (cNeg (sinRatCut x)) := btl_sinRatCut_neg x h16
  have hBB : cEq
      (cSub (cMul (cosRatCut x) (cosRatCut x)) (cMul (sinRatCut x) (cNeg (sinRatCut x))))
      (cSub (cMul (cosRatCut x) (cosRatCut (qNeg x)))
        (cMul (sinRatCut x) (sinRatCut (qNeg x)))) :=
    bt2n_cAdd_congr _ _ _ _
      (bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _) (bt2n_cEq_symm _ _ hc))
      (bt2n_cNeg_congr _ _ (bt2n_cMul_congr _ _ _ _ (bt2n_cEq_refl _)
        (bt2n_cEq_symm _ _ hs)))
  exact bt2n_cEq_trans _ _ _ hBB (bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hre) hA)

/-! ## 4. The exact upper bound for the cosine on the window

The circle identity of section 3 has the shape  cAdd X (cNeg W) = ofRat 1  with X = cos^2 and
W = sin * sin(-x).  W is non-positive (section 2, sign incompatibility), so cNeg W contains every
negative rational, and the transfer lemma of section 2 turns the identity into X <= 1.  The
elementwise step then rules out a member of the cosine cut above one: such a member p has a strict
upper neighbour r inside the cut, so p is in the positive part, p^2 > p, so p is a member of
cMul ca ca and therefore below one, contradiction. -/

/-- The square of the cosine cut is at most one on the window. -/
theorem btl2_cos_sq_le_one (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) →
    qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
    cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cLe (cMul (cosRatCut x) (cosRatCut x)) (ofRat qOne) := by
  have hcirc := btl2_circle hadd x h16
  have hca : IsCut (cosRatCut x) := (btsr_cos_isReal x h16).1
  have hW : cLe (cMul (sinRatCut x) (cNeg (sinRatCut x))) (ofRat qZero) :=
    btl2_cMul_self_neg_nonpos _
  have hY : cLe (ofRat qZero) (cNeg (cMul (sinRatCut x) (cNeg (sinRatCut x)))) :=
    btl2_ofRat_zero_le_cNeg hW
  have hcl : cLe
      (cAdd (cMul (cosRatCut x) (cosRatCut x))
        (cNeg (cMul (sinRatCut x) (cNeg (sinRatCut x))))) (ofRat qOne) :=
    bt2m_cLe_of_cEq hcirc
  exact btl2_cLe_one_of_cAdd_le_one _ _ (bt2_cMul_no_max _ _ hca hca) hY hcl

/-- **cos is at most one on the window**, as a cut inclusion. -/
theorem btl2_cos_le_one (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) →
    qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
    cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) :
    cLe (cosRatCut x) (ofRat qOne) := by
  have hX : cLe (cMul (cosRatCut x) (cosRatCut x)) (ofRat qOne) :=
    btl2_cos_sq_le_one hadd x h16
  intro q hq
  by_cases hlt : qLt q qOne
  · exact hlt
  · exfalso
    have hq1 : qLe qOne q := bt2n_qLe_of_not_qLt q qOne hlt
    obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
    obtain ⟨p, hqp, hpcos⟩ := bt2n_qLt_dense q (cosSum (2 * n + 1) x) hqc
    have hp1 : qLt qOne p := bt2n_qLt_of_qLe_of_qLt qOne q p hq1 hqp
    have hp0 : qLt qZero p := bt2n_qLt_trans qZero qOne p bt2n_qZero_lt_qOne hp1
    obtain ⟨r, hpr, hrcos⟩ := bt2n_qLt_dense p (cosSum (2 * n + 1) x) hpcos
    have hra : (cosRatCut x).L r := ⟨ofRat (cosSum (2 * n + 1) x), ⟨⟨n, rfl⟩, hrcos⟩⟩
    have hr0 : qLt qZero r := bt2n_qLt_trans qZero p r hp0 hpr
    have hpp : (cPosPart (cosRatCut x)).L p := Or.inl ⟨r, hra, hr0, hpr⟩
    have hmem : (cMul (cosRatCut x) (cosRatCut x)).L p :=
      btl2_cMul_self_mem_of_pos hpp hp0 (btl2_lt_mul_self hp1)
    exact absurd (hX p hmem) (bt2n_qLt_asymm qOne p hp1)

/-- The odd cosine truncations are at most one: the consumer-side form of the same bound (the
cosine cut is the cSup of the lower sets of exactly these truncations). -/
theorem btl2_cosSum_odd_le_one (hadd : ∀ x y : RatV3, qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) →
    qLe (qMul (qAdd x y) (qAdd x y)) (qOfInt (16 : Int)) →
    cpxEq (expRat (qAdd x y)) (cpxMul (expRat x) (expRat y)))
    (x : RatV3) (h16 : qLe (qMul x x) (qOfInt (16 : Int))) (n : Nat) :
    qLe (cosSum (2 * n + 1) x) qOne := by
  refine bt2n_qLe_of_not_qLt qOne (cosSum (2 * n + 1) x) ?_
  intro hlt
  have hmem : (cosRatCut x).L qOne :=
    ⟨ofRat (cosSum (2 * n + 1) x), ⟨⟨n, rfl⟩, hlt⟩⟩
  exact bt2n_qLt_irrefl qOne (btl2_cos_le_one hadd x h16 qOne hmem)


end Qubiticks
