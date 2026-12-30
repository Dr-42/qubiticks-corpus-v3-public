import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Located_Proofs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

/-!
T-BT-3-2 at the cut level - the unit circle and the addition law for the phase
exponential, from the two locatedness bundles.

The sine halves of the Lipschitz bound are taken as hypotheses (hlip_sin,
hlipup_sin), exactly as btl9_sinCut_near and btl9_sinCut_isReal do.

The route to the unit circle never attempts cos squared plus sin squared equals
one at the cut level (that IS the statement).  It goes through a RATIONAL point:
the cut-level cosine and sine at theta and the rational-level cosine and sine at
a rational bracket point a of theta are all trapped in ONE rational interval,
whose width is a small multiple of the bracket width.  Squaring is then the
library continuous product bracket cMul_near_ofRat at that shared interval, and
the rational identity btl7_normSq_one supplies the value one.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
0.  Share glue: strict and non-strict subtraction of a positive amount, the
    extraction of a share inequality from an inclusion of rational cuts, and the
    evaluation of the a-priori bracket bound at the two witnesses used below.
--------------------------------------------------------------------------- -/

theorem btl11_qLt_sub_self (x e : RatV3) (he : qLt qZero e) : qLt (qSub x e) x := by
  have h : qLt (qSub x e) (qAdd (qSub x e) e) := bt2m_lt_add_pos (a := qSub x e) he
  exact (bt2_qLt_congr_right (bt2n_qAdd_qSub_cancel x e)).mp h

theorem btl11_qLe_sub_self (x e : RatV3) (he : qLe qZero e) : qLe (qSub x e) x := by
  have h : qLe (qSub x e) (qAdd (qSub x e) e) := bt2m_qLe_self_add (a := qSub x e) he
  exact bt2m_qLe_congr (bt2_qEq_refl _) (bt2n_qAdd_qSub_cancel x e) h

theorem btl11_qSub_le_left {a b c : RatV3} (h : qLe a b) : qLe (qSub a c) (qSub b c) :=
  bt2m_qLe_add_right (c := qNeg c) h

theorem btl11_qLe_of_ofRat_cLe {p q : RatV3} (h : cLe (ofRat p) (ofRat q)) : qLe p q := by
  by_cases hpq : qLt q p
  · have hmem : (ofRat p).L q := hpq
    exact absurd (h q hmem) (bt2_qLt_irrefl q)
  · exact bt2n_qLe_of_not_qLt q p hpq

theorem btl11_yabs_ofInt32 : qEq (bt2m_yabs (qOfInt (32 : Int))) (qOfInt (32 : Int)) := by
  have h1 : bt2m_qPos (qOfInt (32 : Int)) = qOfInt (32 : Int) :=
    bt2m_qPos_pos (by decide : qLt qZero (qOfInt (32 : Int)))
  have h2 : bt2m_qPos (qNeg (qOfInt (32 : Int))) = qZero :=
    bt2m_qPos_neg (by decide : ¬ qLt qZero (qNeg (qOfInt (32 : Int))))
  show qEq (qAdd (bt2m_qPos (qOfInt (32 : Int)))
    (bt2m_qPos (qNeg (qOfInt (32 : Int))))) (qOfInt (32 : Int))
  rw [h1, h2]
  exact bt2_qAdd_zero (qOfInt (32 : Int))

theorem btl11_yabs_ofInt64 : qEq (bt2m_yabs (qOfInt (64 : Int))) (qOfInt (64 : Int)) := by
  have h1 : bt2m_qPos (qOfInt (64 : Int)) = qOfInt (64 : Int) :=
    bt2m_qPos_pos (by decide : qLt qZero (qOfInt (64 : Int)))
  have h2 : bt2m_qPos (qNeg (qOfInt (64 : Int))) = qZero :=
    bt2m_qPos_neg (by decide : ¬ qLt qZero (qNeg (qOfInt (64 : Int))))
  show qEq (qAdd (bt2m_qPos (qOfInt (64 : Int)))
    (bt2m_qPos (qNeg (qOfInt (64 : Int))))) (qOfInt (64 : Int))
  rw [h1, h2]
  exact bt2_qAdd_zero (qOfInt (64 : Int))

theorem btl11_yabs_neg_two : qEq (bt2m_yabs (qNeg qTwo)) qTwo := by
  have h1 : bt2m_qPos (qNeg qTwo) = qZero :=
    bt2m_qPos_neg (by decide : ¬ qLt qZero (qNeg qTwo))
  have hpos : qLt qZero (qNeg (qNeg qTwo)) :=
    (bt2_qLt_congr_right (bt2_qNeg_neg qTwo)).mpr (by decide : qLt qZero qTwo)
  have h2 : bt2m_qPos (qNeg (qNeg qTwo)) = qNeg (qNeg qTwo) := bt2m_qPos_pos hpos
  show qEq (qAdd (bt2m_qPos (qNeg qTwo)) (bt2m_qPos (qNeg (qNeg qTwo)))) qTwo
  rw [h1, h2]
  have hz : qEq (qAdd qZero (qNeg (qNeg qTwo))) (qNeg (qNeg qTwo)) :=
    bt2_qEq_trans (bt2_qAdd_comm qZero (qNeg (qNeg qTwo)))
      (bt2_qAdd_zero (qNeg (qNeg qTwo)))
  exact bt2_qEq_trans hz (bt2_qNeg_neg qTwo)

/-- The a-priori bracket bound at the two witnesses of the rational cosine
(minus two a member, thirty-two an upper bound) stays below forty whenever the
width is below one. -/
theorem btl11_bracket_M_cos_le (rho : RatV3) (_h0 : qLe qZero rho) (h1 : qLe rho qOne) :
    qLe (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (32 : Int))) (qOfInt (40 : Int)) := by
  have hlin := bt2n_bracket_M_lin rho (qNeg qTwo) (qOfInt (32 : Int))
  refine bt2m_qLe_congr (bt2_qEq_symm hlin) (bt2_qEq_refl _) ?_
  have hy0 : qLe (bt2m_yabs (qNeg qTwo)) qTwo := bt2m_qLe_of_qEq btl11_yabs_neg_two
  have hyb : qLe (bt2m_yabs (qOfInt (32 : Int))) (qOfInt (32 : Int)) :=
    bt2m_qLe_of_qEq btl11_yabs_ofInt32
  have hin : qLe (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
      (bt2m_yabs (qOfInt (32 : Int)))) (qOfInt (35 : Int)) := by
    have ha : qLe (qAdd qOne (bt2m_yabs (qNeg qTwo))) (qAdd qOne qTwo) :=
      bt2m_qLe_add_left hy0
    have hb : qLe (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
        (bt2m_yabs (qOfInt (32 : Int)))) (qAdd (qAdd qOne qTwo) (qOfInt (32 : Int))) :=
      bt2m_v_qLe_add2 ha hyb
    have hc : qEq (qAdd (qAdd qOne qTwo) (qOfInt (32 : Int))) (qOfInt (35 : Int)) := by decide
    exact bt2m_qLe_congr (bt2_qEq_refl _) hc hb
  have hout : qLe (qAdd rho (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
      (bt2m_yabs (qOfInt (32 : Int))))) (qAdd qOne (qOfInt (35 : Int))) :=
    bt2m_v_qLe_add2 h1 hin
  have hd : qEq (qAdd qOne (qOfInt (35 : Int))) (qOfInt (36 : Int)) := by decide
  refine bt2_qLe_trans hout ?_
  exact bt2_qLe_trans (bt2m_qLe_of_qEq hd) (btsr_qOfInt_le 36 40 (by decide))

/-- The same for the rational sine (minus two a member, sixty-four an upper
bound). -/
theorem btl11_bracket_M_sin_le (rho : RatV3) (_h0 : qLe qZero rho) (h1 : qLe rho qOne) :
    qLe (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (64 : Int))) (qOfInt (70 : Int)) := by
  have hlin := bt2n_bracket_M_lin rho (qNeg qTwo) (qOfInt (64 : Int))
  refine bt2m_qLe_congr (bt2_qEq_symm hlin) (bt2_qEq_refl _) ?_
  have hy0 : qLe (bt2m_yabs (qNeg qTwo)) qTwo := bt2m_qLe_of_qEq btl11_yabs_neg_two
  have hyb : qLe (bt2m_yabs (qOfInt (64 : Int))) (qOfInt (64 : Int)) :=
    bt2m_qLe_of_qEq btl11_yabs_ofInt64
  have hin : qLe (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
      (bt2m_yabs (qOfInt (64 : Int)))) (qOfInt (67 : Int)) := by
    have ha : qLe (qAdd qOne (bt2m_yabs (qNeg qTwo))) (qAdd qOne qTwo) :=
      bt2m_qLe_add_left hy0
    have hb : qLe (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
        (bt2m_yabs (qOfInt (64 : Int)))) (qAdd (qAdd qOne qTwo) (qOfInt (64 : Int))) :=
      bt2m_v_qLe_add2 ha hyb
    have hc : qEq (qAdd (qAdd qOne qTwo) (qOfInt (64 : Int))) (qOfInt (67 : Int)) := by decide
    exact bt2m_qLe_congr (bt2_qEq_refl _) hc hb
  have hout : qLe (qAdd rho (qAdd (qAdd qOne (bt2m_yabs (qNeg qTwo)))
      (bt2m_yabs (qOfInt (64 : Int))))) (qAdd qOne (qOfInt (67 : Int))) :=
    bt2m_v_qLe_add2 h1 hin
  have hd : qEq (qAdd qOne (qOfInt (67 : Int))) (qOfInt (68 : Int)) := by decide
  refine bt2_qLe_trans hout ?_
  exact bt2_qLe_trans (bt2m_qLe_of_qEq hd) (btsr_qOfInt_le 68 70 (by decide))


/-! ---------------------------------------------------------------------------
1.  A bracket of a cut inside the window, of any prescribed width.
--------------------------------------------------------------------------- -/

theorem btl11_gap_bracket (theta : Cut) (B d : RatV3) (hwin : InWindow B theta)
    (hd : qLt qZero d) :
    ∃ a : RatV3, ∃ b : RatV3, theta.L a ∧ upper theta b ∧ qLe (qNeg B) a ∧ qLe b B ∧
      qLt (qSub b a) d := by
  have hR : IsReal theta := hwin.1
  have hcut : IsCut theta := hR.1
  obtain ⟨a0, ha0, hna0⟩ := hwin.2.1
  obtain ⟨qB, hqBlt, hqBnot⟩ := hwin.2.2
  have hnB : qLe (qNeg B) a0 := bt2_qLe_of_not_lt hna0
  have hqBle : qLe qB B := bt2m_qLe_of_lt hqBlt
  have hleQ : forall s, theta.L s -> qLe s qB := fun s hs =>
    bt2_qLe_of_not_lt (fun hlt => hqBnot (hcut.2.2.2.1 s qB hs hlt))
  have hupperB : upper theta B := fun s hs => bt2m_qLt_of_le_lt (hleQ s hs) hqBlt
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close theta hR d hd
  by_cases hxa0 : qLt x a0
  · have hgap0 : qLt (qSub r a0) d :=
      bt2_qLt_trans (bt2n_qSub_lt_sub_left r x a0 hxa0) hgap
    by_cases hBr : qLt B r
    · refine ⟨a0, B, ha0, hupperB, hnB, ?_, ?_⟩
      · exact bt2m_qLe_of_qEq (bt2_qEq_refl _)
      · exact bt2_qLt_trans (bt2_qSub_lt_sub (x := a0) hBr) hgap0
    · refine ⟨a0, r, ha0, hr, hnB, ?_, ?_⟩
      · exact bt2_qLe_of_not_lt hBr
      · exact hgap0
  · have hxa0' : qLe a0 x := bt2_qLe_of_not_lt hxa0
    have hnBx : qLe (qNeg B) x := bt2_qLe_trans hnB hxa0'
    by_cases hBr : qLt B r
    · refine ⟨x, B, hx, hupperB, hnBx, ?_, ?_⟩
      · exact bt2m_qLe_of_qEq (bt2_qEq_refl _)
      · exact bt2_qLt_trans (bt2_qSub_lt_sub (x := x) hBr) hgap
    · refine ⟨x, r, hx, hr, hnBx, ?_, ?_⟩
      · exact bt2_qLe_of_not_lt hBr
      · exact hgap

/-! ---------------------------------------------------------------------------
2.  The shared rational bracket of a cut and of the rational cut at a bracket
    point: both cuts are trapped between the same two shares.
--------------------------------------------------------------------------- -/

/-- The cut U sits between the rational shares x and x + W. -/
def btl11_br (U : Cut) (x W : RatV3) : Prop :=
  cLe (ofRat x) U ∧ cLe U (ofRat (qAdd x W))

theorem btl11_W_qEq (x rho m : RatV3) :
    qEq (qSub (qAdd (qAdd x rho) m) (qSub (qSub x rho) m))
      (qAdd (qAdd rho rho) (qAdd m m)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_W_pos (x rho m : RatV3) (h0 : qLt qZero rho) (hm : qLt qZero m) :
    qLt qZero (qSub (qAdd (qAdd x rho) m) (qSub (qSub x rho) m)) := by
  have hp : qLt qZero (qAdd (qAdd rho rho) (qAdd m m)) :=
    bt2m_add_pos (bt2m_v_qLe_add2 (bt2m_qLe_of_lt h0) (bt2m_qLe_of_lt h0))
      (bt2m_add_pos (bt2m_qLe_of_lt hm) hm)
  exact (bt2_qLt_congr_right (bt2_qEq_symm (btl11_W_qEq x rho m))).mp hp

theorem btl11_W_lt128 (x rho m : RatV3) (h0 : qLt rho qOne) (hm : qLt m qOne) :
    qLt (qSub (qAdd (qAdd x rho) m) (qSub (qSub x rho) m)) (qOfInt (128 : Int)) := by
  have h1 : qLt (qAdd rho rho) (qAdd qOne qOne) := bt2_qAdd_lt_add h0 h0
  have h2 : qLt (qAdd m m) (qAdd qOne qOne) := bt2_qAdd_lt_add hm hm
  have h3 : qLt (qAdd (qAdd rho rho) (qAdd m m))
      (qAdd (qAdd qOne qOne) (qAdd qOne qOne)) := bt2_qAdd_lt_add h1 h2
  have h4 : qEq (qAdd (qAdd qOne qOne) (qAdd qOne qOne)) (qOfInt (4 : Int)) := by decide
  have h5 : qLt (qAdd (qAdd rho rho) (qAdd m m)) (qOfInt (128 : Int)) :=
    bt2m_qLt_of_le_lt (bt2m_qLe_of_lt ((bt2_qLt_congr_right h4).mp h3))
      (by decide : qLt (qOfInt (4 : Int)) (qOfInt (128 : Int)))
  exact (bt2_qLt_congr_left (btl11_W_qEq x rho m)).mpr h5

theorem btl11_W_le (x rho m : RatV3) (h0 : qLe qZero rho) (hm : qLe m rho) :
    qLe (qSub (qAdd (qAdd x rho) m) (qSub (qSub x rho) m)) (qMul (qOfInt (8 : Int)) rho) := by
  have h1 : qLe (qAdd (qAdd rho rho) (qAdd m m)) (qAdd (qAdd rho rho) (qAdd rho rho)) :=
    bt2m_qLe_add_left (bt2m_v_qLe_add2 hm hm)
  have h2 : qEq (qAdd (qAdd rho rho) (qAdd rho rho)) (qMul (qOfInt (4 : Int)) rho) :=
    bt2m_four_fold2 rho
  have h3 : qLe (qMul (qOfInt (4 : Int)) rho) (qMul (qOfInt (8 : Int)) rho) :=
    btl6_mono_mul rho h0 4 8 (by decide)
  exact bt2_qLe_trans (bt2m_qLe_congr (bt2_qEq_symm (btl11_W_qEq x rho m)) (bt2_qEq_refl _) h1)
    (bt2_qLe_trans (bt2m_qLe_of_qEq h2) h3)

/-! The two comparisons of the shared bracket centre with its own ends. -/

theorem btl11_centre_high (x rho m N : RatV3) (hx : qLt x N) (h0 : qLt qZero rho)
    (hm : qLt qZero m) : qLt (qSub (qSub x rho) m) N :=
  bt2_qLt_trans
    (bt2_qLt_trans (btl11_qLt_sub_self (qSub x rho) m hm) (btl11_qLt_sub_self x rho h0)) hx

theorem btl11_centre_low (x rho m C E N : RatV3) (hx : qLt (qNeg C) x)
    (hrho : qLt rho qOne) (hm : qLt m qOne) (hE : qEq (qAdd (qAdd C qOne) qOne) E)
    (hN : qLt (qNeg N) (qNeg E)) :
    qLt (qNeg N) (qSub (qSub x rho) m) := by
  have h1 : qLt (qAdd (qAdd C rho) m) E := by
    have ha : qLt (qAdd C rho) (qAdd C qOne) := bt2_qLt_add_left (c := C) hrho
    exact (bt2_qLt_congr_right hE).mp (bt2_qAdd_lt_add ha hm)
  have h2 : qLt (qNeg E) (qNeg (qAdd (qAdd C rho) m)) := bt2_qNeg_lt_neg h1
  have h3 : qEq (qNeg (qAdd (qAdd C rho) m)) (qSub (qSub (qNeg C) rho) m) := by
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h4 : qLt (qNeg E) (qSub (qSub (qNeg C) rho) m) := (bt2_qLt_congr_right h3).mp h2
  have h5 : qLt (qSub (qSub (qNeg C) rho) m) (qSub (qSub x rho) m) :=
    bt2_qSub_lt_sub (bt2_qSub_lt_sub hx)
  exact bt2_qLt_trans hN (bt2_qLt_trans h4 h5)


/-! ---------------------------------------------------------------------------
3.  The shared bracket: the cut-level cosine (sine) at theta and the rational
    cosine (sine) at a rational bracket point a are trapped in one rational
    interval, whose width is eight times the bracket width at most.
--------------------------------------------------------------------------- -/

theorem btl11_sinRatCut_isReal (a : RatV3) (h16 : qLe (qMul a a) (qOfInt (16 : Int))) :
    IsReal (sinRatCut a) := by
  by_cases h : qLe qZero a
  · exact btsr_sin_isReal_pos a h h16
  · exact btsr_sin_isReal_neg a (bspx_qLt_of_not_qLe h) h16

theorem btl11_cos_profile (theta : Cut) (a b rho : RatV3) (ha : theta.L a)
    (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (h0 : qLt qZero rho) (h1 : qLt rho qOne) (hm : qLe (qSub b a) rho) :
    ∃ x : RatV3, ∃ W : RatV3, qLt qZero W ∧ qLt W (qOfInt (128 : Int)) ∧
      qLt x (qOfInt (128 : Int)) ∧ qLt (qNeg (qOfInt (128 : Int))) x ∧
      btl11_br (cosCut theta) x W ∧ btl11_br (cosRatCut a) x W ∧
      qLe W (qMul (qOfInt (8 : Int)) rho) := by
  have hab : qLe a b := bt2m_qLe_of_lt (hb a ha)
  have hmpos : qLt qZero (qSub b a) := bt2_qSub_pos (hb a ha)
  have hm1 : qLt (qSub b a) qOne := bt2m_qLt_of_le_lt hm h1
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen a hwa (bt2_qLe_trans hab hwb)
  have hrealca : IsReal (cosRatCut a) := btsr_cos_isReal a h16a
  have hx0 : (cosRatCut a).L (qNeg qTwo) :=
    btl7_cos_ge_neg_one a h16a (qNeg qTwo) (by decide)
  have hMbu : upper (cosRatCut a) (qOfInt (32 : Int)) := fun s hs => btl5_cos_mem_lt a s h16a hs
  obtain ⟨x, hM0, _hrhoM, hxM, hxM', hxa, hax⟩ :=
    bt2n_bracket_data_at (cosRatCut a) hrealca rho (qNeg qTwo) (qOfInt (32 : Int)) hx0 hMbu h0
  have hMle : qLe (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (32 : Int))) (qOfInt (40 : Int)) :=
    btl11_bracket_M_cos_le rho (bt2m_qLe_of_lt h0) (bt2m_qLe_of_lt h1)
  have hx40 : qLt x (qOfInt (128 : Int)) :=
    bt2_qLt_trans hxM (bt2m_qLt_of_le_lt hMle
      (by decide : qLt (qOfInt (40 : Int)) (qOfInt (128 : Int))))
  have hx42 : qLt (qNeg (qOfInt (42 : Int))) x := by
    have hneg : qLt (qNeg (qOfInt (42 : Int)))
        (qNeg (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (32 : Int)))) :=
      bt2_qNeg_lt_neg (bt2m_qLt_of_le_lt hMle
        (by decide : qLt (qOfInt (40 : Int)) (qOfInt (42 : Int))))
    exact bt2_qLt_trans hneg hxM'
  have hu : (cosRatCut a).L (qSub x rho) := hxa (qSub x rho) (btl11_qLt_sub_self x rho h0)
  have hWq : qEq (qAdd (qAdd x rho) (qSub b a))
      (qAdd (qSub (qSub x rho) (qSub b a))
        (qSub (qAdd (qAdd x rho) (qSub b a)) (qSub (qSub x rho) (qSub b a)))) :=
    bt2_qEq_symm (bt2n_qAdd_qSub_cancel_left _ _)
  have h1c : cLe (ofRat (qSub (qSub x rho) (qSub b a))) (cosCut theta) :=
    btl2_cosCut_ge_mem theta a b (qSub x rho) ha hb hwa hwb hu
  have h2c : cLe (cosCut theta) (ofRat (qAdd (qAdd x rho) (qSub b a))) :=
    btl2_cosCut_le_of_upper theta a b (qAdd x rho) ha hb hwa hwb hab btl8_lip_cos hax
  have h3c : cLe (ofRat (qSub (qSub x rho) (qSub b a))) (cosRatCut a) :=
    bspx_ofRat_le_of
      (bt2_qLe_trans (btl11_qLe_sub_self (qSub x rho) (qSub b a) (bt2m_qLe_of_lt hmpos))
        (btl11_qLe_sub_self x rho (bt2m_qLe_of_lt h0))) hxa
  have h4c : cLe (cosRatCut a) (ofRat (qAdd (qAdd x rho) (qSub b a))) :=
    bspx_cLe_trans hax
      (bspx_ofRat_le (bt2m_qLe_self_add (a := qAdd x rho) (bt2m_qLe_of_lt hmpos)))
  refine ⟨qSub (qSub x rho) (qSub b a),
    qSub (qAdd (qAdd x rho) (qSub b a)) (qSub (qSub x rho) (qSub b a)), ?_, ?_, ?_, ?_,
    ⟨h1c, ?_⟩, ⟨h3c, ?_⟩, ?_⟩
  · exact btl11_W_pos x rho (qSub b a) h0 hmpos
  · exact btl11_W_lt128 x rho (qSub b a) h1 hm1
  · exact btl11_centre_high x rho (qSub b a) (qOfInt (128 : Int)) hx40 h0 hmpos
  · refine btl11_centre_low x rho (qSub b a) (qOfInt (42 : Int)) (qOfInt (44 : Int))
      (qOfInt (128 : Int)) hx42 h1 hm1 ?_ ?_
    · exact (by decide : qEq (qAdd (qAdd (qOfInt (42 : Int)) qOne) qOne) (qOfInt (44 : Int)))
    · exact (by decide : qLt (qNeg (qOfInt (128 : Int))) (qNeg (qOfInt (44 : Int))))
  · exact bspx_cLe_trans h2c (bspx_ofRat_le (bt2m_qLe_of_qEq hWq))
  · exact bspx_cLe_trans h4c (bspx_ofRat_le (bt2m_qLe_of_qEq hWq))
  · exact btl11_W_le x rho (qSub b a) (bt2m_qLe_of_lt h0) hm

theorem btl11_sin_profile (theta : Cut) (a b rho : RatV3) (ha : theta.L a)
    (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up)
    (h0 : qLt qZero rho) (h1 : qLt rho qOne) (hm : qLe (qSub b a) rho) :
    ∃ x : RatV3, ∃ W : RatV3, qLt qZero W ∧ qLt W (qOfInt (128 : Int)) ∧
      qLt x (qOfInt (128 : Int)) ∧ qLt (qNeg (qOfInt (128 : Int))) x ∧
      btl11_br (sinCut theta) x W ∧ btl11_br (sinRatCut a) x W ∧
      qLe W (qMul (qOfInt (8 : Int)) rho) := by
  have hab : qLe a b := bt2m_qLe_of_lt (hb a ha)
  have hmpos : qLt qZero (qSub b a) := bt2_qSub_pos (hb a ha)
  have hm1 : qLt (qSub b a) qOne := bt2m_qLt_of_le_lt hm h1
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen a hwa (bt2_qLe_trans hab hwb)
  have hrealsa : IsReal (sinRatCut a) := btl11_sinRatCut_isReal a h16a
  have hx0 : (sinRatCut a).L (qNeg qTwo) :=
    btl7_sin_ge_neg_one a h16a (qNeg qTwo) (by decide)
  have hMbu : upper (sinRatCut a) (qOfInt (64 : Int)) := fun s hs => btl5_sin_mem_lt a s h16a hs
  obtain ⟨x, hM0, _hrhoM, hxM, hxM', hxa, hax⟩ :=
    bt2n_bracket_data_at (sinRatCut a) hrealsa rho (qNeg qTwo) (qOfInt (64 : Int)) hx0 hMbu h0
  have hMle : qLe (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (64 : Int))) (qOfInt (70 : Int)) :=
    btl11_bracket_M_sin_le rho (bt2m_qLe_of_lt h0) (bt2m_qLe_of_lt h1)
  have hx70 : qLt x (qOfInt (128 : Int)) :=
    bt2_qLt_trans hxM (bt2m_qLt_of_le_lt hMle
      (by decide : qLt (qOfInt (70 : Int)) (qOfInt (128 : Int))))
  have hx72 : qLt (qNeg (qOfInt (72 : Int))) x := by
    have hneg : qLt (qNeg (qOfInt (72 : Int)))
        (qNeg (bt2n_bracket_M rho (qNeg qTwo) (qOfInt (64 : Int)))) :=
      bt2_qNeg_lt_neg (bt2m_qLt_of_le_lt hMle
        (by decide : qLt (qOfInt (70 : Int)) (qOfInt (72 : Int))))
    exact bt2_qLt_trans hneg hxM'
  have hu : (sinRatCut a).L (qSub x rho) := hxa (qSub x rho) (btl11_qLt_sub_self x rho h0)
  have hWq : qEq (qAdd (qAdd x rho) (qSub b a))
      (qAdd (qSub (qSub x rho) (qSub b a))
        (qSub (qAdd (qAdd x rho) (qSub b a)) (qSub (qSub x rho) (qSub b a)))) :=
    bt2_qEq_symm (bt2n_qAdd_qSub_cancel_left _ _)
  have h1s : cLe (ofRat (qSub (qSub x rho) (qSub b a))) (sinCut theta) :=
    btl9_sinCut_ge_mem theta a b (qSub x rho) ha hb hwa hwb hu
  have h2s : cLe (sinCut theta) (ofRat (qAdd (qAdd x rho) (qSub b a))) :=
    btl9_sinCut_le_of_upper theta a b (qAdd x rho) ha hb hwa hwb hab hlip hlipup hax
  have h3s : cLe (ofRat (qSub (qSub x rho) (qSub b a))) (sinRatCut a) :=
    bspx_ofRat_le_of
      (bt2_qLe_trans (btl11_qLe_sub_self (qSub x rho) (qSub b a) (bt2m_qLe_of_lt hmpos))
        (btl11_qLe_sub_self x rho (bt2m_qLe_of_lt h0))) hxa
  have h4s : cLe (sinRatCut a) (ofRat (qAdd (qAdd x rho) (qSub b a))) :=
    bspx_cLe_trans hax
      (bspx_ofRat_le (bt2m_qLe_self_add (a := qAdd x rho) (bt2m_qLe_of_lt hmpos)))
  refine ⟨qSub (qSub x rho) (qSub b a),
    qSub (qAdd (qAdd x rho) (qSub b a)) (qSub (qSub x rho) (qSub b a)), ?_, ?_, ?_, ?_,
    ⟨h1s, ?_⟩, ⟨h3s, ?_⟩, ?_⟩
  · exact btl11_W_pos x rho (qSub b a) h0 hmpos
  · exact btl11_W_lt128 x rho (qSub b a) h1 hm1
  · exact btl11_centre_high x rho (qSub b a) (qOfInt (128 : Int)) hx70 h0 hmpos
  · refine btl11_centre_low x rho (qSub b a) (qOfInt (72 : Int)) (qOfInt (74 : Int))
      (qOfInt (128 : Int)) hx72 h1 hm1 ?_ ?_
    · exact (by decide : qEq (qAdd (qAdd (qOfInt (72 : Int)) qOne) qOne) (qOfInt (74 : Int)))
    · exact (by decide : qLt (qNeg (qOfInt (128 : Int))) (qNeg (qOfInt (74 : Int))))
  · exact bspx_cLe_trans h2s (bspx_ofRat_le (bt2m_qLe_of_qEq hWq))
  · exact bspx_cLe_trans h4s (bspx_ofRat_le (bt2m_qLe_of_qEq hWq))
  · exact btl11_W_le x rho (qSub b a) (bt2m_qLe_of_lt h0) hm


/-! ---------------------------------------------------------------------------
4.  The two halves of the unit circle: both coordinates are trapped in one
    rational interval, squaring is the library product bracket, and the rational
    identity btl7_normSq_one supplies the value one.
--------------------------------------------------------------------------- -/

theorem btl11_sub_T (Xc Xs Dc Ds : RatV3) :
    qEq (qSub (qAdd (qAdd Xc Dc) (qAdd Xs Ds)) (qAdd (qAdd Dc Dc) (qAdd Ds Ds)))
      (qAdd (qSub Xc Dc) (qSub Xs Ds)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_add_T (Xc Xs Dc Ds : RatV3) :
    qEq (qAdd (qAdd (qSub Xc Dc) (qSub Xs Ds)) (qAdd (qAdd Dc Dc) (qAdd Ds Ds)))
      (qAdd (qAdd Xc Dc) (qAdd Xs Ds)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_half_pos (r : RatV3) (h : qLt qZero r) : qLt qZero (qMul qHalf r) :=
  bt2_qLt_zero_mul (by decide : qLt qZero qHalf) h

theorem btl11_half_lt_half (r : RatV3) (h : qLt r qOne) : qLt (qMul qHalf r) qHalf := by
  have hs : qLt (qMul qHalf r) (qMul qHalf qOne) :=
    bt2_qMul_lt_mul_left_pos h (by decide : qLt qZero qHalf)
  exact (bt2_qLt_congr_right (bt2_qMul_one qHalf)).mp hs

theorem btl11_half_le_self (r : RatV3) (h : qLe qZero r) : qLe (qMul qHalf r) r := by
  have hs : qLe (qMul qHalf r) (qMul qOne r) :=
    bt2m_qLe_mul_right (by decide : qLe qHalf qOne) h
  exact bt2m_qLe_congr (bt2_qEq_refl _) (btl6_one_mul r) hs

theorem btl11_unit_circle (hlip_sin : btl_lip_sin) (hlipup_sin : btl_sin_lip_up) (theta : Cut) :
    T_BT_3_2_unit_circle_stmt theta := by
  intro hwin
  have hIsCutCC : IsCut (cosCut theta) := btl5_cosCut_isCut theta hwin
  have hIsCutSS : IsCut (sinCut theta) := btl5_sinCut_isCut theta hwin
  have hnmA : no_max (cAdd (cMul (cosCut theta) (cosCut theta))
      (cMul (sinCut theta) (sinCut theta))) :=
    bt2n_no_max_cAdd _ _ (bt2_cMul_no_max (sinCut theta) (sinCut theta) hIsCutSS hIsCutSS)
  refine cEq_of_near hnmA (bt2n_no_max_ofRat qOne) ?_
  intro eps heps
  have hCpos : qLt qZero (qOfInt (1048576 : Int)) := by decide
  obtain ⟨rho0, hrho0pos, hrho0one, hrho0C⟩ := bt2n_small_delta_lt_one hCpos heps
  have hhalfpos : qLt qZero (qMul qHalf rho0) := btl11_half_pos rho0 hrho0pos
  have hhalfone : qLt (qMul qHalf rho0) qOne :=
    bt2_qLt_trans (btl11_half_lt_half rho0 hrho0one) (by decide : qLt qHalf qOne)
  have hrhole : qLe (qMul qHalf rho0) rho0 :=
    btl11_half_le_self rho0 (bt2m_qLe_of_lt hrho0pos)
  have hCrho : qLt (qMul (qOfInt (1048576 : Int)) (qMul qHalf rho0)) eps :=
    bt2m_qLt_of_le_lt
      (bt2m_qLe_mul_left hrhole (by decide : qLe qZero (qOfInt (1048576 : Int)))) hrho0C
  obtain ⟨a, b, ha, hb, hwa, hwb, hgap⟩ :=
    btl11_gap_bracket theta (qOfInt (4 : Int)) (qMul qHalf rho0) hwin hhalfpos
  have hab : qLe a b := bt2m_qLe_of_lt (hb a ha)
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen a hwa (bt2_qLe_trans hab hwb)
  obtain ⟨xc, Wc, hWc0, hWc128, hxc128, hxc128', hbrCC, hbrCA, hWcle⟩ :=
    btl11_cos_profile theta a b (qMul qHalf rho0) ha hb hwa hwb hhalfpos hhalfone
      (bt2m_qLe_of_lt hgap)
  obtain ⟨xs, Ws, hWs0, hWs128, hxs128, hxs128', hbrSS, hbrSA, hWsle⟩ :=
    btl11_sin_profile theta a b (qMul qHalf rho0) ha hb hwa hwb hlip_sin hlipup_sin
      hhalfpos hhalfone (bt2m_qLe_of_lt hgap)
  have hIsCutCA : IsCut (cosRatCut a) := (btsr_cos_isReal a h16a).1
  have hIsCutSA : IsCut (sinRatCut a) := (btl11_sinRatCut_isReal a h16a).1
  have hMc : qLt qZero (qOfInt (128 : Int)) := by decide
  have hbr1 := cMul_near_ofRat (cosCut theta) (cosCut theta) hIsCutCC hIsCutCC xc xc Wc
    (qOfInt (128 : Int)) hbrCC.1 hbrCC.2 hbrCC.1 hbrCC.2 hWc0 hWc128 hMc
    hxc128 hxc128' hxc128 hxc128'
  have hbr1r := cMul_near_ofRat (cosRatCut a) (cosRatCut a) hIsCutCA hIsCutCA xc xc Wc
    (qOfInt (128 : Int)) hbrCA.1 hbrCA.2 hbrCA.1 hbrCA.2 hWc0 hWc128 hMc
    hxc128 hxc128' hxc128 hxc128'
  have hbr2 := cMul_near_ofRat (sinCut theta) (sinCut theta) hIsCutSS hIsCutSS xs xs Ws
    (qOfInt (128 : Int)) hbrSS.1 hbrSS.2 hbrSS.1 hbrSS.2 hWs0 hWs128 hMc
    hxs128 hxs128' hxs128 hxs128'
  have hbr2r := cMul_near_ofRat (sinRatCut a) (sinRatCut a) hIsCutSA hIsCutSA xs xs Ws
    (qOfInt (128 : Int)) hbrSA.1 hbrSA.2 hbrSA.1 hbrSA.2 hWs0 hWs128 hMc
    hxs128 hxs128' hxs128 hxs128'
  have hAbr := cAdd_bracket hbr1.1 hbr1.2 hbr2.1 hbr2.2
  have hBbr := cAdd_bracket hbr1r.1 hbr1r.2 hbr2r.1 hbr2r.2
  have hEq : cEq (cAdd (cMul (cosRatCut a) (cosRatCut a))
      (cMul (sinRatCut a) (sinRatCut a))) (ofRat qOne) := btl7_normSq_one a h16a
  have hLle : qLe (qAdd (qSub (qMul xc xc) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qSub (qMul xs xs) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) qOne :=
    btl11_qLe_of_ofRat_cLe (bspx_cLe_trans hBbr.1 (fun q hq => (hEq q).mp hq))
  have hUge : qLe qOne (qAdd (qAdd (qMul xc xc) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qAdd (qMul xs xs) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) :=
    btl11_qLe_of_ofRat_cLe (bspx_cLe_trans (fun q hq => (hEq q).mpr hq) hBbr.2)
  have hDc : qLe (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
      (qMul (qOfInt (8192 : Int)) (qMul qHalf rho0)) := by
    have h1 : qLe (qMul (qOfInt (128 : Int)) Wc)
        (qMul (qOfInt (128 : Int)) (qMul (qOfInt (8 : Int)) (qMul qHalf rho0))) :=
      bt2m_qLe_mul_left hWcle (by decide : qLe qZero (qOfInt (128 : Int)))
    have h2 : qEq (qMul (qOfInt (128 : Int)) (qMul (qOfInt (8 : Int)) (qMul qHalf rho0)))
        (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0)) := btl6_mul_mul _ 128 8
    have h3 : qLe (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
        (qMul (qOfInt (8 : Int)) (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0))) :=
      bt2m_qLe_mul_left (bt2_qLe_trans h1 (bt2m_qLe_of_qEq h2))
        (by decide : qLe qZero (qOfInt (8 : Int)))
    have h4 : qEq (qMul (qOfInt (8 : Int)) (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0)))
        (qMul (qOfInt (8192 : Int)) (qMul qHalf rho0)) := btl6_mul_mul _ 8 1024
    exact bt2_qLe_trans h3 (bt2m_qLe_of_qEq h4)
  have hDs : qLe (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
      (qMul (qOfInt (8192 : Int)) (qMul qHalf rho0)) := by
    have h1 : qLe (qMul (qOfInt (128 : Int)) Ws)
        (qMul (qOfInt (128 : Int)) (qMul (qOfInt (8 : Int)) (qMul qHalf rho0))) :=
      bt2m_qLe_mul_left hWsle (by decide : qLe qZero (qOfInt (128 : Int)))
    have h2 : qEq (qMul (qOfInt (128 : Int)) (qMul (qOfInt (8 : Int)) (qMul qHalf rho0)))
        (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0)) := btl6_mul_mul _ 128 8
    have h3 : qLe (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
        (qMul (qOfInt (8 : Int)) (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0))) :=
      bt2m_qLe_mul_left (bt2_qLe_trans h1 (bt2m_qLe_of_qEq h2))
        (by decide : qLe qZero (qOfInt (8 : Int)))
    have h4 : qEq (qMul (qOfInt (8 : Int)) (qMul (qOfInt (1024 : Int)) (qMul qHalf rho0)))
        (qMul (qOfInt (8192 : Int)) (qMul qHalf rho0)) := btl6_mul_mul _ 8 1024
    exact bt2_qLe_trans h3 (bt2m_qLe_of_qEq h4)
  have hT1 : qLe (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qMul (qOfInt (16384 : Int)) (qMul qHalf rho0)) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hDc hDc) (btl6_add_mul _ 8192 8192)
  have hT2 : qLe (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))
      (qMul (qOfInt (16384 : Int)) (qMul qHalf rho0)) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hDs hDs) (btl6_add_mul _ 8192 8192)
  have hT : qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))))
      (qMul (qOfInt (32768 : Int)) (qMul qHalf rho0)) :=
    bt2_qLe_trans (bt2m_v_qLe_add2 hT1 hT2) (btl6_add_mul _ 16384 16384)
  have hTle : qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) eps :=
    bt2_qLe_trans hT (bt2_qLe_trans (btl6_mono_mul _ (bt2m_qLe_of_lt hhalfpos) 32768 1048576
      (by decide)) (bt2m_qLe_of_lt hCrho))
  have hlow : qLe (qSub qOne eps) (qAdd (qSub (qMul xc xc)
      (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qSub (qMul xs xs) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) :=
    bt2_qLe_trans (bspx_qSub_le_radius (x := qOne)
        (d := qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
          (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
          (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws))
          (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) (d' := eps) hTle)
      (bt2_qLe_trans (btl11_qSub_le_left hUge)
        (bt2m_qLe_of_qEq (btl11_sub_T (qMul xc xc) (qMul xs xs)
          (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
          (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))))
  have hupper : qLe (qAdd (qAdd (qMul xc xc) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc)))
      (qAdd (qMul xs xs) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))) (qAdd qOne eps) :=
    bt2_qLe_trans
      (bt2m_qLe_of_qEq (bt2_qEq_symm (btl11_add_T (qMul xc xc) (qMul xs xs)
        (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Wc))
        (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) Ws)))))
      (bt2m_v_qLe_add2 hLle hTle)
  exact ⟨qOne, bspx_cLe_trans (bspx_ofRat_le hlow) hAbr.1,
    bspx_cLe_trans hAbr.2 (bspx_ofRat_le hupper),
    bspx_ofRat_le (btl11_qLe_sub_self qOne eps (bt2m_qLe_of_lt heps)),
    bspx_ofRat_le (bt2m_qLe_self_add (a := qOne) (bt2m_qLe_of_lt heps))⟩


/-- A cut trapped in the two shares z - K and z + K. -/
def btl11_cbr (U : Cut) (z K : RatV3) : Prop :=
  cLe (ofRat (qSub z K)) U ∧ cLe U (ofRat (qAdd z K))

/-- Two cuts trapped in the same shares z - eps and z + eps. -/
def btl11_out4 (A B : Cut) (z eps : RatV3) : Prop :=
  btl11_cbr A z eps ∧ btl11_cbr B z eps

theorem btl11_widen_br {U : Cut} {x W d : RatV3} (h : btl11_br U x W) (hd : qLe W d) :
    btl11_br U x d :=
  ⟨h.1, bspx_cLe_trans h.2 (bspx_ofRat_le (bspx_qAdd_le_radius (x := x) hd))⟩

theorem btl11_br_cEq {U V : Cut} {x W : RatV3} (h : btl11_br U x W) (he : cEq U V) :
    btl11_br V x W :=
  ⟨bspx_cLe_trans h.1 (fun q hq => (he q).mp hq),
    bspx_cLe_trans (fun q hq => (he q).mpr hq) h.2⟩

theorem btl11_cSub_low (X Y D : RatV3) :
    qEq (qSub (qSub X Y) (qAdd D D)) (qSub (qSub X D) (qAdd Y D)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_cSub_up (X Y D : RatV3) :
    qEq (qSub (qAdd X D) (qSub Y D)) (qAdd (qSub X Y) (qAdd D D)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_cAdd_low (X Y D : RatV3) :
    qEq (qSub (qAdd X Y) (qAdd D D)) (qAdd (qSub X D) (qSub Y D)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_cAdd_up (X Y D : RatV3) :
    qEq (qAdd (qAdd X D) (qAdd Y D)) (qAdd (qAdd X Y) (qAdd D D)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem btl11_mulbr {A B : Cut} (hA : IsCut A) (hB : IsCut B) {xa xb W M : RatV3}
    (ha : btl11_br A xa W) (hb : btl11_br B xb W)
    (hW0 : qLt qZero W) (hWM : qLt W M) (hM0 : qLt qZero M)
    (hxa : qLt xa M) (hxa' : qLt (qNeg M) xa) (hxb : qLt xb M) (hxb' : qLt (qNeg M) xb) :
    cLe (ofRat (qSub (qMul xa xb) (qMul (qOfInt (8 : Int)) (qMul M W)))) (cMul A B) ∧
      cLe (cMul A B) (ofRat (qAdd (qMul xa xb) (qMul (qOfInt (8 : Int)) (qMul M W)))) :=
  cMul_near_ofRat A B hA hB xa xb W M ha.1 ha.2 hb.1 hb.2 hW0 hWM hM0 hxa hxa' hxb hxb'

theorem btl11_merge {A B R : Cut} {xa Wa Z D : RatV3}
    (hA : btl11_br A xa Wa) (hR : btl11_br R xa Wa)
    (hRZ : cLe (ofRat (qSub Z (qAdd D D))) R) (hRZu : cLe R (ofRat (qAdd Z (qAdd D D))))
    (hBL : cLe (ofRat (qSub Z (qAdd D D))) B) (hBU : cLe B (ofRat (qAdd Z (qAdd D D))))
    (_hD0 : qLe qZero D) (hWa0 : qLe qZero Wa) :
    btl11_cbr A Z (qAdd (qAdd D D) Wa) ∧ btl11_cbr B Z (qAdd (qAdd D D) Wa) := by
  have h1 : qLe (qSub Z (qAdd D D)) (qAdd xa Wa) :=
    btl11_qLe_of_ofRat_cLe (bspx_cLe_trans hRZ hR.2)
  have h2 : qLe xa (qAdd Z (qAdd D D)) :=
    btl11_qLe_of_ofRat_cLe (bspx_cLe_trans hR.1 hRZu)
  have hlowsub : qLe (qSub (qSub Z (qAdd D D)) Wa) xa := bspx_le_sub_of _ _ Wa h1
  have hKq : qEq (qSub Z (qAdd (qAdd D D) Wa)) (qSub (qSub Z (qAdd D D)) Wa) := by
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
      Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have h2D : qLe (qAdd D D) (qAdd (qAdd D D) Wa) :=
    bt2m_qLe_self_add (a := qAdd D D) hWa0
  have hup1 : qLe (qAdd xa Wa) (qAdd (qAdd Z (qAdd D D)) Wa) := bt2m_qLe_add_right h2
  have hup2 : qEq (qAdd (qAdd Z (qAdd D D)) Wa) (qAdd Z (qAdd (qAdd D D) Wa)) :=
    bt2_qAdd_assoc Z (qAdd D D) Wa
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine bspx_cLe_trans (bspx_ofRat_le ?_) hA.1
    exact bt2_qLe_trans (bt2m_qLe_of_qEq hKq) hlowsub
  · refine bspx_cLe_trans hA.2 (bspx_ofRat_le ?_)
    exact bt2_qLe_trans hup1 (bt2m_qLe_of_qEq hup2)
  · refine bspx_cLe_trans (bspx_ofRat_le ?_) hBL
    exact bspx_qSub_le_radius (x := Z) h2D
  · have hq : qLe (qAdd Z (qAdd D D)) (qAdd Z (qAdd (qAdd D D) Wa)) :=
      bt2m_qLe_add_left (c := Z) h2D
    exact bspx_cLe_trans hBU (bspx_ofRat_le hq)

/-- The halved small parameter, the common bracket width, and the product width
of one product bracket, all as reducible abbreviations. -/
@[reducible] def btl11_dc (r : RatV3) : RatV3 := qMul qHalf r

@[reducible] def btl11_dcw (r : RatV3) : RatV3 := qMul (qOfInt (16 : Int)) (btl11_dc r)

@[reducible] def btl11_Dv (r : RatV3) : RatV3 :=
  qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r))

theorem btl11_two_widen (dc : RatV3) :
    qLe (qMul (qOfInt (8 : Int)) (qAdd dc dc)) (qMul (qOfInt (16 : Int)) dc) :=
  bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qMul_distrib (qOfInt (8 : Int)) dc dc))
    (btl6_add_mul dc 8 8)

theorem btl11_D_le (r : RatV3) :
    qLe (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r))) (qMul (qOfInt (16384 : Int)) (btl11_dc r)) := by
  have h1 : qEq (qMul (qOfInt (128 : Int)) (qMul (qOfInt (16 : Int)) (btl11_dc r)))
      (qMul (qOfInt (2048 : Int)) (btl11_dc r)) := btl6_mul_mul (btl11_dc r) 128 16
  have h2 : qEq (qMul (qOfInt (8 : Int)) (qMul (qOfInt (2048 : Int)) (btl11_dc r)))
      (qMul (qOfInt (16384 : Int)) (btl11_dc r)) := btl6_mul_mul (btl11_dc r) 8 2048
  exact bt2_qLe_trans
    (bt2m_qLe_mul_left (bt2m_qLe_of_qEq h1) (by decide : qLe qZero (qOfInt (8 : Int))))
    (bt2m_qLe_of_qEq h2)

theorem btl11_D_pos (r : RatV3) (h : qLt qZero (btl11_dc r)) : qLt qZero (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r))) :=
  bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (8 : Int)))
    (bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (128 : Int)))
      (bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (16 : Int))) h))

theorem btl11_K_le (r W : RatV3) (h0 : qLe qZero (btl11_dc r))
    (hW : qLe W (qMul (qOfInt (16 : Int)) (btl11_dc r))) :
    qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r)))) W) (qMul (qOfInt (65536 : Int)) (btl11_dc r)) := by
  have hD := btl11_D_le r
  have h1 : qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw r)))) W)
      (qAdd (qAdd (qMul (qOfInt (16384 : Int)) (btl11_dc r))
        (qMul (qOfInt (16384 : Int)) (btl11_dc r)))
        (qMul (qOfInt (16 : Int)) (btl11_dc r))) :=
    bt2m_v_qLe_add2 (bt2m_v_qLe_add2 hD hD) hW
  have h2 : qLe (qAdd (qMul (qOfInt (16384 : Int)) (btl11_dc r))
      (qMul (qOfInt (16384 : Int)) (btl11_dc r))) (qMul (qOfInt (32768 : Int)) (btl11_dc r)) :=
    btl6_add_mul (btl11_dc r) 16384 16384
  have h3 : qLe (qAdd (qAdd (qMul (qOfInt (16384 : Int)) (btl11_dc r))
      (qMul (qOfInt (16384 : Int)) (btl11_dc r))) (qMul (qOfInt (16 : Int)) (btl11_dc r)))
      (qMul (qOfInt (32784 : Int)) (btl11_dc r)) :=
    bt2_qLe_trans
      (bt2m_v_qLe_add2 h2 (bt3a_qLe_refl (qMul (qOfInt (16 : Int)) (btl11_dc r))))
      (btl6_add_mul (btl11_dc r) 32768 16)
  exact bt2_qLe_trans h1
    (bt2_qLe_trans h3 (btl6_mono_mul (btl11_dc r) h0 32784 65536 (by decide)))

theorem btl11_win4 (theta : Cut) (hwin : InWindow (qOfInt (2 : Int)) theta) :
    InWindow (qOfInt (4 : Int)) theta := by
  refine ⟨hwin.1, ?_, ?_⟩
  · obtain ⟨qT, hqT, hnq⟩ := hwin.2.1
    exact ⟨qT, hqT, fun hlt => hnq (bt2_qLt_of_lt_le hlt
      (by decide : qLe (qNeg (qOfInt (4 : Int))) (qNeg (qOfInt (2 : Int)))))⟩
  · obtain ⟨qT, hqT, hnq⟩ := hwin.2.2
    exact ⟨qT, bt2_qLt_of_lt_le hqT (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int))), hnq⟩

theorem btl11_hom_near (hlip_sin : btl_lip_sin) (hlipup_sin : btl_sin_lip_up)
    (theta phi : Cut) (hwinT : InWindow (bt3Ratio 2 1 (by decide)) theta)
    (hwinP : InWindow (bt3Ratio 2 1 (by decide)) phi)
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ zre : RatV3, ∃ zim : RatV3,
      btl11_out4 (cosCut (cAdd theta phi))
        (cSub (cMul (cosCut theta) (cosCut phi)) (cMul (sinCut theta) (sinCut phi))) zre eps ∧
      btl11_out4 (sinCut (cAdd theta phi))
        (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi))) zim eps := by
  have hT4 : InWindow (qOfInt (4 : Int)) theta := btl11_win4 theta hwinT
  have hP4 : InWindow (qOfInt (4 : Int)) phi := btl11_win4 phi hwinP
  have hccT : IsCut (cosCut theta) := btl5_cosCut_isCut theta hT4
  have hssT : IsCut (sinCut theta) := btl5_sinCut_isCut theta hT4
  have hccP : IsCut (cosCut phi) := btl5_cosCut_isCut phi hP4
  have hssP : IsCut (sinCut phi) := btl5_sinCut_isCut phi hP4
  have hCpos : qLt qZero (qOfInt (1048576 : Int)) := by decide
  obtain ⟨rho0, hrho0pos, hrho0one, hrho0C⟩ := bt2n_small_delta_lt_one hCpos heps
  have hdc0 : qLt qZero (btl11_dc rho0) := btl11_half_pos rho0 hrho0pos
  have hdchalf : qLt (btl11_dc rho0) qHalf := btl11_half_lt_half rho0 hrho0one
  have hdcle0 : qLe qZero (btl11_dc rho0) := bt2m_qLe_of_lt hdc0
  have hdcle : qLe (btl11_dc rho0) rho0 :=
    btl11_half_le_self rho0 (bt2m_qLe_of_lt hrho0pos)
  have hdc1 : qLt (btl11_dc rho0) qOne :=
    bt2_qLt_trans hdchalf (by decide : qLt qHalf qOne)
  have hCrho : qLt (qMul (qOfInt (1048576 : Int)) (btl11_dc rho0)) eps :=
    bt2m_qLt_of_le_lt
      (bt2m_qLe_mul_left hdcle (by decide : qLe qZero (qOfInt (1048576 : Int)))) hrho0C
  obtain ⟨a, b, ha, hb, hwa, hwb, hgapT⟩ :=
    btl11_gap_bracket theta (qOfInt (2 : Int)) (btl11_dc rho0) hwinT hdc0
  obtain ⟨c, d, hc, hd, hwc, hwd, hgapP⟩ :=
    btl11_gap_bracket phi (qOfInt (2 : Int)) (btl11_dc rho0) hwinP hdc0
  have hab : qLe a b := bt2m_qLe_of_lt (hb a ha)
  have hcd : qLe c d := bt2m_qLe_of_lt (hd c hc)
  have hwa4 : qLe (qOfInt (-4 : Int)) a :=
    bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) (qNeg (qOfInt (2 : Int)))) hwa
  have hwb4 : qLe b (qOfInt (4 : Int)) :=
    bt2_qLe_trans hwb (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int)))
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb4
  have hwc4 : qLe (qOfInt (-4 : Int)) c :=
    bt2_qLe_trans (by decide : qLe (qOfInt (-4 : Int)) (qNeg (qOfInt (2 : Int)))) hwc
  have hwd4 : qLe d (qOfInt (4 : Int)) :=
    bt2_qLe_trans hwd (by decide : qLe (qOfInt (2 : Int)) (qOfInt (4 : Int)))
  have hc4 : qLe c (qOfInt (4 : Int)) := bt2_qLe_trans hcd hwd4
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa4 ha4
  have h16c : qLe (qMul c c) (qOfInt (16 : Int)) := btl_sq_le_sixteen c hwc4 hc4
  obtain ⟨xcT, WcT, hWcT0, hWcT128, hxcT128, hxcT128', hbrCa, hbrCca, hWcTle⟩ :=
    btl11_cos_profile theta a b (btl11_dc rho0) ha hb hwa4 hwb4 hdc0 hdc1
      (bt2m_qLe_of_lt hgapT)
  obtain ⟨xsT, WsT, hWsT0, hWsT128, hxsT128, hxsT128', hbrSa, hbrSsa, hWsTle⟩ :=
    btl11_sin_profile theta a b (btl11_dc rho0) ha hb hwa4 hwb4 hlip_sin hlipup_sin
      hdc0 hdc1 (bt2m_qLe_of_lt hgapT)
  obtain ⟨xcP, WcP, hWcP0, hWcP128, hxcP128, hxcP128', hbrCb, hbrCcb, hWcPle⟩ :=
    btl11_cos_profile phi c d (btl11_dc rho0) hc hd hwc4 hwd4 hdc0 hdc1
      (bt2m_qLe_of_lt hgapP)
  obtain ⟨xsP, WsP, hWsP0, hWsP128, hxsP128, hxsP128', hbrSb, hbrSsb, hWsPle⟩ :=
    btl11_sin_profile phi c d (btl11_dc rho0) hc hd hwc4 hwd4 hlip_sin hlipup_sin
      hdc0 hdc1 (bt2m_qLe_of_lt hgapP)
  have hnmT : no_max theta := hT4.1.1.2.2.2.2
  have hnmP : no_max phi := hP4.1.1.2.2.2.2
  have haS : (cAdd theta phi).L (qAdd a c) := by
    obtain ⟨xA, hxA, haxA⟩ := hnmT a ha
    obtain ⟨yC, hyC, hcyC⟩ := hnmP c hc
    exact ⟨xA, yC, hxA, hyC, bt2_qAdd_lt_add haxA hcyC⟩
  have hbS : upper (cAdd theta phi) (qAdd b d) := by
    rintro q ⟨x, y, hx, hy, hq⟩
    exact bt2_qLt_trans hq (bt2_qAdd_lt_add (hb x hx) (hd y hy))
  have hwaS : qLe (qOfInt (-4 : Int)) (qAdd a c) := by
    have h1 : qLe (qAdd (qNeg (qOfInt (2 : Int))) (qNeg (qOfInt (2 : Int)))) (qAdd a c) :=
      bt2m_v_qLe_add2 hwa hwc
    have h2 : qEq (qAdd (qNeg (qOfInt (2 : Int))) (qNeg (qOfInt (2 : Int))))
        (qOfInt (-4 : Int)) := by decide
    exact bt2m_qLe_congr (bt2_qEq_symm h2) (bt2_qEq_refl _) h1
  have hwbS : qLe (qAdd b d) (qOfInt (4 : Int)) := by
    have h1 : qLe (qAdd b d) (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) :=
      bt2m_v_qLe_add2 hwb hwd
    have h2 : qEq (qAdd (qOfInt (2 : Int)) (qOfInt (2 : Int))) (qOfInt (4 : Int)) := by decide
    exact bt2m_qLe_congr (bt2_qEq_refl _) h2 h1
  have hgapS : qLt (qSub (qAdd b d) (qAdd a c)) (qAdd (btl11_dc rho0) (btl11_dc rho0)) := by
    have he : qEq (qSub (qAdd b d) (qAdd a c)) (qAdd (qSub b a) (qSub d c)) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg,
        Int.neg_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact (bt2_qLt_congr_left he).mpr (bt2_qAdd_lt_add hgapT hgapP)
  have h2dc0 : qLt qZero (qAdd (btl11_dc rho0) (btl11_dc rho0)) :=
    bt2m_add_pos hdcle0 hdc0
  have h2dc1 : qLt (qAdd (btl11_dc rho0) (btl11_dc rho0)) qOne :=
    (bt2_qLt_congr_right (btl2_half_add_half qOne)).mp (bt2_qAdd_lt_add hdchalf hdchalf)
  obtain ⟨xcS, WcS, hWcS0, hWcS128, hxcS128, hxcS128', hbrCS, hbrCcbS, hWcSle⟩ :=
    btl11_cos_profile (cAdd theta phi) (qAdd a c) (qAdd b d)
      (qAdd (btl11_dc rho0) (btl11_dc rho0)) haS hbS hwaS hwbS h2dc0 h2dc1
      (bt2m_qLe_of_lt hgapS)
  obtain ⟨xsS, WsS, hWsS0, hWsS128, hxsS128, hxsS128', hbrSS, hbrSsbS, hWsSle⟩ :=
    btl11_sin_profile (cAdd theta phi) (qAdd a c) (qAdd b d)
      (qAdd (btl11_dc rho0) (btl11_dc rho0)) haS hbS hwaS hwbS hlip_sin hlipup_sin
      h2dc0 h2dc1 (bt2m_qLe_of_lt hgapS)
  have habS : qLe (qAdd a c) (qAdd b d) := bt2m_v_qLe_add2 hab hcd
  have h16ac : qLe (qMul (qAdd a c) (qAdd a c)) (qOfInt (16 : Int)) :=
    btl_sq_le_sixteen (qAdd a c) hwaS (bt2_qLe_trans habS hwbS)
  have hExp := btl6_expRat_add a c h16a h16c h16ac
  have hdcw0 : qLt qZero (btl11_dcw rho0) :=
    bt2_qLt_zero_mul (by decide : qLt qZero (qOfInt (16 : Int))) hdc0
  have hdcw128 : qLt (btl11_dcw rho0) (qOfInt (128 : Int)) := by
    have h1 : qLt (btl11_dcw rho0) (qMul (qOfInt (16 : Int)) qHalf) :=
      bt2_qMul_lt_mul_left_pos hdchalf (by decide : qLt qZero (qOfInt (16 : Int)))
    have h3 : qLt (qMul (qOfInt (16 : Int)) qHalf) (qOfInt (128 : Int)) :=
      bt2m_qLt_of_le_lt
        (bt2m_qLe_of_qEq (by decide : qEq (qMul (qOfInt (16 : Int)) qHalf) (qOfInt (8 : Int))))
        (by decide : qLt (qOfInt (8 : Int)) (qOfInt (128 : Int)))
    exact bt2_qLt_trans h1 h3
  have hM0 : qLt qZero (qOfInt (128 : Int)) := by decide
  have hwidT : forall W : RatV3, qLe W (qMul (qOfInt (8 : Int)) (btl11_dc rho0)) ->
      qLe W (btl11_dcw rho0) := fun W hW =>
    bt2_qLe_trans hW (btl6_mono_mul (btl11_dc rho0) hdcle0 8 16 (by decide))
  have hwidS : forall W : RatV3,
      qLe W (qMul (qOfInt (8 : Int)) (qAdd (btl11_dc rho0) (btl11_dc rho0))) ->
      qLe W (btl11_dcw rho0) := fun W hW =>
    bt2_qLe_trans hW (btl11_two_widen (btl11_dc rho0))
  have hbrcTT := btl11_mulbr hccT hccP
    (btl11_widen_br hbrCa (hwidT WcT hWcTle))
    (btl11_widen_br hbrCb (hwidT WcP hWcPle)) hdcw0 hdcw128 hM0
    hxcT128 hxcT128' hxcP128 hxcP128'
  have hbrcAA := btl11_mulbr ((btsr_cos_isReal a h16a).1) ((btsr_cos_isReal c h16c).1)
    (btl11_widen_br hbrCca (hwidT WcT hWcTle))
    (btl11_widen_br hbrCcb (hwidT WcP hWcPle)) hdcw0 hdcw128 hM0
    hxcT128 hxcT128' hxcP128 hxcP128'
  have hbrsTT := btl11_mulbr hssT hssP
    (btl11_widen_br hbrSa (hwidT WsT hWsTle))
    (btl11_widen_br hbrSb (hwidT WsP hWsPle)) hdcw0 hdcw128 hM0
    hxsT128 hxsT128' hxsP128 hxsP128'
  have hbrsAA := btl11_mulbr (btl11_sinRatCut_isReal a h16a).1 (btl11_sinRatCut_isReal c h16c).1
    (btl11_widen_br hbrSsa (hwidT WsT hWsTle))
    (btl11_widen_br hbrSsb (hwidT WsP hWsPle)) hdcw0 hdcw128 hM0
    hxsT128 hxsT128' hxsP128 hxsP128'
  have hbrst := btl11_mulbr hccT hssP
    (btl11_widen_br hbrCa (hwidT WcT hWcTle))
    (btl11_widen_br hbrSb (hwidT WsP hWsPle)) hdcw0 hdcw128 hM0
    hxcT128 hxcT128' hxsP128 hxsP128'
  have hbrstA := btl11_mulbr (btsr_cos_isReal a h16a).1 (btl11_sinRatCut_isReal c h16c).1
    (btl11_widen_br hbrCca (hwidT WcT hWcTle))
    (btl11_widen_br hbrSsb (hwidT WsP hWsPle)) hdcw0 hdcw128 hM0
    hxcT128 hxcT128' hxsP128 hxsP128'
  have hbrts := btl11_mulbr hssT hccP
    (btl11_widen_br hbrSa (hwidT WsT hWsTle))
    (btl11_widen_br hbrCb (hwidT WcP hWcPle)) hdcw0 hdcw128 hM0
    hxsT128 hxsT128' hxcP128 hxcP128'
  have hbrtsA := btl11_mulbr (btl11_sinRatCut_isReal a h16a).1 (btsr_cos_isReal c h16c).1
    (btl11_widen_br hbrSsa (hwidT WsT hWsTle))
    (btl11_widen_br hbrCcb (hwidT WcP hWcPle)) hdcw0 hdcw128 hM0
    hxsT128 hxsT128' hxcP128 hxcP128'
  have hD0le : qLe qZero (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) := bt2m_qLe_of_lt (btl11_D_pos rho0 hdc0)
  have hreRl : cLe (ofRat (qSub (qSub (qMul xcT xcP) (qMul xsT xsP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cSub (cMul (cosCut theta) (cosCut phi)) (cMul (sinCut theta) (sinCut phi))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2m_qLe_of_qEq
      (btl11_cSub_low (qMul xcT xcP) (qMul xsT xsP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (btl6_cSub_br hbrcTT.1 hbrcTT.2 hbrsTT.1 hbrsTT.2).1
  have hreRu : cLe (cSub (cMul (cosCut theta) (cosCut phi)) (cMul (sinCut theta) (sinCut phi)))
      (ofRat (qAdd (qSub (qMul xcT xcP) (qMul xsT xsP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))))) :=
    bspx_cLe_trans (btl6_cSub_br hbrcTT.1 hbrcTT.2 hbrsTT.1 hbrsTT.2).2
      (bspx_ofRat_le (bt2m_qLe_of_qEq
        (btl11_cSub_up (qMul xcT xcP) (qMul xsT xsP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
  have hreRl' : cLe (ofRat (qSub (qSub (qMul xcT xcP) (qMul xsT xsP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cSub (cMul (cosRatCut a) (cosRatCut c)) (cMul (sinRatCut a) (sinRatCut c))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2m_qLe_of_qEq
      (btl11_cSub_low (qMul xcT xcP) (qMul xsT xsP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (btl6_cSub_br hbrcAA.1 hbrcAA.2 hbrsAA.1 hbrsAA.2).1
  have hreRu' : cLe (cSub (cMul (cosRatCut a) (cosRatCut c)) (cMul (sinRatCut a) (sinRatCut c)))
      (ofRat (qAdd (qSub (qMul xcT xcP) (qMul xsT xsP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))))) :=
    bspx_cLe_trans (btl6_cSub_br hbrcAA.1 hbrcAA.2 hbrsAA.1 hbrsAA.2).2
      (bspx_ofRat_le (bt2m_qLe_of_qEq
        (btl11_cSub_up (qMul xcT xcP) (qMul xsT xsP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
  have hbrRre : btl11_br (cSub (cMul (cosRatCut a) (cosRatCut c)) (cMul (sinRatCut a) (sinRatCut c)))
      xcS WcS := btl11_br_cEq hbrCcbS hExp.1
  have hmergeRe := btl11_merge hbrCS hbrRre hreRl' hreRu' hreRl hreRu hD0le
    (bt2m_qLe_of_lt hWcS0)
  have hKre : qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))) WcS) eps :=
    bt2_qLe_trans (btl11_K_le rho0 WcS hdcle0 (hwidS WcS hWcSle))
      (bt2_qLe_trans (btl6_mono_mul (btl11_dc rho0) hdcle0 65536 1048576 (by decide))
        (bt2m_qLe_of_lt hCrho))
  have hreOut : btl11_out4 (cosCut (cAdd theta phi))
      (cSub (cMul (cosCut theta) (cosCut phi)) (cMul (sinCut theta) (sinCut phi)))
      (qSub (qMul xcT xcP) (qMul xsT xsP)) eps :=
    ⟨bt2n_cLe_squeeze hKre hmergeRe.1.1 hmergeRe.1.2,
      bt2n_cLe_squeeze hKre hmergeRe.2.1 hmergeRe.2.2⟩
  have himRl : cLe (ofRat (qSub (qAdd (qMul xcT xsP) (qMul xsT xcP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2m_qLe_of_qEq
      (btl11_cAdd_low (qMul xcT xsP) (qMul xsT xcP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cAdd_bracket hbrst.1 hbrst.2 hbrts.1 hbrts.2).1
  have himRu : cLe (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi)))
      (ofRat (qAdd (qAdd (qMul xcT xsP) (qMul xsT xcP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))))) :=
    bspx_cLe_trans (cAdd_bracket hbrst.1 hbrst.2 hbrts.1 hbrts.2).2
      (bspx_ofRat_le (bt2m_qLe_of_qEq
        (btl11_cAdd_up (qMul xcT xsP) (qMul xsT xcP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
  have himRl' : cLe (ofRat (qSub (qAdd (qMul xcT xsP) (qMul xsT xcP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cAdd (cMul (cosRatCut a) (sinRatCut c)) (cMul (sinRatCut a) (cosRatCut c))) :=
    bspx_cLe_trans (bspx_ofRat_le (bt2m_qLe_of_qEq
      (btl11_cAdd_low (qMul xcT xsP) (qMul xsT xcP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
      (cAdd_bracket hbrstA.1 hbrstA.2 hbrtsA.1 hbrtsA.2).1
  have himRu' : cLe (cAdd (cMul (cosRatCut a) (sinRatCut c)) (cMul (sinRatCut a) (cosRatCut c)))
      (ofRat (qAdd (qAdd (qMul xcT xsP) (qMul xsT xcP)) (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))))) :=
    bspx_cLe_trans (cAdd_bracket hbrstA.1 hbrstA.2 hbrtsA.1 hbrtsA.2).2
      (bspx_ofRat_le (bt2m_qLe_of_qEq
        (btl11_cAdd_up (qMul xcT xsP) (qMul xsT xcP) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))))))
  have hbrRim : btl11_br (cAdd (cMul (cosRatCut a) (sinRatCut c)) (cMul (sinRatCut a) (cosRatCut c)))
      xsS WsS := btl11_br_cEq hbrSsbS hExp.2
  have hmergeIm := btl11_merge hbrSS hbrRim himRl' himRu' himRl himRu hD0le
    (bt2m_qLe_of_lt hWsS0)
  have hKim : qLe (qAdd (qAdd (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0))) (qMul (qOfInt (8 : Int)) (qMul (qOfInt (128 : Int)) (btl11_dcw rho0)))) WsS) eps :=
    bt2_qLe_trans (btl11_K_le rho0 WsS hdcle0 (hwidS WsS hWsSle))
      (bt2_qLe_trans (btl6_mono_mul (btl11_dc rho0) hdcle0 65536 1048576 (by decide))
        (bt2m_qLe_of_lt hCrho))
  have himOut : btl11_out4 (sinCut (cAdd theta phi))
      (cAdd (cMul (cosCut theta) (sinCut phi)) (cMul (sinCut theta) (cosCut phi)))
      (qAdd (qMul xcT xsP) (qMul xsT xcP)) eps :=
    ⟨bt2n_cLe_squeeze hKim hmergeIm.1.1 hmergeIm.1.2,
      bt2n_cLe_squeeze hKim hmergeIm.2.1 hmergeIm.2.2⟩
  exact ⟨_, _, hreOut, himOut⟩

theorem btl11_hom (hlip_sin : btl_lip_sin) (hlipup_sin : btl_sin_lip_up) (theta phi : Cut) :
    T_BT_3_2_hom_stmt theta phi := by
  intro hwinT hwinP
  refine ⟨?_, ?_⟩
  · refine cEq_of_near (btl_no_max_cosCut (cAdd theta phi))
      (bt2n_no_max_cAdd _ _ (bt2n_no_max_cNeg _)) ?_
    intro eps heps
    obtain ⟨zre, _zim, hre, _him⟩ :=
      btl11_hom_near hlip_sin hlipup_sin theta phi hwinT hwinP eps heps
    exact ⟨zre, hre.1.1, hre.1.2, hre.2.1, hre.2.2⟩
  · refine cEq_of_near (btl_no_max_sinCut (cAdd theta phi))
      (bt2n_no_max_cAdd _ _ (bt2_cMul_no_max (sinCut theta) (cosCut phi)
        (btl5_sinCut_isCut theta (btl11_win4 theta hwinT))
        (btl5_cosCut_isCut phi (btl11_win4 phi hwinP)))) ?_
    intro eps heps
    obtain ⟨_zre, zim, _hre, him⟩ :=
      btl11_hom_near hlip_sin hlipup_sin theta phi hwinT hwinP eps heps
    exact ⟨zim, him.1.1, him.1.2, him.2.1, him.2.2⟩

end Qubiticks
