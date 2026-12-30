import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs

set_option linter.unusedSimpArgs false

/-!
T.BT.3.2 — lifting the rational cosine and sine cuts to cut arguments.

The spec defines cosCut theta as the lower set of the q for which SOME rational bracket
a <= theta <= b of the cut has q + (b - a) below cos_s a.  The two facts that turn that into a
bracket at a CHOSEN pair (a, b):

* the inclusion INTO cosCut needs nothing;
* the inclusion OUT OF cosCut turns any witness (a', b') into a bracket at the chosen a, and
  that is exactly where the EXACT one-Lipschitz bound is needed.
-/

namespace Qubiticks

/-- The exact one-Lipschitz bound for the rational cosine, in membership-shift form:
below the cosine at y, shifted by y - x, is below the cosine at x. -/
def btl_lip_cos : Prop :=
  ∀ x y : RatV3, qLe x y → qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) → ∀ r : RatV3,
      (cosRatCut y).L r → (cosRatCut x).L (qSub r (qSub y x))

/-- The same for the sine. -/
def btl_lip_sin : Prop :=
  ∀ x y : RatV3, qLe x y → qLe (qMul x x) (qOfInt (16 : Int)) →
    qLe (qMul y y) (qOfInt (16 : Int)) → ∀ r : RatV3,
      (sinRatCut y).L r → (sinRatCut x).L (qSub r (qSub y x))

/-! ### Downward closure of the rational cuts -/

theorem btl_cosRatCut_down {a : RatV3} {u w : RatV3} (hu : (cosRatCut a).L u)
    (hw : qLt w u) : (cosRatCut a).L w := by
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hu
  subst hc
  exact ⟨_, ⟨⟨n, rfl⟩, bt2_qLt_trans hw hn⟩⟩

theorem btl_sinRatCut_down {a : RatV3} {u w : RatV3} (hu : (sinRatCut a).L u)
    (hw : qLt w u) : (sinRatCut a).L w := by
  by_cases hθ : qLe qZero a
  · rw [btsr_sinRatCut_pos a hθ] at hu ⊢
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hu
    subst hc
    exact ⟨_, ⟨⟨n, rfl⟩, bt2_qLt_trans hw hn⟩⟩
  · rw [btsr_sinRatCut_neg a hθ] at hu ⊢
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hu
    subst hc
    exact ⟨_, ⟨⟨n, rfl⟩, bt2_qLt_trans hw hn⟩⟩

/-! ### The window gives |x|^2 <= 16 -/

theorem btl_sq_le_sixteen (x : RatV3) (hlo : qLe (qOfInt (-4 : Int)) x)
    (hhi : qLe x (qOfInt (4 : Int))) : qLe (qMul x x) (qOfInt (16 : Int)) := by
  have hb0 : qLe qZero (qOfInt (4 : Int)) := bt2m_qLe_of_lt (by decide : qLt qZero (qOfInt (4 : Int)))
  have h := bt2n_sq_le_sq_of_abs x (qOfInt (4 : Int)) hb0 hlo hhi
  refine bt2_qLe_trans h ?_
  exact bt2m_qLe_of_qEq (bt2n_ofInt_mul 4 4)

/-! ### The lower inclusions -/

theorem btl_cosCut_ge (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (n : Nat) :
    cLe (ofRat (qSub (cosSum (2 * n + 1) a) (qSub b a))) (cosCut theta) := by
  intro q hq
  have hq' : qLt q (qSub (cosSum (2 * n + 1) a) (qSub b a)) := hq
  have hstep : qLt (qAdd q (qSub b a)) (cosSum (2 * n + 1) a) := by
    have h1 : qLt (qAdd (qSub b a) q) (cosSum (2 * n + 1) a) :=
      (bt2_qLt_add_sub_iff (a := qSub b a) (x := q) (b := cosSum (2 * n + 1) a)).mpr hq'
    exact (bt2_qLt_congr_left (bt2_qAdd_comm (qSub b a) q)).mp h1
  refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
  exact (btsr_cos_low n a) (qAdd q (qSub b a)) hstep

theorem btl_sinCut_ge_pos (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hbr : qLe qZero a) (n : Nat) :
    cLe (ofRat (qSub (sinSum (2 * n + 1) a) (qSub b a))) (sinCut theta) := by
  intro q hq
  have hq' : qLt q (qSub (sinSum (2 * n + 1) a) (qSub b a)) := hq
  have hstep : qLt (qAdd q (qSub b a)) (sinSum (2 * n + 1) a) := by
    have h1 : qLt (qAdd (qSub b a) q) (sinSum (2 * n + 1) a) :=
      (bt2_qLt_add_sub_iff (a := qSub b a) (x := q) (b := sinSum (2 * n + 1) a)).mpr hq'
    exact (bt2_qLt_congr_left (bt2_qAdd_comm (qSub b a) q)).mp h1
  refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
  exact (btsr_sin_low_pos n a hbr) (qAdd q (qSub b a)) hstep

theorem btl_sinCut_ge_neg (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hbr : ¬ qLe qZero a) (n : Nat) :
    cLe (ofRat (qSub (sinSum (2 * n) a) (qSub b a))) (sinCut theta) := by
  intro q hq
  have hq' : qLt q (qSub (sinSum (2 * n) a) (qSub b a)) := hq
  have hstep : qLt (qAdd q (qSub b a)) (sinSum (2 * n) a) := by
    have h1 : qLt (qAdd (qSub b a) q) (sinSum (2 * n) a) :=
      (bt2_qLt_add_sub_iff (a := qSub b a) (x := q) (b := sinSum (2 * n) a)).mpr hq'
    exact (bt2_qLt_congr_left (bt2_qAdd_comm (qSub b a) q)).mp h1
  refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
  exact (btsr_sin_low_neg n a hbr) (qAdd q (qSub b a)) hstep





/-!
T.BT.3.2 — the no_max condition for cosCut / sinCut (each element has a larger element),
which cEq_of_near demands. Needs no Lipschitz input.
-/


/-- q + e < r gives q < r - e. -/
theorem btl_lt_sub_of_add_lt {q e r : RatV3} (h : qLt (qAdd q e) r) : qLt q (qSub r e) := by
  have hc : qEq (qAdd q e) (qAdd e q) := bt2_qAdd_comm q e
  have h1 : qLt (qAdd e q) r := (bt2_qLt_congr_left hc).mp h
  have h2 : qEq (qAdd (qSub r e) e) r := bt2n_qAdd_qSub_cancel r e
  have h3 : qEq (qAdd e (qSub r e)) (qAdd (qSub r e) e) := bt2_qAdd_comm e (qSub r e)
  have h4 : qEq (qAdd e (qSub r e)) r := bt2_qEq_trans h3 h2
  exact (bt2_qAdd_lt_iff (a := e)).mp ((bt2_qLt_congr_right h4).mpr h1)

/-- Membership in a supremum of rational cuts transfers along a share equality. -/
theorem btl_cSup_mem_transport {S : Nat → RatV3} {x r : RatV3} (hx : qEq x r)
    (h : (cSup (fun c => ∃ n : Nat, c = ofRat (S n))).L r) :
    (cSup (fun c => ∃ n : Nat, c = ofRat (S n))).L x := by
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := h
  subst hc
  have hn' : qLt r (S n) := hn
  exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_left hx).mpr hn'⟩⟩

/-- The cosine cut has no maximum. -/
theorem btl_no_max_cosCut (theta : Cut) : no_max (cosCut theta) := by
  intro q hq
  obtain ⟨a, b, hwa, hwb, ha, hb, hqab⟩ := hq
  have hcut : (cSup (fun c => ∃ n : Nat, c = ofRat (cosSum (2 * n + 1) a))).L
      (qAdd q (qSub b a)) := hqab
  obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hcut
  subst hc
  have hn' : qLt (qAdd q (qSub b a)) (cosSum (2 * n + 1) a) := hn
  obtain ⟨r, hr1, hr2⟩ := bt2n_qLt_dense (qAdd q (qSub b a)) (cosSum (2 * n + 1) a) hn'
  refine ⟨qSub r (qSub b a), ?_, ?_⟩
  · refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
    show (cSup (fun c => ∃ k : Nat, c = ofRat (cosSum (2 * k + 1) a))).L
      (qAdd (qSub r (qSub b a)) (qSub b a))
    exact btl_cSup_mem_transport (bt2n_qAdd_qSub_cancel r (qSub b a)) ⟨_, ⟨⟨n, rfl⟩, hr2⟩⟩
  · exact btl_lt_sub_of_add_lt hr1

/-- The sine cut has no maximum. -/
theorem btl_no_max_sinCut (theta : Cut) : no_max (sinCut theta) := by
  intro q hq
  obtain ⟨a, b, hwa, hwb, ha, hb, hqab⟩ := hq
  by_cases hθ : qLe qZero a
  · rw [btsr_sinRatCut_pos a hθ] at hqab
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hqab
    subst hc
    have hn' : qLt (qAdd q (qSub b a)) (sinSum (2 * n + 1) a) := hn
    obtain ⟨r, hr1, hr2⟩ := bt2n_qLt_dense (qAdd q (qSub b a)) (sinSum (2 * n + 1) a) hn'
    refine ⟨qSub r (qSub b a), ?_, ?_⟩
    · refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
      rw [btsr_sinRatCut_pos a hθ]
      exact btl_cSup_mem_transport (bt2n_qAdd_qSub_cancel r (qSub b a)) ⟨_, ⟨⟨n, rfl⟩, hr2⟩⟩
    · exact btl_lt_sub_of_add_lt hr1
  · rw [btsr_sinRatCut_neg a hθ] at hqab
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hqab
    subst hc
    have hn' : qLt (qAdd q (qSub b a)) (sinSum (2 * n) a) := hn
    obtain ⟨r, hr1, hr2⟩ := bt2n_qLt_dense (qAdd q (qSub b a)) (sinSum (2 * n) a) hn'
    refine ⟨qSub r (qSub b a), ?_, ?_⟩
    · refine ⟨a, b, hwa, hwb, ha, hb, ?_⟩
      rw [btsr_sinRatCut_neg a hθ]
      exact btl_cSup_mem_transport (bt2n_qAdd_qSub_cancel r (qSub b a)) ⟨_, ⟨⟨n, rfl⟩, hr2⟩⟩
    · exact btl_lt_sub_of_add_lt hr1



/-!
T.BT.3.2 — the rational cosine and sine cuts depend only on the SHARE, not on its
representative: qEq x y implies cEq (cosRatCut x) (cosRatCut y) and the same for the sine.

This is what lets the cut-level addition identity be specialised to b = -a (where a + (-a) is only
qEq-equal to zero, not definitionally equal).
-/


theorem btlr_thetaSqPow_congr {x y : RatV3} (h : qEq x y) :
    ∀ j : Nat, qEq (bt3ThetaSqPow j x) (bt3ThetaSqPow j y)
  | 0 => bt2_qEq_refl _
  | j + 1 => by
      show qEq (qMul (bt3ThetaSqPow j x) (qMul x x)) (qMul (bt3ThetaSqPow j y) (qMul y y))
      refine bt2_qEq_trans (bt2_qMul_congr_left (btlr_thetaSqPow_congr h j)) ?_
      refine bt2_qMul_congr_right ?_
      exact bt2_qEq_trans (bt2_qMul_congr_left h) (bt2_qMul_congr_right h)

theorem btlr_cosTerm_congr {x y : RatV3} (h : qEq x y) (j : Nat) :
    qEq (bt3CosTerm j x) (bt3CosTerm j y) :=
  bt2_qMul_congr_left (bt2_qMul_congr_right (btlr_thetaSqPow_congr h j))

theorem btlr_sinTerm_congr {x y : RatV3} (h : qEq x y) (j : Nat) :
    qEq (bt3SinTerm j x) (bt3SinTerm j y) := by
  refine bt2_qMul_congr_left (bt2_qMul_congr_right ?_)
  exact bt2_qEq_trans (bt2_qMul_congr_left h) (bt2_qMul_congr_right (btlr_thetaSqPow_congr h j))

theorem btlr_cosSum_congr {x y : RatV3} (h : qEq x y) :
    ∀ n : Nat, qEq (cosSum n x) (cosSum n y)
  | 0 => btlr_cosTerm_congr h 0
  | n + 1 => by
      show qEq (qAdd (cosSum n x) (bt3CosTerm (n + 1) x))
        (qAdd (cosSum n y) (bt3CosTerm (n + 1) y))
      exact bt2_qEq_trans (bt2_qAdd_congr_left (btlr_cosSum_congr h n))
        (bt2_qAdd_congr_right (btlr_cosTerm_congr h (n + 1)))

theorem btlr_sinSum_congr {x y : RatV3} (h : qEq x y) :
    ∀ n : Nat, qEq (sinSum n x) (sinSum n y)
  | 0 => btlr_sinTerm_congr h 0
  | n + 1 => by
      show qEq (qAdd (sinSum n x) (bt3SinTerm (n + 1) x))
        (qAdd (sinSum n y) (bt3SinTerm (n + 1) y))
      exact bt2_qEq_trans (bt2_qAdd_congr_left (btlr_sinSum_congr h n))
        (bt2_qAdd_congr_right (btlr_sinTerm_congr h (n + 1)))

theorem btlr_qLe_zero_congr {x y : RatV3} (h : qEq x y) : qLe qZero x ↔ qLe qZero y :=
  ⟨fun hx => bt2m_qLe_congr (bt2_qEq_refl _) h hx,
    fun hy => bt2m_qLe_congr (bt2_qEq_refl _) (bt2_qEq_symm h) hy⟩

theorem btlr_cosRatCut_respects {x y : RatV3} (h : qEq x y) : cEq (cosRatCut x) (cosRatCut y) := by
  intro q
  constructor
  · intro hq
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
    subst hc
    have hn' : qLt q (cosSum (2 * n + 1) x) := hn
    exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_right (btlr_cosSum_congr h (2 * n + 1))).mp hn'⟩⟩
  · intro hq
    obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
    subst hc
    have hn' : qLt q (cosSum (2 * n + 1) y) := hn
    exact ⟨_, ⟨⟨n, rfl⟩,
      (bt2_qLt_congr_right (btlr_cosSum_congr h (2 * n + 1))).mpr hn'⟩⟩

theorem btlr_sinRatCut_respects {x y : RatV3} (h : qEq x y) : cEq (sinRatCut x) (sinRatCut y) := by
  intro q
  have hsync : qLe qZero x ↔ qLe qZero y := btlr_qLe_zero_congr h
  by_cases hx : qLe qZero x
  · have hy : qLe qZero y := hsync.mp hx
    rw [btsr_sinRatCut_pos x hx, btsr_sinRatCut_pos y hy]
    constructor
    · intro hq
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
      subst hc
      exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_right (btlr_sinSum_congr h (2 * n + 1))).mp hn⟩⟩
    · intro hq
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
      subst hc
      exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_right (btlr_sinSum_congr h (2 * n + 1))).mpr hn⟩⟩
  · have hy : ¬ qLe qZero y := fun hy => hx (hsync.mpr hy)
    rw [btsr_sinRatCut_neg x hx, btsr_sinRatCut_neg y hy]
    constructor
    · intro hq
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
      subst hc
      exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_right (btlr_sinSum_congr h (2 * n))).mp hn⟩⟩
    · intro hq
      obtain ⟨c, ⟨⟨n, hc⟩, hn⟩⟩ := hq
      subst hc
      exact ⟨_, ⟨⟨n, rfl⟩, (bt2_qLt_congr_right (btlr_sinSum_congr h (2 * n))).mpr hn⟩⟩

def btl_cos_lip_up : Prop :=
  forall x y : RatV3, qLe x y -> qLe (qMul x x) (qOfInt (16 : Int)) ->
    qLe (qMul y y) (qOfInt (16 : Int)) -> forall r : RatV3,
      (cosRatCut x).L r -> (cosRatCut y).L (qSub r (qSub y x))

/-- The symmetric half of the sine bound: assumed, because the sine cut is odd. -/
def btl_sin_lip_up : Prop :=
  forall x y : RatV3, qLe x y -> qLe (qMul x x) (qOfInt (16 : Int)) ->
    qLe (qMul y y) (qOfInt (16 : Int)) -> forall r : RatV3,
      (sinRatCut x).L r -> (sinRatCut y).L (qSub r (qSub y x))

/-! ### Downward closure of the rational cuts -/

theorem btl2_qSub_congr_right {Z X Y : RatV3} (h : qEq X Y) :
    qEq (qSub Z X) (qSub Z Y) :=
  bt2_qAdd_congr_right (bt2m_qNeg_congr h)

theorem btl2_qSub_congr_left {X X' Y : RatV3} (h : qEq X X') :
    qEq (qSub X Y) (qSub X' Y) :=
  bt2_qAdd_congr_left h

theorem btl2_neg_sub (b a : RatV3) : qEq (qNeg (qSub b a)) (qSub a b) :=
  bt2_qEq_trans (bt2m_qNeg_congr (bt2_qSub_neg a b)) (bt2_qNeg_neg (qSub a b))

theorem btl2_idr (q b a : RatV3) : qEq (qSub q (qSub b a)) (qAdd q (qSub a b)) :=
  bt2_qAdd_congr_right (btl2_neg_sub b a)

theorem btl2_sub_neg_sub (x y : RatV3) : qEq (qSub (qNeg x) (qNeg y)) (qSub y x) :=
  bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qNeg_neg y)) (bt2_qAdd_comm (qNeg x) y)

theorem btl2_qLe_sub_sub_left {z x y : RatV3} (h : qLe x y) : qLe (qSub z y) (qSub z x) :=
  bt2m_qLe_add_left (bt2_qLe_neg h)

theorem btl2_qLe_sub_nonpos {x y : RatV3} (h : qLe x y) : qLe (qSub x y) qZero :=
  bt2m_qLe_congr (btl2_neg_sub y x) bt2_qNeg_zero (bt2_qLe_neg (bt2m_qLe_zero_sub h))

theorem btl2_qLe_neg_nonneg {x : RatV3} (h : qLe x qZero) : qLe qZero (qNeg x) :=
  bt2m_qLe_congr bt2_qNeg_zero (bt2_qEq_refl (qNeg x)) (bt2_qLe_neg h)

/-! ### The two numeric cores of the upper inclusion -/

theorem btl2_hsub (a b b' : RatV3) (hab : qLt a b) (hab' : qLt a b') :
    qLt (qSub a b) (qSub b' a) :=
  bt2_qLt_trans (bt2_qSub_lt_sub (x := b) hab') (bt2n_qSub_lt_sub_left b' a b hab)

theorem btl2_key (q a b b' : RatV3) (hab : qLt a b) (hab' : qLt a b') :
    qLt (qSub q (qSub b a)) (qAdd q (qSub b' a)) :=
  (bt2_qLt_congr_left (btl2_idr q b a)).mpr
    ((bt2_qAdd_lt_iff (a := q)).mpr (btl2_hsub a b b' hab hab'))


/-! ### Parity of the cosine cut (DERIVED, not assumed)

cosSum is even in the argument, term by term: the alternating sign does not see the argument,
and theta^(2j) is a product of squares.  Hence the cosine cut of -t is the cosine cut of t, and
that turns the one-sided Lipschitz bound into the two-sided one. -/

theorem btl2_thetaSqPow_neg (j : Nat) (t : RatV3) :
    qEq (bt3ThetaSqPow j (qNeg t)) (bt3ThetaSqPow j t) := by
  induction j with
  | zero => exact bt2_qEq_refl qOne
  | succ j ih =>
    exact bt2_qEq_trans
      (bt2_qMul_congr_left (a := bt3ThetaSqPow j (qNeg t)) (a' := bt3ThetaSqPow j t)
        (b := qMul (qNeg t) (qNeg t)) ih)
      (bt2_qMul_congr_right (a := bt3ThetaSqPow j t) (b := qMul (qNeg t) (qNeg t))
        (b' := qMul t t) (bt2m_qMul_neg_neg t t))

theorem btl2_cosTerm_neg (j : Nat) (t : RatV3) :
    qEq (bt3CosTerm j (qNeg t)) (bt3CosTerm j t) :=
  bt2_qMul_congr_left (b := bt3InvFact (2 * j))
    (bt2_qMul_congr_right (a := bt3AltSign j) (btl2_thetaSqPow_neg j t))

theorem btl2_cosSum_neg (n : Nat) (t : RatV3) :
    qEq (cosSum n (qNeg t)) (cosSum n t) := by
  induction n with
  | zero => exact btl2_cosTerm_neg 0 t
  | succ k ih =>
    exact bt2_qEq_trans
      (bt2_qAdd_congr_left (a := cosSum k (qNeg t)) (a' := cosSum k t)
        (b := bt3CosTerm (k + 1) (qNeg t)) ih)
      (bt2_qAdd_congr_right (a := cosSum k t) (b := bt3CosTerm (k + 1) (qNeg t))
        (b' := bt3CosTerm (k + 1) t) (btl2_cosTerm_neg (k + 1) t))

/-- cos(-t) as a cut is cos(t). -/
theorem btl2_cosRatCut_neg_mem (t r : RatV3) :
    (cosRatCut t).L r <-> (cosRatCut (qNeg t)).L r := by
  constructor
  . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
    subst hc
    exact ⟨ofRat (cosSum (2 * n + 1) (qNeg t)), ⟨⟨n, rfl⟩,
      (bt2_qLt_congr_right (bt2_qEq_symm (btl2_cosSum_neg (2 * n + 1) t))).mp hn⟩⟩
  . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
    subst hc
    exact ⟨ofRat (cosSum (2 * n + 1) t), ⟨⟨n, rfl⟩,
      (bt2_qLt_congr_right (bt2_qEq_symm (btl2_cosSum_neg (2 * n + 1) t))).mpr hn⟩⟩

/-- Membership in a rational cut transfers along a share equality. -/
theorem btl2_cosRatCut_mem_congr {t u u' : RatV3} (h : qEq u u') :
    ((cosRatCut t).L u <-> (cosRatCut t).L u') := by
  constructor
  . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
    subst hc
    exact ⟨ofRat (cosSum (2 * n + 1) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mp hn⟩⟩
  . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
    subst hc
    exact ⟨ofRat (cosSum (2 * n + 1) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mpr hn⟩⟩

/-- The symmetric half of the cosine bound, derived from parity and the one-sided bound. -/
theorem btl2_cos_lip_up (hlip : btl_lip_cos) : btl_cos_lip_up := by
  intro x y hxy h16x h16y r hx
  have h16ny : qLe (qMul (qNeg y) (qNeg y)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2m_qMul_neg_neg y y)) (bt2_qEq_refl _) h16y
  have h16nx : qLe (qMul (qNeg x) (qNeg x)) (qOfInt (16 : Int)) :=
    bt2m_qLe_congr (bt2_qEq_symm (bt2m_qMul_neg_neg x x)) (bt2_qEq_refl _) h16x
  have h1 : (cosRatCut (qNeg x)).L r := (btl2_cosRatCut_neg_mem x r).mp hx
  have h2 : (cosRatCut (qNeg y)).L (qSub r (qSub (qNeg x) (qNeg y))) :=
    hlip (qNeg y) (qNeg x) (bt2_qLe_neg hxy) h16ny h16nx r h1
  have h3 : (cosRatCut y).L (qSub r (qSub (qNeg x) (qNeg y))) :=
    (btl2_cosRatCut_neg_mem y (qSub r (qSub (qNeg x) (qNeg y)))).mpr h2
  exact (btl2_cosRatCut_mem_congr (btl2_qSub_congr_right (btl2_sub_neg_sub x y))).mp h3

/-! ### Two share identities locating the witness value relative to the target -/

/-- Case a <= a': the value at a is (a - b) plus the strictly positive share
(b' - a') + (b - a'). -/
theorem btl2_val_id_A (a b a' b' : RatV3) :
    qEq (qSub (qSub b' a') (qSub a' a))
      (qAdd (qSub a b) (qAdd (qSub b' a') (qSub b a'))) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Case a' <= a: the value at a is (a - b) plus the strictly positive share b' + b - 2a. -/
theorem btl2_val_id_B (a b a' b' : RatV3) :
    qEq (qSub (qSub b' a') (qSub a a'))
      (qAdd (qSub a b) (qSub (qAdd b' b) (qAdd a a))) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Adding a strictly positive share strictly raises a share. -/
theorem btl2_self_lt_add (X K : RatV3) (h : qLt qZero K) : qLt X (qAdd X K) :=
  (bt2_qLt_lt_add_iff (a := X) (x := K) (b := X)).mpr
    ((bt2_qLt_congr_left (bt2_qAdd_neg X)).mpr h)

/-! ### THE UPPER INCLUSION FOR THE COSINE -/

theorem btl_cosCut_le (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hlip : btl_lip_cos) (m : Nat) :
    cLe (cosCut theta) (ofRat (qAdd (cosSum (2 * m + 2) a) (qSub b a))) := by
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have hlt_ab : qLt a b := hb a ha
  have hlt_a'b : qLt a' b := hb a' ha'
  have hlt_ab' : qLt a b' := hb' a ha
  have hlt_a'b' : qLt a' b' := hb' a' ha'
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have ha'4 : qLe a' (qOfInt (4 : Int)) := bt2_qLe_trans (bt2m_qLe_of_lt hlt_a'b) hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16a' : qLe (qMul a' a') (qOfInt (16 : Int)) := btl_sq_le_sixteen a' hwa' ha'4
  have hlipup : btl_cos_lip_up := btl2_cos_lip_up hlip
  have htail : (cosRatCut a).L (qSub q (qSub b a)) := by
    by_cases hA : qLe a a'
    . have hV : (cosRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a' a)) :=
        hlip a a' hA h16a h16a' (qAdd q (qSub b' a')) hmem
      have hK : qLt qZero (qAdd (qSub b' a') (qSub b a')) :=
        bt2m_add_pos (bt2m_qLe_of_lt (bt2_qSub_pos hlt_a'b')) (bt2_qSub_pos hlt_a'b)
      have hMA : qLt (qSub a b) (qSub (qSub b' a') (qSub a' a)) :=
        (bt2_qLt_congr_right (btl2_val_id_A a b a' b')).mpr
          (btl2_self_lt_add (qSub a b) (qAdd (qSub b' a') (qSub b a')) hK)
      have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a' a))
          (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        bt2m_qSub_add_sub q (qSub b' a') (qSub a' a)
      have hV' : (cosRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        (btl2_cosRatCut_mem_congr hval).mp hV
      have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMA)
      exact btl_cosRatCut_down hV' hgoal
    . have hA' : qLe a' a := bt2_qLe_of_not_lt (fun hlt => hA (bt2m_qLe_of_lt hlt))
      have hV : (cosRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a a')) :=
        hlipup a' a hA' h16a' h16a (qAdd q (qSub b' a')) hmem
      have hK : qLt qZero (qSub (qAdd b' b) (qAdd a a)) :=
        bt2_qSub_pos (bt2_qLt_of_lt_le ((bt2_qAdd_lt_iff (a := a)).mpr hlt_ab)
          (bt2m_qLe_add_right (bt2m_qLe_of_lt hlt_ab')))
      have hMB : qLt (qSub a b) (qSub (qSub b' a') (qSub a a')) :=
        (bt2_qLt_congr_right (btl2_val_id_B a b a' b')).mpr
          (btl2_self_lt_add (qSub a b) (qSub (qAdd b' b) (qAdd a a)) hK)
      have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a a'))
          (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        bt2m_qSub_add_sub q (qSub b' a') (qSub a a')
      have hV' : (cosRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        (btl2_cosRatCut_mem_congr hval).mp hV
      have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMB)
      exact btl_cosRatCut_down hV' hgoal
  have hS : qLt (qSub q (qSub b a)) (cosSum (2 * m + 2) a) :=
    btsr_cos_high m a h16a (qSub q (qSub b a)) htail
  exact (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b a) (cosSum (2 * m + 2) a))).mp
    ((bt2_qLt_sub_iff).mp hS)


/-! ### Membership transport for the sine cut -/

theorem btl2_sinRatCut_mem_congr {t u u' : RatV3} (h : qEq u u') :
    ((sinRatCut t).L u <-> (sinRatCut t).L u') := by
  by_cases hth : qLe qZero t
  . rw [btsr_sinRatCut_pos t hth]
    constructor
    . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
      subst hc
      exact ⟨ofRat (sinSum (2 * n + 1) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mp hn⟩⟩
    . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
      subst hc
      exact ⟨ofRat (sinSum (2 * n + 1) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mpr hn⟩⟩
  . rw [btsr_sinRatCut_neg t hth]
    constructor
    . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
      subst hc
      exact ⟨ofRat (sinSum (2 * n) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mp hn⟩⟩
    . rintro ⟨c, ⟨⟨n, hc⟩, hn⟩⟩
      subst hc
      exact ⟨ofRat (sinSum (2 * n) t), ⟨⟨n, rfl⟩, (bt2_qLt_congr_left h).mpr hn⟩⟩

/-! ### The witness transfer at a chosen pair, for the sine (shared by both branches) -/

theorem btl2_sin_upper (a b a' b' q : RatV3) (hlt_ab : qLt a b) (hlt_a'b : qLt a' b)
    (hlt_ab' : qLt a b') (hlt_a'b' : qLt a' b')
    (h16a : qLe (qMul a a) (qOfInt (16 : Int)))
    (h16a' : qLe (qMul a' a') (qOfInt (16 : Int)))
    (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up)
    (hmem : (sinRatCut a').L (qAdd q (qSub b' a'))) :
    (sinRatCut a).L (qSub q (qSub b a)) := by
  by_cases hA : qLe a a'
  . have hV : (sinRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a' a)) :=
      hlip a a' hA h16a h16a' (qAdd q (qSub b' a')) hmem
    have hK : qLt qZero (qAdd (qSub b' a') (qSub b a')) :=
      bt2m_add_pos (bt2m_qLe_of_lt (bt2_qSub_pos hlt_a'b')) (bt2_qSub_pos hlt_a'b)
    have hMA : qLt (qSub a b) (qSub (qSub b' a') (qSub a' a)) :=
      (bt2_qLt_congr_right (btl2_val_id_A a b a' b')).mpr
        (btl2_self_lt_add (qSub a b) (qAdd (qSub b' a') (qSub b a')) hK)
    have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a' a))
        (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
      bt2m_qSub_add_sub q (qSub b' a') (qSub a' a)
    have hV' : (sinRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
      (btl2_sinRatCut_mem_congr hval).mp hV
    have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
      (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMA)
    exact btl_sinRatCut_down hV' hgoal
  . have hA' : qLe a' a := bt2_qLe_of_not_lt (fun hlt => hA (bt2m_qLe_of_lt hlt))
    have hV : (sinRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a a')) :=
      hlipup a' a hA' h16a' h16a (qAdd q (qSub b' a')) hmem
    have hK : qLt qZero (qSub (qAdd b' b) (qAdd a a)) :=
      bt2_qSub_pos (bt2_qLt_of_lt_le ((bt2_qAdd_lt_iff (a := a)).mpr hlt_ab)
        (bt2m_qLe_add_right (bt2m_qLe_of_lt hlt_ab')))
    have hMB : qLt (qSub a b) (qSub (qSub b' a') (qSub a a')) :=
      (bt2_qLt_congr_right (btl2_val_id_B a b a' b')).mpr
        (btl2_self_lt_add (qSub a b) (qSub (qAdd b' b) (qAdd a a)) hK)
    have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a a'))
        (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
      bt2m_qSub_add_sub q (qSub b' a') (qSub a a')
    have hV' : (sinRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
      (btl2_sinRatCut_mem_congr hval).mp hV
    have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
      (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMB)
    exact btl_sinRatCut_down hV' hgoal

/-! ### THE UPPER INCLUSIONS FOR THE SINE (both branches) -/

theorem btl_sinCut_le_pos (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hbr : qLe qZero a) (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up) (m : Nat) :
    cLe (sinCut theta) (ofRat (qAdd (sinSum (2 * m + 2) a) (qSub b a))) := by
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have hlt_ab : qLt a b := hb a ha
  have hlt_a'b : qLt a' b := hb a' ha'
  have hlt_ab' : qLt a b' := hb' a ha
  have hlt_a'b' : qLt a' b' := hb' a' ha'
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have ha'4 : qLe a' (qOfInt (4 : Int)) := bt2_qLe_trans (bt2m_qLe_of_lt hlt_a'b) hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16a' : qLe (qMul a' a') (qOfInt (16 : Int)) := btl_sq_le_sixteen a' hwa' ha'4
  have htail : (sinRatCut a).L (qSub q (qSub b a)) :=
    btl2_sin_upper a b a' b' q hlt_ab hlt_a'b hlt_ab' hlt_a'b' h16a h16a' hlip hlipup hmem
  have hS : qLt (qSub q (qSub b a)) (sinSum (2 * m + 2) a) :=
    btsr_sin_high_pos m a hbr h16a (qSub q (qSub b a)) htail
  exact (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b a) (sinSum (2 * m + 2) a))).mp
    ((bt2_qLt_sub_iff).mp hS)

theorem btl_sinCut_le_neg (theta : Cut) (a b : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b)
    (hbr : Not (qLe qZero a)) (hlip : btl_lip_sin) (hlipup : btl_sin_lip_up) (m : Nat) :
    cLe (sinCut theta) (ofRat (qAdd (sinSum (2 * m + 1) a) (qSub b a))) := by
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have hlt_ab : qLt a b := hb a ha
  have hlt_a'b : qLt a' b := hb a' ha'
  have hlt_ab' : qLt a b' := hb' a ha
  have hlt_a'b' : qLt a' b' := hb' a' ha'
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have ha'4 : qLe a' (qOfInt (4 : Int)) := bt2_qLe_trans (bt2m_qLe_of_lt hlt_a'b) hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16a' : qLe (qMul a' a') (qOfInt (16 : Int)) := btl_sq_le_sixteen a' hwa' ha'4
  have htail : (sinRatCut a).L (qSub q (qSub b a)) :=
    btl2_sin_upper a b a' b' q hlt_ab hlt_a'b hlt_ab' hlt_a'b' h16a h16a' hlip hlipup hmem
  have hS : qLt (qSub q (qSub b a)) (sinSum (2 * m + 1) a) :=
    btsr_sin_high_neg m a hbr h16a (qSub q (qSub b a)) htail
  exact (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b a) (sinSum (2 * m + 1) a))).mp
    ((bt2_qLt_sub_iff).mp hS)


/-! ### The cLe plumbing -/

theorem btl2_cLe_trans {A B C : Cut} (h1 : cLe A B) (h2 : cLe B C) : cLe A C := by
  intro q hq
  exact h2 q (h1 q hq)

theorem btl2_ofRat_le {p q : RatV3} (h : qLe p q) : cLe (ofRat p) (ofRat q) := by
  intro s hs
  exact bt2_qLt_of_lt_le hs h

/-! ### Halves -/

theorem btl2_half_pos {e : RatV3} (h : qLt qZero e) : qLt qZero (qMul qHalf e) :=
  (bt2_qLt_zero_half e).mpr h

theorem btl2_half_add_half (e : RatV3) : qEq (qAdd (qMul qHalf e) (qMul qHalf e)) e := by
  have h2 : qEq (qAdd qZero (qMul qHalf e)) (qMul qHalf e) :=
    bt2_qEq_trans (bt2_qAdd_comm qZero (qMul qHalf e)) (bt2_qAdd_zero (qMul qHalf e))
  have h3 : qEq (qAdd (qAdd qZero (qMul qHalf e)) (qMul qHalf e))
      (qAdd (qMul qHalf e) (qMul qHalf e)) := bt2_qAdd_congr_left h2
  exact bt2_qEq_trans (bt2_qEq_symm h3)
    (bt2_qEq_trans (bt2_qAdd_half_half qZero e)
      (bt2_qEq_trans (bt2_qAdd_comm qZero e) (bt2_qAdd_zero e)))

theorem btl2_half_lt_self {e : RatV3} (h : qLt qZero e) : qLt (qMul qHalf e) e :=
  (bt2_qLt_congr_right (btl2_half_add_half e)).mp
    (btl2_self_lt_add (qMul qHalf e) (qMul qHalf e) (btl2_half_pos h))

theorem btl2_half_half_sum (e : RatV3) :
    qEq (qAdd (qMul qHalf e) (qAdd (qMul qHalf e) (qMul qHalf e)))
      (qAdd (qMul qHalf e) e) :=
  bt2_qEq_trans
    (bt2_qEq_symm (bt2_qAdd_assoc (qMul qHalf e) (qMul qHalf e) (qMul qHalf e)))
    (bt2_qAdd_half_half (qMul qHalf e) e)

theorem btl2_gap_id (rc u b a : RatV3) :
    qEq (qSub (qAdd rc (qSub b a)) (qSub u (qSub b a)))
      (qAdd (qSub rc u) (qAdd (qSub b a) (qSub b a))) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_add,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-! ### The upper inclusion at an arbitrary rational upper bound of cosRatCut a -/

theorem btl2_cosCut_le_of_upper (theta : Cut) (a b r : RatV3) (ha : theta.L a)
    (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hab : qLe a b) (hlip : btl_lip_cos) (hup : upper (cosRatCut a) r) :
    cLe (cosCut theta) (ofRat (qAdd r (qSub b a))) := by
  intro q hq
  obtain ⟨a', b', hwa', hwb', ha', hb', hmem⟩ := hq
  have hlt_ab : qLt a b := hb a ha
  have hlt_a'b : qLt a' b := hb a' ha'
  have hlt_ab' : qLt a b' := hb' a ha
  have hlt_a'b' : qLt a' b' := hb' a' ha'
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have ha'4 : qLe a' (qOfInt (4 : Int)) := bt2_qLe_trans (bt2m_qLe_of_lt hlt_a'b) hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  have h16a' : qLe (qMul a' a') (qOfInt (16 : Int)) := btl_sq_le_sixteen a' hwa' ha'4
  have hlipup : btl_cos_lip_up := btl2_cos_lip_up hlip
  have htail : (cosRatCut a).L (qSub q (qSub b a)) := by
    by_cases hA : qLe a a'
    . have hV : (cosRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a' a)) :=
        hlip a a' hA h16a h16a' (qAdd q (qSub b' a')) hmem
      have hK : qLt qZero (qAdd (qSub b' a') (qSub b a')) :=
        bt2m_add_pos (bt2m_qLe_of_lt (bt2_qSub_pos hlt_a'b')) (bt2_qSub_pos hlt_a'b)
      have hMA : qLt (qSub a b) (qSub (qSub b' a') (qSub a' a)) :=
        (bt2_qLt_congr_right (btl2_val_id_A a b a' b')).mpr
          (btl2_self_lt_add (qSub a b) (qAdd (qSub b' a') (qSub b a')) hK)
      have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a' a))
          (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        bt2m_qSub_add_sub q (qSub b' a') (qSub a' a)
      have hV' : (cosRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        (btl2_cosRatCut_mem_congr hval).mp hV
      have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a' a))) :=
        (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMA)
      exact btl_cosRatCut_down hV' hgoal
    . have hA' : qLe a' a := bt2_qLe_of_not_lt (fun hlt => hA (bt2m_qLe_of_lt hlt))
      have hV : (cosRatCut a).L (qSub (qAdd q (qSub b' a')) (qSub a a')) :=
        hlipup a' a hA' h16a' h16a (qAdd q (qSub b' a')) hmem
      have hK : qLt qZero (qSub (qAdd b' b) (qAdd a a)) :=
        bt2_qSub_pos (bt2_qLt_of_lt_le ((bt2_qAdd_lt_iff (a := a)).mpr hlt_ab)
          (bt2m_qLe_add_right (bt2m_qLe_of_lt hlt_ab')))
      have hMB : qLt (qSub a b) (qSub (qSub b' a') (qSub a a')) :=
        (bt2_qLt_congr_right (btl2_val_id_B a b a' b')).mpr
          (btl2_self_lt_add (qSub a b) (qSub (qAdd b' b) (qAdd a a)) hK)
      have hval : qEq (qSub (qAdd q (qSub b' a')) (qSub a a'))
          (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        bt2m_qSub_add_sub q (qSub b' a') (qSub a a')
      have hV' : (cosRatCut a).L (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        (btl2_cosRatCut_mem_congr hval).mp hV
      have hgoal : qLt (qSub q (qSub b a)) (qAdd q (qSub (qSub b' a') (qSub a a'))) :=
        (bt2_qLt_congr_left (btl2_idr q b a)).mpr ((bt2_qAdd_lt_iff (a := q)).mpr hMB)
      exact btl_cosRatCut_down hV' hgoal
  have hu : qLt (qSub q (qSub b a)) r := hup (qSub q (qSub b a)) htail
  exact (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b a) r)).mp ((bt2_qLt_sub_iff).mp hu)

/-! ### The lower inclusion at an arbitrary member of cosRatCut a -/

theorem btl2_cosCut_ge_mem (theta : Cut) (a b u : RatV3) (ha : theta.L a) (hb : upper theta b)
    (hwa : qLe (qOfInt (-4 : Int)) a) (hwb : qLe b (qOfInt (4 : Int)))
    (hu : (cosRatCut a).L u) :
    cLe (ofRat (qSub u (qSub b a))) (cosCut theta) := by
  intro q hq
  have h1 : qLt (qAdd q (qSub b a)) u := (bt2_qLt_sub_right_iff).mp hq
  exact ⟨a, b, hwa, hwb, ha, hb, btl_cosRatCut_down hu h1⟩

/-! ### T.BT.3.2 — the near form for cosCut -/

theorem btl2_cos_bracket_z (theta : Cut) (a b : RatV3) (eps : RatV3) (heps : qLt qZero eps)
    (ha : theta.L a) (hb : upper theta b) (hwa : qLe (qOfInt (-4 : Int)) a)
    (hwb : qLe b (qOfInt (4 : Int))) (hab : qLe a b) (hlip : btl_lip_cos)
    (hgap : qLt (qSub b a) (qMul qHalf eps)) :
    ∃ z : RatV3, cLe (ofRat (qSub z eps)) (cosCut theta) ∧
      cLe (cosCut theta) (ofRat (qAdd z eps)) := by
  have hhalf : qLt qZero (qMul qHalf eps) := btl2_half_pos heps
  have ha4 : qLe a (qOfInt (4 : Int)) := bt2_qLe_trans hab hwb
  have h16a : qLe (qMul a a) (qOfInt (16 : Int)) := btl_sq_le_sixteen a hwa ha4
  obtain ⟨u, rc, hu, hrc, hrcgap⟩ :=
    bt2n_upper_close (cosRatCut a) (btsr_cos_isReal a h16a) (qMul qHalf eps) hhalf
  refine ⟨qAdd (qSub u (qSub b a)) (qMul qHalf eps), ?_, ?_⟩
  . have hge : cLe (ofRat (qSub u (qSub b a))) (cosCut theta) :=
      btl2_cosCut_ge_mem theta a b u ha hb hwa hwb hu
    have hsub : qLt (qSub (qAdd (qSub u (qSub b a)) (qMul qHalf eps)) eps)
        (qSub u (qSub b a)) :=
      (bt2_qLt_sub_iff (q := qAdd (qSub u (qSub b a)) (qMul qHalf eps)) (u := eps)
        (y := qSub u (qSub b a))).mpr
        ((bt2_qLt_congr_right (bt2_qAdd_comm (qSub u (qSub b a)) eps)).mp
          ((bt2_qAdd_lt_iff (a := qSub u (qSub b a))).mpr (btl2_half_lt_self heps)))
    exact btl2_cLe_trans (btl2_ofRat_le (bt2m_qLe_of_lt hsub)) hge
  . have hle : cLe (cosCut theta) (ofRat (qAdd rc (qSub b a))) :=
      btl2_cosCut_le_of_upper theta a b rc ha hb hwa hwb hab hlip hrc
    have hA : qLe (qSub rc u) (qMul qHalf eps) := bt2m_qLe_of_lt hrcgap
    have hB : qLe (qAdd (qSub b a) (qSub b a)) (qAdd (qMul qHalf eps) (qMul qHalf eps)) :=
      bt2_qLe_trans
        (bt2m_qLe_add_right (bt2m_qLe_of_lt hgap))
        (bt2m_qLe_add_left (bt2m_qLe_of_lt hgap))
    have hAB : qLe (qAdd (qSub rc u) (qAdd (qSub b a) (qSub b a)))
        (qAdd (qMul qHalf eps) (qAdd (qMul qHalf eps) (qMul qHalf eps))) :=
      bt2_qLe_trans (bt2m_qLe_add_right hA) (bt2m_qLe_add_left hB)
    have hAB2 : qLe (qAdd (qSub rc u) (qAdd (qSub b a) (qSub b a)))
        (qAdd (qMul qHalf eps) eps) :=
      bt2m_qLe_congr (bt2_qEq_refl _) (btl2_half_half_sum eps) hAB
    have hUL : qLe (qSub (qAdd rc (qSub b a)) (qSub u (qSub b a)))
        (qAdd (qMul qHalf eps) eps) :=
      bt2m_qLe_congr (bt2_qEq_symm (btl2_gap_id rc u b a)) (bt2_qEq_refl _) hAB2
    have hzU : qLe (qAdd rc (qSub b a))
        (qAdd (qAdd (qSub u (qSub b a)) (qMul qHalf eps)) eps) :=
      bt2m_qLe_congr (bt2_qEq_refl _)
        (bt2_qEq_symm (bt2_qAdd_assoc (qSub u (qSub b a)) (qMul qHalf eps) eps))
        (bt2m_qLe_of_sub hUL)
    exact btl2_cLe_trans hle (btl2_ofRat_le hzU)

theorem btl_cosCut_near (theta : Cut) (hwin : InWindow (bt3Ratio 4 1 (by decide)) theta)
    (hlip : btl_lip_cos) :
    forall eps, qLt qZero eps -> ∃ z : RatV3,
      cLe (ofRat (qSub z eps)) (cosCut theta) ∧
        cLe (cosCut theta) (ofRat (qAdd z eps)) := by
  intro eps heps
  obtain ⟨⟨hresp, hne, hbdd, hdown, hnm⟩, hloc⟩ := hwin.1
  obtain ⟨a0, ha0, hna0⟩ := hwin.2.1
  obtain ⟨q4, hq4lt, hq4not⟩ := hwin.2.2
  have h4a0 : qLe (qOfInt (-4 : Int)) a0 := bt2_qLe_of_not_lt hna0
  have hbq4 : qLe q4 (qOfInt (4 : Int)) := bt2m_qLe_of_lt hq4lt
  have hle4q4 : forall s, theta.L s -> qLe s q4 := by
    intro s hs
    exact bt2_qLe_of_not_lt (fun hlt => hq4not (hdown s q4 hs hlt))
  have hle4 : forall s, theta.L s -> qLe s (qOfInt (4 : Int)) := by
    intro s hs
    exact bt2_qLe_trans (hle4q4 s hs) hbq4
  have hupper4 : upper theta (qOfInt (4 : Int)) := by
    intro s hs
    exact bt2m_qLt_of_le_lt (hle4q4 s hs) hq4lt
  have hhalf : qLt qZero (qMul qHalf eps) := btl2_half_pos heps
  obtain ⟨x, r, hx, hr, hgap⟩ := bt2n_upper_close theta hwin.1 (qMul qHalf eps) hhalf
  have hx4 : qLe x (qOfInt (4 : Int)) := hle4 x hx
  have hex : ∃ a b : RatV3, theta.L a ∧ upper theta b ∧ qLe (qOfInt (-4 : Int)) a ∧
      qLe b (qOfInt (4 : Int)) ∧ qLe a b ∧ qLt (qSub b a) (qMul qHalf eps) := by
    by_cases hxa0 : qLt x a0
    . have hgap0 : qLt (qSub r a0) (qMul qHalf eps) :=
        bt2_qLt_trans (bt2n_qSub_lt_sub_left r x a0 hxa0) hgap
      by_cases h4r : qLt (qOfInt (4 : Int)) r
      . exact ⟨a0, qOfInt (4 : Int), ha0, hupper4, h4a0, bt2m_qLe_of_qEq (bt2_qEq_refl _),
          hle4 a0 ha0, bt2_qLt_trans (bt2_qSub_lt_sub (x := a0) h4r) hgap0⟩
      . exact ⟨a0, r, ha0, hr, h4a0, bt2_qLe_of_not_lt h4r, bt2m_qLe_of_lt (hr a0 ha0),
          hgap0⟩
    . have hwax : qLe (qOfInt (-4 : Int)) x := bt2_qLe_trans h4a0 (bt2_qLe_of_not_lt hxa0)
      by_cases h4r : qLt (qOfInt (4 : Int)) r
      . exact ⟨x, qOfInt (4 : Int), hx, hupper4, hwax, bt2m_qLe_of_qEq (bt2_qEq_refl _), hx4,
          bt2_qLt_trans (bt2_qSub_lt_sub (x := x) h4r) hgap⟩
      . exact ⟨x, r, hx, hr, hwax, bt2_qLe_of_not_lt h4r, bt2m_qLe_of_lt (hr x hx), hgap⟩
  obtain ⟨a, b, ha, hb, hwa, hwb, hab, hg⟩ := hex
  exact btl2_cos_bracket_z theta a b eps heps ha hb hwa hwb hab hlip hg


end Qubiticks
