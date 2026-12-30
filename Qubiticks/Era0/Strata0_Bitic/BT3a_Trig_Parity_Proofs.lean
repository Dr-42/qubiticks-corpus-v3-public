import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_ProdId_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 PROOFS: parity of the trig cuts and the sharp small-argument bound.
Init-only, no Mathlib, no choice.  The cut-level Lipschitz itself needs the addition identity and

WHAT IS PROVED HERE (all compiled; footprints are {propext, Quot.sound} at most):

  1. PARITY OF THE COSINE CUT.
       btl_cosTerm_neg   the cosine terms are even in the argument;
       btl_cosSum_neg    the cosine truncations are even in the argument;
       btl_cosRatCut_neg cEq (cosRatCut (qNeg theta)) (cosRatCut theta).
     The cosine is even at the *term* level, so its two cSup families are literally the
     same family and the cut parity needs no limit argument at all.

  2. Two order helpers the library does not carry under these names:
       btl_cLe_trans, btl_ofRat_cLe.

  3. THE SHARP SMALL-ARGUMENT SINE BRICK  |sin d| <= d  for 0 <= d, d^2 <= 16.
       btl_sinSum_two_le   sinSum 2 d <= d  (the single pair brick (1,2) of the sine series);
       btl_sin_abs_le_self -d <= sin d <= d  as cuts.
     Both bounds are the *first* Taylor brackets, so the constant is exactly one and no
     tail estimate is used.  This is the one place in the cosine-Lipschitz chain where the
     exact constant 1 (not merely "some finite C") is consumed.

  4. PARITY OF THE SINE CUT FOR A POSITIVE SHARE.
       btl_sin_upper_iff      r bounds sinRatCut theta above iff it dominates every odd truncation;
       btl_sinSum_odd_le_even every odd sine truncation is at most every even one (theta >= 0);
       btl_sinRatCut_neg_pos  cEq (sinRatCut (qNeg theta)) (cNeg (sinRatCut theta)) for theta > 0.
     "upper" is only a *non-strict* domination (cSup is the union of lower sets), so the
     subset direction needs no strictness at all; the superset direction uses convergence
     once, through the Archimedean majorant btsr_s.

NOT PROVED HERE, AND WHY.

The cut-level Lipschitz chain of the work order reduces to the two-variable truncation
inequality

  (star)  forall n, qLe (qSub (cosSum (2*n+1) y) (cosSum (2*n+2) x)) (qSub y x)
          for  x <= y,  x^2 <= 16,  y^2 <= 16,

and it is *equivalent* to it: the supremum of u - r over (u in cosRatCut y, r an upper
bound of cosRatCut x) is exactly cos y - cos x, so no arrangement of the rational brackets
proves the cut statement without proving cos y - cos x <= y - x.  (star) is the analytic
content, and it is exactly what the addition identity supplies; it is not derivable from
the interlacing / pair / tail bricks the library already has.  Likewise the four exact
bounds |cos| <= 1 and |sin| <= 1 are *limit* statements (details below).

REMAINING PIECES, in the order a next worker should take them:

  (R1) congruence of the sine cut in its argument, qEq p q -> cEq (sinRatCut p) (sinRatCut q)
       (equivalently: qEq p q -> qEq (sinSum n p) (sinSum n q)).  This closes both the
       origin case of the parity and the negative half, from btl_sinRatCut_neg_pos applied
       at -theta together with bt2n_cNeg_cNeg and btsr_sin_isReal_pos.

  (R2) the four exact bounds |cos theta| <= 1 and |sin theta| <= 1 on theta^2 <= 16.
       All four are limit statements and none is reachable from the pair/tail bricks alone:
       cosSum (2n+1) 0 = 1 for every n, so "cosSum (2n+1) theta <= 1" is sharp at theta = 0
       and cannot be improved uniformly in n by a grouping argument; the sine truncations
       approach 1 at pi/2, so "sinSum (2n+1) theta <= 1" is sharp at pi/2.  A triple grouping
       (j, j+1, j+2) with j = 1 mod 3 does give cosSum (3k) theta <= 1 for every k, because
       each triple equals -u_j * (1 - x/A + x^2/(A*B)) with a quadratic of negative
       discriminant, but the one or two leftover terms after the last full triple are not
       sign definite for every n, and the k = 0 pair (t_2, t_3) is positive on part of the
       window, so a per-n argument needs a separate quartic estimate.  Only the *upper*
       half of |cos| <= 1 is reachable this way at all.

  (R3) the two-variable truncation inequalities
         forall n, qLe (qSub (cosSum (2*n+1) b) (cosSum (2*n+2) a)) (qSub b a)   (a <= b)
         forall n, qLe (qSub (sinSum (2*n+1) b) (sinSum (2*n+2) a)) (qSub b a)   (a <= b)
       and their mirrors, which are exactly what the addition identity (hadd) is for.
       Note that |cosSum (2n+2) b - cosSum (2n+1) a| <= b - a, the form suggested by the
       work order, is FALSE: at a = b = 4 and n = 0 it reads 4^4/24 <= 0.  The correct
       pairing aligns (2n+1) at the upper point with (2n+2) at the lower one.

  (R4) the transfer (R3) -> cut level.  This is *not* bookkeeping: see above, it is
       equivalent to the analytic inequality.  In particular an upper bound of cosRatCut a
       is only guaranteed to dominate the *odd* truncations (btl_sin_upper_iff is the sine
       model of that statement), so mixing truncation indices - not a monotonicity argument
       on a single index - is what closes the gap.
-/

namespace Qubiticks

/-! ## 1. Parity of the cosine cut -/

/-- The j-th cosine term is even in the argument. -/
theorem btl_cosTerm_neg (j : Nat) (t : RatV3) :
    qEq (bt3CosTerm j (qNeg t)) (bt3CosTerm j t) :=
  bt2_qMul_congr_left
    (a := qMul (bt3AltSign j) (bt3ThetaSqPow j (qNeg t)))
    (a' := qMul (bt3AltSign j) (bt3ThetaSqPow j t))
    (b := bt3InvFact (2 * j))
    (bt2_qMul_congr_right (btsq_thetaSqPow_neg j t))

/-- The n-th cosine truncation is even in the argument. -/
theorem btl_cosSum_neg (n : Nat) (t : RatV3) :
    qEq (cosSum n (qNeg t)) (cosSum n t) := by
  induction n with
  | zero => exact btl_cosTerm_neg 0 t
  | succ k ih =>
    exact bt2_qEq_trans
      (bt2_qAdd_congr_left (a := cosSum k (qNeg t)) (a' := cosSum k t)
        (b := bt3CosTerm (k + 1) (qNeg t)) ih)
      (bt2_qAdd_congr_right (a := cosSum k t) (b := bt3CosTerm (k + 1) (qNeg t))
        (b' := bt3CosTerm (k + 1) t) (btl_cosTerm_neg (k + 1) t))

/-- The cosine cut is even: cos(-theta) = cos(theta), as cuts. -/
theorem btl_cosRatCut_neg (theta : RatV3) :
    cEq (cosRatCut (qNeg theta)) (cosRatCut theta) := by
  intro q
  constructor
  · rintro ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
    exact ⟨ofRat (cosSum (2 * n + 1) theta), ⟨⟨n, rfl⟩,
      (bt2_qLt_congr_right (btl_cosSum_neg (2 * n + 1) theta)).mp hq⟩⟩
  · rintro ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
    exact ⟨ofRat (cosSum (2 * n + 1) (qNeg theta)), ⟨⟨n, rfl⟩,
      (bt2_qLt_congr_right (btl_cosSum_neg (2 * n + 1) theta)).mpr hq⟩⟩

/-! ## 2. Two-sided order helpers -/

/-- Subset inclusion of lower sets is transitive. -/
theorem btl_cLe_trans (a b c : Cut) : cLe a b → cLe b c → cLe a c :=
  fun h1 h2 q hq => h2 q (h1 q hq)

/-- The share embedding ofRat is monotone for cLe. -/
theorem btl_ofRat_cLe {p q : RatV3} (h : qLe p q) : cLe (ofRat p) (ofRat q) :=
  fun r hr => bt2n_qLt_of_qLt_of_qLe r p q hr h

/-! ## 3. The sharp small-argument brick  |sin d| <= d  for 0 <= d <= 4 -/

/-- The second sine truncation is at most its argument on the positive half. -/
theorem btl_sinSum_two_le (d : RatV3) (hd : qLe qZero d)
    (hth : qLe (qMul d d) (qOfInt (16 : Int))) :
    qLe (sinSum 2 d) d := by
  have hpair :
      qLe (qAdd (bt3SinTerm (2 * 0 + 1) d) (bt3SinTerm (2 * 0 + 2) d)) qZero :=
    btsr_sin_pairB_nonpos_pos 0 d hd hth
  have hstep : qEq (sinSum 2 d)
      (qAdd (sinSum 0 d)
        (qAdd (bt3SinTerm (2 * 0 + 1) d) (bt3SinTerm (2 * 0 + 2) d))) :=
    btsr_sinSum_step2 0 d
  have hmono : qLe
      (qAdd (sinSum 0 d)
        (qAdd (bt3SinTerm (2 * 0 + 1) d) (bt3SinTerm (2 * 0 + 2) d)))
      (qAdd (sinSum 0 d) qZero) := bt2m_qLe_add_left hpair
  have hz : qLe (qAdd (sinSum 0 d) qZero) (sinSum 0 d) :=
    bt2m_qLe_of_qEq (bt2_qAdd_zero (sinSum 0 d))
  have hchain : qLe (sinSum 2 d) (sinSum 0 d) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq hstep) (bt2_qLe_trans hmono hz)
  exact bt2m_qLe_congr (bt2_qEq_refl (sinSum 2 d))
    (btsq_sinSum_zero d) hchain

/-- **The sharp small-argument sine bound**:  -d <= sin d <= d  for 0 <= d, d^2 <= 16. -/
theorem btl_sin_abs_le_self (d : RatV3) (hd : qLe qZero d)
    (hth : qLe (qMul d d) (qOfInt (16 : Int))) :
    cLe (sinRatCut d) (ofRat d) ∧ cLe (ofRat (qNeg d)) (sinRatCut d) := by
  refine ⟨?_, ?_⟩
  · exact btl_cLe_trans _ _ _ (btsr_sin_high_pos 0 d hd hth)
      (btl_ofRat_cLe (btl_sinSum_two_le d hd hth))
  · exact btl_cLe_trans _ _ _ (btl_ofRat_cLe (btsq_sinSum_three_ge_neg d hd hth))
      (btsr_sin_low_pos 1 d hd)

/-! ## 4. Upper bounds of the sine cut and the odd/even interlacing

For theta >= 0 the sine cut is the cSup of the ofRat cuts of the odd truncations, so a
share r bounds it above exactly when r dominates every odd truncation.  Since cSup is the
union of lower sets, "upper" asks only for a non-strict domination, and that is what makes
the subset direction of the parity below free of any strictness argument. -/

/-- theta >= 0: r is an upper bound of the sine cut iff it dominates every odd truncation. -/
theorem btl_sin_upper_iff (theta r : RatV3) (hθ : qLe qZero theta) :
    upper (sinRatCut theta) r ↔ ∀ m, qLe (sinSum (2 * m + 1) theta) r := by
  rw [btsr_sinRatCut_pos theta hθ]
  constructor
  · intro h m
    refine bt2n_qLe_of_not_qLt r (sinSum (2 * m + 1) theta) ?_
    intro hlt
    exact bt2n_qLt_irrefl r
      (h r ⟨ofRat (sinSum (2 * m + 1) theta), ⟨⟨m, rfl⟩, hlt⟩⟩)
  · intro h q hq
    obtain ⟨c, ⟨⟨m, rfl⟩, hqc⟩⟩ := hq
    exact bt2n_qLt_of_qLt_of_qLe q (sinSum (2 * m + 1) theta) r hqc (h m)

/-- theta >= 0: every odd sine truncation is at most every even one. -/
theorem btl_sinSum_odd_le_even (theta : RatV3) (hθ : qLe qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) (m n : Nat) :
    qLe (sinSum (2 * m + 1) theta) (sinSum (2 * n) theta) := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have h1 : qLe (sinSum (2 * m + 1) theta) (sinSum (2 * (m + k) + 1) theta) :=
      btsr_sinSum_pos_odd_up_mono m k theta hθ hth
    have h2 : qLe (sinSum (2 * (m + k) + 1) theta) (sinSum (2 * (m + k)) theta) :=
      btsr_sinSum_pos_even_ge_odd (m + k) theta hθ
    rw [← hk]
    exact bt2_qLe_trans h1 h2
  · obtain ⟨k, hk⟩ := Nat.le.dest hge
    have h1 : qLe (sinSum (2 * m + 1) theta) (sinSum (2 * m) theta) :=
      btsr_sinSum_pos_even_ge_odd m theta hθ
    have h2 : qLe (sinSum (2 * m) theta) (sinSum (2 * n) theta) := by
      rw [← hk]
      exact btsr_sinSum_pos_even_down_shift n k theta hθ hth
    exact bt2_qLe_trans h1 h2

/-! ## 5. Parity of the sine cut for a positive share

sin(-theta) = - sin(theta), theta > 0.  Two inclusions.

  subset:  q < -t_(2n)(theta) for some n.  Take r := t_(2n)(theta); every odd truncation is
           at most it (btl_sinSum_odd_le_even), so r is an upper bound of the cut
           (btl_sin_upper_iff) and q < -r.  No strictness is needed.
  superset: v < -r with r an upper bound.  Every odd truncation is at most r, and the odd
           magnitude -t_(2n+1) is dominated by the Archimedean majorant btsr_s N, so
           t_(2N)(theta) = t_(2N+1)(theta) + |t_(2N+1)(theta)| < r + (-v - r) = -v,
           i.e. v < -t_(2N)(theta).  This is the only place where convergence is used. -/

/-- Parity of the sine cut for a strictly positive argument. -/
theorem btl_sinRatCut_neg_pos (theta : RatV3) (hpos : qLt qZero theta)
    (hth : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cEq (sinRatCut (qNeg theta)) (cNeg (sinRatCut theta)) := by
  have hθ : qLe qZero theta := bt2m_qLe_of_lt hpos
  have hnegq : qLt (qNeg theta) qZero :=
    (bt2_qLt_congr_right (a := qNeg theta) (b := qNeg qZero) (c := qZero)
      (bt2n_qNeg_qZero)).mp (bt2n_qNeg_lt qZero theta hpos)
  have hneg : ¬ qLe qZero (qNeg theta) := fun hc => bt2m_not_qLt_of_qLe hc hnegq
  intro q
  constructor
  · intro hq
    rw [btsr_sinRatCut_neg (qNeg theta) hneg] at hq
    obtain ⟨c, ⟨⟨n, rfl⟩, hqc⟩⟩ := hq
    exact ⟨sinSum (2 * n) theta,
      (btl_sin_upper_iff theta (sinSum (2 * n) theta) hθ).mpr
        (fun m => btl_sinSum_odd_le_even theta hθ hth m n),
      (bt2_qLt_congr_right (a := q) (b := sinSum (2 * n) (qNeg theta))
        (c := qNeg (sinSum (2 * n) theta)) (btsq_sinSum_neg (2 * n) theta)).mp hqc⟩
  · intro hv
    obtain ⟨r, hup, hvr⟩ := hv
    have hup' : ∀ m, qLe (sinSum (2 * m + 1) theta) r :=
      (btl_sin_upper_iff theta r hθ).mp hup
    have heps : qLt qZero (qSub (qNeg q) r) :=
      bt2n_qLt_qZero_qSub q r ((bt2n_qNeg_lt_iff q r).mp hvr)
    obtain ⟨N, hN2, hNs⟩ := btsr_s_arch (qSub (qNeg q) r) heps
    have hN1 : 1 <= N := Nat.le_trans (by decide : 1 <= 2) hN2
    have hS1 : qLe (btsr_Sodd N theta) (qAdd (btsr_Sodd N theta) (btsr_Sodd N theta)) :=
      bt2m_qLe_self_add (btsr_Sodd_nonneg N theta)
    have hS2 : qLe (qAdd (btsr_Sodd N theta) (btsr_Sodd N theta)) (btsr_s N) :=
      btsr_two_Sodd_le_s N theta hN1 hth
    have hSlt : qLt (btsr_Sodd N theta) (qSub (qNeg q) r) :=
      bt2n_qLt_of_qLe_of_qLt _ _ _ (bt2_qLe_trans hS1 hS2) hNs
    have hadd_lt : qLt (qAdd r (btsr_Sodd N theta))
        (qAdd r (qSub (qNeg q) r)) := bt2_qLt_add_left hSlt
    have hEq : qEq (qAdd r (qSub (qNeg q) r)) (qNeg q) :=
      bt2_qEq_trans (bt2_qAdd_comm r (qSub (qNeg q) r))
        (bt2n_qAdd_qSub_cancel (qNeg q) r)
    have hlt3 : qLt (qAdd r (btsr_Sodd N theta)) (qNeg q) :=
      (bt2_qLt_congr_right (a := qAdd r (btsr_Sodd N theta))
        (b := qAdd r (qSub (qNeg q) r)) (c := qNeg q) hEq).mp hadd_lt
    have hstep : qEq (sinSum (2 * N + 1) theta)
        (qAdd (sinSum (2 * N) theta) (bt3SinTerm (2 * N + 1) theta)) := bt2_qEq_refl _
    have hSodd : qEq (btsr_Sodd N theta) (qNeg (bt3SinTerm (2 * N + 1) theta)) :=
      btsr_sinTerm_odd_abs_pos N theta hθ
    have hsum0 : qEq (qAdd (sinSum (2 * N + 1) theta) (btsr_Sodd N theta))
        (sinSum (2 * N) theta) := by
      refine bt2_qEq_trans (bt2n_qEq_qAdd_congr _ _ _ _ hstep hSodd) ?_
      exact bt2_qEq_trans
        (bt2_qAdd_assoc (sinSum (2 * N) theta) (bt3SinTerm (2 * N + 1) theta)
          (qNeg (bt3SinTerm (2 * N + 1) theta)))
        (bt2_qEq_trans
          (bt2_qAdd_congr_right (a := sinSum (2 * N) theta)
            (b := qAdd (bt3SinTerm (2 * N + 1) theta)
              (qNeg (bt3SinTerm (2 * N + 1) theta)))
            (b' := qZero) (bt2_qAdd_neg (bt3SinTerm (2 * N + 1) theta)))
          (bt2_qAdd_zero (sinSum (2 * N) theta)))
    have hle : qLe (qAdd (sinSum (2 * N + 1) theta) (btsr_Sodd N theta))
        (qAdd r (btsr_Sodd N theta)) := bt2m_qLe_add_right (hup' N)
    have hsle : qLe (sinSum (2 * N) theta) (qAdd r (btsr_Sodd N theta)) :=
      bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_symm hsum0)) hle
    have hkey : qLt (sinSum (2 * N) theta) (qNeg q) :=
      bt2n_qLt_of_qLe_of_qLt _ _ _ hsle hlt3
    have hkey2 : qLt q (qNeg (sinSum (2 * N) theta)) :=
      (bt2n_qNeg_lt_iff (sinSum (2 * N) theta) q).mp hkey
    rw [btsr_sinRatCut_neg (qNeg theta) hneg]
    exact ⟨ofRat (sinSum (2 * N) (qNeg theta)), ⟨⟨N, rfl⟩,
      (bt2_qLt_congr_right (a := q) (b := qNeg (sinSum (2 * N) theta))
        (c := sinSum (2 * N) (qNeg theta))
        (bt2_qEq_symm (btsq_sinSum_neg (2 * N) theta))).mp hkey2⟩⟩


/-! ### Parity of the sine cut for every argument

The positive case is btl_sinRatCut_neg_pos above; the negative case follows by applying that case to
-theta and using that negation is an involution on located cuts; the zero case is the already-green
zero value of the sine cut. -/

theorem btl_sinRatCut_neg (theta : RatV3) (h16 : qLe (qMul theta theta) (qOfInt (16 : Int))) :
    cEq (sinRatCut (qNeg theta)) (cNeg (sinRatCut theta)) := by
  have h16n : qLe (qMul (qNeg theta) (qNeg theta)) (qOfInt (16 : Int)) := by
    refine bt2m_qLe_congr (bt2_qEq_symm (bt2m_qMul_neg_neg theta theta)) (bt2_qEq_refl _) h16
  rcases bt2n_qLt_trichotomy theta qZero with hlt | heq | hgt
  · -- theta < 0: apply the positive case to -theta
    have hpos : qLt qZero (qNeg theta) := bt2_qNeg_lt_zero hlt
    have h1 : cEq (sinRatCut (qNeg (qNeg theta))) (cNeg (sinRatCut (qNeg theta))) :=
      btl_sinRatCut_neg_pos (qNeg theta) hpos h16n
    have hinv : cEq (sinRatCut (qNeg (qNeg theta))) (sinRatCut theta) :=
      btlr_sinRatCut_respects (bt2_qNeg_neg theta)
    have h2 : cEq (sinRatCut theta) (cNeg (sinRatCut (qNeg theta))) :=
      bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ hinv) h1
    have h3 : cEq (cNeg (cNeg (sinRatCut (qNeg theta)))) (sinRatCut (qNeg theta)) :=
      bt2n_cNeg_cNeg _ (btsr_sin_isReal_pos (qNeg theta) (bt2m_qLe_of_lt hpos) h16n)
    have h4 : cEq (cNeg (sinRatCut theta)) (cNeg (cNeg (sinRatCut (qNeg theta)))) :=
      bt2n_cNeg_congr _ _ h2
    exact bt2n_cEq_trans _ _ _ (bt2n_cEq_symm _ _ h3) (bt2n_cEq_symm _ _ h4)
  · -- theta = 0: transport both sides to the already-green zero value
    have hnegzero : qEq (qNeg theta) qZero := bt2_qEq_trans (bt2m_qNeg_congr heq) bt2_qNeg_zero
    have hz : cEq (sinRatCut qZero) zero := bt3t_sinRatCut_zero
    have h1 : cEq (sinRatCut (qNeg theta)) (sinRatCut qZero) := btlr_sinRatCut_respects hnegzero
    have h1z : cEq (sinRatCut (qNeg theta)) zero := bt2n_cEq_trans _ _ _ h1 hz
    have h2 : cEq (sinRatCut theta) (sinRatCut qZero) := btlr_sinRatCut_respects heq
    have h2n : cEq (cNeg (sinRatCut theta)) (cNeg zero) :=
      bt2n_cNeg_congr _ _ (bt2n_cEq_trans _ _ _ h2 hz)
    have h2z : cEq (cNeg (sinRatCut theta)) zero :=
      bt2n_cEq_trans _ _ _ h2n bt2n_cNeg_zero
    exact bt2n_cEq_trans _ _ _ h1z (bt2n_cEq_symm _ _ h2z)
  · -- theta > 0
    exact btl_sinRatCut_neg_pos theta hgt h16

end Qubiticks
