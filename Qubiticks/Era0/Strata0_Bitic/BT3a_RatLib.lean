import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Spec
import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Proofs

/-!
Era 0 · Stratum 0 (Bitic) — BT.3 — shared rational-analysis toolkit (RatLib).

This module carries the GENERIC rational analysis that the transcendental tiers
(T.BT.3.1 constants, T.BT.3.2 phase exponential) both build on.  Nothing here
mentions a series or a constant of its own: every statement is about an
arbitrary family of shares Nat → RatV3.  The tier modules import this file and
instantiate S, T, f with their own partial sums.

Contents.
  * qAbs — the absolute value of a share, read off the integer numerator, with
    positivity, domination of ±a, invariance under negation, and the triangle
    and product laws.
  * qSum — the finite partial sums of a family of shares, with additivity, the
    scalar pullout, the monotone bound, the triangle inequality and telescoping.
  * the generic series theorem bt3a_series_isReal: an increasing family of shares
    that is dominated in every tail by a vanishing rational tail bound has a
    located cut as its union of lower sets, together with the bracket lemmas
    that read a rational bracket off one partial sum and one tail bound.

Init-only: no Mathlib, no choice principle, empty axiom footprint except
{propext, Quot.sound}.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
Share order helpers
--------------------------------------------------------------------------- -/

theorem bt3a_qLe_refl (a : RatV3) : qLe a a := Int.le_refl _

/-- qLt is decidable on the shares, constructively (it is an integer comparison). -/
def bt3a_dec_qLt (a b : RatV3) : Decidable (qLt a b) :=
  (inferInstance : Decidable (a.num * ((b.den : Nat) : Int) < b.num * ((a.den : Nat) : Int)))

/-- Every term of a stepwise increasing family is dominated by every later term. -/
theorem bt3a_mono_le (S : Nat → RatV3) (h : ∀ n, qLe (S n) (S (n + 1))) :
    ∀ n k, qLe (S n) (S (n + k))
  | _, 0 => bt3a_qLe_refl _
  | n, k + 1 => bt2_qLe_trans (bt3a_mono_le S h n k) (h (n + k))

theorem bt3a_mono_le' (S : Nat → RatV3) (h : ∀ n, qLe (S n) (S (n + 1)))
    {n m : Nat} (hnm : n ≤ m) : qLe (S n) (S m) := by
  obtain ⟨k, hk⟩ := Nat.le.dest hnm
  rw [← hk]
  exact bt3a_mono_le S h n k

/-! ---------------------------------------------------------------------------
Absolute value of a share
--------------------------------------------------------------------------- -/

/-- The absolute value of a share: the numerator is replaced by its absolute
value, the denominator is kept.  This is the representative-level absolute
value; it respects the cross-product equality of D.BT.1.1. -/
def qAbs (a : RatV3) : RatV3 := ⟨((a.num.natAbs : Nat) : Int), a.den, a.den_pos⟩

theorem bt3a_qAbs_zero : qEq (qAbs qZero) qZero := by decide

theorem bt3a_qLe_qZero_qAbs (a : RatV3) : qLe qZero (qAbs a) := by
  show (0 : Int) * ((a.den : Nat) : Int) ≤ ((a.num.natAbs : Nat) : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.natCast_nonneg _

theorem bt3a_qLe_self_qAbs (a : RatV3) : qLe a (qAbs a) := by
  have hpos : (0 : Int) ≤ ((a.den : Nat) : Int) := Int.natCast_nonneg _
  have h := Int.mul_le_mul_of_nonneg_right (Int.le_natAbs (a := a.num)) hpos
  show a.num * ((a.den : Nat) : Int) ≤ ((a.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
  exact h

theorem bt3a_qLe_neg_self_qAbs (a : RatV3) : qLe (qNeg a) (qAbs a) := by
  have hpos : (0 : Int) ≤ ((a.den : Nat) : Int) := Int.natCast_nonneg _
  have h1 : -a.num ≤ (((-a.num).natAbs : Nat) : Int) := Int.le_natAbs (a := -a.num)
  rw [Int.natAbs_neg] at h1
  have h := Int.mul_le_mul_of_nonneg_right h1 hpos
  show (-a.num) * ((a.den : Nat) : Int) ≤ ((a.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
  exact h

theorem bt3a_qAbs_neg (a : RatV3) : qEq (qAbs (qNeg a)) (qAbs a) := by
  show (((qNeg a).num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
      = ((a.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)
  rw [show (qNeg a).num = -a.num from rfl, Int.natAbs_neg]

theorem bt3a_qAbs_mul (a b : RatV3) : qEq (qAbs (qMul a b)) (qMul (qAbs a) (qAbs b)) := by
  show (((qMul a b).num.natAbs : Nat) : Int) * ((a.den * b.den : Nat) : Int)
      = (((a.num.natAbs : Nat) : Int) * ((b.num.natAbs : Nat) : Int))
        * ((a.den * b.den : Nat) : Int)
  rw [show (qMul a b).num = a.num * b.num from rfl, Int.natAbs_mul, Int.natCast_mul]

theorem bt3a_qAbs_add (a b : RatV3) :
    qLe (qAbs (qAdd a b)) (qAdd (qAbs a) (qAbs b)) := by
  have hbd : (0 : Int) ≤ ((b.den : Nat) : Int) := Int.natCast_nonneg _
  have had : (0 : Int) ≤ ((a.den : Nat) : Int) := Int.natCast_nonneg _
  have hD : (0 : Int) < ((a.den * b.den : Nat) : Int) := by
    have hp : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
    exact Int.natCast_pos.mpr hp
  have hkey : (((qAdd a b).num.natAbs : Nat) : Int)
      ≤ ((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
        + ((b.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int) := by
    have h1 : (a.num * ((b.den : Nat) : Int) + b.num * ((a.den : Nat) : Int)).natAbs
        ≤ (a.num * ((b.den : Nat) : Int)).natAbs + (b.num * ((a.den : Nat) : Int)).natAbs :=
      Int.natAbs_add_le _ _
    have hb2 : (((b.den : Nat) : Int).natAbs) = b.den := by
      have h := Int.natAbs_of_nonneg hbd
      exact Int.ofNat_inj.mp h
    have ha2 : (((a.den : Nat) : Int).natAbs) = a.den := by
      have h := Int.natAbs_of_nonneg had
      exact Int.ofNat_inj.mp h
    have h2 : (a.num * ((b.den : Nat) : Int)).natAbs = a.num.natAbs * b.den := by
      rw [Int.natAbs_mul, hb2]
    have h3 : (b.num * ((a.den : Nat) : Int)).natAbs = b.num.natAbs * a.den := by
      rw [Int.natAbs_mul, ha2]
    have h4 : ((a.num * ((b.den : Nat) : Int) + b.num * ((a.den : Nat) : Int)).natAbs : Int)
        ≤ ((a.num.natAbs * b.den : Nat) : Int) + ((b.num.natAbs * a.den : Nat) : Int) := by
      have hh := Int.ofNat_le.mpr h1
      rw [h2, h3, Int.natCast_add] at hh
      exact hh
    exact h4
  have hmul := Int.mul_le_mul_of_nonneg_right hkey (Int.le_of_lt hD)
  show ((qAdd a b).num.natAbs : Int) * ((a.den * b.den : Nat) : Int)
      ≤ (((a.num.natAbs : Nat) : Int) * ((b.den : Nat) : Int)
        + ((b.num.natAbs : Nat) : Int) * ((a.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int)
  exact hmul

/-! ---------------------------------------------------------------------------
Finite partial sums of a family of shares
--------------------------------------------------------------------------- -/

/-- The finite partial sums qSum f n = f 0 + ... + f (n-1); the empty sum is zero. -/
def qSum (f : Nat → RatV3) : Nat → RatV3
  | 0 => qZero
  | n + 1 => qAdd (qSum f n) (f n)

theorem bt3a_qSum_zero (f : Nat → RatV3) : qEq (qSum f 0) qZero := bt2_qEq_refl _

theorem bt3a_qSum_succ (f : Nat → RatV3) (n : Nat) :
    qEq (qSum f (n + 1)) (qAdd (qSum f n) (f n)) := bt2_qEq_refl _

/-- Additivity of the partial sums. -/
theorem bt3a_qSum_add (f g : Nat → RatV3) (n : Nat) :
    qEq (qSum (fun k => qAdd (f k) (g k)) n) (qAdd (qSum f n) (qSum g n)) := by
  induction n with
  | zero => exact bt2_qEq_symm (bt2_qAdd_zero qZero)
  | succ n ih =>
      show qEq (qAdd (qSum (fun k => qAdd (f k) (g k)) n) (qAdd (f n) (g n)))
        (qAdd (qAdd (qSum f n) (f n)) (qAdd (qSum g n) (g n)))
      refine bt2_qEq_trans (bt2_qAdd_congr_left ih) ?_
      refine bt2_qEq_trans (bt2m_qAdd_swap4 (qSum f n) (qSum g n) (f n) (g n)) ?_
      exact bt2_qEq_symm (bt2_qAdd_assoc (qSum f n) (f n) (qAdd (qSum g n) (g n)))

/-- Pulling a constant factor out of the partial sums. -/
theorem bt3a_qSum_mul_left (c : RatV3) (f : Nat → RatV3) (n : Nat) :
    qEq (qSum (fun k => qMul c (f k)) n) (qMul c (qSum f n)) := by
  induction n with
  | zero => exact bt2_qEq_symm (bt2m_qMul_zero_right c)
  | succ n ih =>
      show qEq (qAdd (qSum (fun k => qMul c (f k)) n) (qMul c (f n)))
        (qMul c (qAdd (qSum f n) (f n)))
      refine bt2_qEq_trans (bt2_qAdd_congr_left ih) ?_
      exact bt2_qEq_symm (bt2_qMul_distrib c (qSum f n) (f n))

/-- The partial sums are monotone in the summands. -/
theorem bt3a_qSum_le (f g : Nat → RatV3) (n : Nat)
    (h : ∀ k, k < n → qLe (f k) (g k)) : qLe (qSum f n) (qSum g n) := by
  induction n with
  | zero => exact bt3a_qLe_refl _
  | succ n ih =>
      show qLe (qAdd (qSum f n) (f n)) (qAdd (qSum g n) (g n))
      exact bt2m_v_qLe_add2 (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

/-- The triangle inequality for the partial sums. -/
theorem bt3a_qSum_abs (f : Nat → RatV3) (n : Nat) :
    qLe (qAbs (qSum f n)) (qSum (fun k => qAbs (f k)) n) := by
  induction n with
  | zero => exact bt2m_qLe_of_qEq bt3a_qAbs_zero
  | succ n ih =>
      show qLe (qAbs (qAdd (qSum f n) (f n))) (qAdd (qSum (fun k => qAbs (f k)) n) (qAbs (f n)))
      exact bt2_qLe_trans (bt3a_qAbs_add (qSum f n) (f n)) (bt2m_qLe_add_right ih)

/-- (c - a) + (a - b) = c - b. -/
theorem bt3a_qAdd_sub_mid (a b c : RatV3) :
    qEq (qAdd (qSub c a) (qSub a b)) (qSub c b) := by
  have h1 : qEq (qAdd (qAdd c (qNeg a)) (qAdd a (qNeg b)))
      (qAdd c (qAdd (qNeg a) (qAdd a (qNeg b)))) :=
    bt2_qAdd_assoc c (qNeg a) (qAdd a (qNeg b))
  have h2 : qEq (qAdd c (qAdd (qNeg a) (qAdd a (qNeg b))))
      (qAdd c (qAdd (qAdd (qNeg a) a) (qNeg b))) :=
    bt2_qAdd_congr_right (bt2_qEq_symm (bt2_qAdd_assoc (qNeg a) a (qNeg b)))
  have h3 : qEq (qAdd c (qAdd (qAdd (qNeg a) a) (qNeg b)))
      (qAdd c (qAdd qZero (qNeg b))) :=
    bt2_qAdd_congr_right (bt2_qAdd_congr_left
      (bt2_qEq_trans (bt2_qAdd_comm (qNeg a) a) (bt2_qAdd_neg a)))
  have h4 : qEq (qAdd c (qAdd qZero (qNeg b))) (qAdd c (qNeg b)) :=
    bt2_qAdd_congr_right (bt2_qEq_symm (bt2n_zero_add (qNeg b)))
  exact bt2_qEq_trans h1 (bt2_qEq_trans h2 (bt2_qEq_trans h3 h4))

/-- Telescoping: the sums of the successive differences collapse to the last
term minus the first. -/
theorem bt3a_qSum_telescope (g : Nat → RatV3) (n : Nat) :
    qEq (qSum (fun k => qSub (g (k + 1)) (g k)) n) (qSub (g n) (g 0)) := by
  induction n with
  | zero => exact bt2_qEq_symm (bt2m_v_sub_self (g 0))
  | succ n ih =>
      show qEq (qAdd (qSum (fun k => qSub (g (k + 1)) (g k)) n) (qSub (g (n + 1)) (g n)))
        (qSub (g (n + 1)) (g 0))
      refine bt2_qEq_trans (bt2_qAdd_congr_left ih) ?_
      refine bt2_qEq_trans (bt2_qAdd_comm (qSub (g n) (g 0)) (qSub (g (n + 1)) (g n))) ?_
      exact bt3a_qAdd_sub_mid (g n) (g 0) (g (n + 1))



/-! ---------------------------------------------------------------------------
Unit-fraction comparison, the generic series theorem and rational brackets
--------------------------------------------------------------------------- -/

/-- A pair of unit fractions 1/B is below a positive share eps as soon as the
doubled denominator is smaller than eps.num * B. -/
theorem bt3a_two_inv_lt_of (B : Nat) (eps : RatV3) (hB : 0 < B) (hp : 0 < eps.num)
    (h : 2 * eps.den < B) :
    qLt (qAdd (⟨1, B, hB⟩ : RatV3) (⟨1, B, hB⟩ : RatV3)) eps := by
  have hBpos : (0 : Int) < ((B : Nat) : Int) := Int.natCast_pos.mpr hB
  have h1 : (1 : Int) ≤ eps.num := hp
  have hlt : ((2 * eps.den : Nat) : Int) < ((B : Nat) : Int) := Int.ofNat_lt.mpr h
  have hstep : ((2 * eps.den : Nat) : Int) < eps.num * ((B : Nat) : Int) := by
    have h2 : ((B : Nat) : Int) ≤ eps.num * ((B : Nat) : Int) := by
      simpa [Int.one_mul] using Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hBpos)
    exact Int.lt_of_lt_of_le hlt h2
  have hL : (1 * ((B : Nat) : Int) + 1 * ((B : Nat) : Int)) = 2 * ((B : Nat) : Int) := by
    rw [Int.one_mul]
    omega
  have hgoal : (2 * ((B : Nat) : Int)) * ((eps.den : Nat) : Int)
      = ((2 * eps.den : Nat) : Int) * ((B : Nat) : Int) := by
    rw [Int.natCast_mul]
    ac_rfl
  have hR : eps.num * ((B * B : Nat) : Int)
      = eps.num * ((B : Nat) : Int) * ((B : Nat) : Int) := by
    rw [Int.natCast_mul]
    ac_rfl
  show (1 * ((B : Nat) : Int) + 1 * ((B : Nat) : Int)) * ((eps.den : Nat) : Int)
      < eps.num * ((B * B : Nat) : Int)
  rw [hL, hgoal, hR]
  exact Int.mul_lt_mul_of_pos_right hstep hBpos

theorem bt3a_series_isReal (S T : Nat → RatV3)
    (hmono : ∀ n, qLe (S n) (S (n + 1)))
    (htail : ∀ n k, qLe (S (n + k)) (qAdd (S n) (T n)))
    (harch : ∀ eps, qLt qZero eps → ∃ N, qLt (T N) eps) :
    IsReal (cSup (fun c => ∃ n : Nat, c = ofRat (S n))) := by
  have hcut : IsCut (cSup (fun c => ∃ n : Nat, c = ofRat (S n))) := by
    refine T_BT_2_2_cSup_isCut _ ⟨ofRat (S 0), 0, rfl⟩ ?_ ?_
    · rintro c ⟨n, rfl⟩
      exact T_BT_2_2_ofRat_isCut (S n)
    · refine ⟨ofRat (qAdd (S 0) (T 0)), T_BT_2_2_ofRat_isCut _, ?_⟩
      rintro c ⟨n, rfl⟩ q hq
      have h := htail 0 n
      rw [Nat.zero_add] at h
      exact bt2_qLt_of_lt_le hq h
  refine ⟨hcut, ?_⟩
  rintro p q hpq
  have hposq : qLt qZero (qSub q p) := bt2_qSub_pos hpq
  obtain ⟨N, hN⟩ := harch (qSub q p) hposq
  haveI : Decidable (qLt p (S N)) := bt3a_dec_qLt p (S N)
  by_cases hdec : qLt p (S N)
  · exact Or.inl ⟨ofRat (S N), ⟨⟨N, rfl⟩, hdec⟩⟩
  · have hSN : qLe (S N) p := bt2_qLe_of_not_lt hdec
    refine Or.inr ?_
    rintro ⟨c, ⟨⟨n, rfl⟩, hq⟩⟩
    have hle : ∀ m, qLe (S m) q := by
      intro m
      rcases Nat.lt_or_ge N m with hlt | hge
      · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
        have h1 : qLe (S m) (qAdd (S N) (T N)) := by
          rw [← hk]
          exact htail N k
        have h2 : qLe (qAdd (S N) (T N)) (qAdd p (T N)) := bt2m_qLe_add_right hSN
        have h3 : qLt (qAdd p (T N)) q :=
          (bt2_qLt_add_sub_iff (a := p) (x := T N) (b := q)).mpr hN
        exact bt2_qLe_trans h1 (bt2_qLe_trans h2 (bt2m_qLe_of_lt h3))
      · exact bt2_qLe_trans (bt2_qLe_trans (bt3a_mono_le' S hmono hge) hSN)
          (bt2m_qLe_of_lt hpq)
    exact (bt2m_not_qLt_of_qLe (hle n)) hq

/-- If every term of a monotone sequence is at most the n-th term plus its tail
bound, then every term is below a rational that exceeds that bound. -/
theorem bt3a_sup_lt (S T : Nat → RatV3) (hmono : ∀ n, qLe (S n) (S (n + 1)))
    (htail : ∀ n k, qLe (S (n + k)) (qAdd (S n) (T n)))
    (n₀ : Nat) (q : RatV3) (h₀ : qLt (S n₀) q) (h₁ : qLt (qAdd (S n₀) (T n₀)) q) :
    ∀ n, qLt (S n) q := by
  intro n
  rcases Nat.lt_or_ge n₀ n with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have h1 : S n = S (n₀ + k) := by rw [hk]
    rw [h1]
    exact bt2m_qLt_of_le_lt (htail n₀ k) h₁
  · exact bt2m_qLt_of_le_lt (bt3a_mono_le' S hmono hge) h₀

theorem bt3a_sup_le (S T : Nat → RatV3) (hmono : ∀ n, qLe (S n) (S (n + 1)))
    (hT : ∀ n, qLe qZero (T n))
    (htail : ∀ n k, qLe (S (n + k)) (qAdd (S n) (T n))) (n₀ : Nat) :
    ∀ n, qLe (S n) (qAdd (S n₀) (T n₀)) := by
  intro n
  rcases Nat.lt_or_ge n₀ n with hlt | hge
  · obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt hlt)
    have h1 : S n = S (n₀ + k) := by rw [hk]
    rw [h1]
    exact htail n₀ k
  · exact bt2_qLe_trans (bt3a_mono_le' S hmono hge) (bt2m_qLe_self_add (hT n₀))

theorem bt3a_bracket_low (S : Nat → RatV3) (n : Nat) (q : RatV3) (h : qLt q (S n)) :
    cLt (ofRat q) (cSup (fun c => ∃ j : Nat, c = ofRat (S j))) := by
  refine ⟨q, ?_, ?_⟩
  · exact ⟨ofRat (S n), ⟨⟨n, rfl⟩, h⟩⟩
  · exact bt2_qLt_irrefl q

theorem bt3a_bracket_high (S T : Nat → RatV3) (hmono : ∀ n, qLe (S n) (S (n + 1)))
    (hT : ∀ n, qLe qZero (T n))
    (htail : ∀ n k, qLe (S (n + k)) (qAdd (S n) (T n)))
    (n₀ : Nat) (q : RatV3) (h : qLt (qAdd (S n₀) (T n₀)) q) :
    cLt (cSup (fun c => ∃ j : Nat, c = ofRat (S j))) (ofRat q) := by
  refine ⟨qAdd (S n₀) (T n₀), h, ?_⟩
  rintro ⟨c, ⟨⟨n, rfl⟩, hn⟩⟩
  have hle : qLe (S n) (qAdd (S n₀) (T n₀)) := bt3a_sup_le S T hmono hT htail n₀ n
  exact absurd hn (Int.not_lt.mpr hle)

end Qubiticks
