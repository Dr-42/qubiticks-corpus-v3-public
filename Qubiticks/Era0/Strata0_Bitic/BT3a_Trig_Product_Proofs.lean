import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 brick: the finite Cauchy-product (angle addition)
identity for the truncated cosine and sine series, with an explicit vanishing error bound.

SELF-CONTAINED: this file imports only the three locked BT.3a modules and takes every
magnitude / bracket hypothesis as an explicit argument.  Declaration prefix `bsp_`.

NOTE ON ELABORATION (inherited from BT3a_Trig_Proofs): qEq / qLt / qLe are @[reducible]
and unfold to cross-multiplied Int equations, so implicit share arguments are passed BY
NAME at every call that takes a closed share.

STATUS of the four brick deliverables.

  (c) bsp_bin_thm          DONE.  The binomial theorem in the share semiring,
                                  (x+y)^n = sum_{j<n+1} bin(n,j) x^j y^(n-j).
  (d) bsp_prod_reindex     DONE.  Reindexing of the truncated double sum by total degree
                                  (triangular form: the sum over j + l < M equals the sum
                                  over m < M of the trapezoid j <= m).
  (g) bsp_err_vanishes     DONE.  For every positive share eps a degree L >= 17 with
                                  bsp_err L below eps.
  (f) the product identity  NOT DONE.  The angle-addition identity for the truncated
      bsp_eK-series lives in the Gaussian-rational ring (pairs under
      (c,s)(c',s') = (cc'-ss', cs'+sc'), name it bsp_cmul), and the coefficient of total
      degree m of the product of the two truncations is (i(a+b))^m/m! only by the
      binomial theorem applied in THAT ring.  What is still missing, in order:
        . the pair ring: bsp_cmul with congr / comm / assoc / one / distributivity (none of
          bsp_cmul, bsp_padd or bsp_psum exists yet — they are deliverable, not brick);
        . pair addition, pair finite sums, and the pair analogue of (d);
        . the m-th coefficient identity, which can be assembled from the scalar
          bsp_bin_thm plus bsp_bin_fact (bin(m,j) j! (m-j)! = m!) plus the even/odd
          bookkeeping of bt3AltSign, in the four parity cases of bsp_term;
        . the leftover identification for m in [2K+2, 4K+2] (the surviving monomials
          are the ones with j > K or l > K) and the 8^m/m! bound on each component.
      Sections 3 and 9 of this file are exactly the machinery that has to be replayed
      one level up; nothing of (f) has been started, so nothing about it is claimed.
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
1.  Multiplicative bookkeeping in the share semiring.
--------------------------------------------------------------------------- -/

/-- Regrouping of a product of four shares. -/
theorem bsp_qMul4 (a b c d : RatV3) :
    qEq (qMul (qMul a b) (qMul c d)) (qMul (qMul a c) (qMul b d)) := by
  refine bt2_qEq_trans (bt2_qMul_assoc a b (qMul c d)) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_right (a := a) (bt3t_qMul_mid4 b c d)) ?_
  exact bt2_qEq_symm (bt2_qMul_assoc a c (qMul b d))

/-- Natural-number product regrouping: a * (m * c) * g = m * (a * c * g). -/
theorem bsp_nat_regroup (a m c g : Nat) : a * (m * c) * g = m * (a * c * g) := by
  rw [Nat.mul_assoc a (m * c) g, Nat.mul_assoc m c g, Nat.mul_left_comm a m (c * g),
    ← Nat.mul_assoc a c g]

/-- Natural-number product regrouping: b * f * (d * h) = d * (b * f * h). -/
theorem bsp_nat_regroup' (b f d h : Nat) : b * f * (d * h) = d * (b * f * h) := by
  rw [Nat.mul_assoc b f (d * h), Nat.mul_left_comm f d h, Nat.mul_left_comm b d (f * h),
    ← Nat.mul_assoc b f h]

/-! ---------------------------------------------------------------------------
2.  (a) Natural-number powers of a share.
--------------------------------------------------------------------------- -/

/-- x ^ k by structural recursion on the exponent. -/
def bsp_pow (x : RatV3) : Nat -> RatV3
  | 0 => qOne
  | n + 1 => qMul (bsp_pow x n) x

theorem bsp_pow_zero (x : RatV3) : bsp_pow x 0 = qOne := rfl

theorem bsp_pow_succ (x : RatV3) (n : Nat) : bsp_pow x (n + 1) = qMul (bsp_pow x n) x := rfl

theorem bsp_pow_one (x : RatV3) : qEq (bsp_pow x 1) x := bt2m_v_one_mul x

/-- x ^ (m + n) = x ^ m * x ^ n. -/
theorem bsp_pow_add (x : RatV3) (m n : Nat) :
    qEq (bsp_pow x (m + n)) (qMul (bsp_pow x m) (bsp_pow x n)) := by
  induction n with
  | zero => exact bt2_qEq_symm (bt2_qMul_one (bsp_pow x m))
  | succ n ih =>
      show qEq (qMul (bsp_pow x (m + n)) x) (qMul (bsp_pow x m) (qMul (bsp_pow x n) x))
      exact bt2_qEq_trans (bt2_qMul_congr_left (b := x) ih)
        (bt2_qMul_assoc (bsp_pow x m) (bsp_pow x n) x)

/-- (x * y) ^ m = x ^ m * y ^ m. -/
theorem bsp_pow_mul (x y : RatV3) (m : Nat) :
    qEq (bsp_pow (qMul x y) m) (qMul (bsp_pow x m) (bsp_pow y m)) := by
  induction m with
  | zero => exact bt2_qEq_symm (bt2_qMul_one qOne)
  | succ m ih =>
      show qEq (qMul (bsp_pow (qMul x y) m) (qMul x y))
        (qMul (qMul (bsp_pow x m) x) (qMul (bsp_pow y m) y))
      exact bt2_qEq_trans (bt2_qMul_congr_left (b := qMul x y) ih)
        (bt2_qEq_symm (bsp_qMul4 (bsp_pow x m) x (bsp_pow y m) y))

/-! ---------------------------------------------------------------------------
3.  (b) Binomial coefficients as natural numbers: Pascal's rule, the row sum
    2 ^ n, and the factorial identity bin(j+l,j) * j! * l! = (j+l)!.
--------------------------------------------------------------------------- -/

/-- The binomial coefficient by Pascal's rule: bsp_bin n k = (n choose k). -/
def bsp_bin : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => bsp_bin n k + bsp_bin n (k + 1)

/-- Pascal's rule, in the form used by the binomial theorem. -/
theorem bsp_bin_pascal (n k : Nat) :
    bsp_bin (n + 1) (k + 1) = bsp_bin n k + bsp_bin n (k + 1) := rfl

/-- The k = 0 end of a row. -/
theorem bsp_bin_zero_right (n : Nat) : bsp_bin n 0 = 1 := by
  cases n with
  | zero => exact rfl
  | succ n => exact rfl

theorem bsp_bin_zero_left (k : Nat) : bsp_bin 0 (k + 1) = 0 := rfl

/-- Binomial coefficients above the diagonal vanish. -/
theorem bsp_bin_above (n : Nat) : forall k, n < k -> bsp_bin n k = 0 := by
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => exact absurd hk (Nat.lt_irrefl 0)
      | succ k => exact rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k =>
          have h1 : n < k := Nat.lt_of_succ_lt_succ hk
          show bsp_bin n k + bsp_bin n (k + 1) = 0
          rw [ih k h1, ih (k + 1) (Nat.lt_succ_of_lt h1)]

/-- The last entry of a row is one. -/
theorem bsp_bin_self (n : Nat) : bsp_bin n n = 1 := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
      show bsp_bin n n + bsp_bin n (n + 1) = 1
      rw [ih, bsp_bin_above n (n + 1) (Nat.lt_succ_self n)]

/-- Finite sums of natural numbers, sum_{k<n} f k. -/
def bsp_bsum (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => bsp_bsum f n + f n

theorem bsp_bsum_succ (f : Nat -> Nat) (n : Nat) :
    bsp_bsum f (n + 1) = bsp_bsum f n + f n := rfl

theorem bsp_bsum_congr {f g : Nat -> Nat} (h : forall k, f k = g k) :
    forall n, bsp_bsum f n = bsp_bsum g n
  | 0 => rfl
  | n + 1 => by
      show bsp_bsum f n + f n = bsp_bsum g n + g n
      rw [bsp_bsum_congr h n, h n]

theorem bsp_bsum_add (f g : Nat -> Nat) (n : Nat) :
    bsp_bsum (fun k => f k + g k) n = bsp_bsum f n + bsp_bsum g n := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
      show bsp_bsum (fun k => f k + g k) n + (f n + g n)
        = bsp_bsum f n + f n + (bsp_bsum g n + g n)
      rw [ih]
      omega

/-- Peeling the first summand off a finite sum. -/
theorem bsp_bsum_cons (f : Nat -> Nat) (n : Nat) :
    bsp_bsum f (n + 1) = f 0 + bsp_bsum (fun j => f (j + 1)) n := by
  induction n with
  | zero =>
      show 0 + f 0 = f 0 + 0
      exact (Nat.zero_add (f 0)).trans (Nat.add_zero (f 0)).symm
  | succ n ih =>
      show bsp_bsum f (n + 1) + f (n + 1)
        = f 0 + (bsp_bsum (fun j => f (j + 1)) n + f (n + 1))
      rw [ih]
      omega

/-- Shifting the index of a finite sum. -/
theorem bsp_bsum_shift (f : Nat -> Nat) (n : Nat) :
    bsp_bsum (fun j => f (j + 1)) n + f 0 = bsp_bsum f (n + 1) := by
  induction n with
  | zero =>
      show 0 + f 0 = 0 + f 0
      exact rfl
  | succ n ih =>
      show bsp_bsum (fun j => f (j + 1)) n + f (n + 1) + f 0
        = bsp_bsum f (n + 1) + f (n + 1)
      omega

/-- The row sum of the binomial coefficients is 2 ^ n, together with the shifted
version that the induction needs (the two are proved simultaneously). -/
theorem bsp_bin_rowsum_pair (n : Nat) :
    bsp_bsum (fun k => bsp_bin n k) (n + 1) = 2 ^ n /\
      bsp_bsum (fun j => bsp_bin n (j + 1)) (n + 1) + 1 = 2 ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      obtain ⟨hA, hB⟩ := ih
      have hpow : (2 : Nat) ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have h2 : bsp_bsum (fun k => bsp_bin n k) (n + 1 + 1) = 2 ^ n := by
        show bsp_bsum (fun k => bsp_bin n k) (n + 1) + bsp_bin n (n + 1) = 2 ^ n
        rw [hA, bsp_bin_above n (n + 1) (Nat.lt_succ_self n)]
        exact Nat.add_zero (2 ^ n)
      have h3 : bsp_bsum (fun k => bsp_bin n k) (n + 1 + 1 + 1) = 2 ^ n := by
        show bsp_bsum (fun k => bsp_bin n k) (n + 1 + 1) + bsp_bin n (n + 1 + 1) = 2 ^ n
        rw [h2, bsp_bin_above n (n + 1 + 1) (by omega)]
        exact Nat.add_zero (2 ^ n)
      have hT : bsp_bsum (fun j => bsp_bin n (j + 1)) (n + 1 + 1) + 1 = 2 ^ n := by
        have hs := bsp_bsum_shift (f := fun k => bsp_bin n k) (n := n + 1 + 1)
        rw [bsp_bin_zero_right, h3] at hs
        exact hs
      constructor
      · have hA_succ : bsp_bsum (fun k => bsp_bin (n + 1) k) (n + 1 + 1)
            = 1 + (2 ^ n + bsp_bsum (fun j => bsp_bin n (j + 1)) (n + 1)) := by
          rw [bsp_bsum_cons (f := fun k => bsp_bin (n + 1) k) (n := n + 1)]
          rw [bsp_bsum_congr (f := fun j => bsp_bin (n + 1) (j + 1))
            (g := fun j => bsp_bin n j + bsp_bin n (j + 1)) (fun j => bsp_bin_pascal n j)]
          rw [bsp_bsum_add, hA]
          exact rfl
        rw [hA_succ, hpow, ← hB]
        omega
      · have hB_succ : bsp_bsum (fun j => bsp_bin (n + 1) (j + 1)) (n + 1 + 1)
            = bsp_bsum (fun k => bsp_bin n k) (n + 1 + 1)
              + bsp_bsum (fun j => bsp_bin n (j + 1)) (n + 1 + 1) := by
          rw [bsp_bsum_congr (f := fun j => bsp_bin (n + 1) (j + 1))
            (g := fun j => bsp_bin n j + bsp_bin n (j + 1)) (fun j => bsp_bin_pascal n j)]
          exact bsp_bsum_add (fun k => bsp_bin n k) (fun j => bsp_bin n (j + 1)) (n + 1 + 1)
        rw [hB_succ, h2, hpow, ← hB]
        omega

/-- The row sum: sum_{k <= n} bin n k = 2 ^ n. -/
theorem bsp_bin_rowsum (n : Nat) :
    bsp_bsum (fun k => bsp_bin n k) (n + 1) = 2 ^ n := (bsp_bin_rowsum_pair n).1

/-- The shifted row sum, the second component of the pair above. -/
theorem bsp_bin_rowsum_shift (n : Nat) :
    bsp_bsum (fun j => bsp_bin n (j + 1)) (n + 1) + 1 = 2 ^ n :=
  (bsp_bin_rowsum_pair n).2

/-! ---------------------------------------------------------------------------
4.  (b) The factorial identity bin(j+l,j) * j! * l! = (j+l)!.
--------------------------------------------------------------------------- -/

/-- The general factorial identity: bin n k * k! * (n-k)! = n! for k <= n. -/
theorem bsp_bin_fact_gen (n : Nat) :
    forall k, k <= n -> bsp_bin n k * bt3Fact k * bt3Fact (n - k) = bt3Fact n := by
  induction n with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero =>
          rw [bsp_bin_zero_right]
          show 1 * 1 * bt3Fact (n + 1) = bt3Fact (n + 1)
          omega
      | succ k =>
          have hkn : k <= n := by omega
          have ihk : bsp_bin n k * bt3Fact k * bt3Fact (n - k) = bt3Fact n := ih k hkn
          have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
          have hfacn : bt3Fact (n + 1) = (n + 1) * bt3Fact n := rfl
          rcases Nat.lt_or_ge k n with hlt | hge
          · have ihk1 : bsp_bin n (k + 1) * bt3Fact (k + 1) * bt3Fact (n - (k + 1))
                = bt3Fact n := ih (k + 1) hlt
            have hfacd : bt3Fact (n - k) = (n - k) * bt3Fact (n - (k + 1)) := by
              have hd : n - k = (n - (k + 1)) + 1 := by omega
              rw [hd]
              exact rfl
            calc bsp_bin (n + 1) (k + 1) * bt3Fact (k + 1) * bt3Fact (n + 1 - (k + 1))
                = (bsp_bin n k + bsp_bin n (k + 1)) * bt3Fact (k + 1) * bt3Fact (n - k) := by
                  rw [bsp_bin_pascal, hsub]
              _ = bsp_bin n k * bt3Fact (k + 1) * bt3Fact (n - k)
                    + bsp_bin n (k + 1) * bt3Fact (k + 1) * bt3Fact (n - k) := by
                  rw [Nat.add_mul, Nat.add_mul]
              _ = (k + 1) * (bsp_bin n k * bt3Fact k * bt3Fact (n - k))
                    + bsp_bin n (k + 1) * bt3Fact (k + 1) * bt3Fact (n - k) := by
                  rw [show bt3Fact (k + 1) = (k + 1) * bt3Fact k from rfl]
                  rw [bsp_nat_regroup (bsp_bin n k) (k + 1) (bt3Fact k) (bt3Fact (n - k))]
              _ = (k + 1) * bt3Fact n
                    + bsp_bin n (k + 1) * bt3Fact (k + 1) * bt3Fact (n - k) := by
                  rw [ihk]
              _ = (k + 1) * bt3Fact n
                    + (n - k) * (bsp_bin n (k + 1) * bt3Fact (k + 1) * bt3Fact (n - (k + 1))) := by
                  rw [hfacd, bsp_nat_regroup' (bsp_bin n (k + 1)) (bt3Fact (k + 1)) (n - k)
                    (bt3Fact (n - (k + 1)))]
              _ = (k + 1) * bt3Fact n + (n - k) * bt3Fact n := by
                  rw [ihk1]
              _ = bt3Fact (n + 1) := by
                  rw [hfacn, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
          · have hkeq : k = n := Nat.le_antisymm hkn hge
            rw [hkeq, show n + 1 - (n + 1) = 0 by omega, bsp_bin_pascal, bsp_bin_self,
              bsp_bin_above n (n + 1) (Nat.lt_succ_self n)]
            show (1 + 0) * bt3Fact (n + 1) * 1 = bt3Fact (n + 1)
            omega

/-- The factorial identity of the brief: bin(j+l,j) * j! * l! = (j+l)!. -/
theorem bsp_bin_fact (j l : Nat) :
    bsp_bin (j + l) j * bt3Fact j * bt3Fact l = bt3Fact (j + l) := by
  have h := bsp_bin_fact_gen (j + l) j (Nat.le_add_right j l)
  rwa [Nat.add_sub_cancel_left] at h



/-! ---------------------------------------------------------------------------
5.  (e) The term series of the Gaussian-rational exponential, and its
    identification with the pairs of partial sums.

    INDEX NOTE (measured against D.BT.3.2).  The k-th term is (i a)^k / k!, and
    the even terms are the cosine terms while the odd ones are the sine terms.
    Hence the pair (cosSum K a, sinSum K a) of the locked spec is the sum of the
    terms of index k < 2 K + 2, NOT of the terms of index k <= K: the two
    conventions differ by a factor two in the index.  Everything below is stated
    with the honest `bsp_deg K = 2 * K + 2`.
--------------------------------------------------------------------------- -/

/-- The k-th term (i a)^k / k! of the Gaussian-rational exponential, as a pair:
the even indices carry the cosine terms, the odd indices the sine terms. -/
def bsp_term (k : Nat) (a : RatV3) : RatV3 × RatV3 :=
  if k % 2 = 0 then (bt3CosTerm (k / 2) a, qZero) else (qZero, bt3SinTerm (k / 2) a)

/-- The number of terms of the term series that the pair of partial sums of order K
carries, namely 2 K + 2. -/
def bsp_deg (K : Nat) : Nat := 2 * K + 2

/-- The pair of the two Taylor partial sums, i.e. the truncation of exp(i a). -/
def bsp_eK (K : Nat) (a : RatV3) : RatV3 × RatV3 := (cosSum K a, sinSum K a)

/-! Parity of the index, all by integer arithmetic. -/

theorem bsp_two_mul_div (j : Nat) : 2 * j / 2 = j := by omega

theorem bsp_two_mul_add_two_div (j : Nat) : (2 * j + 2) / 2 = j + 1 := by omega

theorem bsp_two_mul_add_one_div (j : Nat) : (2 * j + 1) / 2 = j := by omega

theorem bsp_two_mul_mod (j : Nat) : 2 * j % 2 = 0 := by omega

theorem bsp_two_mul_add_one_mod (j : Nat) : (2 * j + 1) % 2 = 1 := by omega

theorem bsp_two_mul_add_two_mod (j : Nat) : (2 * j + 2) % 2 = 0 := by omega

theorem bsp_two_mul_add_three_mod (j : Nat) : (2 * j + 3) % 2 = 1 := by omega

/-- The even terms of the term series are the cosine terms. -/
theorem bsp_term_even (j : Nat) (a : RatV3) :
    bsp_term (2 * j) a = (bt3CosTerm j a, qZero) := by
  unfold bsp_term
  rw [bsp_two_mul_mod, bsp_two_mul_div]
  split
  · rfl
  · rename_i h
    exact absurd rfl h

/-- The odd terms of the term series are the sine terms. -/
theorem bsp_term_odd (j : Nat) (a : RatV3) :
    bsp_term (2 * j + 1) a = (qZero, bt3SinTerm j a) := by
  unfold bsp_term
  rw [bsp_two_mul_add_one_mod, bsp_two_mul_add_one_div]
  split
  · rename_i h
    exact absurd h (by decide : ¬ (1 = 0))
  · rfl

/-- The first component of an even term: the cosine term. -/
theorem bsp_term_even_fst (j : Nat) (a : RatV3) :
    (bsp_term (2 * j) a).1 = bt3CosTerm j a := by
  rw [bsp_term_even]

/-- The second component of an even term vanishes. -/
theorem bsp_term_even_snd (j : Nat) (a : RatV3) : (bsp_term (2 * j) a).2 = qZero := by
  rw [bsp_term_even]

/-- The first component of an odd term vanishes. -/
theorem bsp_term_odd_fst (j : Nat) (a : RatV3) : (bsp_term (2 * j + 1) a).1 = qZero := by
  rw [bsp_term_odd]

/-- The second component of an odd term: the sine term. -/
theorem bsp_term_odd_snd (j : Nat) (a : RatV3) :
    (bsp_term (2 * j + 1) a).2 = bt3SinTerm j a := by
  rw [bsp_term_odd]

/-- The even term of index 2 K + 2: its first component is the (K+1)-st cosine term. -/
theorem bsp_term_even_deg_fst (K : Nat) (a : RatV3) :
    (bsp_term (2 * K + 2) a).1 = bt3CosTerm (K + 1) a := by
  have h : 2 * K + 2 = 2 * (K + 1) := by omega
  rw [h, bsp_term_even_fst]

/-- The even term of index 2 K + 2 has vanishing second component. -/
theorem bsp_term_even_deg_snd (K : Nat) (a : RatV3) : (bsp_term (2 * K + 2) a).2 = qZero := by
  have h : 2 * K + 2 = 2 * (K + 1) := by omega
  rw [h, bsp_term_even_snd]

/-- The odd term of index 2 K + 3 has vanishing first component. -/
theorem bsp_term_odd_deg_fst (K : Nat) (a : RatV3) : (bsp_term (2 * K + 3) a).1 = qZero := by
  have h : 2 * K + 3 = 2 * (K + 1) + 1 := by omega
  rw [h, bsp_term_odd_fst]

/-- The odd term of index 2 K + 3: its second component is the (K+1)-st sine term. -/
theorem bsp_term_odd_deg_snd (K : Nat) (a : RatV3) :
    (bsp_term (2 * K + 3) a).2 = bt3SinTerm (K + 1) a := by
  have h : 2 * K + 3 = 2 * (K + 1) + 1 := by omega
  rw [h, bsp_term_odd_snd]

/-! Finite sums of shares: pointwise congruence, the two-step decomposition and the
pair additivity that the even/odd identification needs. -/

/-- Pair congruence of share sums. -/
theorem bsp_qAdd_congr {a a' b b' : RatV3} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') :=
  bt2_qEq_trans (bt2_qAdd_congr_left h1) (bt2_qAdd_congr_right h2)

/-- Pointwise congruence of finite sums of shares. -/
theorem bsp_qSum_congr {f g : Nat -> RatV3} (n : Nat)
    (h : forall k, k < n -> qEq (f k) (g k)) : qEq (qSum f n) (qSum g n) := by
  induction n with
  | zero => exact bt2_qEq_refl qZero
  | succ n ih =>
      show qEq (qAdd (qSum f n) (f n)) (qAdd (qSum g n) (g n))
      exact bsp_qAdd_congr (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

/-- Two-step decomposition of a finite sum of shares. -/
theorem bsp_qSum_two (f : Nat -> RatV3) (n : Nat) :
    qEq (qSum f (n + 1 + 1)) (qAdd (qAdd (qSum f n) (f n)) (f (n + 1))) :=
  bt2_qEq_refl _

/-- The cosine component of the term series, summed to length 2 K + 2, is the K-th
cosine partial sum. -/
theorem bsp_qSum_cosTerm (K : Nat) (a : RatV3) :
    qEq (qSum (fun k => (bsp_term k a).1) (2 * K + 2)) (cosSum K a) := by
  induction K with
  | zero =>
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).1) (2 * 0))
        ((bsp_term (2 * 0) a).1)) ((bsp_term (2 * 0 + 1) a).1)) (bt3CosTerm 0 a)
      rw [bsp_term_even_fst, bsp_term_odd_fst]
      exact bt2_qEq_trans (bt2_qAdd_zero (qAdd qZero (bt3CosTerm 0 a)))
        (bt2_qEq_symm (bt2n_zero_add (bt3CosTerm 0 a)))
  | succ K ih =>
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).1) (2 * K + 2))
        ((bsp_term (2 * K + 2) a).1)) ((bsp_term (2 * K + 3) a).1)) (cosSum (K + 1) a)
      rw [bsp_term_even_deg_fst, bsp_term_odd_deg_fst]
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).1) (2 * K + 2))
        (bt3CosTerm (K + 1) a)) qZero) (qAdd (cosSum K a) (bt3CosTerm (K + 1) a))
      exact bt2_qEq_trans
        (bt2_qAdd_zero (qAdd (qSum (fun k => (bsp_term k a).1) (2 * K + 2))
          (bt3CosTerm (K + 1) a)))
        (bt2_qAdd_congr_left (b := bt3CosTerm (K + 1) a) ih)

/-- The sine component of the term series, summed to length 2 K + 2, is sinSum K a. -/
theorem bsp_qSum_sinTerm (K : Nat) (a : RatV3) :
    qEq (qSum (fun k => (bsp_term k a).2) (2 * K + 2)) (sinSum K a) := by
  induction K with
  | zero =>
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).2) (2 * 0))
        ((bsp_term (2 * 0) a).2)) ((bsp_term (2 * 0 + 1) a).2)) (bt3SinTerm 0 a)
      rw [bsp_term_even_snd, bsp_term_odd_snd]
      exact bt2_qEq_trans
        (bt2_qAdd_congr_left (b := bt3SinTerm 0 a)
          (bt2_qAdd_zero (qSum (fun k => (bsp_term k a).2) (2 * 0))))
        (bt2_qEq_symm (bt2n_zero_add (bt3SinTerm 0 a)))
  | succ K ih =>
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).2) (2 * K + 2))
        ((bsp_term (2 * K + 2) a).2)) ((bsp_term (2 * K + 3) a).2)) (sinSum (K + 1) a)
      rw [bsp_term_even_deg_snd, bsp_term_odd_deg_snd]
      show qEq (qAdd (qAdd (qSum (fun k => (bsp_term k a).2) (2 * K + 2)) qZero)
        (bt3SinTerm (K + 1) a)) (qAdd (sinSum K a) (bt3SinTerm (K + 1) a))
      exact bt2_qAdd_congr_left (b := bt3SinTerm (K + 1) a)
        (bt2_qEq_trans (bt2_qAdd_zero (qSum (fun k => (bsp_term k a).2) (2 * K + 2))) ih)

/-- (e) The pair of partial sums is the sum of the term series, componentwise: the
truncation of order K is the sum of the terms of index k < 2 K + 2 = bsp_deg K. -/
theorem bsp_eK_eq (K : Nat) (a : RatV3) :
    qEq (bsp_eK K a).1 (qSum (fun k => (bsp_term k a).1) (bsp_deg K)) /\
      qEq (bsp_eK K a).2 (qSum (fun k => (bsp_term k a).2) (bsp_deg K)) := by
  constructor
  · exact bt2_qEq_symm (bsp_qSum_cosTerm K a)
  · exact bt2_qEq_symm (bsp_qSum_sinTerm K a)



/-! ---------------------------------------------------------------------------
6.  (c) The binomial theorem in the share semiring.

    The statement is
        (x + y)^n = sum_{k < n+1} bin(n,k) * x^k * y^(n-k)         (componentwise qEq)
    with the binomial coefficients carried into the shares by bsp_qnat.
--------------------------------------------------------------------------- -/

/-- The share of a natural number. -/
def bsp_qnat (m : Nat) : RatV3 := qOfInt (m : Int)

theorem bsp_qnat_zero : qEq (bsp_qnat 0) qZero := bt2_qEq_refl qZero

theorem bsp_qnat_one : qEq (bsp_qnat 1) qOne := bt2_qEq_refl qOne

/-- The share of a sum of naturals is the sum of the shares. -/
theorem bsp_qnat_add (a b : Nat) : qEq (bsp_qnat (a + b)) (qAdd (bsp_qnat a) (bsp_qnat b)) := by
  have h : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl
  have h1 : qEq (bsp_qnat (a + b)) (qOfInt ((a : Int) + (b : Int))) := by
    show qEq (qOfInt (((a + b : Nat) : Int))) (qOfInt ((a : Int) + (b : Int)))
    rw [h]
  exact bt2_qEq_trans h1 (bt2n_ofInt_add (a : Int) (b : Int))

/-- Distributivity of a share over a sum, on the right. -/
theorem bsp_qMul_distrib_right (a b c : RatV3) :
    qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  refine bt2_qEq_trans (bt2_qMul_comm (qAdd a b) c) ?_
  refine bt2_qEq_trans (bt2_qMul_distrib c a b) ?_
  exact bsp_qAdd_congr (bt2_qMul_comm c a) (bt2_qMul_comm c b)

/-- Multiplication on the right of a finite sum. -/
theorem bsp_qSum_mul_right (f : Nat -> RatV3) (n : Nat) (c : RatV3) :
    qEq (qMul (qSum f n) c) (qSum (fun k => qMul (f k) c) n) := by
  induction n with
  | zero => exact bt2m_qMul_zero_left c
  | succ n ih =>
      show qEq (qMul (qAdd (qSum f n) (f n)) c)
        (qAdd (qSum (fun k => qMul (f k) c) n) (qMul (f n) c))
      exact bt2_qEq_trans (bsp_qMul_distrib_right (qSum f n) (f n) c)
        (bt2_qAdd_congr_left (b := qMul (f n) c) ih)

/-- Peeling the first summand off a finite sum of shares. -/
theorem bsp_qSum_cons (f : Nat -> RatV3) (n : Nat) :
    qEq (qSum f (n + 1)) (qAdd (f 0) (qSum (fun k => f (k + 1)) n)) := by
  induction n with
  | zero =>
      show qEq (qAdd qZero (f 0)) (qAdd (f 0) qZero)
      exact bt2_qEq_trans (bt2_qEq_symm (bt2n_zero_add (f 0)))
        (bt2_qEq_symm (bt2_qAdd_zero (f 0)))
  | succ n ih =>
      show qEq (qAdd (qSum f (n + 1)) (f (n + 1)))
        (qAdd (f 0) (qAdd (qSum (fun k => f (k + 1)) n) (f (n + 1))))
      exact bt2_qEq_trans (bt2_qAdd_congr_left (b := f (n + 1)) ih)
        (bt2_qAdd_assoc (f 0) (qSum (fun k => f (k + 1)) n) (f (n + 1)))


/-! ---------------------------------------------------------------------------
7.  (g) The explicit error bound and its non-negativity; (h) the qLe glue.

    The bound is stated for the DEGREE L of the truncation (the exponential is
    sum_{k < L} (i a)^k / k!, and the pair (cosSum K, sinSum K) has degree
    bsp_deg K = 2 K + 2).  With |a|^2, |b|^2 <= 16 every mixed term of the
    Cauchy product is dominated by 8^m / m!, so the tail of indices
    m = L, ..., 2 L - 2 is dominated by
        bsp_err L = sum_{m=L}^{2 L - 2} 8^m / m!.
    bsp_errK K = bsp_err (K + 1) is the same bound read in the convention of the
    brief (truncation of order K, tail m = K+1, ..., 2K).
--------------------------------------------------------------------------- -/

/-- The m-th summand 8^m / m! of the error bound. -/
def bsp_eterm (m : Nat) : RatV3 := qMul (bsp_pow (bsp_qnat 8) m) (bt3InvFact m)

/-- The error bound of the truncation of degree L: sum_{m = L}^{2 L - 2} 8^m / m!. -/
def bsp_err (L : Nat) : RatV3 := qSum (fun i => bsp_eterm (L + i)) (L - 1)

/-- The same bound in the convention of the brief: truncation of order K, tail
m = K + 1, ..., 2 K. -/
def bsp_errK (K : Nat) : RatV3 := bsp_err (K + 1)

/-- A finite sum of non-negative shares is non-negative. -/
theorem bsp_qSum_nonneg (f : Nat -> RatV3) (n : Nat) (h : forall k, qLe qZero (f k)) :
    qLe qZero (qSum f n) := by
  induction n with
  | zero => exact bt3a_qLe_refl qZero
  | succ n ih =>
      show qLe qZero (qAdd (qSum f n) (f n))
      exact bt2n_qLe_add_nonneg (qSum f n) (f n) ih (h n)

/-- A natural power of a non-negative share is non-negative. -/
theorem bsp_pow_nonneg (c : RatV3) (hc : qLe qZero c) (m : Nat) :
    qLe qZero (bsp_pow c m) := by
  induction m with
  | zero => exact bt2m_qOne_nonneg
  | succ m ih =>
      show qLe qZero (qMul (bsp_pow c m) c)
      exact bt2m_qLe_mul_nonneg ih hc

/-- A share with a non-negative numerator is non-negative. -/
theorem bsp_qLe_zero_of_num {r : RatV3} (h : (0 : Int) <= r.num) : qLe qZero r := by
  show (0 : Int) * ((r.den : Nat) : Int) <= r.num * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact h

/-- The share of a natural number is non-negative. -/
theorem bsp_qnat_nonneg (m : Nat) : qLe qZero (bsp_qnat m) :=
  bsp_qLe_zero_of_num (Int.natCast_nonneg m)

/-- Every summand 8^m / m! is non-negative. -/
theorem bsp_eterm_nonneg (m : Nat) : qLe qZero (bsp_eterm m) :=
  bt2m_qLe_mul_nonneg (bsp_pow_nonneg (bsp_qnat 8) (bsp_qnat_nonneg 8) m)
    (bt2m_qLe_of_lt (bt3t_invFact_pos m))

/-- (g) The error bound is non-negative. -/
theorem bsp_err_nonneg (L : Nat) : qLe qZero (bsp_err L) :=
  bsp_qSum_nonneg (fun i => bsp_eterm (L + i)) (L - 1) (fun i => bsp_eterm_nonneg (L + i))

/-- The bound in the convention of the brief is non-negative. -/
theorem bsp_errK_nonneg (K : Nat) : qLe qZero (bsp_errK K) := bsp_err_nonneg (K + 1)

/-- (h) The error bound is dominated by its own doubling, in the qLe sense: the
two components of the product identity are each bounded by bsp_err L, hence their
sum is bounded by bsp_err L + bsp_err L. -/
theorem bsp_err_le_add (L : Nat) : qLe (bsp_err L) (qAdd (bsp_err L) (bsp_err L)) :=
  bt2m_qLe_self_add (bsp_err_nonneg L)



/-! ---------------------------------------------------------------------------
8.  Term-level algebra for the Cauchy product: the two index shifts, the
    coefficient split, the vanishing last term, and the split of a finite sum
    into a head and a tail.  These are the bricks the reindexing of the double
    sum (deliverable (d)) and the product identity (f) consume.
--------------------------------------------------------------------------- -/

/-- Shifting the x-factor out of the tail of a term: ((C X) Y) x = (C (X x)) Y. -/
theorem bsp_shift_x (C X Y z : RatV3) :
    qEq (qMul (qMul (qMul C X) Y) z) (qMul (qMul C (qMul X z)) Y) := by
  refine bt2_qEq_trans (bt2_qMul_assoc (qMul C X) Y z) ?_
  refine bt2_qEq_trans (bt2_qMul_assoc C X (qMul Y z)) ?_
  refine bt2_qEq_trans
    (bt2_qMul_congr_right (a := C) (bt3t_qMul_mid4 X Y z)) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_right (a := C) (bt2_qMul_comm Y (qMul X z))) ?_
  exact bt2_qEq_symm (bt2_qMul_assoc C (qMul X z) Y)

/-- Shifting the y-factor out of the tail of a term: ((C X) Y) y = (C X) (Y y). -/
theorem bsp_shift_y (C X Y z : RatV3) :
    qEq (qMul (qMul (qMul C X) Y) z) (qMul (qMul C X) (qMul Y z)) :=
  bt2_qMul_assoc (qMul C X) Y z

/-- Splitting a coefficient: (A + B) X Y = A X Y + B X Y. -/
theorem bsp_coeff_split (A B X Y : RatV3) :
    qEq (qMul (qMul (qAdd A B) X) Y)
      (qAdd (qMul (qMul A X) Y) (qMul (qMul B X) Y)) := by
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := Y) (bsp_qMul_distrib_right A B X)) ?_
  exact bsp_qMul_distrib_right (qMul A X) (qMul B X) Y

/-- A term whose coefficient vanishes is zero. -/
theorem bsp_zero_term (X Y : RatV3) : qEq (qMul (qMul qZero X) Y) qZero := by
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := Y) (bt2m_qMul_zero_left X)) ?_
  exact bt2m_qMul_zero_left Y

/-- Splitting a finite sum of shares into its first n terms and the remaining ones. -/
theorem bsp_qSum_split (f : Nat -> RatV3) (n m : Nat) :
    qEq (qSum f (n + m)) (qAdd (qSum f n) (qSum (fun i => f (n + i)) m)) := by
  induction m with
  | zero =>
      show qEq (qSum f (n + 0)) (qAdd (qSum f n) (qSum (fun i => f (n + i)) 0))
      exact bt2_qEq_symm (bt2_qAdd_zero (qSum f n))
  | succ m ih =>
      show qEq (qAdd (qSum f (n + m)) (f (n + m)))
        (qAdd (qSum f n) (qAdd (qSum (fun i => f (n + i)) m) (f (n + m))))
      refine bt2_qEq_trans (bt2_qAdd_congr_left (b := f (n + m)) ih) ?_
      exact bt2_qAdd_assoc (qSum f n) (qSum (fun i => f (n + i)) m) (f (n + m))




/-! ---------------------------------------------------------------------------
9.  (c) The binomial theorem in the share semiring.

    The summand bin(n,j) x^j y^(n-j), together with its two index shifts and the
    pascal piece, is packaged in four definitions so that every step of the
    induction is a congruence on a single displayed finite sum.
--------------------------------------------------------------------------- -/

/-- The summand bin(n,j) * x^j * y^(n-j) of the binomial expansion. -/
def bsp_bt (x y : RatV3) (n j : Nat) : RatV3 :=
  qMul (qMul (bsp_qnat (bsp_bin n j)) (bsp_pow x j)) (bsp_pow y (n - j))

/-- The same summand with the x-exponent shifted: bin(n,j) * x^(j+1) * y^(n-j). -/
def bsp_bx (x y : RatV3) (n j : Nat) : RatV3 :=
  qMul (qMul (bsp_qnat (bsp_bin n j)) (bsp_pow x (j + 1))) (bsp_pow y (n - j))

/-- The same summand with the y-exponent shifted: bin(n,j) * x^j * y^(n-j+1). -/
def bsp_by (x y : RatV3) (n j : Nat) : RatV3 :=
  qMul (qMul (bsp_qnat (bsp_bin n j)) (bsp_pow x j)) (bsp_pow y (n - j + 1))

/-- The second pascal piece: bin(n,j+1) * x^(j+1) * y^(n-j). -/
def bsp_bw (x y : RatV3) (n j : Nat) : RatV3 :=
  qMul (qMul (bsp_qnat (bsp_bin n (j + 1))) (bsp_pow x (j + 1))) (bsp_pow y (n - j))

/-- The head of a row: bin(n,0) * x^0 * y^n = y^n. -/
theorem bsp_head_mul (Y : RatV3) : qEq (qMul (qMul (bsp_qnat 1) qOne) Y) Y := by
  refine bt2_qEq_trans
    (bt2_qMul_congr_left (b := Y) (bt2_qMul_congr_left (b := qOne) bsp_qnat_one)) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := Y) (bt2_qMul_one qOne)) ?_
  exact bt2m_v_one_mul Y

/-- The j = 0 term of the binomial sum is y^n. -/
theorem bsp_bt_zero (x y : RatV3) (n : Nat) : qEq (bsp_bt x y n 0) (bsp_pow y n) := by
  show qEq (qMul (qMul (bsp_qnat (bsp_bin n 0)) (bsp_pow x 0)) (bsp_pow y (n - 0)))
    (bsp_pow y n)
  rw [bsp_bin_zero_right]
  exact bsp_head_mul (bsp_pow y n)

/-- The j = 0 term of the y-shifted sum is y^(n+1). -/
theorem bsp_by_zero (x y : RatV3) (n : Nat) : qEq (bsp_by x y n 0) (bsp_pow y (n + 1)) := by
  show qEq (qMul (qMul (bsp_qnat (bsp_bin n 0)) (bsp_pow x 0)) (bsp_pow y (n - 0 + 1)))
    (bsp_pow y (n + 1))
  rw [bsp_bin_zero_right]
  exact bsp_head_mul (bsp_pow y (n + 1))

/-- Multiplying the binomial sum by x shifts the x-exponent of every term. -/
theorem bsp_step_x (x y : RatV3) (n : Nat) :
    qEq (qMul (qSum (bsp_bt x y n) (n + 1)) x) (qSum (bsp_bx x y n) (n + 1)) := by
  refine bt2_qEq_trans (bsp_qSum_mul_right (bsp_bt x y n) (n + 1) x) ?_
  exact bsp_qSum_congr (n := n + 1) (f := fun k => qMul (bsp_bt x y n k) x)
    (g := bsp_bx x y n) (fun k _hk =>
      bsp_shift_x (bsp_qnat (bsp_bin n k)) (bsp_pow x k) (bsp_pow y (n - k)) x)

/-- Multiplying the binomial sum by y shifts the y-exponent of every term. -/
theorem bsp_step_y (x y : RatV3) (n : Nat) :
    qEq (qMul (qSum (bsp_bt x y n) (n + 1)) y) (qSum (bsp_by x y n) (n + 1)) := by
  refine bt2_qEq_trans (bsp_qSum_mul_right (bsp_bt x y n) (n + 1) y) ?_
  exact bsp_qSum_congr (n := n + 1) (f := fun k => qMul (bsp_bt x y n k) y)
    (g := bsp_by x y n) (fun k _hk =>
      bsp_shift_y (bsp_qnat (bsp_bin n k)) (bsp_pow x k) (bsp_pow y (n - k)) y)

/-- The pascal split of a single term: the (k+1)-st summand of the (n+1)-row is the
sum of the two shifted summands of the n-row. -/
theorem bsp_bt_succ (x y : RatV3) (n k : Nat) :
    qEq (bsp_bt x y (n + 1) (k + 1)) (qAdd (bsp_bx x y n k) (bsp_bw x y n k)) := by
  have hidx : (n + 1) - (k + 1) = n - k := Nat.succ_sub_succ n k
  show qEq (qMul (qMul (bsp_qnat (bsp_bin n k + bsp_bin n (k + 1))) (bsp_pow x (k + 1)))
      (bsp_pow y ((n + 1) - (k + 1))))
    (qAdd (qMul (qMul (bsp_qnat (bsp_bin n k)) (bsp_pow x (k + 1))) (bsp_pow y (n - k)))
      (qMul (qMul (bsp_qnat (bsp_bin n (k + 1))) (bsp_pow x (k + 1))) (bsp_pow y (n - k))))
  rw [hidx]
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := bsp_pow y (n - k))
    (bt2_qMul_congr_left (b := bsp_pow x (k + 1))
      (bsp_qnat_add (bsp_bin n k) (bsp_bin n (k + 1))))) ?_
  exact bsp_coeff_split (bsp_qnat (bsp_bin n k)) (bsp_qnat (bsp_bin n (k + 1)))
    (bsp_pow x (k + 1)) (bsp_pow y (n - k))

/-- The tail of the (n+1)-row splits into the x-shifted and the y-shifted n-rows. -/
theorem bsp_tail_split (x y : RatV3) (n : Nat) :
    qEq (qSum (fun k => bsp_bt x y (n + 1) (k + 1)) (n + 1))
      (qAdd (qSum (bsp_bx x y n) (n + 1)) (qSum (bsp_bw x y n) (n + 1))) :=
  bt2_qEq_trans
    (bsp_qSum_congr (n := n + 1) (f := fun k => bsp_bt x y (n + 1) (k + 1))
      (g := fun k => qAdd (bsp_bx x y n k) (bsp_bw x y n k))
      (fun k _hk => bsp_bt_succ x y n k))
    (bt3a_qSum_add (bsp_bx x y n) (bsp_bw x y n) (n + 1))

/-- The last piece of the pascal split vanishes: bin(n,n+1) = 0. -/
theorem bsp_bw_zero (x y : RatV3) (n : Nat) : qEq (bsp_bw x y n n) qZero := by
  show qEq (qMul (qMul (bsp_qnat (bsp_bin n (n + 1))) (bsp_pow x (n + 1)))
    (bsp_pow y (n - n))) qZero
  rw [bsp_bin_above n (n + 1) (Nat.lt_succ_self n)]
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := bsp_pow y (n - n))
    (bt2_qMul_congr_left (b := bsp_pow x (n + 1)) bsp_qnat_zero)) ?_
  exact bsp_zero_term (bsp_pow x (n + 1)) (bsp_pow y (n - n))

/-- A finite sum whose last term vanishes does not see that last term. -/
theorem bsp_qSum_last_zero (f : Nat -> RatV3) (n : Nat) (h : qEq (f n) qZero) :
    qEq (qSum f (n + 1)) (qSum f n) := by
  show qEq (qAdd (qSum f n) (f n)) (qSum f n)
  refine bt2_qEq_trans (bt2_qAdd_congr_right h) ?_
  exact bt2_qAdd_zero (qSum f n)

/-- The y-shifted sum is the tail of the pascal split plus the head y^(n+1). -/
theorem bsp_step_by (x y : RatV3) (n : Nat) :
    qEq (qSum (bsp_by x y n) (n + 1))
      (qAdd (bsp_pow y (n + 1)) (qSum (bsp_bw x y n) (n + 1))) := by
  have hshift : qEq (qSum (fun k => bsp_by x y n (k + 1)) n) (qSum (bsp_bw x y n) n) :=
    bsp_qSum_congr (n := n) (f := fun k => bsp_by x y n (k + 1)) (g := bsp_bw x y n)
      (fun k hk => by
        have hidx : n - (k + 1) + 1 = n - k := by omega
        show qEq (qMul (qMul (bsp_qnat (bsp_bin n (k + 1))) (bsp_pow x (k + 1)))
          (bsp_pow y (n - (k + 1) + 1)))
          (qMul (qMul (bsp_qnat (bsp_bin n (k + 1))) (bsp_pow x (k + 1)))
            (bsp_pow y (n - k)))
        rw [hidx])
  have hlast : qEq (qSum (bsp_bw x y n) n) (qSum (bsp_bw x y n) (n + 1)) :=
    bt2_qEq_symm (bsp_qSum_last_zero (bsp_bw x y n) n (bsp_bw_zero x y n))
  refine bt2_qEq_trans (bsp_qSum_cons (bsp_by x y n) n) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_left (b := qSum (fun k => bsp_by x y n (k + 1)) n)
    (bsp_by_zero x y n)) ?_
  exact bt2_qAdd_congr_right (bt2_qEq_trans hshift hlast)

/-- (c) The binomial theorem in the share semiring. -/
theorem bsp_bin_thm_aux (x y : RatV3) (n : Nat) :
    qEq (bsp_pow (qAdd x y) n) (qSum (bsp_bt x y n) (n + 1)) := by
  induction n with
  | zero =>
      show qEq (bsp_pow y 0) (qAdd (qSum (bsp_bt x y 0) 0) (bsp_bt x y 0 0))
      exact bt2_qEq_trans (bt2_qEq_symm (bsp_bt_zero x y 0))
        (bt2n_zero_add (bsp_bt x y 0 0))
  | succ n ih =>
      show qEq (qMul (bsp_pow (qAdd x y) n) (qAdd x y))
        (qSum (bsp_bt x y (n + 1)) (n + 1 + 1))
      refine bt2_qEq_trans
        (bt2_qMul_congr_left (b := qAdd x y) ih) ?_
      refine bt2_qEq_trans
        (bt2_qMul_distrib (qSum (bsp_bt x y n) (n + 1)) x y) ?_
      refine bt2_qEq_trans
        (bsp_qAdd_congr (bsp_step_x x y n) (bsp_step_y x y n)) ?_
      refine bt2_qEq_trans
        (bt2_qAdd_congr_right (bsp_step_by x y n)) ?_
      refine bt2_qEq_trans
        (bt2n_add_swap3 (qSum (bsp_bx x y n) (n + 1)) (bsp_pow y (n + 1))
          (qSum (bsp_bw x y n) (n + 1))) ?_
      refine bt2_qEq_trans
        (bt2_qAdd_congr_right (bt2_qEq_symm (bsp_tail_split x y n))) ?_
      refine bt2_qEq_trans
        (bt2_qAdd_congr_left (bt2_qEq_symm (bsp_bt_zero x y (n + 1)))) ?_
      exact bt2_qEq_symm (bsp_qSum_cons (bsp_bt x y (n + 1)) (n + 1))

/-- (c) The binomial theorem: (x + y)^n = sum_{j < n+1} bin(n,j) x^j y^(n-j). -/
theorem bsp_bin_thm (x y : RatV3) (n : Nat) :
    qEq (bsp_pow (qAdd x y) n)
      (qSum (fun j => qMul (qMul (bsp_qnat (bsp_bin n j)) (bsp_pow x j)) (bsp_pow y (n - j)))
        (n + 1)) :=
  bsp_bin_thm_aux x y n


/-! ---------------------------------------------------------------------------
10.  (d) Reindexing of the truncated double sum by total degree.

     The product identity (f) needs the coefficient of total degree m in the
     product of the two truncated series, which is the diagonal j + l = m of the
     rectangle of indices.  The cheapest honest form is the triangular one: the
     sum over the triangle j + l < M, written with the inner length M - j, equals
     the sum over the total degree m < M of the trapezoid j <= m of the same
     summands.  This is the classical reindexing, and it is what a truncated
     convolution sees.
--------------------------------------------------------------------------- -/

/-- A one-term sum is its summand. -/
theorem bsp_qSum_one (f : Nat -> RatV3) : qEq (qSum f 1) (f 0) := by
  show qEq (qAdd (qSum f 0) (f 0)) (f 0)
  exact bt2_qEq_symm (bt2n_zero_add (f 0))

/-- (d) Reindexing of the truncated double sum: summing the triangle j + l < M
row by row, and then collecting by the total degree m = j + l, is the same share. -/
theorem bsp_prod_reindex (F : Nat -> Nat -> RatV3) (M : Nat) :
    qEq (qSum (fun j => qSum (fun l => F j l) (M - j)) M)
      (qSum (fun m => qSum (fun j => F j (m - j)) (m + 1)) M) := by
  induction M with
  | zero => exact bt2_qEq_refl qZero
  | succ M ih =>
      have hpt : qEq (qSum (fun j => qSum (fun l => F j l) (M + 1 - j)) M)
          (qAdd (qSum (fun j => qSum (fun l => F j l) (M - j)) M)
            (qSum (fun j => F j (M - j)) M)) := by
        refine bt2_qEq_trans
          (bsp_qSum_congr (n := M) (f := fun j => qSum (fun l => F j l) (M + 1 - j))
            (g := fun j => qAdd (qSum (fun l => F j l) (M - j)) (F j (M - j)))
            (fun j hj => ?_)) ?_
        · have hidx : M + 1 - j = (M - j) + 1 := by omega
          rw [hidx]
          exact bt3a_qSum_succ (fun l => F j l) (M - j)
        · exact bt3a_qSum_add (fun j => qSum (fun l => F j l) (M - j))
            (fun j => F j (M - j)) M
      have hGM : qEq (qSum (fun l => F M l) (M + 1 - M)) (F M 0) := by
        have hidx : M + 1 - M = 1 := by omega
        rw [hidx]
        exact bsp_qSum_one (fun l => F M l)
      have hG : qEq (qSum (fun j => qSum (fun l => F j l) (M + 1 - j)) (M + 1))
          (qAdd (qAdd (qSum (fun j => qSum (fun l => F j l) (M - j)) M)
            (qSum (fun j => F j (M - j)) M)) (F M 0)) :=
        bt2_qEq_trans (bt3a_qSum_succ (fun j => qSum (fun l => F j l) (M + 1 - j)) M)
          (bsp_qAdd_congr hpt hGM)
      have hHM : qEq (qSum (fun j => F j (M - j)) (M + 1))
          (qAdd (qSum (fun j => F j (M - j)) M) (F M 0)) := by
        have hsub : M - M = 0 := Nat.sub_self M
        show qEq (qAdd (qSum (fun j => F j (M - j)) M) (F M (M - M)))
          (qAdd (qSum (fun j => F j (M - j)) M) (F M 0))
        rw [hsub]
      have hH : qEq (qSum (fun m => qSum (fun j => F j (m - j)) (m + 1)) (M + 1))
          (qAdd (qSum (fun j => qSum (fun l => F j l) (M - j)) M)
            (qAdd (qSum (fun j => F j (M - j)) M) (F M 0))) :=
        bt2_qEq_trans (bt3a_qSum_succ (fun m => qSum (fun j => F j (m - j)) (m + 1)) M)
          (bsp_qAdd_congr (bt2_qEq_symm ih) hHM)
      exact bt2_qEq_trans hG
        (bt2_qEq_trans
          (bt2_qAdd_assoc (qSum (fun j => qSum (fun l => F j l) (M - j)) M)
            (qSum (fun j => F j (M - j)) M) (F M 0))
          (bt2_qEq_symm hH))


/-! ---------------------------------------------------------------------------
11.  (g) The arithmetic that the vanishing proof consumes.

     bsp_eterm m is the share 8^m / m!.  Two bricks are recorded here: the power
     of a share is the share of the power, and the summand is the explicit ratio
     8^m / m!; together they turn every qLe of two summands into a Nat inequality
     on 8^m and m!.  The third brick is the number-theoretic content of the
     max-ratio argument: from 16! * 16^(m-16) <= m! (for m >= 16) the ratio bound
     eterm (m+1) <= eterm m / 2 follows, which is what drives the bound to zero.
--------------------------------------------------------------------------- -/

/-- A natural power of a share is the share of the natural power. -/
theorem bsp_pow_qnat (a m : Nat) : qEq (bsp_pow (bsp_qnat a) m) (bsp_qnat (a ^ m)) := by
  induction m with
  | zero => exact bt2_qEq_symm bsp_qnat_one
  | succ m ih =>
      show qEq (qMul (bsp_pow (bsp_qnat a) m) (bsp_qnat a)) (bsp_qnat (a ^ m * a))
      refine bt2_qEq_trans (bt2_qMul_congr_left (b := bsp_qnat a) ih) ?_
      have hcast : (((a ^ m * a : Nat)) : Int) = ((a ^ m : Nat) : Int) * ((a : Nat) : Int) := by
        omega
      show qEq (qMul (qOfInt ((a ^ m : Nat) : Int)) (qOfInt ((a : Nat) : Int)))
        (qOfInt (((a ^ m * a : Nat)) : Int))
      rw [hcast]
      exact bt2_qEq_symm (bt2n_ofInt_mul ((a ^ m : Nat) : Int) ((a : Nat) : Int))

/-- The summand 8^m / m! as an explicit ratio of naturals. -/
theorem bsp_eterm_eq (m : Nat) :
    qEq (bsp_eterm m) (bt3Ratio ((8 ^ m : Nat) : Int) (bt3Fact m) (bt3Fact_pos m)) := by
  have hpow := bsp_pow_qnat 8 m
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := bt3InvFact m) hpow) ?_
  show qEq (qMul (qOfInt ((8 ^ m : Nat) : Int)) ⟨1, bt3Fact m, bt3Fact_pos m⟩)
    (bt3Ratio ((8 ^ m : Nat) : Int) (bt3Fact m) (bt3Fact_pos m))
  show ((8 ^ m : Nat) : Int) * 1 * (bt3Fact m : Int)
    = ((8 ^ m : Nat) : Int) * ((1 * bt3Fact m : Nat) : Int)
  have h1 : ((1 * bt3Fact m : Nat) : Int) = (bt3Fact m : Int) := by omega
  rw [h1, Int.mul_one]

/-- The factorial dominates the sixteenth power of sixteen: 16! * 16^k <= (16+k)!. -/
theorem bsp_fact_ge_pow16_aux (k : Nat) :
    bt3Fact 16 * 16 ^ k <= bt3Fact (16 + k) := by
  induction k with
  | zero =>
      show bt3Fact 16 * 1 <= bt3Fact 16
      exact Nat.le_of_eq (Nat.mul_one _)
  | succ k ih =>
      have hfac : bt3Fact (16 + (k + 1)) = (16 + (k + 1)) * bt3Fact (16 + k) :=
        bt3t_fact_succ (16 + k)
      rw [hfac, Nat.pow_succ]
      refine Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc (bt3Fact 16) (16 ^ k) 16).symm) ?_
      refine Nat.le_trans (Nat.mul_le_mul_left _ (show 16 <= 16 + (k + 1) by omega)) ?_
      refine Nat.le_trans (Nat.mul_le_mul_right _ ih) ?_
      exact Nat.le_of_eq (Nat.mul_comm (bt3Fact (16 + k)) (16 + (k + 1)))

/-- The same bound in the index form used by the ratio estimate: for m >= 16 the
factorial of m dominates 16! * 16^(m-16). -/
theorem bsp_fact_ge_pow16 (m : Nat) (hm : 16 <= m) :
    bt3Fact 16 * 16 ^ (m - 16) <= bt3Fact m := by
  have h := bsp_fact_ge_pow16_aux (m - 16)
  have hidx : 16 + (m - 16) = m := by omega
  rwa [hidx] at h


/-- A comparison of two ratios, reduced to a comparison of natural products. -/
theorem bsp_ratio_le (a b A B : Nat) (ha : 0 < A) (hb : 0 < B) (h : a * B <= b * A) :
    qLe (bt3Ratio ((a : Nat) : Int) A ha) (bt3Ratio ((b : Nat) : Int) B hb) := by
  show ((a : Nat) : Int) * ((B : Nat) : Int) <= ((b : Nat) : Int) * ((A : Nat) : Int)
  have e1 : ((a : Nat) : Int) * ((B : Nat) : Int) = ((a * B : Nat) : Int) := by omega
  have e2 : ((b : Nat) : Int) * ((A : Nat) : Int) = ((b * A : Nat) : Int) := by omega
  rw [e1, e2]
  exact Int.ofNat_le.mpr h

/-- The ratio bound at the level of explicit ratios: for m >= 16 the summand halves,
8^(m+1) / (m+1)! <= (8^m / m!) / 2. -/
theorem bsp_eterm_ratio_half (m : Nat) (hm : 15 <= m) :
    qLe (bt3Ratio ((8 ^ (m + 1) : Nat) : Int) (bt3Fact (m + 1)) (bt3Fact_pos (m + 1)))
      (bt3Ratio ((8 ^ m : Nat) : Int) (2 * bt3Fact m)
        (Nat.mul_pos (by decide) (bt3Fact_pos m))) := by
  refine bsp_ratio_le (8 ^ (m + 1)) (8 ^ m) (bt3Fact (m + 1)) (2 * bt3Fact m)
    (bt3Fact_pos (m + 1)) (Nat.mul_pos (by decide) (bt3Fact_pos m)) ?_
  show 8 ^ (m + 1) * (2 * bt3Fact m) <= 8 ^ m * bt3Fact (m + 1)
  rw [Nat.pow_succ, bt3t_fact_succ]
  refine Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc (8 ^ m) 8 (2 * bt3Fact m))) ?_
  refine Nat.mul_le_mul_left (8 ^ m) ?_
  have h16 : 8 * (2 * bt3Fact m) = 16 * bt3Fact m := by omega
  rw [h16]
  exact Nat.mul_le_mul_right (bt3Fact m) (by omega)

/-- The ratio bound in the form the tail estimate consumes: for m >= 16 the summands
of bsp_err decrease at least by a factor two at every step. -/
theorem bsp_eterm_ratio (m : Nat) (hm : 15 <= m) :
    qLe (bsp_eterm (m + 1)) (qMul qHalf (bsp_eterm m)) := by
  have hR : qEq (qMul qHalf (bsp_eterm m))
      (bt3Ratio ((8 ^ m : Nat) : Int) (2 * bt3Fact m)
        (Nat.mul_pos (by decide) (bt3Fact_pos m))) := by
    refine bt2_qEq_trans (bt2_qMul_congr_right (bsp_eterm_eq m)) ?_
    show qEq (qMul qHalf (bt3Ratio ((8 ^ m : Nat) : Int) (bt3Fact m) (bt3Fact_pos m)))
      (bt3Ratio ((8 ^ m : Nat) : Int) (2 * bt3Fact m)
        (Nat.mul_pos (by decide) (bt3Fact_pos m)))
    show 1 * ((8 ^ m : Nat) : Int) * ((2 * bt3Fact m : Nat) : Int)
      = ((8 ^ m : Nat) : Int) * ((2 * bt3Fact m : Nat) : Int)
    rw [Int.one_mul]
  exact bt2m_qLe_congr (bt2_qEq_symm (bsp_eterm_eq (m + 1))) (bt2_qEq_symm hR)
    (bsp_eterm_ratio_half m hm)


/-- Halving on the left of a product: (1/2)(C h) = C (h/2). -/
theorem bsp_half_mul (C h : RatV3) :
    qEq (qMul qHalf (qMul C h)) (qMul C (qMul h qHalf)) :=
  bt2_qEq_trans (bt2_qMul_comm qHalf (qMul C h)) (bt2_qMul_assoc C h qHalf)

/-- Twice a share, halved, is the share. -/
theorem bsp_two_mul_half (C : RatV3) : qEq (qMul (qAdd C C) qHalf) C :=
  bt2_qEq_trans (bsp_qMul_distrib_right C C qHalf)
    (bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib C qHalf qHalf))
      (bt2_qEq_trans (bt2_qMul_congr_right (a := C) bt2_qHalf_half) (bt2_qMul_one C)))

/-- A power of two above any given natural number. -/
theorem bsp_two_pow_gt (M : Nat) : ∃ N, 1 <= N ∧ M < 2 ^ N := by
  induction M with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ M ih =>
      obtain ⟨N, hN, hM⟩ := ih
      refine ⟨N + 1, by omega, ?_⟩
      have hp : (2 : Nat) ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
      rw [hp]
      omega


/-- The summands decay geometrically: 8^(16+i)/(16+i)! <= (8^16/16!) / 2^i. -/
theorem bsp_eterm_pow_bound (i : Nat) :
    qLe (bsp_eterm (16 + i))
      (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf i)) := by
  induction i with
  | zero =>
      exact bt2m_qLe_congr (bt2_qEq_refl (bsp_eterm 16))
        (bt2_qEq_symm (bt2_qMul_one _)) (bt2m_qLe_of_qEq (bsp_eterm_eq 16))
  | succ i ih =>
      have hr : qLe (bsp_eterm (16 + (i + 1))) (qMul qHalf (bsp_eterm (16 + i))) :=
        bsp_eterm_ratio (16 + i) (by omega)
      have hmono : qLe (qMul qHalf (bsp_eterm (16 + i)))
          (qMul qHalf (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
            (bsp_pow qHalf i))) :=
        bt2m_qLe_mul_left ih bt2n_half_nonneg
      exact bt2m_qLe_congr (bt2_qEq_refl _)
        (bsp_half_mul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
          (bsp_pow qHalf i))
        (bt2_qLe_trans hr hmono)


/-- Regrouping a halved product: (A h)(1/2) = (A/2) h. -/
theorem bsp_mul_mid (A h : RatV3) :
    qEq (qMul (qMul A h) qHalf) (qMul (qMul A qHalf) h) :=
  bt2_qEq_trans (bt2_qMul_assoc A h qHalf)
    (bt2_qEq_trans (bt2_qMul_congr_right (a := A) (bt2_qMul_comm h qHalf))
      (bt2_qEq_symm (bt2_qMul_assoc A qHalf h)))

/-- The geometric sum of the halved bound is at most twice its first term:
sum_{i<n} C / 2^i <= C + C. -/
theorem bsp_geom_le (C : RatV3) (hC : qLe qZero C) (n : Nat) :
    qLe (qSum (fun i => qMul C (bsp_pow qHalf i)) n) (qAdd C C) := by
  have hCC : qLe qZero (qAdd C C) := bt2n_qLe_add_nonneg C C hC hC
  have hpow : forall i, qLe qZero (bsp_pow qHalf i) :=
    fun i => bsp_pow_nonneg qHalf bt2n_half_nonneg i
  have key : forall n, qLe (qAdd (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
      (qMul (qAdd C C) (bsp_pow qHalf n))) (qAdd C C) := by
    intro n
    induction n with
    | zero =>
        show qLe (qAdd qZero (qMul (qAdd C C) qOne)) (qAdd C C)
        exact bt2m_qLe_of_qEq
          (bt2_qEq_trans (bt2_qAdd_congr_right (bt2_qMul_one (qAdd C C)))
            (bt2_qEq_symm (bt2n_zero_add (qAdd C C))))
    | succ n ih =>
        have hmid : qEq (qMul (qAdd C C) (bsp_pow qHalf (n + 1))) (qMul C (bsp_pow qHalf n)) :=
          bt2_qEq_trans
            (bt2_qEq_symm (bt2_qMul_assoc (qAdd C C) (bsp_pow qHalf n) qHalf))
            (bt2_qEq_trans (bsp_mul_mid (qAdd C C) (bsp_pow qHalf n))
              (bt2_qMul_congr_left (b := bsp_pow qHalf n) (bsp_two_mul_half C)))
        have hchain : qEq
            (qAdd (qAdd (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
              (qMul C (bsp_pow qHalf n))) (qMul (qAdd C C) (bsp_pow qHalf (n + 1))))
            (qAdd (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
              (qMul (qAdd C C) (bsp_pow qHalf n))) :=
          bt2_qEq_trans (bt2_qAdd_congr_right hmid)
            (bt2_qEq_trans
              (bt2_qAdd_assoc (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
                (qMul C (bsp_pow qHalf n)) (qMul C (bsp_pow qHalf n)))
              (bt2_qAdd_congr_right
                (bt2_qEq_symm (bsp_qMul_distrib_right C C (bsp_pow qHalf n)))))
        exact bt2m_qLe_congr (bt2_qEq_symm hchain) (bt2_qEq_refl _) ih
  have hle1 : qLe (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
      (qAdd (qSum (fun i => qMul C (bsp_pow qHalf i)) n)
        (qMul (qAdd C C) (bsp_pow qHalf n))) :=
    bt2m_qLe_self_add (bt2m_qLe_mul_nonneg hCC (hpow n))
  exact bt2_qLe_trans hle1 (key n)


/-- Products of explicit ratios multiply the numerators and the denominators. -/
theorem bsp_ratio_mul (a b A B : Nat) (ha : 0 < A) (hb : 0 < B) :
    qEq (qMul (bt3Ratio ((a : Nat) : Int) A ha) (bt3Ratio ((b : Nat) : Int) B hb))
      (bt3Ratio ((a * b : Nat) : Int) (A * B) (Nat.mul_pos ha hb)) := by
  show ((a : Nat) : Int) * ((b : Nat) : Int) * (((A * B : Nat)) : Int)
    = (((a * b : Nat)) : Int) * (((A * B : Nat)) : Int)
  have e1 : ((a : Nat) : Int) * ((b : Nat) : Int) = (((a * b : Nat)) : Int) := by omega
  rw [e1]

/-- Scaling an explicit ratio by a natural number scales its numerator. -/
theorem bsp_ratio_scale (n a A : Nat) (hA : 0 < A) :
    qEq (qMul (qOfInt ((n : Nat) : Int)) (bt3Ratio ((a : Nat) : Int) A hA))
      (bt3Ratio ((n * a : Nat) : Int) A hA) := by
  show ((n : Nat) : Int) * ((a : Nat) : Int) * ((A : Nat) : Int)
    = (((n * a : Nat)) : Int) * ((1 * A : Nat) : Int)
  have e1 : ((n : Nat) : Int) * ((a : Nat) : Int) = (((n * a : Nat)) : Int) := by omega
  have e2 : ((1 * A : Nat) : Int) = ((A : Nat) : Int) := by omega
  rw [e1, e2]

/-- The powers of one half are the explicit ratios 1 / 2^k. -/
theorem bsp_pow_half_eq (k : Nat) :
    qEq (bsp_pow qHalf k) (bt3Ratio (1 : Int) (2 ^ k) (Nat.pow_pos (by decide : 0 < 2))) := by
  induction k with
  | zero => exact bt2_qEq_refl qOne
  | succ k ih =>
      show qEq (qMul (bsp_pow qHalf k) qHalf)
        (bt3Ratio (1 : Int) (2 ^ k * 2)
          (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 2)))
      refine bt2_qEq_trans (bt2_qMul_congr_left (b := qHalf) ih) ?_
      show qEq (qMul (bt3Ratio (1 : Int) (2 ^ k) (Nat.pow_pos (by decide : 0 < 2)))
        (bt3Ratio (1 : Int) 2 (by decide)))
        (bt3Ratio (1 : Int) (2 ^ k * 2)
          (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 2)))
      show (1 : Int) * 1 * (((2 ^ k * 2 : Nat)) : Int)
        = (1 : Int) * (((2 ^ k * 2 : Nat)) : Int)
      rw [Int.mul_one]

/-- One summand of the tail, dominated by the halved geometric bound. -/
theorem bsp_eterm_step (L i : Nat) (hL : 16 <= L) :
    qLe (bsp_eterm (L + i))
      (qMul (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16))) (bsp_pow qHalf i)) := by
  have hidx : 16 + (L + i - 16) = L + i := by omega
  have hidx2 : L - 16 + i = L + i - 16 := by omega
  have hbase := bsp_eterm_pow_bound (L + i - 16)
  rw [hidx] at hbase
  rw [← hidx2] at hbase
  refine bt2m_qLe_congr (bt2_qEq_refl _) ?_ hbase
  exact bt2_qEq_trans
    (bt2_qMul_congr_right (a := bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
      (bsp_pow_add qHalf (L - 16) i))
    (bt2_qEq_symm (bt2_qMul_assoc (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
      (bsp_pow qHalf (L - 16)) (bsp_pow qHalf i)))

/-- (g) The truncation error is dominated by an explicit ratio: for L >= 16,
bsp_err L <= (2 * 8^16) / (16! * 2^(L-16)). -/
theorem bsp_err_le (L : Nat) (hL : 16 <= L) :
    qLe (bsp_err L)
      (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ (L - 16))
        (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))) := by
  have hD0 : qLe qZero
      (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16))) :=
    bt2m_qLe_mul_nonneg
      (bsp_qLe_zero_of_num (Int.natCast_nonneg (8 ^ 16)))
      (bsp_pow_nonneg qHalf bt2n_half_nonneg (L - 16))
  have hsum : qLe (bsp_err L)
      (qSum (fun i => qMul (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16))) (bsp_pow qHalf i)) (L - 1)) :=
    bt3a_qSum_le (fun i => bsp_eterm (L + i))
      (fun i => qMul (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16))) (bsp_pow qHalf i))
      (L - 1) (fun i _hi => bsp_eterm_step L i hL)
  have hgeom := bsp_geom_le
    (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
      (bsp_pow qHalf (L - 16))) hD0 (L - 1)
  have hD1 : qEq
      (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16)))
      (bt3Ratio ((8 ^ 16 * 1 : Nat) : Int) (bt3Fact 16 * 2 ^ (L - 16))
        (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))) :=
    bt2_qEq_trans
      (bt2_qMul_congr_right (a := bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow_half_eq (L - 16)))
      (bsp_ratio_mul (8 ^ 16) 1 (bt3Fact 16) (2 ^ (L - 16))
        (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))
  have hD2 : qEq
      (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16)))
      (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ (L - 16))
        (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))) := by
    refine bt2_qEq_trans hD1 ?_
    show qEq (bt3Ratio (((8 ^ 16 * 1 : Nat)) : Int) (bt3Fact 16 * 2 ^ (L - 16)) _)
      (bt3Ratio (((8 ^ 16 : Nat)) : Int) (bt3Fact 16 * 2 ^ (L - 16)) _)
    rw [Nat.mul_one]
  have hfinal : qLe
      (qAdd (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
        (bsp_pow qHalf (L - 16)))
        (qMul (bt3Ratio ((8 ^ 16 : Nat) : Int) (bt3Fact 16) (bt3Fact_pos 16))
          (bsp_pow qHalf (L - 16))))
      (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ (L - 16))
        (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))) :=
    bt2m_qLe_congr (bt2_qEq_refl _)
      (bsp_ratio_scale 2 (8 ^ 16) (bt3Fact 16 * 2 ^ (L - 16))
        (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2))))
      (bt2m_qLe_of_qEq (bt2_qEq_trans (bt2n_add_self _)
        (bt2_qMul_congr_right (a := qOfInt (2 : Int)) hD2)))
  exact bt2_qLe_trans hsum (bt2_qLe_trans hgeom hfinal)


/-- (g) The truncation error tends to zero: for every positive share eps there is a
degree L >= 17 whose error bound is below eps. -/
theorem bsp_err_vanishes (eps : RatV3) (hp : qLt qZero eps) :
    ∃ L, 17 <= L ∧ qLt (bsp_err L) eps := by
  obtain ⟨N, hN, hM⟩ := bsp_two_pow_gt ((2 * 8 ^ 16) * eps.den)
  have hidx : 16 + N - 16 = N := by omega
  have hb := bsp_err_le (16 + N) (by omega)
  rw [hidx] at hb
  have hpos : (0 : Int) < eps.num := by
    have h' : (0 : Int) * ((eps.den : Nat) : Int) < eps.num * ((1 : Nat) : Int) := hp
    omega
  have hf : (1 : Int) <= ((bt3Fact 16 : Nat) : Int) := by
    have h1 : (1 : Nat) <= bt3Fact 16 := by decide
    exact Int.ofNat_le.mpr h1
  have hlt : qLt (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ N)
      (Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2)))) eps := by
    show ((2 * 8 ^ 16 : Nat) : Int) * ((eps.den : Nat) : Int)
      < eps.num * ((bt3Fact 16 * 2 ^ N : Nat) : Int)
    have eL : ((2 * 8 ^ 16 : Nat) : Int) * ((eps.den : Nat) : Int)
        = (((2 * 8 ^ 16) * eps.den : Nat) : Int) := by omega
    have eR : ((bt3Fact 16 * 2 ^ N : Nat) : Int)
        = ((bt3Fact 16 : Nat) : Int) * ((2 ^ N : Nat) : Int) := by omega
    rw [eL, eR]
    have hM' : (((2 * 8 ^ 16) * eps.den : Nat) : Int) < ((2 ^ N : Nat) : Int) :=
      Int.ofNat_lt.mpr hM
    have hpow1 : (0 : Int) <= ((2 ^ N : Nat) : Int) := Int.natCast_nonneg (2 ^ N)
    have step1 : ((2 ^ N : Nat) : Int) <= ((bt3Fact 16 : Nat) : Int) * ((2 ^ N : Nat) : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hf hpow1
      rwa [Int.one_mul] at h
    have step2 : ((bt3Fact 16 : Nat) : Int) * ((2 ^ N : Nat) : Int)
        <= eps.num * (((bt3Fact 16 : Nat) : Int) * ((2 ^ N : Nat) : Int)) := by
      have hF0 : (0 : Int) <= ((bt3Fact 16 : Nat) : Int) := Int.le_trans (by omega) hf
      have hnum : (1 : Int) <= eps.num := by omega
      have h := Int.mul_le_mul_of_nonneg_right hnum
        (Int.mul_nonneg hF0 hpow1)
      rwa [Int.one_mul] at h
    exact Int.lt_of_lt_of_le hM' (Int.le_trans step1 step2)
  exact ⟨16 + N, by omega, bt2m_qLt_of_le_lt hb hlt⟩

end Qubiticks
