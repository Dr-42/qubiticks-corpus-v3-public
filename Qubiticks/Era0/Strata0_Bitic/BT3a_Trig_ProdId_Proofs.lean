import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Product_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3.2 brick (f): the truncated angle-addition
(Cauchy product) identity for the Gaussian-rational exponential.

SCOPE: this file is a SCRATCH development.  It imports the locked product module
`BT3a_Trig_Product_Proofs` and only ADDS declarations (prefix `bsp_` continues).  Nothing in
the library is modified.

WHAT IS PROVED HERE.  The previous route to (f) demanded a second binomial theorem replayed in
the Gaussian-rational PAIR ring.  It is not needed, because i^m factors out of the mixed terms:

    (ia)^j (ib)^l = i^(j+l) a^j b^l = i^m a^j b^l,            m := j + l,

and i^m acts on a scalar x as a pair with exactly one non-zero component, so both components of
i^m x are bounded by |x|.  The consequence is that the whole matching part of the product is the
SCALAR diagonal identity

    sum_{j+l=m} a^j b^l / (j! l!) = (a+b)^m / m!,

which is `bsp_bin_thm` (the library's binomial theorem) plus the factorial identity
`bsp_bin_fact`.  The truncation residue is bounded by 8^m / m! with 8 = 4 + 4 the sum of the
two magnitude bounds.

SECTIONS
  1. `bsp_imul`  - the pair action of i^m on a scalar, its two component lemmas and the
     component bound |component| <= |x|.
  2. share arithmetic reused below (packing, factorial and power bookkeeping, sign lemmas).
  3. the monomial `bsp_mono` and the four term-product identifications.
  ...
-/

namespace Qubiticks

/-! ---------------------------------------------------------------------------
1.  The pair action of i^m on a scalar.

    i^m is -1 to the (m/2) when m is even; when m is odd it is i times that.  Acting on the
    scalar x it produces a pair with one non-zero component, whose value is +-x.
--------------------------------------------------------------------------- -/

/-- The pair i^m * x: the action of the m-th power of i on the scalar x, as a pair. -/
def bsp_imul (m : Nat) (x : RatV3) : RatV3 × RatV3 :=
  if m % 2 = 0 then (qMul (bt3AltSign (m / 2)) x, qZero)
  else (qZero, qMul (bt3AltSign (m / 2)) x)

/-- i^(2r) * x lives in the first component. -/
theorem bsp_imul_even (r : Nat) (x : RatV3) :
    bsp_imul (2 * r) x = (qMul (bt3AltSign r) x, qZero) := by
  unfold bsp_imul
  rw [bsp_two_mul_mod, bsp_two_mul_div]
  split
  · rfl
  · rename_i h
    exact absurd rfl h

/-- i^(2r+1) * x lives in the second component. -/
theorem bsp_imul_odd (r : Nat) (x : RatV3) :
    bsp_imul (2 * r + 1) x = (qZero, qMul (bt3AltSign r) x) := by
  unfold bsp_imul
  rw [bsp_two_mul_add_one_mod, bsp_two_mul_add_one_div]
  split
  · rename_i h
    exact absurd h (by decide : ¬ (1 = 0))
  · rfl

/-- The first component of the even case: +-x. -/
theorem bsp_imul_even_fst (r : Nat) (x : RatV3) :
    (bsp_imul (2 * r) x).1 = qMul (bt3AltSign r) x := by
  rw [bsp_imul_even]

/-- The second component of the even case vanishes. -/
theorem bsp_imul_even_snd (r : Nat) (x : RatV3) : (bsp_imul (2 * r) x).2 = qZero := by
  rw [bsp_imul_even]

/-- The first component of the odd case vanishes. -/
theorem bsp_imul_odd_fst (r : Nat) (x : RatV3) : (bsp_imul (2 * r + 1) x).1 = qZero := by
  rw [bsp_imul_odd]

/-- The second component of the odd case: +-x. -/
theorem bsp_imul_odd_snd (r : Nat) (x : RatV3) :
    (bsp_imul (2 * r + 1) x).2 = qMul (bt3AltSign r) x := by
  rw [bsp_imul_odd]

/-! ---------------------------------------------------------------------------
2.  Share arithmetic reused below.
--------------------------------------------------------------------------- -/

set_option linter.unusedSimpArgs false in
/-- Six-factor repacking: (A B C)(D E F) = (A D)(B E)(C F). -/
theorem bsp_pack6 (A B C D E F : RatV3) :
    qEq (qMul (qMul (qMul A B) C) (qMul (qMul D E) F))
      (qMul (qMul A D) (qMul (qMul B E) (qMul C F))) := by
  simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
/-- Four-factor repacking: (A B)(C D) = (A C)(B D). -/
theorem bsp_pack4 (A B C D : RatV3) :
    qEq (qMul (qMul A B) (qMul C D)) (qMul (qMul A C) (qMul B D)) := by
  simp only [qEq, qMul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

set_option linter.unusedSimpArgs false in
/-- 1 / (j! l!) = bin(j+l,j) / (j+l)!, the factorial identity bsp_bin_fact read backwards. -/
theorem bsp_invfact_mul (j l : Nat) :
    qEq (qMul (bt3InvFact j) (bt3InvFact l))
      (qMul (bsp_qnat (bsp_bin (j + l) j)) (bt3InvFact (j + l))) := by
  have h : bsp_bin (j + l) j * bt3Fact j * bt3Fact l = bt3Fact (j + l) := bsp_bin_fact j l
  have h2 : ((bt3Fact (j + l) : Nat) : Int)
      = ((bsp_bin (j + l) j : Nat) : Int) * ((bt3Fact j : Nat) : Int)
        * ((bt3Fact l : Nat) : Int) := by
    rw [← h]
    simp only [Int.natCast_mul, Int.mul_assoc]
  simp only [qEq, qMul, bt3InvFact, bsp_qnat, qOfInt, Int.natCast_mul, Int.natCast_one,
    Int.mul_one, Int.one_mul]
  rw [h2]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The even powers of a share are the powers of its square. -/
theorem bsp_thetaSqPow_pow (j : Nat) (a : RatV3) :
    qEq (bt3ThetaSqPow j a) (bsp_pow (qMul a a) j) := by
  induction j with
  | zero => exact bt2_qEq_refl qOne
  | succ j ih =>
      show qEq (qMul (bt3ThetaSqPow j a) (qMul a a)) (qMul (bsp_pow (qMul a a) j) (qMul a a))
      exact bt2_qMul_congr_left ih

/-- x^(2j) = (x*x)^j. -/
theorem bsp_pow_two_mul (a : RatV3) (j : Nat) :
    qEq (bsp_pow a (2 * j)) (bsp_pow (qMul a a) j) := by
  induction j with
  | zero => exact bt2_qEq_refl qOne
  | succ j ih =>
      show qEq (qMul (qMul (bsp_pow a (2 * j)) a) a)
        (qMul (bsp_pow (qMul a a) j) (qMul a a))
      refine bt2_qEq_trans (bt2_qMul_assoc (bsp_pow a (2 * j)) a a) ?_
      exact bt2_qMul_congr_left ih

/-- The alternating sign is multiplicative. -/
theorem bsp_altSign_mul (j l : Nat) :
    qEq (qMul (bt3AltSign j) (bt3AltSign l)) (bt3AltSign (j + l)) := by
  induction l with
  | zero =>
      rw [Nat.add_zero]
      exact bt2_qMul_one (bt3AltSign j)
  | succ l ih =>
      show qEq (qMul (bt3AltSign j) (qNeg (bt3AltSign l))) (qNeg (bt3AltSign (j + l)))
      exact bt2_qEq_trans (bt2_qEq_symm (bt2_qNeg_mul (bt3AltSign j) (bt3AltSign l)))
        (bt2m_qNeg_congr ih)

/-- The alternating sign has absolute value one. -/
theorem bsp_altSign_abs (j : Nat) : qEq (qAbs (bt3AltSign j)) qOne := by
  induction j with
  | zero => exact bt2_qEq_refl qOne
  | succ j ih =>
      show qEq (qAbs (qNeg (bt3AltSign j))) qOne
      exact bt2_qEq_trans (bt3a_qAbs_neg (bt3AltSign j)) ih

/-- The absolute value of a power is the power of the absolute value. -/
theorem bsp_qAbs_pow (a : RatV3) (j : Nat) :
    qEq (qAbs (bsp_pow a j)) (bsp_pow (qAbs a) j) := by
  induction j with
  | zero => exact bt2_qEq_refl qOne
  | succ j ih =>
      show qEq (qAbs (qMul (bsp_pow a j) a)) (qMul (bsp_pow (qAbs a) j) (qAbs a))
      exact bt2_qEq_trans (bt3a_qAbs_mul (bsp_pow a j) a) (bt2_qMul_congr_left ih)

/-- The reciprocal factorial is its own absolute value. -/
theorem bsp_qAbs_invFact (j : Nat) : qEq (qAbs (bt3InvFact j)) (bt3InvFact j) :=
  bt2_qEq_refl (bt3InvFact j)

/-- The absolute value of a sign times a share is the absolute value of the share. -/
theorem bsp_abs_altSign_mul (r : Nat) (x : RatV3) :
    qEq (qAbs (qMul (bt3AltSign r) x)) (qAbs x) := by
  refine bt2_qEq_trans (bt3a_qAbs_mul (bt3AltSign r) x) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (a := qAbs (bt3AltSign r)) (a' := qOne)
    (b := qAbs x) (bsp_altSign_abs r)) ?_
  exact bt2m_v_one_mul (qAbs x)

/-- The first component of i^m x is bounded by |x|. -/
theorem bsp_imul_fst_le (m : Nat) (x : RatV3) : qLe (qAbs (bsp_imul m x).1) (qAbs x) := by
  unfold bsp_imul
  split
  · rename_i h
    exact bt2m_qLe_of_qEq (bsp_abs_altSign_mul (m / 2) x)
  · rename_i h
    exact bt2_qLe_trans (bt2m_qLe_of_qEq bt3a_qAbs_zero) (bt3a_qLe_qZero_qAbs x)

/-- The second component of i^m x is bounded by |x|. -/
theorem bsp_imul_snd_le (m : Nat) (x : RatV3) : qLe (qAbs (bsp_imul m x).2) (qAbs x) := by
  unfold bsp_imul
  split
  · rename_i h
    exact bt2_qLe_trans (bt2m_qLe_of_qEq bt3a_qAbs_zero) (bt3a_qLe_qZero_qAbs x)
  · rename_i h
    exact bt2m_qLe_of_qEq (bsp_abs_altSign_mul (m / 2) x)




/-! ---------------------------------------------------------------------------
3.  The monomial of total degree j + l and the four term-product identifications.

    The product of two terms of the Gaussian-rational exponential is i^(j+l) times the
    SCALAR monomial a^j b^l / (j! l!).  bsp_mono is that monomial, and the lemmas below
    are the only place where the pair structure of i^m is used: the sign is
    bt3AltSign (j + l), i.e. exactly the pair action of i^(j+l) on a scalar.
--------------------------------------------------------------------------- -/

/-- The scalar monomial x^j y^l / (j! l!) of total degree j + l. -/
def bsp_mono (x y : RatV3) (j l : Nat) : RatV3 :=
  qMul (qMul (bsp_pow x j) (bsp_pow y l)) (qMul (bt3InvFact j) (bt3InvFact l))

/-- The cosine term as a signed power over a factorial. -/
theorem bsp_cosTerm_pow (j : Nat) (a : RatV3) :
    qEq (bt3CosTerm j a)
      (qMul (qMul (bt3AltSign j) (bsp_pow a (2 * j))) (bt3InvFact (2 * j))) := by
  have hp : qEq (bt3ThetaSqPow j a) (bsp_pow a (2 * j)) :=
    bt2_qEq_trans (bsp_thetaSqPow_pow j a) (bt2_qEq_symm (bsp_pow_two_mul a j))
  show qEq (qMul (qMul (bt3AltSign j) (bt3ThetaSqPow j a)) (bt3InvFact (2 * j)))
    (qMul (qMul (bt3AltSign j) (bsp_pow a (2 * j))) (bt3InvFact (2 * j)))
  exact bt2_qMul_congr_left (b := bt3InvFact (2 * j))
    (bt2_qMul_congr_right (a := bt3AltSign j) hp)

/-- The sine term as a signed odd power over a factorial. -/
theorem bsp_sinTerm_pow (j : Nat) (a : RatV3) :
    qEq (bt3SinTerm j a)
      (qMul (qMul (bt3AltSign j) (bsp_pow a (2 * j + 1))) (bt3InvFact (2 * j + 1))) := by
  have hp : qEq (bt3ThetaSqPow j a) (bsp_pow a (2 * j)) :=
    bt2_qEq_trans (bsp_thetaSqPow_pow j a) (bt2_qEq_symm (bsp_pow_two_mul a j))
  unfold bt3SinTerm
  refine bt2_qMul_congr_left (b := bt3InvFact (2 * j + 1))
    (bt2_qMul_congr_right (a := bt3AltSign j) ?_)
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_comm (bt3ThetaSqPow j a) a)) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := a) hp) ?_
  rw [bsp_pow_succ a (2 * j)]

/-- Six-factor packing with the two signs collected. -/
theorem bsp_term_pack (s p i s' q i' : RatV3) :
    qEq (qMul (qMul (qMul s p) i) (qMul (qMul s' q) i'))
      (qMul (qMul s s') (qMul (qMul p q) (qMul i i'))) :=
  bsp_pack6 s p i s' q i'

/-- The generic term product: the two i-powers collect into i^(j+l). -/
theorem bsp_term_prod_gen (j l : Nat) (p q i i' : RatV3) :
    qEq (qMul (qMul (qMul (bt3AltSign j) p) i) (qMul (qMul (bt3AltSign l) q) i'))
      (qMul (bt3AltSign (j + l)) (qMul (qMul p q) (qMul i i'))) := by
  refine bt2_qEq_trans (bsp_term_pack (bt3AltSign j) p i (bt3AltSign l) q i') ?_
  exact bt2_qMul_congr_left (b := qMul (qMul p q) (qMul i i')) (bsp_altSign_mul j l)

/-- cos_j(a) * cos_l(b) = i^(j+l) a^(2j) b^(2l) / ((2j)! (2l)!). -/
theorem bsp_cosTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qMul (bt3CosTerm j a) (bt3CosTerm l b))
      (qMul (bt3AltSign (j + l)) (bsp_mono a b (2 * j) (2 * l))) := by
  refine bt2_qEq_trans ?_
    (bsp_term_prod_gen j l (bsp_pow a (2 * j)) (bsp_pow b (2 * l))
      (bt3InvFact (2 * j)) (bt3InvFact (2 * l)))
  exact bt2_qEq_trans (bt2_qMul_congr_right (a := bt3CosTerm j a) (bsp_cosTerm_pow l b))
    (bt2_qMul_congr_left (b := qMul (qMul (bt3AltSign l) (bsp_pow b (2 * l)))
      (bt3InvFact (2 * l))) (bsp_cosTerm_pow j a))

/-- sin_j(a) * sin_l(b) = i^(j+l) a^(2j+1) b^(2l+1) / ((2j+1)! (2l+1)!). -/
theorem bsp_sinTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qMul (bt3SinTerm j a) (bt3SinTerm l b))
      (qMul (bt3AltSign (j + l)) (bsp_mono a b (2 * j + 1) (2 * l + 1))) := by
  refine bt2_qEq_trans ?_
    (bsp_term_prod_gen j l (bsp_pow a (2 * j + 1)) (bsp_pow b (2 * l + 1))
      (bt3InvFact (2 * j + 1)) (bt3InvFact (2 * l + 1)))
  exact bt2_qEq_trans (bt2_qMul_congr_right (a := bt3SinTerm j a) (bsp_sinTerm_pow l b))
    (bt2_qMul_congr_left (b := qMul (qMul (bt3AltSign l) (bsp_pow b (2 * l + 1)))
      (bt3InvFact (2 * l + 1))) (bsp_sinTerm_pow j a))

/-- cos_j(a) * sin_l(b) = i^(j+l) a^(2j) b^(2l+1) / ((2j)! (2l+1)!). -/
theorem bsp_csTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qMul (bt3CosTerm j a) (bt3SinTerm l b))
      (qMul (bt3AltSign (j + l)) (bsp_mono a b (2 * j) (2 * l + 1))) := by
  refine bt2_qEq_trans ?_
    (bsp_term_prod_gen j l (bsp_pow a (2 * j)) (bsp_pow b (2 * l + 1))
      (bt3InvFact (2 * j)) (bt3InvFact (2 * l + 1)))
  exact bt2_qEq_trans (bt2_qMul_congr_right (a := bt3CosTerm j a) (bsp_sinTerm_pow l b))
    (bt2_qMul_congr_left (b := qMul (qMul (bt3AltSign l) (bsp_pow b (2 * l + 1)))
      (bt3InvFact (2 * l + 1))) (bsp_cosTerm_pow j a))

/-- sin_j(a) * cos_l(b) = i^(j+l) a^(2j+1) b^(2l) / ((2j+1)! (2l)!). -/
theorem bsp_scTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qMul (bt3SinTerm j a) (bt3CosTerm l b))
      (qMul (bt3AltSign (j + l)) (bsp_mono a b (2 * j + 1) (2 * l))) := by
  refine bt2_qEq_trans ?_
    (bsp_term_prod_gen j l (bsp_pow a (2 * j + 1)) (bsp_pow b (2 * l))
      (bt3InvFact (2 * j + 1)) (bt3InvFact (2 * l)))
  exact bt2_qEq_trans (bt2_qMul_congr_right (a := bt3SinTerm j a) (bsp_cosTerm_pow l b))
    (bt2_qMul_congr_left (b := qMul (qMul (bt3AltSign l) (bsp_pow b (2 * l)))
      (bt3InvFact (2 * l))) (bsp_sinTerm_pow j a))

/-! absolute values: only the magnitudes survive -/

/-- The absolute value respects share equality. -/
theorem bsp_qAbs_congr {a b : RatV3} (h : qEq a b) : qEq (qAbs a) (qAbs b) := by
  show ((a.num.natAbs : Nat) : Int) * (b.den : Int) = ((b.num.natAbs : Nat) : Int) * (a.den : Int)
  have h2 : a.num.natAbs * b.den = b.num.natAbs * a.den := by
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact h1
  rw [← Int.natCast_mul, ← Int.natCast_mul, h2]

/-- The absolute value of a product of four shares. -/
theorem bsp_qAbs_mul4 (A B C D : RatV3) :
    qEq (qAbs (qMul (qMul A B) (qMul C D)))
      (qMul (qMul (qAbs A) (qAbs B)) (qMul (qAbs C) (qAbs D))) := by
  refine bt2_qEq_trans (bt3a_qAbs_mul (qMul A B) (qMul C D)) ?_
  exact bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (qMul C D)) (bt3a_qAbs_mul A B))
    (bt2_qMul_congr_right (a := qMul (qAbs A) (qAbs B)) (bt3a_qAbs_mul C D))

/-- The absolute value of a monomial is the monomial of the absolute values. -/
theorem bsp_qAbs_mono (j l : Nat) (a b : RatV3) :
    qEq (qAbs (bsp_mono a b j l)) (bsp_mono (qAbs a) (qAbs b) j l) := by
  have hA : qEq (qMul (qAbs (bsp_pow a j)) (qAbs (bsp_pow b l)))
      (qMul (bsp_pow (qAbs a) j) (bsp_pow (qAbs b) l)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bsp_pow b l)) (bsp_qAbs_pow a j))
      (bt2_qMul_congr_right (a := bsp_pow (qAbs a) j) (bsp_qAbs_pow b l))
  have hB : qEq (qMul (qAbs (bt3InvFact j)) (qAbs (bt3InvFact l)))
      (qMul (bt3InvFact j) (bt3InvFact l)) :=
    bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact l)) (bsp_qAbs_invFact j))
      (bt2_qMul_congr_right (a := bt3InvFact j) (bsp_qAbs_invFact l))
  have hAB : qEq (qMul (qMul (qAbs (bsp_pow a j)) (qAbs (bsp_pow b l)))
      (qMul (qAbs (bt3InvFact j)) (qAbs (bt3InvFact l))))
      (qMul (qMul (bsp_pow (qAbs a) j) (bsp_pow (qAbs b) l))
        (qMul (bt3InvFact j) (bt3InvFact l))) :=
    bt2_qEq_trans (bt2_qMul_congr_left (b := qMul (qAbs (bt3InvFact j)) (qAbs (bt3InvFact l))) hA)
      (bt2_qMul_congr_right (a := qMul (bsp_pow (qAbs a) j) (bsp_pow (qAbs b) l)) hB)
  exact bt2_qEq_trans (bsp_qAbs_mul4 (bsp_pow a j) (bsp_pow b l) (bt3InvFact j)
    (bt3InvFact l)) hAB

/-- The absolute value of a cosine term: only the magnitude is kept. -/
theorem bsp_qAbs_cosTerm (j : Nat) (a : RatV3) :
    qEq (qAbs (bt3CosTerm j a)) (qMul (bsp_pow (qAbs a) (2 * j)) (bt3InvFact (2 * j))) := by
  refine bt2_qEq_trans (bsp_qAbs_congr (bsp_cosTerm_pow j a)) ?_
  refine bt2_qEq_trans (bt3a_qAbs_mul (qMul (bt3AltSign j) (bsp_pow a (2 * j)))
    (bt3InvFact (2 * j))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j)))
    (bt3a_qAbs_mul (bt3AltSign j) (bsp_pow a (2 * j)))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j)))
    (bt2_qMul_congr_left (b := qAbs (bsp_pow a (2 * j))) (bsp_altSign_abs j))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j)))
    (bt2m_v_one_mul (qAbs (bsp_pow a (2 * j))))) ?_
  exact bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j)))
    (bsp_qAbs_pow a (2 * j))) (bt2_qMul_congr_right (a := bsp_pow (qAbs a) (2 * j))
      (bsp_qAbs_invFact (2 * j)))

/-- The absolute value of a sine term: only the magnitude is kept. -/
theorem bsp_qAbs_sinTerm (j : Nat) (a : RatV3) :
    qEq (qAbs (bt3SinTerm j a)) (qMul (bsp_pow (qAbs a) (2 * j + 1)) (bt3InvFact (2 * j + 1))) := by
  refine bt2_qEq_trans (bsp_qAbs_congr (bsp_sinTerm_pow j a)) ?_
  refine bt2_qEq_trans (bt3a_qAbs_mul (qMul (bt3AltSign j) (bsp_pow a (2 * j + 1)))
    (bt3InvFact (2 * j + 1))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j + 1)))
    (bt3a_qAbs_mul (bt3AltSign j) (bsp_pow a (2 * j + 1)))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j + 1)))
    (bt2_qMul_congr_left (b := qAbs (bsp_pow a (2 * j + 1))) (bsp_altSign_abs j))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j + 1)))
    (bt2m_v_one_mul (qAbs (bsp_pow a (2 * j + 1))))) ?_
  exact bt2_qEq_trans (bt2_qMul_congr_left (b := qAbs (bt3InvFact (2 * j + 1)))
    (bsp_qAbs_pow a (2 * j + 1))) (bt2_qMul_congr_right (a := bsp_pow (qAbs a) (2 * j + 1))
      (bsp_qAbs_invFact (2 * j + 1)))

/-- The magnitude of a product of two cosine terms is the monomial of the magnitudes. -/
theorem bsp_qAbs_cosTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qAbs (qMul (bt3CosTerm j a) (bt3CosTerm l b)))
      (bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l)) :=
  bt2_qEq_trans (bsp_qAbs_congr (bsp_cosTerm_prod j l a b))
    (bt2_qEq_trans (bsp_abs_altSign_mul (j + l) (bsp_mono a b (2 * j) (2 * l)))
      (bsp_qAbs_mono (2 * j) (2 * l) a b))

/-- The magnitude of a product of two sine terms. -/
theorem bsp_qAbs_sinTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qAbs (qMul (bt3SinTerm j a) (bt3SinTerm l b)))
      (bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l + 1)) :=
  bt2_qEq_trans (bsp_qAbs_congr (bsp_sinTerm_prod j l a b))
    (bt2_qEq_trans (bsp_abs_altSign_mul (j + l) (bsp_mono a b (2 * j + 1) (2 * l + 1)))
      (bsp_qAbs_mono (2 * j + 1) (2 * l + 1) a b))

/-- The magnitude of a product cos * sin. -/
theorem bsp_qAbs_csTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qAbs (qMul (bt3CosTerm j a) (bt3SinTerm l b)))
      (bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l + 1)) :=
  bt2_qEq_trans (bsp_qAbs_congr (bsp_csTerm_prod j l a b))
    (bt2_qEq_trans (bsp_abs_altSign_mul (j + l) (bsp_mono a b (2 * j) (2 * l + 1)))
      (bsp_qAbs_mono (2 * j) (2 * l + 1) a b))

/-- The magnitude of a product sin * cos. -/
theorem bsp_qAbs_scTerm_prod (j l : Nat) (a b : RatV3) :
    qEq (qAbs (qMul (bt3SinTerm j a) (bt3CosTerm l b)))
      (bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l)) :=
  bt2_qEq_trans (bsp_qAbs_congr (bsp_scTerm_prod j l a b))
    (bt2_qEq_trans (bsp_abs_altSign_mul (j + l) (bsp_mono a b (2 * j + 1) (2 * l)))
      (bsp_qAbs_mono (2 * j + 1) (2 * l) a b))



/-! ---------------------------------------------------------------------------
4.  Sum machinery: the product of two finite sums, the parity splits, prefix and
    block domination, and the rectangle / triangle / corner decomposition of a
    truncated convolution.
--------------------------------------------------------------------------- -/

/-- (a + b) + c = (a + c) + b. -/
theorem bsp_qAdd_swap13 (a b c : RatV3) : qEq (qAdd (qAdd a b) c) (qAdd (qAdd a c) b) :=
  bt2_qEq_trans (bt2_qAdd_assoc a b c)
    (bt2_qEq_trans (bt2_qAdd_congr_right (a := a) (bt2_qAdd_comm b c))
      (bt2_qEq_symm (bt2_qAdd_assoc a c b)))

/-- The product of two finite sums of the same length is the double sum of the products. -/
theorem bsp_qSum_mul_sum (f g : Nat -> RatV3) (n : Nat) :
    qEq (qMul (qSum f n) (qSum g n))
      (qSum (fun j => qSum (fun l => qMul (f j) (g l)) n) n) := by
  refine bt2_qEq_trans (bsp_qSum_mul_right f n (qSum g n)) ?_
  exact bsp_qSum_congr (n := n) (f := fun j => qMul (f j) (qSum g n))
    (g := fun j => qSum (fun l => qMul (f j) (g l)) n)
    (fun j _ => bt2_qEq_symm (bt3a_qSum_mul_left (f j) g n))

/-- Splitting the even-indexed summands from the odd ones. -/
theorem bsp_qSum_even (G : Nat -> RatV3) (n : Nat) :
    qEq (qSum G (2 * n))
      (qAdd (qSum (fun i => G (2 * i)) n) (qSum (fun i => G (2 * i + 1)) n)) := by
  induction n with
  | zero => exact bt2_qEq_symm (bt2_qAdd_zero qZero)
  | succ n ih =>
      have h1 : qEq (qSum G (2 * n + 1 + 1))
          (qAdd (qAdd (qSum G (2 * n)) (G (2 * n))) (G (2 * n + 1))) :=
        bsp_qSum_two G (2 * n)
      have h2 : qEq (qAdd (qAdd (qSum G (2 * n)) (G (2 * n))) (G (2 * n + 1)))
          (qAdd (qAdd (qAdd (qSum (fun i => G (2 * i)) n)
            (qSum (fun i => G (2 * i + 1)) n)) (G (2 * n))) (G (2 * n + 1))) :=
        bt2_qAdd_congr_left (b := G (2 * n + 1))
          (bt2_qAdd_congr_left (b := G (2 * n)) ih)
      exact bt2_qEq_trans h1 (bt2_qEq_trans h2
        (bt2_qEq_trans
          (bt2_qAdd_assoc (qAdd (qSum (fun i => G (2 * i)) n)
            (qSum (fun i => G (2 * i + 1)) n)) (G (2 * n)) (G (2 * n + 1)))
          (bt2_qEq_trans
            (bt2m_qAdd_swap4 (qSum (fun i => G (2 * i)) n)
              (qSum (fun i => G (2 * i + 1)) n) (G (2 * n)) (G (2 * n + 1)))
            (bt2_qEq_symm (bt2_qAdd_assoc (qSum (fun i => G (2 * i)) n) (G (2 * n))
              (qAdd (qSum (fun i => G (2 * i + 1)) n) (G (2 * n + 1))))))))

/-- Splitting the even-indexed summands from the odd ones, odd length. -/
theorem bsp_qSum_odd (G : Nat -> RatV3) (n : Nat) :
    qEq (qSum G (2 * n + 1))
      (qAdd (qSum (fun i => G (2 * i)) (n + 1)) (qSum (fun i => G (2 * i + 1)) n)) := by
  induction n with
  | zero =>
      show qEq (qAdd (qSum G 0) (G 0))
        (qAdd (qAdd (qSum (fun i => G (2 * i)) 0) (G (2 * 0)))
          (qSum (fun i => G (2 * i + 1)) 0))
      exact bt2_qEq_symm (bt2_qAdd_zero (qAdd qZero (G 0)))
  | succ n ih =>
      have h1 : qEq (qSum G (2 * n + 1 + 1 + 1))
          (qAdd (qAdd (qSum G (2 * n + 1)) (G (2 * n + 1))) (G (2 * n + 2))) :=
        bsp_qSum_two G (2 * n + 1)
      have h2 : qEq (qAdd (qAdd (qSum G (2 * n + 1)) (G (2 * n + 1))) (G (2 * n + 2)))
          (qAdd (qAdd (qAdd (qSum (fun i => G (2 * i)) (n + 1))
            (qSum (fun i => G (2 * i + 1)) n)) (G (2 * n + 1))) (G (2 * n + 2))) :=
        bt2_qAdd_congr_left (b := G (2 * n + 2))
          (bt2_qAdd_congr_left (b := G (2 * n + 1)) ih)
      exact bt2_qEq_trans h1 (bt2_qEq_trans h2
        (bt2_qEq_trans
          (bt2_qAdd_assoc (qAdd (qSum (fun i => G (2 * i)) (n + 1))
            (qSum (fun i => G (2 * i + 1)) n)) (G (2 * n + 1)) (G (2 * n + 2)))
          (bt2_qEq_trans
            (bt2_qAdd_congr_right (a := qAdd (qSum (fun i => G (2 * i)) (n + 1))
              (qSum (fun i => G (2 * i + 1)) n))
              (bt2n_qAdd_comm (G (2 * n + 1)) (G (2 * n + 2))))
            (bt2_qEq_trans
              (bt2m_qAdd_swap4 (qSum (fun i => G (2 * i)) (n + 1))
                (qSum (fun i => G (2 * i + 1)) n) (G (2 * n + 2)) (G (2 * n + 1)))
              (bt2_qEq_symm (bt2_qAdd_assoc (qSum (fun i => G (2 * i)) (n + 1)) (G (2 * n + 2))
                (qAdd (qSum (fun i => G (2 * i + 1)) n) (G (2 * n + 1)))))))))

/-- A prefix of a non-negative sum is dominated by the whole sum. -/
theorem bsp_qSum_prefix_le (f : Nat -> RatV3) (hf : forall k, qLe qZero (f k))
    (n m : Nat) (h : n <= m) : qLe (qSum f n) (qSum f m) := by
  have hidx : n + (m - n) = m := by omega
  have hsplit : qEq (qSum f (n + (m - n)))
      (qAdd (qSum f n) (qSum (fun i => f (n + i)) (m - n))) := bsp_qSum_split f n (m - n)
  rw [hidx] at hsplit
  refine bt2_qLe_trans (bt2m_qLe_self_add (a := qSum f n)
    (d := qSum (fun i => f (n + i)) (m - n))
    (bsp_qSum_nonneg (fun i => f (n + i)) (m - n) (fun i => hf (n + i)))) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hsplit)

/-- A shifted block of a non-negative sum is dominated by the whole sum. -/
theorem bsp_qSum_block_le (f : Nat -> RatV3) (hf : forall k, qLe qZero (f k))
    (t r N : Nat) (h : t + r <= N) : qLe (qSum (fun k => f (t + k)) r) (qSum f N) := by
  have hidx : t + (N - t) = N := by omega
  have hsplit : qEq (qSum f (t + (N - t)))
      (qAdd (qSum f t) (qSum (fun k => f (t + k)) (N - t))) := bsp_qSum_split f t (N - t)
  rw [hidx] at hsplit
  have hpfx : qLe (qSum (fun k => f (t + k)) r) (qSum (fun k => f (t + k)) (N - t)) :=
    bsp_qSum_prefix_le (fun k => f (t + k)) (fun k => hf (t + k)) r (N - t) (by omega)
  refine bt2_qLe_trans hpfx ?_
  refine bt2_qLe_trans (bt2n_qLe_add_nonneg_left (qSum f t)
    (qSum (fun k => f (t + k)) (N - t)) (bsp_qSum_nonneg f t hf)) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hsplit)

/-- The even part of a non-negative sum is dominated by the whole sum. -/
theorem bsp_qSum_even_le (G : Nat -> RatV3) (hG : forall k, qLe qZero (G k)) (n : Nat) :
    qLe (qSum (fun i => G (2 * i)) n) (qSum G (2 * n)) :=
  bt2_qLe_trans (bt2m_qLe_self_add (a := qSum (fun i => G (2 * i)) n)
    (d := qSum (fun i => G (2 * i + 1)) n)
    (bsp_qSum_nonneg (fun i => G (2 * i + 1)) n (fun i => hG (2 * i + 1))))
    (bt2m_qLe_of_qEq (bt2_qEq_symm (bsp_qSum_even G n)))

/-- The odd part of a non-negative sum is dominated by the whole sum. -/
theorem bsp_qSum_odd_le (G : Nat -> RatV3) (hG : forall k, qLe qZero (G k)) (n : Nat) :
    qLe (qSum (fun i => G (2 * i + 1)) n) (qSum G (2 * n + 1)) :=
  bt2_qLe_trans (bt2n_qLe_add_nonneg_left (qSum (fun i => G (2 * i)) (n + 1))
    (qSum (fun i => G (2 * i + 1)) n)
    (bsp_qSum_nonneg (fun i => G (2 * i)) (n + 1) (fun i => hG (2 * i))))
    (bt2m_qLe_of_qEq (bt2_qEq_symm (bsp_qSum_odd G n)))

/-- The corner of the rectangle: the excess of row j over the triangle, j + l >= n. -/
def bsp_corner (F : Nat -> Nat -> RatV3) (n : Nat) : RatV3 :=
  qSum (fun j => qSum (fun i => F j (n - j + i)) j) n

/-- The rectangle of side n is the triangle j + l < n together with the corner. -/
theorem bsp_rect_split (F : Nat -> Nat -> RatV3) (n : Nat) :
    qEq (qSum (fun j => qSum (fun l => F j l) n) n)
      (qAdd (qSum (fun j => qSum (fun l => F j l) (n - j)) n) (bsp_corner F n)) := by
  have hpt : qEq (qSum (fun j => qSum (fun l => F j l) n) n)
      (qSum (fun j => qAdd (qSum (fun l => F j l) (n - j))
        (qSum (fun i => F j (n - j + i)) j)) n) :=
    bsp_qSum_congr (n := n) (f := fun j => qSum (fun l => F j l) n)
      (g := fun j => qAdd (qSum (fun l => F j l) (n - j))
        (qSum (fun i => F j (n - j + i)) j))
      (fun j hj => by
        have hsp := bsp_qSum_split (fun l => F j l) (n - j) j
        have hidx : n - j + j = n := by omega
        rw [hidx] at hsp
        exact hsp)
  exact bt2_qEq_trans hpt
    (bt3a_qSum_add (fun j => qSum (fun l => F j l) (n - j))
      (fun j => qSum (fun i => F j (n - j + i)) j) n)

/-- Transposing the triangular sum: collecting by the first index. -/
theorem bsp_tri_swap (H : Nat -> Nat -> RatV3) (n : Nat) :
    qEq (qSum (fun j => qSum (fun i => H j i) j) n)
      (qSum (fun i => qSum (fun k => H (i + 1 + k) i) (n - 1 - i)) (n - 1)) := by
  cases n with
  | zero => exact bt2_qEq_refl qZero
  | succ m =>
      have hL : qEq (qSum (fun j => qSum (fun i => H j i) j) (m + 1))
          (qSum (fun k => qSum (fun i => H (k + 1) i) (k + 1)) m) := by
        refine bt2_qEq_trans (bsp_qSum_cons (fun j => qSum (fun i => H j i) j) m) ?_
        exact bt2_qEq_symm (bt2n_zero_add (qSum (fun k => qSum (fun i => H (k + 1) i) (k + 1)) m))
      have hpt : qEq (qSum (fun k => qSum (fun i => H (i + 1 + (k - i)) i) (k + 1)) m)
          (qSum (fun k => qSum (fun i => H (k + 1) i) (k + 1)) m) :=
        bsp_qSum_congr (n := m)
          (f := fun k => qSum (fun i => H (i + 1 + (k - i)) i) (k + 1))
          (g := fun k => qSum (fun i => H (k + 1) i) (k + 1))
          (fun k _ => bsp_qSum_congr (n := k + 1)
            (f := fun i => H (i + 1 + (k - i)) i) (g := fun i => H (k + 1) i)
            (fun i hi => by
              have hik : i + 1 + (k - i) = k + 1 := by omega
              rw [hik]))
      have hR : qEq (qSum (fun k => qSum (fun i => H (i + 1 + (k - i)) i) (k + 1)) m)
          (qSum (fun i => qSum (fun k => H (i + 1 + k) i) (m - i)) m) :=
        bt2_qEq_symm (bsp_prod_reindex (fun i k => H (i + 1 + k) i) m)
      refine bt2_qEq_trans hL ?_
      exact bt2_qEq_trans (bt2_qEq_symm hpt) hR

/-- The corner collected by the total degree: all its terms of degree n + i together. -/
theorem bsp_corner_swap (F : Nat -> Nat -> RatV3) (n : Nat) :
    qEq (bsp_corner F n)
      (qSum (fun i => qSum (fun k => F (i + 1 + k) (n - 1 - k)) (n - 1 - i)) (n - 1)) := by
  refine bt2_qEq_trans (bsp_tri_swap (fun j i => F j (n - j + i)) n) ?_
  exact bsp_qSum_congr (n := n - 1)
    (f := fun i => qSum (fun k => F (i + 1 + k) (n - (i + 1 + k) + i)) (n - 1 - i))
    (g := fun i => qSum (fun k => F (i + 1 + k) (n - 1 - k)) (n - 1 - i))
    (fun i hi => bsp_qSum_congr (n := n - 1 - i)
      (f := fun k => F (i + 1 + k) (n - (i + 1 + k) + i))
      (g := fun k => F (i + 1 + k) (n - 1 - k))
      (fun k hk => by
        have hidx : n - (i + 1 + k) + i = n - 1 - k := by omega
        rw [hidx]))



/-! ---------------------------------------------------------------------------
5.  The scalar diagonal identity: sum_{j+l=m} a^j b^l /(j! l!) = (a+b)^m / m!,
    its parity split, and the resulting coefficient identities for the two
    components of the product.
--------------------------------------------------------------------------- -/

/-- Index arithmetic: 2r - 2i = 2(r-i). -/
theorem bsp_sub_two (r i : Nat) : 2 * r - 2 * i = 2 * (r - i) := by omega

/-- Index arithmetic: 2r + 1 - 2i = 2(r-i) + 1 for i <= r. -/
theorem bsp_sub_two_odd (r i : Nat) (h : i <= r) : 2 * r + 1 - 2 * i = 2 * (r - i) + 1 := by omega

/-- Index arithmetic: 2r + 1 - (2i+1) = 2(r-i). -/
theorem bsp_sub_two_odd' (r i : Nat) : 2 * r + 1 - (2 * i + 1) = 2 * (r - i) := by omega

/-- Index arithmetic: 2r - 2i - 1 = 2(r-1-i) + 1 for i < r. -/
theorem bsp_sub_two_one (r i : Nat) (h : i < r) : 2 * r - 2 * i - 1 = 2 * (r - 1 - i) + 1 := by omega

/-- Index arithmetic: j + (m - j) = m for j <= m. -/
theorem bsp_add_sub_m (m j : Nat) (h : j <= m) : j + (m - j) = m := by omega

/-- Monomials depend on their indices only up to equality of the indices. -/
theorem bsp_mono_congr (x y : RatV3) {j l j' l' : Nat} (hj : j' = j) (hl : l' = l) :
    qEq (bsp_mono x y j' l') (bsp_mono x y j l) := by
  rw [hj, hl]

/-- The alternating sign depends on its index only up to equality. -/
theorem bsp_altSign_congr {j j' : Nat} (h : j' = j) : qEq (bt3AltSign j') (bt3AltSign j) := by
  rw [h]

set_option linter.unusedSimpArgs false in
/-- The binomial summand times 1/m! is the monomial of total degree m. -/
theorem bsp_mono_bin (x y : RatV3) (j l : Nat) :
    qEq (qMul (qMul (qMul (bsp_qnat (bsp_bin (j + l) j)) (bsp_pow x j)) (bsp_pow y l))
        (bt3InvFact (j + l)))
      (bsp_mono x y j l) := by
  have h : bsp_bin (j + l) j * bt3Fact j * bt3Fact l = bt3Fact (j + l) := bsp_bin_fact j l
  have h2 : ((bt3Fact (j + l) : Nat) : Int)
      = ((bsp_bin (j + l) j : Nat) : Int) * ((bt3Fact j : Nat) : Int)
        * ((bt3Fact l : Nat) : Int) := by
    rw [← h]
    simp only [Int.natCast_mul, Int.mul_assoc]
  simp only [qEq, qMul, bsp_mono, bt3InvFact, bsp_qnat, qOfInt, Int.natCast_mul,
    Int.natCast_one, Int.mul_one, Int.one_mul]
  rw [h2]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The zeroth cosine term is one. -/
theorem bsp_cosTerm_zero (x : RatV3) : qEq (bt3CosTerm 0 x) qOne := by
  refine bt2_qEq_trans (bt2_qMul_one (qMul qOne qOne)) ?_
  exact bt2m_v_one_mul qOne

/-- The zeroth sine term is the argument. -/
theorem bsp_sinTerm_zero (x : RatV3) : qEq (bt3SinTerm 0 x) x := by
  show qEq (qMul (qMul qOne (qMul x qOne)) (bt3InvFact 1)) x
  refine bt2_qEq_trans (bt2_qMul_one (qMul qOne (qMul x qOne))) ?_
  refine bt2_qEq_trans (bt2_qMul_congr_right (a := qOne) (bt2_qMul_one x)) ?_
  exact bt2m_v_one_mul x

/-- The scalar diagonal identity: the coefficient of total degree m of the product of
the two exponential series is (x+y)^m / m!. -/
theorem bsp_exp_coeff (x y : RatV3) (m : Nat) :
    qEq (qSum (fun j => bsp_mono x y j (m - j)) (m + 1))
      (qMul (bsp_pow (qAdd x y) m) (bt3InvFact m)) := by
  have h1 : qEq (qSum (fun j => qMul (qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j))
        (bsp_pow y (m - j))) (bt3InvFact m)) (m + 1))
      (qSum (fun j => bsp_mono x y j (m - j)) (m + 1)) := by
    refine bsp_qSum_congr (n := m + 1)
      (f := fun j => qMul (qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j))
        (bsp_pow y (m - j))) (bt3InvFact m))
      (g := fun j => bsp_mono x y j (m - j)) (fun j hj => ?_)
    have h := bsp_mono_bin x y j (m - j)
    rw [bsp_add_sub_m m j (by omega)] at h
    exact h
  have h2 : qEq (qMul (qSum (fun j => qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j))
        (bsp_pow y (m - j))) (m + 1)) (bt3InvFact m))
      (qSum (fun j => qMul (qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j))
        (bsp_pow y (m - j))) (bt3InvFact m)) (m + 1)) :=
    bsp_qSum_mul_right
      (fun j => qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j)) (bsp_pow y (m - j)))
      (m + 1) (bt3InvFact m)
  have h3 : qEq (qMul (bsp_pow (qAdd x y) m) (bt3InvFact m))
      (qMul (qSum (fun j => qMul (qMul (bsp_qnat (bsp_bin m j)) (bsp_pow x j))
        (bsp_pow y (m - j))) (m + 1)) (bt3InvFact m)) :=
    bt2_qMul_congr_left (b := bt3InvFact m) (bsp_bin_thm x y m)
  exact bt2_qEq_trans (bt2_qEq_symm h1) (bt2_qEq_trans (bt2_qEq_symm h2) (bt2_qEq_symm h3))

/-! the four unsigned diagonal sums, indexed so that the sine side has length r -/

/-- sum_{j<r+1} a^(2j) b^(2(r-j)) / ((2j)! (2(r-j))!). -/
def bsp_ccUns (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => bsp_mono a b (2 * j) (2 * (r - j))) (r + 1)

/-- sum_{j<r} a^(2j+1) b^(2(r-1-j)+1) / ((2j+1)! (2(r-1-j)+1)!). -/
def bsp_ssUns (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => bsp_mono a b (2 * j + 1) (2 * (r - 1 - j) + 1)) r

/-- sum_{j<r+1} a^(2j) b^(2(r-j)+1) / ((2j)! (2(r-j)+1)!). -/
def bsp_csUns (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => bsp_mono a b (2 * j) (2 * (r - j) + 1)) (r + 1)

/-- sum_{j<r+1} a^(2j+1) b^(2(r-j)) / ((2j+1)! (2(r-j))!). -/
def bsp_scUns (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => bsp_mono a b (2 * j + 1) (2 * (r - j))) (r + 1)

/-- The cosine half of the diagonal at degree 2r, split off its last term. -/
theorem bsp_ccUns_succ (a b : RatV3) (r : Nat) :
    qEq (bsp_ccUns a b r)
      (qAdd (qSum (fun i => bsp_mono a b (2 * i) (2 * r - 2 * i)) r)
        (bsp_mono a b (2 * r) (2 * r - 2 * r))) := by
  refine bt2_qEq_trans (bt3a_qSum_succ (fun j => bsp_mono a b (2 * j) (2 * (r - j))) r) ?_
  refine bsp_qAdd_congr (bsp_qSum_congr (n := r) (f := fun j => bsp_mono a b (2 * j) (2 * (r - j)))
      (g := fun i => bsp_mono a b (2 * i) (2 * r - 2 * i))
      (fun i _ => bsp_mono_congr a b (rfl : 2 * i = 2 * i) (by omega))) ?_
  exact bsp_mono_congr a b (rfl : 2 * r = 2 * r) (by omega)

/-- The sine half of the diagonal at degree 2r. -/
theorem bsp_ssUns_eq (a b : RatV3) (r : Nat) :
    qEq (bsp_ssUns a b r)
      (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r - (2 * i + 1))) r) :=
  bsp_qSum_congr (n := r) (f := fun j => bsp_mono a b (2 * j + 1) (2 * (r - 1 - j) + 1))
    (g := fun i => bsp_mono a b (2 * i + 1) (2 * r - (2 * i + 1)))
    (fun i hi => bsp_mono_congr a b (rfl : 2 * i + 1 = 2 * i + 1) (by omega))

/-- cos * sin half of the diagonal at degree 2r+1. -/
theorem bsp_csUns_eq (a b : RatV3) (r : Nat) :
    qEq (bsp_csUns a b r)
      (qSum (fun i => bsp_mono a b (2 * i) (2 * r + 1 - 2 * i)) (r + 1)) :=
  bsp_qSum_congr (n := r + 1) (f := fun j => bsp_mono a b (2 * j) (2 * (r - j) + 1))
    (g := fun i => bsp_mono a b (2 * i) (2 * r + 1 - 2 * i))
    (fun i hi => bsp_mono_congr a b (rfl : 2 * i = 2 * i) (by omega))

/-- sin * cos half of the diagonal at degree 2r+1, split off its last term. -/
theorem bsp_scUns_eq (a b : RatV3) (r : Nat) :
    qEq (bsp_scUns a b r)
      (qAdd (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r + 1 - (2 * i + 1))) r)
        (bsp_mono a b (2 * r + 1) (2 * r + 1 - (2 * r + 1)))) := by
  refine bt2_qEq_trans (bt3a_qSum_succ (fun j => bsp_mono a b (2 * j + 1) (2 * (r - j))) r) ?_
  refine bsp_qAdd_congr (bsp_qSum_congr (n := r) (f := fun j => bsp_mono a b (2 * j + 1) (2 * (r - j)))
      (g := fun i => bsp_mono a b (2 * i + 1) (2 * r + 1 - (2 * i + 1)))
      (fun i _ => bsp_mono_congr a b (rfl : 2 * i + 1 = 2 * i + 1) (by omega))) ?_
  exact bsp_mono_congr a b (rfl : 2 * r + 1 = 2 * r + 1) (by omega)

/-- The cosine half of the diagonal at degree 2r is (a+b)^(2r)/(2r)!. -/
theorem bsp_even_diag (a b : RatV3) (r : Nat) :
    qEq (qAdd (bsp_ccUns a b r) (bsp_ssUns a b r))
      (qMul (bsp_pow (qAdd a b) (2 * r)) (bt3InvFact (2 * r))) := by
  have hexp := bsp_exp_coeff a b (2 * r)
  have hsplit := bsp_qSum_even (fun j => bsp_mono a b j (2 * r - j)) r
  have hsuc := bt3a_qSum_succ (fun j => bsp_mono a b j (2 * r - j)) (2 * r)
  have hcc : qEq (bsp_ccUns a b r)
      (qAdd (qSum (fun i => bsp_mono a b (2 * i) (2 * r - 2 * i)) r)
        (bsp_mono a b (2 * r) (2 * r - 2 * r))) := bsp_ccUns_succ a b r
  have hss : qEq (bsp_ssUns a b r)
      (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r - (2 * i + 1))) r) := bsp_ssUns_eq a b r
  refine bt2_qEq_trans (bsp_qAdd_congr hcc hss) ?_
  refine bt2_qEq_trans (bsp_qAdd_swap13 (qSum (fun i => bsp_mono a b (2 * i) (2 * r - 2 * i)) r)
    (bsp_mono a b (2 * r) (2 * r - 2 * r))
    (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r - (2 * i + 1))) r)) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_left (b := bsp_mono a b (2 * r) (2 * r - 2 * r))
    (bt2_qEq_symm hsplit)) ?_
  refine bt2_qEq_trans (bt2_qEq_symm hsuc) ?_
  exact hexp

/-- The sine half of the diagonal at degree 2r+1 is (a+b)^(2r+1)/(2r+1)!. -/
theorem bsp_odd_diag (a b : RatV3) (r : Nat) :
    qEq (qAdd (bsp_csUns a b r) (bsp_scUns a b r))
      (qMul (bsp_pow (qAdd a b) (2 * r + 1)) (bt3InvFact (2 * r + 1))) := by
  have hexp := bsp_exp_coeff a b (2 * r + 1)
  have hsplit := bsp_qSum_odd (fun j => bsp_mono a b j (2 * r + 1 - j)) r
  have hsuc := bt3a_qSum_succ (fun j => bsp_mono a b j (2 * r + 1 - j)) (2 * r + 1)
  have hcs : qEq (bsp_csUns a b r)
      (qSum (fun i => bsp_mono a b (2 * i) (2 * r + 1 - 2 * i)) (r + 1)) := bsp_csUns_eq a b r
  have hsc : qEq (bsp_scUns a b r)
      (qAdd (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r + 1 - (2 * i + 1))) r)
        (bsp_mono a b (2 * r + 1) (2 * r + 1 - (2 * r + 1)))) := bsp_scUns_eq a b r
  refine bt2_qEq_trans (bsp_qAdd_congr hcs hsc) ?_
  refine bt2_qEq_trans (bt2_qEq_symm (bt2_qAdd_assoc
    (qSum (fun i => bsp_mono a b (2 * i) (2 * r + 1 - 2 * i)) (r + 1))
    (qSum (fun i => bsp_mono a b (2 * i + 1) (2 * r + 1 - (2 * i + 1))) r)
    (bsp_mono a b (2 * r + 1) (2 * r + 1 - (2 * r + 1))))) ?_
  refine bt2_qEq_trans (bt2_qAdd_congr_left
    (b := bsp_mono a b (2 * r + 1) (2 * r + 1 - (2 * r + 1)))
    (bt2_qEq_symm hsplit)) ?_
  exact bt2_qEq_trans (bt2_qEq_symm hsuc) hexp

/-! ---------------------------------------------------------------------------
6.  The truncated convolution: the components of E_K(a) * E_K(b) are collected by
    the total degree m, with the corner of the rectangle as the residue.
--------------------------------------------------------------------------- -/

/-- The K-th cosine partial sum is the finite sum of the cosine terms. -/
theorem bsp_cosSum_eq (K : Nat) (a : RatV3) :
    qEq (cosSum K a) (qSum (fun j => bt3CosTerm j a) (K + 1)) := by
  induction K with
  | zero => exact bt2_qEq_symm (bt2n_zero_add (bt3CosTerm 0 a))
  | succ K ih => exact bt2_qAdd_congr_left (b := bt3CosTerm (K + 1) a) ih

/-- The K-th sine partial sum is the finite sum of the sine terms. -/
theorem bsp_sinSum_eq (K : Nat) (a : RatV3) :
    qEq (sinSum K a) (qSum (fun j => bt3SinTerm j a) (K + 1)) := by
  induction K with
  | zero =>
      show qEq (bt3SinTerm 0 a) (qAdd qZero (bt3SinTerm 0 a))
      exact bt2n_zero_add (bt3SinTerm 0 a)
  | succ K ih => exact bt2_qAdd_congr_left (b := bt3SinTerm (K + 1) a) ih

/-- The generic truncated convolution: product of two sums = the diagonal sums of
total degree m < n plus the corner of the rectangle. -/
theorem bsp_convol_sum (f g : Nat -> RatV3) (n : Nat) :
    qEq (qMul (qSum f n) (qSum g n))
      (qAdd (qSum (fun m => qSum (fun j => qMul (f j) (g (m - j))) (m + 1)) n)
        (bsp_corner (fun j l => qMul (f j) (g l)) n)) := by
  refine bt2_qEq_trans (bsp_qSum_mul_sum f g n) ?_
  refine bt2_qEq_trans (bsp_rect_split (fun j l => qMul (f j) (g l)) n) ?_
  exact bt2_qAdd_congr_left (b := bsp_corner (fun j l => qMul (f j) (g l)) n)
    (bsp_prod_reindex (fun j l => qMul (f j) (g l)) n)

/-- cos K (a) * cos K (b), collected by the total degree. -/
theorem bsp_convol_cc (K : Nat) (a b : RatV3) :
    qEq (qMul (cosSum K a) (cosSum K b))
      (qAdd (qSum (fun m => qSum (fun j => qMul (bt3CosTerm j a) (bt3CosTerm (m - j) b))
          (m + 1)) (K + 1))
        (bsp_corner (fun j l => qMul (bt3CosTerm j a) (bt3CosTerm l b)) (K + 1))) := by
  refine bt2_qEq_trans (bt2_qEq_trans
    (bt2_qMul_congr_right (a := cosSum K a) (bsp_cosSum_eq K b))
    (bt2_qMul_congr_left (b := qSum (fun j => bt3CosTerm j b) (K + 1))
      (bsp_cosSum_eq K a))) ?_
  exact bsp_convol_sum (fun j => bt3CosTerm j a) (fun j => bt3CosTerm j b) (K + 1)

/-- sin K (a) * sin K (b), collected by the total degree. -/
theorem bsp_convol_ss (K : Nat) (a b : RatV3) :
    qEq (qMul (sinSum K a) (sinSum K b))
      (qAdd (qSum (fun m => qSum (fun j => qMul (bt3SinTerm j a) (bt3SinTerm (m - j) b))
          (m + 1)) (K + 1))
        (bsp_corner (fun j l => qMul (bt3SinTerm j a) (bt3SinTerm l b)) (K + 1))) := by
  refine bt2_qEq_trans (bt2_qEq_trans
    (bt2_qMul_congr_right (a := sinSum K a) (bsp_sinSum_eq K b))
    (bt2_qMul_congr_left (b := qSum (fun j => bt3SinTerm j b) (K + 1))
      (bsp_sinSum_eq K a))) ?_
  exact bsp_convol_sum (fun j => bt3SinTerm j a) (fun j => bt3SinTerm j b) (K + 1)

/-- cos K (a) * sin K (b), collected by the total degree. -/
theorem bsp_convol_cs (K : Nat) (a b : RatV3) :
    qEq (qMul (cosSum K a) (sinSum K b))
      (qAdd (qSum (fun m => qSum (fun j => qMul (bt3CosTerm j a) (bt3SinTerm (m - j) b))
          (m + 1)) (K + 1))
        (bsp_corner (fun j l => qMul (bt3CosTerm j a) (bt3SinTerm l b)) (K + 1))) := by
  refine bt2_qEq_trans (bt2_qEq_trans
    (bt2_qMul_congr_right (a := cosSum K a) (bsp_sinSum_eq K b))
    (bt2_qMul_congr_left (b := qSum (fun j => bt3SinTerm j b) (K + 1))
      (bsp_cosSum_eq K a))) ?_
  exact bsp_convol_sum (fun j => bt3CosTerm j a) (fun j => bt3SinTerm j b) (K + 1)

/-- sin K (a) * cos K (b), collected by the total degree. -/
theorem bsp_convol_sc (K : Nat) (a b : RatV3) :
    qEq (qMul (sinSum K a) (cosSum K b))
      (qAdd (qSum (fun m => qSum (fun j => qMul (bt3SinTerm j a) (bt3CosTerm (m - j) b))
          (m + 1)) (K + 1))
        (bsp_corner (fun j l => qMul (bt3SinTerm j a) (bt3CosTerm l b)) (K + 1))) := by
  refine bt2_qEq_trans (bt2_qEq_trans
    (bt2_qMul_congr_right (a := sinSum K a) (bsp_cosSum_eq K b))
    (bt2_qMul_congr_left (b := qSum (fun j => bt3CosTerm j b) (K + 1))
      (bsp_sinSum_eq K a))) ?_
  exact bsp_convol_sum (fun j => bt3SinTerm j a) (fun j => bt3CosTerm j b) (K + 1)

/-- The cosine component of the Gaussian-rational product. -/
def bsp_cosprod (K : Nat) (a b : RatV3) : RatV3 :=
  qSub (qMul (cosSum K a) (cosSum K b)) (qMul (sinSum K a) (sinSum K b))

/-- The sine component of the Gaussian-rational product. -/
def bsp_sinprod (K : Nat) (a b : RatV3) : RatV3 :=
  qAdd (qMul (cosSum K a) (sinSum K b)) (qMul (sinSum K a) (cosSum K b))

/-! ---------------------------------------------------------------------------
7.  The signed coefficient identities: the diagonal of the product of the two
    truncated series, collected at total degree 2r or 2r+1, is exactly the term of
    the sum with argument a + b.
--------------------------------------------------------------------------- -/

/-- (-a) b = -(a b). -/
theorem bsp_qNeg_mul_left (A B : RatV3) : qEq (qMul (qNeg A) B) (qNeg (qMul A B)) :=
  bt2_qEq_trans (bt2_qMul_comm (qNeg A) B)
    (bt2_qEq_trans (bt2_qEq_symm (bt2_qNeg_mul B A)) (bt2m_qNeg_congr (bt2_qMul_comm B A)))

/-- The alternating sign of the predecessor is the negative of the next sign. -/
theorem bsp_altSign_pred (r : Nat) : qEq (bt3AltSign r) (qNeg (bt3AltSign (r + 1))) := by
  rw [bt3t_altSign_succ r]
  exact bt2_qEq_symm (bt2_qNeg_neg (bt3AltSign r))

/-- The signed cosine diagonal sum of total degree 2r. -/
def bsp_ccDiag (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => qMul (bt3CosTerm j a) (bt3CosTerm (r - j) b)) (r + 1)

/-- The signed sine-sine diagonal sum, shifted so that its degree equals 2r. -/
def bsp_ssDiag (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => qMul (bt3SinTerm j a) (bt3SinTerm (r - 1 - j) b)) r

/-- The signed cos-sin diagonal sum of total degree 2r+1. -/
def bsp_csDiag (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => qMul (bt3CosTerm j a) (bt3SinTerm (r - j) b)) (r + 1)

/-- The signed sin-cos diagonal sum of total degree 2r+1. -/
def bsp_scDiag (a b : RatV3) (r : Nat) : RatV3 :=
  qSum (fun j => qMul (bt3SinTerm j a) (bt3CosTerm (r - j) b)) (r + 1)

/-- The cosine diagonal is the i^(2r) times the unsigned cosine diagonal. -/
theorem bsp_ccDiag_mono (a b : RatV3) (r : Nat) :
    qEq (bsp_ccDiag a b r) (qMul (bt3AltSign r) (bsp_ccUns a b r)) := by
  refine bt2_qEq_trans (bsp_qSum_congr (n := r + 1)
    (f := fun j => qMul (bt3CosTerm j a) (bt3CosTerm (r - j) b))
    (g := fun j => qMul (bt3AltSign r) (bsp_mono a b (2 * j) (2 * (r - j))))
    (fun j hj => ?_)) ?_
  · refine bt2_qEq_trans (bsp_cosTerm_prod j (r - j) a b) ?_
    exact bt2_qMul_congr_left (b := bsp_mono a b (2 * j) (2 * (r - j)))
      (bsp_altSign_congr (by omega))
  · exact bt3a_qSum_mul_left (bt3AltSign r) (fun j => bsp_mono a b (2 * j) (2 * (r - j))) (r + 1)

/-- The sine-sine diagonal is i^(2r-2) times the unsigned one (empty at r = 0). -/
theorem bsp_ssDiag_mono (a b : RatV3) (r : Nat) :
    qEq (bsp_ssDiag a b r) (qMul (bt3AltSign (r - 1)) (bsp_ssUns a b r)) := by
  refine bt2_qEq_trans (bsp_qSum_congr (n := r)
    (f := fun j => qMul (bt3SinTerm j a) (bt3SinTerm (r - 1 - j) b))
    (g := fun j => qMul (bt3AltSign (r - 1)) (bsp_mono a b (2 * j + 1) (2 * (r - 1 - j) + 1)))
    (fun j hj => ?_)) ?_
  · refine bt2_qEq_trans (bsp_sinTerm_prod j (r - 1 - j) a b) ?_
    exact bt2_qMul_congr_left (b := bsp_mono a b (2 * j + 1) (2 * (r - 1 - j) + 1))
      (bsp_altSign_congr (by omega))
  · exact bt3a_qSum_mul_left (bt3AltSign (r - 1))
      (fun j => bsp_mono a b (2 * j + 1) (2 * (r - 1 - j) + 1)) r

/-- The cos-sin diagonal is i^(2r+1) times the unsigned one. -/
theorem bsp_csDiag_mono (a b : RatV3) (r : Nat) :
    qEq (bsp_csDiag a b r) (qMul (bt3AltSign r) (bsp_csUns a b r)) := by
  refine bt2_qEq_trans (bsp_qSum_congr (n := r + 1)
    (f := fun j => qMul (bt3CosTerm j a) (bt3SinTerm (r - j) b))
    (g := fun j => qMul (bt3AltSign r) (bsp_mono a b (2 * j) (2 * (r - j) + 1)))
    (fun j hj => ?_)) ?_
  · refine bt2_qEq_trans (bsp_csTerm_prod j (r - j) a b) ?_
    exact bt2_qMul_congr_left (b := bsp_mono a b (2 * j) (2 * (r - j) + 1))
      (bsp_altSign_congr (by omega))
  · exact bt3a_qSum_mul_left (bt3AltSign r) (fun j => bsp_mono a b (2 * j) (2 * (r - j) + 1)) (r + 1)

/-- The sin-cos diagonal is i^(2r+1) times the unsigned one. -/
theorem bsp_scDiag_mono (a b : RatV3) (r : Nat) :
    qEq (bsp_scDiag a b r) (qMul (bt3AltSign r) (bsp_scUns a b r)) := by
  refine bt2_qEq_trans (bsp_qSum_congr (n := r + 1)
    (f := fun j => qMul (bt3SinTerm j a) (bt3CosTerm (r - j) b))
    (g := fun j => qMul (bt3AltSign r) (bsp_mono a b (2 * j + 1) (2 * (r - j))))
    (fun j hj => ?_)) ?_
  · refine bt2_qEq_trans (bsp_scTerm_prod j (r - j) a b) ?_
    exact bt2_qMul_congr_left (b := bsp_mono a b (2 * j + 1) (2 * (r - j)))
      (bsp_altSign_congr (by omega))
  · exact bt3a_qSum_mul_left (bt3AltSign r) (fun j => bsp_mono a b (2 * j + 1) (2 * (r - j))) (r + 1)

/-! the base cases at r = 0 -/

/-- At r = 0 the cosine diagonal is the product of the two zeroth cosine terms. -/
theorem bsp_ccDiag_zero (a b : RatV3) :
    qEq (bsp_ccDiag a b 0) (qMul (bt3CosTerm 0 a) (bt3CosTerm 0 b)) := by
  show qEq (qAdd qZero (qMul (bt3CosTerm 0 a) (bt3CosTerm 0 b)))
    (qMul (bt3CosTerm 0 a) (bt3CosTerm 0 b))
  exact bt2_qEq_symm (bt2n_zero_add (qMul (bt3CosTerm 0 a) (bt3CosTerm 0 b)))

/-- At r = 0 the sine-sine diagonal is empty. -/
theorem bsp_ssDiag_zero (a b : RatV3) : qEq (bsp_ssDiag a b 0) qZero :=
  bt2_qEq_refl qZero

/-- At r = 0 the cos-sin diagonal is the product of the two zeroth terms. -/
theorem bsp_csDiag_zero (a b : RatV3) :
    qEq (bsp_csDiag a b 0) (qMul (bt3CosTerm 0 a) (bt3SinTerm 0 b)) := by
  show qEq (qAdd qZero (qMul (bt3CosTerm 0 a) (bt3SinTerm 0 b)))
    (qMul (bt3CosTerm 0 a) (bt3SinTerm 0 b))
  exact bt2_qEq_symm (bt2n_zero_add (qMul (bt3CosTerm 0 a) (bt3SinTerm 0 b)))

/-- At r = 0 the sin-cos diagonal is the product of the two zeroth terms. -/
theorem bsp_scDiag_zero (a b : RatV3) :
    qEq (bsp_scDiag a b 0) (qMul (bt3SinTerm 0 a) (bt3CosTerm 0 b)) := by
  show qEq (qAdd qZero (qMul (bt3SinTerm 0 a) (bt3CosTerm 0 b)))
    (qMul (bt3SinTerm 0 a) (bt3CosTerm 0 b))
  exact bt2_qEq_symm (bt2n_zero_add (qMul (bt3SinTerm 0 a) (bt3CosTerm 0 b)))

/-- The cosine coefficient identity: ccDiag r - ssDiag r = cosTerm r (a+b). -/
theorem bsp_diag_cos (a b : RatV3) (r : Nat) :
    qEq (qSub (bsp_ccDiag a b r) (bsp_ssDiag a b r)) (bt3CosTerm r (qAdd a b)) := by
  cases r with
  | zero =>
      refine bt2_qEq_trans (bt2_qAdd_congr_right (a := bsp_ccDiag a b 0)
        (bt2m_qNeg_congr (bsp_ssDiag_zero a b))) ?_
      refine bt2_qEq_trans (bt2_qAdd_congr_right (a := bsp_ccDiag a b 0) bt2n_qNeg_qZero) ?_
      refine bt2_qEq_trans (bt2_qAdd_zero (bsp_ccDiag a b 0)) ?_
      refine bt2_qEq_trans (bsp_ccDiag_zero a b) ?_
      refine bt2_qEq_trans (bt2_qMul_congr_left (b := bt3CosTerm 0 b)
        (bt2_qEq_symm (bsp_cosTerm_zero a))) ?_
      refine bt2_qEq_trans (bt2_qMul_congr_right (a := qOne)
        (bt2_qEq_symm (bsp_cosTerm_zero b))) ?_
      exact bt2_qEq_symm (bsp_cosTerm_zero (qAdd a b))
  | succ r =>
      have hss : qEq (bsp_ssDiag a b (r + 1))
          (qMul (bt3AltSign r) (bsp_ssUns a b (r + 1))) := bsp_ssDiag_mono a b (r + 1)
      have hsign : qEq (bt3AltSign r) (qNeg (bt3AltSign (r + 1))) := bsp_altSign_pred r
      have hA : qEq (qNeg (qMul (bt3AltSign r) (bsp_ssUns a b (r + 1))))
          (qNeg (qMul (qNeg (bt3AltSign (r + 1))) (bsp_ssUns a b (r + 1)))) :=
        bt2m_qNeg_congr (bt2_qMul_congr_left (b := bsp_ssUns a b (r + 1)) hsign)
      have hB : qEq (qNeg (qMul (qNeg (bt3AltSign (r + 1))) (bsp_ssUns a b (r + 1))))
          (qMul (qNeg (qNeg (bt3AltSign (r + 1)))) (bsp_ssUns a b (r + 1))) :=
        bt2_qEq_symm (bsp_qNeg_mul_left (qNeg (bt3AltSign (r + 1))) (bsp_ssUns a b (r + 1)))
      have hC : qEq (qMul (qNeg (qNeg (bt3AltSign (r + 1)))) (bsp_ssUns a b (r + 1)))
          (qMul (bt3AltSign (r + 1)) (bsp_ssUns a b (r + 1))) :=
        bt2_qMul_congr_left (b := bsp_ssUns a b (r + 1)) (bt2_qNeg_neg (bt3AltSign (r + 1)))
      have hneg : qEq (qNeg (bsp_ssDiag a b (r + 1)))
          (qMul (bt3AltSign (r + 1)) (bsp_ssUns a b (r + 1))) :=
        bt2_qEq_trans (bt2m_qNeg_congr hss) (bt2_qEq_trans hA (bt2_qEq_trans hB hC))
      refine bt2_qEq_trans (bsp_qAdd_congr (bsp_ccDiag_mono a b (r + 1)) hneg) ?_
      refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib (bt3AltSign (r + 1))
        (bsp_ccUns a b (r + 1)) (bsp_ssUns a b (r + 1)))) ?_
      refine bt2_qEq_trans (bt2_qMul_congr_right (a := bt3AltSign (r + 1))
        (bsp_even_diag a b (r + 1))) ?_
      refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_assoc (bt3AltSign (r + 1))
        (bsp_pow (qAdd a b) (2 * (r + 1))) (bt3InvFact (2 * (r + 1))))) ?_
      exact bt2_qEq_symm (bsp_cosTerm_pow (r + 1) (qAdd a b))

/-- The sine coefficient identity: csDiag r + scDiag r = sinTerm r (a+b). -/
theorem bsp_diag_sin (a b : RatV3) (r : Nat) :
    qEq (qAdd (bsp_csDiag a b r) (bsp_scDiag a b r)) (bt3SinTerm r (qAdd a b)) := by
  cases r with
  | zero =>
      have hs1 : qEq (qMul (bt3CosTerm 0 a) (bt3SinTerm 0 b)) b :=
        bt2_qEq_trans (bt2_qMul_congr_left (b := bt3SinTerm 0 b)
          (bt2_qEq_symm (bsp_cosTerm_zero a)))
          (bt2_qEq_trans (bt2m_v_one_mul (bt3SinTerm 0 b)) (bsp_sinTerm_zero b))
      have hs2 : qEq (qMul (bt3SinTerm 0 a) (bt3CosTerm 0 b)) a :=
        bt2_qEq_trans (bt2_qMul_congr_right (a := bt3SinTerm 0 a)
          (bt2_qEq_symm (bsp_cosTerm_zero b)))
          (bt2_qEq_trans (bt2_qMul_one (bt3SinTerm 0 a)) (bsp_sinTerm_zero a))
      refine bt2_qEq_trans (bsp_qAdd_congr (bsp_csDiag_zero a b) (bsp_scDiag_zero a b)) ?_
      refine bt2_qEq_trans (bsp_qAdd_congr hs1 hs2) ?_
      refine bt2_qEq_trans (bt2n_qAdd_comm b a) ?_
      exact bt2_qEq_symm (bsp_sinTerm_zero (qAdd a b))
  | succ r =>
      refine bt2_qEq_trans (bsp_qAdd_congr (bsp_csDiag_mono a b (r + 1))
        (bsp_scDiag_mono a b (r + 1))) ?_
      refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_distrib (bt3AltSign (r + 1))
        (bsp_csUns a b (r + 1)) (bsp_scUns a b (r + 1)))) ?_
      refine bt2_qEq_trans (bt2_qMul_congr_right (a := bt3AltSign (r + 1))
        (bsp_odd_diag a b (r + 1))) ?_
      refine bt2_qEq_trans (bt2_qEq_symm (bt2_qMul_assoc (bt3AltSign (r + 1))
        (bsp_pow (qAdd a b) (2 * (r + 1) + 1)) (bt3InvFact (2 * (r + 1) + 1)))) ?_
      exact bt2_qEq_symm (bsp_sinTerm_pow (r + 1) (qAdd a b))

/-! ---------------------------------------------------------------------------
8.  The error decompositions: the diagonals cancel against the terms of the truncated
    sum with argument a + b, and what is left is the corner of the rectangle (plus the
    last shifted sine diagonal on the cosine side).
--------------------------------------------------------------------------- -/

/-- The negation of a finite sum. -/
theorem bsp_qSum_neg (f : Nat -> RatV3) (n : Nat) :
    qEq (qNeg (qSum f n)) (qSum (fun k => qNeg (f k)) n) := by
  induction n with
  | zero => exact bt2n_qNeg_qZero
  | succ n ih =>
      show qEq (qNeg (qAdd (qSum f n) (f n)))
        (qAdd (qSum (fun k => qNeg (f k)) n) (qNeg (f n)))
      exact bt2_qEq_trans (bt2m_qNeg_add (qSum f n) (f n))
        (bsp_qAdd_congr ih (bt2_qEq_refl (qNeg (f n))))

/-- The difference of two finite sums is the sum of the differences. -/
theorem bsp_qSum_sub (f g : Nat -> RatV3) (n : Nat) :
    qEq (qSub (qSum f n) (qSum g n)) (qSum (fun k => qSub (f k) (g k)) n) :=
  bt2_qEq_trans (bt2_qAdd_congr_right (a := qSum f n) (bsp_qSum_neg g n))
    (bt2_qEq_symm (bt3a_qSum_add f (fun k => qNeg (g k)) n))

/-- Subtracting an equal sum: (X + Y) - S = 0 when X + Y = S. -/
theorem bsp_qSub_add_self (X Y S : RatV3) (h : qEq (qAdd X Y) S) :
    qEq (qSub (qAdd X Y) S) qZero :=
  bt2_qEq_trans (bt2n_qSub_congr_right (qAdd X Y) S (qAdd X Y) (bt2_qEq_symm h))
    (bt2_qAdd_neg (qAdd X Y))

/-- Regrouping a sum of four: (a + b) + (c + d) = (a + c) + (b + d). -/
theorem bsp_qAdd_regroup (a b c d : RatV3) :
    qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) :=
  bt2_qEq_trans (bt2_qAdd_assoc a b (qAdd c d))
    (bt2_qEq_trans (bt2_qAdd_congr_right (a := a) (bt2n_add_swap3 b c d))
      (bt2_qEq_symm (bt2_qAdd_assoc a c (qAdd b d))))

/-- The sine-sine diagonals, shifted by one: the last one is separated. -/
theorem bsp_ssDiag_shift (a b : RatV3) (K : Nat) :
    qEq (qSum (fun m => bsp_ssDiag a b (m + 1)) (K + 1))
      (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1))) := by
  have hpfx : qEq (qSum (fun r => bsp_ssDiag a b r) (K + 1))
      (qSum (fun m => bsp_ssDiag a b (m + 1)) K) :=
    bt2_qEq_trans (bsp_qSum_cons (fun r => bsp_ssDiag a b r) K)
      (bt2_qEq_trans (bt2_qAdd_congr_left (b := qSum (fun k => bsp_ssDiag a b (k + 1)) K)
        (bsp_ssDiag_zero a b))
        (bt2_qEq_symm (bt2n_zero_add (qSum (fun k => bsp_ssDiag a b (k + 1)) K))))
  refine bt2_qEq_trans (bt3a_qSum_succ (fun m => bsp_ssDiag a b (m + 1)) K) ?_
  exact bt2_qAdd_congr_left (b := bsp_ssDiag a b (K + 1)) (bt2_qEq_symm hpfx)

/-- The cosine corner of the convolution. -/
def bsp_cornCC (a b : RatV3) (n : Nat) : RatV3 :=
  bsp_corner (fun j l => qMul (bt3CosTerm j a) (bt3CosTerm l b)) n

/-- The sine-sine corner. -/
def bsp_cornSS (a b : RatV3) (n : Nat) : RatV3 :=
  bsp_corner (fun j l => qMul (bt3SinTerm j a) (bt3SinTerm l b)) n

/-- The cos-sin corner. -/
def bsp_cornCS (a b : RatV3) (n : Nat) : RatV3 :=
  bsp_corner (fun j l => qMul (bt3CosTerm j a) (bt3SinTerm l b)) n

/-- The sin-cos corner. -/
def bsp_cornSC (a b : RatV3) (n : Nat) : RatV3 :=
  bsp_corner (fun j l => qMul (bt3SinTerm j a) (bt3CosTerm l b)) n

/-- The cosine diagonals reduce to the cosine terms of the sum. -/
theorem bsp_diag_cos_sum (a b : RatV3) (n : Nat) :
    qEq (qSub (qSum (fun r => bsp_ccDiag a b r) n) (qSum (fun r => bsp_ssDiag a b r) n))
      (qSum (fun r => bt3CosTerm r (qAdd a b)) n) :=
  bt2_qEq_trans (bsp_qSum_sub (fun r => bsp_ccDiag a b r) (fun r => bsp_ssDiag a b r) n)
    (bsp_qSum_congr (n := n) (f := fun r => qSub (bsp_ccDiag a b r) (bsp_ssDiag a b r))
      (g := fun r => bt3CosTerm r (qAdd a b))
      (fun r _ => bsp_diag_cos a b r))

/-- The sine diagonals reduce to the sine terms of the sum. -/
theorem bsp_diag_sin_sum (a b : RatV3) (n : Nat) :
    qEq (qAdd (qSum (fun r => bsp_csDiag a b r) n) (qSum (fun r => bsp_scDiag a b r) n))
      (qSum (fun r => bt3SinTerm r (qAdd a b)) n) :=
  bt2_qEq_trans (bt2_qEq_symm (bt3a_qSum_add (fun r => bsp_csDiag a b r)
    (fun r => bsp_scDiag a b r) n))
    (bsp_qSum_congr (n := n) (f := fun r => qAdd (bsp_csDiag a b r) (bsp_scDiag a b r))
      (g := fun r => bt3SinTerm r (qAdd a b))
      (fun r _ => bsp_diag_sin a b r))

set_option maxHeartbeats 1000000 in
/-- The product of the two cosine truncations still carries the shifted sine diagonals. -/
theorem bsp_cosprod_eq (K : Nat) (a b : RatV3) :
    qEq (bsp_cosprod K a b)
      (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))) := by
  have hcc : qEq (qSub (qSum (fun r => bsp_ccDiag a b r) (K + 1))
      (qSum (fun r => bsp_ssDiag a b r) (K + 1))) (cosSum K (qAdd a b)) :=
    bt2_qEq_trans (bsp_diag_cos_sum a b (K + 1))
      (bt2_qEq_symm (bsp_cosSum_eq K (qAdd a b)))
  have hP : qEq (qSub (qSum (fun r => bsp_ccDiag a b r) (K + 1))
      (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1))))
      (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1))) :=
    bt2_qEq_trans (bt2n_qSub_congr_right _ _ _
        (bt2n_qAdd_comm (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1))))
      (bt2_qEq_trans (bt2n_qSub_add_swap (qSum (fun r => bsp_ccDiag a b r) (K + 1))
          (bsp_ssDiag a b (K + 1)) (qSum (fun r => bsp_ssDiag a b r) (K + 1)))
        (bt2n_qSub_congr_left _ _ _ hcc))
  have s1 : qEq (bsp_cosprod K a b)
      (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qMul (sinSum K a) (sinSum K b))) :=
    bt2n_qSub_congr_left _ _ _ (bsp_convol_cc K a b)
  have s2 : qEq (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qMul (sinSum K a) (sinSum K b)))
      (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qAdd (qSum (fun m => bsp_ssDiag a b (m + 1)) (K + 1)) (bsp_cornSS a b (K + 1)))) :=
    bt2n_qSub_congr_right _ _ _ (bsp_convol_ss K a b)
  have s3 : qEq (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qAdd (qSum (fun m => bsp_ssDiag a b (m + 1)) (K + 1)) (bsp_cornSS a b (K + 1))))
      (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qAdd (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1)))
          (bsp_cornSS a b (K + 1)))) :=
    bt2n_qSub_congr_right _ _ _
      (bt2_qAdd_congr_left (b := bsp_cornSS a b (K + 1)) (bsp_ssDiag_shift a b K))
  have s4 : qEq (qSub (qAdd (qSum (fun m => bsp_ccDiag a b m) (K + 1)) (bsp_cornCC a b (K + 1)))
        (qAdd (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1)))
          (bsp_cornSS a b (K + 1))))
      (qAdd (qSub (qSum (fun m => bsp_ccDiag a b m) (K + 1))
          (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1))))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))) :=
    bt2n_qSub_add_sub _ _ _ _
  have s5 : qEq (qAdd (qSub (qSum (fun m => bsp_ccDiag a b m) (K + 1))
        (qAdd (qSum (fun r => bsp_ssDiag a b r) (K + 1)) (bsp_ssDiag a b (K + 1))))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1))))
      (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))) :=
    bt2_qAdd_congr_left (b := qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1))) hP
  exact bt2_qEq_trans s1 (bt2_qEq_trans s2 (bt2_qEq_trans s3 (bt2_qEq_trans s4 s5)))

set_option maxHeartbeats 1000000 in
/-- The cosine component of the error is the corner correction. -/
theorem bsp_cos_err (K : Nat) (a b : RatV3) :
    qEq (qSub (bsp_cosprod K a b) (cosSum K (qAdd a b)))
      (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
        (bsp_ssDiag a b (K + 1))) := by
  have s1 : qEq (qSub (bsp_cosprod K a b) (cosSum K (qAdd a b)))
      (qSub (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1))))
        (cosSum K (qAdd a b))) :=
    bt2n_qSub_congr_left _ _ _ (bsp_cosprod_eq K a b)
  have s2 : qEq (qSub (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1))))
        (cosSum K (qAdd a b)))
      (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
          (cosSum K (qAdd a b)))) :=
    bt2m_qSub_add_sub _ _ _
  have s3 : qEq (qAdd (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))
        (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
          (cosSum K (qAdd a b))))
      (qAdd (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
          (cosSum K (qAdd a b)))
        (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1)))) :=
    bt2n_qAdd_comm _ _
  have s4 : qEq (qAdd (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
          (cosSum K (qAdd a b)))
        (qSub (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1))))
      (qSub (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
        (bsp_ssDiag a b (K + 1))) :=
    bt3a_qAdd_sub_mid (cosSum K (qAdd a b)) (bsp_ssDiag a b (K + 1))
      (qSub (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1)))
  exact bt2_qEq_trans s1 (bt2_qEq_trans s2 (bt2_qEq_trans s3 s4))

set_option maxHeartbeats 1000000 in
/-- The sine component of the error is the sum of the two mixed corners. -/
theorem bsp_sin_err (K : Nat) (a b : RatV3) :
    qEq (qSub (bsp_sinprod K a b) (sinSum K (qAdd a b)))
      (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))) := by
  have hX : qEq (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
      (qSum (fun r => bsp_scDiag a b r) (K + 1))) (sinSum K (qAdd a b)) :=
    bt2_qEq_trans (bsp_diag_sin_sum a b (K + 1))
      (bt2_qEq_symm (bsp_sinSum_eq K (qAdd a b)))
  have s1 : qEq (qSub (bsp_sinprod K a b) (sinSum K (qAdd a b)))
      (qSub (qAdd (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1)) (bsp_cornCS a b (K + 1)))
        (qAdd (qSum (fun r => bsp_scDiag a b r) (K + 1)) (bsp_cornSC a b (K + 1))))
        (sinSum K (qAdd a b))) :=
    bt2n_qSub_congr_left _ _ _ (bsp_qAdd_congr (bsp_convol_cs K a b) (bsp_convol_sc K a b))
  have s2 : qEq (qSub (qAdd (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1)) (bsp_cornCS a b (K + 1)))
        (qAdd (qSum (fun r => bsp_scDiag a b r) (K + 1)) (bsp_cornSC a b (K + 1))))
        (sinSum K (qAdd a b)))
      (qSub (qAdd (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1)))
        (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))))
        (sinSum K (qAdd a b))) :=
    bt2n_qSub_congr_left _ _ _
      (bsp_qAdd_regroup (qSum (fun r => bsp_csDiag a b r) (K + 1)) (bsp_cornCS a b (K + 1))
        (qSum (fun r => bsp_scDiag a b r) (K + 1)) (bsp_cornSC a b (K + 1)))
  have s3 : qEq (qSub (qAdd (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1)))
        (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))))
        (sinSum K (qAdd a b)))
      (qAdd (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1)))
        (qSub (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1))) (sinSum K (qAdd a b)))) :=
    bt2_qEq_trans (bt2n_qSub_congr_left _ _ _
        (bt2n_qAdd_comm (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1)))
          (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1)))))
      (bt2m_qSub_add_sub (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1)))
        (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1))) (sinSum K (qAdd a b)))
  have s4 : qEq (qAdd (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1)))
        (qSub (qAdd (qSum (fun r => bsp_csDiag a b r) (K + 1))
          (qSum (fun r => bsp_scDiag a b r) (K + 1))) (sinSum K (qAdd a b))))
      (qAdd (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))) qZero) :=
    bt2_qAdd_congr_right (a := qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1)))
      (bsp_qSub_add_self (qSum (fun r => bsp_csDiag a b r) (K + 1))
        (qSum (fun r => bsp_scDiag a b r) (K + 1)) (sinSum K (qAdd a b)) hX)
  have s5 : qEq (qAdd (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))) qZero)
      (qAdd (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))) :=
    bt2_qAdd_zero _
  exact bt2_qEq_trans s1 (bt2_qEq_trans s2 (bt2_qEq_trans s3 (bt2_qEq_trans s4 s5)))


/-! ---------------------------------------------------------------------------
9.  The residue bound: every corner term is dominated by 8^m/m! with 8 = 4 + 4.
--------------------------------------------------------------------------- -/

/-- A monomial of non-negative factors is non-negative. -/
theorem bsp_mono_nonneg (x y : RatV3) (hx : qLe qZero x) (hy : qLe qZero y) (j l : Nat) :
    qLe qZero (bsp_mono x y j l) :=
  bt2m_qLe_mul_nonneg (bt2m_qLe_mul_nonneg (bsp_pow_nonneg x hx j) (bsp_pow_nonneg y hy l))
    (bt2m_qLe_mul_nonneg (bt2m_qLe_of_lt (bt3t_invFact_pos j))
      (bt2m_qLe_of_lt (bt3t_invFact_pos l)))

/-- The absolute-value diagonal of the monomials is non-negative. -/
theorem bsp_absdiag_nonneg (a b : RatV3) (M : Nat) :
    forall u, qLe qZero (bsp_mono (qAbs a) (qAbs b) u (M - u)) :=
  fun u => bsp_mono_nonneg (qAbs a) (qAbs b) (bt3a_qLe_qZero_qAbs a) (bt3a_qLe_qZero_qAbs b)
    u (M - u)

/-- A shifted block of one parity class is dominated by the whole class. -/
theorem bsp_blk (a b : RatV3) (M du t r L : Nat) (h : t + r <= L) :
    qLe (qSum (fun k => bsp_mono (qAbs a) (qAbs b) (2 * (t + k) + du) (M - (2 * (t + k) + du))) r)
      (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + du) (M - (2 * i + du))) L) :=
  bsp_qSum_block_le (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + du) (M - (2 * i + du)))
    (fun i => bsp_absdiag_nonneg a b M (2 * i + du)) t r L h

/-- The even class of the diagonal at 2m, with its last term, is inside the diagonal at 2m+1. -/
theorem bsp_even_part_le (a b : RatV3) (m : Nat) :
    qLe (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i) (2 * m - 2 * i)) (m + 1))
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m + 1)) := by
  have h1 : qLe (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i) (2 * m - 2 * i)) m)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m)) :=
    bsp_qSum_even_le (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u))
      (bsp_absdiag_nonneg a b (2 * m)) m
  have hstep : qEq (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i) (2 * m - 2 * i)) (m + 1))
      (qAdd (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i) (2 * m - 2 * i)) m)
        (bsp_mono (qAbs a) (qAbs b) (2 * m) (2 * m - 2 * m))) :=
    bt3a_qSum_succ (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i) (2 * m - 2 * i)) m
  have hG : qEq (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m + 1))
      (qAdd (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m))
        (bsp_mono (qAbs a) (qAbs b) (2 * m) (2 * m - 2 * m))) :=
    bt3a_qSum_succ (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hstep) ?_
  refine bt2_qLe_trans (bt2m_v_qLe_add2 h1 (bt2n_qLe_refl
    (bsp_mono (qAbs a) (qAbs b) (2 * m) (2 * m - 2 * m)))) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hG)

/-- The odd class of the diagonal at 2m+1, with its last term, is inside the diagonal at 2m+2. -/
theorem bsp_odd_part_le (a b : RatV3) (m : Nat) :
    qLe (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + 1) (2 * m + 1 - (2 * i + 1))) (m + 1))
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 2)) := by
  have h1 : qLe (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + 1) (2 * m + 1 - (2 * i + 1))) m)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 1)) :=
    bsp_qSum_odd_le (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u))
      (bsp_absdiag_nonneg a b (2 * m + 1)) m
  have hstep : qEq (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + 1) (2 * m + 1 - (2 * i + 1))) (m + 1))
      (qAdd (qSum (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + 1) (2 * m + 1 - (2 * i + 1))) m)
        (bsp_mono (qAbs a) (qAbs b) (2 * m + 1) (2 * m + 1 - (2 * m + 1)))) :=
    bt3a_qSum_succ (fun i => bsp_mono (qAbs a) (qAbs b) (2 * i + 1) (2 * m + 1 - (2 * i + 1))) m
  have hlast : qEq (bsp_mono (qAbs a) (qAbs b) (2 * m + 1) (2 * m + 1 - (2 * m + 1)))
      (bsp_mono (qAbs a) (qAbs b) (2 * m + 1) (2 * m + 1 - (2 * m + 1))) :=
    bt2_qEq_refl _
  have hG : qEq (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 2))
      (qAdd (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 1))
        (bsp_mono (qAbs a) (qAbs b) (2 * m + 1) (2 * m + 1 - (2 * m + 1)))) :=
    bt3a_qSum_succ (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 1)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hstep) ?_
  refine bt2_qLe_trans (bt2m_v_qLe_add2 h1 (bt2m_qLe_of_qEq hlast)) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hG)

/-- Class bound: the even class of the diagonal at 2m. -/
theorem bsp_cls0 (a b : RatV3) (m t r : Nat) (h : t + r <= m + 1) :
    qLe (qSum (fun k => bsp_mono (qAbs a) (qAbs b) (2 * (t + k)) (2 * m - 2 * (t + k))) r)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m + 1)) :=
  bt2_qLe_trans (bsp_blk a b (2 * m) 0 t r (m + 1) h) (bsp_even_part_le a b m)

/-- Class bound: the odd class of the diagonal at 2m. -/
theorem bsp_cls1 (a b : RatV3) (m t r : Nat) (h : t + r <= m) :
    qLe (qSum (fun k => bsp_mono (qAbs a) (qAbs b) (2 * (t + k) + 1) (2 * m - (2 * (t + k) + 1))) r)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u)) (2 * m + 1)) :=
  bt2_qLe_trans (bsp_blk a b (2 * m) 1 t r m h)
    (bsp_qSum_odd_le (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m - u))
      (bsp_absdiag_nonneg a b (2 * m)) m)

/-- Class bound: the even class of the diagonal at 2m+1. -/
theorem bsp_cls2 (a b : RatV3) (m t r : Nat) (h : t + r <= m + 1) :
    qLe (qSum (fun k => bsp_mono (qAbs a) (qAbs b) (2 * (t + k)) (2 * m + 1 - 2 * (t + k))) r)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 2)) :=
  bt2_qLe_trans (bsp_blk a b (2 * m + 1) 0 t r (m + 1) h)
    (bsp_qSum_even_le (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u))
      (bsp_absdiag_nonneg a b (2 * m + 1)) (m + 1))

/-- Class bound: the odd class of the diagonal at 2m+1. -/
theorem bsp_cls3 (a b : RatV3) (m t r : Nat) (h : t + r <= m + 1) :
    qLe (qSum (fun k => bsp_mono (qAbs a) (qAbs b) (2 * (t + k) + 1) (2 * m + 1 - (2 * (t + k) + 1))) r)
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * m + 1 - u)) (2 * m + 2)) :=
  bt2_qLe_trans (bsp_blk a b (2 * m + 1) 1 t r (m + 1) h) (bsp_odd_part_le a b m)


/-! ---------------------------------------------------------------------------
10.  The magnitude bounds |a| <= 4, |b| <= 4, the domination of every absolute
     diagonal by 8^M/M!, and the four corner bounds.
--------------------------------------------------------------------------- -/

/-- The absolute value of a non-negative share is the share itself. -/
theorem bsp_qAbs_of_nonneg {x : RatV3} (h : qLe qZero x) : qEq (qAbs x) x := by
  have hn : (0 : Int) <= x.num := by
    simpa only [qLe, qZero, Int.natCast_one, Int.one_mul, Int.zero_mul, Int.mul_one] using h
  show ((x.num.natAbs : Nat) : Int) * (x.den : Int) = x.num * (x.den : Int)
  have h1 : ((x.num.natAbs : Nat) : Int) = x.num := Int.natAbs_of_nonneg hn
  rw [h1]

/-- The absolute value of a share with |a|^2 <= 16 is at most 4. -/
theorem bsp_abs_le_four {a : RatV3} (ha : qLe (qMul a a) (bsp_qnat 16)) :
    qLe (qAbs a) (bsp_qnat 4) := by
  have h4 : qEq (qMul (bsp_qnat 4) (bsp_qnat 4)) (bsp_qnat 16) := bt2_qEq_refl (bsp_qnat 16)
  have h2 : qLe (qMul (qAbs a) (qAbs a)) (qMul (bsp_qnat 4) (bsp_qnat 4)) := by
    refine bt2_qLe_trans (bt2m_qLe_of_qEq (bt2_qEq_symm (bt3a_qAbs_mul a a))) ?_
    refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_of_nonneg (bt3t_self_mul_nonneg a))) ?_
    exact bt2_qLe_trans ha (bt2m_qLe_of_qEq h4)
  exact bt2n_qLe_of_sq_le_sq (bsp_qnat 4) (qAbs a) (bsp_qnat_nonneg 4)
    (bt3a_qLe_qZero_qAbs a) h2

/-- |a| + |b| <= 8. -/
theorem bsp_abs_sum_le_eight {a b : RatV3} (ha : qLe (qMul a a) (bsp_qnat 16))
    (hb : qLe (qMul b b) (bsp_qnat 16)) :
    qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8) := by
  have h8 : qEq (qAdd (bsp_qnat 4) (bsp_qnat 4)) (bsp_qnat 8) := bt2_qEq_refl (bsp_qnat 8)
  refine bt2_qLe_trans (bt2m_v_qLe_add2 (bsp_abs_le_four ha) (bsp_abs_le_four hb)) ?_
  exact bt2m_qLe_of_qEq h8

/-- A product comparison from comparisons of the factors. -/
theorem bsp_qMul_le_mul {a a' b b' : RatV3} (h1 : qLe a a') (h2 : qLe b b')
    (h3 : qLe qZero a') (h4 : qLe qZero b) : qLe (qMul a b) (qMul a' b') :=
  bt2_qLe_trans (bt2m_qLe_mul_right (a := a) (b := a') (c := b) h1 h4)
    (bt2m_qLe_mul_left (a := b) (b := b') (c := a') h2 h3)

/-- Powers are monotone in a non-negative base. -/
theorem bsp_pow_mono {x y : RatV3} (hx : qLe qZero x) (h : qLe x y) (M : Nat) :
    qLe (bsp_pow x M) (bsp_pow y M) := by
  induction M with
  | zero => exact bt2n_qLe_refl qOne
  | succ M ih =>
      show qLe (qMul (bsp_pow x M) x) (qMul (bsp_pow y M) y)
      exact bsp_qMul_le_mul (a := bsp_pow x M) (a' := bsp_pow y M) (b := x) (b' := y)
        ih h (bsp_pow_nonneg y (bt2_qLe_trans hx h) M) hx

/-- The absolute diagonal at degree M is dominated by 8^M/M!. -/
theorem bsp_absdiag_le_eterm (a b : RatV3) (M : Nat)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (M - u)) (M + 1)) (bsp_eterm M) := by
  have hexp := bsp_exp_coeff (qAbs a) (qAbs b) M
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hexp) ?_
  exact bt2m_qLe_mul_right (bsp_pow_mono (bt2n_qLe_add_nonneg (qAbs a) (qAbs b)
    (bt3a_qLe_qZero_qAbs a) (bt3a_qLe_qZero_qAbs b)) hab M)
    (bt2m_qLe_of_lt (bt3t_invFact_pos M))

/-- A corner of absolute-value terms with a dominating family. -/
theorem bsp_corner_abs_le (U V : Nat -> Nat -> RatV3) (n : Nat)
    (h : forall j l, qEq (qAbs (U j l)) (V j l)) :
    qLe (qAbs (bsp_corner U n)) (bsp_corner V n) := by
  refine bt2_qLe_trans (bt3a_qSum_abs (fun j => qSum (fun i => U j (n - j + i)) j) n) ?_
  refine bt3a_qSum_le _ _ n (fun j hj => ?_)
  refine bt2_qLe_trans (bt3a_qSum_abs (fun i => U j (n - j + i)) j) ?_
  exact bt3a_qSum_le _ _ j (fun i hi => bt2m_qLe_of_qEq (h j (n - j + i)))

/-- The corner of the cosine convolution is dominated by the sum of absolute diagonals. -/
theorem bsp_cornCC_le (a b : RatV3) (n : Nat) :
    qLe (qAbs (bsp_cornCC a b n))
      (qSum (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) - u))
        (2 * (n + i) + 1)) (n - 1)) := by
  have hA : qLe (qAbs (bsp_cornCC a b n))
      (bsp_corner (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l)) n) :=
    bsp_corner_abs_le (fun j l => qMul (bt3CosTerm j a) (bt3CosTerm l b))
      (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l)) n
      (fun j l => bsp_qAbs_cosTerm_prod j l a b)
  refine bt2_qLe_trans hA ?_
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_corner_swap
    (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l)) n)) ?_
  refine bt3a_qSum_le _ _ (n - 1) (fun i hi => ?_)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qSum_congr (n := n - 1 - i)
    (f := fun k => bsp_mono (qAbs a) (qAbs b) (2 * (i + 1 + k)) (2 * (n - 1 - k)))
    (g := fun k => bsp_mono (qAbs a) (qAbs b) (2 * ((i + 1) + k)) (2 * (n + i) - 2 * ((i + 1) + k)))
    (fun k hk => bsp_mono_congr (qAbs a) (qAbs b) (by omega) (by omega)))) ?_
  exact bsp_cls0 a b (n + i) (i + 1) (n - 1 - i) (by omega)

/-- The corner of the sine-sine convolution is dominated by the sum of absolute diagonals. -/
theorem bsp_cornSS_le (a b : RatV3) (n : Nat) :
    qLe (qAbs (bsp_cornSS a b n))
      (qSum (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i + 1) - u))
        (2 * (n + i + 1) + 1)) (n - 1)) := by
  have hA : qLe (qAbs (bsp_cornSS a b n))
      (bsp_corner (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l + 1)) n) :=
    bsp_corner_abs_le (fun j l => qMul (bt3SinTerm j a) (bt3SinTerm l b))
      (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l + 1)) n
      (fun j l => bsp_qAbs_sinTerm_prod j l a b)
  refine bt2_qLe_trans hA ?_
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_corner_swap
    (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l + 1)) n)) ?_
  refine bt3a_qSum_le _ _ (n - 1) (fun i hi => ?_)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qSum_congr (n := n - 1 - i)
    (f := fun k => bsp_mono (qAbs a) (qAbs b) (2 * (i + 1 + k) + 1) (2 * (n - 1 - k) + 1))
    (g := fun k => bsp_mono (qAbs a) (qAbs b) (2 * ((i + 1) + k) + 1)
      (2 * (n + i + 1) - (2 * ((i + 1) + k) + 1)))
    (fun k hk => bsp_mono_congr (qAbs a) (qAbs b) (by omega) (by omega)))) ?_
  exact bsp_cls1 a b (n + i + 1) (i + 1) (n - 1 - i) (by omega)

/-- The corner of the cos-sin convolution is dominated by the sum of absolute diagonals. -/
theorem bsp_cornCS_le (a b : RatV3) (n : Nat) :
    qLe (qAbs (bsp_cornCS a b n))
      (qSum (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) + 1 - u))
        (2 * (n + i) + 2)) (n - 1)) := by
  have hA : qLe (qAbs (bsp_cornCS a b n))
      (bsp_corner (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l + 1)) n) :=
    bsp_corner_abs_le (fun j l => qMul (bt3CosTerm j a) (bt3SinTerm l b))
      (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l + 1)) n
      (fun j l => bsp_qAbs_csTerm_prod j l a b)
  refine bt2_qLe_trans hA ?_
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_corner_swap
    (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j) (2 * l + 1)) n)) ?_
  refine bt3a_qSum_le _ _ (n - 1) (fun i hi => ?_)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qSum_congr (n := n - 1 - i)
    (f := fun k => bsp_mono (qAbs a) (qAbs b) (2 * (i + 1 + k)) (2 * (n - 1 - k) + 1))
    (g := fun k => bsp_mono (qAbs a) (qAbs b) (2 * ((i + 1) + k))
      (2 * (n + i) + 1 - 2 * ((i + 1) + k)))
    (fun k hk => bsp_mono_congr (qAbs a) (qAbs b) (by omega) (by omega)))) ?_
  exact bsp_cls2 a b (n + i) (i + 1) (n - 1 - i) (by omega)

/-- The corner of the sin-cos convolution is dominated by the sum of absolute diagonals. -/
theorem bsp_cornSC_le (a b : RatV3) (n : Nat) :
    qLe (qAbs (bsp_cornSC a b n))
      (qSum (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) + 1 - u))
        (2 * (n + i) + 2)) (n - 1)) := by
  have hA : qLe (qAbs (bsp_cornSC a b n))
      (bsp_corner (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l)) n) :=
    bsp_corner_abs_le (fun j l => qMul (bt3SinTerm j a) (bt3CosTerm l b))
      (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l)) n
      (fun j l => bsp_qAbs_scTerm_prod j l a b)
  refine bt2_qLe_trans hA ?_
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_corner_swap
    (fun j l => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * l)) n)) ?_
  refine bt3a_qSum_le _ _ (n - 1) (fun i hi => ?_)
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qSum_congr (n := n - 1 - i)
    (f := fun k => bsp_mono (qAbs a) (qAbs b) (2 * (i + 1 + k) + 1) (2 * (n - 1 - k)))
    (g := fun k => bsp_mono (qAbs a) (qAbs b) (2 * ((i + 1) + k) + 1)
      (2 * (n + i) + 1 - (2 * ((i + 1) + k) + 1)))
    (fun k hk => bsp_mono_congr (qAbs a) (qAbs b) (by omega) (by omega)))) ?_
  exact bsp_cls3 a b (n + i) (i + 1) (n - 1 - i) (by omega)


/-! ---------------------------------------------------------------------------
11.  The geometric tails of the residue, and the assembly of the angle-addition
     identity from the corner bounds of section 10.

     The corner bounds of section 10 leave, for the corner of side n = K + 1, one
     absolute diagonal per total degree 2(n + i), 2(n + i) + 1 or 2(n + i) + 2.  Each
     diagonal is dominated by its own summand 8^m/m! (bsp_absdiag_le_eterm), and all
     of those summands sit inside the single residue sum bsp_err (2 n): they are the
     even class, the odd class, and the even class shifted by one.  The parity split
     bsp_qSum_odd exhibits the classes and bsp_qSum_prefix_le / bsp_qSum_block_le
     dominate them by the whole sum.  No geometric estimate is needed here: the crude
     count of the summands is already inside the bound.
--------------------------------------------------------------------------- -/

/-- The summand 8^m/m! depends on its index only up to equality of the indices. -/
theorem bsp_eterm_congr {m m' : Nat} (h : m = m') : qEq (bsp_eterm m) (bsp_eterm m') := by
  rw [h]

/-- The residue bound depends on its degree only up to equality. -/
theorem bsp_err_congr {L L' : Nat} (h : L = L') : qEq (bsp_err L) (bsp_err L') := by
  rw [h]

/-- The absolute value of a difference is bounded by the sum of the absolute values. -/
theorem bsp_qAbs_sub_le (X Y : RatV3) :
    qLe (qAbs (qSub X Y)) (qAdd (qAbs X) (qAbs Y)) :=
  bt2_qLe_trans (bt3a_qAbs_add X (qNeg Y))
    (bt2m_v_qLe_add2 (bt2n_qLe_refl (qAbs X))
      (bt2m_qLe_of_qEq (bt3a_qAbs_neg Y)))

/-- The absolute value of a three-term difference is bounded by the three absolute values. -/
theorem bsp_qAbs_sub3 (X Y Z : RatV3) :
    qLe (qAbs (qSub (qSub X Y) Z)) (qAdd (qAdd (qAbs X) (qAbs Y)) (qAbs Z)) :=
  bt2_qLe_trans (bsp_qAbs_sub_le (qSub X Y) Z)
    (bt2m_v_qLe_add2 (bsp_qAbs_sub_le X Y) (bt2n_qLe_refl (qAbs Z)))

/-- The first summand of the residue bound is dominated by the whole bound, for r >= 1. -/
theorem bsp_eterm_le_err (r : Nat) (hr : 1 <= r) : qLe (bsp_eterm (2 * r)) (bsp_err (2 * r)) := by
  have hg : qEq (bsp_eterm (2 * r)) (qSum (fun k => bsp_eterm (2 * r + (0 + k))) 1) :=
    bt2_qEq_symm (bsp_qSum_one (fun k => bsp_eterm (2 * r + (0 + k))))
  refine bt2_qLe_trans (bt2m_qLe_of_qEq hg) ?_
  show qLe (qSum (fun k => bsp_eterm (2 * r + (0 + k))) 1)
    (qSum (fun i => bsp_eterm (2 * r + i)) (2 * r - 1))
  exact bsp_qSum_block_le (fun i => bsp_eterm (2 * r + i)) (fun i => bsp_eterm_nonneg (2 * r + i))
    0 1 (2 * r - 1) (by omega)

/-- The even class of the residue sum is dominated by the whole bound. -/
theorem bsp_even_class_le_err (m : Nat) :
    qLe (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1)) (bsp_err (2 * (m + 1))) := by
  have hsplit : qEq (qSum (fun i => bsp_eterm (2 * m + 2 + i)) (2 * m + 1))
      (qAdd (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1))
        (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m)) :=
    bsp_qSum_odd (fun i => bsp_eterm (2 * m + 2 + i)) m
  show qLe (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1))
    (qSum (fun i => bsp_eterm (2 * m + 2 + i)) (2 * m + 1))
  refine bt2_qLe_trans (bt2m_qLe_self_add
    (a := qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1))
    (d := qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m)
    (bsp_qSum_nonneg _ m (fun i => bsp_eterm_nonneg _))) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hsplit)

/-- The odd class of the residue sum is dominated by the whole bound. -/
theorem bsp_odd_class_le_err (m : Nat) :
    qLe (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m) (bsp_err (2 * (m + 1))) := by
  have hsplit : qEq (qSum (fun i => bsp_eterm (2 * m + 2 + i)) (2 * m + 1))
      (qAdd (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1))
        (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m)) :=
    bsp_qSum_odd (fun i => bsp_eterm (2 * m + 2 + i)) m
  show qLe (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m)
    (qSum (fun i => bsp_eterm (2 * m + 2 + i)) (2 * m + 1))
  refine bt2_qLe_trans (bt2n_qLe_add_nonneg_left
    (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) (m + 1))
    (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m)
    (bsp_qSum_nonneg _ (m + 1) (fun i => bsp_eterm_nonneg _))) ?_
  exact bt2m_qLe_of_qEq (bt2_qEq_symm hsplit)

/-- The even-indexed tail of the residue sum is inside the bound. -/
theorem bsp_tail0 (n : Nat) :
    qLe (qSum (fun i => bsp_eterm (2 * (n + i))) (n - 1)) (bsp_err (2 * n)) := by
  cases n with
  | zero => exact bt3a_qLe_refl qZero
  | succ m =>
      show qLe (qSum (fun i => bsp_eterm (2 * (m + 1 + i))) m) (bsp_err (2 * (m + 1)))
      have hcongr : qEq (qSum (fun i => bsp_eterm (2 * (m + 1 + i))) m)
          (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * i)) m) :=
        bsp_qSum_congr (n := m) (f := fun i => bsp_eterm (2 * (m + 1 + i)))
          (g := fun i => bsp_eterm (2 * m + 2 + 2 * i))
          (fun i _ => bsp_eterm_congr (by omega))
      refine bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) ?_
      refine bt2_qLe_trans (bsp_qSum_prefix_le (fun i => bsp_eterm (2 * m + 2 + 2 * i))
        (fun i => bsp_eterm_nonneg _) m (m + 1) (by omega)) ?_
      exact bsp_even_class_le_err m

/-- The odd-indexed tail of the residue sum is inside the bound. -/
theorem bsp_tail1 (n : Nat) :
    qLe (qSum (fun i => bsp_eterm (2 * (n + i) + 1)) (n - 1)) (bsp_err (2 * n)) := by
  cases n with
  | zero => exact bt3a_qLe_refl qZero
  | succ m =>
      show qLe (qSum (fun i => bsp_eterm (2 * (m + 1 + i) + 1)) m) (bsp_err (2 * (m + 1)))
      have hcongr : qEq (qSum (fun i => bsp_eterm (2 * (m + 1 + i) + 1)) m)
          (qSum (fun i => bsp_eterm (2 * m + 2 + (2 * i + 1))) m) :=
        bsp_qSum_congr (n := m) (f := fun i => bsp_eterm (2 * (m + 1 + i) + 1))
          (g := fun i => bsp_eterm (2 * m + 2 + (2 * i + 1)))
          (fun i _ => bsp_eterm_congr (by omega))
      exact bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) (bsp_odd_class_le_err m)

/-- The even tail shifted by one is inside the bound. -/
theorem bsp_tail2 (n : Nat) :
    qLe (qSum (fun i => bsp_eterm (2 * (n + i + 1))) (n - 1)) (bsp_err (2 * n)) := by
  cases n with
  | zero => exact bt3a_qLe_refl qZero
  | succ m =>
      show qLe (qSum (fun i => bsp_eterm (2 * (m + 1 + i + 1))) m) (bsp_err (2 * (m + 1)))
      have hcongr : qEq (qSum (fun i => bsp_eterm (2 * (m + 1 + i + 1))) m)
          (qSum (fun i => bsp_eterm (2 * m + 2 + 2 * (1 + i))) m) :=
        bsp_qSum_congr (n := m) (f := fun i => bsp_eterm (2 * (m + 1 + i + 1)))
          (g := fun i => bsp_eterm (2 * m + 2 + 2 * (1 + i)))
          (fun i _ => bsp_eterm_congr (by omega))
      refine bt2_qLe_trans (bt2m_qLe_of_qEq hcongr) ?_
      refine bt2_qLe_trans (bsp_qSum_block_le (fun i => bsp_eterm (2 * m + 2 + 2 * i))
        (fun i => bsp_eterm_nonneg _) 1 m (m + 1) (by omega)) ?_
      exact bsp_even_class_le_err m

/-- The shifted sine-sine diagonal at degree 2r is inside the diagonal at 2r. -/
theorem bsp_ssDiag_le (a b : RatV3) (r : Nat) :
    qLe (qAbs (bsp_ssDiag a b r))
      (qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * r - u)) (2 * r + 1)) := by
  refine bt2_qLe_trans (bt3a_qSum_abs
    (fun j => qMul (bt3SinTerm j a) (bt3SinTerm (r - 1 - j) b)) r) ?_
  refine bt2_qLe_trans (bt3a_qSum_le
    (fun j => qAbs (qMul (bt3SinTerm j a) (bt3SinTerm (r - 1 - j) b)))
    (fun j => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * (r - 1 - j) + 1)) r
    (fun j _ => bt2m_qLe_of_qEq (bsp_qAbs_sinTerm_prod j (r - 1 - j) a b))) ?_
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qSum_congr (n := r)
    (f := fun j => bsp_mono (qAbs a) (qAbs b) (2 * j + 1) (2 * (r - 1 - j) + 1))
    (g := fun j => bsp_mono (qAbs a) (qAbs b) (2 * (0 + j) + 1) (2 * r - (2 * (0 + j) + 1)))
    (fun j _ => bsp_mono_congr (qAbs a) (qAbs b) (by omega) (by omega)))) ?_
  exact bsp_cls1 a b r 0 r (by omega)

/-- The corner of the cosine convolution is inside the residue bound. -/
theorem bsp_cornCC_err (a b : RatV3) (n : Nat)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (bsp_cornCC a b n)) (bsp_err (2 * n)) :=
  bt2_qLe_trans (bsp_cornCC_le a b n)
    (bt2_qLe_trans
      (bt3a_qSum_le
        (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) - u))
          (2 * (n + i) + 1))
        (fun i => bsp_eterm (2 * (n + i))) (n - 1)
        (fun i _ => bsp_absdiag_le_eterm a b (2 * (n + i)) hab))
      (bsp_tail0 n))

/-- The corner of the sine-sine convolution is inside the residue bound. -/
theorem bsp_cornSS_err (a b : RatV3) (n : Nat)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (bsp_cornSS a b n)) (bsp_err (2 * n)) :=
  bt2_qLe_trans (bsp_cornSS_le a b n)
    (bt2_qLe_trans
      (bt3a_qSum_le
        (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i + 1) - u))
          (2 * (n + i + 1) + 1))
        (fun i => bsp_eterm (2 * (n + i + 1))) (n - 1)
        (fun i _ => bsp_absdiag_le_eterm a b (2 * (n + i + 1)) hab))
      (bsp_tail2 n))

/-- The corner of the cos-sin convolution is inside the residue bound. -/
theorem bsp_cornCS_err (a b : RatV3) (n : Nat)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (bsp_cornCS a b n)) (bsp_err (2 * n)) :=
  bt2_qLe_trans (bsp_cornCS_le a b n)
    (bt2_qLe_trans
      (bt3a_qSum_le
        (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) + 1 - u))
          (2 * (n + i) + 2))
        (fun i => bsp_eterm (2 * (n + i) + 1)) (n - 1)
        (fun i _ => bsp_absdiag_le_eterm a b (2 * (n + i) + 1) hab))
      (bsp_tail1 n))

/-- The corner of the sin-cos convolution is inside the residue bound. -/
theorem bsp_cornSC_err (a b : RatV3) (n : Nat)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (bsp_cornSC a b n)) (bsp_err (2 * n)) :=
  bt2_qLe_trans (bsp_cornSC_le a b n)
    (bt2_qLe_trans
      (bt3a_qSum_le
        (fun i => qSum (fun u => bsp_mono (qAbs a) (qAbs b) u (2 * (n + i) + 1 - u))
          (2 * (n + i) + 2))
        (fun i => bsp_eterm (2 * (n + i) + 1)) (n - 1)
        (fun i _ => bsp_absdiag_le_eterm a b (2 * (n + i) + 1) hab))
      (bsp_tail1 n))

/-- Three copies of a share are three times the share. -/
theorem bsp_three_add (X : RatV3) :
    qEq (qAdd (qAdd X X) X) (qMul (bsp_qnat 3) X) :=
  bt2_qEq_trans (bt2_qAdd_congr_left (b := X) (bt2n_add_self X))
    (bt2_qEq_trans
      (bt2_qAdd_congr_right (a := qMul (qOfInt (2 : Int)) X)
        (bt2_qEq_symm (bt2m_v_one_mul X)))
      (bt2_qEq_trans
        (bt2_qEq_symm (bt2m_qAdd_mul (qOfInt (2 : Int)) qOne X))
        (bt2_qMul_congr_left (b := X)
          (by decide : qEq (qAdd (qOfInt (2 : Int)) qOne) (qOfInt (3 : Int))))))

/-- The cosine component of the error of the pair product obeys the residue bound. -/
theorem bsp_cos_err_bound (K : Nat) (a b : RatV3)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (qSub (bsp_cosprod K a b) (cosSum K (qAdd a b))))
      (qAdd (qAdd (bsp_err (2 * (K + 1))) (bsp_err (2 * (K + 1)))) (bsp_err (2 * (K + 1)))) := by
  have hcc : qLe (qAbs (bsp_cornCC a b (K + 1))) (bsp_err (2 * (K + 1))) :=
    bsp_cornCC_err a b (K + 1) hab
  have hss : qLe (qAbs (bsp_cornSS a b (K + 1))) (bsp_err (2 * (K + 1))) :=
    bsp_cornSS_err a b (K + 1) hab
  have hsd : qLe (qAbs (bsp_ssDiag a b (K + 1))) (bsp_err (2 * (K + 1))) :=
    bt2_qLe_trans (bsp_ssDiag_le a b (K + 1))
      (bt2_qLe_trans (bsp_absdiag_le_eterm a b (2 * (K + 1)) hab)
        (bsp_eterm_le_err (K + 1) (by omega)))
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr (bsp_cos_err K a b))) ?_
  refine bt2_qLe_trans (bsp_qAbs_sub3 (bsp_cornCC a b (K + 1)) (bsp_cornSS a b (K + 1))
    (bsp_ssDiag a b (K + 1))) ?_
  refine bt2_qLe_trans
    (bt2m_qLe_add_right
      (a := qAdd (qAbs (bsp_cornCC a b (K + 1))) (qAbs (bsp_cornSS a b (K + 1))))
      (b := qAdd (bsp_err (2 * (K + 1))) (bsp_err (2 * (K + 1))))
      (c := qAbs (bsp_ssDiag a b (K + 1)))
      (bt2m_v_qLe_add2 hcc hss)) ?_
  exact bt2m_qLe_add_left (c := qAdd (bsp_err (2 * (K + 1))) (bsp_err (2 * (K + 1)))) hsd

/-- The sine component of the error of the pair product obeys the residue bound. -/
theorem bsp_sin_err_bound (K : Nat) (a b : RatV3)
    (hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8)) :
    qLe (qAbs (qSub (bsp_sinprod K a b) (sinSum K (qAdd a b))))
      (qAdd (qAdd (bsp_err (2 * (K + 1))) (bsp_err (2 * (K + 1)))) (bsp_err (2 * (K + 1)))) := by
  have hcs : qLe (qAbs (bsp_cornCS a b (K + 1))) (bsp_err (2 * (K + 1))) :=
    bsp_cornCS_err a b (K + 1) hab
  have hsc : qLe (qAbs (bsp_cornSC a b (K + 1))) (bsp_err (2 * (K + 1))) :=
    bsp_cornSC_err a b (K + 1) hab
  refine bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_qAbs_congr (bsp_sin_err K a b))) ?_
  refine bt2_qLe_trans (bt3a_qAbs_add (bsp_cornCS a b (K + 1)) (bsp_cornSC a b (K + 1))) ?_
  refine bt2_qLe_trans (bt2m_v_qLe_add2 hcs hsc) ?_
  exact bt2m_qLe_of_le_of_add (bt2n_qLe_refl (qAdd (bsp_err (2 * (K + 1))) (bsp_err (2 * (K + 1)))))
    (bsp_err_nonneg (2 * (K + 1)))

/-- (f) The truncated angle-addition identity of the Gaussian-rational exponential: for
every positive share eps, from some order K on, the residue of the pair product
E_K(a) E_K(b) against E_K(a + b) is below eps in both components.

The bound is the honest one: the cosine component needs the two diagonal corners and the
shifted sine-sine diagonal (three residues), the sine component the two mixed corners. A
single residue bound bsp_err (2K+2) covers all of them (section 11), so both components are
below 3 bsp_err (2K+2); the tail bsp_err L is made small by taking L = 32 + 2N with
(3 * 2 * 8^16) * eps.den < 2^N. -/
theorem bsp_prod_near (a b : RatV3)
    (h16a : qLe (qMul a a) (qOfInt (16 : Int))) (h16b : qLe (qMul b b) (qOfInt (16 : Int)))
    (eps : RatV3) (heps : qLt qZero eps) :
    ∃ K, qLe (qAbs (qSub (bsp_cosprod K a b) (cosSum K (qAdd a b)))) eps ∧
         qLe (qAbs (qSub (bsp_sinprod K a b) (sinSum K (qAdd a b)))) eps := by
  have hab : qLe (qAdd (qAbs a) (qAbs b)) (bsp_qnat 8) := bsp_abs_sum_le_eight h16a h16b
  have hpos : (0 : Int) < eps.num := by
    have h' : (0 : Int) * ((eps.den : Nat) : Int) < eps.num * ((1 : Nat) : Int) := heps
    omega
  have hone : (1 : Int) <= eps.num := by omega
  obtain ⟨N, _hN1, hN2⟩ := bsp_two_pow_gt ((3 * (2 * 8 ^ 16)) * eps.den)
  have hBpos : 0 < bt3Fact 16 * 2 ^ (32 + 2 * N - 16) :=
    Nat.mul_pos (bt3Fact_pos 16) (Nat.pow_pos (by decide : 0 < 2))
  have hErr : qLe (bsp_err (2 * (15 + N + 1)))
      (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int) (bt3Fact 16 * 2 ^ (32 + 2 * N - 16)) hBpos) :=
    bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_err_congr (by omega)))
      (bsp_err_le (32 + 2 * N) (by omega))
  have hScale : qEq
      (qMul (bsp_qnat 3) (bt3Ratio ((2 * 8 ^ 16 : Nat) : Int)
        (bt3Fact 16 * 2 ^ (32 + 2 * N - 16)) hBpos))
      (bt3Ratio ((3 * (2 * 8 ^ 16) : Nat) : Int)
        (bt3Fact 16 * 2 ^ (32 + 2 * N - 16)) hBpos) :=
    bsp_ratio_scale 3 (2 * 8 ^ 16) (bt3Fact 16 * 2 ^ (32 + 2 * N - 16)) hBpos
  have hRlt : qLt (bt3Ratio ((3 * (2 * 8 ^ 16) : Nat) : Int)
      (bt3Fact 16 * 2 ^ (32 + 2 * N - 16)) hBpos) eps := by
    show ((3 * (2 * 8 ^ 16) : Nat) : Int) * ((eps.den : Nat) : Int)
      < eps.num * ((bt3Fact 16 * 2 ^ (32 + 2 * N - 16) : Nat) : Int)
    have hcast : ((3 * (2 * 8 ^ 16) : Nat) : Int) * ((eps.den : Nat) : Int)
        = (((3 * (2 * 8 ^ 16)) * eps.den : Nat) : Int) := by omega
    rw [hcast]
    have hBnat : 2 ^ N <= bt3Fact 16 * 2 ^ (32 + 2 * N - 16) := by
      rw [show 32 + 2 * N - 16 = 16 + 2 * N by omega]
      have hpow : 2 ^ N <= 2 ^ (16 + 2 * N) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hfac : 1 <= bt3Fact 16 := by decide
      have hmul := Nat.mul_le_mul_right (2 ^ (16 + 2 * N)) hfac
      rw [Nat.one_mul] at hmul
      exact Nat.le_trans hpow hmul
    have hB0 : (0 : Int) <= ((bt3Fact 16 * 2 ^ (32 + 2 * N - 16) : Nat) : Int) :=
      Int.natCast_nonneg _
    have hEps : ((bt3Fact 16 * 2 ^ (32 + 2 * N - 16) : Nat) : Int)
        <= eps.num * ((bt3Fact 16 * 2 ^ (32 + 2 * N - 16) : Nat) : Int) := by
      have hmul := Int.mul_le_mul_of_nonneg_right hone hB0
      rwa [Int.one_mul] at hmul
    exact Int.lt_of_lt_of_le (Int.ofNat_lt.mpr hN2)
      (Int.le_trans (Int.ofNat_le.mpr hBnat) hEps)
  have hThree : qLt (qMul (bsp_qnat 3) (bsp_err (2 * (15 + N + 1)))) eps :=
    bt2n_qLt_of_qLe_of_qLt _ _ _
      (bt2m_qLe_congr (bt2n_qEq_refl _) hScale
        (bt2m_qLe_mul_left hErr (bsp_qnat_nonneg 3))) hRlt
  refine ⟨15 + N, ?_, ?_⟩
  · exact bt2_qLe_trans (bsp_cos_err_bound (15 + N) a b hab)
      (bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_three_add (bsp_err (2 * (15 + N + 1)))))
        (bt2_qLe_of_lt hThree))
  · exact bt2_qLe_trans (bsp_sin_err_bound (15 + N) a b hab)
      (bt2_qLe_trans (bt2m_qLe_of_qEq (bsp_three_add (bsp_err (2 * (15 + N + 1)))))
        (bt2_qLe_of_lt hThree))


end Qubiticks
