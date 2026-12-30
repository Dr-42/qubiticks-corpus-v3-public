import Qubiticks.Era0.Strata1_Qubitic.QB0_Span_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Ext_Bits

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 11: the four sectors.

The last two statements of the tier, and both rest on one observation: a sector is
a statement about the sixteen coefficients of a generator combination, so what the
proofs need is the movement between the sixteen positions and the seven, three,
three and three positions of the four sectors.  That movement pads the sector
coefficients with zeros, and a zero-scaled generator contributes nothing, so the
padding is proved by collapsing the vanishing terms of the finite sum.

The spanning statement additionally needs the two sign tables: the sign the swap
conjugation and the sign the twist carry on each of the sixteen generators.  Each
table is decided once over the sixteen positions, and the sign of a whole
combination is then read off coordinate by coordinate.

Everything is exact and finite; no choice principle is used anywhere.
-/

namespace Qubiticks

namespace QB0

-- the weight table and the sixteen-term sums unfold wide, exactly as in part 10
set_option maxHeartbeats 2000000

/-! ### The two sign tables -/

/-- The sign the swap conjugation carries on the k-th generator: plus on the first
ten directions, minus on the last six. -/
def secS (k : Fin 16) : RatV3 := if k.val < 10 then sPlus else sMinus

/-- The sign the twist carries on the k-th generator: plus on the seven even
directions and on the three rotations, minus on the three boosts and the three
twist generators. -/
def secT (k : Fin 16) : RatV3 :=
  if k.val < 7 ∨ (10 ≤ k.val ∧ k.val < 13) then sPlus else sMinus

theorem secS_gen : ∀ j : Fin 16,
    mEqB (S_op (gen16 j)) (mScale (gOfRat (secS j)) (gen16 j)) = true := by decide

theorem secT_gen : ∀ j : Fin 16,
    mEqB (T_op (gen16 j)) (mScale (gOfRat (secT j)) (gen16 j)) = true := by decide

theorem secS_gen' (j : Fin 16) :
    mEq (S_op (gen16 j)) (mScale (gOfRat (secS j)) (gen16 j)) :=
  (mEqB_iff _ _).mp (secS_gen j)

theorem secT_gen' (j : Fin 16) :
    mEq (T_op (gen16 j)) (mScale (gOfRat (secT j)) (gen16 j)) :=
  (mEqB_iff _ _).mp (secT_gen j)

/-! ### The swap conjugation is linear -/

theorem qb0_S_op_add (A B : Mat4) : mEq (S_op (mAdd A B)) (mAdd (S_op A) (S_op B)) := by
  intro i j
  exact bt3_gEq_trans (bt3_Sop_apply (mAdd A B) i j)
    (bt3_gAdd_congr (bt3_gEq_symm (bt3_Sop_apply A i j))
      (bt3_gEq_symm (bt3_Sop_apply B i j)))

theorem qb0_S_op_scale (u : GaussianRat) (A : Mat4) :
    mEq (S_op (mScale u A)) (mScale u (S_op A)) := by
  intro i j
  exact bt3_gEq_trans (bt3_Sop_apply (mScale u A) i j)
    (bt3_gEq_symm (bt3_gMul_congr (bt3_gEq_refl _) (bt3_Sop_apply A i j)))

theorem qb0_S_op_zero : mEq (S_op (mZero 4)) (mZero 4) := by
  intro i j
  exact bt3_Sop_apply (mZero 4) i j

theorem qb0_S_op_congr {A B : Mat4} (h : mEq A B) : mEq (S_op A) (S_op B) := by
  intro i j
  exact bt3_gEq_trans (bt3_Sop_apply A i j)
    (bt3_gEq_trans (h (bt3_sw i) (bt3_sw j)) (bt3_gEq_symm (bt3_Sop_apply B i j)))

/-! ### Small share identities for the two sector signs -/

theorem gOfRat_congr {a b : RatV3} (h : qEq a b) : gEq (gOfRat a) (gOfRat b) :=
  ⟨h, qEq_refl qZero⟩

theorem gEq_gOfRat_mul (u v : RatV3) :
    gEq (gMul (gOfRat u) (gOfRat v)) (gOfRat (qMul u v)) := by
  refine ⟨?_, gMul_ofRat_imag u v⟩
  show qEq (qSub (qMul u v) (qMul qZero qZero)) (qMul u v)
  exact qAdd_zero_of_qEq (a := qMul u v) (b := qNeg (qMul qZero qZero)) (by decide)

theorem qEq_qMul_sPlus (x : RatV3) : qEq (qMul sPlus x) x :=
  bt2_qEq_trans (bt2_qMul_comm qOne x) (bt2_qMul_one x)

theorem qEq_qMul_sMinus (x : RatV3) : qEq (qMul sMinus x) (qNeg x) := by
  have h1 : (-1 : Int) * x.num = -x.num := by omega
  have h2 : (1 * x.den : Nat) = x.den := Nat.one_mul x.den
  show ((-1 : Int) * x.num) * (x.den : Int) = (-x.num) * ((1 * x.den : Nat) : Int)
  rw [h1, h2]

/-- A coefficient read through the plus sign as one eigenvalue and through the
minus sign as the opposite one vanishes. -/
theorem vanish_signs {x : RatV3} (h : qEq (qMul sMinus x) (qMul sPlus x)) :
    qEq x qZero := by
  refine bt3_qEq_neg_zero x ?_
  refine bt2_qEq_trans (bt2_qEq_symm (qEq_qMul_sPlus x)) ?_
  refine bt2_qEq_trans (bt2_qEq_symm h) ?_
  exact qEq_qMul_sMinus x

/-- The same reading in the other order. -/
theorem vanish_signs' {x : RatV3} (h : qEq (qMul sPlus x) (qMul sMinus x)) :
    qEq x qZero := by
  refine bt3_qEq_neg_zero x ?_
  refine bt2_qEq_trans (bt2_qEq_symm (qEq_qMul_sPlus x)) ?_
  refine bt2_qEq_trans h ?_
  exact qEq_qMul_sMinus x

/-! ### The padding of the sector coefficients with zeros -/

/-- The seven coefficients of the (+,+) sector, read at a generator position. -/
def padPP (c : Fin 7 → RatV3) (k : Fin 16) : RatV3 :=
  if h : k.val < 7 then c ⟨k.val, h⟩ else qZero

/-- The three coefficients of the (+,-) sector. -/
def padPM (c : Fin 3 → RatV3) (k : Fin 16) : RatV3 :=
  if h : 7 ≤ k.val ∧ k.val < 10 then c ⟨k.val - 7, by omega⟩ else qZero

/-- The three coefficients of the (-,+) sector. -/
def padMP (c : Fin 3 → RatV3) (k : Fin 16) : RatV3 :=
  if h : 10 ≤ k.val ∧ k.val < 13 then c ⟨k.val - 10, by omega⟩ else qZero

/-- The three coefficients of the (-,-) sector. -/
def padMM (c : Fin 3 → RatV3) (k : Fin 16) : RatV3 :=
  if h : 13 ≤ k.val then c ⟨k.val - 13, by omega⟩ else qZero

/-! ### One term of a generator combination, at a position -/

def gen16TermOf (d : Fin 16 → RatV3) (j : Nat) : Mat4 :=
  mScale (gOfRat (d (finOf j))) (gen16 (finOf j))

theorem gen16Comb_eq_of (d : Fin 16 → RatV3) :
    mEq (gen16Comb d) (mSum 4 ((fromTo 0 16).map (gen16TermOf d))) :=
  bt3_mEq_refl _

theorem gen16Comb_congr {a b : Fin 16 → RatV3} (h : ∀ k, qEq (a k) (b k)) :
    mEq (gen16Comb a) (gen16Comb b) :=
  gen16CombG_congr (fun k => gOfRat (a k)) (fun k => gOfRat (b k))
    (fun k => gOfRat_congr (h k))

/-! ### Positions, and the sums that split -/

/-- A map whose every value vanishes over an arithmetic range sums to zero. -/
theorem mSum_fromTo_zero (lo n : Nat) (F : Nat → Mat4)
    (h : ∀ j, lo ≤ j → j < lo + n → mEq (F j) (mZero 4)) :
    mEq (mSum 4 ((fromTo lo n).map F)) (mZero 4) := by
  induction n generalizing lo with
  | zero => intro i j; exact bt3_gEq_refl gZero
  | succ n ih =>
    intro i j
    have hhead : gEq (F lo i j) (mZero 4 i j) :=
      h lo (Nat.le_refl lo) (by omega) i j
    have htail : gEq (mSum 4 ((fromTo (lo + 1) n).map F) i j) (mZero 4 i j) :=
      (ih (lo + 1) (fun j h1 h2 => h j (by omega) (by omega))) i j
    exact bt3_gEq_trans (bt3_gAdd_congr hhead htail) (bt3_gAdd_zero_l gZero)

theorem mSum_append (L M : List Mat4) :
    mEq (mSum 4 (L ++ M)) (mAdd (mSum 4 L) (mSum 4 M)) := by
  induction L with
  | nil =>
    intro i j
    exact bt3_gEq_symm (bt3_gAdd_zero_l (mSum 4 M i j))
  | cons A rest ih =>
    intro i j
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) (ih i j))
      (bt3_gEq_symm (qb0_mAdd_assoc A (mSum 4 rest) (mSum 4 M) i j))

theorem mSum_zero_of_mem (L : List Mat4) (h : ∀ A, A ∈ L → mEq A (mZero 4)) :
    mEq (mSum 4 L) (mZero 4) := by
  induction L with
  | nil => intro i j; exact bt3_gEq_refl gZero
  | cons A rest ih =>
    intro i j
    exact bt3_gEq_trans
      (bt3_gAdd_congr (h A (List.Mem.head rest) i j)
        (ih (fun B hB => h B (List.Mem.tail A hB)) i j))
      (bt3_gAdd_zero_l gZero)

theorem mScale_zero_of_rat (r : RatV3) (h : qEq r qZero) (A : Mat4) :
    mEq (mScale (gOfRat r) A) (mZero 4) :=
  bt3_mEq_trans (qb0_mScale_congr (gOfRat_congr h) (bt3_mEq_refl A)) (mScale_gzero A)

/-! ### The padding reads zero outside its own range -/

theorem padPP_rat_zero (c : Fin 7 → RatV3) (j : Nat) (hlo : ¬ j < 7) (h16 : j < 16) :
    qEq (padPP c (finOf j)) qZero := by
  have hv : (finOf j).val = j := Nat.mod_eq_of_lt h16
  have hk : ¬ (finOf j).val < 7 := by rw [hv]; exact hlo
  show qEq (if h : (finOf j).val < 7 then c ⟨(finOf j).val, h⟩ else qZero) qZero
  rw [dite_eq_right hk]

theorem padPM_rat_zero (c : Fin 3 → RatV3) (j : Nat)
    (h : ¬ (7 ≤ j ∧ j < 10)) (h16 : j < 16) :
    qEq (padPM c (finOf j)) qZero := by
  have hv : (finOf j).val = j := Nat.mod_eq_of_lt h16
  have hk : ¬ (7 ≤ (finOf j).val ∧ (finOf j).val < 10) := by
    intro hc
    have h1 : 7 ≤ j := by rw [← hv]; exact hc.1
    have h2 : j < 10 := by rw [← hv]; exact hc.2
    exact h ⟨h1, h2⟩
  show qEq (if hh : 7 ≤ (finOf j).val ∧ (finOf j).val < 10
    then c ⟨(finOf j).val - 7, by omega⟩ else qZero) qZero
  rw [dite_eq_right hk]

theorem padMP_rat_zero (c : Fin 3 → RatV3) (j : Nat)
    (h : ¬ (10 ≤ j ∧ j < 13)) (h16 : j < 16) :
    qEq (padMP c (finOf j)) qZero := by
  have hv : (finOf j).val = j := Nat.mod_eq_of_lt h16
  have hk : ¬ (10 ≤ (finOf j).val ∧ (finOf j).val < 13) := by
    intro hc
    have h1 : 10 ≤ j := by rw [← hv]; exact hc.1
    have h2 : j < 13 := by rw [← hv]; exact hc.2
    exact h ⟨h1, h2⟩
  show qEq (if hh : 10 ≤ (finOf j).val ∧ (finOf j).val < 13
    then c ⟨(finOf j).val - 10, by omega⟩ else qZero) qZero
  rw [dite_eq_right hk]

theorem padMM_rat_zero (c : Fin 3 → RatV3) (j : Nat) (hlo : ¬ 13 ≤ j) (h16 : j < 16) :
    qEq (padMM c (finOf j)) qZero := by
  have hv : (finOf j).val = j := Nat.mod_eq_of_lt h16
  have hk : ¬ 13 ≤ (finOf j).val := by rw [hv]; exact hlo
  show qEq (if h : 13 ≤ (finOf j).val then c ⟨(finOf j).val - 13, by omega⟩ else qZero) qZero
  rw [dite_eq_right hk]

/-! ### The padding reads the coefficient at its own position -/

theorem padPP_at (c : Fin 7 → RatV3) (i : Fin 7) :
    qEq (padPP c ⟨i.val, by omega⟩) (c i) := by
  have hk : (⟨i.val, by omega⟩ : Fin 16).val < 7 := i.isLt
  show qEq (if h : (⟨i.val, by omega⟩ : Fin 16).val < 7
    then c ⟨(⟨i.val, by omega⟩ : Fin 16).val, h⟩ else qZero) (c i)
  rw [dite_eq_left hk]

theorem padPM_at (c : Fin 3 → RatV3) (i : Fin 3) :
    qEq (padPM c ⟨i.val + 7, by omega⟩) (c i) := by
  have h1 : 7 ≤ (⟨i.val + 7, by omega⟩ : Fin 16).val := by show 7 ≤ i.val + 7; omega
  have h2 : (⟨i.val + 7, by omega⟩ : Fin 16).val < 10 := by show i.val + 7 < 10; omega
  show qEq (if hh : 7 ≤ (⟨i.val + 7, by omega⟩ : Fin 16).val
      ∧ (⟨i.val + 7, by omega⟩ : Fin 16).val < 10
    then c ⟨(⟨i.val + 7, by omega⟩ : Fin 16).val - 7, by omega⟩ else qZero) (c i)
  rw [dite_eq_left (show 7 ≤ (⟨i.val + 7, by omega⟩ : Fin 16).val
      ∧ (⟨i.val + 7, by omega⟩ : Fin 16).val < 10 from ⟨h1, h2⟩)]
  exact qEq_refl (c i)

theorem padMP_at (c : Fin 3 → RatV3) (i : Fin 3) :
    qEq (padMP c ⟨i.val + 10, by omega⟩) (c i) := by
  have h1 : 10 ≤ (⟨i.val + 10, by omega⟩ : Fin 16).val := by show 10 ≤ i.val + 10; omega
  have h2 : (⟨i.val + 10, by omega⟩ : Fin 16).val < 13 := by show i.val + 10 < 13; omega
  show qEq (if hh : 10 ≤ (⟨i.val + 10, by omega⟩ : Fin 16).val
      ∧ (⟨i.val + 10, by omega⟩ : Fin 16).val < 13
    then c ⟨(⟨i.val + 10, by omega⟩ : Fin 16).val - 10, by omega⟩ else qZero) (c i)
  rw [dite_eq_left (show 10 ≤ (⟨i.val + 10, by omega⟩ : Fin 16).val
      ∧ (⟨i.val + 10, by omega⟩ : Fin 16).val < 13 from ⟨h1, h2⟩)]
  exact qEq_refl (c i)

theorem padMM_at (c : Fin 3 → RatV3) (i : Fin 3) :
    qEq (padMM c ⟨i.val + 13, by omega⟩) (c i) := by
  have hk : 13 ≤ (⟨i.val + 13, by omega⟩ : Fin 16).val := by show 13 ≤ i.val + 13; omega
  show qEq (if h : 13 ≤ (⟨i.val + 13, by omega⟩ : Fin 16).val
    then c ⟨(⟨i.val + 13, by omega⟩ : Fin 16).val - 13, by omega⟩ else qZero) (c i)
  rw [dite_eq_left hk]
  exact qEq_refl (c i)

/-! ### The four combinations, as position lists -/

theorem ppComb_eq (c : Fin 7 → RatV3) :
    mEq (ppComb c) (mSum 4 ((fromTo 0 7).map (gen16TermOf (padPP c)))) :=
  bt3_mEq_refl _

theorem pmComb_eq (c : Fin 3 → RatV3) :
    mEq (pmComb c) (mSum 4 ((fromTo 7 3).map (gen16TermOf (padPM c)))) :=
  bt3_mEq_refl _

theorem mpComb_eq (c : Fin 3 → RatV3) :
    mEq (mpComb c) (mSum 4 ((fromTo 10 3).map (gen16TermOf (padMP c)))) :=
  bt3_mEq_refl _

theorem mmComb_eq (c : Fin 3 → RatV3) :
    mEq (mmComb c) (mSum 4 ((fromTo 13 3).map (gen16TermOf (padMM c)))) :=
  bt3_mEq_refl _
/-! ### The four padding identities -/

theorem padPP_comb (c : Fin 7 → RatV3) : mEq (ppComb c) (gen16Comb (padPP c)) := by
  have hz : mEq (mSum 4 ((fromTo 7 9).map (gen16TermOf (padPP c)))) (mZero 4) :=
    mSum_fromTo_zero 7 9 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padPP_rat_zero c j (by omega) (by omega)) _)
  refine bt3_mEq_symm ?_
  refine bt3_mEq_trans (gen16Comb_eq_of (padPP c)) ?_
  refine bt3_mEq_trans
    (mSum_append ((fromTo 0 7).map (gen16TermOf (padPP c)))
      ((fromTo 7 9).map (gen16TermOf (padPP c)))) ?_
  refine bt3_mEq_trans (qb0_mAdd_congr (bt3_mEq_symm (ppComb_eq c)) hz) ?_
  exact qb0_mAdd_m_zero (ppComb c)

theorem padPM_comb (c : Fin 3 → RatV3) : mEq (pmComb c) (gen16Comb (padPM c)) := by
  have hz1 : mEq (mSum 4 ((fromTo 0 7).map (gen16TermOf (padPM c)))) (mZero 4) :=
    mSum_fromTo_zero 0 7 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padPM_rat_zero c j (fun hc => by omega) (by omega)) _)
  have hz2 : mEq (mSum 4 ((fromTo 10 6).map (gen16TermOf (padPM c)))) (mZero 4) :=
    mSum_fromTo_zero 10 6 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padPM_rat_zero c j (fun hc => by omega) (by omega)) _)
  refine bt3_mEq_symm ?_
  refine bt3_mEq_trans (gen16Comb_eq_of (padPM c)) ?_
  refine bt3_mEq_trans
    (mSum_append ((fromTo 0 7).map (gen16TermOf (padPM c)))
      (((fromTo 7 3).map (gen16TermOf (padPM c)))
        ++ ((fromTo 10 6).map (gen16TermOf (padPM c))))) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr (bt3_mEq_refl _)
      (mSum_append ((fromTo 7 3).map (gen16TermOf (padPM c)))
        ((fromTo 10 6).map (gen16TermOf (padPM c))))) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr hz1 (qb0_mAdd_congr (bt3_mEq_symm (pmComb_eq c)) hz2)) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr (bt3_mEq_refl _) (qb0_mAdd_m_zero (pmComb c))) ?_
  exact qb0_mAdd_zero_m (pmComb c)

theorem padMP_comb (c : Fin 3 → RatV3) : mEq (mpComb c) (gen16Comb (padMP c)) := by
  have hz1 : mEq (mSum 4 ((fromTo 0 10).map (gen16TermOf (padMP c)))) (mZero 4) :=
    mSum_fromTo_zero 0 10 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padMP_rat_zero c j (fun hc => by omega) (by omega)) _)
  have hz2 : mEq (mSum 4 ((fromTo 13 3).map (gen16TermOf (padMP c)))) (mZero 4) :=
    mSum_fromTo_zero 13 3 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padMP_rat_zero c j (fun hc => by omega) (by omega)) _)
  refine bt3_mEq_symm ?_
  refine bt3_mEq_trans (gen16Comb_eq_of (padMP c)) ?_
  refine bt3_mEq_trans
    (mSum_append ((fromTo 0 10).map (gen16TermOf (padMP c)))
      (((fromTo 10 3).map (gen16TermOf (padMP c)))
        ++ ((fromTo 13 3).map (gen16TermOf (padMP c))))) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr (bt3_mEq_refl _)
      (mSum_append ((fromTo 10 3).map (gen16TermOf (padMP c)))
        ((fromTo 13 3).map (gen16TermOf (padMP c))))) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr hz1 (qb0_mAdd_congr (bt3_mEq_symm (mpComb_eq c)) hz2)) ?_
  refine bt3_mEq_trans
    (qb0_mAdd_congr (bt3_mEq_refl _) (qb0_mAdd_m_zero (mpComb c))) ?_
  exact qb0_mAdd_zero_m (mpComb c)

theorem padMM_comb (c : Fin 3 → RatV3) : mEq (mmComb c) (gen16Comb (padMM c)) := by
  have hz : mEq (mSum 4 ((fromTo 0 13).map (gen16TermOf (padMM c)))) (mZero 4) :=
    mSum_fromTo_zero 0 13 _
      (fun j h1 h2 => mScale_zero_of_rat _ (padMM_rat_zero c j (by omega) (by omega)) _)
  refine bt3_mEq_symm ?_
  refine bt3_mEq_trans (gen16Comb_eq_of (padMM c)) ?_
  refine bt3_mEq_trans
    (mSum_append ((fromTo 0 13).map (gen16TermOf (padMM c)))
      ((fromTo 13 3).map (gen16TermOf (padMM c)))) ?_
  refine bt3_mEq_trans (qb0_mAdd_congr hz (bt3_mEq_symm (mmComb_eq c))) ?_
  exact qb0_mAdd_zero_m (mmComb c)

/-! ### A coordinate of a linear image of a combination -/

theorem coord_op_comb (Op : Mat4 → Mat4) (sec : Fin 16 → RatV3)
    (had : ∀ A B : Mat4, mEq (Op (mAdd A B)) (mAdd (Op A) (Op B)))
    (hsc : ∀ (u : GaussianRat) (A : Mat4), mEq (Op (mScale u A)) (mScale u (Op A)))
    (hze : mEq (Op (mZero 4)) (mZero 4))
    (hgen : ∀ j : Fin 16, mEq (Op (gen16 j)) (mScale (gOfRat (sec j)) (gen16 j)))
    (c : Fin 16 → RatV3) (k : Fin 16) :
    gEq (genCoordG k (Op (gen16Comb c))) (gOfRat (qMul (sec k) (c k))) := by
  have hOpSum : ∀ L : List Mat4, mEq (Op (mSum 4 L)) (mSum 4 (L.map Op)) := by
    intro L
    induction L with
    | nil => exact hze
    | cons A rest ih =>
      exact bt3_mEq_trans (had A (mSum 4 rest)) (qb0_mAdd_congr (bt3_mEq_refl _) ih)
  have hLa : (((fromTo 0 16).map (gen16TermOf c)).map Op).map (genCoordG k)
      = ((fromTo 0 16).map (gen16TermOf c)).map (fun A => genCoordG k (Op A)) :=
    listMapMapG ((fromTo 0 16).map (gen16TermOf c)) Op (genCoordG k)
  have hL : ((fromTo 0 16).map (gen16TermOf c)).map (fun A => genCoordG k (Op A))
      = (fromTo 0 16).map (fun j => genCoordG k (Op (gen16TermOf c j))) :=
    listMapMapG (fromTo 0 16) (gen16TermOf c) (fun A => genCoordG k (Op A))
  have e1 : gEq (genCoordG k (Op (gen16Comb c)))
      (gSum ((fromTo 0 16).map (fun j => genCoordG k (Op (gen16TermOf c j))))) := by
    refine bt3_gEq_trans (genCoordG_congr k (hOpSum ((fromTo 0 16).map (gen16TermOf c)))) ?_
    refine bt3_gEq_trans
      (genCoordG_mSum k (((fromTo 0 16).map (gen16TermOf c)).map Op)) ?_
    rw [hLa, hL]
    exact bt3_gEq_refl _
  have e2 : gEq (gSum ((fromTo 0 16).map (fun j => genCoordG k (Op (gen16TermOf c j)))))
      (gSum ((fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j)))
        (genCoordG k (Op (gen16 (finOf j))))))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun j _ => bt3_gEq_trans
        (genCoordG_congr k (hsc (gOfRat (c (finOf j))) (gen16 (finOf j))))
        (genCoordG_scale k (gOfRat (c (finOf j))) (Op (gen16 (finOf j)))))
  have e3 : gEq (gSum ((fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j)))
        (genCoordG k (Op (gen16 (finOf j)))))))
      (gSum ((fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j)))
        (gMul (gOfRat (sec (finOf j))) (if k = finOf j then gOne else gZero))))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun j _ => bt3_gMul_congr (bt3_gEq_refl _)
        (bt3_gEq_trans (genCoordG_congr k (hgen (finOf j)))
          (bt3_gEq_trans (genCoordG_scale k (gOfRat (sec (finOf j))) (gen16 (finOf j)))
            (bt3_gMul_congr (bt3_gEq_refl _) (genCoordG_biorth k (finOf j))))))
  have h4 : gEq (gSum ((fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j)))
        (gMul (gOfRat (sec (finOf j))) (if k = finOf j then gOne else gZero)))))
      (gMul (gOfRat (c (finOf k.val)))
        (gMul (gOfRat (sec (finOf k.val))) (if k = finOf k.val then gOne else gZero))) :=
    gSum_fromTo_delta 16 0 k.val _ (Nat.zero_le k.val) k.isLt
      (fun j _ hj2 hjk => by
        have hne : k ≠ finOf j := by
          intro hcontra
          have hv : j % 16 = k.val := by
            have hh := congrArg Fin.val hcontra
            simpa [finOf] using hh.symm
          exact hjk (by rw [Nat.mod_eq_of_lt hj2] at hv; exact hv)
        rw [ite_eq_right hne]
        exact bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_zero_r _))
          (bt3_gMul_zero_r _))
  have h5 : gEq (gMul (gOfRat (c (finOf k.val)))
        (gMul (gOfRat (sec (finOf k.val))) (if k = finOf k.val then gOne else gZero)))
      (gOfRat (qMul (sec k) (c k))) := by
    have hf : finOf k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hf, ite_eq_left rfl]
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (bt3_gMul_one_r _)) ?_
    refine bt3_gEq_trans (gEq_gOfRat_mul (c k) (sec k)) ?_
    exact gOfRat_congr (bt2_qMul_comm (c k) (sec k))
  exact bt3_gEq_trans e1 (bt3_gEq_trans e2 (bt3_gEq_trans e3 (bt3_gEq_trans h4 h5)))

theorem coord_S_op (c : Fin 16 → RatV3) (k : Fin 16) :
    gEq (genCoordG k (S_op (gen16Comb c))) (gOfRat (qMul (secS k) (c k))) :=
  coord_op_comb S_op secS qb0_S_op_add qb0_S_op_scale qb0_S_op_zero secS_gen' c k

theorem coord_T_op (c : Fin 16 → RatV3) (k : Fin 16) :
    gEq (genCoordG k (T_op (gen16Comb c))) (gOfRat (qMul (secT k) (c k))) :=
  coord_op_comb T_op secT qb0_T_op_add qb0_T_op_scale qb0_T_op_zero secT_gen' c k

/-- Inside a sector every coefficient is read once through the sector sign and
once through the eigenvalue, so the two readings agree. -/
theorem coord_pair (X : Mat4) (s t : RatV3) (c : Fin 16 → RatV3) (k : Fin 16)
    (hX : mEq X (gen16Comb c))
    (hS : mEq (S_op X) (mScale (gOfRat s) X))
    (hT : mEq (T_op X) (mScale (gOfRat t) X)) :
    qEq (qMul (secS k) (c k)) (qMul s (c k)) ∧
    qEq (qMul (secT k) (c k)) (qMul t (c k)) := by
  have hXc : gEq (genCoordG k X) (gOfRat (c k)) :=
    bt3_gEq_trans (genCoordG_congr k hX) (genCoordG_comb c k)
  constructor
  · have e1 : gEq (genCoordG k (S_op X)) (gOfRat (qMul (secS k) (c k))) :=
      bt3_gEq_trans (genCoordG_congr k (qb0_S_op_congr hX)) (coord_S_op c k)
    have e2 : gEq (genCoordG k (mScale (gOfRat s) X)) (gOfRat (qMul s (c k))) :=
      bt3_gEq_trans (genCoordG_scale k (gOfRat s) X)
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hXc) (gEq_gOfRat_mul s (c k)))
    exact bt2_qEq_trans (bt2_qEq_symm e1.1) (bt2_qEq_trans (genCoordG_congr k hS).1 e2.1)
  · have e1 : gEq (genCoordG k (T_op X)) (gOfRat (qMul (secT k) (c k))) :=
      bt3_gEq_trans (genCoordG_congr k (qb0_T_op_congr hX)) (coord_T_op c k)
    have e2 : gEq (genCoordG k (mScale (gOfRat t) X)) (gOfRat (qMul t (c k))) :=
      bt3_gEq_trans (genCoordG_scale k (gOfRat t) X)
        (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) hXc) (gEq_gOfRat_mul t (c k)))
    exact bt2_qEq_trans (bt2_qEq_symm e1.1) (bt2_qEq_trans (genCoordG_congr k hT).1 e2.1)

/-! ### The four spanning sets are independent -/

theorem T_QB_0_1_sector_indep : T_QB_0_1_sector_indep_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro (c : Fin 7 → RatV3) hc (k : Fin 7)
    have h2 : mEq (gen16Comb (padPP c)) (mZero 4) :=
      bt3_mEq_trans (bt3_mEq_symm (padPP_comb c)) hc
    have h3 : qEq (padPP c ⟨k.val, by omega⟩) qZero :=
      T_QB_0_1_generator_indep (padPP c) h2 (⟨k.val, by omega⟩ : Fin 16)
    exact bt2_qEq_trans (bt2_qEq_symm (padPP_at c k)) h3
  · intro (c : Fin 3 → RatV3) hc (k : Fin 3)
    have h2 : mEq (gen16Comb (padPM c)) (mZero 4) :=
      bt3_mEq_trans (bt3_mEq_symm (padPM_comb c)) hc
    have h3 : qEq (padPM c ⟨k.val + 7, by omega⟩) qZero :=
      T_QB_0_1_generator_indep (padPM c) h2 (⟨k.val + 7, by omega⟩ : Fin 16)
    exact bt2_qEq_trans (bt2_qEq_symm (padPM_at c k)) h3
  · intro (c : Fin 3 → RatV3) hc (k : Fin 3)
    have h2 : mEq (gen16Comb (padMP c)) (mZero 4) :=
      bt3_mEq_trans (bt3_mEq_symm (padMP_comb c)) hc
    have h3 : qEq (padMP c ⟨k.val + 10, by omega⟩) qZero :=
      T_QB_0_1_generator_indep (padMP c) h2 (⟨k.val + 10, by omega⟩ : Fin 16)
    exact bt2_qEq_trans (bt2_qEq_symm (padMP_at c k)) h3
  · intro (c : Fin 3 → RatV3) hc (k : Fin 3)
    have h2 : mEq (gen16Comb (padMM c)) (mZero 4) :=
      bt3_mEq_trans (bt3_mEq_symm (padMM_comb c)) hc
    have h3 : qEq (padMM c ⟨k.val + 13, by omega⟩) qZero :=
      T_QB_0_1_generator_indep (padMM c) h2 (⟨k.val + 13, by omega⟩ : Fin 16)
    exact bt2_qEq_trans (bt2_qEq_symm (padMM_at c k)) h3

/-! ### Each sector is the span of its own generators -/

theorem sector_span_pp :
    ∀ X : Mat4, E_pp X → ∃ c : Fin ppDim → RatV3, mEq X (ppComb c) := by
  intro X hX
  obtain ⟨hherm, hS, hT⟩ := hX
  obtain ⟨c, hc⟩ : ∃ d : Fin 16 → RatV3, mEq X (gen16Comb d) :=
    T_QB_0_1_generator_span X hherm
  have hz : ∀ k : Fin 16, ¬ k.val < 7 → qEq (c k) qZero := by
    intro k hk
    have hpair := coord_pair X sPlus sPlus c k hc hS hT
    by_cases h10 : k.val < 10
    · have htk : secT k = sMinus := by
        show (if k.val < 7 ∨ (10 ≤ k.val ∧ k.val < 13) then sPlus else sMinus) = sMinus
        rw [ite_eq_right (by omega)]
      have h2 : qEq (qMul sMinus (c k)) (qMul sPlus (c k)) := by
        rw [← htk]
        exact hpair.2
      exact vanish_signs h2
    · have hsk : secS k = sMinus := by
        show (if k.val < 10 then sPlus else sMinus) = sMinus
        rw [ite_eq_right h10]
      have h2 : qEq (qMul sMinus (c k)) (qMul sPlus (c k)) := by
        rw [← hsk]
        exact hpair.1
      exact vanish_signs h2
  refine ⟨fun (i : Fin 7) => c ⟨i.val, by omega⟩, ?_⟩
  have hpad : ∀ k : Fin 16, qEq (c k) (padPP (fun (i : Fin 7) => c ⟨i.val, by omega⟩) k) := by
    intro k
    by_cases hk : k.val < 7
    · have hpk : padPP (fun (i : Fin 7) => c ⟨i.val, by omega⟩) k = c k := by
        show (if h : k.val < 7 then (fun (i : Fin 7) => c ⟨i.val, by omega⟩) ⟨k.val, h⟩ else qZero)
          = c k
        rw [dite_eq_left hk]
      exact hpk.symm ▸ qEq_refl (c k)
    · have hpk : padPP (fun (i : Fin 7) => c ⟨i.val, by omega⟩) k = qZero := dite_eq_right hk
      exact hpk.symm ▸ hz k hk
  exact bt3_mEq_trans hc (bt3_mEq_trans (gen16Comb_congr hpad)
    (bt3_mEq_symm (padPP_comb (fun (i : Fin 7) => c ⟨i.val, by omega⟩))))
theorem sector_span_pm :
    ∀ X : Mat4, E_pm X → ∃ c : Fin pmDim → RatV3, mEq X (pmComb c) := by
  intro X hX
  obtain ⟨hherm, hS, hT⟩ := hX
  obtain ⟨c, hc⟩ : ∃ d : Fin 16 → RatV3, mEq X (gen16Comb d) :=
    T_QB_0_1_generator_span X hherm
  have hz : ∀ k : Fin 16, ¬ (7 ≤ k.val ∧ k.val < 10) → qEq (c k) qZero := by
    intro k hk
    have hpair := coord_pair X sPlus sMinus c k hc hS hT
    by_cases h7 : k.val < 7
    · have htk : secT k = sPlus := by
        show (if k.val < 7 ∨ (10 ≤ k.val ∧ k.val < 13) then sPlus else sMinus) = sPlus
        rw [ite_eq_left (Or.inl h7)]
      have h2 : qEq (qMul sPlus (c k)) (qMul sMinus (c k)) := by
        rw [← htk]
        exact hpair.2
      exact vanish_signs' h2
    · have hsk : secS k = sMinus := by
        show (if k.val < 10 then sPlus else sMinus) = sMinus
        refine ite_eq_right ?_
        intro hlt
        exact hk ⟨by omega, hlt⟩
      have h2 : qEq (qMul sMinus (c k)) (qMul sPlus (c k)) := by
        rw [← hsk]
        exact hpair.1
      exact vanish_signs h2
  refine ⟨fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩, ?_⟩
  have hpad : ∀ k : Fin 16,
      qEq (c k) (padPM (fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩) k) := by
    intro k
    by_cases hk : 7 ≤ k.val ∧ k.val < 10
    · have hpk : padPM (fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩) k = c k := by
        show (if h : 7 ≤ k.val ∧ k.val < 10
          then (fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩) ⟨k.val - 7, by omega⟩ else qZero) = c k
        rw [dite_eq_left hk]
        show c ⟨(k.val - 7) + 7, by omega⟩ = c k
        exact congrArg c (Fin.ext (by show (k.val - 7) + 7 = k.val; omega))
      exact hpk.symm ▸ qEq_refl (c k)
    · have hpk : padPM (fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩) k = qZero := dite_eq_right hk
      exact hpk.symm ▸ hz k hk
  exact bt3_mEq_trans hc (bt3_mEq_trans (gen16Comb_congr hpad)
    (bt3_mEq_symm (padPM_comb (fun (i : Fin 3) => c ⟨i.val + 7, by omega⟩))))
theorem sector_span_mp :
    ∀ X : Mat4, E_mp X → ∃ c : Fin mpDim → RatV3, mEq X (mpComb c) := by
  intro X hX
  obtain ⟨hherm, hS, hT⟩ := hX
  obtain ⟨c, hc⟩ : ∃ d : Fin 16 → RatV3, mEq X (gen16Comb d) :=
    T_QB_0_1_generator_span X hherm
  have hz : ∀ k : Fin 16, ¬ (10 ≤ k.val ∧ k.val < 13) → qEq (c k) qZero := by
    intro k hk
    have hpair := coord_pair X sMinus sPlus c k hc hS hT
    by_cases h10 : k.val < 10
    · have hsk : secS k = sPlus := by
        show (if k.val < 10 then sPlus else sMinus) = sPlus
        rw [ite_eq_left h10]
      have h2 : qEq (qMul sPlus (c k)) (qMul sMinus (c k)) := by
        rw [← hsk]
        exact hpair.1
      exact vanish_signs' h2
    · have htk : secT k = sMinus := by
        show (if k.val < 7 ∨ (10 ≤ k.val ∧ k.val < 13) then sPlus else sMinus) = sMinus
        refine ite_eq_right ?_
        intro hlt
        rcases hlt with h1 | h1
        · omega
        · exact hk h1
      have h2 : qEq (qMul sMinus (c k)) (qMul sPlus (c k)) := by
        rw [← htk]
        exact hpair.2
      exact vanish_signs h2
  refine ⟨fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩, ?_⟩
  have hpad : ∀ k : Fin 16,
      qEq (c k) (padMP (fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩) k) := by
    intro k
    by_cases hk : 10 ≤ k.val ∧ k.val < 13
    · have hpk : padMP (fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩) k = c k := by
        show (if h : 10 ≤ k.val ∧ k.val < 13
          then (fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩) ⟨k.val - 10, by omega⟩ else qZero) = c k
        rw [dite_eq_left hk]
        show c ⟨(k.val - 10) + 10, by omega⟩ = c k
        exact congrArg c (Fin.ext (by show (k.val - 10) + 10 = k.val; omega))
      exact hpk.symm ▸ qEq_refl (c k)
    · have hpk : padMP (fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩) k = qZero := dite_eq_right hk
      exact hpk.symm ▸ hz k hk
  exact bt3_mEq_trans hc (bt3_mEq_trans (gen16Comb_congr hpad)
    (bt3_mEq_symm (padMP_comb (fun (i : Fin 3) => c ⟨i.val + 10, by omega⟩))))
theorem sector_span_mm :
    ∀ X : Mat4, E_mm X → ∃ c : Fin mmDim → RatV3, mEq X (mmComb c) := by
  intro X hX
  obtain ⟨hherm, hS, hT⟩ := hX
  obtain ⟨c, hc⟩ : ∃ d : Fin 16 → RatV3, mEq X (gen16Comb d) :=
    T_QB_0_1_generator_span X hherm
  have hz : ∀ k : Fin 16, ¬ 13 ≤ k.val → qEq (c k) qZero := by
    intro k hk
    have hpair := coord_pair X sMinus sMinus c k hc hS hT
    by_cases h10 : k.val < 10
    · have hsk : secS k = sPlus := by
        show (if k.val < 10 then sPlus else sMinus) = sPlus
        rw [ite_eq_left h10]
      have h2 : qEq (qMul sPlus (c k)) (qMul sMinus (c k)) := by
        rw [← hsk]
        exact hpair.1
      exact vanish_signs' h2
    · have htk : secT k = sPlus := by
        show (if k.val < 7 ∨ (10 ≤ k.val ∧ k.val < 13) then sPlus else sMinus) = sPlus
        exact ite_eq_left (Or.inr ⟨by omega, by omega⟩)
      have h2 : qEq (qMul sPlus (c k)) (qMul sMinus (c k)) := by
        rw [← htk]
        exact hpair.2
      exact vanish_signs' h2
  refine ⟨fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩, ?_⟩
  have hpad : ∀ k : Fin 16,
      qEq (c k) (padMM (fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩) k) := by
    intro k
    by_cases hk : 13 ≤ k.val
    · have hpk : padMM (fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩) k = c k := by
        show (if h : 13 ≤ k.val
          then (fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩) ⟨k.val - 13, by omega⟩ else qZero) = c k
        rw [dite_eq_left hk]
        show c ⟨(k.val - 13) + 13, by omega⟩ = c k
        exact congrArg c (Fin.ext (by show (k.val - 13) + 13 = k.val; omega))
      exact hpk.symm ▸ qEq_refl (c k)
    · have hpk : padMM (fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩) k = qZero := dite_eq_right hk
      exact hpk.symm ▸ hz k hk
  exact bt3_mEq_trans hc (bt3_mEq_trans (gen16Comb_congr hpad)
    (bt3_mEq_symm (padMM_comb (fun (i : Fin 3) => c ⟨i.val + 13, by omega⟩))))

theorem T_QB_0_1_sector_span : T_QB_0_1_sector_span_stmt :=
  ⟨sector_span_pp, sector_span_pm, sector_span_mp, sector_span_mm⟩

end QB0

end Qubiticks