import Qubiticks.Era0.Strata1_Qubitic.QB0_Twist_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3b_Ext_Span

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 12: the coordinates of a matrix.

The sixteen generators are a rational basis of the Hermitian pair algebra, but the
generators are symmetric or antisymmetric combinations of the pair operators, so a
coordinate is a small sum of trace coefficients rather than one of them.  This file
builds the coordinate functional as one uniform sixteen-term sum over a concrete
weight table, so its linearity holds once for all sixteen coordinates, and proves
the single identity it needs: a sixteen-term sum whose only surviving term is one
term is that term.

Everything is exact and finite; no choice principle is used anywhere.
-/

namespace Qubiticks

namespace QB0

-- The weight table is a chain of sixteen conditionals, so the definitional unfolding
-- of a coordinate is wide; the default budget is not enough for the linearity steps.
set_option maxHeartbeats 2000000

/-! ### A finite sum over a list of shares -/

def gSum : List GaussianRat → GaussianRat
  | [] => gZero
  | x :: xs => gAdd x (gSum xs)

/-- The list of the first n integers from m. -/
def fromTo (m : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => m :: fromTo (m + 1) n

theorem gSum_congr (L : List Nat) (f g : Nat → GaussianRat) (h : ∀ x ∈ L, gEq (f x) (g x)) :
    gEq (gSum (L.map f)) (gSum (L.map g)) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih =>
    exact bt3_gAdd_congr (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem gSum_congr_map (L : List GaussianRat) (f g : GaussianRat → GaussianRat)
    (h : ∀ x ∈ L, gEq (f x) (g x)) : gEq (gSum (L.map f)) (gSum (L.map g)) := by
  induction L with
  | nil => exact bt3_gEq_refl gZero
  | cons x xs ih =>
    exact bt3_gAdd_congr (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

/-- The sum of pointwise sums is the sum of the sums. -/
theorem gSum_add (L : List Nat) (f g : Nat → GaussianRat) :
    gEq (gSum (L.map (fun x => gAdd (f x) (g x))))
      (gAdd (gSum (L.map f)) (gSum (L.map g))) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gAdd_zero_l gZero)
  | cons x xs ih =>
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (qb0_gAdd_mid (f x) (g x) (gSum (xs.map f)) (gSum (xs.map g)))

/-- A scalar factors out of a sum. -/
theorem gSum_scale (c : GaussianRat) (L : List Nat) (f : Nat → GaussianRat) :
    gEq (gSum (L.map (fun x => gMul c (f x)))) (gMul c (gSum (L.map f))) := by
  induction L with
  | nil => exact bt3_gEq_symm (bt3_gMul_zero_r c)
  | cons x xs ih =>
    exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) ih)
      (bt3_gEq_symm (bt3_gMul_distrib_l c (f x) (gSum (xs.map f))))

/-- A sum of vanishing terms vanishes. -/
theorem gSum_fromTo_zero (n m : Nat) (f : Nat → GaussianRat)
    (h : ∀ j, m ≤ j → j < m + n → gEq (f j) gZero) :
    gEq (gSum ((fromTo m n).map f)) gZero := by
  induction n generalizing m with
  | zero => exact bt3_gEq_refl gZero
  | succ n ih =>
    exact bt3_gEq_trans
      (bt3_gAdd_congr (h m (Nat.le_refl m) (by omega))
        (ih (m + 1) (fun j hj hj2 => h j (by omega) (by omega))))
      (bt3_gAdd_zero_l gZero)

/-- A sum whose only surviving term is the k-th one is that term. -/
theorem gSum_fromTo_delta (n m k : Nat) (f : Nat → GaussianRat)
    (hk1 : m ≤ k) (hk2 : k < m + n)
    (h : ∀ j, m ≤ j → j < m + n → j ≠ k → gEq (f j) gZero) :
    gEq (gSum ((fromTo m n).map f)) (f k) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases hmk : m = k
    · subst hmk
      exact bt3_gEq_trans
        (bt3_gAdd_congr (bt3_gEq_refl _)
          (gSum_fromTo_zero n (m + 1) f
            (fun j hj hj2 => h j (by omega) (by omega) (by omega))))
        (bt3_gAdd_zero_r _)
    · have hk' : m + 1 ≤ k := by omega
      refine bt3_gEq_trans
        (bt3_gAdd_congr (h m (Nat.le_refl m) (by omega) hmk) (bt3_gEq_refl _)) ?_
      exact bt3_gEq_trans (bt3_gAdd_zero_l (gSum (((fromTo (m + 1) n).map f))))
        (ih (m + 1) hk' (by omega) (fun j hj hj2 hjk => h j (by omega) (by omega) hjk))

/-! ### The sixteen positions and the weight table -/

/-- The index of a position, reduced into the sixteens. -/
def finOf (j : Nat) : Fin 16 := ⟨j % 16, Nat.mod_lt _ (by decide)⟩

/-- The row of a position. -/
def idxMu (idx : Nat) : Fin 4 := ⟨idx / 4 % 4, Nat.mod_lt _ (by decide)⟩

/-- The column of a position. -/
def idxNu (idx : Nat) : Fin 4 := ⟨idx % 4, Nat.mod_lt _ (by decide)⟩

/-- The weight table: the coordinate of the k-th generator reads these pair
coefficients. -/
def genW (k : Nat) (idx : Nat) : RatV3 :=
  if k = 0 then (if idx = 0 then qOne else qZero)
  else if k = 1 then (if idx = 5 ∨ idx = 10 ∨ idx = 15 then qThird else qZero)
  else if k = 2 then (if idx = 5 then qOne else if idx = 15 then qNeg qOne else qZero)
  else if k = 3 then (if idx = 10 then qOne else if idx = 15 then qNeg qOne else qZero)
  else if k = 4 then (if idx = 6 ∨ idx = 9 then qOne else qZero)
  else if k = 5 then (if idx = 7 ∨ idx = 13 then qOne else qZero)
  else if k = 6 then (if idx = 11 ∨ idx = 14 then qOne else qZero)
  else if k = 7 then (if idx = 1 ∨ idx = 4 then qOne else qZero)
  else if k = 8 then (if idx = 2 ∨ idx = 8 then qOne else qZero)
  else if k = 9 then (if idx = 3 ∨ idx = 12 then qOne else qZero)
  else if k = 10 then (if idx = 11 then qOne else if idx = 14 then qNeg qOne else qZero)
  else if k = 11 then (if idx = 13 then qOne else if idx = 7 then qNeg qOne else qZero)
  else if k = 12 then (if idx = 6 then qOne else if idx = 9 then qNeg qOne else qZero)
  else if k = 13 then (if idx = 1 then qOne else if idx = 4 then qNeg qOne else qZero)
  else if k = 14 then (if idx = 2 then qOne else if idx = 8 then qNeg qOne else qZero)
  else (if idx = 3 then qOne else if idx = 12 then qNeg qOne else qZero)

/-- One term of the coordinate sum. -/
def genTerm (k : Fin 16) (X : Mat4) (idx : Nat) : GaussianRat :=
  gMul (gOfRat (genW k.val idx)) (pauliCoef X (idxMu idx) (idxNu idx))

/-- The k-th coordinate of a matrix: the weighted sum of its sixteen pair
coefficients. -/
def genCoordG (k : Fin 16) (X : Mat4) : GaussianRat :=
  gSum ((fromTo 0 16).map (genTerm k X))

theorem genTerm_congr (k : Fin 16) {A B : Mat4} (h : mEq A B) (idx : Nat) :
    gEq (genTerm k A idx) (genTerm k B idx) :=
  bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_congr h (idxMu idx) (idxNu idx))

theorem genTerm_add (k : Fin 16) (A B : Mat4) (idx : Nat) :
    gEq (genTerm k (mAdd A B) idx) (gAdd (genTerm k A idx) (genTerm k B idx)) :=
  bt3_gEq_trans
    (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_add A B (idxMu idx) (idxNu idx)))
    (bt3_gMul_distrib_l (gOfRat (genW k.val idx)) (pauliCoef A (idxMu idx) (idxNu idx))
      (pauliCoef B (idxMu idx) (idxNu idx)))

theorem genTerm_scale (k : Fin 16) (c : GaussianRat) (A : Mat4) (idx : Nat) :
    gEq (genTerm k (mScale c A) idx) (gMul c (genTerm k A idx)) :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_scale c A (idxMu idx) (idxNu idx)))
    (qb0_gMul_swap_assoc (gOfRat (genW k.val idx)) c (pauliCoef A (idxMu idx) (idxNu idx)))

theorem genTerm_zero (k : Fin 16) (idx : Nat) : gEq (genTerm k (mZero 4) idx) gZero :=
  bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (qb0_pauliCoef_zero (idxMu idx) (idxNu idx)))
    (bt3_gMul_zero_r _)

theorem genCoordG_congr (k : Fin 16) {A B : Mat4} (h : mEq A B) :
    gEq (genCoordG k A) (genCoordG k B) :=
  gSum_congr (fromTo 0 16) (genTerm k A) (genTerm k B)
    (fun idx _ => genTerm_congr k h idx)

theorem genCoordG_add (k : Fin 16) (A B : Mat4) :
    gEq (genCoordG k (mAdd A B)) (gAdd (genCoordG k A) (genCoordG k B)) :=
  bt3_gEq_trans
    (gSum_congr (fromTo 0 16) (genTerm k (mAdd A B))
      (fun idx => gAdd (genTerm k A idx) (genTerm k B idx))
      (fun idx _ => genTerm_add k A B idx))
    (gSum_add (fromTo 0 16) (genTerm k A) (genTerm k B))

theorem genCoordG_scale (k : Fin 16) (c : GaussianRat) (A : Mat4) :
    gEq (genCoordG k (mScale c A)) (gMul c (genCoordG k A)) :=
  bt3_gEq_trans
    (gSum_congr (fromTo 0 16) (genTerm k (mScale c A))
      (fun idx => gMul c (genTerm k A idx)) (fun idx _ => genTerm_scale k c A idx))
    (gSum_scale c (fromTo 0 16) (genTerm k A))

theorem genCoordG_zero (k : Fin 16) : gEq (genCoordG k (mZero 4)) gZero :=
  gSum_fromTo_zero 16 0 (genTerm k (mZero 4)) (fun j _ _ => genTerm_zero k j)

theorem genCoordG_mSum (k : Fin 16) (L : List Mat4) :
    gEq (genCoordG k (mSum 4 L)) (gSum (L.map (genCoordG k))) := by
  induction L with
  | nil => exact genCoordG_zero k
  | cons x xs ih =>
    exact bt3_gEq_trans (genCoordG_add k x (mSum 4 xs))
      (bt3_gAdd_congr (bt3_gEq_refl _) ih)

/-- The generator combination as an explicit list. -/
def gen16CombL (c : Fin 16 → RatV3) : List Mat4 :=
  (fromTo 0 16).map (fun j => mScale (gOfRat (c (finOf j))) (gen16 (finOf j)))

theorem gen16Comb_eq (c : Fin 16 → RatV3) : gen16Comb c = mSum 4 (gen16CombL c) := rfl

/-- Two nested maps are one map of the composite, into shares. -/
theorem listMapMapG {b c : Type} (L : List b) (f : b → Mat4) (g : Mat4 → c) :
    (L.map f).map g = L.map (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    show g (f x) :: (xs.map f).map g = g (f x) :: xs.map (fun y => g (f y))
    rw [ih]

/-- Two nested maps are one map of the composite. -/
theorem listMapMap {b : Type} (L : List b) (f : b → Mat4) (g : Mat4 → GaussianRat) :
    (L.map f).map g = L.map (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    show g (f x) :: (xs.map f).map g = g (f x) :: xs.map (fun y => g (f y))
    rw [ih]

/-! ### Biorthogonality and the extraction of a coordinate -/

/-- The sixteen coordinates are biorthogonal to the sixteen generators. -/
theorem genCoordG_biorth : ∀ k j : Fin 16,
    gEq (genCoordG k (gen16 j)) (if k = j then gOne else gZero) := by decide

theorem gen16CombL_eq (c : Fin 16 → RatV3) : gen16Comb c = mSum 4 (gen16CombL c) := rfl

/-- The list of coordinate terms of a generator combination. -/
def combCoords (c : Fin 16 → RatV3) (k : Fin 16) : List GaussianRat :=
  (fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j))) (genCoordG k (gen16 (finOf j))))

/-- The same list with the biorthogonality read off. -/
def combDelta (c : Fin 16 → RatV3) (k : Fin 16) : List GaussianRat :=
  (fromTo 0 16).map (fun j => gMul (gOfRat (c (finOf j))) (if k = finOf j then gOne else gZero))

theorem genCoordG_comb (c : Fin 16 → RatV3) (k : Fin 16) :
    gEq (genCoordG k (gen16Comb c)) (gOfRat (c k)) := by
  have hmap : (gen16CombL c).map (genCoordG k)
      = (fromTo 0 16).map
          (fun j => genCoordG k (mScale (gOfRat (c (finOf j))) (gen16 (finOf j)))) := by
    unfold gen16CombL
    exact listMapMap (fromTo 0 16)
      (fun j => mScale (gOfRat (c (finOf j))) (gen16 (finOf j))) (genCoordG k)
  have h1 : gEq (genCoordG k (gen16Comb c))
      (gSum ((fromTo 0 16).map
        (fun j => genCoordG k (mScale (gOfRat (c (finOf j))) (gen16 (finOf j)))))) := by
    rw [gen16CombL_eq]
    refine bt3_gEq_trans (genCoordG_mSum k (gen16CombL c)) ?_
    rw [hmap]
    exact bt3_gEq_refl _
  have h2 : gEq (gSum ((fromTo 0 16).map
        (fun j => genCoordG k (mScale (gOfRat (c (finOf j))) (gen16 (finOf j))))))
      (gSum ((fromTo 0 16).map
        (fun j => gMul (gOfRat (c (finOf j))) (genCoordG k (gen16 (finOf j)))))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun j _ => genCoordG_scale k (gOfRat (c (finOf j))) (gen16 (finOf j)))
  have h3 : gEq (gSum ((fromTo 0 16).map
        (fun j => gMul (gOfRat (c (finOf j))) (genCoordG k (gen16 (finOf j))))))
      (gSum ((fromTo 0 16).map
        (fun j => gMul (gOfRat (c (finOf j))) (if k = finOf j then gOne else gZero)))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun j _ => bt3_gMul_congr (bt3_gEq_refl _) (genCoordG_biorth k (finOf j)))
  have h4 : gEq (gSum ((fromTo 0 16).map
        (fun j => gMul (gOfRat (c (finOf j))) (if k = finOf j then gOne else gZero))))
      (gMul (gOfRat (c (finOf k.val))) (if k = finOf k.val then gOne else gZero)) :=
    gSum_fromTo_delta 16 0 k.val _
      (Nat.zero_le k.val) k.isLt
      (fun j _ hj2 hjk => by
        have hne : j % 16 = k.val → False := by
          intro hv
          exact hjk (by rw [Nat.mod_eq_of_lt hj2] at hv; exact hv)
        have hk : k ≠ finOf j := by
          intro hcontra
          have hv : j % 16 = k.val := by
            have hh := congrArg Fin.val hcontra
            simpa [finOf] using hh.symm
          exact hne hv
        rw [ite_eq_right hk]
        exact bt3_gMul_zero_r _)
  have h5 : gEq (gMul (gOfRat (c (finOf k.val))) (if k = finOf k.val then gOne else gZero))
      (gOfRat (c k)) := by
    have hf : finOf k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hf, ite_eq_left rfl]
    exact bt3_gMul_one_r _
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 (bt3_gEq_trans h4 h5)))

/-! ### The sixteen generators are independent -/

/-- A Hermitian generator reads one real coordinate. -/
theorem T_QB_0_1_generator_indep : T_QB_0_1_generator_indep_stmt := by
  intro c hc k
  have h1 : gEq (genCoordG k (gen16Comb c)) (genCoordG k (mZero 4)) := genCoordG_congr k hc
  have h2 : gEq (genCoordG k (mZero 4)) gZero := genCoordG_zero k
  have h3 : gEq (genCoordG k (gen16Comb c)) gZero := bt3_gEq_trans h1 h2
  exact (bt3_gEq_trans (bt3_gEq_symm (genCoordG_comb c k)) h3).1

/-! ### Every matrix is the sum of its own coordinates -/

theorem mScale_gzero (X : Mat4) : mEq (mScale gZero X) (mZero 4) :=
  fun i j => bt3_gMul_zero_l (X i j)

/-- The generator combination with Gaussian coefficients. -/
def gen16CombG (c : Fin 16 → GaussianRat) : Mat4 :=
  mSum 4 ((fromTo 0 16).map (fun j => mScale (c (finOf j)) (gen16 (finOf j))))

theorem gen16CombG_congr (a b : Fin 16 → GaussianRat) (h : ∀ k, gEq (a k) (b k)) :
    mEq (gen16CombG a) (gen16CombG b) :=
  qb0_mSum_map_congr (fromTo 0 16)
    (fun j => mScale (a (finOf j)) (gen16 (finOf j)))
    (fun j => mScale (b (finOf j)) (gen16 (finOf j)))
    (fun j => qb0_mScale_congr (h (finOf j)) (bt3_mEq_refl _))

theorem gen16CombG_add (a b : Fin 16 → GaussianRat) :
    mEq (gen16CombG (fun k => gAdd (a k) (b k))) (mAdd (gen16CombG a) (gen16CombG b)) :=
  bt3_mEq_trans
    (qb0_mSum_map_congr (fromTo 0 16)
      (fun j => mScale (gAdd (a (finOf j)) (b (finOf j))) (gen16 (finOf j)))
      (fun j => mAdd (mScale (a (finOf j)) (gen16 (finOf j)))
        (mScale (b (finOf j)) (gen16 (finOf j))))
      (fun j => qb0_mScale_distrib (a (finOf j)) (b (finOf j)) (gen16 (finOf j))))
    (qb0_mSum_map2_add (fromTo 0 16)
      (fun j => mScale (a (finOf j)) (gen16 (finOf j)))
      (fun j => mScale (b (finOf j)) (gen16 (finOf j))))

theorem gen16CombG_scale (c : GaussianRat) (a : Fin 16 → GaussianRat) :
    mEq (gen16CombG (fun k => gMul c (a k))) (mScale c (gen16CombG a)) := by
  refine bt3_mEq_trans (qb0_mSum_map_congr (fromTo 0 16)
    (fun j => mScale (gMul c (a (finOf j))) (gen16 (finOf j)))
    (fun j => mScale c (mScale (a (finOf j)) (gen16 (finOf j))))
    (fun j => qb0_mScale_assoc c (a (finOf j)) (gen16 (finOf j)))) ?_
  rw [← listMapMapG (fromTo 0 16)
    (fun j => mScale (a (finOf j)) (gen16 (finOf j))) (mScale c)]
  exact bt3_mEq_symm (bt3_mScale_mSum c _)

theorem gen16CombG_zero :
    mEq (gen16CombG (fun _ => gZero)) (mZero 4) :=
  qb0_mSum_map_zero (fromTo 0 16)
    (fun j => mScale (gZero) (gen16 (finOf j))) (fun _ => mScale_gzero _)

theorem genCombG_add (A B : Mat4) :
    mEq (gen16CombG (fun k => genCoordG k (mAdd A B)))
      (mAdd (gen16CombG (fun k => genCoordG k A)) (gen16CombG (fun k => genCoordG k B))) :=
  bt3_mEq_trans (gen16CombG_congr _ _ (fun k => genCoordG_add k A B))
    (gen16CombG_add (fun k => genCoordG k A) (fun k => genCoordG k B))

theorem genCombG_scale (c : GaussianRat) (A : Mat4) :
    mEq (gen16CombG (fun k => genCoordG k (mScale c A)))
      (mScale c (gen16CombG (fun k => genCoordG k A))) :=
  bt3_mEq_trans (gen16CombG_congr _ _ (fun k => genCoordG_scale k c A))
    (gen16CombG_scale c (fun k => genCoordG k A))

theorem genCombG_congr {A B : Mat4} (h : mEq A B) :
    mEq (gen16CombG (fun k => genCoordG k A)) (gen16CombG (fun k => genCoordG k B)) :=
  gen16CombG_congr _ _ (fun k => genCoordG_congr k h)

theorem genCombG_zero :
    mEq (gen16CombG (fun k => genCoordG k (mZero 4))) (mZero 4) :=
  bt3_mEq_trans (gen16CombG_congr _ _ (fun k => genCoordG_zero k)) gen16CombG_zero

/-- Every matrix is the combination of the generators with its own coordinates as
coefficients. -/
theorem gen_expand : ∀ X : Mat4, mEq X (gen16CombG (fun k => genCoordG k X)) :=
  lin_ext (L1 := fun X => X) (L2 := fun X => gen16CombG (fun k => genCoordG k X))
    qb0_id_congr genCombG_congr
    (fun A B => bt3_mEq_refl (mAdd A B)) genCombG_add
    (fun c A => bt3_mEq_refl (mScale c A)) genCombG_scale
    (bt3_mEq_refl (mZero 4)) genCombG_zero
    (by decide)

/-! ### The pair coefficients of a pair combination -/

/-- The pair combination as an explicit list. -/
def pCombL (c : Fin 4 → Fin 4 → RatV3) : List Mat4 :=
  (fromTo 0 16).map (fun idx => mScale (gOfRat (c (idxMu idx) (idxNu idx)))
    (P (idxMu idx) (idxNu idx)))

theorem pComb_eq (c : Fin 4 → Fin 4 → RatV3) : pComb c = mSum 4 (pCombL c) := rfl

theorem pauliCoef_mSum (mu nu : Fin 4) (L : List Mat4) :
    gEq (pauliCoef (mSum 4 L) mu nu) (gSum (L.map (fun A => pauliCoef A mu nu))) := by
  induction L with
  | nil =>
    show gEq (gMul gQuarter (tr4 (mMul (P mu nu) (mZero 4)))) gZero
    refine bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) ?_) (bt3_gMul_zero_r gQuarter)
    exact bt3_gEq_trans (qb0_mTr_congr (qb0_mMul_zero_r (P mu nu))) qb0_mTr_zero
  | cons x xs ih =>
    exact bt3_gEq_trans (qb0_pauliCoef_add x (mSum 4 xs) mu nu)
      (bt3_gAdd_congr (bt3_gEq_refl _) ih)

/-- The trace against a single pair operator reads one coefficient. -/
theorem pauliCoef_pair : ∀ al be mu nu : Fin 4,
    gEq (pauliCoef (P al be) mu nu) (if al = mu ∧ be = nu then gOne else gZero) := by
  decide

theorem idxMu_idxNu (mu nu : Fin 4) :
    idxMu (mu.val * 4 + nu.val) = mu ∧ idxNu (mu.val * 4 + nu.val) = nu := by
  constructor
  · exact Fin.ext (by show (mu.val * 4 + nu.val) / 4 % 4 = mu.val; omega)
  · exact Fin.ext (by show (mu.val * 4 + nu.val) % 4 = nu.val; omega)

theorem pauliCoef_pComb (c : Fin 4 → Fin 4 → RatV3) (mu nu : Fin 4) :
    gEq (pauliCoef (pComb c) mu nu) (gOfRat (c mu nu)) := by
  have h1 : gEq (pauliCoef (pComb c) mu nu)
      (gSum ((fromTo 0 16).map (fun idx =>
        pauliCoef (mScale (gOfRat (c (idxMu idx) (idxNu idx))) (P (idxMu idx) (idxNu idx)))
          mu nu))) := by
    rw [pComb_eq]
    exact pauliCoef_mSum mu nu (pCombL c)
  have h2 : gEq (gSum ((fromTo 0 16).map (fun idx =>
        pauliCoef (mScale (gOfRat (c (idxMu idx) (idxNu idx))) (P (idxMu idx) (idxNu idx)))
          mu nu)))
      (gSum ((fromTo 0 16).map (fun idx => gMul (gOfRat (c (idxMu idx) (idxNu idx)))
        (pauliCoef (P (idxMu idx) (idxNu idx)) mu nu)))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun idx _ => qb0_pauliCoef_scale (gOfRat (c (idxMu idx) (idxNu idx)))
        (P (idxMu idx) (idxNu idx)) mu nu)
  have h3 : gEq (gSum ((fromTo 0 16).map (fun idx => gMul (gOfRat (c (idxMu idx) (idxNu idx)))
        (pauliCoef (P (idxMu idx) (idxNu idx)) mu nu))))
      (gSum ((fromTo 0 16).map (fun idx => gMul (gOfRat (c (idxMu idx) (idxNu idx)))
        (if idxMu idx = mu ∧ idxNu idx = nu then gOne else gZero)))) :=
    gSum_congr (fromTo 0 16) _ _
      (fun idx _ => bt3_gMul_congr (bt3_gEq_refl _)
        (pauliCoef_pair (idxMu idx) (idxNu idx) mu nu))
  have h4 : gEq (gSum ((fromTo 0 16).map (fun idx => gMul (gOfRat (c (idxMu idx) (idxNu idx)))
        (if idxMu idx = mu ∧ idxNu idx = nu then gOne else gZero))))
      (gMul (gOfRat (c (idxMu (mu.val * 4 + nu.val)) (idxNu (mu.val * 4 + nu.val))))
        (if idxMu (mu.val * 4 + nu.val) = mu ∧ idxNu (mu.val * 4 + nu.val) = nu
          then gOne else gZero)) :=
    gSum_fromTo_delta 16 0 (mu.val * 4 + nu.val) _
      (Nat.zero_le _) (by omega)
      (fun j _ hj2 hjk => by
        have hne : ¬ (idxMu j = mu ∧ idxNu j = nu) := by
          intro hc
          apply hjk
          have hmu : j / 4 % 4 = mu.val := congrArg Fin.val hc.1
          have hnu : j % 4 = nu.val := congrArg Fin.val hc.2
          omega
        rw [ite_eq_right hne]
        exact bt3_gMul_zero_r _)
  have h5 : gEq (gMul (gOfRat (c (idxMu (mu.val * 4 + nu.val)) (idxNu (mu.val * 4 + nu.val))))
        (if idxMu (mu.val * 4 + nu.val) = mu ∧ idxNu (mu.val * 4 + nu.val) = nu
          then gOne else gZero)) (gOfRat (c mu nu)) := by
    obtain ⟨e1, e2⟩ := idxMu_idxNu mu nu
    rw [e1, e2]
    rw [ite_eq_left (show (mu = mu ∧ nu = nu) from ⟨rfl, rfl⟩)]
    exact bt3_gMul_one_r _
  exact bt3_gEq_trans h1 (bt3_gEq_trans h2 (bt3_gEq_trans h3 (bt3_gEq_trans h4 h5)))

/-! ### A sum of real shares is real, and the coordinates of a Hermitian matrix -/

set_option linter.unusedSimpArgs false in
theorem gMul_ofRat_imag (u v : RatV3) : qEq (gMul (gOfRat u) (gOfRat v)).2 qZero := by
  (simp only [gMul, gOfRat, qEq, qAdd, qMul, qSub, qNeg, qZero, Int.natCast_mul,
    Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
    Int.add_zero, Int.zero_add] <;> try omega)

theorem gEq_of_imag_zero {z : GaussianRat} (h : qEq z.2 qZero) : gEq z (gOfRat z.1) :=
  ⟨qEq_refl z.1, h⟩

theorem gSum_imag_zero (L : List Nat) (f : Nat → GaussianRat)
    (h : ∀ j, qEq (f j).2 qZero) : qEq (gSum (L.map f)).2 qZero := by
  induction L with
  | nil =>
    show qEq gZero.2 qZero
    exact by decide
  | cons x xs ih =>
    show qEq (qAdd (f x).2 (gSum (xs.map f)).2) qZero
    exact bt2_qEq_trans (bt3_qAdd_congr2 (h x) ih) (by decide)

theorem genTerm_imag_zero (k : Fin 16) (c : Fin 4 → Fin 4 → RatV3) (idx : Nat) :
    qEq (genTerm k (pComb c) idx).2 qZero := by
  have h1 : gEq (genTerm k (pComb c) idx)
      (gMul (gOfRat (genW k.val idx)) (gOfRat (c (idxMu idx) (idxNu idx)))) :=
    bt3_gMul_congr (bt3_gEq_refl _) (pauliCoef_pComb c (idxMu idx) (idxNu idx))
  exact bt2_qEq_trans h1.2 (gMul_ofRat_imag (genW k.val idx) (c (idxMu idx) (idxNu idx)))

theorem genCoordG_imag_zero (k : Fin 16) (c : Fin 4 → Fin 4 → RatV3) :
    qEq (genCoordG k (pComb c)).2 qZero :=
  gSum_imag_zero (fromTo 0 16) (genTerm k (pComb c))
    (fun idx => genTerm_imag_zero k c idx)

theorem gen16CombG_gOfRat (c : Fin 16 → RatV3) :
    gen16CombG (fun k => gOfRat (c k)) = gen16Comb c := rfl

theorem genCoords_real (A : Mat4) (d : Fin 4 → Fin 4 → RatV3) (hd : mEq A (pComb d)) :
    mEq (gen16CombG (fun k => genCoordG k A)) (gen16Comb (fun k => (genCoordG k A).1)) := by
  rw [← gen16CombG_gOfRat]
  exact gen16CombG_congr _ _ (fun k => gEq_of_imag_zero
    (bt2_qEq_trans (genCoordG_congr k hd).2 (genCoordG_imag_zero k d)))

/-- The sixteen generators span every Hermitian matrix over the rationals. -/
theorem T_QB_0_1_generator_span : T_QB_0_1_generator_span_stmt := by
  intro A hA
  obtain ⟨d, hd⟩ := T_BT_3_3_pauli_span A hA
  exact ⟨fun k => (genCoordG k A).1, bt3_mEq_trans (gen_expand A) (genCoords_real A d hd)⟩

theorem genW_zero_zero : gEq (gOfRat (genW 0 0)) gOne := by decide

theorem genCoordG_zero_coord (A : Mat4) (htr : gEq (tr4 A) gZero) :
    gEq (genCoordG 0 A) gZero := by
  have hbig : gEq (genCoordG 0 A) (genTerm 0 A 0) :=
    gSum_fromTo_delta 16 0 0 (genTerm 0 A) (Nat.zero_le 0) (by decide)
      (fun j _ _ hjk => by
        have hz : gEq (gOfRat (genW 0 j)) gZero := by
          show gEq (gOfRat (if (0 : Nat) = 0 then (if j = 0 then qOne else qZero) else qZero)) gZero
          rw [ite_eq_left rfl, ite_eq_right hjk]
          exact bt3_gEq_refl _
        exact bt3_gEq_trans (bt3_gMul_congr hz (bt3_gEq_refl _)) (bt3_gMul_zero_l _))
  have h0 : gEq (pauliCoef A 0 0) (gMul gQuarter (tr4 A)) :=
    bt3_gMul_congr (bt3_gEq_refl _)
      (qb0_mTr_congr (bt3_mEq_trans (qb0_mMul_congr qb0_E0_I4 (bt3_mEq_refl A))
        (qb0_mMul_I4_l A)))
  have hterm : gEq (genTerm 0 A 0) (gMul gQuarter (tr4 A)) :=
    bt3_gEq_trans (bt3_gMul_congr genW_zero_zero (bt3_gEq_refl _))
      (bt3_gEq_trans (bt3_gMul_one_l _) h0)
  exact bt3_gEq_trans hbig (bt3_gEq_trans hterm
    (bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) htr) (bt3_gMul_zero_r gQuarter)))

/-- The traceless part of the Hermitian algebra is spanned by the fifteen generators
other than the identity direction. -/
theorem T_QB_0_2_traceless : T_QB_0_2_traceless_stmt := by
  intro A hA htr
  obtain ⟨d, hd⟩ := T_BT_3_3_pauli_span A hA
  exact ⟨fun k => (genCoordG k A).1,
    (genCoordG_zero_coord A htr).1,
    bt3_mEq_trans (gen_expand A) (genCoords_real A d hd)⟩

end QB0

end Qubiticks