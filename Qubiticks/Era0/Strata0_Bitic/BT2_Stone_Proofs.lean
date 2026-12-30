import Qubiticks.Era0.Strata0_Bitic.BT2_Continuum_Spec

/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — PROOFS, module 1 of 4: the event ring and T.BT.2.1.

Pure move split of BT2_Continuum_Proofs.lean: no proof, statement, name or tactic was
changed.  This module is the base of the chain Stone -> Cut -> CutMul -> Complex and holds

  * the exclusive-or and membership-decision helpers of the two-element ring, the filter,
    list-intersection and fold machinery of the bounded events, and the parity fold;
  * the Stone-point helpers and the six T.BT.2.1 theorems (the one-point compactification
    of the quanta);
  * the rational toolkit over RatV3 — qEq/qLt/qAdd/qSub/qNeg/qMul congruence, order,
    midpoint and density — which the later modules use.

Axiom ceiling for this tier: {propext, Quot.sound}.
-/

namespace Qubiticks


-- ---------------------------------------------------------------------------
-- helpers: the exclusive-or of the two-element ring
-- ---------------------------------------------------------------------------

theorem bt2_xor_false (a : A2.Bit) : A2.xorBit a A2.zero = a := by
  cases a <;> rfl


theorem bt2_false_xor (a : A2.Bit) : A2.xorBit A2.zero a = a := by
  cases a <;> rfl


theorem bt2_xor_self (a : A2.Bit) : A2.xorBit a a = A2.zero := by
  cases a <;> rfl


theorem bt2_xor_comm (a b : A2.Bit) : A2.xorBit a b = A2.xorBit b a := by
  cases a <;> cases b <;> rfl


theorem bt2_xor_assoc (a b c : A2.Bit) :
    A2.xorBit (A2.xorBit a b) c = A2.xorBit a (A2.xorBit b c) := by
  cases a <;> cases b <;> cases c <;> rfl


theorem bt2_xor_rearrange (a b c : A2.Bit) :
    A2.xorBit a (A2.xorBit b c) = A2.xorBit b (A2.xorBit a c) := by
  cases a <;> cases b <;> cases c <;> rfl


theorem bt2_xor_cancel (a b : A2.Bit) : A2.xorBit (A2.xorBit a b) b = a := by
  cases a <;> cases b <;> rfl


theorem bt2_xor_eq_zero (a b : A2.Bit) (h : A2.xorBit a b = A2.zero) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h


theorem bt2_xor4 (a b c d : A2.Bit) :
    A2.xorBit (A2.xorBit a b) (A2.xorBit c d) =
      A2.xorBit (A2.xorBit a c) (A2.xorBit b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl


theorem bt2_and_one (a : A2.Bit) : (a && A2.one) = a := by
  cases a <;> rfl


theorem bt2_and_one_eq_zero (a : A2.Bit) (h : (a && A2.one) = A2.zero) : a = A2.zero := by
  cases a <;> first | rfl | exact Bool.noConfusion h


theorem bt2_xor_or (a b : A2.Bit) (h : (a && b) = A2.zero) :
    A2.xorBit a b = (a || b) := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h


theorem bt2_bit_eq_zero (a : A2.Bit) (h : ¬ a = A2.one) : a = A2.zero := by
  cases a with
  | false => rfl
  | true => exact absurd rfl h


-- ---------------------------------------------------------------------------
-- helpers: membership decisions on support lists
-- ---------------------------------------------------------------------------

theorem bt2_decide_mem_nil {Ω : Type} [DecidableEq Ω] (e : Ω) :
    decide (e ∈ ([] : List Ω)) = A2.zero := rfl


theorem bt2_decide_or (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  cases hp : decide p <;> cases hq : decide q <;> simp_all


theorem bt2_decide_mem_cons {Ω : Type} [DecidableEq Ω] (e a : Ω) (t : List Ω) :
    decide (e ∈ a :: t) = (decide (e = a) || decide (e ∈ t)) := by
  have hiff : (e ∈ a :: t) ↔ (e = a ∨ e ∈ t) := List.mem_cons
  have hdec : decide (e ∈ a :: t) = decide (e = a ∨ e ∈ t) := decide_eq_decide.mpr hiff
  rw [hdec, bt2_decide_or]


theorem bt2_decide_mem_append {Ω : Type} [DecidableEq Ω] (e : Ω) (S T : List Ω) :
    decide (e ∈ S ++ T) = (decide (e ∈ S) || decide (e ∈ T)) := by
  have hiff : (e ∈ S ++ T) ↔ (e ∈ S ∨ e ∈ T) := List.mem_append
  have hdec : decide (e ∈ S ++ T) = decide (e ∈ S ∨ e ∈ T) := decide_eq_decide.mpr hiff
  rw [hdec, bt2_decide_or]


theorem bt2_decide_congr {Ω : Type} [DecidableEq Ω] (S T : List Ω)
    (h : ∀ x, (x ∈ S ↔ x ∈ T)) : ∀ x, decide (x ∈ S) = decide (x ∈ T) := by
  intro x
  exact decide_eq_decide.mpr (h x)


theorem bt2_decide_eq_comm {Ω : Type} [DecidableEq Ω] (x y : Ω) :
    decide (x = y) = decide (y = x) :=
  decide_eq_decide.mpr eq_comm


theorem bt2_filter_eq_nil {Ω : Type} (p : Ω → Bool) (l : List Ω)
    (h : ∀ x, x ∈ l → p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : p a = false := h a (List.Mem.head t)
      have ht : t.filter p = [] := ih (fun x hx => h x (List.Mem.tail a hx))
      have hpa : ¬ p a = true := by rw [ha]; exact Bool.noConfusion
      rw [List.filter_cons_of_neg hpa]
      exact ht


theorem bt2_filter_self_nil {Ω : Type} [DecidableEq Ω] (l : List Ω) :
    l.filter (fun y => !decide (y ∈ l)) = [] := by
  refine bt2_filter_eq_nil (fun y => !decide (y ∈ l)) l ?_
  intro y hy
  have h : decide (y ∈ l) = A2.one := decide_eq_true_eq.mpr hy
  rw [h]
  rfl


theorem bt2_filter_of_mem_of_mem {Ω : Type} [DecidableEq Ω] (l : List Ω) (a : Ω) :
    l.filter (fun y => !decide (y ∈ a :: l)) = [] := by
  refine bt2_filter_eq_nil (fun y => !decide (y ∈ a :: l)) l ?_
  intro y hy
  have h : decide (y ∈ a :: l) = A2.one := decide_eq_true_eq.mpr (List.Mem.tail a hy)
  rw [h]
  rfl


theorem bt2_decide_mem_symmDiff {Ω : Type} [DecidableEq Ω] (e : Ω) (S T : List Ω) :
    decide (e ∈ listSymmDiff S T) =
      A2.xorBit (decide (e ∈ S)) (decide (e ∈ T)) := by
  unfold listSymmDiff
  rw [bt2_decide_mem_append]
  have hf : decide (e ∈ S.filter (fun x => !decide (x ∈ T))) =
      (decide (e ∈ S) && !decide (e ∈ T)) := by
    simp [List.mem_filter]
  have hg : decide (e ∈ T.filter (fun x => !decide (x ∈ S))) =
      (decide (e ∈ T) && !decide (e ∈ S)) := by
    simp [List.mem_filter]
  rw [hf, hg]
  unfold A2.xorBit
  cases hs : decide (e ∈ S) <;> cases ht : decide (e ∈ T) <;> rfl


theorem bt2_listInter_single {Ω : Type} [DecidableEq Ω] (x y : Ω) (hxy : x ≠ y) :
    listInter A2.zero A2.zero [x] [y] = [] := by
  have hx : decide (x ∈ ([y] : List Ω)) = A2.zero := by
    have hnot : ¬ (x ∈ ([y] : List Ω)) := by
      intro hmem
      exact hxy (by simpa using hmem)
    exact decide_eq_false_iff_not.mpr hnot
  show [x].filter (fun z => decide (z ∈ ([y] : List Ω))) = []
  refine bt2_filter_eq_nil (fun z => decide (z ∈ ([y] : List Ω))) [x] ?_
  intro z hz
  have hzx : z = x := by simpa using hz
  rw [hzx]
  exact hx


theorem bt2_filter_cons_true {Ω : Type} (p : Ω → Bool) (a : Ω) (t : List Ω)
    (h : p a = A2.one) : (a :: t).filter p = a :: t.filter p := by
  have h' : p a = true := h
  exact List.filter_cons_of_pos (p := p) (a := a) (l := t) h'


-- ---------------------------------------------------------------------------
-- helpers: the parity fold of the atom values along a support list
-- ---------------------------------------------------------------------------

/-- The parity of the atom values along a support list; a quantum that occurs
again later is not counted a second time, because toggling it twice restores the
event. -/
def bt2_fold {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) : List Ω → A2.Bit
  | [] => A2.zero
  | a :: t => A2.xorBit (m a && !decide (a ∈ t)) (bt2_fold m t)


theorem bt2_fold_cons {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) (a : Ω) (t : List Ω) :
    bt2_fold m (a :: t) =
      A2.xorBit (m a && !decide (a ∈ t)) (bt2_fold m t) := rfl


theorem bt2_fold_cons_mem {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) (a : Ω) (t : List Ω)
    (h : decide (a ∈ t) = A2.one) : bt2_fold m (a :: t) = bt2_fold m t := by
  rw [bt2_fold_cons]
  have h1 : (decide (a ∈ t)) = true := h
  have h2 : (!decide (a ∈ t)) = false := by rw [h1]; exact Bool.not_true
  rw [h2, Bool.and_false]
  exact bt2_false_xor (bt2_fold m t)


theorem bt2_fold_cons_not_mem {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) (a : Ω) (t : List Ω)
    (h : decide (a ∈ t) = A2.zero) :
    bt2_fold m (a :: t) = A2.xorBit (m a) (bt2_fold m t) := by
  rw [bt2_fold_cons]
  have h1 : (decide (a ∈ t)) = false := h
  have h2 : (!decide (a ∈ t)) = true := by rw [h1]; exact Bool.not_false
  rw [h2, Bool.and_true]


theorem bt2_fold_zero {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit)
    (h : ∀ x, m x = A2.zero) (S : List Ω) : bt2_fold m S = A2.zero := by
  induction S with
  | nil => rfl
  | cons a t ih =>
      by_cases hmem : decide (a ∈ t) = A2.one
      · rw [bt2_fold_cons_mem m a t hmem]
        exact ih
      · rw [bt2_fold_cons_not_mem m a t (bt2_bit_eq_zero _ hmem), h a, ih]
        exact bt2_xor_self A2.zero


theorem bt2_fold_exists {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) (S : List Ω)
    (h : bt2_fold m S = A2.one) : ∃ x, m x = A2.one := by
  induction S with
  | nil =>
      rw [show bt2_fold m ([] : List Ω) = A2.zero from rfl] at h
      exact Bool.noConfusion h
  | cons a t ih =>
      by_cases hmem : decide (a ∈ t) = A2.one
      · rw [bt2_fold_cons_mem m a t hmem] at h
        exact ih h
      · rw [bt2_fold_cons_not_mem m a t (bt2_bit_eq_zero _ hmem)] at h
        by_cases hm : m a = A2.one
        · exact ⟨a, hm⟩
        · rw [bt2_bit_eq_zero _ hm, bt2_false_xor] at h
          exact ih h


theorem bt2_m_eq_atom {Ω : Type} [DecidableEq Ω] (m : Ω → A2.Bit) (e : Ω)
    (he : m e = A2.one) (hpair : ∀ x y, x ≠ y → (m x && m y) = A2.zero) :
    ∀ x, m x = decide (x = e) := by
  intro x
  by_cases hx : x = e
  · rw [hx, he]
    exact (decide_eq_true_eq.mpr (rfl : e = e)).symm
  · have hz : (m x && m e) = A2.zero := hpair x e hx
    rw [he, bt2_and_one] at hz
    have hdec : decide (x = e) = A2.zero := decide_eq_false_iff_not.mpr hx
    rw [hz, hdec]


theorem bt2_fold_indicator {Ω : Type} [DecidableEq Ω] (e : Ω) (S : List Ω) :
    bt2_fold (fun x => decide (x = e)) S = decide (e ∈ S) := by
  induction S with
  | nil => rfl
  | cons a t ih =>
      by_cases hmem : decide (a ∈ t) = A2.one
      · have hat : a ∈ t := decide_eq_true_eq.mp hmem
        have hiff : (e ∈ a :: t) ↔ (e ∈ t) := by
          constructor
          · intro hx
            rcases List.mem_cons.mp hx with hxa | hxt
            · rw [hxa]; exact hat
            · exact hxt
          · intro hxt; exact List.Mem.tail a hxt
        rw [bt2_fold_cons_mem (fun x => decide (x = e)) a t hmem, ih]
        exact (decide_eq_decide.mpr hiff).symm
      · have hne : decide (a ∈ t) = A2.zero := bt2_bit_eq_zero _ hmem
        have hnot : ¬ (a ∈ t) := decide_eq_false_iff_not.mp hne
        rw [bt2_fold_cons_not_mem (fun x => decide (x = e)) a t hne, ih]
        have hp : (decide (a = e) && decide (e ∈ t)) = A2.zero := by
          by_cases h1 : decide (a = e) = A2.one
          · have hae : a = e := decide_eq_true_eq.mp h1
            have hq : decide (e ∈ t) = A2.zero := by
              refine decide_eq_false_iff_not.mpr ?_
              intro het
              exact hnot (by rw [hae]; exact het)
            rw [h1, hq]
            rfl
          · rw [bt2_bit_eq_zero _ h1]
            rfl
        rw [bt2_decide_mem_cons, bt2_decide_eq_comm e a, bt2_xor_or _ _ hp]


/-- A Stone point reads two lists with the same membership set alike: their
symmetric difference has empty support, and the symmetric difference of a point
with itself is the empty event. -/
theorem bt2_u_congr {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (cf : A2.Bit) (S T : List Ω)
    (h : ∀ x, decide (x ∈ S) = decide (x ∈ T)) : u ⟨cf, S⟩ = u ⟨cf, T⟩ := by
  have hS : S.filter (fun x => !decide (x ∈ T)) = [] := by
    refine bt2_filter_eq_nil (fun x => !decide (x ∈ T)) S ?_
    intro x hx
    have h1 : decide (x ∈ S) = A2.one := decide_eq_true_eq.mpr hx
    have h2 : decide (x ∈ T) = A2.one := by rw [← h x]; exact h1
    rw [h2]
    rfl
  have hT : T.filter (fun x => !decide (x ∈ S)) = [] := by
    refine bt2_filter_eq_nil (fun x => !decide (x ∈ S)) T ?_
    intro x hx
    have h1 : decide (x ∈ T) = A2.one := decide_eq_true_eq.mpr hx
    have h2 : decide (x ∈ S) = A2.one := by rw [h x]; exact h1
    rw [h2]
    rfl
  have hdiff : listSymmDiff S T = [] := by
    unfold listSymmDiff
    rw [hS, hT]
    rfl
  have hev : evSymmDiff (⟨cf, S⟩ : BoundedEvent Ω) ⟨cf, T⟩ = ⟨A2.zero, []⟩ := by
    show (⟨A2.xorBit cf cf, listSymmDiff S T⟩ : BoundedEvent Ω) = ⟨A2.zero, []⟩
    rw [bt2_xor_self, hdiff]
  have hone : u ⟨A2.zero, ([] : List Ω)⟩ = A2.zero := hu.1
  have hadd : u (evSymmDiff (⟨cf, S⟩ : BoundedEvent Ω) ⟨cf, T⟩) =
      A2.xorBit (u ⟨cf, S⟩) (u ⟨cf, T⟩) := hu.2.2.1 _ _
  rw [hev, hone] at hadd
  exact bt2_xor_eq_zero (u ⟨cf, S⟩) (u ⟨cf, T⟩) hadd.symm


/-- The value of a Stone point on an event is the value on the flat part (the
empty event or the whole event) exclusive-or'ed with the parity fold of its
singleton values. -/
theorem bt2_u_fold {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (cf : A2.Bit) (S : List Ω) :
    u ⟨cf, S⟩ = A2.xorBit (u ⟨cf, ([] : List Ω)⟩)
      (bt2_fold (fun x => u ⟨A2.zero, [x]⟩) S) := by
  induction S with
  | nil =>
      rw [show bt2_fold (fun x => u ⟨A2.zero, [x]⟩) ([] : List Ω) = A2.zero from rfl,
        bt2_xor_false]
  | cons a t ih =>
      by_cases hmem : decide (a ∈ t) = A2.one
      · have hsub : ∀ x, (x ∈ a :: t ↔ x ∈ t) := by
          intro x
          constructor
          · intro hx
            rcases List.mem_cons.mp hx with hxa | hxt
            · rw [hxa]; exact decide_eq_true_eq.mp hmem
            · exact hxt
          · intro hxt; exact List.Mem.tail a hxt
        have hcongr : u ⟨cf, a :: t⟩ = u ⟨cf, t⟩ :=
          bt2_u_congr u hu cf (a :: t) t (bt2_decide_congr (a :: t) t hsub)
        rw [hcongr, bt2_fold_cons_mem (fun x => u ⟨A2.zero, [x]⟩) a t hmem, ih]
      · have hne : decide (a ∈ t) = A2.zero := bt2_bit_eq_zero _ hmem
        have hsym : listSymmDiff (a :: t) t = [a] := by
          unfold listSymmDiff
          have hpa : (!decide (a ∈ t)) = A2.one := by
            have h1 : (decide (a ∈ t)) = false := hne
            rw [h1]
            exact Bool.not_false
          have hfa : (a :: t).filter (fun y => !decide (y ∈ t)) = [a] := by
            rw [bt2_filter_cons_true (fun y => !decide (y ∈ t)) a t hpa,
              bt2_filter_self_nil t]
          have hfb : t.filter (fun y => !decide (y ∈ a :: t)) = [] :=
            bt2_filter_of_mem_of_mem t a
          rw [hfa, hfb]
          rfl
        have hev : evSymmDiff (⟨cf, a :: t⟩ : BoundedEvent Ω) ⟨cf, t⟩ = ⟨A2.zero, [a]⟩ := by
          show (⟨A2.xorBit cf cf, listSymmDiff (a :: t) t⟩ : BoundedEvent Ω) = ⟨A2.zero, [a]⟩
          rw [bt2_xor_self, hsym]
        have hadd : u ⟨A2.zero, [a]⟩ = A2.xorBit (u ⟨cf, a :: t⟩) (u ⟨cf, t⟩) := by
          have h := hu.2.2.1 (⟨cf, a :: t⟩ : BoundedEvent Ω) ⟨cf, t⟩
          rw [hev] at h
          exact h
        have hxA : u ⟨cf, a :: t⟩ = A2.xorBit (u ⟨A2.zero, [a]⟩) (u ⟨cf, t⟩) := by
          rw [hadd, bt2_xor_cancel]
        rw [hxA, ih, bt2_fold_cons_not_mem (fun x => u ⟨A2.zero, [x]⟩) a t hne]
        exact bt2_xor_rearrange _ _ _


-- ---------------------------------------------------------------------------
-- helpers: the empty and the whole event, and the agreement of a positive
-- Stone point with the atom it recovers
-- ---------------------------------------------------------------------------

theorem bt2_u_empty {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) : u (⟨A2.zero, []⟩ : BoundedEvent Ω) = A2.zero := hu.1


theorem bt2_u_whole {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) : u (⟨A2.one, []⟩ : BoundedEvent Ω) = A2.one := hu.2.1


theorem bt2_mem_self_single {Ω : Type} [DecidableEq Ω] (e : Ω) :
    mem (⟨A2.zero, [e]⟩ : BoundedEvent Ω) e = A2.one := by
  show A2.xorBit A2.zero (decide (e ∈ ([e] : List Ω))) = A2.one
  have hmem : decide (e ∈ ([e] : List Ω)) = A2.one :=
    decide_eq_true_eq.mpr (List.Mem.head ([] : List Ω))
  rw [hmem, bt2_false_xor]


/-- A Stone point that is positive on a finite event is positive on one of its
singleton events. -/
theorem bt2_pos_of_finite {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (a : BoundedEvent Ω) (hafin : finite a) (ha : u a = A2.one) :
    ∃ e : Ω, u (⟨A2.zero, [e]⟩ : BoundedEvent Ω) = A2.one := by
  cases a with
  | mk cf S =>
    have hcf : cf = A2.zero := hafin
    subst hcf
    have hflat : u (⟨A2.zero, []⟩ : BoundedEvent Ω) = A2.zero := bt2_u_empty u hu
    have hfold : bt2_fold (fun x => u ⟨A2.zero, [x]⟩) S = A2.one := by
      have h := bt2_u_fold u hu A2.zero S
      rw [ha, hflat, bt2_false_xor] at h
      exact h.symm
    exact bt2_fold_exists (fun x => u ⟨A2.zero, [x]⟩) S hfold


/-- The singletons of distinct quanta have disjoint verdicts, so at most one
singleton is positive; a Stone point positive on one singleton therefore agrees
with that atom on every bounded event. -/
theorem bt2_agrees {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (e : Ω) (he : u (⟨A2.zero, [e]⟩ : BoundedEvent Ω) = A2.one) :
    ∀ b : BoundedEvent Ω, u b = uAtom e b := by
  have hpairs : ∀ x y : Ω, x ≠ y →
      (u (⟨A2.zero, [x]⟩ : BoundedEvent Ω) && u (⟨A2.zero, [y]⟩ : BoundedEvent Ω)) = A2.zero := by
    intro x y hxy
    have hflat : u (⟨A2.zero, []⟩ : BoundedEvent Ω) = A2.zero := bt2_u_empty u hu
    have hint := hu.2.2.2 (⟨A2.zero, [x]⟩ : BoundedEvent Ω) ⟨A2.zero, [y]⟩
    have hev : evInter (⟨A2.zero, [x]⟩ : BoundedEvent Ω) ⟨A2.zero, [y]⟩ = ⟨A2.zero, []⟩ := by
      show (⟨A2.zero && A2.zero, listInter A2.zero A2.zero [x] [y]⟩ : BoundedEvent Ω) =
        ⟨A2.zero, []⟩
      rw [bt2_listInter_single x y hxy]
      rfl
    rw [hev, hflat] at hint
    exact hint.symm
  have hfun : (fun x => u ⟨A2.zero, [x]⟩) = (fun x => decide (x = e)) :=
    funext (bt2_m_eq_atom (fun x => u ⟨A2.zero, [x]⟩) e he hpairs)
  intro b
  cases b with
  | mk cb Sb =>
    have hcb : u (⟨cb, ([] : List Ω)⟩ : BoundedEvent Ω) = cb := by
      by_cases hc : cb = A2.one
      · rw [hc]; exact bt2_u_whole u hu
      · rw [bt2_bit_eq_zero cb hc]; exact bt2_u_empty u hu
    have hind : bt2_fold (fun x => u ⟨A2.zero, [x]⟩) Sb = decide (e ∈ Sb) := by
      rw [hfun]
      exact bt2_fold_indicator e Sb
    rw [bt2_u_fold u hu cb Sb, hcb, hind]
    rfl


theorem bt2_uAtom_single {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) (y : Ω)
    (h : ∀ b : BoundedEvent Ω, u b = uAtom y b) :
    u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) = A2.one := by
  rw [h (⟨A2.zero, [y]⟩ : BoundedEvent Ω)]
  show mem (⟨A2.zero, [y]⟩ : BoundedEvent Ω) y = A2.one
  exact bt2_mem_self_single y


theorem bt2_sep_of_atom {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) (e y : Ω)
    (h1 : u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) = A2.one)
    (h2 : u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) =
      mem (⟨A2.zero, [y]⟩ : BoundedEvent Ω) e) : y = e := by
  have h3 : mem (⟨A2.zero, [y]⟩ : BoundedEvent Ω) e = A2.one := by
    rw [← h2]
    exact h1
  have h4 : decide (e ∈ ([y] : List Ω)) = A2.one := by
    have h5 := h3
    unfold mem at h5
    rw [bt2_false_xor] at h5
    exact h5
  have h6 : e ∈ ([y] : List Ω) := decide_eq_true_eq.mp h4
  have h7 : e = y := by simpa using h6
  exact h7.symm


theorem bt2_single_differ {Ω : Type} [DecidableEq Ω] (e : Ω) :
    uInf (Ω := Ω) (⟨A2.zero, [e]⟩ : BoundedEvent Ω) ≠
      uAtom e (⟨A2.zero, [e]⟩ : BoundedEvent Ω) := by
  show A2.zero ≠ A2.xorBit A2.zero (decide (e ∈ ([e] : List Ω)))
  have hmem : decide (e ∈ ([e] : List Ω)) = A2.one :=
    decide_eq_true_eq.mpr (List.Mem.head ([] : List Ω))
  rw [hmem, bt2_false_xor]
  exact Bool.noConfusion


theorem bt2_u_flat_finite {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (hfin : ∀ a, finite a → u a = A2.zero) (S : List Ω) :
    u (⟨A2.zero, S⟩ : BoundedEvent Ω) = A2.zero := by
  have hzero : ∀ x : Ω, u (⟨A2.zero, [x]⟩ : BoundedEvent Ω) = A2.zero :=
    fun x => hfin ⟨A2.zero, [x]⟩ rfl
  have hfold : bt2_fold (fun x => u ⟨A2.zero, [x]⟩) S = A2.zero :=
    bt2_fold_zero (fun x => u ⟨A2.zero, [x]⟩) hzero S
  have h1 := bt2_u_fold u hu A2.zero S
  have h0 : u (⟨A2.zero, []⟩ : BoundedEvent Ω) = A2.zero := bt2_u_empty u hu
  rw [hfold, h0, bt2_false_xor] at h1
  exact h1


theorem bt2_u_state_of_zero {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit)
    (hu : IsStonePoint u) (cb : A2.Bit) (S : List Ω)
    (h : u (⟨A2.zero, S⟩ : BoundedEvent Ω) = A2.zero) :
    u (⟨cb, S⟩ : BoundedEvent Ω) = cb := by
  have hfold : bt2_fold (fun x => u ⟨A2.zero, [x]⟩) S = A2.zero := by
    have h1 := bt2_u_fold u hu A2.zero S
    have h0 : u (⟨A2.zero, []⟩ : BoundedEvent Ω) = A2.zero := bt2_u_empty u hu
    rw [h, h0, bt2_false_xor] at h1
    exact h1.symm
  have hcb : u (⟨cb, ([] : List Ω)⟩ : BoundedEvent Ω) = cb := by
    by_cases hc : cb = A2.one
    · rw [hc]
      exact bt2_u_whole u hu
    · rw [bt2_bit_eq_zero cb hc]
      exact bt2_u_empty u hu
  have h2 := bt2_u_fold u hu cb S
  rw [hfold, bt2_xor_false, hcb] at h2
  exact h2


-- ---------------------------------------------------------------------------
-- T.BT.2.1 — the one-point compactification of the quanta
-- ---------------------------------------------------------------------------

theorem T_BT_2_1_atom {Ω : Type} [DecidableEq Ω] (e : Ω) : T_BT_2_1_atom_stmt e := by
  have hEmpty : uAtom e (eventEmpty Ω) = A2.zero := by
    show A2.xorBit A2.zero (decide (e ∈ ([] : List Ω))) = A2.zero
    rw [bt2_decide_mem_nil, bt2_xor_false]
  have hWhole : uAtom e (eventWhole Ω) = A2.one := by
    show A2.xorBit A2.one (decide (e ∈ ([] : List Ω))) = A2.one
    rw [bt2_decide_mem_nil, bt2_xor_false]
  have hSymm : ∀ b c : BoundedEvent Ω,
      uAtom e (evSymmDiff b c) = A2.xorBit (uAtom e b) (uAtom e c) := by
    intro b c
    cases b with
    | mk cb Sb =>
      cases c with
      | mk cc Sc =>
        show A2.xorBit (A2.xorBit cb cc) (decide (e ∈ listSymmDiff Sb Sc)) =
          A2.xorBit (A2.xorBit cb (decide (e ∈ Sb))) (A2.xorBit cc (decide (e ∈ Sc)))
        rw [bt2_decide_mem_symmDiff, bt2_xor4]
  have hInter : ∀ b c : BoundedEvent Ω,
      uAtom e (evInter b c) = (uAtom e b && uAtom e c) := by
    intro b c
    cases b with
    | mk cb Sb =>
      cases c with
      | mk cc Sc =>
        cases cb <;> cases cc <;>
          simp [evInter, mem, uAtom, listInter, List.mem_filter, List.mem_append,
            A2.xorBit, Bool.and_comm]
  exact ⟨hEmpty, hWhole, hSymm, hInter⟩


theorem T_BT_2_1_whole {Ω : Type} [DecidableEq Ω] : T_BT_2_1_whole_stmt (Ω := Ω) := by
  have hEmpty : uInf (Ω := Ω) (eventEmpty Ω) = A2.zero := rfl
  have hWhole : uInf (Ω := Ω) (eventWhole Ω) = A2.one := rfl
  have hSymm : ∀ b c : BoundedEvent Ω,
      uInf (Ω := Ω) (evSymmDiff b c) = A2.xorBit (uInf b) (uInf c) := by
    intro b c
    cases b with
    | mk cb Sb => cases c with
      | mk cc Sc => rfl
  have hInter : ∀ b c : BoundedEvent Ω,
      uInf (Ω := Ω) (evInter b c) = (uInf b && uInf c) := by
    intro b c
    cases b with
    | mk cb Sb => cases c with
      | mk cc Sc => rfl
  exact ⟨hEmpty, hWhole, hSymm, hInter⟩


theorem T_BT_2_1_whole_ne_atom {Ω : Type} [DecidableEq Ω] (e : Ω) :
    T_BT_2_1_whole_ne_atom_stmt e := by
  have hsing : uInf (Ω := Ω) (⟨A2.zero, [e]⟩ : BoundedEvent Ω) ≠
      uAtom e (⟨A2.zero, [e]⟩ : BoundedEvent Ω) := bt2_single_differ e
  have hpt : uInf (Ω := Ω) (⟨A2.zero, [e]⟩ : BoundedEvent Ω) ≠
      mem (⟨A2.zero, [e]⟩ : BoundedEvent Ω) e := hsing
  intro hfun
  exact hpt (congrFun hfun ⟨A2.zero, [e]⟩)


theorem T_BT_2_1_atom_ne_whole {Ω : Type} [DecidableEq Ω] (e : Ω) :
    T_BT_2_1_atom_ne_whole_stmt e := by
  have hsing : uInf (Ω := Ω) (⟨A2.zero, [e]⟩ : BoundedEvent Ω) ≠
      uAtom e (⟨A2.zero, [e]⟩ : BoundedEvent Ω) := bt2_single_differ e
  have hpt : uInf (Ω := Ω) (⟨A2.zero, [e]⟩ : BoundedEvent Ω) ≠
      mem (⟨A2.zero, [e]⟩ : BoundedEvent Ω) e := hsing
  exact ⟨⟨A2.zero, [e]⟩, hpt⟩


theorem T_BT_2_1_recovery {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) :
    T_BT_2_1_recovery_stmt u := by
  intro hu hpos
  have hone : ∃ e : Ω, u (⟨A2.zero, [e]⟩ : BoundedEvent Ω) = A2.one := by
    obtain ⟨a, hafin, ha⟩ := hpos
    exact bt2_pos_of_finite u hu a hafin ha
  obtain ⟨e, he⟩ := hone
  have hpoint : ∀ b : BoundedEvent Ω, u b = uAtom e b := bt2_agrees u hu e he
  have hsep : ∀ y : Ω, (∀ b : BoundedEvent Ω, u b = uAtom y b) → y = e := by
    intro y hy
    have hy1 : u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) = A2.one := bt2_uAtom_single u y hy
    have hy2 : u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) =
        mem (⟨A2.zero, [y]⟩ : BoundedEvent Ω) e := by
      show u (⟨A2.zero, [y]⟩ : BoundedEvent Ω) =
        uAtom e (⟨A2.zero, [y]⟩ : BoundedEvent Ω)
      exact hpoint (⟨A2.zero, [y]⟩ : BoundedEvent Ω)
    exact bt2_sep_of_atom u e y hy1 hy2
  exact ⟨e, hpoint, hsep⟩


theorem T_BT_2_1_void {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) :
    T_BT_2_1_void_stmt u := by
  intro hu hfin b
  cases b with
  | mk cb Sb =>
    have hzero : u (⟨A2.zero, Sb⟩ : BoundedEvent Ω) = A2.zero := bt2_u_flat_finite u hu hfin Sb
    have hval : u (⟨cb, Sb⟩ : BoundedEvent Ω) = uInf (⟨cb, Sb⟩ : BoundedEvent Ω) :=
      bt2_u_state_of_zero u hu cb Sb hzero
    exact hval


-- ---------------------------------------------------------------------------
-- helpers: the share arithmetic of the cut operations
-- ---------------------------------------------------------------------------

theorem bt2_qEq_refl (a : RatV3) : qEq a a := rfl


theorem bt2_qEq_symm {a b : RatV3} (h : qEq a b) : qEq b a := h.symm


theorem bt2_qAdd_comm (a b : RatV3) : qEq (qAdd a b) (qAdd b a) := by
  simp only [qEq, qAdd, Int.natCast_mul]
  ac_rfl


theorem bt2_qAdd_assoc (a b c : RatV3) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  simp only [qEq, qAdd, Int.natCast_mul, Int.add_mul]
  ac_rfl


theorem bt2_qMul_comm (a b : RatV3) : qEq (qMul a b) (qMul b a) := by
  simp only [qEq, qMul, Int.natCast_mul]
  ac_rfl


theorem bt2_qMul_assoc (a b c : RatV3) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  simp only [qEq, qMul, Int.natCast_mul]
  ac_rfl


theorem bt2_qAdd_zero (a : RatV3) : qEq (qAdd a qZero) a := by
  simp only [qEq, qAdd, qZero, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.zero_mul,
    Int.add_zero]


theorem bt2_qAdd_neg (a : RatV3) : qEq (qAdd a (qNeg a)) qZero := by
  simp only [qEq, qAdd, qNeg, qZero, Int.natCast_mul, Int.natCast_one, Int.neg_mul, Int.mul_one]
  omega


theorem bt2_qNeg_zero : qEq (qNeg qZero) qZero := by
  simp only [qEq, qNeg, qZero, Int.natCast_one, Int.mul_one, Int.neg_zero]


theorem bt2_qAdd_congr_left {a a' b : RatV3} (h : qEq a a') : qEq (qAdd a b) (qAdd a' b) := by
  have h' : (a.num * (a'.den : Int)) * ((b.den : Int) * (b.den : Int))
      = (a'.num * (a.den : Int)) * ((b.den : Int) * (b.den : Int)) :=
    congrArg (fun z => z * ((b.den : Int) * (b.den : Int))) h
  have hL : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b.den : Int))
        + (b.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  have hR : (a'.num * (b.den : Int) + b.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
      = (a'.num * (a.den : Int)) * ((b.den : Int) * (b.den : Int))
        + (b.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  simp only [qEq, qAdd, Int.natCast_mul]
  rw [hL, hR, h'.symm]


theorem bt2_qAdd_congr_right {a b b' : RatV3} (h : qEq b b') : qEq (qAdd a b) (qAdd a b') := by
  have h' : (b.num * (b'.den : Int)) * ((a.den : Int) * (a.den : Int))
      = (b'.num * (b.den : Int)) * ((a.den : Int) * (a.den : Int)) :=
    congrArg (fun z => z * ((a.den : Int) * (a.den : Int))) h
  have hL : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.den : Int) * (b'.den : Int))
      = (a.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int))
        + (b.num * (b'.den : Int)) * ((a.den : Int) * (a.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  have hR : (a.num * (b'.den : Int) + b'.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int))
      = (a.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int))
        + (b'.num * (b.den : Int)) * ((a.den : Int) * (a.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  simp only [qEq, qAdd, Int.natCast_mul]
  rw [hL, hR, h'.symm]


theorem bt2_qEq_trans {a b c : RatV3} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  have hb : ((b.den : Nat) : Int) ≠ 0 := by
    have := b.den_pos; omega
  have h : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h


theorem bt2_qAdd_sub_self (a b : RatV3) : qEq (qAdd a (qSub b a)) b := by
  have h1 : qEq (qAdd a (qSub b a)) (qAdd (qAdd a b) (qNeg a)) :=
    (bt2_qAdd_assoc a b (qNeg a)).symm
  have h2 : qEq (qAdd (qAdd a b) (qNeg a)) (qAdd (qAdd b a) (qNeg a)) :=
    bt2_qAdd_congr_left (bt2_qAdd_comm a b)
  have h3 : qEq (qAdd (qAdd b a) (qNeg a)) (qAdd b (qAdd a (qNeg a))) :=
    bt2_qAdd_assoc b a (qNeg a)
  have h4 : qEq (qAdd b (qAdd a (qNeg a))) (qAdd b qZero) :=
    bt2_qAdd_congr_right (bt2_qAdd_neg a)
  have h5 : qEq (qAdd b qZero) b := bt2_qAdd_zero b
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4) h5


theorem bt2_qLt_congr_left {a b c : RatV3} (h : qEq a b) : qLt a c ↔ qLt b c := by
  have hpb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  constructor
  · intro hlt
    have h1 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hpb
    have h2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) := by
      calc (b.num * (c.den : Int)) * (a.den : Int)
          = (b.num * (a.den : Int)) * (c.den : Int) := by ac_rfl
        _ = (a.num * (b.den : Int)) * (c.den : Int) := by rw [← h]
        _ = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
        _ < (c.num * (a.den : Int)) * (b.den : Int) := h1
        _ = (c.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right h2 (by have := a.den_pos; omega)
  · intro hlt
    have h1 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt (by have := a.den_pos; omega)
    have h2 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
      calc (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
        _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h]
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
        _ < (c.num * (b.den : Int)) * (a.den : Int) := h1
        _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right h2 (by have := b.den_pos; omega)


theorem bt2_qLt_congr_right {a b c : RatV3} (h : qEq b c) : qLt a b ↔ qLt a c := by
  constructor
  · intro hlt
    have h1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt (by have := c.den_pos; omega)
    have h2 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
      calc (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
        _ < (b.num * (a.den : Int)) * (c.den : Int) := h1
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
        _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h]
        _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right h2 (by have := a.den_pos; omega)
  · intro hlt
    have h1 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt (by have := b.den_pos; omega)
    have h2 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) := by
      calc (a.num * (b.den : Int)) * (c.den : Int)
          = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
        _ < (c.num * (a.den : Int)) * (b.den : Int) := h1
        _ = (c.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [← h]
        _ = (b.num * (a.den : Int)) * (c.den : Int) := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right h2 (by have := a.den_pos; omega)


theorem bt2_qLt_trans {a b c : RatV3} (h1 : qLt a b) (h2 : qLt b c) : qLt a c := by
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (by have := c.den_pos; omega)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (by have := a.den_pos; omega)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ < (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ < (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (by have := b.den_pos; omega)


theorem bt2_qLt_add_right {a b c : RatV3} (h : qLt a b) : qLt (qAdd a c) (qAdd b c) := by
  have hpos : (0 : Int) < (c.den : Int) * (c.den : Int) :=
    Int.mul_pos (by have := c.den_pos; omega) (by have := c.den_pos; omega)
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
      < (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h hpos
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int))
      = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
        + (c.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  have hR : (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int))
        + (c.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  simp only [qLt, qAdd, Int.natCast_mul]
  rw [hL, hR]
  exact (Int.add_lt_add_iff_right _).mpr h1


theorem bt2_qLt_add_left {a b c : RatV3} (h : qLt a b) : qLt (qAdd c a) (qAdd c b) := by
  have h1 : qLt (qAdd a c) (qAdd b c) := bt2_qLt_add_right h
  have h2 : qLt (qAdd c a) (qAdd b c) := (bt2_qLt_congr_left (bt2_qAdd_comm c a)).mpr h1
  exact (bt2_qLt_congr_right (bt2_qAdd_comm c b)).mpr h2


theorem bt2_qAdd_lt_iff {a x y : RatV3} : qLt (qAdd a x) (qAdd a y) ↔ qLt x y := by
  have hx : qEq (qAdd (qAdd a x) (qNeg a)) x := by
    have h1 : qEq (qAdd (qAdd a x) (qNeg a)) (qAdd a (qAdd x (qNeg a))) :=
      bt2_qAdd_assoc a x (qNeg a)
    have h2 : qEq (qAdd a (qAdd x (qNeg a))) (qAdd a (qAdd (qNeg a) x)) :=
      bt2_qAdd_congr_right (bt2_qAdd_comm x (qNeg a))
    have h3 : qEq (qAdd a (qAdd (qNeg a) x)) (qAdd (qAdd a (qNeg a)) x) :=
      (bt2_qAdd_assoc a (qNeg a) x).symm
    have h4 : qEq (qAdd (qAdd a (qNeg a)) x) (qAdd qZero x) :=
      bt2_qAdd_congr_left (bt2_qAdd_neg a)
    have h5 : qEq (qAdd qZero x) x :=
      bt2_qEq_trans (bt2_qAdd_comm qZero x) (bt2_qAdd_zero x)
    exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4) h5
  have hy : qEq (qAdd (qAdd a y) (qNeg a)) y := by
    have h1 : qEq (qAdd (qAdd a y) (qNeg a)) (qAdd a (qAdd y (qNeg a))) :=
      bt2_qAdd_assoc a y (qNeg a)
    have h2 : qEq (qAdd a (qAdd y (qNeg a))) (qAdd a (qAdd (qNeg a) y)) :=
      bt2_qAdd_congr_right (bt2_qAdd_comm y (qNeg a))
    have h3 : qEq (qAdd a (qAdd (qNeg a) y)) (qAdd (qAdd a (qNeg a)) y) :=
      (bt2_qAdd_assoc a (qNeg a) y).symm
    have h4 : qEq (qAdd (qAdd a (qNeg a)) y) (qAdd qZero y) :=
      bt2_qAdd_congr_left (bt2_qAdd_neg a)
    have h5 : qEq (qAdd qZero y) y :=
      bt2_qEq_trans (bt2_qAdd_comm qZero y) (bt2_qAdd_zero y)
    exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4) h5
  constructor
  · intro h
    have h1 : qLt (qAdd (qAdd a x) (qNeg a)) (qAdd (qAdd a y) (qNeg a)) :=
      bt2_qLt_add_right h
    exact (bt2_qLt_congr_right hy).mp ((bt2_qLt_congr_left hx).mp h1)
  · intro h
    exact bt2_qLt_add_left h


theorem bt2_qLt_zero_iff (d : RatV3) : qLt qZero d ↔ 0 < d.num := by
  simp only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul]


theorem bt2_qLt_zero_half (d : RatV3) : qLt qZero (qMul qHalf d) ↔ qLt qZero d := by
  rw [bt2_qLt_zero_iff, bt2_qLt_zero_iff]
  show 0 < (qMul qHalf d).num ↔ 0 < d.num
  simp only [qMul, qHalf, Int.one_mul]


theorem bt2_qHalf_lt_self {d : RatV3} (h : qLt qZero d) : qLt (qMul qHalf d) d := by
  have hn : (0 : Int) < d.num := (bt2_qLt_zero_iff d).mp h
  have hX : (0 : Int) < d.num * (d.den : Int) :=
    Int.mul_pos hn (by have := d.den_pos; omega)
  have hL : (qMul qHalf d).num * ((d.den : Nat) : Int) = (1 : Int) * (d.num * (d.den : Int)) := by
    simp only [qMul, qHalf, Int.one_mul]
  have hD : (((qMul qHalf d).den : Nat) : Int) = (2 : Int) * (d.den : Int) := by
    simp only [qMul, qHalf, Int.natCast_mul]
    rw [show ((2 : Nat) : Int) = (2 : Int) from rfl]
  show (qMul qHalf d).num * ((d.den : Nat) : Int) < d.num * (((qMul qHalf d).den : Nat) : Int)
  rw [hL, hD]
  have h2 : (1 : Int) * (d.num * (d.den : Int)) < (2 : Int) * (d.num * (d.den : Int)) :=
    Int.mul_lt_mul_of_pos_right (by omega : (1 : Int) < 2) hX
  have h3 : (2 : Int) * (d.num * (d.den : Int)) = d.num * ((2 : Int) * (d.den : Int)) := by
    ac_rfl
  rw [h3] at h2
  exact h2


theorem bt2_qSub_one (r : RatV3) : qLt (qSub r qOne) r := by
  have hpos : (0 : Int) < (r.den : Int) * (r.den : Int) :=
    Int.mul_pos (by have := r.den_pos; omega) (by have := r.den_pos; omega)
  simp only [qLt, qSub, qAdd, qNeg, qOne, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.one_mul, Int.add_mul, Int.neg_mul]
  omega


theorem bt2_qAdd_one (r : RatV3) : qLt r (qAdd r qOne) := by
  have hpos : (0 : Int) < (r.den : Int) * (r.den : Int) :=
    Int.mul_pos (by have := r.den_pos; omega) (by have := r.den_pos; omega)
  simp only [qLt, qAdd, qOne, Int.natCast_mul, Int.natCast_one, Int.mul_one,
    Int.one_mul, Int.add_mul]
  omega


theorem bt2_qSub_pos {a b : RatV3} (h : qLt a b) : qLt qZero (qSub b a) := by
  have hAB : qLt a (qAdd a (qSub b a)) :=
    (bt2_qLt_congr_right (bt2_qAdd_sub_self a b).symm).mp h
  have h1 : qLt (qAdd a qZero) (qAdd a (qSub b a)) :=
    (bt2_qLt_congr_left (bt2_qAdd_zero a)).mpr hAB
  exact (bt2_qAdd_lt_iff (a := a) (x := qZero) (y := qSub b a)).mp h1


theorem bt2_qLt_mid {p r : RatV3} (h : qLt p r) : ∃ y, qLt p y ∧ qLt y r := by
  have hd : qLt qZero (qSub r p) := bt2_qSub_pos h
  have hx0 : qLt qZero (qMul qHalf (qSub r p)) := (bt2_qLt_zero_half _).mpr hd
  have hx1 : qLt (qMul qHalf (qSub r p)) (qSub r p) := bt2_qHalf_lt_self hd
  refine ⟨qAdd p (qMul qHalf (qSub r p)), ?_, ?_⟩
  · have h1 : qLt (qAdd p qZero) (qAdd p (qMul qHalf (qSub r p))) := bt2_qLt_add_left hx0
    exact (bt2_qLt_congr_left (bt2_qAdd_zero p)).mp h1
  · have h1 : qLt (qAdd p (qMul qHalf (qSub r p))) (qAdd p (qSub r p)) := bt2_qLt_add_left hx1
    exact (bt2_qLt_congr_right (bt2_qAdd_sub_self p r)).mp h1


theorem bt2_qNeg_lt_neg {a b : RatV3} (h : qLt a b) : qLt (qNeg b) (qNeg a) := by
  simp only [qLt, qNeg, Int.neg_mul, Int.neg_lt_neg_iff]
  exact h


theorem bt2_qNeg_lt_zero {a : RatV3} (h : qLt a qZero) : qLt qZero (qNeg a) :=
  (bt2_qLt_congr_left bt2_qNeg_zero).mp (bt2_qNeg_lt_neg h)


theorem bt2_qLt_neg_self {a : RatV3} (h : qLt a qZero) : qLt a (qNeg a) :=
  bt2_qLt_trans h (bt2_qNeg_lt_zero h)


theorem bt2_qAdd_lt_add {a b c d : RatV3} (h1 : qLt a b) (h2 : qLt c d) :
    qLt (qAdd a c) (qAdd b d) := by
  have hp1 : (0 : Int) < (c.den : Int) * (d.den : Int) :=
    Int.mul_pos (by have := c.den_pos; omega) (by have := d.den_pos; omega)
  have hp2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (by have := a.den_pos; omega) (by have := b.den_pos; omega)
  have h1' : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int))
      < (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h1 hp1
  have h2' : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int))
      < (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h2 hp2
  have hsum := Int.add_lt_add h1' h2'
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int))
        + (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int))
        + (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    ac_rfl
  simp only [qLt, qAdd, Int.natCast_mul]
  rw [hL, hR]
  exact hsum


theorem bt2_qAdd_neg_zero {a c b : RatV3} (h1 : qLt a b) (h2 : qLt c (qNeg b)) :
    qLt (qAdd a c) qZero := by
  have h' : qLt (qAdd a c) (qAdd b (qNeg b)) := bt2_qAdd_lt_add h1 h2
  exact (bt2_qLt_congr_right (bt2_qAdd_neg b)).mp h'


theorem bt2_qLt_of_lt_le {a b c : RatV3} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (by have := c.den_pos; omega)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ < (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (by have := b.den_pos; omega)


theorem bt2_qExists_below (r : RatV3) : ∃ q, qLt q r := ⟨qSub r qOne, bt2_qSub_one r⟩


theorem bt2_qExists_above (r : RatV3) : ∃ q, qLt r q := ⟨qAdd r qOne, bt2_qAdd_one r⟩



theorem bt2_qLt_irrefl (a : RatV3) : ¬ qLt a a := by
  simp only [qLt]
  exact Int.lt_irrefl _


theorem bt2_qLt_trichotomy {a b : RatV3} (h1 : ¬ qLt a b) (h2 : ¬ qLt b a) : qEq a b := by
  simp only [qLt, qEq] at h1 h2 ⊢
  omega


theorem bt2_qLe_of_not_lt {a b : RatV3} (h : ¬ qLt a b) : qLe b a := by
  simp only [qLt, qLe] at h ⊢
  omega


theorem bt2_qLe_neg {a b : RatV3} (h : qLe a b) : qLe (qNeg b) (qNeg a) := by
  simp only [qLe, qNeg, Int.neg_mul, Int.neg_le_neg_iff]
  exact h


theorem bt2_qLt_sub_iff {q u y : RatV3} : qLt (qSub q u) y ↔ qLt q (qAdd u y) := by
  have heq : qEq (qAdd (qSub q u) u) q :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub q u) u) (bt2_qAdd_sub_self u q)
  constructor
  · intro h
    have h1 : qLt q (qAdd y u) := (bt2_qLt_congr_left heq).mp (bt2_qLt_add_right h)
    exact (bt2_qLt_congr_right (bt2_qAdd_comm y u)).mp h1
  · intro h
    have h1 : qLt q (qAdd y u) := (bt2_qLt_congr_right (bt2_qAdd_comm y u)).mpr h
    have h3 : qLt (qAdd (qSub q u) u) (qAdd y u) := (bt2_qLt_congr_left heq).mpr h1
    have h4 : qLt (qAdd (qSub q u) u) (qAdd u y) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm y u)).mp h3
    exact (bt2_qAdd_lt_iff (a := u) (x := qSub q u) (y := y)).mp
      ((bt2_qLt_congr_left (bt2_qAdd_comm u (qSub q u))).mpr h4)


theorem bt2_qSub_lt_sub {r q x : RatV3} (h : qLt r q) : qLt (qSub r x) (qSub q x) :=
  bt2_qLt_add_right h


theorem bt2_qSub_lt_zero {a b : RatV3} (h : qLt a b) : qLt (qSub a b) qZero := by
  have h1 : qLt (qAdd b (qSub a b)) (qAdd b qZero) :=
    (bt2_qLt_congr_left (bt2_qAdd_sub_self b a)).mpr
      ((bt2_qLt_congr_right (bt2_qAdd_zero b)).mpr h)
  exact (bt2_qAdd_lt_iff (a := b) (x := qSub a b) (y := qZero)).mp h1


theorem bt2_qSplit {r p q : RatV3} (h : qLt r (qAdd p q)) :
    ∃ x y, qLt x p ∧ qLt y q ∧ qLt r (qAdd x y) := by
  obtain ⟨m, hrm, hm⟩ := bt2_qLt_mid h
  have hmp : qLt (qSub m p) q := (bt2_qLt_sub_iff (q := m) (u := p) (y := q)).mpr hm
  obtain ⟨y, hy1, hy2⟩ := bt2_qLt_mid hmp
  have h1 : qLt m (qAdd p y) := (bt2_qLt_sub_iff (q := m) (u := p) (y := y)).mp hy1
  have h2 : qLt m (qAdd y p) := (bt2_qLt_congr_right (bt2_qAdd_comm p y)).mp h1
  have hx : qLt (qSub m y) p := (bt2_qLt_sub_iff (q := m) (u := y) (y := p)).mpr h2
  have heq : qEq (qAdd (qSub m y) y) m :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub m y) y) (bt2_qAdd_sub_self y m)
  have hr : qLt r (qAdd (qSub m y) y) := (bt2_qLt_congr_right heq).mpr hrm
  exact ⟨qSub m y, y, hx, hy2, hr⟩


theorem bt2_qLe_of_upper (q s : RatV3) (hs : upper (ofRat q) s) : qLe q s := by
  refine bt2_qLe_of_not_lt ?_
  intro hsq
  exact bt2_qLt_irrefl s (hs s hsq)


theorem bt2_qEq_add_sub_self (a b : RatV3) : qEq (qAdd (qAdd a b) (qNeg a)) b := by
  have h1 : qEq (qAdd (qAdd a b) (qNeg a)) (qAdd a (qAdd b (qNeg a))) :=
    bt2_qAdd_assoc a b (qNeg a)
  have h2 : qEq (qAdd a (qAdd b (qNeg a))) (qAdd a (qAdd (qNeg a) b)) :=
    bt2_qAdd_congr_right (bt2_qAdd_comm b (qNeg a))
  have h3 : qEq (qAdd a (qAdd (qNeg a) b)) (qAdd (qAdd a (qNeg a)) b) :=
    bt2_qEq_symm (bt2_qAdd_assoc a (qNeg a) b)
  have h4 : qEq (qAdd (qAdd a (qNeg a)) b) (qAdd qZero b) :=
    bt2_qAdd_congr_left (bt2_qAdd_neg a)
  have h5 : qEq (qAdd qZero b) b := bt2_qEq_trans (bt2_qAdd_comm qZero b) (bt2_qAdd_zero b)
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h2) h3) h4) h5


theorem bt2_qLt_zero_mul {x y : RatV3} (hx : qLt qZero x) (hy : qLt qZero y) :
    qLt qZero (qMul x y) := by
  have h1 : (0 : Int) < x.num := (bt2_qLt_zero_iff x).mp hx
  have h2 : (0 : Int) < y.num := (bt2_qLt_zero_iff y).mp hy
  have h3 : (0 : Int) < x.num * y.num := Int.mul_pos h1 h2
  simp only [qLt, qMul, qZero, Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one]
  exact h3


theorem bt2_qMul_lt_mul_right_pos {a b c : RatV3} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul a c) (qMul b c) := by
  have hn : (0 : Int) < c.num := (bt2_qLt_zero_iff c).mp hc
  have hd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hpk : (a.num * (c.num : Int)) * ((b.den : Int) * (c.den : Int))
      < (b.num * (c.num : Int)) * ((a.den : Int) * (c.den : Int)) := by
    calc (a.num * (c.num : Int)) * ((b.den : Int) * (c.den : Int))
        = ((a.num * (b.den : Int)) * (c.num : Int)) * (c.den : Int) := by ac_rfl
      _ < ((b.num * (a.den : Int)) * (c.num : Int)) * (c.den : Int) :=
            Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right h hn) hd
      _ = (b.num * (c.num : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  simp only [qLt, qMul, Int.natCast_mul]
  exact hpk


theorem bt2_qMul_lt_mul_left_pos {a b c : RatV3} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul c a) (qMul c b) := by
  have h1 : qLt (qMul a c) (qMul b c) := bt2_qMul_lt_mul_right_pos h hc
  have h2 : qLt (qMul c a) (qMul b c) := (bt2_qLt_congr_left (bt2_qMul_comm c a)).mpr h1
  exact (bt2_qLt_congr_right (bt2_qMul_comm c b)).mpr h2


theorem bt2_qMul_lt_mul_pos {x M y N : RatV3} (hx : qLt qZero x) (hxM : qLt x M)
    (hy : qLt qZero y) (hyN : qLt y N) : qLt (qMul x y) (qMul M N) := by
  have hM : qLt qZero M := bt2_qLt_trans hx hxM
  have h1 : qLt (qMul x y) (qMul M y) := bt2_qMul_lt_mul_right_pos hxM hy
  have h2 : qLt (qMul M y) (qMul M N) := bt2_qMul_lt_mul_left_pos hyN hM
  exact bt2_qLt_trans h1 h2


theorem bt2_qLt_neg_half {q : RatV3} (h : qLt q qZero) : qLt q (qMul qHalf q) := by
  have hn : q.num < 0 := by
    have h1 := h
    simp only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
    exact h1
  have hd : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hX : q.num * (q.den : Int) < 0 := by
    have h1 := Int.mul_lt_mul_of_pos_right hn hd
    simpa using h1
  simp only [qLt, qMul, qHalf, Int.natCast_mul, Int.one_mul]
  rw [show ((2 : Nat) : Int) = (2 : Int) from rfl]
  rw [show q.num * (2 * (q.den : Int)) = (2 : Int) * (q.num * (q.den : Int)) from by ac_rfl]
  omega


theorem bt2_qMul_half_zero {q : RatV3} (h : qLt q qZero) : qLt (qMul qHalf q) qZero := by
  have hh : qLt qZero qHalf := by decide
  have h1 : qLt (qMul qHalf q) (qMul qHalf qZero) := bt2_qMul_lt_mul_left_pos h hh
  have hz : qEq (qMul qHalf qZero) qZero := by
    simp only [qEq, qMul, qZero, qHalf, Int.natCast_mul, Int.natCast_one, Int.mul_one,
      Int.mul_zero, Int.zero_mul]
  exact (bt2_qLt_congr_right hz).mp h1


theorem bt2_qMul_distrib (a b c : RatV3) :
    qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  simp only [qEq, qMul, qAdd, Int.natCast_mul]
  rw [Int.mul_add]
  rw [Int.add_mul]
  rw [Int.add_mul]
  ac_rfl


theorem bt2_qMul_one (a : RatV3) : qEq (qMul a qOne) a := by
  simp only [qEq, qMul, qOne, Int.natCast_mul, Int.natCast_one, Int.mul_one]


theorem bt2_qHalf_half : qEq (qAdd qHalf qHalf) qOne := by decide


theorem bt2_qMul_congr_left {a a' b : RatV3} (h : qEq a a') : qEq (qMul a b) (qMul a' b) := by
  simp only [qEq, qMul, Int.natCast_mul]
  rw [show (a.num * b.num) * (a'.den * (b.den : Int)) = (a.num * (a'.den : Int)) * (b.num * (b.den : Int)) from by ac_rfl,
      show (a'.num * b.num) * (a.den * (b.den : Int)) = (a'.num * (a.den : Int)) * (b.num * (b.den : Int)) from by ac_rfl]
  rw [show (a'.num * (a.den : Int)) = (a.num * (a'.den : Int)) from h.symm]


theorem bt2_qMul_congr_right {a b b' : RatV3} (h : qEq b b') : qEq (qMul a b) (qMul a b') := by
  simp only [qEq, qMul, Int.natCast_mul]
  rw [show (a.num * b.num) * ((a.den : Int) * b'.den) = (b.num * (b'.den : Int)) * (a.num * (a.den : Int)) from by ac_rfl,
      show (a.num * b'.num) * ((a.den : Int) * b.den) = (b'.num * (b.den : Int)) * (a.num * (a.den : Int)) from by ac_rfl]
  rw [show (b'.num * (b.den : Int)) = (b.num * (b'.den : Int)) from h.symm]


theorem bt2_qAdd_quarter (q : RatV3) :
    qEq (qAdd (qMul qHalf (qMul qHalf q)) (qMul qHalf (qMul qHalf q))) (qMul qHalf q) := by
  have h1 : qEq (qAdd (qMul qHalf (qMul qHalf q)) (qMul qHalf (qMul qHalf q)))
      (qMul qHalf (qAdd (qMul qHalf q) (qMul qHalf q))) :=
    (bt2_qMul_distrib qHalf (qMul qHalf q) (qMul qHalf q)).symm
  have h2a : qEq (qMul (qAdd qHalf qHalf) q) (qMul q (qAdd qHalf qHalf)) :=
    bt2_qMul_comm _ _
  have h2b : qEq (qMul q (qAdd qHalf qHalf)) (qAdd (qMul q qHalf) (qMul q qHalf)) :=
    bt2_qMul_distrib q qHalf qHalf
  have h2c : qEq (qAdd (qMul q qHalf) (qMul q qHalf)) (qAdd (qMul qHalf q) (qMul qHalf q)) :=
    bt2_qEq_trans
      (bt2_qAdd_congr_left (bt2_qMul_comm q qHalf))
      (bt2_qAdd_congr_right (bt2_qMul_comm q qHalf))
  have h2 : qEq (qAdd (qMul qHalf q) (qMul qHalf q)) (qMul (qAdd qHalf qHalf) q) :=
    (bt2_qEq_trans h2a (bt2_qEq_trans h2b h2c)).symm
  have h3 : qEq (qMul qHalf (qAdd (qMul qHalf q) (qMul qHalf q)))
      (qMul qHalf (qMul (qAdd qHalf qHalf) q)) := bt2_qMul_congr_right h2
  have h4 : qEq (qMul (qAdd qHalf qHalf) q) (qMul qOne q) := bt2_qMul_congr_left bt2_qHalf_half
  have h5 : qEq (qMul qHalf (qMul (qAdd qHalf qHalf) q)) (qMul qHalf (qMul qOne q)) :=
    bt2_qMul_congr_right h4
  have h6 : qEq (qMul qOne q) q := bt2_qEq_trans (bt2_qMul_comm qOne q) (bt2_qMul_one q)
  have h7 : qEq (qMul qHalf (qMul qOne q)) (qMul qHalf q) := bt2_qMul_congr_right h6
  exact bt2_qEq_trans (bt2_qEq_trans (bt2_qEq_trans h1 h3) h5) h7


theorem bt2_qLt_add_sub_iff {a x b : RatV3} : qLt (qAdd a x) b ↔ qLt x (qSub b a) := by
  constructor
  · intro h
    have h1 : qLt (qAdd (qAdd a x) (qNeg a)) (qAdd b (qNeg a)) := bt2_qLt_add_right h
    exact (bt2_qLt_congr_left (bt2_qEq_add_sub_self a x)).mp h1
  · intro h
    have h1 : qLt (qAdd x a) (qAdd (qSub b a) a) := bt2_qLt_add_right h
    have heq : qEq (qAdd (qSub b a) a) b :=
      bt2_qEq_trans (bt2_qAdd_comm (qSub b a) a) (bt2_qAdd_sub_self a b)
    have h2 : qLt (qAdd x a) b := (bt2_qLt_congr_right heq).mp h1
    exact (bt2_qLt_congr_left (bt2_qAdd_comm x a)).mp h2


theorem bt2_qLt_sub_right_iff {a b c : RatV3} : qLt a (qSub b c) ↔ qLt (qAdd a c) b := by
  have heq : qEq (qAdd (qSub b c) c) b :=
    bt2_qEq_trans (bt2_qAdd_comm (qSub b c) c) (bt2_qAdd_sub_self c b)
  constructor
  · intro h
    exact (bt2_qLt_congr_right heq).mp (bt2_qLt_add_right h)
  · intro h
    have h1 : qLt (qAdd a c) (qAdd (qSub b c) c) := (bt2_qLt_congr_right heq).mpr h
    have h2 : qLt (qAdd c a) (qAdd c (qSub b c)) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm (qSub b c) c)).mp
        ((bt2_qLt_congr_left (bt2_qAdd_comm a c)).mp h1)
    exact (bt2_qAdd_lt_iff (a := c) (x := a) (y := qSub b c)).mp h2


theorem bt2_qSub_lt_self {y e : RatV3} (h : qLt qZero e) : qLt (qSub y e) y := by
  have h1 : qLt (qAdd y qZero) (qAdd y e) := (bt2_qAdd_lt_iff (a := y) (x := qZero) (y := e)).mpr h
  have h2 : qLt y (qAdd y e) := (bt2_qLt_congr_left (bt2_qAdd_zero y)).mp h1
  have hL : qEq (qAdd e (qSub y e)) y := bt2_qAdd_sub_self e y
  have h2' : qLt (qAdd e (qSub y e)) (qAdd e y) :=
    (bt2_qLt_congr_left (bt2_qEq_symm hL)).mp
      ((bt2_qLt_congr_right (bt2_qAdd_comm e y)).mpr h2)
  exact (bt2_qAdd_lt_iff (a := e) (x := qSub y e) (y := y)).mp h2'


theorem bt2_qAdd_sub_sub (x r e : RatV3) :
    qEq (qAdd x (qSub (qNeg r) e)) (qSub (qSub x r) e) :=
  bt2_qEq_symm (bt2_qAdd_assoc x (qNeg r) (qNeg e))


theorem bt2_qNeg_mul (a b : RatV3) : qEq (qNeg (qMul a b)) (qMul a (qNeg b)) := by
  simp only [qEq, qNeg, qMul, Int.neg_mul, Int.mul_neg, Int.natCast_mul]


theorem bt2_qSub_neg (a b : RatV3) : qEq (qSub b a) (qNeg (qSub a b)) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.neg_add, Int.neg_mul, Int.neg_neg, Int.natCast_mul]
  ac_rfl


theorem bt2_qNeg_neg (a : RatV3) : qEq (qNeg (qNeg a)) a := by
  simp only [qEq, qNeg, Int.neg_neg]

end Qubiticks
