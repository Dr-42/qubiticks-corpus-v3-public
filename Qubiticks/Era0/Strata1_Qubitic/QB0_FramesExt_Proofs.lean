import Qubiticks.Era0.Strata1_Qubitic.QB0_Frames_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS, part 3: the frames extended.

T.QB.0.3 has four statements that quantify over the thirty frames or over the
fifteen directions, and each of them closes in the same two steps used by part 1:
one Bool test over the whole list, then the reflection lemma that carries the
Bool result back to the quantified Prop.  The one new ingredient here is list
membership, which must be decided without a classical instance: an explicit Bool
test memFramesB together with the structural induction memFramesB_sound.

The anticommutation parity of two Pauli directions is defined by its closed form
acFast — an odd number of anticommuting Kronecker slots.  That closed form is
*proved* to agree with the matrix anticommutator on all 225 pairs by one decided
row, so the completeness test over the 1365 ordered quadruples stays cheap.
-/

namespace Qubiticks

namespace QB0

/-! ### List membership, decided structurally -/

/-- Equality of two frames, as a Bool test on the four direction indices. -/
def eqFrameB (f g : Frame) : Bool :=
  decide (f.1.val = g.1.val) && decide (f.2.1.val = g.2.1.val) &&
  decide (f.2.2.1.val = g.2.2.1.val) && decide (f.2.2.2.val = g.2.2.2.val)

/-- Membership in a list of frames, as a Bool test. -/
def memFramesB (f : Frame) : List Frame → Bool
  | [] => false
  | g :: rest => eqFrameB f g || memFramesB f rest

/-- The Bool equality of frames is exact. -/
theorem eqFrameB_iff (f g : Frame) : eqFrameB f g = true ↔ f = g := by
  constructor
  · intro h
    simp only [eqFrameB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
    exact Prod.ext (Fin.ext (of_decide_eq_true e1))
      (Prod.ext (Fin.ext (of_decide_eq_true e2))
        (Prod.ext (Fin.ext (of_decide_eq_true e3)) (Fin.ext (of_decide_eq_true e4))))
  · intro h
    subst h
    simp [eqFrameB]


/-! ### Local bridges for the Bool connectives

The core lemmas for the and/or tests are stated as equalities of propositions
rather than as iffs, so the tier restates them here in the form the proofs use. -/

theorem andB_iff (a b : Bool) : (a && b) = true ↔ (a = true ∧ b = true) := by
  cases a <;> cases b <;> simp

theorem orB_iff (a b : Bool) : (a || b) = true ↔ (a = true ∨ b = true) := by
  cases a <;> cases b <;> simp

theorem notB_iff (a : Bool) : (!a) = true ↔ a = false := by
  cases a <;> simp

/-- The Bool membership test is sound: a positive answer is a genuine member.
The proof is a plain structural induction, so no decidability instance for the
membership proposition is ever synthesized. -/
theorem memFramesB_sound (f : Frame) : ∀ L : List Frame, memFramesB f L = true → f ∈ L := by
  intro L
  induction L with
  | nil =>
    intro h
    have h' : (false = true) := h
    exact absurd h' (by decide)
  | cons g rest ih =>
    intro h
    have h2 : (eqFrameB f g || memFramesB f rest) = true := h
    rcases (orB_iff _ _).mp h2 with hg | hr
    · exact List.mem_cons.mpr (Or.inl ((eqFrameB_iff f g).mp hg))
    · exact List.mem_cons.mpr (Or.inr (ih hr))

/-! ### A Bool implication, so that no negated Bool test has to be handled -/

/-- Material implication on Bools. -/
def implB (a b : Bool) : Bool := if a then b else true

theorem implB_iff (a b : Bool) : implB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [implB]

/-! ### The anticommutation parity -/

/-- Two Pauli slots anticommute when both are non-identity and they differ. -/
def antiPos (x y : Fin 4) : Bool :=
  decide (x.val ≠ 0) && decide (y.val ≠ 0) && decide (x.val ≠ y.val)

/-- The closed-form anticommutation parity of two pair directions: the two
Kronecker slots must anticommute at exactly one position. -/
def acFast (a b : Fin 15) : Bool :=
  (antiPos (pauliMu a) (pauliMu b) && !(antiPos (pauliNu a) (pauliNu b))) ||
  (!(antiPos (pauliMu a) (pauliMu b)) && antiPos (pauliNu a) (pauliNu b))

/-- The matrix anticommutator, as a Bool test. -/
def acB (a b : Fin 15) : Bool :=
  mEqB (mAdd (mMul (pauliP a) (pauliP b)) (mMul (pauliP b) (pauliP a))) (mZero 4)

theorem acB_iff (a b : Fin 15) : acB a b = true ↔ anticomm4 (pauliP a) (pauliP b) :=
  mEqB_iff (mAdd (mMul (pauliP a) (pauliP b)) (mMul (pauliP b) (pauliP a))) (mZero 4)

/-- The closed form agrees with the matrix test on every one of the 225 pairs. -/
theorem ac_row :
    ((List.finRange 15).all (fun a => (List.finRange 15).all (fun b =>
      implB (acFast a b) (acB a b) && implB (acB a b) (acFast a b)))) = true := by
  decide

theorem acFast_iff (a b : Fin 15) : acFast a b = true ↔ anticomm4 (pauliP a) (pauliP b) := by
  have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp ac_row) a (List.mem_finRange a)))
    b (List.mem_finRange b)
  have hb := (andB_iff _ _).mp h2
  have hf : acFast a b = true → acB a b = true := (implB_iff _ _).mp hb.1
  have hg : acB a b = true → acFast a b = true := (implB_iff _ _).mp hb.2
  exact ⟨fun h => (acB_iff a b).mp (hf h), fun h => hg ((acB_iff a b).mpr h)⟩

/-! ### The Clifford-frame test and its bridge -/

/-- The Clifford-frame predicate as one Bool test. -/
def cfB (a b c d : Fin 15) : Bool :=
  decide (a < b) && decide (b < c) && decide (c < d) &&
  acFast a b && acFast a c && acFast a d && acFast b c && acFast b d && acFast c d

theorem cfB_iff (a b c d : Fin 15) : cfB a b c d = true ↔ IsCliffordFrame a b c d := by
  unfold cfB IsCliffordFrame
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
      (acFast_iff a b).mp h4, (acFast_iff a c).mp h5, (acFast_iff a d).mp h6,
      (acFast_iff b c).mp h7, (acFast_iff b d).mp h8, (acFast_iff c d).mp h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩,
      (acFast_iff a b).mpr h4⟩, (acFast_iff a c).mpr h5⟩, (acFast_iff a d).mpr h6⟩,
      (acFast_iff b c).mpr h7⟩, (acFast_iff b d).mpr h8⟩, (acFast_iff c d).mpr h9⟩

/-! ### T.QB.0.3 — the four frame statements -/

set_option maxHeartbeats 2000000 in
theorem frames_sound_row : (allFrames.all (fun f => cfB f.1 f.2.1 f.2.2.1 f.2.2.2)) = true := by
  decide

/-- Every frame of the list is a Clifford frame. -/
theorem T_QB_0_3_frames_sound : T_QB_0_3_frames_sound_stmt := by
  unfold T_QB_0_3_frames_sound_stmt
  intro f hf
  exact (cfB_iff f.1 f.2.1 f.2.2.1 f.2.2.2).mp ((List.all_eq_true.mp frames_sound_row) f hf)

set_option maxHeartbeats 4000000 in
theorem frames_complete_row :
    ((List.finRange 15).all (fun a => (List.finRange 15).all (fun b =>
      (List.finRange 15).all (fun c => (List.finRange 15).all (fun d =>
        implB (cfB a b c d) (memFramesB (a, b, c, d) allFrames)))))) = true := by
  decide

/-- The list is complete: every Clifford frame occurs in it. -/
theorem T_QB_0_3_frames_complete : T_QB_0_3_frames_complete_stmt := by
  unfold T_QB_0_3_frames_complete_stmt
  intro a b c d h
  have hcf : cfB a b c d = true := (cfB_iff a b c d).mpr h
  have r1 := (List.all_eq_true.mp frames_complete_row) a (List.mem_finRange a)
  have r2 := (List.all_eq_true.mp r1) b (List.mem_finRange b)
  have r3 := (List.all_eq_true.mp r2) c (List.mem_finRange c)
  have r4 := (List.all_eq_true.mp r3) d (List.mem_finRange d)
  have hm : memFramesB (a, b, c, d) allFrames = true := (implB_iff _ _).mp r4 hcf
  exact memFramesB_sound (a, b, c, d) allFrames hm

/-- The canonical frame: its four directions, its chirality operator in the
briefed order and in increasing order, and its membership in the list. -/
theorem T_QB_0_3_F0 : T_QB_0_3_F0_stmt := by
  unfold T_QB_0_3_F0_stmt
  refine ⟨(mEqB_iff (pauliP F0.1) (P 1 2)).mp (by decide),
          (mEqB_iff (pauliP F0.2.1) (P 2 2)).mp (by decide),
          (mEqB_iff (pauliP F0.2.2.1) (P 3 2)).mp (by decide),
          (mEqB_iff (pauliP F0.2.2.2) (P 0 1)).mp (by decide),
          (mEqB_iff (gammaF F0) (P 0 3)).mp (by decide),
          (mEqB_iff (gammaF F0sorted) (mNeg (P 0 3))).mp (by decide),
          memFramesB_sound F0sorted allFrames (by decide)⟩

/-! ### The chirality-swap statement -/

/-- Commutation with the swap operator, as a Bool test. -/
def commB (f : Frame) : Bool := mEqB (mComm (gammaF f) S_mat) (mZero 4)

/-- The chirality operator is plus or minus a diagonal space direction. -/
def swapDirB (f : Frame) : Bool :=
  (List.finRange 3).any (fun i =>
    mEqB (gammaF f) (P (succ3 i) (succ3 i)) ||
    mEqB (gammaF f) (mNeg (P (succ3 i) (succ3 i))))

theorem commB_iff (f : Frame) : commB f = true ↔ mEq (comm4 (gammaF f) S_mat) (mZero 4) :=
  mEqB_iff (mComm (gammaF f) S_mat) (mZero 4)

theorem swapDirB_iff (f : Frame) :
    swapDirB f = true ↔
      ∃ i : Fin 3,
        mEq (gammaF f) (P (succ3 i) (succ3 i)) ∨
        mEq (gammaF f) (mNeg (P (succ3 i) (succ3 i))) := by
  unfold swapDirB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    rcases (orB_iff _ _).mp hi with h1 | h2
    · exact ⟨i, Or.inl ((mEqB_iff _ _).mp h1)⟩
    · exact ⟨i, Or.inr ((mEqB_iff _ _).mp h2)⟩
  · rintro ⟨i, h1 | h2⟩
    · exact ⟨i, List.mem_finRange i, (orB_iff _ _).mpr (Or.inl ((mEqB_iff _ _).mpr h1))⟩
    · exact ⟨i, List.mem_finRange i, (orB_iff _ _).mpr (Or.inr ((mEqB_iff _ _).mpr h2))⟩

set_option maxHeartbeats 2000000 in
theorem cs_fwd : (allFrames.all (fun f => implB (commB f) (swapDirB f))) = true := by decide

set_option maxHeartbeats 2000000 in
theorem cs_bwd : (allFrames.all (fun f => implB (swapDirB f) (commB f))) = true := by decide

/-- A chirality operator commutes with the swap exactly when it is plus or minus
one of the three diagonal directions of the space part. -/
theorem T_QB_0_3_chirality_swap : T_QB_0_3_chirality_swap_stmt := by
  unfold T_QB_0_3_chirality_swap_stmt
  intro f hf
  have hfwd := (implB_iff _ _).mp ((List.all_eq_true.mp cs_fwd) f hf)
  have hbwd := (implB_iff _ _).mp ((List.all_eq_true.mp cs_bwd) f hf)
  constructor
  · intro hc
    exact (swapDirB_iff f).mp (hfwd ((commB_iff f).mpr hc))
  · intro hd
    exact (commB_iff f).mp (hbwd ((swapDirB_iff f).mpr hd))

end QB0

end Qubiticks
