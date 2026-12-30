import Qubiticks.Era0.Strata0_Bitic.BT2_Stone_Proofs

/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — PROOFS, module 2 of 4: cut-level helpers and T.BT.2.2.

Pure move split of BT2_Continuum_Proofs.lean: no proof, statement, name or tactic was
changed.  This module holds the cut-level helpers (cEq/cLe/cAdd/cNeg/cSup congruence and
the downward-closure and no-greatest-element facts of the constructed cuts, the located
descent machinery) and the T.BT.2.2 theorems that are not about cMul.

Axiom ceiling for this tier: {propext, Quot.sound}.
-/

namespace Qubiticks


-- ---------------------------------------------------------------------------
-- T.BT.2.2 — the cut order is a preorder and the family supremum is complete
-- ---------------------------------------------------------------------------

theorem T_BT_2_2_cEq_refl (a : Cut) : T_BT_2_2_cEq_refl_stmt a := by
  have hself : cEq a a := fun q => Iff.rfl
  exact hself


theorem T_BT_2_2_cEq_symm (a b : Cut) : T_BT_2_2_cEq_symm_stmt a b := by
  intro h
  have hswap : cEq b a := fun q => (h q).symm
  exact hswap


theorem T_BT_2_2_cEq_trans (a b c : Cut) : T_BT_2_2_cEq_trans_stmt a b c := by
  intro h1 h2
  have hcomp : cEq a c := fun q => (h1 q).trans (h2 q)
  exact hcomp


theorem T_BT_2_2_cLe_refl (a : Cut) : T_BT_2_2_cLe_refl_stmt a := by
  have hself : cLe a a := fun q hq => hq
  exact hself


theorem T_BT_2_2_cLe_trans (a b c : Cut) : T_BT_2_2_cLe_trans_stmt a b c := by
  intro h1 h2
  have hcomp : cLe a c := fun q hq => h2 q (h1 q hq)
  exact hcomp


theorem T_BT_2_2_cLe_iff_of_cEq (a a' b b' : Cut) :
    T_BT_2_2_cLe_iff_of_cEq_stmt a a' b b' := by
  intro ha hb
  have hforward : cLe a b → cLe a' b' := by
    intro h q hq
    exact (hb q).mp (h q ((ha q).mpr hq))
  have hbackward : cLe a' b' → cLe a b := by
    intro h q hq
    exact (hb q).mpr (h q ((ha q).mp hq))
  exact ⟨hforward, hbackward⟩


theorem T_BT_2_2_cSup_upper (A : Cut → Prop) : T_BT_2_2_cSup_upper_stmt A := by
  intro c hc q hq
  have hmember : (cSup A).L q := ⟨c, hc, hq⟩
  exact hmember


theorem T_BT_2_2_cSup_least (A : Cut → Prop) (b : Cut) :
    T_BT_2_2_cSup_least_stmt A b := by
  intro hub q hq
  obtain ⟨c, hc, hcq⟩ := hq
  have hbound : b.L q := hub c hc q hcq
  exact hbound


theorem T_BT_2_2_cSup_isCut (A : Cut → Prop) : T_BT_2_2_cSup_isCut_stmt A := by
  intro hne hcuts hbound
  have hrespects : respects (cSup A) := by
    intro p q hpq
    constructor
    · rintro ⟨c, hc, hcq⟩
      exact ⟨c, hc, ((hcuts c hc).1 p q hpq).mp hcq⟩
    · rintro ⟨c, hc, hcq⟩
      exact ⟨c, hc, ((hcuts c hc).1 p q hpq).mpr hcq⟩
  have hnonempty : nonempty (cSup A) := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨q, hq⟩ := (hcuts c hc).2.1
    exact ⟨q, c, hc, hq⟩
  have hbounded : bounded (cSup A) := by
    obtain ⟨b, hbcut, hle⟩ := hbound
    obtain ⟨q, hq⟩ := hbcut.2.2.1
    refine ⟨q, ?_⟩
    rintro r ⟨c, hc, hcr⟩
    exact hq r (hle c hc r hcr)
  have hdownward : downward (cSup A) := by
    rintro q r ⟨c, hc, hcq⟩ hqr
    exact ⟨c, hc, (hcuts c hc).2.2.2.1 q r hcq hqr⟩
  have hno_max : no_max (cSup A) := by
    rintro q ⟨c, hc, hcq⟩
    obtain ⟨r, hr, hqr⟩ := (hcuts c hc).2.2.2.2 q hcq
    exact ⟨r, ⟨c, hc, hr⟩, hqr⟩
  exact ⟨hrespects, hnonempty, hbounded, hdownward, hno_max⟩


theorem T_BT_2_2_cSup_unique (A : Cut → Prop) (b : Cut) :
    T_BT_2_2_cSup_unique_stmt A b := by
  intro hbcut hub hleast
  have hbelow : cLe (cSup A) b := T_BT_2_2_cSup_least A b hub
  have habove : cLe b (cSup A) := hleast (cSup A) (T_BT_2_2_cSup_upper A)
  refine fun q => ⟨?_, ?_⟩
  · intro hq
    exact hbelow q hq
  · intro hq
    exact habove q hq


-- ---------------------------------------------------------------------------
-- T.BT.2.2 — the rational cuts and the cut operations
-- ---------------------------------------------------------------------------

theorem T_BT_2_2_ofRat_respects (r : RatV3) : T_BT_2_2_ofRat_respects_stmt r := by
  have hcongr : ∀ p q, qEq p q → ((ofRat r).L p ↔ (ofRat r).L q) := by
    intro p q hpq
    exact bt2_qLt_congr_left hpq
  exact hcongr


theorem T_BT_2_2_ofRat_nonempty (r : RatV3) : T_BT_2_2_ofRat_nonempty_stmt r := by
  obtain ⟨q, hq⟩ := bt2_qExists_below r
  have hmem : (ofRat r).L q := hq
  exact ⟨q, hmem⟩


theorem T_BT_2_2_ofRat_bounded (r : RatV3) : T_BT_2_2_ofRat_bounded_stmt r := by
  refine ⟨qAdd r qOne, ?_⟩
  intro q hq
  have hupper : qLt r (qAdd r qOne) := bt2_qAdd_one r
  exact bt2_qLt_trans hq hupper


theorem T_BT_2_2_ofRat_downward (r : RatV3) : T_BT_2_2_ofRat_downward_stmt r := by
  intro q t hq hqt
  have hqmem : (ofRat r).L q := hq
  have hstep : qLt t r := bt2_qLt_trans hqt hqmem
  exact hstep


theorem T_BT_2_2_ofRat_no_max (r : RatV3) : T_BT_2_2_ofRat_no_max_stmt r := by
  intro q hq
  obtain ⟨t, hqt, htr⟩ := bt2_qLt_mid hq
  have hmem : (ofRat r).L t := htr
  have hgt : qLt q t := hqt
  exact ⟨t, hmem, hgt⟩


theorem T_BT_2_2_ofRat_isCut (r : RatV3) : T_BT_2_2_ofRat_isCut_stmt r := by
  have h1 : respects (ofRat r) := T_BT_2_2_ofRat_respects r
  have h2 : nonempty (ofRat r) := T_BT_2_2_ofRat_nonempty r
  have h3 : bounded (ofRat r) := T_BT_2_2_ofRat_bounded r
  have h4 : downward (ofRat r) := T_BT_2_2_ofRat_downward r
  have h5 : no_max (ofRat r) := T_BT_2_2_ofRat_no_max r
  exact ⟨h1, h2, h3, h4, h5⟩


theorem T_BT_2_2_cAdd_respects (a b : Cut) : T_BT_2_2_cAdd_respects_stmt a b := by
  intro _ha _hb p q hpq
  have hcongr : ∀ t, qLt p t ↔ qLt q t := fun t => bt2_qLt_congr_left (c := t) hpq
  constructor
  · rintro ⟨x, y, hax, hby, hpxy⟩
    exact ⟨x, y, hax, hby, (hcongr (qAdd x y)).mp hpxy⟩
  · rintro ⟨x, y, hax, hby, hqxy⟩
    exact ⟨x, y, hax, hby, (hcongr (qAdd x y)).mpr hqxy⟩


theorem T_BT_2_2_cAdd_nonempty (a b : Cut) : T_BT_2_2_cAdd_nonempty_stmt a b := by
  intro ha hb
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hmem : (cAdd a b).L (qSub (qAdd x y) qOne) :=
    ⟨x, y, hx, hy, bt2_qSub_one (qAdd x y)⟩
  exact ⟨qSub (qAdd x y) qOne, hmem⟩


theorem T_BT_2_2_cAdd_bounded (a b : Cut) : T_BT_2_2_cAdd_bounded_stmt a b := by
  intro ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨qAdd u v, ?_⟩
  rintro q ⟨x, y, hax, hby, hq⟩
  have hbound : qLt (qAdd x y) (qAdd u v) := bt2_qAdd_lt_add (hu x hax) (hv y hby)
  exact bt2_qLt_trans hq hbound


theorem T_BT_2_2_cAdd_downward (a b : Cut) : T_BT_2_2_cAdd_downward_stmt a b := by
  intro _ha _hb q r hq hqr
  obtain ⟨x, y, hax, hby, hqxy⟩ := hq
  have hbelow : cLe (ofRat q) (cAdd a b) := fun s hs => ⟨x, y, hax, hby, bt2_qLt_trans hs hqxy⟩
  exact hbelow r hqr


theorem T_BT_2_2_cAdd_no_max (a b : Cut) : T_BT_2_2_cAdd_no_max_stmt a b := by
  intro _ha _hb q hq
  obtain ⟨x, y, hax, hby, hqxy⟩ := hq
  obtain ⟨t, hqt, htx⟩ := bt2_qLt_mid hqxy
  have hmem : (cAdd a b).L t := ⟨x, y, hax, hby, htx⟩
  exact ⟨t, hmem, hqt⟩


theorem T_BT_2_2_cAdd_isCut (a b : Cut) : T_BT_2_2_cAdd_isCut_stmt a b := by
  intro ha hb
  have h1 : respects (cAdd a b) := T_BT_2_2_cAdd_respects a b ha.1 hb.1
  have h2 : nonempty (cAdd a b) := T_BT_2_2_cAdd_nonempty a b ha.2.1 hb.2.1
  have h3 : bounded (cAdd a b) := T_BT_2_2_cAdd_bounded a b ha.2.2.1 hb.2.2.1
  have h4 : downward (cAdd a b) := T_BT_2_2_cAdd_downward a b ha.2.2.2.1 hb.2.2.2.1
  have h5 : no_max (cAdd a b) := T_BT_2_2_cAdd_no_max a b ha.2.2.2.2 hb.2.2.2.2
  exact ⟨h1, h2, h3, h4, h5⟩


theorem T_BT_2_2_cNeg_respects (a : Cut) : T_BT_2_2_cNeg_respects_stmt a := by
  intro p q hpq
  have hiff : (cNeg a).L p ↔ (cNeg a).L q := by
    constructor
    · rintro ⟨r, hr, hpr⟩
      exact ⟨r, hr, (bt2_qLt_congr_left hpq).mp hpr⟩
    · rintro ⟨r, hr, hqr⟩
      exact ⟨r, hr, (bt2_qLt_congr_left hpq).mpr hqr⟩
  exact hiff


theorem T_BT_2_2_cNeg_nonempty (a : Cut) : T_BT_2_2_cNeg_nonempty_stmt a := by
  intro hb
  obtain ⟨u, hu⟩ := hb
  have hmem : (cNeg a).L (qSub (qNeg u) qOne) := ⟨u, hu, bt2_qSub_one (qNeg u)⟩
  exact ⟨qSub (qNeg u) qOne, hmem⟩


theorem T_BT_2_2_cNeg_bounded (a : Cut) : T_BT_2_2_cNeg_bounded_stmt a := by
  intro ha
  obtain ⟨x, hx⟩ := ha
  have hle : cLe (cNeg a) (ofRat (qNeg x)) := by
    rintro q ⟨r, hr, hqr⟩
    exact bt2_qLt_trans hqr (bt2_qNeg_lt_neg (hr x hx))
  exact ⟨qNeg x, hle⟩


theorem T_BT_2_2_cNeg_downward (a : Cut) : T_BT_2_2_cNeg_downward_stmt a := by
  intro q r hq hqr
  have hmem : (cNeg a).L q := hq
  obtain ⟨s, hs, hqs⟩ := hmem
  have hstep : qLt r (qNeg s) := bt2_qLt_trans hqr hqs
  exact ⟨s, hs, hstep⟩


theorem T_BT_2_2_cNeg_no_max (a : Cut) : T_BT_2_2_cNeg_no_max_stmt a := by
  intro q hq
  obtain ⟨s, hs, hqs⟩ := hq
  obtain ⟨t, hqt, hts⟩ := bt2_qLt_mid hqs
  have hmem : (cNeg a).L t := ⟨s, hs, hts⟩
  exact ⟨t, hmem, hqt⟩


theorem T_BT_2_2_cNeg_isCut (a : Cut) : T_BT_2_2_cNeg_isCut_stmt a := by
  intro ha
  have h1 : respects (cNeg a) := T_BT_2_2_cNeg_respects a
  have h2 : nonempty (cNeg a) := T_BT_2_2_cNeg_nonempty a ha.2.2.1
  have h3 : bounded (cNeg a) := T_BT_2_2_cNeg_bounded a ha.2.1
  have h4 : downward (cNeg a) := T_BT_2_2_cNeg_downward a
  have h5 : no_max (cNeg a) := T_BT_2_2_cNeg_no_max a
  exact ⟨h1, h2, h3, h4, h5⟩


theorem T_BT_2_2_ofRat_neg (p : RatV3) : T_BT_2_2_ofRat_neg_stmt p := by
  intro q
  constructor
  · intro hq
    have hupper : upper (ofRat p) p := fun s hs => hs
    exact ⟨p, hupper, hq⟩
  · rintro ⟨r, hr, hqr⟩
    have hle : qLe p r := by
      refine bt2_qLe_of_not_lt ?_
      intro hrp
      exact bt2_qLt_irrefl r (hr r hrp)
    have hneg : qLe (qNeg r) (qNeg p) := bt2_qLe_neg hle
    exact bt2_qLt_of_lt_le hqr hneg


theorem T_BT_2_2_cAdd_assoc (a b c : Cut) : T_BT_2_2_cAdd_assoc_stmt a b c := by
  intro q
  constructor
  · rintro ⟨x, z, hx, hz, hq⟩
    obtain ⟨u, v, hau, hbv, hxu⟩ := hx
    have h1 : qLt q (qAdd (qAdd u v) z) := bt2_qLt_trans hq (bt2_qLt_add_right hxu)
    have h2 : qLt q (qAdd u (qAdd v z)) := (bt2_qLt_congr_right (bt2_qAdd_assoc u v z)).mp h1
    have h3 : qLt (qSub q u) (qAdd v z) := (bt2_qLt_sub_iff (q := q) (u := u) (y := qAdd v z)).mpr h2
    obtain ⟨y, hy1, hy2⟩ := bt2_qLt_mid h3
    exact ⟨u, y, hau, ⟨v, z, hbv, hz, hy2⟩,
      (bt2_qLt_sub_iff (q := q) (u := u) (y := y)).mp hy1⟩
  · rintro ⟨u, y, hau, hy, hq⟩
    obtain ⟨v, z, hbv, hcz, hyvz⟩ := hy
    have h1 : qLt q (qAdd u (qAdd v z)) := bt2_qLt_trans hq (bt2_qLt_add_left hyvz)
    have h2 : qLt q (qAdd (qAdd u v) z) := (bt2_qLt_congr_right (bt2_qAdd_assoc u v z).symm).mp h1
    have h2' : qLt q (qAdd z (qAdd u v)) :=
      (bt2_qLt_congr_right (bt2_qAdd_comm (qAdd u v) z)).mp h2
    have h3 : qLt (qSub q z) (qAdd u v) :=
      (bt2_qLt_sub_iff (q := q) (u := z) (y := qAdd u v)).mpr h2'
    obtain ⟨x, hx1, hx2⟩ := bt2_qLt_mid h3
    exact ⟨x, z, ⟨u, v, hau, hbv, hx2⟩, hcz,
      (bt2_qLt_congr_right (bt2_qAdd_comm z x)).mp
        ((bt2_qLt_sub_iff (q := q) (u := z) (y := x)).mp hx1)⟩


theorem T_BT_2_2_ofRat_zero : T_BT_2_2_ofRat_zero_stmt := by
  have hdef : cEq (ofRat qZero) zero := fun q => Iff.rfl
  exact hdef


theorem T_BT_2_2_ofRat_one : T_BT_2_2_ofRat_one_stmt := by
  have hdef : cEq (ofRat qOne) one := fun q => Iff.rfl
  exact hdef


theorem T_BT_2_2_cAdd_comm (a b : Cut) : T_BT_2_2_cAdd_comm_stmt a b := by
  have hswap : ∀ x y : RatV3, qEq (qAdd x y) (qAdd y x) := fun x y => bt2_qAdd_comm x y
  intro q
  constructor
  · rintro ⟨x, y, hax, hby, hq⟩
    exact ⟨y, x, hby, hax, (bt2_qLt_congr_right (hswap x y)).mp hq⟩
  · rintro ⟨x, y, hby, hax, hq⟩
    exact ⟨y, x, hax, hby, (bt2_qLt_congr_right (hswap y x)).mpr hq⟩


theorem T_BT_2_2_cAdd_neg_le (a : Cut) : T_BT_2_2_cAdd_neg_le_stmt a := by
  intro q hq
  obtain ⟨x, y, hax, hy, hqxy⟩ := hq
  obtain ⟨s, hs, hys⟩ := hy
  have hx : qLt x s := hs x hax
  have hsum : qLt (qAdd x y) qZero := bt2_qAdd_neg_zero hx hys
  exact bt2_qLt_trans hqxy hsum


theorem T_BT_2_2_cAdd_zero (a : Cut) : T_BT_2_2_cAdd_zero_stmt a := by
  intro ha
  have hdown : downward a := ha.2.2.2.1
  have hnmax : no_max a := ha.2.2.2.2
  intro q
  constructor
  · rintro ⟨x, y, hax, hy, hqxy⟩
    have hlt : qLt (qAdd x y) x := by
      have h1 : qLt (qAdd x y) (qAdd x qZero) := bt2_qLt_add_left hy
      exact (bt2_qLt_congr_right (bt2_qAdd_zero x)).mp h1
    exact hdown x q hax (bt2_qLt_trans hqxy hlt)
  · intro hq
    obtain ⟨x, hax, hqx⟩ := hnmax q hq
    obtain ⟨d, hqd, hdx⟩ := bt2_qLt_mid hqx
    refine ⟨x, qSub d x, hax, bt2_qSub_lt_zero hdx, ?_⟩
    exact (bt2_qLt_congr_right (bt2_qAdd_sub_self x d)).mpr hqd


theorem T_BT_2_2_ofRat_lt (p q : RatV3) : T_BT_2_2_ofRat_lt_stmt p q := by
  intro hpq
  obtain ⟨m, hpm, hmq⟩ := bt2_qLt_mid hpq
  have hmem : qLt p m := hpm
  have hle : cLe (ofRat p) (ofRat q) := fun r hr => bt2_qLt_trans hr hpq
  refine ⟨m, hmq, ?_⟩
  intro hmp
  exact bt2_qLt_irrefl p (bt2_qLt_trans hmem hmp)


theorem T_BT_2_2_ofRat_le (p q : RatV3) : T_BT_2_2_ofRat_le_stmt p q := by
  intro hpq r hr
  have hmem : (ofRat p).L r := hr
  have hstep : (ofRat p).L r → (ofRat q).L r := fun h => bt2_qLt_of_lt_le h hpq
  exact hstep hmem


theorem T_BT_2_2_ofRat_inj (p q : RatV3) : T_BT_2_2_ofRat_inj_stmt p q := by
  intro h
  have h1 : ¬ qLt p q := by
    intro hpq
    obtain ⟨m, hpm, hmq⟩ := bt2_qLt_mid hpq
    have hmp : qLt m p := (h m).mpr hmq
    exact bt2_qLt_irrefl p (bt2_qLt_trans hpm hmp)
  have h2 : ¬ qLt q p := by
    intro hqp
    obtain ⟨m, hqm, hmp⟩ := bt2_qLt_mid hqp
    have hmq : qLt m q := (h m).mp hmp
    exact bt2_qLt_irrefl q (bt2_qLt_trans hqm hmq)
  exact bt2_qLt_trichotomy h1 h2


theorem T_BT_2_2_ofRat_add (p q : RatV3) : T_BT_2_2_ofRat_add_stmt p q := by
  intro r
  constructor
  · intro hr
    obtain ⟨x, y, hx, hy, hxy⟩ := bt2_qSplit hr
    have hmem : (cAdd (ofRat p) (ofRat q)).L r := ⟨x, y, hx, hy, hxy⟩
    exact hmem
  · rintro ⟨x, y, hx, hy, hr⟩
    have hsum : qLt (qAdd x y) (qAdd p q) := bt2_qAdd_lt_add hx hy
    exact bt2_qLt_trans hr hsum


theorem T_BT_2_2_ofRat_sub (p q : RatV3) : T_BT_2_2_ofRat_sub_stmt p q := by
  intro r
  constructor
  · intro hr
    obtain ⟨x, y, hx, hy, hxy⟩ := bt2_qSplit hr
    have hupper : upper (ofRat q) q := fun s hs => hs
    exact ⟨x, y, hx, ⟨q, hupper, hy⟩, hxy⟩
  · rintro ⟨x, y, hx, hy, hr⟩
    obtain ⟨s, hs, hys⟩ := hy
    have hle : qLe q s := bt2_qLe_of_upper q s hs
    have hneg : qLe (qNeg s) (qNeg q) := bt2_qLe_neg hle
    have hy' : qLt y (qNeg q) := bt2_qLt_of_lt_le hys hneg
    have hsum : qLt (qAdd x y) (qAdd p (qNeg q)) := bt2_qAdd_lt_add hx hy'
    exact bt2_qLt_trans hr hsum


def bt2_shift (M d : RatV3) (k : Nat) : RatV3 := qAdd M (qMul (qOfInt (((k : Nat) : Int))) d)


theorem bt2_shift_zero (M d : RatV3) : qEq (bt2_shift M d 0) M := by
  show qEq (qAdd M (qMul (qOfInt ((0 : Nat) : Int)) d)) M
  have h1 : qEq (qMul (qOfInt ((0 : Nat) : Int)) d) qZero := by
    simp only [qOfInt, qEq, qMul, qZero, Int.natCast_one, Int.natCast_zero, Int.mul_one,
      Int.zero_mul]
  exact bt2_qEq_trans (bt2_qAdd_congr_right h1) (bt2_qAdd_zero M)


theorem bt2_shift_succ (M d : RatV3) (k : Nat) :
    qEq (bt2_shift M d (k + 1)) (qAdd (bt2_shift M d k) d) := by
  show qEq (qAdd M (qMul (qOfInt (((k + 1 : Nat) : Int))) d))
      (qAdd (qAdd M (qMul (qOfInt (((k : Nat) : Int))) d)) d)
  have hk : (((k + 1 : Nat)) : Int) = ((k : Nat) : Int) + 1 := Int.natCast_add k 1
  have h1 : qEq (qMul (qOfInt (((k : Nat) : Int) + 1)) d)
      (qAdd (qMul (qOfInt ((k : Nat) : Int)) d) d) := by
    have h2 : qEq (qOfInt (((k : Nat) : Int) + 1)) (qAdd (qOfInt ((k : Nat) : Int)) qOne) := by
      simp only [qOfInt, qAdd, qOne, qEq, Int.natCast_one, Int.mul_one]
      ac_rfl
    have h3 : qEq (qMul (qOfInt (((k : Nat) : Int) + 1)) d)
        (qMul (qAdd (qOfInt ((k : Nat) : Int)) qOne) d) := bt2_qMul_congr_left h2
    have h4 : qEq (qMul (qAdd (qOfInt ((k : Nat) : Int)) qOne) d)
        (qAdd (qMul (qOfInt ((k : Nat) : Int)) d) d) := by
      have h5 : qEq (qMul (qAdd (qOfInt ((k : Nat) : Int)) qOne) d)
          (qMul d (qAdd (qOfInt ((k : Nat) : Int)) qOne)) := bt2_qMul_comm _ _
      have h6 : qEq (qMul d (qAdd (qOfInt ((k : Nat) : Int)) qOne))
          (qAdd (qMul d (qOfInt ((k : Nat) : Int))) (qMul d qOne)) :=
        bt2_qMul_distrib d (qOfInt ((k : Nat) : Int)) qOne
      have h7 : qEq (qAdd (qMul d (qOfInt ((k : Nat) : Int))) (qMul d qOne))
          (qAdd (qMul d (qOfInt ((k : Nat) : Int))) d) :=
        bt2_qAdd_congr_right (bt2_qMul_one d)
      have h8 : qEq (qAdd (qMul d (qOfInt ((k : Nat) : Int))) d)
          (qAdd (qMul (qOfInt ((k : Nat) : Int)) d) d) :=
        bt2_qAdd_congr_left (bt2_qMul_comm d (qOfInt ((k : Nat) : Int)))
      exact bt2_qEq_trans (bt2_qEq_trans h5 h6) (bt2_qEq_trans h7 h8)
    exact bt2_qEq_trans h3 h4
  rw [hk]
  exact bt2_qEq_trans (bt2_qAdd_congr_right h1)
    (bt2_qEq_symm (bt2_qAdd_assoc M (qMul (qOfInt (((k : Nat) : Int))) d) d))


theorem bt2_shift_congr (M M' d : RatV3) (k : Nat) (h : qEq M M') :
    qEq (bt2_shift M d k) (bt2_shift M' d k) := bt2_qAdd_congr_left h


theorem bt2_shift_add (M d : RatV3) (k n : Nat) :
    qEq (bt2_shift M d (k + n)) (bt2_shift (bt2_shift M d k) d n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact (bt2_shift_zero (bt2_shift M d k) d).symm
  | succ n ih =>
    rw [Nat.add_succ]
    exact bt2_qEq_trans (bt2_shift_succ M d (k + n))
      (bt2_qEq_trans (bt2_qAdd_congr_left ih)
        (bt2_qEq_symm (bt2_shift_succ (bt2_shift M d k) d n)))


def bt2_count (T d : RatV3) : Nat := T.num.natAbs * d.den + 1


theorem bt2_count_lt {T d : RatV3} (hT : qLt qZero T) (hd : qLt d qZero) :
    qLt T (qMul (qOfInt (((bt2_count T d : Nat) : Int))) (qNeg d)) := by
  have hn : (0 : Int) < T.num := (bt2_qLt_zero_iff T).mp hT
  have hd0 : d.num < 0 := by
    have h1 := hd
    simp only [qLt, qZero, Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
    exact h1
  have he : (0 : Int) < -d.num := by omega
  have htd : (0 : Int) < (T.den : Int) := by have := T.den_pos; omega
  have hdd : (0 : Int) ≤ (d.den : Int) := by have := d.den_pos; omega
  have ht1 : (((T.num.natAbs : Nat) : Int)) = T.num := Int.natAbs_of_nonneg (Int.le_of_lt hn)
  have hY : (1 : Int) ≤ -d.num * (T.den : Int) := by
    have h1 : (0 : Int) < -d.num * (T.den : Int) := Int.mul_pos he htd
    omega
  have hX : (0 : Int) ≤ T.num * (d.den : Int) := Int.mul_nonneg (Int.le_of_lt hn) hdd
  have hXY : T.num * (d.den : Int) ≤ (T.num * (d.den : Int)) * (-d.num * (T.den : Int)) := by
    calc T.num * (d.den : Int) = (T.num * (d.den : Int)) * 1 := by rw [Int.mul_one]
      _ ≤ (T.num * (d.den : Int)) * (-d.num * (T.den : Int)) :=
            Int.mul_le_mul_of_nonneg_left hY hX
  have hXYZ : (T.num * (d.den : Int)) * (-d.num * (T.den : Int))
      < (T.num * (d.den : Int) + 1) * (-d.num * (T.den : Int)) := by
    rw [Int.add_mul]
    have hZ : (0 : Int) < -d.num * (T.den : Int) := Int.mul_pos he htd
    omega
  simp only [qLt, qMul, qOfInt, qNeg, bt2_count, Int.natCast_mul, Int.natCast_add,
    Int.natCast_one, Int.one_mul]
  rw [ht1]
  rw [show (T.num * (d.den : Int) + 1) * -d.num * (T.den : Int)
      = (T.num * (d.den : Int) + 1) * (-d.num * (T.den : Int)) from by ac_rfl]
  exact Int.lt_of_le_of_lt hXY hXYZ


theorem bt2_upper_of_not_mem {a : Cut} (hloc : Located a) (hnm : no_max a) {v : RatV3}
    (h : ¬ a.L v) : upper a v := by
  intro s hs
  refine Decidable.byContradiction (fun hcon => ?_)
  have hvs : qLe v s := bt2_qLe_of_not_lt hcon
  obtain ⟨w, hw, hsw⟩ := hnm s hs
  have hvw : qLt v w :=
    Decidable.byContradiction (fun hc2 => hcon (bt2_qLt_of_lt_le hsw (bt2_qLe_of_not_lt hc2)))
  rcases hloc v w hvw with hv | hw2
  · exact h hv
  · exact hw2 hw


theorem bt2_descent (a : Cut) (hloc : Located a) (hnm : no_max a) (q : RatV3) (hq : qLt q qZero) :
    ∀ (n : Nat) (M u : RatV3), upper a M → a.L u →
      qLt (bt2_shift M (qMul qHalf q) n) u →
      ∃ x r, a.L x ∧ upper a r ∧ qLt q (qSub x r) := by
  intro n
  induction n with
  | zero =>
    intro M u hM hu hlt
    have h1 : qLt M u := (bt2_qLt_congr_left (bt2_shift_zero M (qMul qHalf q))).mp hlt
    exact absurd (bt2_qLt_trans (hM u hu) h1) (bt2_qLt_irrefl u)
  | succ n ih =>
    intro M u hM hu hlt
    have hstep : qEq (bt2_shift M (qMul qHalf q) 1) (qAdd M (qMul qHalf q)) :=
      bt2_qEq_trans (bt2_shift_succ M (qMul qHalf q) 0)
        (bt2_qAdd_congr_left (bt2_shift_zero M (qMul qHalf q)))
    have hp : qLt (qAdd M q) (qAdd M (qMul qHalf q)) := bt2_qLt_add_left (bt2_qLt_neg_half hq)
    rcases hloc (qAdd M q) (qAdd M (qMul qHalf q)) hp with hres | hnot
    · obtain ⟨x, hax, hx⟩ := hnm (qAdd M q) hres
      exact ⟨x, M, hax, hM, (bt2_qLt_add_sub_iff (a := M) (x := q) (b := x)).mp hx⟩
    · have hup : upper a (qAdd M (qMul qHalf q)) := bt2_upper_of_not_mem hloc hnm hnot
      have hnew : qLt (bt2_shift (qAdd M (qMul qHalf q)) (qMul qHalf q) n) u := by
        have hnat : 1 + n = n + 1 := Nat.add_comm 1 n
        have hB : qLt (bt2_shift M (qMul qHalf q) (1 + n)) u := by
          rw [hnat]
          exact hlt
        have hC : qLt (bt2_shift (bt2_shift M (qMul qHalf q) 1) (qMul qHalf q) n) u :=
          (bt2_qLt_congr_left (bt2_shift_add M (qMul qHalf q) 1 n)).mp hB
        exact (bt2_qLt_congr_left (bt2_shift_congr _ _ _ n hstep)).mp hC
      exact ih (qAdd M (qMul qHalf q)) u hup hu hnew


theorem T_BT_2_2_cAdd_neg (a : Cut) : T_BT_2_2_cAdd_neg_stmt a := by
  intro ha
  have hle : cLe (cAdd a (cNeg a)) zero := T_BT_2_2_cAdd_neg_le a
  have hcut : IsCut a := ha.1
  have hloc : Located a := ha.2
  intro q
  constructor
  · intro hq
    exact hle q hq
  · intro hq
    obtain ⟨u, hu⟩ := hcut.2.1
    obtain ⟨M, hM⟩ := hcut.2.2.1
    have hT : qLt qZero (qSub M u) := bt2_qSub_pos (hM u hu)
    have hd : qLt (qMul qHalf q) qZero := bt2_qMul_half_zero hq
    let k : Nat := bt2_count (qSub M u) (qMul qHalf q)
    have hcnt : qLt (qSub M u)
        (qMul (qOfInt ((k : Nat) : Int)) (qNeg (qMul qHalf q))) := bt2_count_lt hT hd
    have hshift : qLt (qAdd M (qMul (qOfInt ((k : Nat) : Int)) (qMul qHalf q))) u := by
      have h1 : qLt (qNeg (qMul (qOfInt ((k : Nat) : Int))
          (qNeg (qMul qHalf q)))) (qNeg (qSub M u)) := bt2_qNeg_lt_neg hcnt
      have h2 : qLt (qMul (qOfInt ((k : Nat) : Int)) (qMul qHalf q))
          (qNeg (qSub M u)) :=
        (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qNeg_mul (qOfInt ((bt2_count (qSub M u)
          (qMul qHalf q) : Nat) : Int)) (qNeg (qMul qHalf q)))
          (bt2_qMul_congr_right (bt2_qNeg_neg (qMul qHalf q))))).mp h1
      have h3 : qLt (qMul (qOfInt ((k : Nat) : Int)) (qMul qHalf q))
          (qSub u M) := (bt2_qLt_congr_right (bt2_qSub_neg M u)).mpr h2
      exact (bt2_qLt_add_sub_iff (a := M)
        (x := qMul (qOfInt ((k : Nat) : Int)) (qMul qHalf q))
        (b := u)).mpr h3
    obtain ⟨x, r, hax, hr, hqr⟩ :=
      bt2_descent a hloc hcut.2.2.2.2 q hq (bt2_count (qSub M u) (qMul qHalf q)) M u hM hu hshift
    have hD : qLt qZero (qSub (qSub x r) q) := bt2_qSub_pos hqr
    have hε0 : qLt qZero (qMul qHalf (qSub (qSub x r) q)) := (bt2_qLt_zero_half _).mpr hD
    have hεD : qLt (qMul qHalf (qSub (qSub x r) q)) (qSub (qSub x r) q) := bt2_qHalf_lt_self hD
    have hmid : qLt (qAdd q (qMul qHalf (qSub (qSub x r) q))) (qSub x r) :=
      (bt2_qLt_add_sub_iff (a := q) (x := qMul qHalf (qSub (qSub x r) q)) (b := qSub x r)).mpr hεD
    have hbase : qLt q (qSub (qSub x r) (qMul qHalf (qSub (qSub x r) q))) :=
      (bt2_qLt_sub_right_iff (a := q) (b := qSub x r)
        (c := qMul qHalf (qSub (qSub x r) q))).mpr hmid
    have hlast : qLt q (qAdd x (qSub (qNeg r) (qMul qHalf (qSub (qSub x r) q)))) :=
      (bt2_qLt_congr_right
        (bt2_qEq_symm (bt2_qAdd_sub_sub x r (qMul qHalf (qSub (qSub x r) q))))).mp hbase
    have hneg : (cNeg a).L (qSub (qNeg r) (qMul qHalf (qSub (qSub x r) q))) :=
      ⟨r, hr, bt2_qSub_lt_self hε0⟩
    exact ⟨x, qSub (qNeg r) (qMul qHalf (qSub (qSub x r) q)), hax, hneg, hlast⟩


-- ---------------------------------------------------------------------------
-- the rational bracket lemma: a located cut is bracketed by two rational cuts
-- ---------------------------------------------------------------------------
theorem bt2_qLt_lt_add_iff {a x b : RatV3} : qLt b (qAdd a x) ↔ qLt (qSub b a) x := by
  constructor
  · intro h
    have h1 : qLt (qAdd b (qNeg a)) (qAdd (qAdd a x) (qNeg a)) := bt2_qLt_add_right h
    exact (bt2_qLt_congr_right (bt2_qEq_add_sub_self a x)).mp h1
  · intro h
    have h1 : qLt (qAdd (qSub b a) a) (qAdd x a) := bt2_qLt_add_right h
    have heq : qEq (qAdd (qSub b a) a) b :=
      bt2_qEq_trans (bt2_qAdd_comm (qSub b a) a) (bt2_qAdd_sub_self a b)
    have h2 : qLt b (qAdd x a) := (bt2_qLt_congr_left heq).mp h1
    exact (bt2_qLt_congr_right (bt2_qAdd_comm x a)).mp h2

theorem bt2_shift_succ_alt (x d : RatV3) (k : Nat) :
    qEq (bt2_shift x d (k + 1)) (bt2_shift (qAdd x d) d k) := by
  have ha : qEq (bt2_shift x d (k + 1)) (bt2_shift x d (1 + k)) := by
    rw [← Nat.add_comm 1 k]
  have hb : qEq (bt2_shift x d (1 + k)) (bt2_shift (bt2_shift x d 1) d k) :=
    bt2_shift_add x d 1 k
  have hc : qEq (bt2_shift x d 1) (qAdd x d) :=
    bt2_qEq_trans (bt2_shift_succ x d 0) (bt2_qAdd_congr_left (bt2_shift_zero x d))
  exact bt2_qEq_trans (bt2_qEq_trans ha hb) (bt2_shift_congr _ _ _ k hc)

theorem bt2_qAdd_half_sum (δ : RatV3) : qEq (qAdd (qMul qHalf δ) (qMul qHalf δ)) δ := by
  have h1 : qEq (qAdd (qMul qHalf δ) (qMul qHalf δ))
      (qAdd (qMul δ qHalf) (qMul δ qHalf)) :=
    bt2_qEq_trans (bt2_qAdd_congr_left (bt2_qMul_comm qHalf δ))
      (bt2_qAdd_congr_right (bt2_qMul_comm qHalf δ))
  have h2 : qEq (qAdd (qMul δ qHalf) (qMul δ qHalf)) (qMul δ (qAdd qHalf qHalf)) :=
    bt2_qEq_symm (bt2_qMul_distrib δ qHalf qHalf)
  have h3 : qEq (qMul δ (qAdd qHalf qHalf)) (qMul δ qOne) :=
    bt2_qMul_congr_right bt2_qHalf_half
  have h4 : qEq (qMul δ qOne) δ := bt2_qMul_one δ
  exact bt2_qEq_trans (bt2_qEq_trans h1 h2) (bt2_qEq_trans h3 h4)

theorem bt2_qAdd_half_half (x δ : RatV3) :
    qEq (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) (qAdd x δ) :=
  bt2_qEq_trans (bt2_qAdd_assoc x (qMul qHalf δ) (qMul qHalf δ))
    (bt2_qAdd_congr_right (bt2_qAdd_half_sum δ))

theorem locate_bracket (a : Cut) (h : IsReal a) (δ : RatV3) (hδ : qLt qZero δ) :
    ∃ x : RatV3, cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) := by
  obtain ⟨hcut, hloc⟩ := h
  have hnm : no_max a := hcut.2.2.2.2
  have hdown : downward a := hcut.2.2.2.1
  obtain ⟨x0, hx0⟩ := hcut.2.1
  obtain ⟨M, hM⟩ := hcut.2.2.1
  have hx0M : qLt x0 M := hM x0 hx0
  have hd : qLt qZero (qMul qHalf δ) := (bt2_qLt_zero_half δ).mpr hδ
  have he : qLt (qNeg (qMul qHalf δ)) qZero :=
    (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hd)
  have hT : qLt qZero (qSub M x0) := bt2_qSub_pos hx0M
  have hcount := bt2_count_lt hT he
  have hNd : qLt (qSub M x0)
      (qMul (qOfInt ((bt2_count (qSub M x0) (qNeg (qMul qHalf δ)) : Nat) : Int)) (qMul qHalf δ)) :=
    (bt2_qLt_congr_right
      (bt2_qMul_congr_right (bt2_qNeg_neg (qMul qHalf δ)))).mp hcount
  have hinit : qLt M (bt2_shift x0 (qMul qHalf δ)
      (bt2_count (qSub M x0) (qNeg (qMul qHalf δ)))) :=
    (bt2_qLt_lt_add_iff (a := x0)
      (x := qMul (qOfInt ((bt2_count (qSub M x0) (qNeg (qMul qHalf δ)) : Nat) : Int))
        (qMul qHalf δ)) (b := M)).mpr hNd
  have hgo : ∀ (k : Nat) (x : RatV3), a.L x → qLt M (bt2_shift x (qMul qHalf δ) k) →
      ∃ y : RatV3, cLe (ofRat y) a ∧ cLe a (ofRat (qAdd y δ)) := by
    intro k
    induction k with
    | zero =>
      intro x hx hk
      have h1 : qLt M x := (bt2_qLt_congr_right (bt2_shift_zero x (qMul qHalf δ))).mp hk
      exact absurd (bt2_qLt_trans (hM x hx) h1) (bt2_qLt_irrefl x)
    | succ k ih =>
      intro x hx hk
      have hshift : qLt (qAdd x (qMul qHalf δ))
          (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) := by
        have h0 := bt2_qLt_add_right (c := qAdd x (qMul qHalf δ)) hd
        have h1 : qLt (qAdd x (qMul qHalf δ))
            (qAdd (qMul qHalf δ) (qAdd x (qMul qHalf δ))) :=
          (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero (qAdd x (qMul qHalf δ)))
            (bt2_qAdd_zero (qAdd x (qMul qHalf δ))))).mp h0
        exact (bt2_qLt_congr_right (bt2_qAdd_comm (qMul qHalf δ)
          (qAdd x (qMul qHalf δ)))).mp h1
      rcases hloc (qAdd x (qMul qHalf δ)) (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) hshift
        with hres | hnot
      · have hk' : qLt M (bt2_shift (qAdd x (qMul qHalf δ)) (qMul qHalf δ) k) :=
          (bt2_qLt_congr_right (bt2_shift_succ_alt x (qMul qHalf δ) k)).mp hk
        exact ih (qAdd x (qMul qHalf δ)) hres hk'
      · have hup : upper a (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) :=
          bt2_upper_of_not_mem hloc hnm hnot
        have h1 : cLe (ofRat x) a := fun q hq => hdown x q hx hq
        have h2 : cLe a (ofRat (qAdd x δ)) := by
          intro q hq
          exact (bt2_qLt_congr_right (bt2_qAdd_half_half x δ)).mp (hup q hq)
        exact ⟨x, h1, h2⟩
  exact hgo (bt2_count (qSub M x0) (qNeg (qMul qHalf δ))) x0 hx0 hinit


-- ---------------------------------------------------------------------------
-- the bounded bracket: the descent also pins the centre between x0 and M
-- ---------------------------------------------------------------------------

theorem bt2_qLe_of_lt {a b : RatV3} (h : qLt a b) : qLe a b := by
  simp only [qLe, qLt] at h ⊢
  exact Int.le_of_lt h

theorem bt2_qLe_trans {a b c : RatV3} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 hb


theorem locate_bracket_bdd (a : Cut) (h : IsReal a) (x0 M δ : RatV3)
    (hx0 : a.L x0) (hM : upper a M) (hδ : qLt qZero δ) :
    ∃ x : RatV3, cLe (ofRat x) a ∧ cLe a (ofRat (qAdd x δ)) ∧
      qLe x0 x ∧ qLt x M := by
  obtain ⟨hcut, hloc⟩ := h
  have hnm : no_max a := hcut.2.2.2.2
  have hdown : downward a := hcut.2.2.2.1
  have hx0M : qLt x0 M := hM x0 hx0
  have hd : qLt qZero (qMul qHalf δ) := (bt2_qLt_zero_half δ).mpr hδ
  have hT : qLt qZero (qSub M x0) := bt2_qSub_pos hx0M
  have he : qLt (qNeg (qMul qHalf δ)) qZero :=
    (bt2_qLt_congr_right bt2_qNeg_zero).mp (bt2_qNeg_lt_neg hd)
  have hcount := bt2_count_lt hT he
  have hNd : qLt (qSub M x0)
      (qMul (qOfInt ((bt2_count (qSub M x0) (qNeg (qMul qHalf δ)) : Nat) : Int)) (qMul qHalf δ)) :=
    (bt2_qLt_congr_right
      (bt2_qMul_congr_right (bt2_qNeg_neg (qMul qHalf δ)))).mp hcount
  have hinit : qLt M (bt2_shift x0 (qMul qHalf δ)
      (bt2_count (qSub M x0) (qNeg (qMul qHalf δ)))) :=
    (bt2_qLt_lt_add_iff (a := x0)
      (x := qMul (qOfInt ((bt2_count (qSub M x0) (qNeg (qMul qHalf δ)) : Nat) : Int))
        (qMul qHalf δ)) (b := M)).mpr hNd
  have hstep : qLt x0 (qAdd x0 (qMul qHalf δ)) := by
    have h0 := bt2_qLt_add_right (c := x0) hd
    have h1 : qLt x0 (qAdd (qMul qHalf δ) x0) :=
      (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero x0)
        (bt2_qAdd_zero x0))).mp h0
    exact (bt2_qLt_congr_right (bt2_qAdd_comm (qMul qHalf δ) x0)).mp h1
  have hgo : ∀ (k : Nat) (x : RatV3), a.L x → qLe x0 x → qLt M (bt2_shift x (qMul qHalf δ) k) →
      ∃ y : RatV3, cLe (ofRat y) a ∧ cLe a (ofRat (qAdd y δ)) ∧ qLe x0 y ∧ qLt y M := by
    intro k
    induction k with
    | zero =>
      intro x hx _ hk
      have h1 : qLt M x := (bt2_qLt_congr_right (bt2_shift_zero x (qMul qHalf δ))).mp hk
      exact absurd (bt2_qLt_trans (hM x hx) h1) (bt2_qLt_irrefl x)
    | succ k ih =>
      intro x hx hx0x hk
      have hshift : qLt (qAdd x (qMul qHalf δ))
          (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) := by
        have h0 := bt2_qLt_add_right (c := qAdd x (qMul qHalf δ)) hd
        have h1 : qLt (qAdd x (qMul qHalf δ))
            (qAdd (qMul qHalf δ) (qAdd x (qMul qHalf δ))) :=
          (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero (qAdd x (qMul qHalf δ)))
            (bt2_qAdd_zero (qAdd x (qMul qHalf δ))))).mp h0
        exact (bt2_qLt_congr_right (bt2_qAdd_comm (qMul qHalf δ)
          (qAdd x (qMul qHalf δ)))).mp h1
      have hmid : qLt x (qAdd x (qMul qHalf δ)) := by
        have h0 := bt2_qLt_add_right (c := x) hd
        have h1 : qLt x (qAdd (qMul qHalf δ) x) :=
          (bt2_qLt_congr_left (bt2_qEq_trans (bt2_qAdd_comm qZero x)
            (bt2_qAdd_zero x))).mp h0
        exact (bt2_qLt_congr_right (bt2_qAdd_comm (qMul qHalf δ) x)).mp h1
      rcases hloc (qAdd x (qMul qHalf δ)) (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) hshift
        with hres | hnot
      · have hk' : qLt M (bt2_shift (qAdd x (qMul qHalf δ)) (qMul qHalf δ) k) :=
          (bt2_qLt_congr_right (bt2_shift_succ_alt x (qMul qHalf δ) k)).mp hk
        have hx0x' : qLe x0 (qAdd x (qMul qHalf δ)) := bt2_qLe_trans hx0x (bt2_qLe_of_lt hmid)
        exact ih (qAdd x (qMul qHalf δ)) hres hx0x' hk'
      · have hup : upper a (qAdd (qAdd x (qMul qHalf δ)) (qMul qHalf δ)) :=
          bt2_upper_of_not_mem hloc hnm hnot
        have h1 : cLe (ofRat x) a := fun q hq => hdown x q hx hq
        have h2 : cLe a (ofRat (qAdd x δ)) := by
          intro q hq
          exact (bt2_qLt_congr_right (bt2_qAdd_half_half x δ)).mp (hup q hq)
        exact ⟨x, h1, h2, hx0x, hM x hx⟩
  exact hgo (bt2_count (qSub M x0) (qNeg (qMul qHalf δ))) x0 hx0
    (bt2_qLe_of_not_lt (bt2_qLt_irrefl x0)) hinit


-- ---------------------------------------------------------------------------
-- rational brackets: transport of the cut order through ofRat, cNeg and cAdd
-- ---------------------------------------------------------------------------
theorem bt2_cLe_of_cEq {U U' V : Cut} (h : cEq U U') (hle : cLe U V) : cLe U' V :=
  fun q hq => hle q ((h q).mpr hq)

theorem bt2_cLe_of_cEq_right {U V V' : Cut} (h : cEq V V') (hle : cLe U V) : cLe U V' :=
  fun q hq => (h q).mp (hle q hq)

theorem bt2_cNeg_anti_le {U V : Cut} (h : cLe U V) : cLe (cNeg V) (cNeg U) := by
  rintro q ⟨r, hr, hqr⟩
  exact ⟨r, fun s hs => hr s (h s hs), hqr⟩

theorem bt2_cAdd_mono_le {U U' V V' : Cut} (h1 : cLe U U') (h2 : cLe V V') :
    cLe (cAdd U V) (cAdd U' V') := by
  rintro q ⟨x, y, hx, hy, hq⟩
  exact ⟨x, y, h1 x hx, h2 y hy, hq⟩

theorem cLe_ofRat_imp_qLe {L U : RatV3} (h : cLe (ofRat L) (ofRat U)) : qLe L U := by
  by_cases hLU : qLe L U
  · exact hLU
  · exfalso
    have hlt : qLt U L := by
      simp only [qLe, qLt] at hLU ⊢
      omega
    obtain ⟨m, hUm, hmL⟩ := bt2_qLt_mid hlt
    have hmem : (ofRat L).L m := hmL
    have hbad : (ofRat U).L m := h m hmem
    exact (bt2_qLt_irrefl U) (bt2_qLt_trans hUm hbad)

theorem cNeg_bracket {L U : RatV3} {A : Cut} (hL : cLe (ofRat L) A) (hU : cLe A (ofRat U)) :
    cLe (ofRat (qNeg U)) (cNeg A) ∧ cLe (cNeg A) (ofRat (qNeg L)) := by
  have hstepU : cLe (cNeg (ofRat U)) (cNeg A) := bt2_cNeg_anti_le (U := A) (V := ofRat U) hU
  have hlower : cLe (ofRat (qNeg U)) (cNeg A) :=
    bt2_cLe_of_cEq (U := cNeg (ofRat U)) (U' := ofRat (qNeg U))
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_neg U)) hstepU
  have hstepL : cLe (cNeg A) (cNeg (ofRat L)) := bt2_cNeg_anti_le (U := ofRat L) (V := A) hL
  have hupper : cLe (cNeg A) (ofRat (qNeg L)) :=
    bt2_cLe_of_cEq_right (V := cNeg (ofRat L)) (V' := ofRat (qNeg L))
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_neg L)) hstepL
  exact ⟨hlower, hupper⟩

theorem cAdd_bracket {L1 U1 L2 U2 : RatV3} {A B : Cut}
    (h1L : cLe (ofRat L1) A) (h1U : cLe A (ofRat U1))
    (h2L : cLe (ofRat L2) B) (h2U : cLe B (ofRat U2)) :
    cLe (ofRat (qAdd L1 L2)) (cAdd A B) ∧ cLe (cAdd A B) (ofRat (qAdd U1 U2)) := by
  have h1 : cLe (cAdd (ofRat L1) (ofRat L2)) (cAdd A B) :=
    bt2_cAdd_mono_le (U := ofRat L1) (U' := A) (V := ofRat L2) (V' := B) h1L h2L
  have h1' : cLe (ofRat (qAdd L1 L2)) (cAdd A B) :=
    bt2_cLe_of_cEq (U := cAdd (ofRat L1) (ofRat L2)) (U' := ofRat (qAdd L1 L2))
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add L1 L2)) h1
  have h2 : cLe (cAdd A B) (cAdd (ofRat U1) (ofRat U2)) :=
    bt2_cAdd_mono_le (U := A) (U' := ofRat U1) (V := B) (V' := ofRat U2) h1U h2U
  have h2' : cLe (cAdd A B) (ofRat (qAdd U1 U2)) :=
    bt2_cLe_of_cEq_right (V := cAdd (ofRat U1) (ofRat U2)) (V' := ofRat (qAdd U1 U2))
      (T_BT_2_2_cEq_symm _ _ (T_BT_2_2_ofRat_add U1 U2)) h2
  exact ⟨h1', h2'⟩

end Qubiticks
