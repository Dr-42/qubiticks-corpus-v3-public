import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Sum

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary cyclotomic powers,
geometric telescoping and character orthogonality.  Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Reflective ring expressions -/

@[reducible] def rrV (i : Nat) : RExpr := RExpr.var i
@[reducible] def rrC (k : Int) : RExpr := RExpr.const k
@[reducible] def rrA (a b : RExpr) : RExpr := RExpr.add a b
@[reducible] def rrS (a b : RExpr) : RExpr := RExpr.sub a b
@[reducible] def rrM (a b : RExpr) : RExpr := RExpr.mul a b

/-- Subtraction respects the setoid equality in both arguments. -/
theorem sub_congr {α : Type} (R : SetoidRing α) {a a' b b' : α}
    (h1 : R.eq a a') (h2 : R.eq b b') :
    R.eq (R.sub a b) (R.sub a' b') :=
  R.trans (R.subDef a b)
    (R.trans (R.congrAdd h1 (R.congrNeg h2)) (R.symm (R.subDef a' b')))

/-! ## Conjugation through powers -/

/-- The zero of the ring has zero conjugate. -/
theorem conjZero {α : Type} (M : CycloModel α) :
    M.ring.eq (M.conj M.ring.zero) M.ring.zero := by
  have h00 : M.ring.eq (M.ring.add M.ring.zero M.ring.zero) M.ring.zero :=
    M.ring.addZero M.ring.zero
  have hc : M.ring.eq (M.conj (M.ring.add M.ring.zero M.ring.zero))
      (M.conj M.ring.zero) := M.conjCongr h00
  have ha := M.conjAdd M.ring.zero M.ring.zero
  have hsum : M.ring.eq
      (M.ring.add (M.conj M.ring.zero) (M.conj M.ring.zero))
      (M.conj M.ring.zero) :=
    M.ring.trans (M.ring.symm ha) hc
  have hcancel : M.ring.eq
      (M.ring.add (M.conj M.ring.zero) (M.conj M.ring.zero))
      (M.ring.add (M.conj M.ring.zero) M.ring.zero) :=
    M.ring.trans hsum (M.ring.symm (M.ring.addZero (M.conj M.ring.zero)))
  exact sr_add_cancel_left M.ring hcancel

/-- The inverse cyclotomic power has n-th power one. -/
theorem zetaInv_powN {α : Type} (M : CycloModel α) :
    M.ring.eq (SetoidRing.powNat M.ring (zetaInv M) M.n) M.ring.one := by
  have h1 := powNat_powNat M.ring M.zeta (M.n - 1) M.n
  have hmul : (M.n - 1) * M.n = M.n * (M.n - 1) := Nat.mul_comm _ _
  have h2 : M.ring.eq
      (SetoidRing.powNat M.ring M.zeta ((M.n - 1) * M.n))
      (SetoidRing.powNat M.ring
        (SetoidRing.powNat M.ring M.zeta M.n) (M.n - 1)) := by
    rw [hmul]
    exact M.ring.symm (powNat_powNat M.ring M.zeta M.n (M.n - 1))
  have h3 : M.ring.eq
      (SetoidRing.powNat M.ring
        (SetoidRing.powNat M.ring M.zeta M.n) (M.n - 1))
      (SetoidRing.powNat M.ring M.ring.one (M.n - 1)) :=
    powNat_congr M.ring M.zetaPowN (M.n - 1)
  have h4 := powNat_one_eq M.ring (M.n - 1)
  exact M.ring.trans h1 (M.ring.trans h2 (M.ring.trans h3 h4))

/-- The chosen root times its inverse power is one. -/
theorem zeta_mul_zetaInv {α : Type} (M : CycloModel α) :
    M.ring.eq (M.ring.mul M.zeta (zetaInv M)) M.ring.one := by
  have hadd := SetoidRing.powNat_add M.ring M.zeta 1 (M.n - 1)
  have hpos : 0 < M.n := M.nPos
  have hidx : 1 + (M.n - 1) = M.n := by omega
  rw [hidx] at hadd
  have hleft : M.ring.eq
      (M.ring.mul (SetoidRing.powNat M.ring M.zeta 1)
        (SetoidRing.powNat M.ring M.zeta (M.n - 1))) M.ring.one :=
    M.ring.trans (M.ring.symm hadd) M.zetaPowN
  refine M.ring.trans ?_ hleft
  refine M.ring.congrMul ?_
    (M.ring.refl (SetoidRing.powNat M.ring M.zeta (M.n - 1)))
  exact M.ring.symm (SetoidRing.powNat_one M.ring M.zeta)

/-- The inverse power times the chosen root is one. -/
theorem zetaInv_mul_zeta {α : Type} (M : CycloModel α) :
    M.ring.eq (M.ring.mul (zetaInv M) M.zeta) M.ring.one :=
  M.ring.trans (M.ring.mulComm (zetaInv M) M.zeta) (zeta_mul_zetaInv M)

/-- Conjugation of zeta to the successor power. -/
theorem conj_zetaPow_succ {α : Type} (M : CycloModel α) :
    ∀ k : Nat,
      M.ring.eq (M.conj (SetoidRing.powNat M.ring M.zeta (k + 1)))
        (SetoidRing.powNat M.ring (zetaInv M) (k + 1))
  | 0 => by
      have h1 : M.ring.eq (M.conj (SetoidRing.powNat M.ring M.zeta 1))
          (M.conj M.zeta) :=
        M.conjCongr (SetoidRing.powNat_one M.ring M.zeta)
      have h2 : M.ring.eq (M.conj M.zeta) (zetaInv M) := M.conjZeta
      have h3 : M.ring.eq (zetaInv M)
          (SetoidRing.powNat M.ring (zetaInv M) 1) :=
        M.ring.symm (SetoidRing.powNat_one M.ring (zetaInv M))
      exact M.ring.trans h1 (M.ring.trans h2 h3)
  | k + 1 => by
      have hcm := M.conjMul M.zeta
        (SetoidRing.powNat M.ring M.zeta (k + 1))
      have hz : M.ring.eq (M.conj M.zeta) (zetaInv M) := M.conjZeta
      refine M.ring.trans hcm ?_
      refine M.ring.trans
        (M.ring.congrMul hz (conj_zetaPow_succ M k)) ?_
      exact M.ring.refl _

/-- The unit of the ring has unit conjugate.  This needs the cyclotomic
relation zeta^n = 1. -/
theorem conjOne {α : Type} (M : CycloModel α) :
    M.ring.eq (M.conj M.ring.one) M.ring.one := by
  have hnpos : 1 ≤ M.n := Nat.succ_le_of_lt M.nPos
  have hn : M.n - 1 + 1 = M.n := Nat.sub_add_cancel hnpos
  have h1 : M.ring.eq
      (M.conj (SetoidRing.powNat M.ring M.zeta (M.n - 1 + 1)))
      (SetoidRing.powNat M.ring (zetaInv M) (M.n - 1 + 1)) :=
    conj_zetaPow_succ M (M.n - 1)
  rw [hn] at h1
  have hcon : M.ring.eq (M.conj M.ring.one)
      (M.conj (SetoidRing.powNat M.ring M.zeta M.n)) :=
    M.conjCongr (M.ring.symm M.zetaPowN)
  exact M.ring.trans hcon (M.ring.trans h1 (zetaInv_powN M))

/-- Conjugation of the k-th power of any element is the k-th power of its
conjugate. -/
theorem conj_powNat {α : Type} (M : CycloModel α) (x : α) :
    ∀ k : Nat,
      M.ring.eq (M.conj (SetoidRing.powNat M.ring x k))
        (SetoidRing.powNat M.ring (M.conj x) k)
  | 0 => conjOne M
  | k + 1 => by
      refine M.ring.trans (M.conjMul x (SetoidRing.powNat M.ring x k)) ?_
      exact M.ring.trans
        (M.ring.congrMul (M.ring.refl (M.conj x)) (conj_powNat M x k))
        (M.ring.refl _)

/-- Conjugation of a finite sum is the finite sum of the conjugates. -/
theorem conj_sumN {α : Type} (M : CycloModel α) (g : Nat → α) :
    ∀ n : Nat,
      M.ring.eq (M.conj (sumN M.ring g n))
        (sumN M.ring (fun t => M.conj (g t)) n)
  | 0 => conjZero M
  | n + 1 => by
      refine M.ring.trans
        (M.conjAdd (sumN M.ring g n) (g n)) ?_
      exact M.ring.congrAdd (conj_sumN M g n) (M.ring.refl _)

/-- The forward and inverse powers multiply to the inverse power of the sum. -/
theorem eNeg_eq {α : Type} (M : CycloModel α) (k : Nat) :
    M.ring.eq (eNeg M k)
      (SetoidRing.powNat M.ring M.zeta ((M.n - 1) * k)) := by
  unfold eNeg zetaInv
  exact powNat_powNat M.ring M.zeta (M.n - 1) k

/-- A positive and negative character pair is a power of the combined
character. -/
theorem ePos_mul_eNeg {α : Type} (M : CycloModel α) (k : Nat) :
    M.ring.eq (M.ring.mul (ePos M k) (eNeg M k)) M.ring.one := by
  unfold ePos eNeg
  have h := powNat_mul M.ring M.zeta (zetaInv M) k
  have hz := zeta_mul_zetaInv M
  have h2 : M.ring.eq
      (SetoidRing.powNat M.ring (M.ring.mul M.zeta (zetaInv M)) k)
      (SetoidRing.powNat M.ring M.ring.one k) :=
    powNat_congr M.ring hz k
  have h3 := powNat_one_eq M.ring k
  exact M.ring.trans (M.ring.symm h) (M.ring.trans h2 h3)

/-! ## Character products -/

/-- The product of a forward and an inverse character is the j-th power of the
single-step combined character. -/
theorem charProd {α : Type} (M : CycloModel α) (j t s : Nat) :
    M.ring.eq (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))
      (SetoidRing.powNat M.ring
        (M.ring.mul (ePos M t) (eNeg M s)) j) := by
  have hlt : M.ring.eq (ePos M (j * t))
      (SetoidRing.powNat M.ring (ePos M t) j) := by
    unfold ePos
    have h := powNat_powNat M.ring M.zeta t j
    have h2 : M.ring.eq
        (SetoidRing.powNat M.ring M.zeta (j * t))
        (SetoidRing.powNat M.ring M.zeta (t * j)) := by
      rw [Nat.mul_comm j t]
      exact M.ring.refl _
    exact M.ring.trans h2 (M.ring.symm h)
  have hls : M.ring.eq (eNeg M (j * s))
      (SetoidRing.powNat M.ring (eNeg M s) j) := by
    have h := powNat_powNat M.ring (zetaInv M) s j
    have h2 : M.ring.eq
        (SetoidRing.powNat M.ring (zetaInv M) (j * s))
        (SetoidRing.powNat M.ring (zetaInv M) (s * j)) := by
      rw [Nat.mul_comm j s]
      exact M.ring.refl _
    exact M.ring.trans h2 (M.ring.symm h)
  refine M.ring.trans (M.ring.congrMul hlt hls) ?_
  exact M.ring.symm (powNat_mul M.ring (ePos M t) (eNeg M s) j)

/-- The single-step combined character is one on the diagonal and a
non-trivial power of zeta off the diagonal. -/
theorem charX {α : Type} (M : CycloModel α) {s t : Nat}
    (hs : s < M.n) (ht : t < M.n) :
    (s = t → M.ring.eq (M.ring.mul (ePos M t) (eNeg M s)) M.ring.one) ∧
    (s ≠ t → ∃ d : Nat, 0 < d ∧ d < M.n ∧
      M.ring.eq (M.ring.mul (ePos M t) (eNeg M s))
        (SetoidRing.powNat M.ring M.zeta d)) := by
  have hprod : M.ring.eq (M.ring.mul (ePos M t) (eNeg M s))
      (SetoidRing.powNat M.ring M.zeta (t + (M.n - 1) * s)) := by
    have hm : M.ring.eq (M.ring.mul (ePos M t) (eNeg M s))
        (M.ring.mul (SetoidRing.powNat M.ring M.zeta t)
          (SetoidRing.powNat M.ring M.zeta ((M.n - 1) * s))) := by
      refine M.ring.congrMul (M.ring.refl _) ?_
      exact eNeg_eq M s
    refine M.ring.trans hm ?_
    exact M.ring.symm (SetoidRing.powNat_add M.ring M.zeta t ((M.n - 1) * s))
  have hzetaPos : 1 ≤ M.n := Nat.succ_le_of_lt M.nPos
  constructor
  · intro hst
    have hopen : 1 + (M.n - 1) = M.n := by omega
    have hidx : t + (M.n - 1) * s = s * M.n := by
      rw [hst]
      have h1 : t + (M.n - 1) * t = (1 + (M.n - 1)) * t := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, hopen]
      exact Nat.mul_comm M.n t
    rw [hidx] at hprod
    have hper := powNat_period M.ring M.zeta M.n M.zetaPowN 0 s
    have hper' : M.ring.eq (SetoidRing.powNat M.ring M.zeta (s * M.n)) M.ring.one := by
      have h0 : 0 + s * M.n = s * M.n := Nat.zero_add _
      rw [h0] at hper
      exact hper
    exact M.ring.trans hprod hper'
  · intro hst
    by_cases hlt : s < t
    · refine ⟨t - s, by omega, by omega, ?_⟩
      have hsle : s ≤ t := by omega
      have hopen : 1 + (M.n - 1) = M.n := by omega
      have hidx : t + (M.n - 1) * s = (t - s) + s * M.n := by
        calc
          t + (M.n - 1) * s = ((t - s) + s) + (M.n - 1) * s := by
            rw [Nat.sub_add_cancel hsle]
          _ = (t - s) + (s + (M.n - 1) * s) := by rw [Nat.add_assoc]
          _ = (t - s) + ((1 * s) + (M.n - 1) * s) := by
            rw [Nat.one_mul]
          _ = (t - s) + (1 + (M.n - 1)) * s := by rw [← Nat.add_mul]
          _ = (t - s) + M.n * s := by rw [hopen]
          _ = (t - s) + s * M.n := by rw [Nat.mul_comm M.n s]
      rw [hidx] at hprod
      have hper := powNat_period M.ring M.zeta M.n M.zetaPowN (t - s) s
      exact M.ring.trans hprod hper
    · have hts : t < s := by omega
      refine ⟨M.n - (s - t), by omega, by omega, ?_⟩
      have hspos : 1 ≤ s := by omega
      have hsle : s ≤ M.n := by omega
      have hA : (s - 1) * M.n + M.n = M.n * s := by
        have hsucc : s - 1 + 1 = s := Nat.sub_add_cancel hspos
        calc
          (s - 1) * M.n + M.n = (s - 1) * M.n + 1 * M.n := by
            rw [Nat.one_mul]
          _ = ((s - 1) + 1) * M.n := by rw [Nat.add_mul]
          _ = s * M.n := by rw [hsucc]
          _ = M.n * s := by rw [Nat.mul_comm s M.n]
      have h1 : (M.n - 1) * s = M.n * s - s := by
        rw [Nat.sub_mul, Nat.one_mul]
      have hY : (s - 1) * M.n = M.n * s - M.n := by omega
      have hidx : t + (M.n - 1) * s = (M.n - (s - t)) + (s - 1) * M.n := by
        rw [h1, hY]
        omega
      rw [hidx] at hprod
      have hper := powNat_period M.ring M.zeta M.n M.zetaPowN
        (M.n - (s - t)) (s - 1)
      exact M.ring.trans hprod hper

/-! ## Geometric telescoping and orthogonality -/

/-- Telescoping of a geometric sum in any setoid ring. -/
theorem geom_telescope {α : Type} (R : SetoidRing α) (x : α) :
    ∀ n : Nat,
      R.eq
        (R.mul (R.sub R.one x)
          (sumN R (fun t => SetoidRing.powNat R x t) n))
        (R.sub R.one (SetoidRing.powNat R x n))
  | 0 => by
      refine R.trans (R.mulZero (R.sub R.one x)) ?_
      exact R.symm (R.trans (R.subDef R.one R.one) (R.addNeg R.one))
  | n + 1 => by
      have hdist : R.eq
          (R.mul (R.sub R.one x)
            (R.add (sumN R (fun t => SetoidRing.powNat R x t) n)
              (SetoidRing.powNat R x n)))
          (R.add
            (R.mul (R.sub R.one x)
              (sumN R (fun t => SetoidRing.powNat R x t) n))
            (R.mul (R.sub R.one x) (SetoidRing.powNat R x n))) :=
        R.leftDistrib (R.sub R.one x)
          (sumN R (fun t => SetoidRing.powNat R x t) n)
          (SetoidRing.powNat R x n)
      refine R.trans hdist ?_
      refine R.trans (R.congrAdd (geom_telescope R x n) (R.refl _)) ?_
      let P := SetoidRing.powNat R x n
      let env : Nat → α := fun i => if i = 0 then x else P
      let eL := rrA (rrS (rrC 1) (rrV 1))
        (rrM (rrS (rrC 1) (rrV 0)) (rrV 1))
      let eR := rrS (rrC 1) (rrM (rrV 0) (rrV 1))
      have hring := ring_eq R env eL eR (by rfl)
      have hL : R.eq
          (R.add (R.sub R.one P) (R.mul (R.sub R.one x) P))
          (R.add (R.sub (R.ofInt 1) P) (R.mul (R.sub (R.ofInt 1) x) P)) :=
        R.congrAdd (sub_congr R (R.symm R.ofIntOne) (R.refl P))
          (R.congrMul (sub_congr R (R.symm R.ofIntOne) (R.refl x)) (R.refl P))
      have hR : R.eq (R.sub (R.ofInt 1) (R.mul x P))
          (R.sub R.one (R.mul x P)) :=
        sub_congr R R.ofIntOne (R.refl _)
      exact R.trans hL (R.trans hring hR)

/-- A non-trivial cyclotomic geometric sum vanishes. -/
theorem geom_zero {α : Type} (M : CycloModel α) {d : Nat}
    (hd0 : 0 < d) (hdn : d < M.n) :
    M.ring.eq
      (sumN M.ring
        (fun j => SetoidRing.powNat M.ring
          (SetoidRing.powNat M.ring M.zeta d) j)
        M.n) M.ring.zero := by
  have htel := geom_telescope M.ring
    (SetoidRing.powNat M.ring M.zeta d) M.n
  have hxpow : M.ring.eq
      (SetoidRing.powNat M.ring
        (SetoidRing.powNat M.ring M.zeta d) M.n) M.ring.one := by
    have h1 := powNat_powNat M.ring M.zeta d M.n
    have h2 : M.ring.eq
        (SetoidRing.powNat M.ring M.zeta (d * M.n))
        (SetoidRing.powNat M.ring
          (SetoidRing.powNat M.ring M.zeta M.n) d) := by
      rw [Nat.mul_comm d M.n]
      exact M.ring.symm (powNat_powNat M.ring M.zeta M.n d)
    have h3 : M.ring.eq
        (SetoidRing.powNat M.ring
          (SetoidRing.powNat M.ring M.zeta M.n) d)
        (SetoidRing.powNat M.ring M.ring.one d) :=
      powNat_congr M.ring M.zetaPowN d
    have h4 := powNat_one_eq M.ring d
    exact M.ring.trans h1 (M.ring.trans h2 (M.ring.trans h3 h4))
  have hsub : M.ring.eq
      (M.ring.sub M.ring.one
        (SetoidRing.powNat M.ring
          (SetoidRing.powNat M.ring M.zeta d) M.n)) M.ring.zero := by
    refine M.ring.trans (M.ring.subDef M.ring.one _) ?_
    refine M.ring.trans
      (M.ring.congrAdd (M.ring.refl M.ring.one) (M.ring.congrNeg hxpow)) ?_
    exact M.ring.addNeg M.ring.one
  have hzero := M.ring.trans htel hsub
  exact M.cancelZeta d hd0 hdn _ hzero

/-- Swapping the two arguments of a conditional choice. -/
theorem ite_eq_comm {α : Type} (a b : α) (s t : Nat) :
    (if s = t then a else b) = (if t = s then a else b) := by
  by_cases h : s = t
  · have h' : t = s := h.symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ t = s := fun hh => h hh.symm
    rw [ite_eq_right h, ite_eq_right h']

/-- Character orthogonality for the general cyclic transform. -/
theorem IT1_cyclo_orthogonality : T_IT1_cyclo_orthogonality_stmt := by
  intro α M s t hs ht
  by_cases hst : s = t
  · have hif : (if s = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)
        = M.ring.ofInt (Int.ofNat M.n) := ite_eq_left hst
    rw [hif]
    have hchar := charX M hs ht
    have hx := hchar.1 hst
    have hterm : ∀ j, j < M.n →
        M.ring.eq (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))
          M.ring.one := by
      intro j hj
      refine M.ring.trans (charProd M j t s) ?_
      refine M.ring.trans (powNat_congr M.ring hx j) ?_
      exact powNat_one_eq M.ring j
    have hsum : M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * s))) M.n)
        (sumN M.ring (fun _ => M.ring.one) M.n) :=
      sumN_congr M.ring M.n hterm
    exact M.ring.trans hsum (sumN_one M.ring M.n)
  · have hif : (if s = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)
        = M.ring.zero := ite_eq_right hst
    rw [hif]
    have hchar := charX M hs ht
    obtain ⟨d, hd0, hdn, hxd⟩ := hchar.2 hst
    have hterm : ∀ j, j < M.n →
        M.ring.eq (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))
          (SetoidRing.powNat M.ring
            (SetoidRing.powNat M.ring M.zeta d) j) := by
      intro j hj
      refine M.ring.trans (charProd M j t s) ?_
      exact powNat_congr M.ring hxd j
    have hsum : M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * s))) M.n)
        (sumN M.ring
          (fun j => SetoidRing.powNat M.ring
            (SetoidRing.powNat M.ring M.zeta d) j) M.n) :=
      sumN_congr M.ring M.n hterm
    exact M.ring.trans hsum (geom_zero M hd0 hdn)

end IT1

end Qubiticks
