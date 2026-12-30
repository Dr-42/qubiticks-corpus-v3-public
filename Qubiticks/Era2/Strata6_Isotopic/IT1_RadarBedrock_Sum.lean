import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary finite-sum and ring-power
lemmas for the exact cyclic transform.  Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Elementary additive cancellation -/

/-- Left cancellation in the additive group of a setoid ring. -/
theorem sr_add_cancel_left {α : Type} (R : SetoidRing α) {a b c : α}
    (h : R.eq (R.add a b) (R.add a c)) : R.eq b c := by
  have h1 : R.eq (R.add (R.neg a) (R.add a b)) (R.add (R.neg a) (R.add a c)) :=
    R.congrAdd (R.refl (R.neg a)) h
  have hza : R.eq (R.add (R.neg a) a) R.zero :=
    R.trans (R.addComm (R.neg a) a) (R.addNeg a)
  have hb : R.eq (R.add (R.neg a) (R.add a b)) b := by
    refine R.trans (R.symm (R.addAssoc (R.neg a) a b)) ?_
    refine R.trans (R.congrAdd hza (R.refl b)) ?_
    exact SetoidRing.zeroAdd R b
  have hc : R.eq (R.add (R.neg a) (R.add a c)) c := by
    refine R.trans (R.symm (R.addAssoc (R.neg a) a c)) ?_
    refine R.trans (R.congrAdd hza (R.refl c)) ?_
    exact SetoidRing.zeroAdd R c
  exact R.trans (R.symm hb) (R.trans h1 hc)

/-! ## Natural powers of a setoid-ring element -/

/-- Congruence of natural powers. -/
theorem powNat_congr {α : Type} (R : SetoidRing α) {a b : α}
    (h : R.eq a b) : ∀ k : Nat,
      R.eq (SetoidRing.powNat R a k) (SetoidRing.powNat R b k)
  | 0 => R.refl R.one
  | k + 1 => R.congrMul h (powNat_congr R h k)

/-- A power of the unit is the unit. -/
theorem powNat_one_eq {α : Type} (R : SetoidRing α) :
    ∀ k : Nat, R.eq (SetoidRing.powNat R R.one k) R.one
  | 0 => R.refl R.one
  | k + 1 => by
      refine R.trans (R.congrMul (R.refl R.one) (powNat_one_eq R k)) ?_
      exact R.mulOne R.one

/-- A power of a product is the product of the powers. -/
theorem powNat_mul {α : Type} (R : SetoidRing α) (x y : α) :
    ∀ k : Nat,
      R.eq (SetoidRing.powNat R (R.mul x y) k)
        (R.mul (SetoidRing.powNat R x k) (SetoidRing.powNat R y k))
  | 0 => R.symm (R.mulOne R.one)
  | k + 1 => by
      refine R.trans (R.congrMul (R.refl (R.mul x y)) (powNat_mul R x y k)) ?_
      exact SetoidRing.mid4 R x y (SetoidRing.powNat R x k) (SetoidRing.powNat R y k)

/-- Iterated natural powers multiply their exponents. -/
theorem powNat_powNat {α : Type} (R : SetoidRing α) (x : α) (k : Nat) :
    ∀ m : Nat,
      R.eq (SetoidRing.powNat R (SetoidRing.powNat R x k) m)
        (SetoidRing.powNat R x (k * m))
  | 0 => R.refl R.one
  | m + 1 => by
      have ih := powNat_powNat R x k m
      refine R.trans (R.congrMul (R.refl _) ih) ?_
      have hk : k * (m + 1) = k + k * m := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_comm (k * m) k
      rw [hk]
      exact R.symm (SetoidRing.powNat_add R x k (k * m))

/-- A natural power is periodic when the base raised to n is the unit. -/
theorem powNat_period {α : Type} (R : SetoidRing α) (a : α) (n : Nat)
    (hn : R.eq (SetoidRing.powNat R a n) R.one) :
    ∀ (t k : Nat),
      R.eq (SetoidRing.powNat R a (t + k * n)) (SetoidRing.powNat R a t)
  | t, 0 => by
      have hidx : t + 0 * n = t := by rw [Nat.zero_mul, Nat.add_zero]
      rw [hidx]
      exact R.refl _
  | t, k + 1 => by
      have hidx : t + (k + 1) * n = (t + k * n) + n := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hidx]
      refine R.trans (SetoidRing.powNat_add R a (t + k * n) n) ?_
      refine R.trans (R.congrMul (powNat_period R a n hn t k) (R.refl _)) ?_
      refine R.trans (R.congrMul (R.refl _) hn) ?_
      exact R.mulOne _

/-! ## Finite sums -/

/-- Congruence of a finite sum. -/
theorem sumN_congr {α : Type} (R : SetoidRing α) {f g : Nat → α} :
    ∀ (n : Nat), (∀ i, i < n → R.eq (f i) (g i)) →
      R.eq (sumN R f n) (sumN R g n)
  | 0, _ => R.refl _
  | n + 1, h =>
      R.congrAdd (sumN_congr R n (fun i hi => h i (by omega))) (h n (by omega))

/-- The sum of a zero sequence vanishes. -/
theorem sumN_zero_fn {α : Type} (R : SetoidRing α) :
    ∀ n : Nat, R.eq (sumN R (fun _ => R.zero) n) R.zero
  | 0 => R.refl _
  | n + 1 => by
      refine R.trans (R.congrAdd (sumN_zero_fn R n) (R.refl R.zero)) ?_
      exact R.addZero R.zero

/-- The sum of pointwise sums is the sum of the sums. -/
theorem sumN_add {α : Type} (R : SetoidRing α) (f g : Nat → α) :
    ∀ n : Nat,
      R.eq (sumN R (fun i => R.add (f i) (g i)) n)
        (R.add (sumN R f n) (sumN R g n))
  | 0 => R.symm (R.addZero R.zero)
  | n + 1 => by
      refine R.trans (R.congrAdd (sumN_add R f g n) (R.refl _)) ?_
      exact SetoidRing.add4 R (sumN R f n) (sumN R g n) (f n) (g n)

/-- A constant left factor may be pulled out of a finite sum. -/
theorem sumN_mul_left {α : Type} (R : SetoidRing α) (c : α) (f : Nat → α) :
    ∀ n : Nat,
      R.eq (sumN R (fun i => R.mul c (f i)) n)
        (R.mul c (sumN R f n))
  | 0 => R.symm (R.mulZero c)
  | n + 1 => by
      refine R.trans (R.congrAdd (sumN_mul_left R c f n) (R.refl _)) ?_
      exact R.symm (R.leftDistrib c (sumN R f n) (f n))

/-- A constant right factor may be pulled out of a finite sum. -/
theorem sumN_mul_right {α : Type} (R : SetoidRing α) (f : Nat → α) (c : α) :
    ∀ n : Nat,
      R.eq (sumN R (fun i => R.mul (f i) c) n)
        (R.mul (sumN R f n) c)
  | n => by
      refine R.trans (sumN_congr R n (fun i _ => R.mulComm (f i) c)) ?_
      refine R.trans (sumN_mul_left R c f n) ?_
      exact R.mulComm c (sumN R f n)

/-- The sum of n ones is the embedded natural number n. -/
theorem sumN_one {α : Type} (R : SetoidRing α) :
    ∀ n : Nat,
      R.eq (sumN R (fun _ => R.one) n) (R.ofInt (Int.ofNat n))
  | 0 => R.symm R.ofIntZero
  | n + 1 => by
      refine R.trans (R.congrAdd (sumN_one R n) (R.symm R.ofIntOne)) ?_
      exact R.symm (R.ofIntAdd (Int.ofNat n) 1)

/-- Fubini for a square double sum. -/
theorem sumN_swap {α : Type} (R : SetoidRing α) (h : Nat → Nat → α) :
    ∀ (m n : Nat),
      R.eq (sumN R (fun j => sumN R (fun t => h j t) n) m)
        (sumN R (fun t => sumN R (fun j => h j t) m) n)
  | 0, n => by
      exact R.symm (sumN_zero_fn R n)
  | m + 1, n => by
      refine R.trans
        (R.congrAdd (sumN_swap R h m n)
          (R.refl (sumN R (fun t => h m t) n))) ?_
      exact R.symm (sumN_add R
        (fun t => sumN R (fun j => h j t) m) (fun t => h m t) n)

/-- The sum of a singleton indicator sequence is its value. -/
theorem sumN_single {α : Type} (R : SetoidRing α) (a : α) :
    ∀ (n s : Nat), s < n →
      R.eq (sumN R (fun t => if t = s then a else R.zero) n) a
  | 0, s, hs => by exact absurd hs (Nat.not_lt_zero s)
  | n + 1, s, hs => by
      by_cases hsn : s = n
      · have hzero :
            R.eq (sumN R (fun t => if t = s then a else R.zero) n) R.zero := by
          refine R.trans (sumN_congr R n ?_) (sumN_zero_fn R n)
          intro t ht
          have hts : t ≠ s := by
            intro h
            have ht' : t < s := by rw [hsn]; exact ht
            rw [h] at ht'
            exact absurd ht' (Nat.lt_irrefl s)
          have hite : (if t = s then a else R.zero) = R.zero := ite_eq_right hts
          rw [hite]
          exact R.refl R.zero
        have hlast : R.eq (if n = s then a else R.zero) a := by
          have hns : n = s := hsn.symm
          have hite : (if n = s then a else R.zero) = a := ite_eq_left hns
          rw [hite]
          exact R.refl a
        refine R.trans (R.congrAdd hzero hlast) ?_
        exact SetoidRing.zeroAdd R a
      · have hsnlt : s < n :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs) hsn
        have hns : n ≠ s := fun h => hsn h.symm
        have hlast : R.eq (if n = s then a else R.zero) R.zero := by
          have hite : (if n = s then a else R.zero) = R.zero := ite_eq_right hns
          rw [hite]
          exact R.refl R.zero
        refine R.trans
          (R.congrAdd (sumN_single R a n s hsnlt) hlast) ?_
        exact R.addZero a

/-- Splitting off the first term of a finite sum. -/
theorem sumN_succ_decomp {α : Type} (R : SetoidRing α) (q : Nat → α) :
    ∀ n : Nat,
      R.eq (sumN R q (n + 1))
        (R.add (q 0) (sumN R (fun t => q (t + 1)) n))
  | 0 => by
      refine R.trans (SetoidRing.zeroAdd R (q 0)) ?_
      exact R.symm (R.addZero (q 0))
  | n + 1 => by
      refine R.trans (R.congrAdd (sumN_succ_decomp R q n) (R.refl (q (n + 1)))) ?_
      exact R.addAssoc (q 0)
        (sumN R (fun t => q (t + 1)) n) (q (n + 1))

/-- A periodic cyclic window may be rotated by one step. -/
theorem sumN_rotate {α : Type} (R : SetoidRing α) (q : Nat → α) (n : Nat)
    (h : R.eq (q n) (q 0)) :
    R.eq (sumN R (fun t => q (t + 1)) n) (sumN R q n) := by
  have hdec := sumN_succ_decomp R q n
  have h1 : R.eq (R.add (sumN R q n) (q n))
      (R.add (q 0) (sumN R (fun t => q (t + 1)) n)) := hdec
  have h2 : R.eq (R.add (sumN R q n) (q n))
      (R.add (sumN R q n) (q 0)) := R.congrAdd (R.refl _) h
  have h3 : R.eq (R.add (sumN R q n) (q 0))
      (R.add (q 0) (sumN R q n)) := R.addComm _ _
  have hgoal : R.eq
      (R.add (q 0) (sumN R q n))
      (R.add (q 0) (sumN R (fun t => q (t + 1)) n)) :=
    R.trans (R.symm h3) (R.trans (R.symm h2) h1)
  exact R.symm (sr_add_cancel_left R hgoal)

end IT1

end Qubiticks
