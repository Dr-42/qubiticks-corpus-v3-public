import Qubiticks.Era2.Strata6_Isotopic.IT1_RadarBedrock_Powers

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — auxiliary transform identities:
periodic window invariance, shift transport, inversion and Parseval.
Nothing here is a block.
-/

set_option maxHeartbeats 4000000

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Periodic windows -/

/-- Shifting a periodic signal leaves its window sum unchanged. -/
theorem periodic_window {α : Type} (M : CycloModel α) (p : Nat → α)
    (hp : ∀ t, M.ring.eq (p (t + M.n)) (p t)) :
    ∀ m : Nat,
      M.ring.eq (sumN M.ring (fun t => p (t + m)) M.n)
        (sumN M.ring p M.n)
  | 0 => by
      refine sumN_congr M.ring M.n ?_
      intro t ht
      exact M.ring.refl (p t)
  | m + 1 => by
      have hshift : M.ring.eq
          (sumN M.ring (fun t => p (t + (m + 1))) M.n)
          (sumN M.ring (fun t => p ((t + 1) + m)) M.n) := by
        refine sumN_congr M.ring M.n ?_
        intro t ht
        have hidx : t + (m + 1) = (t + 1) + m := by omega
        rw [hidx]
        exact M.ring.refl _
      have hqper : M.ring.eq (p (M.n + m)) (p (0 + m)) := by
        rw [Nat.zero_add]
        have hidx : M.n + m = m + M.n := Nat.add_comm _ _
        rw [hidx]
        exact hp m
      have hrot := sumN_rotate M.ring (fun t => p (t + m)) M.n hqper
      have ih := periodic_window M p hp m
      exact M.ring.trans hshift (M.ring.trans hrot ih)

/-! ## Sums with a singleton indicator -/

/-- A finite sum with a single non-zero indicator term is the single product. -/
theorem sumN_single_mul {α : Type} (R : SetoidRing α) (f : Nat → α) (c : α) :
    ∀ (n s : Nat), s < n →
      R.eq
        (sumN R (fun t => R.mul (f t) (if t = s then c else R.zero)) n)
        (R.mul (f s) c) := by
  intro n s hs
  have hcongr : R.eq
      (sumN R (fun t => R.mul (f t) (if t = s then c else R.zero)) n)
      (sumN R (fun t => if t = s then R.mul (f s) c else R.zero) n) := by
    refine sumN_congr R n ?_
    intro t ht
    by_cases hts : t = s
    · have hif1 : (if t = s then c else R.zero) = c := ite_eq_left hts
      have hif2 : (if t = s then R.mul (f s) c else R.zero) = R.mul (f s) c :=
        ite_eq_left hts
      rw [hif1, hif2]
      rw [hts]
      exact R.refl _
    · have hif1 : (if t = s then c else R.zero) = R.zero := ite_eq_right hts
      have hif2 : (if t = s then R.mul (f s) c else R.zero) = R.zero :=
        ite_eq_right hts
      rw [hif1, hif2]
      exact R.mulZero (f t)
  exact R.trans hcongr (sumN_single R (R.mul (f s) c) n s hs)

/-- The product of two finite sums is the double sum of products. -/
theorem sumN_mul_sumN {α : Type} (R : SetoidRing α) (a b : Nat → α) :
    ∀ n : Nat,
      R.eq (R.mul (sumN R a n) (sumN R b n))
        (sumN R (fun t => sumN R (fun u => R.mul (a t) (b u)) n) n) := by
  intro n
  have h1 : R.eq
      (sumN R (fun t => sumN R (fun u => R.mul (a t) (b u)) n) n)
      (sumN R (fun t => R.mul (a t) (sumN R b n)) n) := by
    refine sumN_congr R n ?_
    intro t ht
    exact sumN_mul_left R (a t) b n
  have h2 : R.eq
      (sumN R (fun t => R.mul (a t) (sumN R b n)) n)
      (R.mul (sumN R a n) (sumN R b n)) :=
    sumN_mul_right R a (sumN R b n) n
  exact R.symm (R.trans h1 h2)

/-! ## Shift-to-phase transport -/

/-- Shifting a periodic signal by m multiplies its frequency-j transform by
zeta^{-j m}. -/
theorem IT1_cyclo_shift : T_IT1_cyclo_shift_stmt := by
  intro α M f hf m j
  have hp : ∀ s, M.ring.eq
      (M.ring.mul (f (s + M.n)) (ePos M (j * (s + M.n))))
      (M.ring.mul (f s) (ePos M (j * s))) := by
    intro s
    have hf1 := hf s
    have harg : j * (s + M.n) = j * s + j * M.n := Nat.mul_add j s M.n
    have he : M.ring.eq (ePos M (j * (s + M.n)))
        (M.ring.mul (ePos M (j * s)) (ePos M (j * M.n))) := by
      unfold ePos
      rw [harg]
      exact SetoidRing.powNat_add M.ring M.zeta (j * s) (j * M.n)
    have hej : M.ring.eq (ePos M (j * M.n)) M.ring.one := by
      unfold ePos
      have h1 : M.ring.eq
          (SetoidRing.powNat M.ring M.zeta (j * M.n))
          (SetoidRing.powNat M.ring
            (SetoidRing.powNat M.ring M.zeta M.n) j) := by
        rw [Nat.mul_comm j M.n]
        exact M.ring.symm (powNat_powNat M.ring M.zeta M.n j)
      have h2 := powNat_congr M.ring M.zetaPowN j
      have h3 := powNat_one_eq M.ring j
      exact M.ring.trans h1 (M.ring.trans h2 h3)
    refine M.ring.trans (M.ring.congrMul hf1 he) ?_
    refine M.ring.trans
      (M.ring.congrMul (M.ring.refl (f s))
        (M.ring.congrMul (M.ring.refl (ePos M (j * s))) hej)) ?_
    refine M.ring.trans
      (M.ring.congrMul (M.ring.refl (f s))
        (M.ring.mulOne (ePos M (j * s)))) ?_
    exact M.ring.refl _
  have hterm : ∀ t, M.ring.eq
      (M.ring.mul (f (t + m)) (ePos M (j * t)))
      (M.ring.mul
        (M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) (eNeg M (j * m))) := by
    intro t
    have harg : j * (t + m) = j * t + j * m := Nat.mul_add j t m
    have he : M.ring.eq (ePos M (j * (t + m)))
        (M.ring.mul (ePos M (j * t)) (ePos M (j * m))) := by
      unfold ePos
      rw [harg]
      exact SetoidRing.powNat_add M.ring M.zeta (j * t) (j * m)
    have hbc : M.ring.eq
        (M.ring.mul (ePos M (j * m)) (eNeg M (j * m))) M.ring.one :=
      ePos_mul_eNeg M (j * m)
    refine M.ring.symm ?_
    have h1 : M.ring.eq
        (M.ring.mul
          (M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) (eNeg M (j * m)))
        (M.ring.mul
          (M.ring.mul (f (t + m))
            (M.ring.mul (ePos M (j * t)) (ePos M (j * m))))
          (eNeg M (j * m))) :=
      M.ring.congrMul
        (M.ring.congrMul (M.ring.refl (f (t + m))) he)
        (M.ring.refl (eNeg M (j * m)))
    refine M.ring.trans h1 ?_
    have hreassoc : M.ring.eq
        (M.ring.mul
          (M.ring.mul (f (t + m))
            (M.ring.mul (ePos M (j * t)) (ePos M (j * m))))
          (eNeg M (j * m)))
        (M.ring.mul (f (t + m))
          (M.ring.mul (ePos M (j * t))
            (M.ring.mul (ePos M (j * m)) (eNeg M (j * m))))) := by
      let env : Nat → α := fun i =>
        if i = 0 then f (t + m)
        else if i = 1 then ePos M (j * t)
        else if i = 2 then ePos M (j * m)
        else eNeg M (j * m)
      exact ring_eq M.ring env
        (rrM (rrM (rrV 0) (rrM (rrV 1) (rrV 2))) (rrV 3))
        (rrM (rrV 0) (rrM (rrV 1) (rrM (rrV 2) (rrV 3)))) (by rfl)
    refine M.ring.trans hreassoc ?_
    refine M.ring.trans
      (M.ring.congrMul (M.ring.refl (f (t + m)))
        (M.ring.congrMul (M.ring.refl (ePos M (j * t))) hbc)) ?_
    refine M.ring.trans
      (M.ring.congrMul (M.ring.refl (f (t + m)))
        (M.ring.mulOne (ePos M (j * t)))) ?_
    exact M.ring.refl _
  have hstep1 : M.ring.eq
      (dft M (shiftSignal m f) j)
      (sumN M.ring
        (fun t => M.ring.mul (f (t + m)) (ePos M (j * t))) M.n) :=
    M.ring.refl _
  have hstep2 : M.ring.eq
      (sumN M.ring
        (fun t => M.ring.mul (f (t + m)) (ePos M (j * t))) M.n)
      (sumN M.ring
        (fun t => M.ring.mul
          (M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) (eNeg M (j * m)))
        M.n) :=
    sumN_congr M.ring M.n (fun t ht => hterm t)
  have hstep3 : M.ring.eq
      (sumN M.ring
        (fun t => M.ring.mul
          (M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) (eNeg M (j * m)))
        M.n)
      (M.ring.mul
        (sumN M.ring
          (fun t => M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) M.n)
        (eNeg M (j * m))) :=
    sumN_mul_right M.ring
      (fun t => M.ring.mul (f (t + m)) (ePos M (j * (t + m))))
      (eNeg M (j * m)) M.n
  have hwin := periodic_window M
    (fun s => M.ring.mul (f s) (ePos M (j * s))) hp m
  have hstep4 : M.ring.eq
      (M.ring.mul
        (sumN M.ring
          (fun t => M.ring.mul (f (t + m)) (ePos M (j * (t + m)))) M.n)
        (eNeg M (j * m)))
      (M.ring.mul (dft M f j) (eNeg M (j * m))) :=
    M.ring.congrMul hwin (M.ring.refl _)
  have hstep5 : M.ring.eq
      (M.ring.mul (dft M f j) (eNeg M (j * m)))
      (M.ring.mul (eNeg M (j * m)) (dft M f j)) :=
    M.ring.mulComm _ _
  exact M.ring.trans hstep1
    (M.ring.trans hstep2 (M.ring.trans hstep3 (M.ring.trans hstep4 hstep5)))

/-! ## Exact inversion -/

/-- The exact inverse transform recovers every periodic signal. -/
theorem IT1_cyclo_inversion : T_IT1_cyclo_inversion_stmt := by
  intro α M f hper s hs
  have hstep1 : M.ring.eq (invDft M (dft M f) s)
      (sumN M.ring
        (fun j => sumN M.ring
          (fun t => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        M.n) := by
    unfold invDft
    refine sumN_congr M.ring M.n ?_
    intro j hj
    have hm := sumN_mul_right M.ring
      (fun t => M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s)) M.n
    exact M.ring.symm hm
  have hstep2 : M.ring.eq
      (sumN M.ring
        (fun j => sumN M.ring
          (fun t => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        M.n)
      (sumN M.ring
        (fun t => sumN M.ring
          (fun j => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        M.n) :=
    sumN_swap M.ring
      (fun j t => M.ring.mul
        (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s)))
      M.n M.n
  have hinner : ∀ t, t < M.n →
      M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        (M.ring.mul (f t)
          (if t = s then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)) := by
    intro t ht
    have hterm : ∀ j, j < M.n →
        M.ring.eq
          (M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s)))
          (M.ring.mul (f t)
            (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))) :=
      fun j hj => M.ring.mulAssoc (f t) (ePos M (j * t)) (eNeg M (j * s))
    have hsum1 : M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        (sumN M.ring
          (fun j => M.ring.mul (f t)
            (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))) M.n) :=
      sumN_congr M.ring M.n hterm
    have hsum2 : M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul (f t)
            (M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))) M.n)
        (M.ring.mul (f t)
          (sumN M.ring
            (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * s))) M.n)) :=
      sumN_mul_left M.ring (f t)
        (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * s))) M.n
    have ho := IT1_cyclo_orthogonality M s t hs ht
    have hcomm : (if s = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)
        = (if t = s then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero) :=
      ite_eq_comm (M.ring.ofInt (Int.ofNat M.n)) M.ring.zero s t
    rw [hcomm] at ho
    exact M.ring.trans hsum1
      (M.ring.trans hsum2 (M.ring.congrMul (M.ring.refl (f t)) ho))
  have hstep3 : M.ring.eq
      (sumN M.ring
        (fun t => sumN M.ring
          (fun j => M.ring.mul
            (M.ring.mul (f t) (ePos M (j * t))) (eNeg M (j * s))) M.n)
        M.n)
      (sumN M.ring
        (fun t => M.ring.mul (f t)
          (if t = s then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero))
        M.n) :=
    sumN_congr M.ring M.n (fun t ht => hinner t ht)
  have hstep4 : M.ring.eq
      (sumN M.ring
        (fun t => M.ring.mul (f t)
          (if t = s then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero))
        M.n)
      (M.ring.mul (f s) (M.ring.ofInt (Int.ofNat M.n))) :=
    sumN_single_mul M.ring f (M.ring.ofInt (Int.ofNat M.n)) M.n s hs
  have hinv : M.ring.eq (invDft M (dft M f) s)
      (M.ring.mul (f s) (M.ring.ofInt (Int.ofNat M.n))) :=
    M.ring.trans hstep1 (M.ring.trans hstep2 (M.ring.trans hstep3 hstep4))
  exact M.ring.trans
    (M.ring.mulComm (M.ring.ofInt (Int.ofNat M.n)) (f s))
    (M.ring.symm hinv)

/-! ## Exact rational Parseval -/

/-- The conjugated transform energy is n times the signal energy. -/
theorem IT1_cyclo_parseval : T_IT1_cyclo_parseval_stmt := by
  intro α M f hper
  let H : Nat → Nat → Nat → α := fun j t u =>
    M.ring.mul (M.ring.mul (f t) (ePos M (j * t)))
      (M.ring.mul (M.conj (f u)) (eNeg M (j * u)))
  have hconjDft : ∀ j, M.ring.eq (M.conj (dft M f j))
      (sumN M.ring
        (fun u => M.ring.mul (M.conj (f u)) (eNeg M (j * u))) M.n) := by
    intro j
    have h1 : M.ring.eq (M.conj (dft M f j))
        (sumN M.ring
          (fun t => M.conj (M.ring.mul (f t) (ePos M (j * t)))) M.n) := by
      unfold dft
      exact conj_sumN M
        (fun t => M.ring.mul (f t) (ePos M (j * t))) M.n
    refine M.ring.trans h1 ?_
    have hterm : ∀ u, u < M.n →
        M.ring.eq (M.conj (M.ring.mul (f u) (ePos M (j * u))))
          (M.ring.mul (M.conj (f u)) (eNeg M (j * u))) := by
      intro u hu
      refine M.ring.trans (M.conjMul (f u) (ePos M (j * u))) ?_
      refine M.ring.congrMul (M.ring.refl (M.conj (f u))) ?_
      unfold ePos eNeg
      have h := conj_powNat M M.zeta (j * u)
      have hz : M.ring.eq (M.conj M.zeta) (zetaInv M) := M.conjZeta
      exact M.ring.trans h (powNat_congr M.ring hz (j * u))
    exact sumN_congr M.ring M.n hterm
  have hE1 : M.ring.eq (cycloEnergy M (dft M f))
      (sumN M.ring
        (fun j => sumN M.ring
          (fun t => sumN M.ring (fun u => H j t u) M.n) M.n) M.n) := by
    unfold cycloEnergy
    refine sumN_congr M.ring M.n ?_
    intro j hj
    let A : Nat → α := fun t => M.ring.mul (f t) (ePos M (j * t))
    let B : Nat → α := fun u => M.ring.mul (M.conj (f u)) (eNeg M (j * u))
    have hc : M.ring.eq
        (M.ring.mul (dft M f j) (M.conj (dft M f j)))
        (M.ring.mul (sumN M.ring A M.n) (sumN M.ring B M.n)) := by
      refine M.ring.congrMul ?_ (hconjDft j)
      exact M.ring.refl _
    have hm := sumN_mul_sumN M.ring A B M.n
    exact M.ring.trans hc hm
  have hswap1 := sumN_swap M.ring
    (fun j t => sumN M.ring (fun u => H j t u) M.n) M.n M.n
  have hE2 : M.ring.eq
      (sumN M.ring
        (fun j => sumN M.ring
          (fun t => sumN M.ring (fun u => H j t u) M.n) M.n) M.n)
      (sumN M.ring
        (fun t => sumN M.ring
          (fun u => sumN M.ring (fun j => H j t u) M.n) M.n) M.n) := by
    refine M.ring.trans hswap1 ?_
    refine sumN_congr M.ring M.n ?_
    intro t ht
    exact sumN_swap M.ring (fun j u => H j t u) M.n M.n
  have hinner : ∀ t u, t < M.n → u < M.n →
      M.ring.eq
        (sumN M.ring (fun j => H j t u) M.n)
        (M.ring.mul (M.ring.mul (f t) (M.conj (f u)))
          (if u = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)) := by
    intro t u ht hu
    have hterm : ∀ j, j < M.n →
        M.ring.eq (H j t u)
          (M.ring.mul (M.ring.mul (f t) (M.conj (f u)))
            (M.ring.mul (ePos M (j * t)) (eNeg M (j * u)))) := by
      intro j hj
      unfold H
      exact SetoidRing.mid4 M.ring (f t) (ePos M (j * t))
        (M.conj (f u)) (eNeg M (j * u))
    have hsum1 := sumN_congr M.ring M.n hterm
    have hsum2 : M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul (M.ring.mul (f t) (M.conj (f u)))
            (M.ring.mul (ePos M (j * t)) (eNeg M (j * u)))) M.n)
        (M.ring.mul (M.ring.mul (f t) (M.conj (f u)))
          (sumN M.ring
            (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * u))) M.n)) :=
      sumN_mul_left M.ring (M.ring.mul (f t) (M.conj (f u)))
        (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * u))) M.n
    have ho := IT1_cyclo_orthogonality M u t hu ht
    exact M.ring.trans hsum1
      (M.ring.trans hsum2 (M.ring.congrMul (M.ring.refl _) ho))
  have hE3 : M.ring.eq
      (sumN M.ring
        (fun t => sumN M.ring
          (fun u => sumN M.ring (fun j => H j t u) M.n) M.n) M.n)
      (sumN M.ring
        (fun t => M.ring.mul
          (M.ring.mul (f t) (M.conj (f t)))
          (M.ring.ofInt (Int.ofNat M.n))) M.n) := by
    refine sumN_congr M.ring M.n ?_
    intro t ht
    have hcongr_u : M.ring.eq
        (sumN M.ring (fun u => sumN M.ring (fun j => H j t u) M.n) M.n)
        (sumN M.ring
          (fun u => M.ring.mul (M.ring.mul (f t) (M.conj (f u)))
            (if u = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero))
          M.n) := by
      refine sumN_congr M.ring M.n ?_
      intro u hu
      exact hinner t u ht hu
    have hsingle := sumN_single_mul M.ring
      (fun u => M.ring.mul (f t) (M.conj (f u)))
      (M.ring.ofInt (Int.ofNat M.n)) M.n t ht
    exact M.ring.trans hcongr_u hsingle
  have hE4 : M.ring.eq
      (sumN M.ring
        (fun t => M.ring.mul
          (M.ring.mul (f t) (M.conj (f t)))
          (M.ring.ofInt (Int.ofNat M.n))) M.n)
      (M.ring.mul (M.ring.ofInt (Int.ofNat M.n)) (cycloEnergy M f)) := by
    have hright := sumN_mul_right M.ring
      (fun t => M.ring.mul (f t) (M.conj (f t)))
      (M.ring.ofInt (Int.ofNat M.n)) M.n
    refine M.ring.trans hright ?_
    exact M.ring.mulComm (cycloEnergy M f) (M.ring.ofInt (Int.ofNat M.n))
  exact M.ring.trans hE1 (M.ring.trans hE2 (M.ring.trans hE3 hE4))

end IT1

end Qubiticks
