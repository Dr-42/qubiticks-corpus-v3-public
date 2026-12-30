import Qubiticks.Era1.Strata4_Hadronic.HD1_Shell_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Core.OrderKit
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Proofs

/-!
Era 1 - Strata 4 (Hadronic) - HD.1 - PROOFS.

The proofs of the five hadronic-shell theorem contracts: the lattice
commutator and discrete Leibniz law, the ADM lapse-phase unification, the
conformal cone partition and pair-weight maximum, the C3 colour-octet split
with the Cartan polynomial, and the coupled twelve-boson gauge Gram operator.
Each compiled theorem unfolds its *_stmt wrapper so the proved type is the
locked statement. Every footprint stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks
namespace HD1

/-! ### Shared rational and Gaussian helpers -/
theorem hd1_sub_zero_iff (a b : RatV3) : (qEq (qSub a b) qZero ↔ qEq a b) := by
  exact ⟨OrderKit.qEq_of_sub_zero, OrderKit.qSub_zero_of_eq⟩

theorem hd1_four_eq_iff (eps : RatV3) :
    (qEq qOne (qMul qFour eps) ↔ qEq eps qQuarter) := by
  constructor
  · intro h
    simp only [qEq, qOne, qMul, qFour, qQuarter, Int.natCast_mul, Int.natCast_one,
      Int.mul_one, Int.one_mul] at h ⊢
    omega
  · intro h
    simp only [qEq, qOne, qMul, qFour, qQuarter, Int.natCast_mul, Int.natCast_one,
      Int.mul_one, Int.one_mul] at h ⊢
    omega

theorem hd1_four_lt_iff (eps : RatV3) :
    (qLt (qMul qFour eps) qOne ↔ qLt eps qQuarter) := by
  have hq : qEq (qMul qFour qQuarter) qOne := by decide
  constructor
  · intro h
    have h' : qLt (qMul qFour eps) (qMul qFour qQuarter) := by
      exact (qLt_congr (qEq_refl _) (qEq_symm hq)).mp h
    exact OrderKit.qLt_cancel_mul_left (by decide : qLt qZero qFour) h'
  · intro h
    have h' : qLt (qMul qFour eps) (qMul qFour qQuarter) := by
      exact OrderKit.qLt_mul_pos_left h (by decide : qLt qZero qFour)
    exact (qLt_congr (qEq_refl _) hq).mp h'

theorem hd1_right_distrib (a b c : RatV3) :
    qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  exact qEq_trans (qMul_comm (qAdd a b) c)
    (qEq_trans (qMul_distrib c a b)
      (qEq_congr_add (qMul_comm c a) (qMul_comm c b)))

theorem hd1_qOne_mul (a : RatV3) : qEq (qMul qOne a) a := by
  exact qEq_trans (qMul_comm qOne a) (qMul_one a)

theorem hd1_factor (X c : RatV3) : qEq (qAdd X (qMul c X)) (qMul (qAdd qOne c) X) := by
  have h1 : qEq (qMul (qAdd qOne c) X) (qAdd (qMul qOne X) (qMul c X)) := by
    exact hd1_right_distrib qOne c X
  have h2 : qEq (qMul qOne X) X := hd1_qOne_mul X
  have h3 : qEq (qAdd (qMul qOne X) (qMul c X)) (qAdd X (qMul c X)) := by
    exact qEq_congr_add h2 (qEq_refl _)
  exact qEq_symm (qEq_trans h1 h3)

theorem hd1_qFour_qQuarter : qEq (qMul qFour qQuarter) qOne := by decide
theorem hd1_qTwo_qHalf : qEq (qMul qTwo qHalf) qOne := by decide
theorem hd1_qHalf_qHalf : qEq (qMul qHalf qHalf) qQuarter := by decide
theorem hd1_qFour_deltaNu : qEq (qMul qFour QB2.deltaNu) qHalf := by decide
theorem hd1_qAdd_qHalf : qEq (qAdd qHalf qHalf) qOne := by decide

theorem hd1_qZero_mul (a : RatV3) : qEq (qMul qZero a) qZero := by
  exact qEq_trans (qMul_comm qZero a) (qMul_zero a)

theorem hd1_qSub_lt_zero_iff (b a : RatV3) : (qLt (qSub b a) qZero ↔ qLt b a) := by
  constructor
  · intro h
    have h1 : qLt (qAdd (qSub b a) a) (qAdd qZero a) := qAdd_qLt _ _ _ h
    have eL : qEq (qAdd (qSub b a) a) b := qAdd_sub_cancel b a
    have eR : qEq (qAdd qZero a) a := qZero_add a
    exact (qLt_congr eL eR).mp h1
  · intro h
    have h1 : qLt (qAdd b (qNeg a)) (qAdd a (qNeg a)) := qAdd_qLt b a (qNeg a) h
    have eL : qEq (qAdd b (qNeg a)) (qSub b a) := qEq_refl _
    have eR : qEq (qAdd a (qNeg a)) qZero := qAdd_neg a
    exact (qLt_congr eL eR).mp h1

theorem hd1_qZero_mul_iff (eps : RatV3) :
    (qLt qZero (qMul qFour eps) ↔ qLt qZero eps) := by
  have hq4 : qLt qZero qFour := by decide
  constructor
  · intro h
    have h' : qLt (qMul qFour qZero) (qMul qFour eps) := by
      exact (qLt_congr (qMul_zero qFour) (qEq_refl _)).mpr h
    exact OrderKit.qLt_cancel_mul_left hq4 h'
  · intro h
    have h' : qLt (qMul qFour qZero) (qMul qFour eps) := by
      exact OrderKit.qLt_mul_pos_left h hq4
    exact (qLt_congr (qMul_zero qFour) (qEq_refl _)).mp h'

theorem hd1_qMul_left_cancel {a b c : RatV3} (ha : ¬ qEq a qZero)
    (h : qEq (qMul a b) (qMul a c)) : qEq b c := by
  have han : a.num ≠ 0 := fun h0 => ha ((qEq_zero_iff a).mpr h0)
  have haden : (a.den : Int) ≠ 0 := qDen_ne_zero a
  have hprodne : a.num * (a.den : Int) ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact han h1
    · exact haden h1
  have hh := h
  simp only [qEq, qMul, Int.natCast_mul] at hh
  have hL : (b.num * (c.den : Int)) * (a.num * (a.den : Int))
      = (a.num * b.num) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have hR : (c.num * (b.den : Int)) * (a.num * (a.den : Int))
      = (a.num * c.num) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have h2 : (b.num * (c.den : Int)) * (a.num * (a.den : Int))
      = (c.num * (b.den : Int)) * (a.num * (a.den : Int)) := by
    exact Eq.trans hL (Eq.trans hh (Eq.symm hR))
  have h3 : b.num * (c.den : Int) = c.num * (b.den : Int) := by
    exact Int.eq_of_mul_eq_mul_right hprodne h2
  show qEq b c
  exact h3

theorem hd1_qSq_eq_zero_iff (s : RatV3) : (qEq (qMul s s) qZero ↔ qEq s qZero) := by
  constructor
  · intro h
    have hnum : (qMul s s).num = 0 := (qEq_zero_iff (qMul s s)).mp h
    have hprod : s.num * s.num = 0 := by simpa [qMul] using hnum
    rcases Int.mul_eq_zero.mp hprod with h0 | h0
    · exact (qEq_zero_iff s).mpr h0
    · exact (qEq_zero_iff s).mpr h0
  · intro h
    have h0 : s.num = 0 := (qEq_zero_iff s).mp h
    have hnum : (qMul s s).num = 0 := by simp [qMul, h0]
    exact (qEq_zero_iff (qMul s s)).mpr hnum

theorem hd1_eq_neg_of_add_eq_zero {x y : RatV3} (h : qEq (qAdd x y) qZero) :
    qEq x (qNeg y) := by
  have eL : qEq (qAdd (qAdd x y) (qNeg y)) x := by
    exact qEq_trans (qAdd_assoc x y (qNeg y))
      (qEq_trans (qEq_congr_add (qEq_refl x) (qAdd_neg y)) (qAdd_zero x))
  have eR : qEq (qAdd (qAdd x y) (qNeg y)) (qAdd qZero (qNeg y)) := by
    exact qEq_congr_add h (qEq_refl _)
  have eR2 : qEq (qAdd qZero (qNeg y)) (qNeg y) := qZero_add (qNeg y)
  exact qEq_trans (qEq_symm eL) (qEq_trans eR eR2)

theorem hd1_qMul_neg_right (a b : RatV3) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  have h : qEq (qAdd (qMul a (qNeg b)) (qMul a b)) qZero := by
    have e1 : qEq (qAdd (qMul a (qNeg b)) (qMul a b)) (qMul a (qAdd (qNeg b) b)) := by
      exact qEq_symm (qMul_distrib a (qNeg b) b)
    have e2 : qEq (qAdd (qNeg b) b) qZero := by
      exact qEq_trans (qEq_symm (qAdd_comm b (qNeg b))) (qAdd_neg b)
    have e3 : qEq (qMul a (qAdd (qNeg b) b)) (qMul a qZero) := qEq_congr_mul (qEq_refl a) e2
    have e4 : qEq (qMul a qZero) qZero := qMul_zero a
    exact qEq_trans e1 (qEq_trans e3 e4)
  exact hd1_eq_neg_of_add_eq_zero h

theorem hd1_qMul_sub (a b c : RatV3) : qEq (qMul a (qSub b c)) (qSub (qMul a b) (qMul a c)) := by
  have e1 : qEq (qMul a (qAdd b (qNeg c))) (qAdd (qMul a b) (qMul a (qNeg c))) := by
    exact qMul_distrib a b (qNeg c)
  have e2 : qEq (qMul a (qNeg c)) (qNeg (qMul a c)) := hd1_qMul_neg_right a c
  have e3 : qEq (qAdd (qMul a b) (qMul a (qNeg c))) (qAdd (qMul a b) (qNeg (qMul a c))) := by
    exact qEq_congr_add (qEq_refl _) e2
  exact qEq_trans e1 e3

theorem hd1_gSub_congr {a a' b b' : GaussianRat} (h1 : gEq a a') (h2 : gEq b b') :
    gEq (gSub a b) (gSub a' b') := by
  show gEq (gAdd a (gNeg b)) (gAdd a' (gNeg b'))
  exact bt3_gAdd_congr h1 (bt3_gNeg_congr h2)

theorem hd1_gSub_gOfRat (a b : RatV3) : gEq (gSub (gOfRat a) (gOfRat b)) (gOfRat (qSub a b)) := by
  have e1 : gEq (gNeg (gOfRat b)) (gOfRat (qNeg b)) := RingKit.gneg_ofRat b
  have e2 : gEq (gAdd (gOfRat a) (gOfRat (qNeg b))) (gOfRat (qAdd a (qNeg b))) := by
    exact RingKit.gadd_ofRat a (qNeg b)
  have e3 : qEq (qAdd a (qNeg b)) (qSub a b) := qEq_refl _
  show gEq (gAdd (gOfRat a) (gNeg (gOfRat b))) (gOfRat (qSub a b))
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) e1)
    (bt3_gEq_trans e2 (QB2.qb2_gOfRat_congr e3))

/-! ### T.HD.1.1 — lattice commutator and discrete Leibniz law -/
theorem hd1_qOfInt_succ (k : Nat) : qEq (qOfInt (k + 1)) (qAdd (qOfInt k) (qOfInt 1)) := by
  show (qOfInt (k + 1)).num * ((qAdd (qOfInt k) (qOfInt 1)).den : Int)
    = (qAdd (qOfInt k) (qOfInt 1)).num * ((qOfInt (k + 1)).den : Int)
  simp only [qOfInt, qAdd, Int.natCast_mul, Int.natCast_one]
  omega

theorem hd1_latCommXD (f : Nat → RatV3) (k : Nat) :
    qEq (latCommXD f k) (qNeg (latShift f k)) := by
  show qEq (qSub (qMul (qOfInt k) (qSub (f (k + 1)) (f k)))
              (qSub (qMul (qOfInt (k + 1)) (f (k + 1))) (qMul (qOfInt k) (f k))))
          (qNeg (f (k + 1)))
  have hs : qEq (qOfInt (k + 1)) (qAdd (qOfInt k) (qOfInt 1)) := hd1_qOfInt_succ k
  have h1 : qEq (qMul (qOfInt (k + 1)) (f (k + 1)))
      (qMul (qAdd (qOfInt k) (qOfInt 1)) (f (k + 1))) := qEq_congr_mul hs (qEq_refl _)
  have h2 : qEq (qSub (qMul (qOfInt (k + 1)) (f (k + 1))) (qMul (qOfInt k) (f k)))
      (qSub (qMul (qAdd (qOfInt k) (qOfInt 1)) (f (k + 1))) (qMul (qOfInt k) (f k))) := by
    exact qEq_congr_sub h1 (qEq_refl _)
  have h3 : qEq (qSub (qMul (qOfInt k) (qSub (f (k + 1)) (f k)))
              (qSub (qMul (qOfInt (k + 1)) (f (k + 1))) (qMul (qOfInt k) (f k))))
      (qSub (qMul (qOfInt k) (qSub (f (k + 1)) (f k)))
            (qSub (qMul (qAdd (qOfInt k) (qOfInt 1)) (f (k + 1))) (qMul (qOfInt k) (f k)))) := by
    exact qEq_congr_sub (qEq_refl _) h2
  refine qEq_trans h3 ?_
  exact RingKit.qRing_eq (fun i => if i = 0 then qOfInt k else if i = 1 then f k else f (k + 1))
    (RingKit.RExpr.sub
      (RingKit.RExpr.mul (RingKit.RExpr.var 0)
        (RingKit.RExpr.sub (RingKit.RExpr.var 2) (RingKit.RExpr.var 1)))
      (RingKit.RExpr.sub
        (RingKit.RExpr.mul (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.const 1))
          (RingKit.RExpr.var 2))
        (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))))
    (RingKit.RExpr.neg (RingKit.RExpr.var 2)) rfl

theorem hd1_latCommXT (f : Nat → RatV3) (k : Nat) :
    qEq (latCommXT f k) (qNeg (latShift f k)) := by
  show qEq (qSub (qMul (qOfInt k) (f (k + 1))) (qMul (qOfInt (k + 1)) (f (k + 1))))
          (qNeg (f (k + 1)))
  have hs : qEq (qOfInt (k + 1)) (qAdd (qOfInt k) (qOfInt 1)) := hd1_qOfInt_succ k
  have h1 : qEq (qMul (qOfInt (k + 1)) (f (k + 1)))
      (qMul (qAdd (qOfInt k) (qOfInt 1)) (f (k + 1))) := qEq_congr_mul hs (qEq_refl _)
  refine qEq_trans (qEq_congr_sub (qEq_refl _) h1) ?_
  exact RingKit.qRing_eq (fun i => if i = 0 then qOfInt k else f (k + 1))
    (RingKit.RExpr.sub
      (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
      (RingKit.RExpr.mul (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.const 1))
        (RingKit.RExpr.var 1)))
    (RingKit.RExpr.neg (RingKit.RExpr.var 1)) rfl

theorem hd1_leibniz (f g : Nat → RatV3) (k : Nat) :
    qEq (latDiff (latPointMul f g) k)
      (qAdd (qMul (latDiff f k) (latShift g k)) (qMul (f k) (latDiff g k))) := by
  show qEq (qSub (qMul (f (k + 1)) (g (k + 1))) (qMul (f k) (g k)))
          (qAdd (qMul (qSub (f (k + 1)) (f k)) (g (k + 1)))
            (qMul (f k) (qSub (g (k + 1)) (g k))))
  exact RingKit.qRing_eq
    (fun i => if i = 0 then f k else if i = 1 then f (k + 1)
      else if i = 2 then g k else g (k + 1))
    (RingKit.RExpr.sub
      (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 3))
      (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 2)))
    (RingKit.RExpr.add
      (RingKit.RExpr.mul (RingKit.RExpr.sub (RingKit.RExpr.var 1) (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 3))
      (RingKit.RExpr.mul (RingKit.RExpr.var 0)
        (RingKit.RExpr.sub (RingKit.RExpr.var 3) (RingKit.RExpr.var 2)))) rfl

theorem hd1_T1 : T_HD_1_1_lattice_comm_stmt := by
  constructor
  · intro f k
    exact ⟨hd1_latCommXD f k, hd1_latCommXT f k⟩
  · intro f g k
    exact hd1_leibniz f g k

/-! ### T.HD.1.2 — ADM lapse-phase unification -/
theorem hd1_adm1 (rs rInv eps m pSq : RatV3)
    (h : qEq (qMul rs rInv) (qMul qFour eps)) :
    qEq (admLapseSq rs rInv) (QB1.omegaSq eps) ∧
    qEq (admShellRHS (admLapseSq rs rInv) m pSq) (QB2.admEnergySq eps m pSq) ∧
    (qEq (admLapseSq rs rInv) qZero ↔ qEq eps qQuarter) ∧
    (qLt qZero (admLapseSq rs rInv) ↔ qLt eps qQuarter) := by
  have hL : qEq (admLapseSq rs rInv) (QB1.omegaSq eps) := by
    show qEq (qSub qOne (qMul rs rInv)) (qSub qOne (qMul qFour eps))
    exact qEq_congr_sub (qEq_refl qOne) h
  have hS : qEq (admShellRHS (admLapseSq rs rInv) m pSq) (QB2.admEnergySq eps m pSq) := by
    show qEq (qMul (admLapseSq rs rInv) (qAdd (qMul m m) pSq))
      (qMul (QB1.omegaSq eps) (qAdd (qMul m m) pSq))
    exact qEq_congr_mul hL (qEq_refl _)
  have hZ : (qEq (admLapseSq rs rInv) qZero ↔ qEq eps qQuarter) :=
    (⟨fun x => qEq_trans (qEq_symm hL) x, fun x => qEq_trans hL x⟩ :
      (qEq (admLapseSq rs rInv) qZero ↔ qEq (QB1.omegaSq eps) qZero)).trans
      (by
        show (qEq (qSub qOne (qMul qFour eps)) qZero ↔ qEq eps qQuarter)
        exact (hd1_sub_zero_iff qOne (qMul qFour eps)).trans (hd1_four_eq_iff eps))
  have hLt : (qLt qZero (admLapseSq rs rInv) ↔ qLt eps qQuarter) :=
    (OrderKit.qLt_qZero_congr hL :
      (qLt qZero (admLapseSq rs rInv) ↔ qLt qZero (QB1.omegaSq eps))).trans
      (by
        show (qLt qZero (qSub qOne (qMul qFour eps)) ↔ qLt eps qQuarter)
        exact ((OrderKit.qSub_pos_iff (qMul qFour eps) qOne)).trans (hd1_four_lt_iff eps))
  exact ⟨hL, hS, hZ, hLt⟩

theorem hd1_adm2 (eps h0 l2inv : RatV3) :
    qEq (qMul (localHSq eps (qMul h0 h0)) (qMul qQuarter l2inv))
      (QB2.gLocal eps h0 l2inv) := by
  show qEq (qMul (qMul (QB1.omegaSq eps) (qMul h0 h0)) (qMul qQuarter l2inv))
    (qMul (QB1.omegaSq eps) (qMul qQuarter (qMul (qMul h0 h0) l2inv)))
  exact RingKit.qRing_eq
    (fun i => if i = 0 then QB1.omegaSq eps else if i = 1 then h0
      else if i = 2 then l2inv else qQuarter)
    (RingKit.RExpr.mul
      (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)))
      (RingKit.RExpr.mul (RingKit.RExpr.var 3) (RingKit.RExpr.var 2)))
    (RingKit.RExpr.mul (RingKit.RExpr.var 0)
      (RingKit.RExpr.mul (RingKit.RExpr.var 3)
        (RingKit.RExpr.mul (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1)) (RingKit.RExpr.var 2))))
    rfl

theorem hd1_adm3 (eps m : RatV3) :
    qEq (admShellRHS (QB1.omegaSq eps) m (QB2.bornMinPSq m))
      (qMul (QB1.omegaSq eps) (QB2.bornMinESq m)) := by
  have hAB : qEq (qAdd (qMul m m) (QB2.bornMinPSq m)) (QB2.bornMinESq m) := by
    show qEq (qAdd (qMul m m) (qMul QB2.qThreeQuarters (qMul m m)))
      (qMul QB2.qSevenQuarters (qMul m m))
    have hfac : qEq (qAdd (qMul m m) (qMul QB2.qThreeQuarters (qMul m m)))
        (qMul (qAdd qOne QB2.qThreeQuarters) (qMul m m)) := by
      exact hd1_factor (qMul m m) QB2.qThreeQuarters
    have hcoef : qEq (qAdd qOne QB2.qThreeQuarters) QB2.qSevenQuarters := by decide
    exact qEq_trans hfac (qEq_congr_mul hcoef (qEq_refl _))
  show qEq (qMul (QB1.omegaSq eps) (qAdd (qMul m m) (QB2.bornMinPSq m)))
    (qMul (QB1.omegaSq eps) (QB2.bornMinESq m))
  exact qEq_congr_mul (qEq_refl _) hAB

theorem hd1_T2 : T_HD_1_2_adm_unification_stmt := by
  constructor
  · intro rs rInv eps m pSq h
    exact hd1_adm1 rs rInv eps m pSq h
  · constructor
    · intro eps h0 l2inv
      exact hd1_adm2 eps h0 l2inv
    · intro eps m
      exact hd1_adm3 eps m

/-! ### T.HD.1.3 — conformal cone partition and pair-weight maximum -/
theorem hd1_pair_defect (eps : RatV3) :
    qEq (qSub qQuarter (wPair eps))
      (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf)) := by
  have hw : qEq (wPair eps)
      (qSub (qMul qFour eps) (qMul (qMul qFour eps) (qMul qFour eps))) := by
    show qEq (qMul (qMul qFour eps) (qSub qOne (qMul qFour eps)))
      (qSub (qMul qFour eps) (qMul (qMul qFour eps) (qMul qFour eps)))
    exact RingKit.qRing_eq (fun _ => qMul qFour eps)
      (RingKit.RExpr.mul (RingKit.RExpr.var 0)
        (RingKit.RExpr.sub (RingKit.RExpr.const 1) (RingKit.RExpr.var 0)))
      (RingKit.RExpr.sub (RingKit.RExpr.var 0)
        (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))) rfl
  have hLC : qEq (qSub qQuarter (wPair eps))
      (qAdd (qSub (qMul (qMul qFour eps) (qMul qFour eps)) (qMul qFour eps)) qQuarter) := by
    refine qEq_trans (qEq_congr_sub (qEq_refl qQuarter) hw) ?_
    exact RingKit.qRing_eq (fun i => if i = 0 then qMul qFour eps else qQuarter)
      (RingKit.RExpr.sub (RingKit.RExpr.var 1)
        (RingKit.RExpr.sub (RingKit.RExpr.var 0)
          (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))))
      (RingKit.RExpr.add
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 1)) rfl
  have hRE1 : qEq (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf))
      (qAdd (qSub (qMul (qMul qFour eps) (qMul qFour eps))
            (qAdd (qMul (qMul qFour eps) qHalf) (qMul qHalf (qMul qFour eps))))
        (qMul qHalf qHalf)) := by
    exact RingKit.qRing_eq (fun i => if i = 0 then qMul qFour eps else qHalf)
      (RingKit.RExpr.mul (RingKit.RExpr.sub (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
        (RingKit.RExpr.sub (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))
      (RingKit.RExpr.add
        (RingKit.RExpr.sub (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
          (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
            (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 0))))
        (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
  have h2uh : qEq (qAdd (qMul (qMul qFour eps) qHalf) (qMul qHalf (qMul qFour eps)))
      (qMul qFour eps) := by
    have hc : qEq (qMul qHalf (qMul qFour eps)) (qMul (qMul qFour eps) qHalf) := by
      exact qMul_comm qHalf (qMul qFour eps)
    have e1 : qEq (qAdd (qMul (qMul qFour eps) qHalf) (qMul qHalf (qMul qFour eps)))
        (qAdd (qMul (qMul qFour eps) qHalf) (qMul (qMul qFour eps) qHalf)) := by
      exact qEq_congr_add (qEq_refl _) hc
    have e2 : qEq (qAdd (qMul (qMul qFour eps) qHalf) (qMul (qMul qFour eps) qHalf))
        (qMul (qMul qFour eps) (qAdd qHalf qHalf)) := by
      exact qEq_symm (qMul_distrib (qMul qFour eps) qHalf qHalf)
    have e5 : qEq (qMul (qMul qFour eps) (qAdd qHalf qHalf)) (qMul (qMul qFour eps) qOne) := by
      exact qEq_congr_mul (qEq_refl _) hd1_qAdd_qHalf
    have e6 : qEq (qMul (qMul qFour eps) qOne) (qMul qFour eps) := by
      exact qMul_one _
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e5 e6))
  have hRC : qEq (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf))
      (qAdd (qSub (qMul (qMul qFour eps) (qMul qFour eps)) (qMul qFour eps)) qQuarter) := by
    refine qEq_trans hRE1 ?_
    exact qEq_congr_add (qEq_congr_sub (qEq_refl _) h2uh) hd1_qHalf_qHalf
  exact qEq_trans hLC (qEq_symm hRC)

theorem hd1_cone_partition (eps : RatV3) : qEq (qAdd (coneCos eps) (coneSolidFrac eps)) qOne := by
  show qEq (qAdd (qSub qOne (qMul qFour eps)) (qMul qFour eps)) qOne
  exact RingKit.qRing_eq (fun _ => eps)
    (RingKit.RExpr.add
      (RingKit.RExpr.sub (RingKit.RExpr.const 1)
        (RingKit.RExpr.mul (RingKit.RExpr.const 4) (RingKit.RExpr.var 0)))
      (RingKit.RExpr.mul (RingKit.RExpr.const 4) (RingKit.RExpr.var 0)))
    (RingKit.RExpr.const 1) rfl

theorem hd1_pair_bound (eps : RatV3) : qLe (wPair eps) qQuarter := by
  have hsq : qLe qZero (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf)) := by
    exact OrderKit.qSq_nonneg _
  have hle : qLe qZero (qSub qQuarter (wPair eps)) := by
    exact (qLe_congr (qEq_refl qZero) (qEq_symm (hd1_pair_defect eps))).mp hsq
  exact qLe_of_qLe_qZero_qSub hle

theorem hd1_four_eps_iff (eps : RatV3) :
    (qEq (qMul qFour eps) qHalf ↔ qEq eps QB2.deltaNu) := by
  have hd : qEq (qMul qFour QB2.deltaNu) qHalf := hd1_qFour_deltaNu
  constructor
  · intro h
    have h2 : qEq (qMul qFour eps) (qMul qFour QB2.deltaNu) := qEq_trans h (qEq_symm hd)
    exact hd1_qMul_left_cancel (by decide : ¬ qEq qFour qZero) h2
  · intro h
    have h2 : qEq (qMul qFour eps) (qMul qFour QB2.deltaNu) := qEq_congr_mul (qEq_refl _) h
    exact qEq_trans h2 hd

theorem hd1_pair_max_iff (eps : RatV3) :
    (qEq (wPair eps) qQuarter ↔ qEq eps QB2.deltaNu) := by
  have h1 : (qEq (wPair eps) qQuarter ↔ qEq qQuarter (wPair eps)) := by
    exact ⟨fun h => qEq_symm h, fun h => qEq_symm h⟩
  have h2 : (qEq qQuarter (wPair eps) ↔ qEq (qSub qQuarter (wPair eps)) qZero) := by
    exact ⟨fun h => OrderKit.qSub_zero_of_eq h, fun h => OrderKit.qEq_of_sub_zero h⟩
  have h3 : (qEq (qSub qQuarter (wPair eps)) qZero ↔
      qEq (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf)) qZero) := by
    exact ⟨fun h => qEq_trans (qEq_symm (hd1_pair_defect eps)) h,
      fun h => qEq_trans (hd1_pair_defect eps) h⟩
  have h4 : (qEq (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf)) qZero ↔
      qEq (qSub (qMul qFour eps) qHalf) qZero) := hd1_qSq_eq_zero_iff _
  have h5 : (qEq (qSub (qMul qFour eps) qHalf) qZero ↔ qEq (qMul qFour eps) qHalf) := by
    exact hd1_sub_zero_iff _ _
  have h6 : (qEq (qMul qFour eps) qHalf ↔ qEq eps QB2.deltaNu) := hd1_four_eps_iff eps
  exact Iff.trans h1 (Iff.trans h2 (Iff.trans h3 (Iff.trans h4 (Iff.trans h5 h6))))

theorem hd1_cone_swap1 (eps : RatV3) : qEq (coneSolidFrac (qSub qQuarter eps)) (coneCos eps) := by
  show qEq (qMul qFour (qSub qQuarter eps)) (qSub qOne (qMul qFour eps))
  have e1 : qEq (qMul qFour (qSub qQuarter eps)) (qSub (qMul qFour qQuarter) (qMul qFour eps)) := by
    exact hd1_qMul_sub qFour qQuarter eps
  have e2 : qEq (qSub (qMul qFour qQuarter) (qMul qFour eps)) (qSub qOne (qMul qFour eps)) := by
    exact qEq_congr_sub hd1_qFour_qQuarter (qEq_refl _)
  exact qEq_trans e1 e2

theorem hd1_cone_swap2 (eps : RatV3) : qEq (coneCos (qSub qQuarter eps)) (coneSolidFrac eps) := by
  show qEq (qSub qOne (qMul qFour (qSub qQuarter eps))) (qMul qFour eps)
  have e1 : qEq (qMul qFour (qSub qQuarter eps)) (qSub (qMul qFour qQuarter) (qMul qFour eps)) := by
    exact hd1_qMul_sub qFour qQuarter eps
  have e2 : qEq (qSub (qMul qFour qQuarter) (qMul qFour eps)) (qSub qOne (qMul qFour eps)) := by
    exact qEq_congr_sub hd1_qFour_qQuarter (qEq_refl _)
  have e3 : qEq (qSub qOne (qSub qOne (qMul qFour eps))) (qMul qFour eps) := by
    exact RingKit.qRing_eq (fun _ => eps)
      (RingKit.RExpr.sub (RingKit.RExpr.const 1)
        (RingKit.RExpr.sub (RingKit.RExpr.const 1)
          (RingKit.RExpr.mul (RingKit.RExpr.const 4) (RingKit.RExpr.var 0))))
      (RingKit.RExpr.mul (RingKit.RExpr.const 4) (RingKit.RExpr.var 0)) rfl
  exact qEq_trans (qEq_congr_sub (qEq_refl qOne) (qEq_trans e1 e2)) e3

theorem hd1_pair_symm (eps : RatV3) : qEq (wPair (qSub qQuarter eps)) (wPair eps) := by
  show qEq (qMul (coneSolidFrac (qSub qQuarter eps)) (coneCos (qSub qQuarter eps)))
    (qMul (coneSolidFrac eps) (coneCos eps))
  have e1 : qEq (qMul (coneSolidFrac (qSub qQuarter eps)) (coneCos (qSub qQuarter eps)))
      (qMul (coneCos eps) (coneSolidFrac eps)) := by
    exact qEq_congr_mul (hd1_cone_swap1 eps) (hd1_cone_swap2 eps)
  have e2 : qEq (qMul (coneCos eps) (coneSolidFrac eps)) (qMul (coneSolidFrac eps) (coneCos eps)) := by
    exact qMul_comm (coneCos eps) (coneSolidFrac eps)
  exact qEq_trans e1 e2

theorem hd1_prod_window (a : RatV3) :
    (qLt qZero (qMul a (qSub qOne a)) ↔ (qLt qZero a ∧ qLt a qOne)) := by
  constructor
  · intro hP
    have hq1 : qLt qZero qOne := by decide
    rcases OrderKit.qTrichotomy a qZero with hlt | heq | hgt
    · exfalso
      have hb : qLt qZero (qSub qOne a) := by
        exact (OrderKit.qSub_pos_iff a qOne).mpr (qLt_trans a qZero qOne hlt hq1)
      have hneg : qLt (qMul a (qSub qOne a)) qZero := by
        exact OrderKit.qMul_neg_of_neg_pos hlt hb
      exact OrderKit.qLt_asymm hP hneg
    · exfalso
      have hprod0 : qEq (qMul a (qSub qOne a)) qZero := by
        have e1 : qEq (qMul a (qSub qOne a)) (qMul qZero (qSub qOne a)) := by
          exact qEq_congr_mul heq (qEq_refl _)
        exact qEq_trans e1 (hd1_qZero_mul _)
      exact OrderKit.qLt_irrefl qZero ((qLt_congr (qEq_refl qZero) hprod0).mp hP)
    · have hz : qLt qZero a := hgt
      rcases OrderKit.qTrichotomy a qOne with hlt1 | heq1 | hgt1
      · exact ⟨hz, hlt1⟩
      · exfalso
        have hprod0 : qEq (qMul a (qSub qOne a)) qZero := by
          have e1 : qEq a qOne := heq1
          have e2 : qEq (qSub qOne a) qZero := by
            have : qEq (qSub qOne a) (qSub qOne qOne) := qEq_congr_sub (qEq_refl qOne) e1
            exact qEq_trans this (qSub_self qOne)
          have e3 : qEq (qMul a (qSub qOne a)) (qMul qOne qZero) := qEq_congr_mul e1 e2
          exact qEq_trans e3 (qMul_one qZero)
        exact OrderKit.qLt_irrefl qZero ((qLt_congr (qEq_refl qZero) hprod0).mp hP)
      · exfalso
        have hb : qLt (qSub qOne a) qZero := by
          exact (hd1_qSub_lt_zero_iff qOne a).mpr hgt1
        have hneg : qLt (qMul a (qSub qOne a)) qZero := by
          exact OrderKit.qMul_neg_of_pos_neg hgt hb
        exact OrderKit.qLt_asymm hP hneg
  · rintro ⟨ha, hb⟩
    have hsub : qLt qZero (qSub qOne a) := by
      exact (OrderKit.qSub_pos_iff a qOne).mpr hb
    exact OrderKit.qMul_pos ha hsub

theorem hd1_pair_window (eps : RatV3) :
    (qLt qZero (wPair eps) ↔ (qLt qZero eps ∧ qLt eps qQuarter)) := by
  have hw : qEq (wPair eps) (qMul (qMul qFour eps) (qSub qOne (qMul qFour eps))) := by rfl
  have hA : (qLt qZero (wPair eps) ↔ qLt qZero (qMul (qMul qFour eps) (qSub qOne (qMul qFour eps)))) := by
    exact OrderKit.qLt_qZero_congr hw
  have hB : (qLt qZero (qMul (qMul qFour eps) (qSub qOne (qMul qFour eps))) ↔
      (qLt qZero (qMul qFour eps) ∧ qLt (qMul qFour eps) qOne)) := by
    exact hd1_prod_window (qMul qFour eps)
  have hC : (qLt qZero (qMul qFour eps) ↔ qLt qZero eps) := hd1_qZero_mul_iff eps
  have hD : (qLt (qMul qFour eps) qOne ↔ qLt eps qQuarter) := hd1_four_lt_iff eps
  have hAnd : ((qLt qZero (qMul qFour eps) ∧ qLt (qMul qFour eps) qOne) ↔
      (qLt qZero eps ∧ qLt eps qQuarter)) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hC.mp h1, hD.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hC.mpr h1, hD.mpr h2⟩
  exact Iff.trans hA (Iff.trans hB hAnd)

theorem hd1_val_zero : qEq (wPair qZero) qZero := by decide
theorem hd1_val_quarter : qEq (wPair qQuarter) qZero := by decide
theorem hd1_val_deltaNu : qEq (wPair QB2.deltaNu) qQuarter := by decide

theorem hd1_T3 : T_HD_1_3_pair_weight_stmt := by
  constructor
  · intro eps
    exact ⟨hd1_cone_partition eps, hd1_pair_defect eps, hd1_pair_bound eps,
      hd1_pair_max_iff eps, hd1_pair_symm eps, hd1_pair_window eps⟩
  · exact ⟨hd1_val_zero, hd1_val_quarter, hd1_val_deltaNu⟩

/-! ### T.HD.1.4 helpers - the C3 Cartan characteristic polynomial -/

theorem hd1_charpoly_scalar (r : RatV3) :
    qEq (qSub (qMul (qAdd r qHalf) (qAdd r qHalf)) (qMul QB0.qThreeHalves (qNeg qHalf)))
      (LP2.cycloPoly3 r) := by
  have sq : qEq (qMul (qAdd r qHalf) (qAdd r qHalf)) (qAdd (qAdd (qMul r r) r) qQuarter) := by
    have e1 : qEq (qMul (qAdd r qHalf) (qAdd r qHalf))
        (qAdd (qAdd (qMul r r) (qAdd (qMul r qHalf) (qMul qHalf r))) (qMul qHalf qHalf)) := by
      exact RingKit.qRing_eq (fun i => if i = 0 then r else qHalf)
        (RingKit.RExpr.mul (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
          (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)))
        (RingKit.RExpr.add (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
           (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 1))
             (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 0))))
         (RingKit.RExpr.mul (RingKit.RExpr.var 1) (RingKit.RExpr.var 1))) rfl
    have cross : qEq (qAdd (qMul r qHalf) (qMul qHalf r)) r := by
      have hc : qEq (qMul qHalf r) (qMul r qHalf) := qMul_comm qHalf r
      have e : qEq (qAdd (qMul r qHalf) (qMul qHalf r)) (qAdd (qMul r qHalf) (qMul r qHalf)) := by
        exact qEq_congr_add (qEq_refl _) hc
      have e2 : qEq (qAdd (qMul r qHalf) (qMul r qHalf)) (qMul r (qAdd qHalf qHalf)) := by
        exact qEq_symm (qMul_distrib r qHalf qHalf)
      have e3 : qEq (qMul r (qAdd qHalf qHalf)) (qMul r qOne) := by
        exact qEq_congr_mul (qEq_refl r) hd1_qAdd_qHalf
      have e4 : qEq (qMul r qOne) r := qMul_one r
      exact qEq_trans e (qEq_trans e2 (qEq_trans e3 e4))
    exact qEq_trans e1 (qEq_congr_add (qEq_congr_add (qEq_refl _) cross) hd1_qHalf_qHalf)
  have neg : qEq (qMul QB0.qThreeHalves (qNeg qHalf)) (qNeg QB2.qThreeQuarters) := by
    have e1 : qEq (qMul QB0.qThreeHalves (qNeg qHalf)) (qNeg (qMul QB0.qThreeHalves qHalf)) := by
      exact hd1_qMul_neg_right QB0.qThreeHalves qHalf
    have e2 : qEq (qMul QB0.qThreeHalves qHalf) QB2.qThreeQuarters := by decide
    exact qEq_trans e1 (qEq_congr_neg e2)
  have eL : qEq (qSub (qMul (qAdd r qHalf) (qAdd r qHalf)) (qMul QB0.qThreeHalves (qNeg qHalf)))
      (qSub (qAdd (qAdd (qMul r r) r) qQuarter) (qNeg QB2.qThreeQuarters)) := by
    exact qEq_congr_sub sq neg
  have eSub : qEq (qSub (qAdd (qAdd (qMul r r) r) qQuarter) (qNeg QB2.qThreeQuarters))
      (qAdd (qAdd (qAdd (qMul r r) r) qQuarter) QB2.qThreeQuarters) := by
    have e1 : qEq (qSub (qAdd (qAdd (qMul r r) r) qQuarter) (qNeg QB2.qThreeQuarters))
        (qAdd (qAdd (qAdd (qMul r r) r) qQuarter) (qNeg (qNeg QB2.qThreeQuarters))) := qEq_refl _
    have e2 : qEq (qAdd (qAdd (qAdd (qMul r r) r) qQuarter) (qNeg (qNeg QB2.qThreeQuarters)))
        (qAdd (qAdd (qAdd (qMul r r) r) qQuarter) QB2.qThreeQuarters) := by
      exact qEq_congr_add (qEq_refl _) (qNeg_neg QB2.qThreeQuarters)
    exact qEq_trans e1 e2
  have eAssoc : qEq (qAdd (qAdd (qAdd (qMul r r) r) qQuarter) QB2.qThreeQuarters)
      (qAdd (qAdd (qMul r r) r) (qAdd qQuarter QB2.qThreeQuarters)) := by
    exact qAdd_assoc (qAdd (qMul r r) r) qQuarter QB2.qThreeQuarters
  have eSum : qEq (qAdd qQuarter QB2.qThreeQuarters) qOne := by decide
  have eLast : qEq (qAdd (qAdd (qMul r r) r) (qAdd qQuarter QB2.qThreeQuarters))
      (qAdd (qAdd (qMul r r) r) qOne) := by
    exact qEq_congr_add (qEq_refl _) eSum
  have eCyc : qEq (LP2.cycloPoly3 r) (qAdd (qAdd (qMul r r) r) qOne) := by
    show qEq (qAdd (qMul r r) (qAdd r qOne)) (qAdd (qAdd (qMul r r) r) qOne)
    exact RingKit.qRing_eq (fun _ => r)
      (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.const 1)))
      (RingKit.RExpr.add (RingKit.RExpr.add (RingKit.RExpr.mul (RingKit.RExpr.var 0) (RingKit.RExpr.var 0))
        (RingKit.RExpr.var 0)) (RingKit.RExpr.const 1)) rfl
  exact qEq_trans eL (qEq_trans eSub (qEq_trans eAssoc (qEq_trans eLast (qEq_symm eCyc))))

theorem hd1_Aeq (r : RatV3) : qEq (qSub r (qNeg qHalf)) (qAdd r qHalf) := by
  simp only [qSub, qNeg]
  exact RingKit.qRing_eq (fun i => if i = 0 then r else qHalf)
    (RingKit.RExpr.add (RingKit.RExpr.var 0)
      (RingKit.RExpr.neg (RingKit.RExpr.neg (RingKit.RExpr.var 1))))
    (RingKit.RExpr.add (RingKit.RExpr.var 0) (RingKit.RExpr.var 1)) rfl

theorem hd1_Bprod : qEq (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf))
    (qMul QB0.qThreeHalves (qNeg qHalf)) := by decide

theorem hd1_det_scalar (r : RatV3) :
    qEq (qSub (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf)))
       (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf)))
      (qSub (qMul (qAdd r qHalf) (qAdd r qHalf)) (qMul QB0.qThreeHalves (qNeg qHalf))) := by
  have hA1 : qEq (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf)))
      (qMul (qAdd r qHalf) (qAdd r qHalf)) := by
    exact qEq_congr_mul (hd1_Aeq r) (hd1_Aeq r)
  exact qEq_congr_sub hA1 hd1_Bprod

theorem hd1_M00 (r : RatV3) :
    gEq ((mSub (mScale (gOfRat r) I2) cartanC3Mat) (0 : Fin 2) (0 : Fin 2))
      (gOfRat (qSub r (qNeg qHalf))) := by
  show gEq (gSub (gMul (gOfRat r) (I2 (0 : Fin 2) (0 : Fin 2)))
      (cartanC3Mat (0 : Fin 2) (0 : Fin 2))) (gOfRat (qSub r (qNeg qHalf)))
  have hI : I2 (0 : Fin 2) (0 : Fin 2) = gOne := rfl
  have hC : cartanC3Mat (0 : Fin 2) (0 : Fin 2) = gOfRat (qNeg qHalf) := rfl
  rw [hI, hC]
  exact bt3_gEq_trans
    (hd1_gSub_congr (bt3_gMul_one_r (gOfRat r)) (bt3_gEq_refl _))
    (hd1_gSub_gOfRat r (qNeg qHalf))

theorem hd1_M11 (r : RatV3) :
    gEq ((mSub (mScale (gOfRat r) I2) cartanC3Mat) (1 : Fin 2) (1 : Fin 2))
      (gOfRat (qSub r (qNeg qHalf))) := by
  show gEq (gSub (gMul (gOfRat r) (I2 (1 : Fin 2) (1 : Fin 2)))
      (cartanC3Mat (1 : Fin 2) (1 : Fin 2))) (gOfRat (qSub r (qNeg qHalf)))
  have hI : I2 (1 : Fin 2) (1 : Fin 2) = gOne := rfl
  have hC : cartanC3Mat (1 : Fin 2) (1 : Fin 2) = gOfRat (qNeg qHalf) := rfl
  rw [hI, hC]
  exact bt3_gEq_trans
    (hd1_gSub_congr (bt3_gMul_one_r (gOfRat r)) (bt3_gEq_refl _))
    (hd1_gSub_gOfRat r (qNeg qHalf))

theorem hd1_M01 (r : RatV3) :
    gEq ((mSub (mScale (gOfRat r) I2) cartanC3Mat) (0 : Fin 2) (1 : Fin 2))
      (gOfRat (qSub qZero (qNeg QB0.qThreeHalves))) := by
  show gEq (gSub (gMul (gOfRat r) (I2 (0 : Fin 2) (1 : Fin 2)))
      (cartanC3Mat (0 : Fin 2) (1 : Fin 2))) (gOfRat (qSub qZero (qNeg QB0.qThreeHalves)))
  have hI : I2 (0 : Fin 2) (1 : Fin 2) = gZero := rfl
  have hC : cartanC3Mat (0 : Fin 2) (1 : Fin 2) = gOfRat (qNeg QB0.qThreeHalves) := rfl
  rw [hI, hC]
  exact bt3_gEq_trans
    (hd1_gSub_congr (bt3_gMul_zero_r (gOfRat r)) (bt3_gEq_refl _))
    (hd1_gSub_gOfRat qZero (qNeg QB0.qThreeHalves))

theorem hd1_M10 (r : RatV3) :
    gEq ((mSub (mScale (gOfRat r) I2) cartanC3Mat) (1 : Fin 2) (0 : Fin 2))
      (gOfRat (qSub qZero qHalf)) := by
  show gEq (gSub (gMul (gOfRat r) (I2 (1 : Fin 2) (0 : Fin 2)))
      (cartanC3Mat (1 : Fin 2) (0 : Fin 2))) (gOfRat (qSub qZero qHalf))
  have hI : I2 (1 : Fin 2) (0 : Fin 2) = gZero := rfl
  have hC : cartanC3Mat (1 : Fin 2) (0 : Fin 2) = gHalf := rfl
  rw [hI, hC]
  exact bt3_gEq_trans
    (hd1_gSub_congr (bt3_gMul_zero_r (gOfRat r)) (bt3_gEq_refl _))
    (hd1_gSub_gOfRat qZero qHalf)

theorem hd1_charpoly_det (r : RatV3) :
    gEq (BO2.det2 (mSub (mScale (gOfRat r) I2) cartanC3Mat))
      (gOfRat (LP2.cycloPoly3 r)) := by
  have hD : gEq (BO2.det2 (mSub (mScale (gOfRat r) I2) cartanC3Mat))
      (gSub (gMul (gOfRat (qSub r (qNeg qHalf))) (gOfRat (qSub r (qNeg qHalf))))
        (gMul (gOfRat (qSub qZero (qNeg QB0.qThreeHalves))) (gOfRat (qSub qZero qHalf)))) :=
    hd1_gSub_congr (bt3_gMul_congr (hd1_M00 r) (hd1_M11 r))
      (bt3_gMul_congr (hd1_M01 r) (hd1_M10 r))
  have hStep1 : gEq
      (gSub (gMul (gOfRat (qSub r (qNeg qHalf))) (gOfRat (qSub r (qNeg qHalf))))
        (gMul (gOfRat (qSub qZero (qNeg QB0.qThreeHalves))) (gOfRat (qSub qZero qHalf))))
      (gSub (gOfRat (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf))))
        (gMul (gOfRat (qSub qZero (qNeg QB0.qThreeHalves))) (gOfRat (qSub qZero qHalf)))) :=
    hd1_gSub_congr
      (QB2.qb2_gMul_gOfRat (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf)))
      (bt3_gEq_refl _)
  have hStep2 : gEq
      (gSub (gOfRat (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf))))
        (gMul (gOfRat (qSub qZero (qNeg QB0.qThreeHalves))) (gOfRat (qSub qZero qHalf))))
      (gSub (gOfRat (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf))))
        (gOfRat (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf)))) :=
    hd1_gSub_congr (bt3_gEq_refl _)
      (QB2.qb2_gMul_gOfRat (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf))
  have hS : gEq
      (gSub (gOfRat (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf))))
        (gOfRat (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf))))
      (gOfRat (qSub (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf)))
        (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf)))) :=
    hd1_gSub_gOfRat _ _
  have hDet : gEq
      (gOfRat (qSub (qMul (qSub r (qNeg qHalf)) (qSub r (qNeg qHalf)))
        (qMul (qSub qZero (qNeg QB0.qThreeHalves)) (qSub qZero qHalf))))
      (gOfRat (qSub (qMul (qAdd r qHalf) (qAdd r qHalf)) (qMul QB0.qThreeHalves (qNeg qHalf)))) :=
    QB2.qb2_gOfRat_congr (hd1_det_scalar r)
  have hCyc : gEq
      (gOfRat (qSub (qMul (qAdd r qHalf) (qAdd r qHalf)) (qMul QB0.qThreeHalves (qNeg qHalf))))
      (gOfRat (LP2.cycloPoly3 r)) := by
    exact QB2.qb2_gOfRat_congr (hd1_charpoly_scalar r)
  exact bt3_gEq_trans hD
    (bt3_gEq_trans hStep1
      (bt3_gEq_trans hStep2
        (bt3_gEq_trans hS (bt3_gEq_trans hDet hCyc))))

/-! ### T.HD.1.4 - C3 colour-octet split and the Cartan polynomial -/
set_option maxHeartbeats 8000000 in
theorem hd1_T4 : T_HD_1_4_octet_c3_split_stmt := by
  unfold T_HD_1_4_octet_c3_split_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro r
    exact hd1_charpoly_det r
  · decide

/-! ### T.HD.1.5 - the coupled twelve-boson gauge Gram operator -/
/-- Helpers for T.HD.1.5: the index conditionals inside gauge12Act are resolved
by case analysis on their Decidable instances; the colour slots annihilate because
the shifted colour vacuum vanishes; the twelve-slot sums strip to their four-slot
heads; and the electroweak four-by-four block is the locked BO.0 one. -/
theorem hd1_dite_pos {p : Prop} {α : Sort u} {inst : Decidable p} (hp : p)
  {t : p → α} {e : ¬p → α} : (if h : p then t h else e h) = t hp := by
  cases inst with
  | isTrue h => rfl
  | isFalse h => exact (h hp).elim

theorem hd1_dite_neg {p : Prop} {α : Sort u} {inst : Decidable p} (hnp : ¬p)
  {t : p → α} {e : ¬p → α} : (if h : p then t h else e h) = e hnp := by
  cases inst with
  | isTrue hp => exact (hnp hp).elim
  | isFalse h => rfl

theorem hd1_dite_gEq2 {p : Prop} {inst : Decidable p} {z : GaussianRat}
  {t : p → GaussianRat} {e : ¬p → GaussianRat}
  (ht : ∀ hp : p, gEq (t hp) z) (he : ∀ hnp : ¬p, gEq (e hnp) z) :
  gEq (if h : p then t h else e h) z := by
  cases inst with
  | isTrue hp => exact ht hp
  | isFalse h => exact he h

theorem hd1_g12act_lt4 (g g' : RatV3) (a : Fin 12) (h : a.val < 4) (i : Fin 5) :
  gauge12Act g g' a i =
    (if hi : i.val < 2 then BO0.ewAct g g' ⟨a.val, h⟩ ⟨i.val, hi⟩ else gZero) := by
  unfold gauge12Act
  exact hd1_dite_pos h

theorem hd1_colvec_shift_gEq (j : Fin 3) : gEq (ewColVac ⟨j.val + 2, by omega⟩) gZero := by
  have hne : ¬((⟨j.val + 2, by omega⟩ : Fin 5).val = 1) := by
    show ¬(j.val + 2 = 1)
    omega
  unfold ewColVac
  exact hd1_dite_gEq2 (ht := fun hp => absurd hp hne) (he := fun _ => bt3_gEq_refl gZero)

theorem hd1_mat3vec_gzero (U : BO0.Mat3) (Z : BO0.ColVec) (c : Fin 3)
  (hZ : ∀ j : Fin 3, gEq (Z j) gZero) : gEq (BO0.mat3Vec U Z c) gZero := by
  unfold BO0.mat3Vec BO0.gsumF3 BO0.gsumL
  have e0 : gEq (gMul (U c ⟨0, by decide⟩) (Z ⟨0, by decide⟩)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hZ ⟨0, by decide⟩))
      (bt3_gMul_zero_r _)
  have e1 : gEq (gMul (U c ⟨1, by decide⟩) (Z ⟨1, by decide⟩)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hZ ⟨1, by decide⟩))
      (bt3_gMul_zero_r _)
  have e2 : gEq (gMul (U c ⟨2, by decide⟩) (Z ⟨2, by decide⟩)) gZero :=
    bt3_gEq_trans (bt3_gMul_congr (bt3_gEq_refl _) (hZ ⟨2, by decide⟩))
      (bt3_gMul_zero_r _)
  have s2 : gEq (gAdd (gMul (U c ⟨2, by decide⟩) (Z ⟨2, by decide⟩)) gZero) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr e2 (bt3_gEq_refl gZero)) (bt3_gAdd_zero_l gZero)
  have s1 : gEq (gAdd (gMul (U c ⟨1, by decide⟩) (Z ⟨1, by decide⟩))
      (gAdd (gMul (U c ⟨2, by decide⟩) (Z ⟨2, by decide⟩)) gZero)) gZero :=
    bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) s2)
      (bt3_gEq_trans (bt3_gAdd_zero_r _) e1)
  exact bt3_gEq_trans (bt3_gAdd_congr (bt3_gEq_refl _) s1)
    (bt3_gEq_trans (bt3_gAdd_zero_r _) e0)

theorem hd1_g12act_ge4_gEq (g g' : RatV3) (a : Fin 12) (i : Fin 5) (h : 4 ≤ a.val) :
  gEq (gauge12Act g g' a i) gZero := by
  unfold gauge12Act
  exact hd1_dite_gEq2
    (ht := fun hp => absurd hp (by omega))
    (he := fun _ => hd1_dite_gEq2
      (ht := fun hp2 => hd1_mat3vec_gzero _ _ _ (fun j => hd1_colvec_shift_gEq j))
      (he := fun _ => bt3_gEq_refl gZero))

theorem hd1_qNeg_zero (z : RatV3) (h : qEq z qZero) : qEq (qNeg z) qZero := by
  simp only [qEq, qNeg, qZero] at h ⊢
  omega

theorem hd1_re_gmul_zeroL (ga gb : GaussianRat) (hz : gEq ga gZero) :
  qEq ((gMul (gConj ga) gb).1) qZero := by
  have c1 : qEq ((gConj ga).1) qZero := hz.1
  have c2 : qEq ((gConj ga).2) qZero := hd1_qNeg_zero _ hz.2
  exact qEq_trans (qEq_congr_sub
      (qEq_trans (qEq_congr_mul c1 (qEq_refl _)) (BO0.bo0_qZero_mul_left _))
      (qEq_trans (qEq_congr_mul c2 (qEq_refl _)) (BO0.bo0_qZero_mul_left _)))
    (by decide : qEq (qSub qZero qZero) qZero)

theorem hd1_re_gmul_zeroR (ga gb : GaussianRat) (hz : gEq gb gZero) :
  qEq ((gMul (gConj ga) gb).1) qZero := by
  exact qEq_trans (qEq_congr_sub
      (qEq_trans (qEq_congr_mul (qEq_refl _) hz.1) (qMul_zero _))
      (qEq_trans (qEq_congr_mul (qEq_refl _) hz.2) (qMul_zero _)))
    (by decide : qEq (qSub qZero qZero) qZero)


theorem hd1_tail5_zero (T0 T1 : RatV3) :
  qEq (qAdd T0 (qAdd T1 (qAdd qZero (qAdd qZero (qAdd qZero qZero)))))
      (qAdd T0 (qAdd T1 qZero)) :=
  qEq_congr_add (qEq_refl T0)
    (qEq_congr_add (qEq_refl T1)
      (qEq_trans (qZero_add _)
        (qEq_trans (qEq_congr_add (qEq_refl qZero) (qZero_add _)) (qZero_add _))))

theorem hd1_gram_embed_gen (muSq g g' : RatV3) (a b : Fin 12)
  (ha : a.val < 4) (hb : b.val < 4) :
  qEq (gauge12Gram muSq g g' a b)
      (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) := by
  unfold gauge12Gram inner5 BO0.gsumL
  simp only [hd1_g12act_lt4 g g' a ha, hd1_g12act_lt4 g g' b hb]
  refine qEq_congr_mul (qEq_refl muSq) ?_
  exact hd1_tail5_zero _ _

theorem hd1_gram_embed (muSq g g' : RatV3) (a b : Fin 4) :
  qEq (gauge12Gram muSq g g' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
      (BO0.ewGram muSq g g' a b) :=
  hd1_gram_embed_gen muSq g g' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    (by show a.val < 4; omega) (by show b.val < 4; omega)

theorem hd1_zsum12 (t : Fin 12 → RatV3) (h : ∀ b : Fin 12, qEq (t b) qZero) :
  qEq (qAdd (t ⟨0, by decide⟩) (qAdd (t ⟨1, by decide⟩) (qAdd (t ⟨2, by decide⟩) (qAdd (t ⟨3, by decide⟩) (qAdd (t ⟨4, by decide⟩) (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)))))))))))) qZero := by
  have s11 : qEq (qAdd (t ⟨11, by decide⟩) qZero) qZero :=
    qEq_trans (qAdd_zero _) (h ⟨11, by decide⟩)
  have s10 : qEq (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s11) (qEq_trans (qAdd_zero _) (h ⟨10, by decide⟩))
  have s9 : qEq (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s10) (qEq_trans (qAdd_zero _) (h ⟨9, by decide⟩))
  have s8 : qEq (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s9) (qEq_trans (qAdd_zero _) (h ⟨8, by decide⟩))
  have s7 : qEq (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s8) (qEq_trans (qAdd_zero _) (h ⟨7, by decide⟩))
  have s6 : qEq (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s7) (qEq_trans (qAdd_zero _) (h ⟨6, by decide⟩))
  have s5 : qEq (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s6) (qEq_trans (qAdd_zero _) (h ⟨5, by decide⟩))
  have s4 : qEq (qAdd (t ⟨4, by decide⟩) (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s5) (qEq_trans (qAdd_zero _) (h ⟨4, by decide⟩))
  have s3 : qEq (qAdd (t ⟨3, by decide⟩) (qAdd (t ⟨4, by decide⟩) (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero))))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s4) (qEq_trans (qAdd_zero _) (h ⟨3, by decide⟩))
  have s2 : qEq (qAdd (t ⟨2, by decide⟩) (qAdd (t ⟨3, by decide⟩) (qAdd (t ⟨4, by decide⟩) (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero)))))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s3) (qEq_trans (qAdd_zero _) (h ⟨2, by decide⟩))
  have s1 : qEq (qAdd (t ⟨1, by decide⟩) (qAdd (t ⟨2, by decide⟩) (qAdd (t ⟨3, by decide⟩) (qAdd (t ⟨4, by decide⟩) (qAdd (t ⟨5, by decide⟩) (qAdd (t ⟨6, by decide⟩) (qAdd (t ⟨7, by decide⟩) (qAdd (t ⟨8, by decide⟩) (qAdd (t ⟨9, by decide⟩) (qAdd (t ⟨10, by decide⟩) (qAdd (t ⟨11, by decide⟩) qZero))))))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s2) (qEq_trans (qAdd_zero _) (h ⟨1, by decide⟩))
  exact qEq_trans (qEq_congr_add (qEq_refl _) s1) (qEq_trans (qAdd_zero _) (h ⟨0, by decide⟩))

theorem hd1_matVec12_tail (M : Fin 12 → Fin 12 → RatV3) (v : Fin 12 → RatV3)
  (a : Fin 12) (hz : ∀ b : Fin 12, 4 ≤ b.val → qEq (qMul (M a b) (v b)) qZero) :
  qEq (matVec12 M v a)
    (qAdd (qMul (M a 0) (v 0))
      (qAdd (qMul (M a 1) (v 1))
        (qAdd (qMul (M a 2) (v 2))
          (qAdd (qMul (M a 3) (v 3)) qZero)))) := by
  let f := fun b : Fin 12 => qMul (M a b) (v b)
  have s11 : qEq (qAdd (f ⟨11, by decide⟩) qZero) qZero :=
    qEq_trans (qAdd_zero _) (hz ⟨11, by decide⟩ (by decide))
  have s10 : qEq (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero)) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s11)
      (qEq_trans (qAdd_zero _) (hz ⟨10, by decide⟩ (by decide)))
  have s9 : qEq (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s10)
      (qEq_trans (qAdd_zero _) (hz ⟨9, by decide⟩ (by decide)))
  have s8 : qEq (qAdd (f ⟨8, by decide⟩) (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero)))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s9)
      (qEq_trans (qAdd_zero _) (hz ⟨8, by decide⟩ (by decide)))
  have s7 : qEq (qAdd (f ⟨7, by decide⟩) (qAdd (f ⟨8, by decide⟩) (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s8)
      (qEq_trans (qAdd_zero _) (hz ⟨7, by decide⟩ (by decide)))
  have s6 : qEq (qAdd (f ⟨6, by decide⟩) (qAdd (f ⟨7, by decide⟩) (qAdd (f ⟨8, by decide⟩) (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero)))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s7)
      (qEq_trans (qAdd_zero _) (hz ⟨6, by decide⟩ (by decide)))
  have s5 : qEq (qAdd (f ⟨5, by decide⟩) (qAdd (f ⟨6, by decide⟩) (qAdd (f ⟨7, by decide⟩) (qAdd (f ⟨8, by decide⟩) (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s6)
      (qEq_trans (qAdd_zero _) (hz ⟨5, by decide⟩ (by decide)))
  have s4 : qEq (qAdd (f ⟨4, by decide⟩) (qAdd (f ⟨5, by decide⟩) (qAdd (f ⟨6, by decide⟩) (qAdd (f ⟨7, by decide⟩) (qAdd (f ⟨8, by decide⟩) (qAdd (f ⟨9, by decide⟩) (qAdd (f ⟨10, by decide⟩) (qAdd (f ⟨11, by decide⟩) qZero)))))))) qZero :=
    qEq_trans (qEq_congr_add (qEq_refl _) s5)
      (qEq_trans (qAdd_zero _) (hz ⟨4, by decide⟩ (by decide)))
  exact qEq_congr_add (qEq_refl _) (qEq_congr_add (qEq_refl _)
    (qEq_congr_add (qEq_refl _) (qEq_congr_add (qEq_refl _) s4)))

theorem hd1_clause2 (muSq g g' : RatV3) (a b : Fin 12)
  (h : 4 ≤ a.val ∨ 4 ≤ b.val) : qEq (gauge12Gram muSq g g' a b) qZero := by
  rcases h with ha | hb
  · unfold gauge12Gram
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) ?_) (qMul_zero muSq)
    let f := fun i : Fin 5 =>
      (gMul (gConj (gauge12Act g g' a i)) (gauge12Act g g' b i)).1
    have r : ∀ i : Fin 5, qEq (f i) qZero := fun i =>
      hd1_re_gmul_zeroL (gauge12Act g g' a i) (gauge12Act g g' b i)
        (hd1_g12act_ge4_gEq g g' a i ha)
    have s4 : qEq (qAdd (f ⟨4, by decide⟩) qZero) qZero :=
      qEq_trans (qAdd_zero _) (r ⟨4, by decide⟩)
    have s3 : qEq (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero)) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s4) (qEq_trans (qAdd_zero _) (r ⟨3, by decide⟩))
    have s2 : qEq (qAdd (f ⟨2, by decide⟩) (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero))) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s3) (qEq_trans (qAdd_zero _) (r ⟨2, by decide⟩))
    have s1 : qEq (qAdd (f ⟨1, by decide⟩) (qAdd (f ⟨2, by decide⟩) (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero)))) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s2) (qEq_trans (qAdd_zero _) (r ⟨1, by decide⟩))
    exact qEq_trans (qEq_congr_add (qEq_refl _) s1) (qEq_trans (qAdd_zero _) (r ⟨0, by decide⟩))
  · unfold gauge12Gram
    refine qEq_trans (qEq_congr_mul (qEq_refl muSq) ?_) (qMul_zero muSq)
    let f := fun i : Fin 5 =>
      (gMul (gConj (gauge12Act g g' a i)) (gauge12Act g g' b i)).1
    have r : ∀ i : Fin 5, qEq (f i) qZero := fun i =>
      hd1_re_gmul_zeroR (gauge12Act g g' a i) (gauge12Act g g' b i)
        (hd1_g12act_ge4_gEq g g' b i hb)
    have s4 : qEq (qAdd (f ⟨4, by decide⟩) qZero) qZero :=
      qEq_trans (qAdd_zero _) (r ⟨4, by decide⟩)
    have s3 : qEq (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero)) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s4) (qEq_trans (qAdd_zero _) (r ⟨3, by decide⟩))
    have s2 : qEq (qAdd (f ⟨2, by decide⟩) (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero))) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s3) (qEq_trans (qAdd_zero _) (r ⟨2, by decide⟩))
    have s1 : qEq (qAdd (f ⟨1, by decide⟩) (qAdd (f ⟨2, by decide⟩) (qAdd (f ⟨3, by decide⟩) (qAdd (f ⟨4, by decide⟩) qZero)))) qZero :=
      qEq_trans (qEq_congr_add (qEq_refl _) s2) (qEq_trans (qAdd_zero _) (r ⟨1, by decide⟩))
    exact qEq_trans (qEq_congr_add (qEq_refl _) s1) (qEq_trans (qAdd_zero _) (r ⟨0, by decide⟩))


theorem hd1_clause3 (muSq g g' : RatV3) (a : Fin 12) :
  qEq (matVec12 (gauge12Gram muSq g g') (photon12 g g') a) qZero ∧
  qEq (matVec12 (gauge12Gram muSq g g') (zBoson12 g g') a)
    (qMul (BO0.mZSq muSq g g') (zBoson12 g g' a)) := by
  have hdisj : a.val < 4 ∨ 4 ≤ a.val := by omega
  rcases hdisj with hlt | hge
  · constructor
    · refine qEq_trans (hd1_matVec12_tail (gauge12Gram muSq g g') (photon12 g g') a ?hzP) ?headP
      · intro b hb
        have hnp : ¬(b.val < 4) := by omega
        have hrw : photon12 g g' b = qZero := by
          unfold photon12
          exact hd1_dite_neg hnp
        rw [hrw]
        exact qMul_zero _
      · have e0 : qEq (qMul (gauge12Gram muSq g g' a 0) (photon12 g g' 0))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨0, by omega⟩)
            (BO0.photonVec g g' ⟨0, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨0, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e1 : qEq (qMul (gauge12Gram muSq g g' a 1) (photon12 g g' 1))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨1, by omega⟩)
            (BO0.photonVec g g' ⟨1, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨1, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e2 : qEq (qMul (gauge12Gram muSq g g' a 2) (photon12 g g' 2))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨2, by omega⟩)
            (BO0.photonVec g g' ⟨2, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨2, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e3 : qEq (qMul (gauge12Gram muSq g g' a 3) (photon12 g g' 3))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨3, by omega⟩)
            (BO0.photonVec g g' ⟨3, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨3, by decide⟩ hlt (by decide))
            (qEq_refl _)
        exact qEq_trans
          (qEq_congr_add e0 (qEq_congr_add e1
            (qEq_congr_add e2 (qEq_congr_add e3 (qEq_refl qZero)))))
          (BO0.bo0_photon_zero muSq g g' ⟨a.val, by omega⟩)
    · have hrw : zBoson12 g g' a = BO0.zBosonVec g g' ⟨a.val, by omega⟩ := by
        unfold zBoson12
        exact hd1_dite_pos hlt
      rw [hrw]
      refine qEq_trans (hd1_matVec12_tail (gauge12Gram muSq g g') (zBoson12 g g') a ?hzZ) ?headZ
      · intro b hb
        have hnp : ¬(b.val < 4) := by omega
        have hrw2 : zBoson12 g g' b = qZero := by
          unfold zBoson12
          exact hd1_dite_neg hnp
        rw [hrw2]
        exact qMul_zero _
      · have e0 : qEq (qMul (gauge12Gram muSq g g' a 0) (zBoson12 g g' 0))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨0, by omega⟩)
            (BO0.zBosonVec g g' ⟨0, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨0, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e1 : qEq (qMul (gauge12Gram muSq g g' a 1) (zBoson12 g g' 1))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨1, by omega⟩)
            (BO0.zBosonVec g g' ⟨1, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨1, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e2 : qEq (qMul (gauge12Gram muSq g g' a 2) (zBoson12 g g' 2))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨2, by omega⟩)
            (BO0.zBosonVec g g' ⟨2, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨2, by decide⟩ hlt (by decide))
            (qEq_refl _)
        have e3 : qEq (qMul (gauge12Gram muSq g g' a 3) (zBoson12 g g' 3))
          (qMul (BO0.ewGram muSq g g' ⟨a.val, by omega⟩ ⟨3, by omega⟩)
            (BO0.zBosonVec g g' ⟨3, by omega⟩)) :=
          qEq_congr_mul (hd1_gram_embed_gen muSq g g' a ⟨3, by decide⟩ hlt (by decide))
            (qEq_refl _)
        exact qEq_trans
          (qEq_congr_add e0 (qEq_congr_add e1
            (qEq_congr_add e2 (qEq_congr_add e3 (qEq_refl qZero)))))
          (BO0.bo0_zvec muSq g g' ⟨a.val, by omega⟩)
  · constructor
    · exact hd1_zsum12 (fun b => qMul (gauge12Gram muSq g g' a b) (photon12 g g' b))
        (fun b => qEq_trans
          (qEq_congr_mul (hd1_clause2 muSq g g' a b (Or.inl hge)) (qEq_refl _))
          (BO0.bo0_qZero_mul_left _))
    · have hrw : zBoson12 g g' a = qZero := by
        unfold zBoson12
        exact hd1_dite_neg (by omega)
      rw [hrw]
      exact qEq_trans
        (hd1_zsum12 (fun b => qMul (gauge12Gram muSq g g' a b) (zBoson12 g g' b))
          (fun b => qEq_trans
            (qEq_congr_mul (hd1_clause2 muSq g g' a b (Or.inl hge)) (qEq_refl _))
            (BO0.bo0_qZero_mul_left _)))
        (qEq_symm (qMul_zero _))

theorem hd1_gluon_term_zero (muSq g g' : RatV3) (a : Fin 12) (k : Fin 8) (b : Fin 12) :
  qEq (qMul (gauge12Gram muSq g g' a b) (gluon12 k b)) qZero :=
  match Nat.decEq b.val (k.val + 4) with
  | isTrue hbe => by
    have hrw : gluon12 k b = qOne := by
      unfold gluon12
      exact hd1_dite_pos hbe
    rw [hrw]
    exact qEq_trans (qMul_one _)
      (hd1_clause2 muSq g g' a b (Or.inr (by omega : 4 ≤ b.val)))
  | isFalse hbe => by
    have hrw : gluon12 k b = qZero := by
      unfold gluon12
      exact hd1_dite_neg hbe
    rw [hrw]
    exact qMul_zero _

theorem hd1_clause4 (muSq g g' : RatV3) (k : Fin 8) (a : Fin 12) :
  qEq (matVec12 (gauge12Gram muSq g g') (gluon12 k) a) qZero :=
  hd1_zsum12 (fun b => qMul (gauge12Gram muSq g g' a b) (gluon12 k b))
    (fun b => hd1_gluon_term_zero muSq g g' a k b)

set_option maxHeartbeats 8000000 in
theorem hd1_T5 : T_HD_1_4_gauge12_gram_stmt := by
  unfold T_HD_1_4_gauge12_gram_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro muSq g gp a b
    exact hd1_gram_embed muSq g gp a b
  · intro muSq g gp a b h
    exact hd1_clause2 muSq g gp a b h
  · intro muSq g gp a
    exact hd1_clause3 muSq g gp a
  · intro muSq g gp k a
    exact hd1_clause4 muSq g gp k a
  · decide
end HD1
end Qubiticks
