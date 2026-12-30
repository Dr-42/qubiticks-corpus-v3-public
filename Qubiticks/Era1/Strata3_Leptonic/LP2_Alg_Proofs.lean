import Qubiticks.Era1.Strata3_Leptonic.LP2_Koide_Spec
import Qubiticks.Core.RingKit
import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB1_Cut_Proofs

set_option maxHeartbeats 4000000

namespace Qubiticks
namespace LP2
open Qubiticks.RingKit
open Qubiticks.QB0
open Qubiticks.QB1


@[reducible] def rV (i : Nat) : RExpr := RExpr.var i
@[reducible] def rC (k : Int) : RExpr := RExpr.const k
@[reducible] def rA (a b : RExpr) : RExpr := RExpr.add a b
@[reducible] def rS (a b : RExpr) : RExpr := RExpr.sub a b
@[reducible] def rM (a b : RExpr) : RExpr := RExpr.mul a b
@[reducible] def rN (a : RExpr) : RExpr := RExpr.neg a

theorem lp2_qLtB_false {a b : RatV3} (h : ¬ qLt a b) : QB0.qLtB a b = false := by
  cases hb : QB0.qLtB a b with
  | false => rfl
  | true => exact absurd ((qLtB_iff a b).mp hb) h

theorem lp2_qAbs_sq (r : RatV3) : qEq (qMul (qAbs r) (qAbs r)) (qMul r r) := by
  unfold qAbs
  by_cases h : qLt r qZero
  · have hb : QB0.qLtB r qZero = true := (qLtB_iff r qZero).mpr h
    rw [ite_eq_left hb]
    exact qRing_eq (fun _ => r) (rM (rN (rV 0)) (rN (rV 0))) (rM (rV 0) (rV 0)) rfl
  · have hb : QB0.qLtB r qZero = false := lp2_qLtB_false h
    have hnot : ¬ (QB0.qLtB r qZero = true) := by rw [hb]; decide
    rw [ite_eq_right hnot]

theorem lp2_qLe_self_qAbs (r : RatV3) : qLe r (qAbs r) := by
  unfold qAbs
  by_cases h : qLt r qZero
  · have hb : QB0.qLtB r qZero = true := (qLtB_iff r qZero).mpr h
    rw [ite_eq_left hb]
    have hle : qLe r qZero := qLe_of_qLt r qZero h
    have hnn : qLe qZero (qNeg r) := by
      have h1 : qLe (qNeg qZero) (qNeg r) := bt2n_qLe_neg r qZero hle
      have h2 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
      exact (qLe_congr h2 (qEq_refl (qNeg r))).mp h1
    exact qLe_trans r qZero (qNeg r) hle hnn
  · have hb : QB0.qLtB r qZero = false := lp2_qLtB_false h
    have hnot : ¬ (QB0.qLtB r qZero = true) := by rw [hb]; decide
    rw [ite_eq_right hnot]
    exact qLe_refl r

theorem lp2_qLe_neg_self_qAbs (r : RatV3) : qLe (qNeg r) (qAbs r) := by
  unfold qAbs
  by_cases h : qLt r qZero
  · have hb : QB0.qLtB r qZero = true := (qLtB_iff r qZero).mpr h
    rw [ite_eq_left hb]
    exact qLe_refl (qNeg r)
  · have hb : QB0.qLtB r qZero = false := lp2_qLtB_false h
    have hnot : ¬ (QB0.qLtB r qZero = true) := by rw [hb]; decide
    rw [ite_eq_right hnot]
    have hle : qLe qZero r := bt2_qLe_of_not_lt h
    have h1 : qLe (qNeg r) (qNeg qZero) := bt2n_qLe_neg qZero r hle
    have h2 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
    have h3 : qLe (qNeg r) qZero := (qLe_congr (qEq_refl (qNeg r)) h2).mp h1
    exact qLe_trans (qNeg r) qZero r h3 hle

theorem lp2_qLe_neg_qAbs (r : RatV3) : qLe (qNeg (qAbs r)) r := by
  have h := lp2_qLe_neg_self_qAbs r
  have h1 : qLe (qNeg (qAbs r)) (qNeg (qNeg r)) := bt2n_qLe_neg (qNeg r) (qAbs r) h
  exact (qLe_congr (qEq_refl (qNeg (qAbs r))) (qNeg_neg r)).mp h1

theorem lp2_qLe_mul_qAbs (x y : RatV3) :
    qLe (qMul x y) (qMul (qAbs x) (qAbs y)) := by
  unfold qAbs
  by_cases hx : qLt x qZero
  · have hxb : QB0.qLtB x qZero = true := (qLtB_iff x qZero).mpr hx
    rw [ite_eq_left hxb]
    by_cases hy : qLt y qZero
    · have hyb : QB0.qLtB y qZero = true := (qLtB_iff y qZero).mpr hy
      rw [ite_eq_left hyb]
      have hsame : qEq (qMul x y) (qMul (qNeg x) (qNeg y)) :=
        qRing_eq (fun i => if i = 0 then x else y)
          (rM (rV 0) (rV 1)) (rM (rN (rV 0)) (rN (rV 1))) (by decide)
      exact (qLe_congr (qEq_refl (qMul x y)) hsame).mp (qLe_refl (qMul x y))
    · have hyb : QB0.qLtB y qZero = false := lp2_qLtB_false hy
      have hynot : ¬ (QB0.qLtB y qZero = true) := by rw [hyb]; decide
      rw [ite_eq_right hynot]
      have hyle : qLe qZero y := bt2_qLe_of_not_lt hy
      have hxge : qLe qZero (qNeg x) := by
        have h1 : qLe (qNeg qZero) (qNeg x) := bt2n_qLe_neg x qZero (qLe_of_qLt x qZero hx)
        have h3 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
        exact (qLe_congr h3 (qEq_refl (qNeg x))).mp h1
      have hprod : qLe qZero (qMul (qNeg x) y) := qMul_nonneg (qNeg x) y hxge hyle
      have hmul : qEq (qMul (qNeg x) y) (qNeg (qMul x y)) :=
        qRing_eq (fun i => if i = 0 then x else y)
          (rM (rN (rV 0)) (rV 1)) (rN (rM (rV 0) (rV 1))) (by decide)
      have hneg : qLe qZero (qNeg (qMul x y)) :=
        (qLe_congr (qEq_refl qZero) hmul).mp hprod
      have hzero : qLe (qMul x y) qZero := by
        have h1 : qLe (qNeg (qNeg (qMul x y))) (qNeg qZero) :=
          bt2n_qLe_neg qZero (qNeg (qMul x y)) hneg
        have h2 : qEq (qNeg (qNeg (qMul x y))) (qMul x y) := qNeg_neg (qMul x y)
        have h3 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
        exact (qLe_congr h2 h3).mp h1
      exact qLe_trans (qMul x y) qZero (qMul (qNeg x) y) hzero hprod
  · have hxb : QB0.qLtB x qZero = false := lp2_qLtB_false hx
    have hxnot : ¬ (QB0.qLtB x qZero = true) := by rw [hxb]; decide
    rw [ite_eq_right hxnot]
    by_cases hy : qLt y qZero
    · have hyb : QB0.qLtB y qZero = true := (qLtB_iff y qZero).mpr hy
      rw [ite_eq_left hyb]
      have hxle : qLe qZero x := bt2_qLe_of_not_lt hx
      have hyge : qLe qZero (qNeg y) := by
        have h1 : qLe (qNeg qZero) (qNeg y) := bt2n_qLe_neg y qZero (qLe_of_qLt y qZero hy)
        have h3 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
        exact (qLe_congr h3 (qEq_refl (qNeg y))).mp h1
      have hprod : qLe qZero (qMul x (qNeg y)) := qMul_nonneg x (qNeg y) hxle hyge
      have hmul : qEq (qMul x (qNeg y)) (qNeg (qMul x y)) :=
        qRing_eq (fun i => if i = 0 then x else y)
          (rM (rV 0) (rN (rV 1))) (rN (rM (rV 0) (rV 1))) (by decide)
      have hneg : qLe qZero (qNeg (qMul x y)) :=
        (qLe_congr (qEq_refl qZero) hmul).mp hprod
      have hzero : qLe (qMul x y) qZero := by
        have h1 : qLe (qNeg (qNeg (qMul x y))) (qNeg qZero) :=
          bt2n_qLe_neg qZero (qNeg (qMul x y)) hneg
        have h2 : qEq (qNeg (qNeg (qMul x y))) (qMul x y) := qNeg_neg (qMul x y)
        have h3 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
        exact (qLe_congr h2 h3).mp h1
      exact qLe_trans (qMul x y) qZero (qMul x (qNeg y)) hzero hprod
    · have hyb : QB0.qLtB y qZero = false := lp2_qLtB_false hy
      have hynot : ¬ (QB0.qLtB y qZero = true) := by rw [hyb]; decide
      rw [ite_eq_right hynot]
      exact qLe_refl _



abbrev R2 := RExpr × RExpr
def r2Add (x y : R2) : R2 := (rA x.1 y.1, rA x.2 y.2)
def r2Neg (x : R2) : R2 := (rN x.1, rN x.2)
def r2Sub (x y : R2) : R2 := r2Add x (r2Neg y)
def r2Mul (x y : R2) : R2 :=
  (rS (rM x.1 y.1) (rM x.2 y.2), rA (rM x.1 y.2) (rM x.2 y.1))
def r2Conj (x : R2) : R2 := (x.1, rN x.2)
def r2OfRat (x : RExpr) : R2 := (x, rC 0)
def r2Cube (x : R2) : R2 := r2Mul x (r2Mul x x)

def rGOne : R2 := (rC 1, rC 0)
def rGZero : R2 := (rC 0, rC 0)
def rAvar : R2 := r2OfRat (rV 0)
def rZvar : R2 := (rV 1, rV 2)
def rXvar : R2 := (rV 3, rV 4)
def rNormZ : RExpr := rA (rM (rV 1) (rV 1)) (rM (rV 2) (rV 2))
def permC3N (j : Nat) : Nat := if j = 0 then 1 else if j = 1 then 2 else 0
def rPermEntry (i j : Nat) : R2 := if permC3N j = i then rGOne else rGZero
def rCircEntry (i j : Nat) : R2 :=
  r2Add (r2Mul rAvar (if i = j then rGOne else rGZero))
    (r2Add (r2Mul rZvar (rPermEntry i j))
      (r2Mul (r2Conj rZvar) (r2Conj (rPermEntry j i))))
def rCharEntry (i j : Nat) : R2 :=
  r2Sub (r2Mul rXvar (if i = j then rGOne else rGZero)) (rCircEntry i j)
def rDet3 (E : Nat → Nat → R2) : R2 :=
  r2Add (r2Mul (E 0 0) (r2Sub (r2Mul (E 1 1) (E 2 2)) (r2Mul (E 1 2) (E 2 1))))
    (r2Add (r2Neg (r2Mul (E 0 1) (r2Sub (r2Mul (E 1 0) (E 2 2)) (r2Mul (E 1 2) (E 2 0)))))
      (r2Mul (E 0 2) (r2Sub (r2Mul (E 1 0) (E 2 1)) (r2Mul (E 1 1) (E 2 0)))))

def lp2env5 (a : RatV3) (z x : GaussianRat) : Nat → RatV3 :=
  fun k => if k = 0 then a else if k = 1 then z.1 else if k = 2 then z.2
    else if k = 3 then x.1 else x.2

theorem lp2_circChar (a : RatV3) (z x : GaussianRat) :
    gEq (circCharPoly a z x)
      (gSub (gSub (gCube (gSub x (gOfRat a)))
          (gMul (gOfRat (qMul qThree (BO0.gNormSq z))) (gSub x (gOfRat a))))
        (gOfRat (qMul qTwo (gCube z).1))) := by
  unfold circCharPoly circH gCube
  refine ⟨?_, ?_⟩
  · exact qRing_eq (lp2env5 a z x) (rDet3 rCharEntry).1
      (r2Sub (r2Sub (r2Cube (r2Sub rXvar rAvar))
        (r2Mul (r2OfRat (rM (rC 3) rNormZ)) (r2Sub rXvar rAvar)))
        (r2OfRat (rM (rC 2) (r2Cube rZvar).1))).1 rfl
  · exact qRing_eq (lp2env5 a z x) (rDet3 rCharEntry).2
      (r2Sub (r2Sub (r2Cube (r2Sub rXvar rAvar))
        (r2Mul (r2OfRat (rM (rC 3) rNormZ)) (r2Sub rXvar rAvar)))
        (r2OfRat (rM (rC 2) (r2Cube rZvar).1))).2 rfl



def circVal (a : RatV3) (z : GaussianRat) (i j : Fin 3) : GaussianRat :=
  if i = j then gOfRat a else if BO0.perm3 (4 : Fin 6) j = i then z else gConj z

def rCircVal (i j : Nat) : R2 :=
  if i = j then rAvar else if permC3N j = i then rZvar else r2Conj rZvar

def lp2env2 (a : RatV3) (z : GaussianRat) : Nat → RatV3 :=
  fun k => if k = 0 then a else if k = 1 then z.1 else z.2

theorem lp2_circ_entry (a : RatV3) (z : GaussianRat) (i j : Fin 3) :
    gEq (circH a z i j) (circVal a z i j) := by
  refine Fin.cases ?_ (fun i1 => ?_) i
  · refine Fin.cases ?_ (fun j1 => ?_) j
    · refine ⟨?_, ?_⟩
      · exact qRing_eq (lp2env2 a z) (rCircEntry 0 0).1 (rCircVal 0 0).1 rfl
      · exact qRing_eq (lp2env2 a z) (rCircEntry 0 0).2 (rCircVal 0 0).2 rfl
    · refine Fin.cases ?_ (fun j2 => ?_) j1
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCircEntry 0 1).1 (rCircVal 0 1).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCircEntry 0 1).2 (rCircVal 0 1).2 rfl
      · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
        refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCircEntry 0 2).1 (rCircVal 0 2).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCircEntry 0 2).2 (rCircVal 0 2).2 rfl
  · refine Fin.cases ?_ (fun i2 => ?_) i1
    · refine Fin.cases ?_ (fun j1 => ?_) j
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCircEntry 1 0).1 (rCircVal 1 0).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCircEntry 1 0).2 (rCircVal 1 0).2 rfl
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCircEntry 1 1).1 (rCircVal 1 1).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCircEntry 1 1).2 (rCircVal 1 1).2 rfl
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCircEntry 1 2).1 (rCircVal 1 2).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCircEntry 1 2).2 (rCircVal 1 2).2 rfl
    · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
      refine Fin.cases ?_ (fun j1 => ?_) j
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCircEntry 2 0).1 (rCircVal 2 0).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCircEntry 2 0).2 (rCircVal 2 0).2 rfl
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCircEntry 2 1).1 (rCircVal 2 1).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCircEntry 2 1).2 (rCircVal 2 1).2 rfl
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCircEntry 2 2).1 (rCircVal 2 2).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCircEntry 2 2).2 (rCircVal 2 2).2 rfl


theorem lp2_gOfRat_conj (a : RatV3) : gEq (gOfRat a) (gConj (gOfRat a)) :=
  ⟨qEq_refl a, qEq_symm bt2n_qNeg_qZero⟩

theorem lp2_gConj_conj (z : GaussianRat) : gEq z (gConj (gConj z)) :=
  ⟨qEq_refl z.1, qEq_symm (qNeg_neg z.2)⟩

theorem lp2_gConj_gConj (z : GaussianRat) : gEq (gConj (gConj z)) z :=
  bt3_gEq_symm (lp2_gConj_conj z)

theorem lp2_circVal_herm_one (a : RatV3) (z : GaussianRat) (i j : Fin 3)
    (h : gEq (circVal a z i j) (gConj (circVal a z j i))) :
    gEq (circVal a z i j) (gConj (circVal a z j i)) := h


def rSum3 (f : Nat → R2) : R2 := r2Add (f 0) (r2Add (f 1) (r2Add (f 2) rGZero))
def rCommEntry (i j : Nat) : R2 :=
  r2Sub (rSum3 (fun k => r2Mul (rCircEntry i k) (rPermEntry k j)))
    (rSum3 (fun k => r2Mul (rPermEntry i k) (rCircEntry k j)))

theorem lp2_circVal_herm (a : RatV3) (z : GaussianRat) (i j : Fin 3) :
    gEq (circVal a z i j) (gConj (circVal a z j i)) := by
  refine Fin.cases ?_ (fun i1 => ?_) i
  · refine Fin.cases ?_ (fun j1 => ?_) j
    · unfold circVal
      exact lp2_gOfRat_conj a
    · refine Fin.cases ?_ (fun j2 => ?_) j1
      · unfold circVal
        exact bt3_gEq_refl (gConj z)
      · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
        unfold circVal
        exact lp2_gConj_conj z
  · refine Fin.cases ?_ (fun i2 => ?_) i1
    · refine Fin.cases ?_ (fun j1 => ?_) j
      · unfold circVal
        exact lp2_gConj_conj z
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · unfold circVal
          exact lp2_gOfRat_conj a
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          unfold circVal
          exact bt3_gEq_refl (gConj z)
    · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
      refine Fin.cases ?_ (fun j1 => ?_) j
      · unfold circVal
        exact bt3_gEq_refl (gConj z)
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · unfold circVal
          exact lp2_gConj_conj z
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          unfold circVal
          exact lp2_gOfRat_conj a

theorem lp2_circH_comm (a : RatV3) (z : GaussianRat) :
    mEq (BO0.comm3 (circH a z) permC3) (mZero 3) := by
  intro i j
  refine Fin.cases ?_ (fun i1 => ?_) i
  · refine Fin.cases ?_ (fun j1 => ?_) j
    · refine ⟨?_, ?_⟩
      · exact qRing_eq (lp2env2 a z) (rCommEntry 0 0).1 (rGZero).1 rfl
      · exact qRing_eq (lp2env2 a z) (rCommEntry 0 0).2 (rGZero).2 rfl
    · refine Fin.cases ?_ (fun j2 => ?_) j1
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCommEntry 0 1).1 (rGZero).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCommEntry 0 1).2 (rGZero).2 rfl
      · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
        refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCommEntry 0 2).1 (rGZero).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCommEntry 0 2).2 (rGZero).2 rfl
  · refine Fin.cases ?_ (fun i2 => ?_) i1
    · refine Fin.cases ?_ (fun j1 => ?_) j
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCommEntry 1 0).1 (rGZero).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCommEntry 1 0).2 (rGZero).2 rfl
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCommEntry 1 1).1 (rGZero).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCommEntry 1 1).2 (rGZero).2 rfl
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCommEntry 1 2).1 (rGZero).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCommEntry 1 2).2 (rGZero).2 rfl
    · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
      refine Fin.cases ?_ (fun j1 => ?_) j
      · refine ⟨?_, ?_⟩
        · exact qRing_eq (lp2env2 a z) (rCommEntry 2 0).1 (rGZero).1 rfl
        · exact qRing_eq (lp2env2 a z) (rCommEntry 2 0).2 (rGZero).2 rfl
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCommEntry 2 1).1 (rGZero).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCommEntry 2 1).2 (rGZero).2 rfl
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          refine ⟨?_, ?_⟩
          · exact qRing_eq (lp2env2 a z) (rCommEntry 2 2).1 (rGZero).1 rfl
          · exact qRing_eq (lp2env2 a z) (rCommEntry 2 2).2 (rGZero).2 rfl


theorem lp2_qEq_sub_zero_iff (a b : RatV3) : qEq (qSub a b) qZero ↔ qEq a b := by
  constructor
  · intro h
    have h1 : qEq (qAdd (qSub a b) b) (qAdd qZero b) := qEq_congr_add h (qEq_refl b)
    have h2 : qEq (qAdd (qSub a b) b) a :=
      qRing_eq (fun k => if k = 0 then a else b)
        (rA (rS (rV 0) (rV 1)) (rV 1)) (rV 0) (by decide)
    have h3 : qEq (qAdd qZero b) b := qZero_add b
    exact qEq_trans (qEq_symm h2) (qEq_trans h1 h3)
  · intro h
    have h1 : qEq (qSub a b) (qSub b b) := qEq_congr_sub h (qEq_refl b)
    have h2 : qEq (qSub b b) qZero :=
      qRing_eq (fun _ => b) (rS (rV 0) (rV 0)) (rC 0) (by decide)
    exact qEq_trans h1 h2

theorem lp2_gEq_of_gSub_zero {a b : GaussianRat} (h : gEq (gSub a b) gZero) :
    gEq a b :=
  ⟨(lp2_qEq_sub_zero_iff a.1 b.1).mp h.1, (lp2_qEq_sub_zero_iff a.2 b.2).mp h.2⟩

theorem lp2_qEq_zero_of_two_mul {a : RatV3} (h : qEq (qMul qTwo a) qZero) :
    qEq a qZero := by
  simp only [qEq, qMul, qZero, qTwo, Int.natCast_one, Int.mul_one,
    Int.zero_mul] at h ⊢
  omega

theorem lp2_qEq_zero_of_self_neg {a : RatV3} (h : qEq a (qNeg a)) : qEq a qZero := by
  have h1 : qEq (qAdd a a) (qAdd a (qNeg a)) := qEq_congr_add_right a h
  have h2 : qEq (qAdd a a) qZero := qEq_trans h1 (qAdd_neg a)
  have h3 : qEq (qAdd a a) (qMul qTwo a) := qb1_add_self a
  exact lp2_qEq_zero_of_two_mul (qEq_trans (qEq_symm h3) h2)

theorem lp2_gEq_gOfRat_of_selfConj {w : GaussianRat}
    (h : gEq w (gConj w)) : gEq w (gOfRat w.1) :=
  ⟨qEq_refl w.1, lp2_qEq_zero_of_self_neg h.2⟩

theorem lp2_mMul_perm_right_entry (H : BO0.Mat3) (i j : Fin 3) :
    gEq ((mMul H permC3) i j) (H i (BO0.perm3 (4 : Fin 6) j)) := by
  refine Fin.cases ?_ (fun j1 => ?_) j
  · exact gRing_eq (fun k => if k = 0 then H i 0 else if k = 1 then H i 1 else H i 2) (rA (rM (rV 0) (rC 0)) (rA (rM (rV 1) (rC 1)) (rA (rM (rV 2) (rC 0)) (rC 0)))) (rV 1) rfl
  · refine Fin.cases ?_ (fun j2 => ?_) j1
    · exact gRing_eq (fun k => if k = 0 then H i 0 else if k = 1 then H i 1 else H i 2) (rA (rM (rV 0) (rC 0)) (rA (rM (rV 1) (rC 0)) (rA (rM (rV 2) (rC 1)) (rC 0)))) (rV 2) rfl
    · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
      exact gRing_eq (fun k => if k = 0 then H i 0 else if k = 1 then H i 1 else H i 2) (rA (rM (rV 0) (rC 1)) (rA (rM (rV 1) (rC 0)) (rA (rM (rV 2) (rC 0)) (rC 0)))) (rV 0) rfl

theorem lp2_mMul_perm_left_entry (H : BO0.Mat3) (i j : Fin 3) :
    gEq ((mMul permC3 H) i j) (H (BO0.perm3 (4 : Fin 6) (BO0.perm3 (4 : Fin 6) i)) j) := by
  refine Fin.cases ?_ (fun i1 => ?_) i
  · exact gRing_eq (fun k => if k = 0 then H 0 j else if k = 1 then H 1 j else H 2 j) (rA (rM (rC 0) (rV 0)) (rA (rM (rC 0) (rV 1)) (rA (rM (rC 1) (rV 2)) (rC 0)))) (rV 2) rfl
  · refine Fin.cases ?_ (fun i2 => ?_) i1
    · exact gRing_eq (fun k => if k = 0 then H 0 j else if k = 1 then H 1 j else H 2 j) (rA (rM (rC 1) (rV 0)) (rA (rM (rC 0) (rV 1)) (rA (rM (rC 0) (rV 2)) (rC 0)))) (rV 0) rfl
    · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
      exact gRing_eq (fun k => if k = 0 then H 0 j else if k = 1 then H 1 j else H 2 j) (rA (rM (rC 0) (rV 0)) (rA (rM (rC 1) (rV 1)) (rA (rM (rC 0) (rV 2)) (rC 0)))) (rV 1) rfl

theorem lp2_comm_entry (H : BO0.Mat3)
    (hComm : mEq (BO0.comm3 H permC3) (mZero 3)) (i j : Fin 3) :
    gEq (H i (BO0.perm3 (4 : Fin 6) j))
      (H (BO0.perm3 (4 : Fin 6) (BO0.perm3 (4 : Fin 6) i)) j) := by
  have hsub : gEq (gSub ((mMul H permC3) i j) ((mMul permC3 H) i j)) gZero := hComm i j
  have hprod := lp2_gEq_of_gSub_zero hsub
  have hL := lp2_mMul_perm_right_entry H i j
  have hR := lp2_mMul_perm_left_entry H i j
  exact bt3_gEq_trans (bt3_gEq_symm hL) (bt3_gEq_trans hprod hR)

theorem lp2_to_circH (H : BO0.Mat3) (hHerm : BO0.IsHerm3 H)
    (hComm : mEq (BO0.comm3 H permC3) (mZero 3)) :
    mEq H (circH (H 0 0).1 (H 1 0)) := by
  have h00 : gEq (H 0 0) (gOfRat (H 0 0).1) :=
    lp2_gEq_gOfRat_of_selfConj (hHerm 0 0)
  have rel02 : gEq (H 0 0) (H 2 2) := lp2_comm_entry H hComm 0 2
  have rel10 : gEq (H 1 1) (H 0 0) := lp2_comm_entry H hComm 1 0
  have h11 : gEq (H 1 1) (gOfRat (H 0 0).1) := bt3_gEq_trans rel10 h00
  have h22 : gEq (H 2 2) (gOfRat (H 0 0).1) := bt3_gEq_trans (bt3_gEq_symm rel02) h00
  have rel12 : gEq (H 1 0) (H 0 2) := lp2_comm_entry H hComm 1 2
  have rel20 : gEq (H 2 1) (H 1 0) := lp2_comm_entry H hComm 2 0
  have h10 : gEq (H 1 0) (H 1 0) := bt3_gEq_refl (H 1 0)
  have h02 : gEq (H 0 2) (H 1 0) := bt3_gEq_symm rel12
  have h21 : gEq (H 2 1) (H 1 0) := rel20
  have rel00 : gEq (H 0 1) (H 2 0) := lp2_comm_entry H hComm 0 0
  have rel11 : gEq (H 1 2) (H 0 1) := lp2_comm_entry H hComm 1 1
  have h01 : gEq (H 0 1) (gConj (H 1 0)) := hHerm 0 1
  have h20 : gEq (H 2 0) (gConj (H 1 0)) := bt3_gEq_trans (bt3_gEq_symm rel00) h01
  have h12 : gEq (H 1 2) (gConj (H 1 0)) := bt3_gEq_trans rel11 h01
  intro i j
  refine bt3_gEq_trans ?_ (bt3_gEq_symm
    (lp2_circ_entry (H 0 0).1 (H 1 0) i j))
  refine Fin.cases ?_ (fun i1 => ?_) i
  · refine Fin.cases ?_ (fun j1 => ?_) j
    · unfold circVal
      exact h00
    · refine Fin.cases ?_ (fun j2 => ?_) j1
      · unfold circVal
        exact h01
      · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
        unfold circVal
        exact h02
  · refine Fin.cases ?_ (fun i2 => ?_) i1
    · refine Fin.cases ?_ (fun j1 => ?_) j
      · unfold circVal
        exact h10
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · unfold circVal
          exact h11
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          unfold circVal
          exact h12
    · refine Fin.cases ?_ (fun i3 => Fin.elim0 i3) i2
      refine Fin.cases ?_ (fun j1 => ?_) j
      · unfold circVal
        exact h20
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · unfold circVal
          exact h21
        · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
          unfold circVal
          exact h22


theorem lp2_circDisc_eq (z : GaussianRat) :
    qEq (circDisc z) (qMul (qOfInt 108) (qMul (gCube z).2 (gCube z).2)) := by
  unfold circDisc gCube
  refine qRing_eq (lp2env2 qZero z)
    (rS (rM (rC 108) (rM rNormZ (rM rNormZ (rM rNormZ (rC 1)))))
      (rM (rC 108) (rM (r2Cube rZvar).1 (r2Cube rZvar).1)))
    (rM (rC 108) (rM (r2Cube rZvar).2 (r2Cube rZvar).2)) rfl

theorem lp2_circDisc_nonneg (z : GaussianRat) : qLe qZero (circDisc z) := by
  have hEq := lp2_circDisc_eq z
  have hsq : qLe qZero (qMul (gCube z).2 (gCube z).2) := Qubiticks.QB2.qb2_qMul_self_nonneg _
  have h108 : qLe qZero (qOfInt 108) := qLe_of_qLt qZero (qOfInt 108) (by decide)
  have hprod : qLe qZero (qMul (qOfInt 108) (qMul (gCube z).2 (gCube z).2)) :=
    qMul_nonneg _ _ h108 hsq
  exact (qLe_congr (qEq_refl qZero) (qEq_symm hEq)).mp hprod

theorem lp2_cyclo_poly (r : RatV3) :
    qEq (qMul qFour (cycloPoly3 r))
      (qAdd (qMul (qAdd (qMul qTwo r) qOne) (qAdd (qMul qTwo r) qOne)) qThree) := by
  unfold cycloPoly3
  refine qRing_eq (fun _ => r)
    (rM (rC 4) (rA (rM (rV 0) (rV 0)) (rA (rV 0) (rC 1))))
    (rA (rM (rA (rM (rC 2) (rV 0)) (rC 1)) (rA (rM (rC 2) (rV 0)) (rC 1))) (rC 3))
    rfl

theorem lp2_qLt_of_four_mul {r : RatV3}
    (h : qLt qZero (qMul qFour r)) : qLt qZero r := by
  have h1 := qb1_qMul_lt_mul_right qZero (qMul qFour r) qQuarter h (by decide)
  have hEq1 : qEq (qMul qZero qQuarter) qZero :=
    qEq_trans (qMul_comm qZero qQuarter) (qMul_zero qQuarter)
  have hswap : qEq (qMul (qMul qFour r) qQuarter) (qMul (qMul r qFour) qQuarter) :=
    qEq_congr_mul (qMul_comm qFour r) (qEq_refl qQuarter)
  have hassoc : qEq (qMul (qMul r qFour) qQuarter) (qMul r (qMul qFour qQuarter)) :=
    qMul_assoc r qFour qQuarter
  have hq4q : qEq (qMul qFour qQuarter) qOne := by decide
  have hlast : qEq (qMul r (qMul qFour qQuarter)) r :=
    qEq_trans (qEq_congr_mul (qEq_refl r) hq4q) (qMul_one r)
  have hEq2 : qEq (qMul (qMul qFour r) qQuarter) r :=
    qEq_trans hswap (qEq_trans hassoc hlast)
  exact (qLt_congr hEq1 hEq2).mp h1

theorem lp2_cyclo_pos (r : RatV3) : qLt qZero (cycloPoly3 r) := by
  have h4 := lp2_cyclo_poly r
  let s : RatV3 := qAdd (qMul qTwo r) qOne
  have hsq : qLe qZero (qMul s s) := Qubiticks.QB2.qb2_qMul_self_nonneg s
  have h3pos : qLt qZero qThree := by decide
  have hbase : qLe (qAdd qThree qZero) (qAdd qThree (qMul s s)) :=
    bt2m_qLe_add_left (a := qZero) (b := qMul s s) (c := qThree) hsq
  have hmid : qLe qThree (qAdd (qMul s s) qThree) :=
    (qLe_congr (qEq_symm (qAdd_zero qThree)) (qAdd_comm qThree (qMul s s))).mp hbase
  have hpos_sum : qLt qZero (qAdd (qMul s s) qThree) :=
    qLt_of_qLt_of_qLe qZero qThree (qAdd (qMul s s) qThree) h3pos hmid
  have hpos4 : qLt qZero (qMul qFour (cycloPoly3 r)) :=
    (qLt_congr (qEq_refl qZero) (qEq_symm h4)).mp hpos_sum
  exact lp2_qLt_of_four_mul hpos4



def rS2Zero : R2 := (rC 0, rC 0)
def rS2One : R2 := r2OfRat (rC 1)
def rSqrt2 : R2 := (rC 0, rC 1)
def s2RMul (x y : R2) : R2 :=
  (rA (rM x.1 y.1) (rM (rC 2) (rM x.2 y.2)), rA (rM x.1 y.2) (rM x.2 y.1))
def rKoideRad (c : R2) : R2 := r2Add rS2One (s2RMul rSqrt2 c)
def rDefectC1 (c0 c1 c2 : R2) : R2 := r2Add c0 (r2Add c1 c2)
def rDefectC2 (c0 c1 c2 : R2) : R2 :=
  r2Sub (s2RMul (r2OfRat (rC 2))
      (r2Add (s2RMul c0 c0) (r2Add (s2RMul c1 c1) (s2RMul c2 c2))))
    (r2OfRat (rC 3))
def rKoideSumR (c0 c1 c2 : R2) : R2 :=
  r2Add (rKoideRad c0) (r2Add (rKoideRad c1) (rKoideRad c2))
def rKoideSumSq (c0 c1 c2 : R2) : R2 :=
  r2Add (s2RMul (rKoideRad c0) (rKoideRad c0))
    (r2Add (s2RMul (rKoideRad c1) (rKoideRad c1))
      (s2RMul (rKoideRad c2) (rKoideRad c2)))
def rC0 : R2 := (rV 0, rV 1)
def rC1 : R2 := (rV 2, rV 3)
def rC2 : R2 := (rV 4, rV 5)
def lp2env6 (c0 c1 c2 : RatSqrt2) : Nat → RatV3 :=
  fun k => if k = 0 then c0.1 else if k = 1 then c0.2
    else if k = 2 then c1.1 else if k = 3 then c1.2
    else if k = 4 then c2.1 else c2.2

theorem lp2_s2_zerosq :
    s2Eq (s2Mul sqrt2 sqrt2) (s2OfRat qTwo) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (fun _ => qZero) (s2RMul rSqrt2 rSqrt2).1 (r2OfRat (rC 2)).1 rfl
  · exact qRing_eq (fun _ => qZero) (s2RMul rSqrt2 rSqrt2).2 (r2OfRat (rC 2)).2 rfl

theorem lp2_s2_sumR (c0 c1 c2 : RatSqrt2) :
    s2Eq (koideSumR c0 c1 c2)
      (s2Add (s2OfRat qThree) (s2Mul sqrt2 (defectC1 c0 c1 c2))) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (lp2env6 c0 c1 c2) (rKoideSumR rC0 rC1 rC2).1
      (r2Add (r2OfRat (rC 3)) (s2RMul rSqrt2 (rDefectC1 rC0 rC1 rC2))).1 rfl
  · exact qRing_eq (lp2env6 c0 c1 c2) (rKoideSumR rC0 rC1 rC2).2
      (r2Add (r2OfRat (rC 3)) (s2RMul rSqrt2 (rDefectC1 rC0 rC1 rC2))).2 rfl

theorem lp2_s2_sumSq (c0 c1 c2 : RatSqrt2) :
    s2Eq (koideSumSq c0 c1 c2)
      (s2Add (s2Add (s2OfRat (qOfInt 6))
          (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))))
        (defectC2 c0 c1 c2)) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (lp2env6 c0 c1 c2) (rKoideSumSq rC0 rC1 rC2).1
      (r2Add (r2Add (r2OfRat (rC 6))
          (s2RMul (r2OfRat (rC 2)) (s2RMul rSqrt2 (rDefectC1 rC0 rC1 rC2))))
        (rDefectC2 rC0 rC1 rC2)).1 rfl
  · exact qRing_eq (lp2env6 c0 c1 c2) (rKoideSumSq rC0 rC1 rC2).2
      (r2Add (r2Add (r2OfRat (rC 6))
          (s2RMul (r2OfRat (rC 2)) (s2RMul rSqrt2 (rDefectC1 rC0 rC1 rC2))))
        (rDefectC2 rC0 rC1 rC2)).2 rfl



theorem lp2_s2Eq_refl (a : RatSqrt2) : s2Eq a a := ⟨qEq_refl _, qEq_refl _⟩
theorem lp2_s2Eq_symm {a b : RatSqrt2} (h : s2Eq a b) : s2Eq b a :=
  ⟨qEq_symm h.1, qEq_symm h.2⟩
theorem lp2_s2Eq_trans {a b c : RatSqrt2} (h1 : s2Eq a b) (h2 : s2Eq b c) : s2Eq a c :=
  ⟨qEq_trans h1.1 h2.1, qEq_trans h1.2 h2.2⟩
theorem lp2_s2Eq_add_congr {a a' b b' : RatSqrt2}
    (h1 : s2Eq a a') (h2 : s2Eq b b') : s2Eq (s2Add a b) (s2Add a' b') :=
  ⟨qEq_congr_add h1.1 h2.1, qEq_congr_add h1.2 h2.2⟩
theorem lp2_s2Eq_mul_congr {a a' b b' : RatSqrt2}
    (h1 : s2Eq a a') (h2 : s2Eq b b') : s2Eq (s2Mul a b) (s2Mul a' b') :=
  ⟨qEq_congr_add (qEq_congr_mul h1.1 h2.1)
      (qEq_congr_mul (qEq_refl qTwo) (qEq_congr_mul h1.2 h2.2)),
   qEq_congr_add (qEq_congr_mul h1.1 h2.2) (qEq_congr_mul h1.2 h2.1)⟩
theorem lp2_s2Add_zero_r (a : RatSqrt2) : s2Eq (s2Add a s2Zero) a :=
  ⟨qAdd_zero a.1, qAdd_zero a.2⟩
theorem lp2_s2Mul_zero_r (a : RatSqrt2) : s2Eq (s2Mul a s2Zero) s2Zero := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (fun k => if k = 0 then a.1 else a.2)
      (rA (rM (rV 0) (rC 0)) (rM (rC 2) (rM (rV 1) (rC 0)))) (rC 0) rfl
  · exact qRing_eq (fun k => if k = 0 then a.1 else a.2)
      (rA (rM (rV 0) (rC 0)) (rM (rV 1) (rC 0))) (rC 0) rfl
theorem lp2_s2Eq_sub_zero_iff (A B : RatSqrt2) :
    s2Eq (s2Sub A B) s2Zero ↔ s2Eq A B := by
  constructor
  · intro h
    exact ⟨(lp2_qEq_sub_zero_iff A.1 B.1).mp h.1,
      (lp2_qEq_sub_zero_iff A.2 B.2).mp h.2⟩
  · intro h
    exact ⟨(lp2_qEq_sub_zero_iff A.1 B.1).mpr h.1,
      (lp2_qEq_sub_zero_iff A.2 B.2).mpr h.2⟩


def rSumSqC : R2 := rKoideSumSq rC0 rC1 rC2
def rSumRC : R2 := rKoideSumR rC0 rC1 rC2
def rDefC1 : R2 := rDefectC1 rC0 rC1 rC2
def rDefC2 : R2 := rDefectC2 rC0 rC1 rC2
def rDiffL : R2 :=
  r2Sub (s2RMul (r2OfRat (rC 3)) rSumSqC)
    (s2RMul (r2OfRat (rC 2)) (s2RMul rSumRC rSumRC))
def rDiffR : R2 :=
  r2Sub (s2RMul (r2OfRat (rC 3)) rDefC2)
    (r2Add (s2RMul (r2OfRat (rC 6)) (s2RMul rSqrt2 rDefC1))
      (s2RMul (r2OfRat (rC 4)) (s2RMul rDefC1 rDefC1)))

theorem lp2_s2_diff (c0 c1 c2 : RatSqrt2) :
    s2Eq (s2Sub (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
            (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2))))
      (s2Sub (s2Mul (s2OfRat qThree) (defectC2 c0 c1 c2))
        (s2Add (s2Mul (s2OfRat (qOfInt 6)) (s2Mul sqrt2 (defectC1 c0 c1 c2)))
          (s2Mul (s2OfRat qFour) (s2Mul (defectC1 c0 c1 c2) (defectC1 c0 c1 c2))))) := by
  refine ⟨?_, ?_⟩
  · exact qRing_eq (lp2env6 c0 c1 c2) rDiffL.1 rDiffR.1 rfl
  · exact qRing_eq (lp2env6 c0 c1 c2) rDiffL.2 rDiffR.2 rfl

theorem lp2_s2_defect_iff (c0 c1 c2 : RatSqrt2) :
    (s2Eq (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
        (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2))) ↔
      s2Eq (s2Mul (s2OfRat qThree) (defectC2 c0 c1 c2))
        (s2Add (s2Mul (s2OfRat (qOfInt 6)) (s2Mul sqrt2 (defectC1 c0 c1 c2)))
          (s2Mul (s2OfRat qFour) (s2Mul (defectC1 c0 c1 c2) (defectC1 c0 c1 c2))))) := by
  have hdiff := lp2_s2_diff c0 c1 c2
  constructor
  · intro h
    have h0 : s2Eq (s2Sub
        (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
        (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2)))) s2Zero :=
      (lp2_s2Eq_sub_zero_iff _ _).mpr h
    have h1 : s2Eq (s2Sub (s2Mul (s2OfRat qThree) (defectC2 c0 c1 c2))
        (s2Add (s2Mul (s2OfRat (qOfInt 6)) (s2Mul sqrt2 (defectC1 c0 c1 c2)))
          (s2Mul (s2OfRat qFour) (s2Mul (defectC1 c0 c1 c2) (defectC1 c0 c1 c2))))) s2Zero :=
      lp2_s2Eq_trans (lp2_s2Eq_symm hdiff) h0
    exact (lp2_s2Eq_sub_zero_iff _ _).mp h1
  · intro h
    have h0 : s2Eq (s2Sub (s2Mul (s2OfRat qThree) (defectC2 c0 c1 c2))
        (s2Add (s2Mul (s2OfRat (qOfInt 6)) (s2Mul sqrt2 (defectC1 c0 c1 c2)))
          (s2Mul (s2OfRat qFour) (s2Mul (defectC1 c0 c1 c2) (defectC1 c0 c1 c2))))) s2Zero :=
      (lp2_s2Eq_sub_zero_iff _ _).mpr h
    have h1 : s2Eq (s2Sub
        (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
        (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2)))) s2Zero :=
      lp2_s2Eq_trans hdiff h0
    exact (lp2_s2Eq_sub_zero_iff _ _).mp h1


theorem lp2_s2_zero_defect (c0 c1 c2 : RatSqrt2)
    (hC1 : s2Eq (defectC1 c0 c1 c2) s2Zero)
    (hC2 : s2Eq (defectC2 c0 c1 c2) s2Zero) :
    s2Eq (koideSumR c0 c1 c2) (s2OfRat qThree) ∧
    s2Eq (koideSumSq c0 c1 c2) (s2OfRat (qOfInt 6)) ∧
    s2Eq (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
      (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2))) := by
  have hR0 : s2Eq (s2Mul sqrt2 (defectC1 c0 c1 c2)) s2Zero :=
    lp2_s2Eq_trans
      (lp2_s2Eq_mul_congr (lp2_s2Eq_refl sqrt2) hC1)
      (lp2_s2Mul_zero_r sqrt2)
  have hR3 : s2Eq (s2Add (s2OfRat qThree) (s2Mul sqrt2 (defectC1 c0 c1 c2)))
      (s2OfRat qThree) :=
    lp2_s2Eq_trans
      (lp2_s2Eq_add_congr (lp2_s2Eq_refl (s2OfRat qThree)) hR0)
      (lp2_s2Add_zero_r (s2OfRat qThree))
  have hR : s2Eq (koideSumR c0 c1 c2) (s2OfRat qThree) :=
    lp2_s2Eq_trans (lp2_s2_sumR c0 c1 c2) hR3
  have hX0 : s2Eq (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))) s2Zero :=
    lp2_s2Eq_trans
      (lp2_s2Eq_mul_congr (lp2_s2Eq_refl (s2OfRat qTwo)) hR0)
      (lp2_s2Mul_zero_r (s2OfRat qTwo))
  have hS6 : s2Eq
      (s2Add (s2Add (s2OfRat (qOfInt 6))
          (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))))
        (defectC2 c0 c1 c2))
      (s2OfRat (qOfInt 6)) := by
    have hA : s2Eq (s2Add (s2OfRat (qOfInt 6))
          (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))))
        (s2Add (s2OfRat (qOfInt 6)) s2Zero) :=
      lp2_s2Eq_add_congr (lp2_s2Eq_refl (s2OfRat (qOfInt 6))) hX0
    have hB : s2Eq (s2Add (s2OfRat (qOfInt 6)) s2Zero) (s2OfRat (qOfInt 6)) :=
      lp2_s2Add_zero_r (s2OfRat (qOfInt 6))
    have hC : s2Eq (s2Add (s2Add (s2OfRat (qOfInt 6))
          (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))))
        (defectC2 c0 c1 c2))
        (s2Add (s2Add (s2OfRat (qOfInt 6)) s2Zero) s2Zero) :=
      lp2_s2Eq_add_congr hA hC2
    have hD : s2Eq (s2Add (s2Add (s2OfRat (qOfInt 6)) s2Zero) s2Zero)
        (s2Add (s2OfRat (qOfInt 6)) s2Zero) :=
      lp2_s2Eq_add_congr hB (lp2_s2Eq_refl s2Zero)
    exact lp2_s2Eq_trans hC (lp2_s2Eq_trans hD hB)
  have hS : s2Eq (koideSumSq c0 c1 c2) (s2OfRat (qOfInt 6)) :=
    lp2_s2Eq_trans (lp2_s2_sumSq c0 c1 c2) hS6
  refine ⟨hR, hS, ?_⟩
  have hL : s2Eq (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
      (s2Mul (s2OfRat qThree) (s2OfRat (qOfInt 6))) :=
    lp2_s2Eq_mul_congr (lp2_s2Eq_refl (s2OfRat qThree)) hS
  have hG : s2Eq (s2Mul (s2OfRat qThree) (s2OfRat (qOfInt 6)))
      (s2Mul (s2OfRat qTwo) (s2Mul (s2OfRat qThree) (s2OfRat qThree))) := by
    unfold s2Eq s2Mul s2OfRat
    decide
  have hRR : s2Eq (s2Mul (s2OfRat qThree) (s2OfRat qThree))
      (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2)) :=
    lp2_s2Eq_trans (lp2_s2Eq_symm (lp2_s2Eq_mul_congr hR hR)) (lp2_s2Eq_refl _)
  have hRHS : s2Eq (s2Mul (s2OfRat qTwo) (s2Mul (s2OfRat qThree) (s2OfRat qThree)))
      (s2Mul (s2OfRat qTwo) (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2))) :=
    lp2_s2Eq_mul_congr (lp2_s2Eq_refl (s2OfRat qTwo)) hRR
  exact lp2_s2Eq_trans hL (lp2_s2Eq_trans hG hRHS)

theorem T_LP_2_2_koide_defects : T_LP_2_2_koide_defects_stmt := by
  refine ⟨lp2_s2_zerosq, ?_⟩
  intro c0 c1 c2
  exact ⟨lp2_s2_sumR c0 c1 c2, lp2_s2_sumSq c0 c1 c2,
    lp2_s2_defect_iff c0 c1 c2, lp2_s2_zero_defect c0 c1 c2⟩



theorem lp2_qEq_zero_of_three_mul {w : RatV3} (h : qEq (qMul qThree w) qZero) :
    qEq w qZero := by
  simp only [qEq, qMul, qThree, qZero, Int.natCast_one, Int.mul_one] at h ⊢
  omega

theorem lp2_koide_factor (r gam : RatV3) :
    qEq (koideSqCubic (qMul r r) gam)
      (qMul (koideRadCubic r gam)
        (qAdd (qAdd (qMul qTwo (QB2.qPow r 3)) (qMul (qOfInt 6) (qMul r r)))
          (qAdd (qMul qThree r) (qSub gam qOne)))) := by
  refine qRing_eq (fun k => if k = 0 then r else gam)
    (let z := rM (rV 0) (rV 0)
     let p3 := rM z (rM z (rM z (rC 1)))
     let s := rS (rV 1) (rC 1)
     rS (rA (rS (rM (rC 4) p3) (rM (rC 24) (rM z z)))
          (rM (rS (rC 21) (rM (rC 12) (rV 1))) z))
        (rM s s))
    (let u := rS (rV 0) (rC 1)
     let pu := rM u (rM u (rM u (rC 1)))
     rM (rS (rS (rM (rC 2) pu) (rM (rC 3) u)) (rV 1))
        (rA (rA (rM (rC 2) (rM (rV 0) (rM (rV 0) (rM (rV 0) (rC 1)))))
              (rM (rC 6) (rM (rV 0) (rV 0))))
          (rA (rM (rC 3) (rV 0)) (rS (rV 1) (rC 1))))) rfl

theorem lp2_koide_rad_to_sq (r gam : RatV3)
    (h : qEq (koideRadCubic r gam) qZero) :
    qEq (koideSqCubic (qMul r r) gam) qZero := by
  have hfac := lp2_koide_factor r gam
  let o : RatV3 := qAdd (qAdd (qMul qTwo (QB2.qPow r 3)) (qMul (qOfInt 6) (qMul r r)))
    (qAdd (qMul qThree r) (qSub gam qOne))
  have h1 : qEq (qMul (koideRadCubic r gam) o) (qMul qZero o) :=
    qEq_congr_mul h (qEq_refl o)
  have h2 : qEq (qMul qZero o) qZero :=
    qEq_trans (qMul_comm qZero o) (qMul_zero o)
  exact qEq_trans hfac (qEq_trans h1 h2)

theorem lp2_qEq_zero_of_sub_three_two {w : RatV3}
    (h : qEq (qMul qThree w) (qMul qTwo w)) : qEq w qZero := by
  have hsub : qEq (qSub (qMul qThree w) (qMul qTwo w)) qZero :=
    (lp2_qEq_sub_zero_iff _ _).mpr h
  have hring : qEq (qSub (qMul qThree w) (qMul qTwo w)) w :=
    qRing_eq (fun _ => w) (rS (rM (rC 3) (rV 0)) (rM (rC 2) (rV 0))) (rV 0) (by decide)
  exact qEq_trans (qEq_symm hring) hsub

theorem lp2_qEq_zero_of_sub_four_three {w : RatV3}
    (h : qEq (qMul qFour w) (qMul qThree w)) : qEq w qZero := by
  have hsub : qEq (qSub (qMul qFour w) (qMul qThree w)) qZero :=
    (lp2_qEq_sub_zero_iff _ _).mpr h
  have hring : qEq (qSub (qMul qFour w) (qMul qThree w)) w :=
    qRing_eq (fun _ => w) (rS (rM (rC 4) (rV 0)) (rM (rC 3) (rV 0))) (rV 0) (by decide)
  exact qEq_trans (qEq_symm hring) hsub

theorem lp2_drift_obstruct (w : RatV3) (j : Fin 3) :
    qEq (qMul qTwo (qMul w (qOfInt j.val))) (qMul qThree w) →
    qEq w qZero := by
  refine Fin.cases ?_ (fun j1 => ?_) j
  · intro h
    have hL : qEq (qMul qTwo (qMul w (qOfInt (0 : Nat)))) qZero :=
      qRing_eq (fun k => if k = 0 then w else qZero)
        (rM (rC 2) (rM (rV 0) (rC 0))) (rC 0) (by decide)
    have hz : qEq qZero (qMul qThree w) := qEq_trans (qEq_symm hL) h
    exact lp2_qEq_zero_of_three_mul (qEq_symm hz)
  · refine Fin.cases ?_ (fun j2 => ?_) j1
    · intro h
      have hL : qEq (qMul qTwo (qMul w (qOfInt (1 : Nat)))) (qMul qTwo w) :=
        qRing_eq (fun k => if k = 0 then w else qZero)
          (rM (rC 2) (rM (rV 0) (rC 1))) (rM (rC 2) (rV 0)) (by decide)
      have h23 : qEq (qMul qTwo w) (qMul qThree w) :=
        qEq_trans (qEq_symm hL) h
      exact lp2_qEq_zero_of_sub_three_two (qEq_symm h23)
    · refine Fin.cases ?_ (fun j3 => Fin.elim0 j3) j2
      intro h
      have hL : qEq (qMul qTwo (qMul w (qOfInt (2 : Nat)))) (qMul qFour w) :=
        qRing_eq (fun k => if k = 0 then w else qZero)
          (rM (rC 2) (rM (rV 0) (rC 2))) (rM (rC 4) (rV 0)) (by decide)
      have h43 : qEq (qMul qFour w) (qMul qThree w) :=
        qEq_trans (qEq_symm hL) h
      exact lp2_qEq_zero_of_sub_four_three h43



theorem lp2_qLe_qZero_qSub {a b : RatV3} (h : qLe a b) : qLe qZero (qSub b a) := by
  simp only [qLe, qZero, qSub, qAdd, qNeg, Int.zero_mul, Int.neg_mul] at h ⊢
  omega

theorem lp2_qLe_sq_of_bounds {s t : RatV3} (hneg : qLe (qNeg t) s)
    (hpos : qLe s t) (_ht : qLe qZero t) :
    qLe (qMul s s) (qMul t t) := by
  have hdiff : qLe qZero (qSub t s) := lp2_qLe_qZero_qSub hpos
  have hsum0 : qLe (qAdd (qNeg t) t) (qAdd s t) :=
    bt2m_qLe_add_right (a := qNeg t) (b := s) (c := t) hneg
  have hEq : qEq (qAdd (qNeg t) t) qZero :=
    qEq_trans (qAdd_comm (qNeg t) t) (qAdd_neg t)
  have hsum : qLe qZero (qAdd s t) :=
    (qLe_congr hEq (qEq_refl (qAdd s t))).mp hsum0
  have hprod : qLe qZero (qMul (qSub t s) (qAdd s t)) :=
    qMul_nonneg (qSub t s) (qAdd s t) hdiff hsum
  have hpoly : qEq (qMul (qSub t s) (qAdd s t)) (qSub (qMul t t) (qMul s s)) :=
    qRing_eq (fun k => if k = 0 then t else s)
      (rM (rS (rV 0) (rV 1)) (rA (rV 1) (rV 0)))
      (rS (rM (rV 0) (rV 0)) (rM (rV 1) (rV 1))) (by decide)
  have h0 : qLe qZero (qSub (qMul t t) (qMul s s)) :=
    (qLe_congr (qEq_refl qZero) hpoly).mp hprod
  exact qLe_of_qLe_qZero_qSub h0

theorem lp2_qLe_zero_qAbs (r : RatV3) : qLe qZero (qAbs r) := by
  unfold qAbs
  by_cases h : qLt r qZero
  · have hb : QB0.qLtB r qZero = true := (qLtB_iff r qZero).mpr h
    rw [ite_eq_left hb]
    have h1 : qLe (qNeg qZero) (qNeg r) := bt2n_qLe_neg r qZero (qLe_of_qLt r qZero h)
    have h2 : qEq (qNeg qZero) qZero := bt2n_qNeg_qZero
    exact (qLe_congr h2 (qEq_refl (qNeg r))).mp h1
  · have hb : QB0.qLtB r qZero = false := lp2_qLtB_false h
    have hnot : ¬ (QB0.qLtB r qZero = true) := by rw [hb]; decide
    rw [ite_eq_right hnot]
    exact bt2_qLe_of_not_lt h

theorem lp2_qAbs_of_nonneg {r : RatV3} (h : qLe qZero r) : qAbs r = r := by
  unfold qAbs
  have hnlt : ¬ qLt r qZero := by
    intro hlt
    exact qLt_irrefl r (qLt_of_qLt_of_qLe r qZero r hlt h)
  have hb : QB0.qLtB r qZero = false := lp2_qLtB_false hnlt
  have hnot : ¬ (QB0.qLtB r qZero = true) := by rw [hb]; decide
  rw [ite_eq_right hnot]

theorem lp2_signed_le (r0 r1 r2 : RatV3) :
    qLe (signedSumSq3 r0 r1 r2) (absSumSq3 r0 r1 r2) := by
  let S : RatV3 := qAdd r0 (qAdd r1 r2)
  let T : RatV3 := qAdd (qAbs r0) (qAdd (qAbs r1) (qAbs r2))
  have hSleT : qLe S T := by
    have h1 : qLe (qAdd r1 r2) (qAdd (qAbs r1) (qAbs r2)) := by
      have a := bt2m_qLe_add_right (a := r1) (b := qAbs r1) (c := r2) (lp2_qLe_self_qAbs r1)
      have b := bt2m_qLe_add_left (a := r2) (b := qAbs r2) (c := qAbs r1) (lp2_qLe_self_qAbs r2)
      exact qLe_trans _ _ _ a b
    have c := bt2m_qLe_add_left (a := qAdd r1 r2) (b := qAdd (qAbs r1) (qAbs r2)) (c := r0) h1
    have d := bt2m_qLe_add_right (a := r0) (b := qAbs r0)
      (c := qAdd (qAbs r1) (qAbs r2)) (lp2_qLe_self_qAbs r0)
    exact qLe_trans _ _ _ c d
  have hnegT : qLe (qNeg T) S := by
    let U : RatV3 := qAdd (qNeg (qAbs r0))
      (qAdd (qNeg (qAbs r1)) (qNeg (qAbs r2)))
    have hEq : qEq (qNeg T) U := by
      refine qRing_eq (fun k => if k = 0 then qAbs r0 else
        if k = 1 then qAbs r1 else qAbs r2)
        (rN (rA (rV 0) (rA (rV 1) (rV 2))))
        (rA (rN (rV 0)) (rA (rN (rV 1)) (rN (rV 2)))) (by decide)
    have hU : qLe U S := by
      have hi : qLe (qAdd (qNeg (qAbs r1)) (qNeg (qAbs r2))) (qAdd r1 r2) := by
        have a := bt2m_qLe_add_right (a := qNeg (qAbs r1)) (b := r1)
          (c := qNeg (qAbs r2)) (lp2_qLe_neg_qAbs r1)
        have b := bt2m_qLe_add_left (a := qNeg (qAbs r2)) (b := r2)
          (c := r1) (lp2_qLe_neg_qAbs r2)
        exact qLe_trans _ _ _ a b
      have hc := bt2m_qLe_add_left (a := qAdd (qNeg (qAbs r1)) (qNeg (qAbs r2)))
        (b := qAdd r1 r2) (c := qNeg (qAbs r0)) hi
      have hd := bt2m_qLe_add_right (a := qNeg (qAbs r0)) (b := r0)
        (c := qAdd r1 r2) (lp2_qLe_neg_qAbs r0)
      exact qLe_trans _ _ _ hc hd
    exact (qLe_congr hEq (qEq_refl S)).mpr hU
  have hT : qLe qZero T :=
    qAdd_nonneg (lp2_qLe_zero_qAbs r0)
      (qAdd_nonneg (lp2_qLe_zero_qAbs r1) (lp2_qLe_zero_qAbs r2))
  have hs := lp2_qLe_sq_of_bounds (s := S) (t := T) hnegT hSleT hT
  exact hs

theorem lp2_signed_eq (r0 r1 r2 : RatV3)
    (h0 : qLe qZero r0) (h1 : qLe qZero r1) (h2 : qLe qZero r2) :
    qEq (signedSumSq3 r0 r1 r2) (absSumSq3 r0 r1 r2) := by
  unfold signedSumSq3 absSumSq3
  rw [lp2_qAbs_of_nonneg h0, lp2_qAbs_of_nonneg h1, lp2_qAbs_of_nonneg h2]



theorem lp2_gConj_congr {x y : GaussianRat} (h : gEq x y) :
    gEq (gConj x) (gConj y) :=
  ⟨h.1, qEq_congr_neg h.2⟩

theorem T_LP_2_1_c3_commutant : T_LP_2_1_c3_commutant_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mEqB_iff _ _).mp (by decide)
  · exact (gEqB_iff _ _).mp (by decide)
  · exact (mEqB_iff _ _).mp (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · exact (hermB_iff _).mp (by decide)
    · exact (mEqB_iff _ _).mp (by decide)
    · exact (mEqB_iff _ _).mp (by decide)
  · intro a z
    refine ⟨?_, lp2_circH_comm a z⟩
    intro i j
    have h1 := lp2_circ_entry a z i j
    have h2 := lp2_circ_entry a z j i
    have h3 := lp2_circVal_herm a z i j
    exact bt3_gEq_trans h1
      (bt3_gEq_trans h3 (bt3_gEq_symm (lp2_gConj_congr h2)))
  · intro H hHerm hComm
    exact ⟨(H 0 0).1, H 1 0, lp2_to_circH H hHerm hComm⟩

theorem T_LP_2_1_circ_cubic : T_LP_2_1_circ_cubic_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro a z x
    exact lp2_circChar a z x
  · intro z
    exact ⟨lp2_circDisc_eq z, lp2_circDisc_nonneg z⟩
  · exact lp2_cyclo_pos

theorem T_LP_2_2_cubic_drift : T_LP_2_2_cubic_drift_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r gam h
    exact lp2_koide_rad_to_sq r gam h
  · intro w j
    exact lp2_drift_obstruct w j
  · intro r0 r1 r2
    exact lp2_signed_le r0 r1 r2
  · intro r0 r1 r2 h0 h1 h2
    exact lp2_signed_eq r0 r1 r2 h0 h1 h2



theorem lp2_qAdd_cancel_left {a b c : RatV3}
    (h : qEq (qAdd a b) (qAdd a c)) : qEq b c := by
  have h1 : qEq (qAdd (qAdd a b) (qNeg a)) (qAdd (qAdd a c) (qNeg a)) :=
    qEq_congr_add h (qEq_refl (qNeg a))
  have hL : qEq (qAdd (qAdd a b) (qNeg a)) b :=
    qRing_eq (fun k => if k = 0 then a else if k = 1 then b else c)
      (rA (rA (rV 0) (rV 1)) (rN (rV 0))) (rV 1) (by decide)
  have hR : qEq (qAdd (qAdd a c) (qNeg a)) c :=
    qRing_eq (fun k => if k = 0 then a else if k = 1 then b else c)
      (rA (rA (rV 0) (rV 2)) (rN (rV 0))) (rV 2) (by decide)
  exact qEq_trans (qEq_symm hL) (qEq_trans h1 hR)

theorem T_LP_2_3_family_grid : T_LP_2_3_family_grid_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · intro n w hw hEq
    have hEq' : qEq (qAdd (qMul (qOfInt n) QB2.qTwelfth) w)
        (qAdd (qMul (qOfInt n) QB2.qTwelfth) qZero) := hEq
    have hz : qEq w qZero := lp2_qAdd_cancel_left hEq'
    exact qLt_irrefl qZero ((qLt_congr (qEq_refl qZero) hz).mp hw)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)

theorem T_LP_2_3_tangent_vacuum : T_LP_2_3_tangent_vacuum_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h
    have hL1 : qEq (qMul qThree (qAdd qOne (qMul t t)))
        (qMul qThree (qAdd qOne (qSub (qMul qFour t) qOne))) :=
      qEq_congr_mul (qEq_refl qThree) (qEq_congr_add_right qOne h)
    have hL2 : qEq (qMul qThree (qAdd qOne (qSub (qMul qFour t) qOne)))
        (qMul (qOfInt 12) t) :=
      qRing_eq (fun _ => t)
        (rM (rC 3) (rA (rC 1) (rS (rM (rC 4) (rV 0)) (rC 1))))
        (rM (rC 12) (rV 0)) (by decide)
    have hR0 : qEq (qMul (qAdd qOne t) (qAdd qOne t))
        (qAdd qOne (qAdd (qMul qTwo t) (qMul t t))) :=
      qRing_eq (fun _ => t)
        (rM (rA (rC 1) (rV 0)) (rA (rC 1) (rV 0)))
        (rA (rC 1) (rA (rM (rC 2) (rV 0)) (rM (rV 0) (rV 0)))) (by decide)
    have hR1 : qEq (qMul qTwo (qMul (qAdd qOne t) (qAdd qOne t)))
        (qMul qTwo (qAdd qOne (qAdd (qMul qTwo t) (qMul t t)))) :=
      qEq_congr_mul (qEq_refl qTwo) hR0
    have hR2 : qEq (qMul qTwo (qAdd qOne (qAdd (qMul qTwo t) (qMul t t))))
        (qMul qTwo (qAdd qOne (qAdd (qMul qTwo t) (qSub (qMul qFour t) qOne)))) :=
      qEq_congr_mul (qEq_refl qTwo)
        (qEq_congr_add_right qOne (qEq_congr_add_right (qMul qTwo t) h))
    have hR3 : qEq (qMul qTwo (qAdd qOne (qAdd (qMul qTwo t) (qSub (qMul qFour t) qOne))))
        (qMul (qOfInt 12) t) :=
      qRing_eq (fun _ => t)
        (rM (rC 2) (rA (rC 1) (rA (rM (rC 2) (rV 0))
          (rS (rM (rC 4) (rV 0)) (rC 1)))))
        (rM (rC 12) (rV 0)) (by decide)
    exact qEq_trans (qEq_trans hL1 hL2)
      (qEq_symm (qEq_trans hR1 (qEq_trans hR2 hR3)))
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qEqB_iff _ _).mp (by decide)
  · exact (qLeB_iff _ _).mp (by decide)



end LP2
end Qubiticks
