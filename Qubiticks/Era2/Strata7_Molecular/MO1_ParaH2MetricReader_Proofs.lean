import Qubiticks.Era2.Strata7_Molecular.MO1_ParaH2MetricReader_Spec
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Proofs
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 7 (Molecular) — MO.1 — PROOFS.

Three theorems: the para-H₂ closure with the zero-spin double-singlet seal
(§1), the Born–Oppenheimer three-tier hierarchy with the even-J quadrupole
ladder (§2), and the cleared stationary Kerr mass-shell with the pure
frame-dragging readout of the J = 2, M_J = ±2 doublet (§3).

Every claim is exact rational arithmetic.  The seal statements are closed
decisions over the committed matrices; the hierarchy and Kerr statements are
symbolic `qEq` identities over `RatV3` closed by the RingKit reflection, with
the two hypothesis-bearing implications chained by congruence; the concrete
integer and bound checks close by kernel decision.  No choice.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 8000000
set_option synthInstance.maxSize 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Qubiticks

namespace MO1

open Qubiticks

open Qubiticks.RingKit

/-! ## the environment helpers (reflection) -/

def envTwo (a b : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else b

def env3 (a b c : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

def env4 (a b c d : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def env5 (a b c d e : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else e

def env6 (a b c d e f : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else if i = 4 then e else f

def env8 (a b c d e f g h : RatV3) : Nat → RatV3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then d else if i = 4 then e else if i = 5 then f
    else if i = 6 then g else h


/-! ## Section 1: the para-H₂ closure and the double-singlet seal -/

/-- Electric neutrality: `2(+1) + 2(−1) = 0`. -/
theorem s1_electric_neutral
    : qEq (qAdd (qMul (qOfInt 2) qOne) (qMul (qOfInt 2) (qNeg qOne))) qZero := by
  decide

/-- Valence g_V neutrality: `4(1/6) + 2(−1/3) = 0`, matching LP4. -/
theorem s1_valence_neutral
    : qEq (qAdd (qMul (qOfInt 4) qSixth) (qMul (qOfInt 2) (qNeg qThird))) qZero := by
  decide

/-- Exchange parity `A + Z = 2 + 2 = 4`: even, so the composite is a boson. -/
theorem s1_exchange_parity : 2 + 2 = 4 := by
  decide

/-! ### the double-singlet seal: each boost annihilates the vector share -/

theorem s1_w0_seal : mEq (mMul (QB3.Wv 0) PiV) (mZero 4) := by
  decide

theorem s1_w1_seal : mEq (mMul (QB3.Wv 1) PiV) (mZero 4) := by
  decide

theorem s1_w2_seal : mEq (mMul (QB3.Wv 2) PiV) (mZero 4) := by
  decide

/-! ### the spin Casimir: `W_0² + W_1² + W_2² = 2 Π_R` and its vector product -/

theorem s1_casimir :
    mEq (mAdd (mAdd (mMul (QB3.Wv 0) (QB3.Wv 0))
          (mMul (QB3.Wv 1) (QB3.Wv 1)))
        (mMul (QB3.Wv 2) (QB3.Wv 2)))
      (mScale (gOfRat qTwo) PiR) := by
  decide

theorem s1_casimir_v :
    mEq (mMul (mAdd (mAdd (mMul (QB3.Wv 0) (QB3.Wv 0))
            (mMul (QB3.Wv 1) (QB3.Wv 1)))
          (mMul (QB3.Wv 2) (QB3.Wv 2)))
        PiV) (mZero 4) := by
  decide

/-! ### the four trace seals -/

theorem s1_trV2 : gEq (tr4 (mMul PiV PiV)) (gOfRat qOne) := by
  decide

theorem s1_trRV : gEq (tr4 (mMul PiR PiV)) gZero := by
  decide

theorem s1_trVq : gEq (tr4 (mMul (mSub PiV (mScale (gOfRat qQuarter) I4))
    (mSub PiV (mScale (gOfRat qQuarter) I4)))) (gOfRat qThreeQuarter) := by
  decide

theorem s1_trRq : gEq (tr4 (mMul (mSub (mScale (gOfRat qThird) PiR)
    (mScale (gOfRat qQuarter) I4))
    (mSub (mScale (gOfRat qThird) PiR) (mScale (gOfRat qQuarter) I4))))
    (gOfRat qOneTwelfth) := by
  decide

/-! ### the theorem -/

theorem ParaH2_closure_and_double_singlet_seal :
    ParaH2_closure_and_double_singlet_seal_stmt := by
  unfold ParaH2_closure_and_double_singlet_seal_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact s1_electric_neutral
  · exact s1_valence_neutral
  · exact s1_exchange_parity
  · exact s1_w0_seal
  · exact s1_w1_seal
  · exact s1_w2_seal
  · exact s1_casimir
  · exact s1_casimir_v
  · exact s1_trV2
  · exact s1_trRV
  · exact s1_trVq
  · exact s1_trRq

/-! ## Section 2: the Born–Oppenheimer hierarchy and the quadrupole ladder -/

/-! ### the three-tier scale lock, hypothesis-bearing -/

theorem s2_hierarchy (me mp cv re Be hw2 Ha : RatV3)
    (h1 : qEq (qMul mp (qMul (qMul re re) Be)) (qMul me Ha))
    (h2 : qEq (qMul mp hw2) (qMul (qMul (qOfInt 2) cv) (qMul me (qMul Ha Ha)))) :
    qEq (qMul mp hw2)
      (qMul mp (qMul (qMul (qMul (qOfInt 2) cv) (qMul re re)) (qMul Be Ha))) := by
  have h1r : qEq (qMul me Ha) (qMul mp (qMul (qMul re re) Be)) := qEq_symm h1
  have hL : qEq (qMul (qMul (qMul (qOfInt 2) cv) Ha) (qMul me Ha))
      (qMul (qMul (qOfInt 2) cv) (qMul me (qMul Ha Ha))) := by
    exact qRing_eq (env3 cv me Ha)
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.var 2))
        (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
      (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
        (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))) rfl
  have hc : qEq (qMul (qMul (qMul (qOfInt 2) cv) Ha) (qMul me Ha))
      (qMul (qMul (qMul (qOfInt 2) cv) Ha) (qMul mp (qMul (qMul re re) Be))) :=
    qEq_congr_mul (qEq_refl (qMul (qMul (qOfInt 2) cv) Ha)) h1r
  have hR : qEq (qMul (qMul (qMul (qOfInt 2) cv) Ha) (qMul mp (qMul (qMul re re) Be)))
      (qMul mp (qMul (qMul (qMul (qOfInt 2) cv) (qMul re re)) (qMul Be Ha))) := by
    exact qRing_eq (env5 cv mp re Be Ha)
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0)) (RExpr.var 4))
        (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.var 2)) (RExpr.var 3))))
      (RExpr.mul (RExpr.var 1)
        (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 0))
            (RExpr.mul (RExpr.var 2) (RExpr.var 2)))
          (RExpr.mul (RExpr.var 3) (RExpr.var 4)))) rfl
  exact qEq_trans h2 (qEq_trans (qEq_symm hL) (qEq_trans hc hR))

/-! ### the quadrupole gap and its constant second difference -/

theorem s2_gap (Be n : RatV3) : ladderGapEq Be n := by
  unfold ladderGapEq Erot
  exact qRing_eq (envTwo Be n)
    (RExpr.sub
      (RExpr.mul (RExpr.var 0)
        (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
          (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
            (RExpr.const 1))))
      (RExpr.mul (RExpr.var 0)
        (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1)))))
    (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 8) (RExpr.var 1)) (RExpr.const 6))
      (RExpr.var 0)) rfl

theorem s2_second (Be n : RatV3) : ladderSecondEq Be n := by
  unfold ladderSecondEq Erot
  exact qRing_eq (envTwo Be n)
    (RExpr.sub
      (RExpr.sub
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 4))
            (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 4))
              (RExpr.const 1))))
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
            (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
              (RExpr.const 1)))))
      (RExpr.sub
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
            (RExpr.add (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 2))
              (RExpr.const 1))))
        (RExpr.mul (RExpr.var 0)
          (RExpr.mul (RExpr.mul (RExpr.const 2) (RExpr.var 1))
            (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.var 1)) (RExpr.const 1))))))
    (RExpr.mul (RExpr.const 8) (RExpr.var 0)) rfl

/-! ### the concrete ladder and the separation bounds -/

theorem s2_ladder_even : 0 * 1 = 0 ∧ 2 * 3 = 6 ∧ 4 * 5 = 20 ∧ 6 * 7 = 42 := by
  decide

theorem s2_ladder_odd : 1 * 2 = 2 ∧ 3 * 4 = 12 ∧ 5 * 6 = 30 := by
  decide

theorem s2_ratio : 3 * (12 - 2) = 5 * (6 - 0) := by
  decide

theorem s2_bound_be : 25 * 3500 < 1833 * 49 := by
  decide

theorem s2_bound_hw : 37 * 2400 < 91650 := by
  decide

/-! ### the theorem -/

theorem ParaH2_three_tier_hierarchy_and_quadrupole_ladder :
    ParaH2_three_tier_hierarchy_and_quadrupole_ladder_stmt := by
  unfold ParaH2_three_tier_hierarchy_and_quadrupole_ladder_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mp hw2 cv re Be me Ha h1 h2
    exact s2_hierarchy me mp cv re Be hw2 Ha h1 h2
  · intro Be n
    exact s2_gap Be n
  · intro Be n
    exact s2_second Be n
  · exact s2_ladder_even
  · exact s2_ladder_odd
  · exact s2_ratio
  · exact s2_bound_be
  · exact s2_bound_hw

/-! ## Section 3: the stationary Kerr mass-shell and the drag readout -/

/-! ### the completion identity -/

theorem s3_completion (E Lz M pr2 gtt gtp gpp D : RatV3) :
    kerrCompletionEq E Lz M pr2 gtt gtp gpp D := by
  unfold kerrCompletionEq
  exact qRing_eq (env8 E Lz M pr2 gtt gtp gpp D)
    (RExpr.sub
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.var 0))
          (RExpr.mul (RExpr.var 5) (RExpr.var 1)))
        (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.var 0))
          (RExpr.mul (RExpr.var 5) (RExpr.var 1))))
      (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.var 5) (RExpr.var 5))
        (RExpr.mul (RExpr.var 4) (RExpr.var 6)))
        (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
    (RExpr.mul (RExpr.var 6)
      (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
        (RExpr.add (RExpr.mul (RExpr.const 2)
            (RExpr.mul (RExpr.var 5) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))
          (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) rfl

/-! ### mass-shell move: `a − b = c ⟹ a = c + b` -/

theorem s3_move_sub {a b c : RatV3} (h : qEq (qSub a b) c) :
    qEq a (qAdd c b) := by
  have h1 : qEq (qAdd (qSub a b) b) (qAdd c b) := qEq_congr_add h (qEq_refl b)
  have h0 : qEq a (qAdd (qSub a b) b) := by
    exact qRing_eq (env3 a b c)
      (RExpr.var 0)
      (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1)) rfl
  exact qEq_trans h0 h1

/-! ### the cleared mass-shell implication -/

theorem s3_shell (E Lz M pr2 gtt gtp gpp D : RatV3)
    (hD : qEq D (qSub (qMul gtp gtp) (qMul gtt gpp)))
    (hS : qEq (qAdd (qMul gpp (qMul E E))
          (qAdd (qMul (qOfInt 2) (qMul gtp (qMul E Lz))) (qMul gtt (qMul Lz Lz))))
          (qMul D (qAdd (qMul M M) pr2))) :
    qEq (qMul (qAdd (qMul gpp E) (qMul gtp Lz))
          (qAdd (qMul gpp E) (qMul gtp Lz)))
      (qMul D (qAdd (qMul gpp (qAdd (qMul M M) pr2)) (qMul Lz Lz))) := by
  let qA : RatV3 := qMul (qAdd (qMul gpp E) (qMul gtp Lz))
    (qAdd (qMul gpp E) (qMul gtp Lz))
  let shell : RatV3 := qAdd (qMul gpp (qMul E E))
    (qAdd (qMul (qOfInt 2) (qMul gtp (qMul E Lz))) (qMul gtt (qMul Lz Lz)))
  let X : RatV3 := qAdd (qMul M M) pr2
  have hComp : qEq (qSub qA (qMul (qSub (qMul gtp gtp) (qMul gtt gpp)) (qMul Lz Lz)))
      (qMul gpp shell) := by
    exact qRing_eq (env8 E Lz M pr2 gtt gtp gpp D)
      (RExpr.sub
        (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.var 0))
            (RExpr.mul (RExpr.var 5) (RExpr.var 1)))
          (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.var 0))
            (RExpr.mul (RExpr.var 5) (RExpr.var 1))))
        (RExpr.mul (RExpr.sub (RExpr.mul (RExpr.var 5) (RExpr.var 5))
          (RExpr.mul (RExpr.var 4) (RExpr.var 6)))
          (RExpr.mul (RExpr.var 1) (RExpr.var 1))))
      (RExpr.mul (RExpr.var 6)
        (RExpr.add (RExpr.mul (RExpr.var 6) (RExpr.mul (RExpr.var 0) (RExpr.var 0)))
          (RExpr.add (RExpr.mul (RExpr.const 2)
              (RExpr.mul (RExpr.var 5) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))
            (RExpr.mul (RExpr.var 4) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))))) rfl
  have hD' : qEq (qMul (qSub (qMul gtp gtp) (qMul gtt gpp)) (qMul Lz Lz))
      (qMul D (qMul Lz Lz)) := qEq_congr_mul (qEq_symm hD) (qEq_refl (qMul Lz Lz))
  have hS' : qEq (qMul gpp shell) (qMul gpp (qMul D X)) :=
    qEq_congr_mul (qEq_refl gpp) hS
  have hC1 : qEq (qSub qA (qMul D (qMul Lz Lz))) (qMul gpp (qMul D X)) :=
    qEq_trans (qEq_trans (qEq_symm (qEq_congr_sub (qEq_refl qA) hD')) hComp) hS'
  have hA1 : qEq qA (qAdd (qMul gpp (qMul D X)) (qMul D (qMul Lz Lz))) := by
    exact s3_move_sub hC1
  have hRing : qEq (qAdd (qMul gpp (qMul D X)) (qMul D (qMul Lz Lz)))
      (qMul D (qAdd (qMul gpp X) (qMul Lz Lz))) := by
    exact qRing_eq (env4 gpp D X Lz)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3))))
      (RExpr.mul (RExpr.var 1)
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
          (RExpr.mul (RExpr.var 3) (RExpr.var 3)))) rfl
  exact qEq_trans hA1 hRing

/-! ### the opposite-handedness doublet -/

theorem s3_doublet_gap (wD L Esym : RatV3) :
    qEq (qSub (ePlus wD L Esym) (eMinus wD L Esym)) (qMul (qOfInt 2) (qMul wD L)) := by
  unfold ePlus eMinus
  exact qRing_eq (env3 wD L Esym)
    (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.add (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.var 2)))
    (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl

theorem s3_doublet_sum (wD L Esym : RatV3) :
    qEq (qAdd (ePlus wD L Esym) (eMinus wD L Esym)) (qMul (qOfInt 2) Esym) := by
  unfold ePlus eMinus
  exact qRing_eq (env3 wD L Esym)
    (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.add (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.var 2)))
    (RExpr.mul (RExpr.const 2) (RExpr.var 2)) rfl

theorem s3_doublet_prod (wD L Esym : RatV3) :
    qEq (qMul (ePlus wD L Esym) (eMinus wD L Esym))
      (qSub (qMul Esym Esym) (qMul (qMul wD wD) (qMul L L))) := by
  unfold ePlus eMinus
  exact qRing_eq (env3 wD L Esym)
    (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.add (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.var 2)))
    (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1)))) rfl

theorem s3_doublet_at2 (wD Esym : RatV3) :
    qEq (qSub (ePlus wD (qOfInt 2) Esym) (eMinus wD (qOfInt 2) Esym))
      (qMul (qOfInt 4) wD) := by
  unfold ePlus eMinus
  exact qRing_eq (env3 wD Esym Esym)
    (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.const 2)) (RExpr.var 1))
      (RExpr.add (RExpr.neg (RExpr.mul (RExpr.var 0) (RExpr.const 2))) (RExpr.var 1)))
    (RExpr.mul (RExpr.const 4) (RExpr.var 0)) rfl

/-! ### the two-bracket energy: the generic laws -/

-- the zero-value drag term: `2·Ip·(wD·0) = 0`
theorem s3_drag_zero (Ip wD : RatV3) :
    qEq (qMul (qOfInt 2) (qMul Ip (qMul wD qZero))) qZero := by
  have hw : qEq (qMul wD qZero) qZero := qMul_zero wD
  have hIp : qEq (qMul Ip qZero) qZero := qMul_zero Ip
  have h2 : qEq (qMul (qOfInt 2) qZero) qZero := qMul_zero (qOfInt 2)
  have hs1 : qEq (qMul Ip (qMul wD qZero)) (qMul Ip qZero) :=
    qEq_congr_mul (qEq_refl Ip) hw
  have hs2 : qEq (qMul Ip (qMul wD qZero)) qZero := qEq_trans hs1 hIp
  have hs3 : qEq (qMul (qOfInt 2) (qMul Ip (qMul wD qZero)))
      (qMul (qOfInt 2) qZero) :=
    qEq_congr_mul (qEq_refl (qOfInt 2)) hs2
  exact qEq_trans hs3 h2

-- `E2Ip(0)` collapses to the base: `2 Ip M + Ip(M v² + 2 M Φ_N − M Φ_N²) + Ip² w_D²`
theorem s3_e2ip_zero (Ip M v2 PhiN wD : RatV3) :
    qEq (E2Ip Ip M v2 PhiN wD qZero)
      (qAdd (qMul (qOfInt 2) (qMul Ip M))
        (qAdd (qMul Ip (qAdd (qMul M v2)
              (qAdd (qMul (qOfInt 2) (qMul M PhiN)) (qNeg (qMul M (qMul PhiN PhiN))))))
          (qMul (qMul Ip Ip) (qMul wD wD)))) := by
  unfold E2Ip
  have hZ : qEq (qMul qZero qZero) qZero := by decide
  have hW : qEq (qMul (qOfInt 2) (qMul Ip (qMul wD qZero))) qZero := s3_drag_zero Ip wD
  have hTail : qEq (qAdd (qMul qZero qZero)
        (qAdd (qMul (qOfInt 2) (qMul Ip (qMul wD qZero)))
          (qMul (qMul Ip Ip) (qMul wD wD))))
      (qMul (qMul Ip Ip) (qMul wD wD)) := by
    have hAdd : qEq (qAdd (qMul qZero qZero)
          (qAdd (qMul (qOfInt 2) (qMul Ip (qMul wD qZero)))
            (qMul (qMul Ip Ip) (qMul wD wD))))
        (qAdd qZero (qAdd qZero (qMul (qMul Ip Ip) (qMul wD wD)))) :=
      qEq_congr_add hZ (qEq_congr_add hW (qEq_refl (qMul (qMul Ip Ip) (qMul wD wD))))
    have hAdd2 : qEq (qAdd qZero (qAdd qZero (qMul (qMul Ip Ip) (qMul wD wD))))
        (qMul (qMul Ip Ip) (qMul wD wD)) := by
      exact qRing_eq (envTwo (qMul (qMul Ip Ip) (qMul wD wD))
        (qMul (qMul Ip Ip) (qMul wD wD)))
        (RExpr.add (RExpr.const 0) (RExpr.add (RExpr.const 0) (RExpr.var 0)))
        (RExpr.var 0) rfl
    exact qEq_trans hAdd hAdd2
  exact qEq_congr_add (qEq_refl (qMul (qOfInt 2) (qMul Ip M)))
    (qEq_congr_add (qEq_refl (qMul Ip (qAdd (qMul M v2)
        (qAdd (qMul (qOfInt 2) (qMul M PhiN)) (qNeg (qMul M (qMul PhiN PhiN)))))))
      hTail)

-- generic: `E2Ip(L) − E2Ip(−L) = 4·Ip·wD·L`
theorem s3_e2ip_diff (Ip M v2 PhiN wD L : RatV3) :
    qEq (qSub (E2Ip Ip M v2 PhiN wD L) (E2Ip Ip M v2 PhiN wD (qNeg L)))
      (qMul (qOfInt 4) (qMul Ip (qMul wD L))) := by
  unfold E2Ip
  exact qRing_eq (env6 Ip M v2 PhiN wD L)
    (RExpr.sub
      (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 2))
            (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
              (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))))
          (RExpr.add (RExpr.mul (RExpr.var 5) (RExpr.var 5))
            (RExpr.add (RExpr.mul (RExpr.const 2)
                (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 4) (RExpr.var 5))))
              (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                (RExpr.mul (RExpr.var 4) (RExpr.var 4)))))))
      (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
        (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 2))
            (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
              (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))))
          (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 5)) (RExpr.neg (RExpr.var 5)))
            (RExpr.add (RExpr.mul (RExpr.const 2)
                (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 4) (RExpr.neg (RExpr.var 5)))))
              (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                (RExpr.mul (RExpr.var 4) (RExpr.var 4))))))))
    (RExpr.mul (RExpr.const 4) (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 4) (RExpr.var 5)))) rfl

-- generic: `E2Ip(L) + E2Ip(−L) − 2·E2Ip(0) = 2·L²`
theorem s3_e2ip_sum (Ip M v2 PhiN wD L : RatV3) :
    qEq (qSub (qAdd (E2Ip Ip M v2 PhiN wD L) (E2Ip Ip M v2 PhiN wD (qNeg L)))
          (qMul (qOfInt 2) (E2Ip Ip M v2 PhiN wD qZero)))
      (qMul (qOfInt 2) (qMul L L)) := by
  have hZ0 : qEq (qMul (qOfInt 2) (E2Ip Ip M v2 PhiN wD qZero))
      (qMul (qOfInt 2)
        (qAdd (qMul (qOfInt 2) (qMul Ip M))
          (qAdd (qMul Ip (qAdd (qMul M v2)
                (qAdd (qMul (qOfInt 2) (qMul M PhiN)) (qNeg (qMul M (qMul PhiN PhiN))))))
            (qMul (qMul Ip Ip) (qMul wD wD))))) :=
    qEq_congr_mul (qEq_refl (qOfInt 2)) (s3_e2ip_zero Ip M v2 PhiN wD)
  have hMain : qEq (qSub (qAdd (E2Ip Ip M v2 PhiN wD L) (E2Ip Ip M v2 PhiN wD (qNeg L)))
        (qMul (qOfInt 2)
          (qAdd (qMul (qOfInt 2) (qMul Ip M))
            (qAdd (qMul Ip (qAdd (qMul M v2)
                  (qAdd (qMul (qOfInt 2) (qMul M PhiN)) (qNeg (qMul M (qMul PhiN PhiN))))))
              (qMul (qMul Ip Ip) (qMul wD wD))))))
      (qMul (qOfInt 2) (qMul L L)) := by
    unfold E2Ip
    exact qRing_eq (env6 Ip M v2 PhiN wD L)
      (RExpr.sub
        (RExpr.add
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
            (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 2))
                (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                  (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))))
              (RExpr.add (RExpr.mul (RExpr.var 5) (RExpr.var 5))
                (RExpr.add (RExpr.mul (RExpr.const 2)
                    (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 4) (RExpr.var 5))))
                  (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                    (RExpr.mul (RExpr.var 4) (RExpr.var 4)))))))
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
            (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 2))
                (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                  (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))))
              (RExpr.add (RExpr.mul (RExpr.neg (RExpr.var 5)) (RExpr.neg (RExpr.var 5)))
                (RExpr.add (RExpr.mul (RExpr.const 2)
                    (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 4) (RExpr.neg (RExpr.var 5)))))
                  (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                    (RExpr.mul (RExpr.var 4) (RExpr.var 4))))))))
        (RExpr.mul (RExpr.const 2)
          (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
            (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.mul (RExpr.var 1) (RExpr.var 2))
                (RExpr.add (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                  (RExpr.neg (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 3)))))))
              (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                (RExpr.mul (RExpr.var 4) (RExpr.var 4)))))))
      (RExpr.mul (RExpr.const 2) (RExpr.mul (RExpr.var 5) (RExpr.var 5))) rfl
  exact qEq_trans (qEq_congr_sub (qEq_refl (qAdd (E2Ip Ip M v2 PhiN wD L)
      (E2Ip Ip M v2 PhiN wD (qNeg L)))) hZ0) hMain

/-! ### the L = 2 specializations -/

theorem s3_e2ip_diff_at2 (Ip M v2 PhiN wD : RatV3) :
    qEq (qSub (E2Ip Ip M v2 PhiN wD (qOfInt 2))
              (E2Ip Ip M v2 PhiN wD (qNeg (qOfInt 2))))
      (qMul (qOfInt 8) (qMul Ip wD)) := by
  have hG := s3_e2ip_diff Ip M v2 PhiN wD (qOfInt 2)
  have hR : qEq (qMul (qOfInt 4) (qMul Ip (qMul wD (qOfInt 2))))
      (qMul (qOfInt 8) (qMul Ip wD)) := by
    exact qRing_eq (envTwo Ip wD)
      (RExpr.mul (RExpr.const 4)
        (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.const 2))))
      (RExpr.mul (RExpr.const 8) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  exact qEq_trans hG hR

theorem s3_e2ip_sum_at2 (Ip M v2 PhiN wD : RatV3) :
    qEq (qSub (qAdd (E2Ip Ip M v2 PhiN wD (qOfInt 2))
                    (E2Ip Ip M v2 PhiN wD (qNeg (qOfInt 2))))
          (qMul (qOfInt 2) (E2Ip Ip M v2 PhiN wD qZero)))
      (qOfInt 8) := by
  have hG := s3_e2ip_sum Ip M v2 PhiN wD (qOfInt 2)
  have hR : qEq (qMul (qOfInt 2) (qMul (qOfInt 2) (qOfInt 2))) (qOfInt 8) := by
    decide
  exact qEq_trans hG hR

/-! ### the theorem -/

theorem ParaH2_kerr_stationary_mass_shell_and_drag_readout :
    ParaH2_kerr_stationary_mass_shell_and_drag_readout_stmt := by
  unfold ParaH2_kerr_stationary_mass_shell_and_drag_readout_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E Lz M pr2 gtt gtp gpp D
    exact s3_completion E Lz M pr2 gtt gtp gpp D
  · intro E Lz M pr2 gtt gtp gpp D hD hS
    exact s3_shell E Lz M pr2 gtt gtp gpp D hD hS
  · intro wD L Esym
    exact ⟨s3_doublet_gap wD L Esym, s3_doublet_sum wD L Esym,
      s3_doublet_prod wD L Esym, s3_doublet_at2 wD Esym⟩
  · intro Ip M v2 PhiN wD L
    exact ⟨s3_e2ip_diff Ip M v2 PhiN wD L, s3_e2ip_sum Ip M v2 PhiN wD L⟩
  · intro Ip M v2 PhiN wD
    exact ⟨s3_e2ip_diff_at2 Ip M v2 PhiN wD, s3_e2ip_sum_at2 Ip M v2 PhiN wD⟩

end MO1

end Qubiticks
