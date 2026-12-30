import Qubiticks.Era1.Strata2_Bosonic.BO15_PhotonDressingAndBosonMassBridge_Spec
import Qubiticks.Core.RingKit

/-!
# BO.15 proofs — photon dressing and the boson mass bridge

Every statement of BO.15 is proved by reflection (qRing_eq on the rational
shares) or by kernel decide on closed rational inequalities.  No lemma, no
Mathlib, no qInv and no decimal literal enters; the axiom footprint of the
module stays inside {propext, Quot.sound}.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace BO15

open Qubiticks
open Qubiticks.RingKit

/-! ## Reflection environments and the floor-axis expressions -/

private def qenv1 (a : RatV3) : Nat → RatV3 :=
  fun _ => a

private def v0 : RExpr := RExpr.var 0

private def c (k : Int) : RExpr := RExpr.const k

/-- Re of the first floor-axis pair (ib)(1 + ib). -/
private def eX : RExpr :=
  RExpr.sub (RExpr.mul (c 0) (RExpr.add (c 1) (c 0)))
    (RExpr.mul (v0) (RExpr.add (c 0) (v0)))

/-- Im of the first floor-axis pair (ib)(1 + ib). -/
private def eXi : RExpr :=
  RExpr.add (RExpr.mul (c 0) (RExpr.add (c 0) (v0)))
    (RExpr.mul (v0) (RExpr.add (c 1) (c 0)))

/-- Re of the second floor-axis pair (25 + ib)(26 + ib). -/
private def eY : RExpr :=
  RExpr.sub (RExpr.mul (RExpr.add (c 25) (c 0)) (RExpr.add (c 26) (c 0)))
    (RExpr.mul (RExpr.add (c 0) (v0)) (RExpr.add (c 0) (v0)))

/-- Im of the second floor-axis pair (25 + ib)(26 + ib). -/
private def eYi : RExpr :=
  RExpr.add (RExpr.mul (RExpr.add (c 25) (c 0)) (RExpr.add (c 0) (v0)))
    (RExpr.mul (RExpr.add (c 0) (v0)) (RExpr.add (c 26) (c 0)))

/-- The fully reduced Re of dChiral(b). -/
private def eRe : RExpr :=
  RExpr.sub (RExpr.mul (eX) (eY)) (RExpr.mul (eXi) (eYi))

/-- The fully reduced Im of dChiral(b). -/
private def eIm : RExpr :=
  RExpr.add (RExpr.mul (eX) (eYi)) (RExpr.mul (eXi) (eY))

/-- The fully reduced squared norm of dChiral(b). -/
private def eBig : RExpr :=
  RExpr.add (RExpr.mul (eRe) (eRe)) (RExpr.mul (eIm) (eIm))

/-- The p25(g) = g^2 + 25 g + 16 expression. -/
private def eP25 : RExpr :=
  RExpr.add (RExpr.mul (v0) (v0)) (RExpr.add (RExpr.mul (c 25) (v0)) (c 16))

/-- The p26(g) = g^4 + 52 g^3 + 717 g^2 + 1081 g + 400 expression. -/
private def eP26 : RExpr :=
  RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (v0) (v0)) (v0)) (v0))
    (RExpr.add (RExpr.mul (c 52) (RExpr.mul (RExpr.mul (v0) (v0)) (v0)))
      (RExpr.add (RExpr.mul (c 717) (RExpr.mul (v0) (v0)))
        (RExpr.add (RExpr.mul (c 1081) (v0)) (c 400))))

/-- The d25(g) = g(g + 16)(g + 25) expression. -/
private def eD25 : RExpr :=
  RExpr.mul (v0) (RExpr.mul (RExpr.add (v0) (c 16)) (RExpr.add (v0) (c 25)))

/-- The d26(g) = g(g + 1)(g + 16)(g + 25)(g + 26) expression. -/
private def eD26 : RExpr :=
  RExpr.mul (RExpr.mul (RExpr.mul (RExpr.mul (v0) (RExpr.add (v0) (c 1)))
      (RExpr.add (v0) (c 16))) (RExpr.add (v0) (c 25))) (RExpr.add (v0) (c 26))

/-! ## Section 1: the rank-1 Lippmann-Schwinger difference -/

/-- **`T.BO.15.1`** the exact cleared rank-1 Lippmann-Schwinger difference of
the 26D and 25D EM resolvents, the floor-axis Gaussian chiral identities (with
the automatic zero-mode annihilation and the projection-free certificate equal
to QB14.numG(b^2)/QB14.denG(b^2)), and the exact 3-mode decomposition
(e + 625)(e + 676) - 25(e + 1)(e + 676) + 24(e + 1)(e + 625) = 600 numG(e). -/
theorem BO15_rank1_lippmann_schwinger_and_floor_axis_chiral :
    BO15_rank1_lippmann_schwinger_and_floor_axis_chiral_stmt := by
  unfold BO15_rank1_lippmann_schwinger_and_floor_axis_chiral_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    unfold BO13.p25 BO13.d25 BO13.p26 BO13.d26
    exact qRing_eq (qenv1 g)
      (RExpr.sub (RExpr.mul (eP26) (eD25)) (RExpr.mul (eP25) (eD26)))
      (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (v0) (RExpr.add (v0) (c 16)))
        (RExpr.add (v0) (c 16))) (RExpr.add (v0) (c 25))))
      rfl
  · intro g
    unfold BO13.p25 BO13.d25 BO13.p26 BO13.d26
    exact qRing_eq (qenv1 g)
      (RExpr.mul (RExpr.sub (RExpr.mul (eP26) (eD25)) (RExpr.mul (eP25) (eD26)))
        (RExpr.mul (RExpr.mul (RExpr.mul (v0) (RExpr.add (v0) (c 1)))
          (RExpr.add (v0) (c 25))) (RExpr.add (v0) (c 26))))
      (RExpr.neg (RExpr.mul (eD25) (eD26)))
      rfl
  · intro b
    unfold dChiral
    exact qRing_eq (qenv1 b) (eRe)
      (RExpr.neg (RExpr.mul (RExpr.mul (v0) (v0))
        (RExpr.sub (c 701) (RExpr.mul (v0) (v0)))))
      rfl
  · intro b
    unfold dChiral
    exact qRing_eq (qenv1 b) (eIm)
      (RExpr.mul (v0) (RExpr.sub (c 650) (RExpr.mul (c 52) (RExpr.mul (v0) (v0)))))
      rfl
  · intro b
    unfold dNorm2 dChiral
    exact qRing_eq (qenv1 b) (eBig)
      (RExpr.mul (RExpr.mul (v0) (v0))
        (RExpr.mul (RExpr.add (c 1) (RExpr.mul (v0) (v0)))
          (RExpr.mul (RExpr.add (c 625) (RExpr.mul (v0) (v0)))
            (RExpr.add (c 676) (RExpr.mul (v0) (v0))))))
      rfl
  · intro b
    unfold dNorm2 dChiral
    exact qRing_eq (qenv1 b)
      (RExpr.mul (RExpr.mul (RExpr.mul (RExpr.add (c 1) (RExpr.mul (v0) (v0)))
          (RExpr.add (c 625) (RExpr.mul (v0) (v0))))
          (RExpr.add (c 676) (RExpr.mul (v0) (v0))))
        (RExpr.neg (eRe)))
      (RExpr.mul (RExpr.sub (c 701) (RExpr.mul (v0) (v0))) (eBig))
      rfl
  · intro b
    unfold gConj
    exact qEq_refl qZero
  · intro e
    unfold QB14.numG
    exact qRing_eq (qenv1 e)
      (RExpr.add
        (RExpr.sub (RExpr.mul (RExpr.add (v0) (c 625)) (RExpr.add (v0) (c 676)))
          (RExpr.mul (RExpr.mul (c 25) (RExpr.add (v0) (c 1)))
            (RExpr.add (v0) (c 676))))
        (RExpr.mul (RExpr.mul (c 24) (RExpr.add (v0) (c 1)))
          (RExpr.add (v0) (c 625))))
      (RExpr.mul (c 600) (RExpr.sub (c 701) (v0)))
      rfl

/-! ## Section 2: the one-qubit dressing windows -/

/-- **`T.BO.15.2`** the anti-double-resummation separation
1 - (1 + d)(1 - d) = d^2 and the four kernel-certified M_Z windows read at the
QB.14 epsilon bracket. -/
theorem BO15_one_qubit_photon_dressing_and_mz_couplings :
    BO15_one_qubit_photon_dressing_and_mz_couplings_stmt := by
  unfold BO15_one_qubit_photon_dressing_and_mz_couplings_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact qRing_eq (qenv1 d)
      (RExpr.sub (c 1) (RExpr.mul (RExpr.add (c 1) (v0)) (RExpr.sub (c 1) (v0))))
      (RExpr.mul (v0) (v0))
      rfl
  · unfold s2wWin23114 QB14.denG QB14.oneG QB14.numG QB14.eps10Hi
    decide
  · unfold s2wWin23115 QB14.denG QB14.oneG QB14.numG QB14.eps10Lo
    decide
  · unfold g2Win65199 QB14.denG QB14.oneG QB14.numG QB14.eps10Lo
    decide
  · unfold g2Win65200 QB14.denG QB14.oneG QB14.numG QB14.eps10Hi
    decide

/-! ## Section 3: the rung-1 mass-square ladder -/

/-- **`T.BO.15.3`** the exact C_2 times C_2 collective square ladder, the
quartic and Yukawa locks, and the scale-free H/W, H/Z and W/Z ratios, the last
two re-certified on the AR-dressed Weinberg angle. -/
theorem BO15_rung1_boson_mass_square_ladder :
    BO15_rung1_boson_mass_square_ladder_stmt := by
  unfold BO15_rung1_boson_mass_square_ladder_stmt
  unfold mWFrac mHFrac mtFrac vFrac lamH yt0Sq rHW rHZ2Floor
  unfold QB11.g2Floor QB11.s2wFloor QB7.yt0Sq qHalf qSub qNeg qAdd qMul
  decide

end BO15

end Qubiticks
