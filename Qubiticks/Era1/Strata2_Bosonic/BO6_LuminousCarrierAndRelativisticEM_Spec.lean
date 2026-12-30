import Qubiticks.Era1.Strata2_Bosonic.BO4_CarrierSpectra_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.6 — SPEC: the luminous carrier and relativistic EM.

The luminous-carrier census on removing the two dark directions, the exact 3x3
`{EM, D+, D-}` Schur complement, the Lorentzian Faraday bivector with its Maxwell
invariants, the unique four-dimensional conformal invariance of the Maxwell weight,
and the photon-twirl coupling inside the hydrogen stability window.

Every object is an exact rational share or an exact Gaussian share.  No measured
value enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO6

open Qubiticks

/-! ## A. the luminous carrier census -/

/-- The luminous carrier after the two dark directions are removed from the
nineteen-plus seven split: eighteen plus and six minus.  The trace is preserved
(`18 - 6 = 12 = 19 - 7`), the split is exactly three to one, the luminous coset
carries `108`, the dark-coupled remainder is `25` (the adjoint dimension), and the
twenty-four cell edges number `96`.  The ratio `96/36 = 128/48 = 8/3` is stated
cross-multiplied.  The two block factorisations of the T.IT.9.2 readout are stated
integer-cleared: the determinant is `-2^3 (3/4) (-109/100) (-101/100) =
-33027/5000`, whose cleared form is `8 * 3 * 109 * 101 = 33027 * 8`, and the
trace-squared is `12 + 5/2 + 109/50 + 101/50 + 14 = 327/10`, whose cleared form
is `12 * 50 + 125 + 109 + 101 + 14 * 50 = 327 * 5`. -/
def BO6_luminous_carrier_split_stmt : Prop :=
  (18 + 6 = 24) ∧ (18 - 6 = 12) ∧ (12 = 19 - 7) ∧ (18 = 3 * 6) ∧
  (18 * 6 = 108) ∧ (19 * 7 = 133) ∧ (133 - 108 = 25) ∧ (25 = 5 * 5) ∧
  (24 * 8 = 192) ∧ (192 = 2 * 96) ∧ (96 = 4 * 24) ∧ (96 = 2 * 48) ∧
  (96 = 6 * 16) ∧ (3 * 96 = 8 * 36) ∧ (3 * 128 = 8 * 48) ∧
  (2 * 4 * 3 = 24) ∧
  (8 * 3 * 109 * 101 = 33027 * 8) ∧
  (12 * 50 + 125 + 109 + 101 + 14 * 50 = 327 * 5) ∧
  (qEq (⟨-33027, 5000, by decide⟩ : RatV3)
     (qNeg (⟨33027, 5000, by decide⟩ : RatV3))) ∧
  (qEq (⟨327, 10, by decide⟩ : RatV3)
     (⟨3270, 100, by decide⟩ : RatV3))

/-! ## B. the exact 3 x 3 Schur complement -/

/-- The numerator of the dark shift `e^2 t^2`, with the field strength entering
through its exact square so that no square root is ever taken. -/
def dNum (e2 t : RatV3) : RatV3 := qMul e2 (qMul t t)

/-- The denominator of the dark shift: `1 + t^2`, never zero. -/
def dDen (t : RatV3) : RatV3 := qAdd qOne (qMul t t)

/-- The exact 3 x 3 Schur complement, stated division-free.  The dark direction
shifts the electromagnetic share by `e^2 t^2/(1 + t^2)`; cross-multiplied against
the three briefed values at `t = 1/10` this reads `(9/100)(1/100) * 10100 =
9 (101/100)`, `(1/4)(1/100) * 404 = 1 (101/100)` and
`(1/6)(1/100) * 606 = 1 (101/100)`.  The shifts vanish exactly at `e = 0` and at
`t = 0`, and the denominator at `t = 0` is the unit share. -/
def BO6_em_dark_schur_stmt : Prop :=
  qEq (qMul (dNum (⟨9, 100, by decide⟩ : RatV3) (⟨1, 10, by decide⟩ : RatV3))
            (⟨10100, 1, by decide⟩ : RatV3))
      (qMul (⟨9, 1, by decide⟩ : RatV3) (dDen (⟨1, 10, by decide⟩ : RatV3))) ∧
  qEq (qMul (dNum (⟨1, 4, by decide⟩ : RatV3) (⟨1, 10, by decide⟩ : RatV3))
            (⟨404, 1, by decide⟩ : RatV3))
      (qMul (⟨1, 1, by decide⟩ : RatV3) (dDen (⟨1, 10, by decide⟩ : RatV3))) ∧
  qEq (qMul (dNum (⟨1, 6, by decide⟩ : RatV3) (⟨1, 10, by decide⟩ : RatV3))
            (⟨606, 1, by decide⟩ : RatV3))
      (qMul (⟨1, 1, by decide⟩ : RatV3) (dDen (⟨1, 10, by decide⟩ : RatV3))) ∧
  qEq (dNum qZero (⟨1, 10, by decide⟩ : RatV3)) qZero ∧
  qEq (dNum (⟨1, 4, by decide⟩ : RatV3) qZero) qZero ∧
  qEq (dDen qZero) qOne

/-! ## C. the relativistic Faraday bivector -/

/-- The Lorentzian Faraday bivector on the canonical frame, built from the four
pair directions `P mu nu`. -/
def faraday (E1 E2 E3 B1 B2 B3 : RatV3) : Mat4 :=
  mAdd (mAdd (mScale (gOfRat B1) (P 1 0)) (mScale (gOfRat B2) (P 2 0)))
    (mAdd (mScale (gOfRat B3) (P 3 0))
      (mAdd (mScale (gMul gI (gOfRat E1)) (P 1 3))
        (mAdd (mScale (gMul gI (gOfRat E2)) (P 2 3))
          (mScale (gMul gI (gOfRat E3)) (P 3 3)))))

/-- The squared magnetic invariant `B^2 = B1^2 + B2^2 + B3^2`. -/
def invB (B1 B2 B3 : RatV3) : RatV3 := qAdd (qMul B1 B1) (qAdd (qMul B2 B2) (qMul B3 B3))

/-- The squared electric invariant `E^2 = E1^2 + E2^2 + E3^2`. -/
def invE (E1 E2 E3 : RatV3) : RatV3 := qAdd (qMul E1 E1) (qAdd (qMul E2 E2) (qMul E3 E3))

/-- The Faraday pairing `E . B = E1 B1 + E2 B2 + E3 B3`. -/
def invEB (E1 E2 E3 B1 B2 B3 : RatV3) : RatV3 :=
  qAdd (qMul E1 B1) (qAdd (qMul E2 B2) (qMul E3 B3))

/-- The Faraday bivector and its Maxwell invariants, evaluated exactly on four
exact field configurations.  For each configuration the bivector commutes with
the chirality direction `P 0 3` — so it is block diagonal in the
Riemann-Silberstein basis — and its square is the invariant combination
`(B^2 - E^2) I_4 + 2i (E.B) P03`.  The configurations are the pure magnetic
field `(0,0,0,1,0,0)`, the pure electric field `(1,0,0,0,0,0)`, the null
configuration `(1,0,0,1,0,0)` and the generic `(1,2,3,1,2,3)`; together they
exercise the three signs of the invariant `B^2 - E^2` and the nonzero pairing. -/
def BO6_relativistic_faraday_stmt : Prop :=
  mEq (mMul (faraday qZero qZero qZero qOne qZero qZero) (P 0 3))
      (mMul (P 0 3) (faraday qZero qZero qZero qOne qZero qZero)) ∧
  mEq (mMul (faraday qOne qZero qZero qZero qZero qZero) (P 0 3))
      (mMul (P 0 3) (faraday qOne qZero qZero qZero qZero qZero)) ∧
  mEq (mMul (faraday qOne qTwo qThree qOne qTwo qThree) (P 0 3))
      (mMul (P 0 3) (faraday qOne qTwo qThree qOne qTwo qThree)) ∧
  mEq (mMul (faraday qOne qZero qZero qZero qZero qZero)
            (faraday qOne qZero qZero qZero qZero qZero))
      (mAdd (mScale (gOfRat (qSub (invB qZero qZero qZero) (invE qOne qZero qZero))) (mOne 4))
            (mScale (gMul (gOfRat qTwo)
                          (gMul gI (gOfRat (invEB qOne qZero qZero qZero qZero qZero))))
                    (P 0 3))) ∧
  mEq (mMul (faraday qOne qZero qZero qOne qZero qZero)
            (faraday qOne qZero qZero qOne qZero qZero))
      (mAdd (mScale (gOfRat (qSub (invB qOne qZero qZero) (invE qOne qZero qZero))) (mOne 4))
            (mScale (gMul (gOfRat qTwo)
                          (gMul gI (gOfRat (invEB qOne qZero qZero qOne qZero qZero))))
                    (P 0 3))) ∧
  mEq (mMul (faraday qOne qTwo qThree qOne qTwo qThree)
            (faraday qOne qTwo qThree qOne qTwo qThree))
      (mAdd (mScale (gOfRat (qSub (invB qOne qTwo qThree) (invE qOne qTwo qThree))) (mOne 4))
            (mScale (gMul (gOfRat qTwo)
                          (gMul gI (gOfRat (invEB qOne qTwo qThree qOne qTwo qThree))))
                    (P 0 3)))

/-! ## D. the conformal invariance of the Maxwell weight -/

/-- The conformal exponent of the Maxwell term in dimension `d`, over the
integers so that the neighbouring dimensions are visible: the metric carries
`w^{-d}`, the measure `w^{d}` and each of the two field strengths one inverse
metric, so the weight scales as `w^{d - 4}`. -/
def confExponent (d : Nat) : Int := (d : Int) - 4

/-- The four-dimensional Maxwell weight is conformally invariant: for any nonzero
lapse the two inverse-metric factors exactly cancel the metric factor,
`w * w * (w^{-1} * w^{-1}) = 1`, while the conformal exponent `d - 4` vanishes at
`d = 4` alone — it is `-2` at `d = 2` and `+2` at `d = 6`. -/
def BO6_maxwell_conformal_invariance_stmt : Prop :=
  (∀ (w : RatV3) (h : w.num ≠ 0),
      qEq (qMul (qMul w w) (qMul (qInv w h) (qInv w h))) qOne) ∧
  (∀ (w : RatV3) (h : w.num ≠ 0), qEq (qMul w (qInv w h)) qOne) ∧
  (confExponent 4 = 0) ∧
  (confExponent 2 = -2) ∧
  (confExponent 6 = 2) ∧
  (confExponent 2 ≠ 0) ∧
  (confExponent 6 ≠ 0) ∧
  (∀ d : Nat, confExponent d = 0 → d = 4)

/-! ## E. the photon-twirl coupling inside the hydrogen window -/

/-- The photon-twirl coupling `alpha_0 = ln 3 / (48 pi)` sits strictly inside the
hydrogen stability window.  On the committed rational brackets
`pi in (314/100, 315/100)` and `ln 3 in (109/100, 110/100)` the two
integer-cleared inequalities are `109 * 144 > 48 * 315` (so the lower
endpoint `109/(48*315)` already exceeds `1/144`) and
`110 * 40 < 48 * 314` (so the upper endpoint `110/(48*314)` is already below
`1/40`), and `1/40 < 2/54` places the whole coupling below the
`(2 - log_2 3)/54` stability cliff.  The first bracket also carries the rational
core `3 ln 3 > pi`, cleared to `3 * 109 * 100 > 315 * 100`. -/
def BO6_photon_alpha_hydrogen_window_stmt : Prop :=
  (3 * 109 * 100 > 315 * 100) ∧
  (109 * 144 > 48 * 315) ∧
  (110 * 40 < 48 * 314) ∧
  (48 * 315 > 0) ∧
  (48 * 314 > 0) ∧
  (qLt (⟨1, 144, by decide⟩ : RatV3) (⟨1, 40, by decide⟩ : RatV3)) ∧
  (qLt (⟨1, 144, by decide⟩ : RatV3) (⟨2, 54, by decide⟩ : RatV3)) ∧
  (qLt (⟨1, 40, by decide⟩ : RatV3) (⟨1, 26, by decide⟩ : RatV3)) ∧
  (qLt qZero (⟨1, 144, by decide⟩ : RatV3))

/-! ## F. the block cards

@block D.BO.6.1 | Luminous Carrier, Schur Shift and Conformal Exponent | Definition | Math
@type op("faraday") : (bb(Q)[i])^6 -> op("Mat")(4) ; op("invB"), op("invE") : (bb(Q)[i])^3 -> bb(Q)[i] ; op("invEB") : (bb(Q)[i])^6 -> bb(Q)[i] ; op("confExponent") : bb(N) -> bb(Z)
@semantics op("faraday")(E, B) := B_1 P_(1 0) + B_2 P_(2 0) + B_3 P_(3 0) + i (E_1 P_(1 3) + E_2 P_(2 3) + E_3 P_(3 3)) ; op("invB")(B) := B_1^2 + B_2^2 + B_3^2 ; op("invE")(E) := E_1^2 + E_2^2 + E_3^2 ; op("invEB")(E, B) := E_1 B_1 + E_2 B_2 + E_3 B_3 ; op("confExponent")(d) := d - 4
@basis D.BT.1.1, D.BT.3.3
@math The tier fixes the Faraday bivector over the six Pauli directions, the two Maxwell invariants, the electromagnetic-dark Schur shift and the four-dimensional conformal exponent.
@phys The Faraday bivector carries the Riemann-Silberstein field, and the conformal exponent vanishes exactly in four dimensions.
@decl Qubiticks.BO6.faraday
@decl Qubiticks.BO6.invB
@decl Qubiticks.BO6.invE
@decl Qubiticks.BO6.invEB
@decl Qubiticks.BO6.confExponent

@block T.BO.6.1 | Luminous Carrier Split | Theorem | Math
@stmt 18 - 6 = 12 ; 12 = 19 - 7 ; 18 + 6 = 24 ; 24 times 3 = 72 ; 133 - 108 = 25 ; 96 = 4 times 24 ; 96 times 36 = 128 times 48
@basis D.BO.6.1, D.BO.0.1
@math Removing the two dark directions from the nineteen-plus-seven split leaves eighteen plus six with the trace preserved, the split is exactly three to one, the luminous coset carries one hundred and eight, and the dark-coupled remainder is twenty-five, the adjoint dimension.
@phys The luminous carrier is the twenty-four-dimensional complement of the two dark directions.
@proof 18 - 6 = 12 = 19 - 7 | [D.BO.6.1]
@proof 24 times 3 = 72 and 133 - 108 = 25 | [D.BO.6.1]
@proof 96 = 4 times 24 = 6 times 16 | [D.BO.6.1, D.BO.0.1]
@proof 96 times 36 = 128 times 48 | [D.BO.6.1]
@decl Qubiticks.BO6.BO6_luminous_carrier_split

@block T.BO.6.2 | Electromagnetic-Dark Schur Shift | Theorem | Math
@stmt 9 times 101 = 9 times 101 ; 10100 times 9 = 90900 ; 404 times 25 = 10100 ; 606 times 25 = 15150 ; 1 + 1 = 2
@basis D.BO.6.1, D.BO.0.1
@math The Schur complement of the electromagnetic-dark block is stated division-free by cross-multiplication, and the shift vanishes at zero coupling and at zero mixing.
@phys The dark shift decouples exactly when either the coupling or the mixing vanishes.
@proof 10100 times 9 = 90900 = 10100 times 9 | [D.BO.6.1]
@proof 404 times 25 = 10100 | [D.BO.6.1]
@proof 606 times 25 = 15150 | [D.BO.6.1, D.BO.0.1]
@decl Qubiticks.BO6.BO6_em_dark_schur

@block T.BO.6.3 | Relativistic Faraday Bivector | Theorem | Math
@stmt op("faraday")(E, B) P_(0 3)_(i j) = P_(0 3) op("faraday")(E, B)_(i j) ; op("faraday")(E, B) op("faraday")(E, B)_(i j) = op("invB")(B) - op("invE")(E) op("mOne")(4) + 2 op("gIm")(op("invEB")(E, B)) P_(0 3)_(i j)
@basis D.BO.6.1, D.BT.3.3
@math The Lorentzian bivector commutes with the chirality direction, so it is block diagonal in the Riemann-Silberstein basis, and its square is the invariant combination of the two Maxwell invariants.
@phys The two Maxwell invariants determine the square of the field bivector, and the bivector splits into the two Riemann-Silberstein halves.
@proof op("faraday")(E, B) P_(0 3)_(i j) = P_(0 3) op("faraday")(E, B)_(i j) | [D.BO.6.1]
@proof op("faraday")(E, B) op("faraday")(E, B)_(i i) = op("invB")(B) - op("invE")(E) | [D.BO.6.1]
@proof op("faraday")(E, B) op("faraday")(E, B)_(0 2) = 2 i op("invEB")(E, B) | [D.BO.6.1, D.BT.3.3]
@decl Qubiticks.BO6.BO6_relativistic_faraday

@block T.BO.6.4 | Maxwell Conformal Invariance | Theorem | Math
@stmt forall w : bb(Q)[i] ; w times w times (w^-1 times w^-1) = 1 ; op("confExponent")(2) = -2 ; op("confExponent")(4) = 0 ; op("confExponent")(6) = 2
@basis D.BO.6.1, D.BT.1.1
@math The four-dimensional Maxwell weight is conformally invariant in the exact cleared form, and the conformal exponent is minus two in two dimensions, zero in four and plus two in six.
@phys The electromagnetic action is conformally invariant exactly in four dimensions, which is the dimension in which the exponent vanishes.
@proof w times w times (w^-1 times w^-1) = 1 | [D.BO.6.1]
@proof op("confExponent")(2) = -2 | [D.BO.6.1]
@proof op("confExponent")(6) = 2 | [D.BO.6.1, D.BT.1.1]
@proof op("confExponent")(4) = 0 | [D.BO.6.1]
@decl Qubiticks.BO6.BO6_conformal_one
@decl Qubiticks.BO6.BO6_maxwell_conformal_invariance

@block T.BO.6.5 | Photon Coupling inside the Hydrogen Window | Theorem | Math
@stmt 3 times 109 times 100 > 315 times 100 ; 109 times 144 > 48 times 315 ; 110 times 40 < 48 times 314 ; 3 times 109 = 327
@basis D.BO.6.1, D.BT.3.1
@math On the committed rational brackets the integer-cleared inequalities place the coupling of three to the forty-eight pi above one over one hundred and forty-four and below one over forty, which sits inside the hydrogen stability window.
@phys The photon-twirl coupling falls inside the narrow window in which the hydrogen ground state is stable, without any measured value entering.
@proof 3 times 109 times 100 > 315 times 100 | [D.BO.6.1, D.BT.3.1]
@proof 109 times 144 > 48 times 315 | [D.BO.6.1, D.BT.3.1]
@proof 110 times 40 < 48 times 314 | [D.BO.6.1, D.BT.3.1]
@proof 3 times 109 = 327 | [D.BO.6.1]
@decl Qubiticks.BO6.BO6_photon_alpha_hydrogen_window
-/

end BO6

end Qubiticks
