import Qubiticks.Era0.Strata1_Qubitic.QB10_OrthogonalJanusWindAndTunneling_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.11 — SPEC: the non-intersecting AR
Train-and-Lightning flyby Vieta theorem and the Kerr ZAMO simultaneity
restoration, the inter-observer relative negentropy of the Werner pair state
with the Hilbert–Schmidt polarization law, and the electroweak floor
invariant with its universal dressing law.

Everything is exact rational arithmetic over the Gaussian pair algebra: the
flyby residuals are quadratic polynomials in the share algebra, the Werner
traces are the exact four-by-four pair-algebra traces, and the electroweak
floor is closed rational share arithmetic.  Zero division, zero square roots.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB11

open Qubiticks

/-! ## A. the AR flyby arrival residuals -/

/-- The left arrival residual `Om2sq·tL² − 2·u·d·tL − (d² + b²)`. -/
def flybyL (Om2sq u d b tL : RatV3) : RatV3 :=
  qSub (qMul Om2sq (qMul tL tL))
    (qAdd (qMul (qMul (qOfInt 2) (qMul u d)) tL) (qAdd (qMul d d) (qMul b b)))

/-- The right arrival residual `Om2sq·tR² + 2·u·d·tR − (d² + b²)`. -/
def flybyR (Om2sq u d b tR : RatV3) : RatV3 :=
  qSub (qAdd (qMul Om2sq (qMul tR tR)) (qMul (qMul (qOfInt 2) (qMul u d)) tR))
    (qAdd (qMul d d) (qMul b b))

/-- The static-flyby share `16/25` (the squared angular velocity). -/
def w16d25 : RatV3 := ⟨16, 25, by decide⟩

/-- The static-flyby share `3/5` (the boost velocity). -/
def w3d5 : RatV3 := ⟨3, 5, by decide⟩

/-- The static-flyby left arrival `85/8`. -/
def w85d8 : RatV3 := ⟨85, 8, by decide⟩

/-- The static-flyby arrival gap `45/8`. -/
def w45d8 : RatV3 := ⟨45, 8, by decide⟩

/-- The static-flyby arrival sum `125/8`. -/
def w125d8 : RatV3 := ⟨125, 8, by decide⟩

/-- The static-flyby arrival product `425/8`. -/
def w425d8 : RatV3 := ⟨425, 8, by decide⟩

/-- The `A.1` comparison share `225/16`. -/
def w225d16 : RatV3 := ⟨225, 16, by decide⟩

/-- The non-intersecting AR flyby Vieta theorem of QB.11. -/
def QB11_nonintersecting_ar_flyby_vieta_stmt : Prop :=
  (∀ Om0sq s0 v : RatV3,
    qEq (qSub (qAdd Om0sq (qMul s0 s0)) (qMul (qSub v s0) (qSub v s0)))
      (qAdd (qSub Om0sq (qMul v v)) (qMul (qMul (qOfInt 2) v) s0))) ∧
  (∀ eps0 v : RatV3,
    qEq (qSub (qSub qOne (qMul (qOfInt 4) eps0)) (qMul v v))
      (qSub qOne (qAdd (qMul (qOfInt 4) eps0) (qMul v v)))) ∧
  (∀ Om2sq u d b tL tR : RatV3,
    qEq (qSub (flybyL Om2sq u d b tL) (flybyR Om2sq u d b tR))
      (qMul (qAdd tL tR)
        (qSub (qMul Om2sq (qSub tL tR)) (qMul (qMul (qOfInt 2) u) d)))) ∧
  (∀ Om2sq u d b tL tR : RatV3,
    qEq (qSub (flybyL Om2sq u d b tL)
          (qMul tL (qSub (qMul Om2sq (qSub tL tR)) (qMul (qMul (qOfInt 2) u) d))))
      (qSub (qMul Om2sq (qMul tL tR)) (qAdd (qMul d d) (qMul b b)))) ∧
  (∀ Om2sq tL tR : RatV3,
    qEq (qMul (qMul (qAdd tL tR) Om2sq) (qMul (qAdd tL tR) Om2sq))
      (qAdd (qMul (qMul (qSub tL tR) Om2sq) (qMul (qSub tL tR) Om2sq))
        (qMul (qMul (qOfInt 4) Om2sq) (qMul Om2sq (qMul tL tR))))) ∧
  (∀ Om2sq u d b : RatV3,
    qEq (qAdd (qMul (qMul (qOfInt 2) (qMul u d)) (qMul (qOfInt 2) (qMul u d)))
          (qMul (qMul (qOfInt 4) Om2sq) (qAdd (qMul d d) (qMul b b))))
      (qMul (qOfInt 4)
        (qAdd (qMul (qAdd Om2sq (qMul u u)) (qMul d d)) (qMul Om2sq (qMul b b))))) ∧
  qEq (flybyL w16d25 w3d5 (qOfInt 3) (qOfInt 5) w85d8) qZero ∧
  qEq (flybyR w16d25 w3d5 (qOfInt 3) (qOfInt 5) (qOfInt 5)) qZero ∧
  qEq (qSub w85d8 (qOfInt 5)) w45d8 ∧
  qEq (qAdd w85d8 (qOfInt 5)) w125d8 ∧
  qEq (qMul w85d8 (qOfInt 5)) w425d8 ∧
  qLt w225d16 w425d8 ∧
  qLt (qOfInt (225 * 8 : Int)) (qOfInt (425 * 16 : Int)) ∧
  qEq (flybyL qOne qZero (qOfInt 3) (qOfInt 4) (qOfInt 5)) qZero ∧
  qEq (flybyR qOne qZero (qOfInt 3) (qOfInt 4) (qOfInt 5)) qZero ∧
  qEq (qSub (qOfInt 5) (qOfInt 5)) qZero ∧
  qEq (qSub (qAdd w16d25 (qMul w3d5 w3d5)) (qMul (qSub w3d5 w3d5) (qSub w3d5 w3d5))) qOne ∧
  qLt w16d25 qOne

/-! ## B. the inter-observer relative negentropy -/

/-- The ×3-cleared Werner pair state
`rhoW3(p) = (1 − p)·Π_R + 3p·Π_V` (zero `/3`). -/
def rhoW3 (p : RatV3) : Mat4 :=
  mAdd (mScale (gOfRat (qSub qOne p)) PiR)
    (mScale (gOfRat (qMul (qOfInt 3) p)) PiV)

/-- The orthogonal-sector contrast `2·S − I_4` (equal to `Π_R − 3·Π_V`). -/
def dOrth : Mat4 :=
  mSub (mScale (gOfRat (qOfInt 2)) S_mat) I4

/-- The inter-observer relative negentropy and the Hilbert–Schmidt
polarization law of QB.11. -/
def QB11_interobserver_relative_negentropy_stmt : Prop :=
  (∀ pA pB : RatV3,
    gEq (tr4 (mMul (mSub (rhoW3 pA) (rhoW3 pB)) (mSub (rhoW3 pA) (rhoW3 pB))))
      (gOfRat (qMul (qOfInt 12) (qMul (qSub pA pB) (qSub pA pB))))) ∧
  (∀ pA pB : RatV3,
    qEq (qMul (qOfInt 4) (qMul (qOfInt 12) (qMul (qSub pA pB) (qSub pA pB))))
      (qMul (qOfInt 3)
        (qMul (qSub (qSub qOne (qMul (qOfInt 4) pA)) (qSub qOne (qMul (qOfInt 4) pB)))
              (qSub (qSub qOne (qMul (qOfInt 4) pA)) (qSub qOne (qMul (qOfInt 4) pB)))))) ∧
  (∀ dA dB : GMat 4,
    gEq (tr4 (mMul (mSub dA dB) (mSub dA dB)))
      (gSub (gSub (gAdd (tr4 (mMul dA dA)) (tr4 (mMul dB dB))) (tr4 (mMul dA dB)))
        (tr4 (mMul dB dA)))) ∧
  (∀ pA : RatV3,
    qEq (qMul (qOfInt 12) (qMul (qSub pA pA) (qSub pA pA))) qZero) ∧
  qEq (qMul (qOfInt 12)
        (qMul (qSub qZero (⟨1, 2, by decide⟩ : RatV3))
              (qSub qZero (⟨1, 2, by decide⟩ : RatV3))))
      (qOfInt 3) ∧
  qEq (qMul (qOfInt 12)
        (qMul (qSub qZero (⟨1, 4, by decide⟩ : RatV3))
              (qSub qZero (⟨1, 4, by decide⟩ : RatV3))))
      (⟨3, 4, by decide⟩ : RatV3) ∧
  qEq (qOfInt 3) (qMul (qOfInt 4) (⟨3, 4, by decide⟩ : RatV3)) ∧
  gEq (tr4 (mMul dOrth (QB3.Jv 0))) gZero ∧
  gEq (tr4 (mMul dOrth dOrth)) (gOfRat (qOfInt 12)) ∧
  gEq (tr4 (mMul (QB3.Jv 0) (QB3.Jv 0))) (gOfRat (qOfInt 2)) ∧
  gEq (tr4 (mMul (mSub dOrth (QB3.Jv 0)) (mSub dOrth (QB3.Jv 0)))) (gOfRat (qOfInt 14)) ∧
  qEq (qOfInt 14) (qAdd (qOfInt 12) (qOfInt 2)) ∧
  mEq dOrth (mSub PiR (mScale (gOfRat (qOfInt 3)) PiV))

/-! ## C. the electroweak floor invariant and the dressing law -/

/-- The electroweak floor share `g2Floor = 32/49`. -/
def g2Floor : RatV3 := ⟨32, 49, by decide⟩

/-- The electroweak floor share `s2wFloor = 3/13`. -/
def s2wFloor : RatV3 := ⟨3, 13, by decide⟩

/-- The electroweak floor product `ewProd = 96/637`. -/
def ewProd : RatV3 := ⟨96, 637, by decide⟩

/-- The static dressing shift `delStatic = 701/422500`. -/
def delStatic : RatV3 := ⟨701, 422500, by decide⟩

/-- The dressed factor `1 + delStatic = 423201/422500`. -/
def onePlusDel : RatV3 := ⟨423201, 422500, by decide⟩

/-- The statically dressed coupling `g2DStatic = 13520000/20736849`. -/
def g2DStatic : RatV3 := ⟨13520000, 20736849, by decide⟩

/-- The statically dressed share `s2wDStatic = 1269603/5492500`. -/
def s2wDStatic : RatV3 := ⟨1269603, 5492500, by decide⟩

/-- The electroweak floor invariant and the universal dressing law of QB.11. -/
def QB11_ew_floor_invariant_and_dressing_stmt : Prop :=
  (∀ g2 s2w del g2d s2wd : RatV3,
    qEq (qMul g2d (qAdd qOne del)) g2 →
    qEq s2wd (qMul s2w (qAdd qOne del)) →
    qEq (qMul g2d s2wd) (qMul g2 s2w)) ∧
  (∀ g2 s2w del g2d s2wd : RatV3,
    qEq (qMul g2d (qAdd qOne del)) g2 →
    qEq s2wd (qMul s2w (qAdd qOne del)) →
    qEq (qMul (qMul (qMul g2d g2d) s2wd) (qAdd qOne del)) (qMul (qMul g2 g2) s2w)) ∧
  qEq (qMul (qMul (qOfInt 2) (qOfInt 256)) (qOfInt 49))
    (qMul (qOfInt 32) (qOfInt 784)) ∧
  qEq (qMul (qOfInt 6) (qOfInt 13)) (qMul (qOfInt 3) (qOfInt 26)) ∧
  qEq (qMul (qOfInt 32) (qOfInt 3)) (qOfInt 96) ∧
  qEq (qMul (qOfInt 49) (qOfInt 13)) (qOfInt 637) ∧
  qEq (qMul (qMul (qOfInt 32) (qOfInt 32)) (qOfInt 3)) (qOfInt 3072) ∧
  qEq (qMul (qMul (qOfInt 49) (qOfInt 49)) (qOfInt 13)) (qOfInt 31213) ∧
  qEq (qAdd qOne delStatic) onePlusDel ∧
  qEq (qMul g2DStatic onePlusDel) g2Floor ∧
  qEq s2wDStatic (qMul s2wFloor onePlusDel) ∧
  qEq (qMul g2DStatic s2wDStatic) ewProd ∧
  qLt (⟨2311, 10000, by decide⟩ : RatV3) s2wDStatic ∧
  qLt s2wDStatic (⟨2312, 10000, by decide⟩ : RatV3) ∧
  qLt (⟨6519, 10000, by decide⟩ : RatV3) g2DStatic ∧
  qLt g2DStatic (⟨6520, 10000, by decide⟩ : RatV3)

/-! ## D. the block cards

@block D.QB.11.1 | AR Flyby Arrival Residuals and the Vieta Shares | Definition | Math
@type op("flybyL"), op("flybyR") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("flybyL")(op("Om2sq"), u, d, b, op("tL")) := op("Om2sq") op("tL")^2 - 2 u d op("tL") - (d^2 + b^2) ; op("flybyR")(op("Om2sq"), u, d, b, op("tR")) := op("Om2sq") op("tR")^2 + 2 u d op("tR") - (d^2 + b^2)
@basis D.BT.1.1, D.QB.9.2
@math The left and right arrival residuals of the AR Train-and-Lightning flyby are the two quadratic forms flybyL(Om2sq, u, d, b, tL) = Om2sq tL^2 - 2 u d tL - (d^2 + b^2) and flybyR(Om2sq, u, d, b, tR) = Om2sq tR^2 + 2 u d tR - (d^2 + b^2), together with the exact shares 16/25, 3/5, 85/8, 45/8, 125/8, 425/8 and 225/16 used by the two witnesses.
@phys The flyby residual is the lapse-shifted arrival time equation of the moving train; the impact parameter b enters only through the positive combination d^2 + b^2, so the arrival times never intersect when that combination is positive.
@decl Qubiticks.QB11.flybyL
@decl Qubiticks.QB11.flybyR
@decl Qubiticks.QB11.w16d25
@decl Qubiticks.QB11.w3d5
@decl Qubiticks.QB11.w85d8
@decl Qubiticks.QB11.w45d8
@decl Qubiticks.QB11.w125d8
@decl Qubiticks.QB11.w425d8
@decl Qubiticks.QB11.w225d16

@block T.QB.11.1 | Non-Intersecting AR Flyby Vieta and ZAMO Simultaneity | Theorem | Math
@stmt forall op("Om0sq"), op("s0"), v : bb(Q)[i] ; (op("Om0sq") + op("s0")^2) - (v - op("s0"))^2 = op("Om0sq") - v^2 + 2 v op("s0") ; forall op("eps0"), v : bb(Q)[i] ; (1 - 4 op("eps0")) - v^2 = 1 - (4 op("eps0") + v^2) ; forall op("Om2sq"), u, d, b, op("tL"), op("tR") : bb(Q)[i] ; op("flybyL")(op("Om2sq"), u, d, b, op("tL")) - op("flybyR")(op("Om2sq"), u, d, b, op("tR")) = (op("tL") + op("tR"))(op("Om2sq")(op("tL") - op("tR")) - 2 u d) ; forall op("Om2sq"), u, d, b, op("tL"), op("tR") : bb(Q)[i] ; op("flybyL")(op("Om2sq"), u, d, b, op("tL")) - op("tL")(op("Om2sq")(op("tL") - op("tR")) - 2 u d) = op("Om2sq") op("tL") op("tR") - (d^2 + b^2) ; forall op("Om2sq"), op("tL"), op("tR") : bb(Q)[i] ; ((op("tL") + op("tR")) op("Om2sq"))^2 = ((op("tL") - op("tR")) op("Om2sq"))^2 + 4 op("Om2sq")(op("Om2sq") op("tL") op("tR")) ; forall op("Om2sq"), u, d, b : bb(Q)[i] ; (2 u d)^2 + 4 op("Om2sq")(d^2 + b^2) = 4((op("Om2sq") + u^2) d^2 + op("Om2sq") b^2) ; op("flybyL")(16/25, 3/5, 3, 5, 85/8) = 0 ; op("flybyR")(16/25, 3/5, 3, 5, 5) = 0 ; 85/8 - 5 = 45/8 ; 85/8 + 5 = 125/8 ; (85/8) times 5 = 425/8 ; 225/16 < 425/8 ; 225 times 8 < 425 times 16 ; op("flybyL")(1, 0, 3, 4, 5) = 0 ; op("flybyR")(1, 0, 3, 4, 5) = 0 ; 5 - 5 = 0 ; (16/25 + (3/5)^2) - (3/5 - 3/5)^2 = 1 ; 16/25 < 1
@basis D.QB.11.1, D.BT.1.1, D.QB.9.2
@math Universally over the shares the lapse shift expands as (Om0sq + s0^2) - (v - s0)^2 = Om0sq - v^2 + 2 v s0, and at s0 = 0 as (1 - 4 eps0) - v^2 = 1 - (4 eps0 + v^2): the additive gravity-plus-motion information density. The Vieta difference flybyL - flybyR = (tL + tR)(Om2sq (tL - tR) - 2 u d) is strictly independent of the impact parameter b; eliminating the sum via the Vieta product gives flybyL - tL(Om2sq (tL - tR) - 2 u d) = Om2sq tL tR - (d^2 + b^2), with the A.1 non-intersection witness d^2 + b^2; and the two sum-squared identities close. Two exact witnesses hold: the static flyby at Om2sq = 16/25, u = 3/5, d = 3, b = 5, tL = 85/8, tR = 5 with both residuals zero, tL - tR = 45/8, tL + tR = 125/8, tL tR = 425/8 and the strict separation 225/16 < 425/8 (cleared 225 times 8 < 425 times 16); and the Kerr ZAMO train at Om0sq = 16/25, s0 = 3/5, v = 3/5 (so Om2sq = 1 > 16/25), u = 0, d = 3, b = 4, tL = tR = 5 with both residuals zero and exact simultaneity tL - tR = 0 restored on the moving train because the moving ZAMO ages faster than the stationary ground.
@phys The AR flyby arrival times never intersect when the impact parameter enters only through the positive sum d^2 + b^2; and the moving ZAMO train restores exact simultaneity because its lapse is raised.
@proof forall op("Om0sq"), op("s0"), v : bb(Q)[i] ; (op("Om0sq") + op("s0")^2) - (v - op("s0"))^2 = op("Om0sq") - v^2 + 2 v op("s0") ; forall op("eps0"), v : bb(Q)[i] ; (1 - 4 op("eps0")) - v^2 = 1 - (4 op("eps0") + v^2) | [D.QB.11.1, D.BT.1.1]
@proof forall op("Om2sq"), u, d, b, op("tL"), op("tR") : bb(Q)[i] ; op("flybyL")(op("Om2sq"), u, d, b, op("tL")) - op("flybyR")(op("Om2sq"), u, d, b, op("tR")) = (op("tL") + op("tR"))(op("Om2sq")(op("tL") - op("tR")) - 2 u d) ; op("flybyL")(op("Om2sq"), u, d, b, op("tL")) - op("tL")(op("Om2sq")(op("tL") - op("tR")) - 2 u d) = op("Om2sq") op("tL") op("tR") - (d^2 + b^2) | [D.QB.11.1, D.QB.9.2, D.BT.1.1]
@proof forall op("Om2sq"), op("tL"), op("tR") : bb(Q)[i] ; ((op("tL") + op("tR")) op("Om2sq"))^2 = ((op("tL") - op("tR")) op("Om2sq"))^2 + 4 op("Om2sq")(op("Om2sq") op("tL") op("tR")) ; forall op("Om2sq"), u, d, b : bb(Q)[i] ; (2 u d)^2 + 4 op("Om2sq")(d^2 + b^2) = 4((op("Om2sq") + u^2) d^2 + op("Om2sq") b^2) | [D.QB.11.1, D.BT.1.1]
@proof op("flybyL")(16/25, 3/5, 3, 5, 85/8) = 0 ; op("flybyR")(16/25, 3/5, 3, 5, 5) = 0 ; 85/8 - 5 = 45/8 ; 85/8 + 5 = 125/8 ; 225/16 < 425/8 ; op("flybyL")(1, 0, 3, 4, 5) = 0 ; op("flybyR")(1, 0, 3, 4, 5) = 0 ; 5 - 5 = 0 ; 16/25 < 1 | [D.QB.11.1, D.QB.9.2, D.BT.1.1]
@decl Qubiticks.QB11.QB11_nonintersecting_ar_flyby_vieta

@block D.QB.11.2 | Cleared Werner State and the Orthogonal Contrast | Definition | Math
@type op("rhoW3") : bb(Q)[i] -> op("Mat")(4) ; op("dOrth") : op("Mat")(4)
@semantics op("rhoW3")(p) := 1 - p op("PiR") + 3 p op("PiV") ; op("dOrth") := 2 op("S_mat") - op("I4")
@basis D.BT.3.3, D.BT.3.4, D.QB.8.3
@math The x3-cleared Werner pair state rhoW3(p) = (1 - p) PiR + 3 p PiV carries no division; the orthogonal-sector contrast dOrth = 2 S_mat - I4 equals PiR - 3 PiV.
@phys The Werner pair state interpolates between the symmetric and antisymmetric pair projectors; the orthogonal contrast 2 S_mat - I4 is the tracer of the anticorrelated sector.
@decl Qubiticks.QB11.rhoW3
@decl Qubiticks.QB11.dOrth

@block T.QB.11.2 | Inter-Observer Relative Negentropy and Polarization | Theorem | Math
@stmt forall a, b : bb(Q)[i] ; op("tr4")(op("rhoW3")(a) - op("rhoW3")(b) op("rhoW3")(a) - op("rhoW3")(b)) = 12(a - b)^2 ; forall a, b : bb(Q)[i] ; 4(12(a - b)^2) = 3((1 - 4 a) - (1 - 4 b))^2 ; forall d, e : op("Mat")(4) ; op("tr4")(d - e d - e) = op("tr4")(d d) + op("tr4")(e e) - op("tr4")(d e) - op("tr4")(e d) ; forall a : bb(Q)[i] ; 12(a - a)^2 = 0 ; 12(0 - 1/2)^2 = 3 ; 12(0 - 1/4)^2 = 3/4 ; 3 = 4(3/4) ; op("tr4")(op("dOrth") op("Jv")(0)) = 0 ; op("tr4")(op("dOrth") op("dOrth")) = 12 ; op("tr4")(op("Jv")(0) op("Jv")(0)) = 2 ; op("tr4")(op("dOrth") - op("Jv")(0) op("dOrth") - op("Jv")(0)) = 14 ; 14 = 12 + 2 ; op("dOrth") = op("PiR") - 3 op("PiV")
@basis D.QB.11.2, D.BT.3.3, D.BT.3.4, D.QB.8.3, T.QB.3.3
@math The x3-cleared Werner pair state has relative negentropy tr4((rhoW3(pA) - rhoW3(pB))^2) = 12(pA - pB)^2, with the lapse-gap form 4(12(pA - pB)^2) = 3((1 - 4 pA) - (1 - 4 pB))^2; and for any two four-by-four Gaussian matrices the Hilbert-Schmidt polarization identity tr4((dA - dB)^2) = tr4(dA^2) + tr4(dB^2) - tr4(dA dB) - tr4(dB dA) holds. The physical boundary witnesses close: the zero-gradient value 12(pA - pA)^2 = 0; the matter versus antimatter contrast 12(0 - 1/2)^2 = 3 against the vacuum 12(0 - 1/4)^2 = 3/4 with exact ratio 3 = 4(3/4); and the orthogonal sectors dOrth = 2 S_mat - I4 = PiR - 3 PiV and Jv(0), with tr4(dOrth Jv(0)) = 0, tr4(dOrth^2) = 12, tr4(Jv(0)^2) = 2 and tr4((dOrth - Jv(0))^2) = 14 = 12 + 2.
@phys The relative negentropy measures the information distance between two observers of the same Werner pair; the orthogonal anticorrelated sector is trace-orthogonal to the rotation generator and obeys the Pythagorean sum 12 + 2 = 14.
@proof forall a, b : bb(Q)[i] ; op("tr4")(op("rhoW3")(a) - op("rhoW3")(b) op("rhoW3")(a) - op("rhoW3")(b)) = 12(a - b)^2 | [D.QB.11.2, D.BT.3.3, D.BT.3.4]
@proof forall a, b : bb(Q)[i] ; 4(12(a - b)^2) = 3((1 - 4 a) - (1 - 4 b))^2 ; forall d, e : op("Mat")(4) ; op("tr4")(d - e d - e) = op("tr4")(d d) + op("tr4")(e e) - op("tr4")(d e) - op("tr4")(e d) | [D.QB.11.2, D.BT.3.3, D.QB.8.3]
@proof forall a : bb(Q)[i] ; 12(a - a)^2 = 0 ; 12(0 - 1/2)^2 = 3 ; 12(0 - 1/4)^2 = 3/4 ; 3 = 4(3/4) | [D.QB.11.2, D.BT.1.1, T.QB.3.3]
@proof op("tr4")(op("dOrth") op("Jv")(0)) = 0 ; op("tr4")(op("dOrth") op("dOrth")) = 12 ; op("tr4")(op("Jv")(0) op("Jv")(0)) = 2 ; op("tr4")(op("dOrth") - op("Jv")(0) op("dOrth") - op("Jv")(0)) = 14 ; 14 = 12 + 2 ; op("dOrth") = op("PiR") - 3 op("PiV") | [D.QB.11.2, D.BT.3.3, D.BT.3.4, D.QB.3.1]
@decl Qubiticks.QB11.QB11_interobserver_relative_negentropy

@block D.QB.11.3 | Electroweak Floor Shares and the Static Dressing | Definition | Math
@type op("g2Floor"), op("s2wFloor"), op("ewProd"), op("delStatic"), op("onePlusDel"), op("g2DStatic"), op("s2wDStatic") : bb(Q)[i]
@semantics op("g2Floor") := 32/49 ; op("s2wFloor") := 3/13 ; op("ewProd") := 96/637 ; op("delStatic") := 701/422500 ; op("onePlusDel") := 423201/422500 ; op("g2DStatic") := 13520000/20736849 ; op("s2wDStatic") := 1269603/5492500
@basis D.BT.1.1, D.QB.7.2
@math The electroweak floor shares are g2Floor = 32/49, s2wFloor = 3/13 and ewProd = 96/637; the static dressing shift is delStatic = 701/422500 with 1 + delStatic = 423201/422500, and the statically dressed shares are g2DStatic = 13520000/20736849 and s2wDStatic = 1269603/5492500.
@phys The electroweak floor is the collective-ladder fixed point of the Weinberg share; the drained static shift dresses the two couplings inversely so that their product stays invariant.
@decl Qubiticks.QB11.g2Floor
@decl Qubiticks.QB11.s2wFloor
@decl Qubiticks.QB11.ewProd
@decl Qubiticks.QB11.delStatic
@decl Qubiticks.QB11.onePlusDel
@decl Qubiticks.QB11.g2DStatic
@decl Qubiticks.QB11.s2wDStatic

@block T.QB.11.3 | Electroweak Floor Invariant and Dressing Law | Theorem | Math
@stmt forall x, y, z, u, v : bb(Q)[i] ; (u(1 + z) = x) and (v = y(1 + z)) ==> (u v = x y) ; forall x, y, z, u, v : bb(Q)[i] ; (u(1 + z) = x) and (v = y(1 + z)) ==> (u^2 v (1 + z) = x^2 y) ; 2 times 256 times 49 = 32 times 784 ; 6 times 13 = 3 times 26 ; 32 times 3 = 96 ; 49 times 13 = 637 ; 32^2 times 3 = 3072 ; 49^2 times 13 = 31213 ; 1 + 701/422500 = 423201/422500 ; op("g2DStatic") op("onePlusDel") = op("g2Floor") ; op("s2wDStatic") = op("s2wFloor") op("onePlusDel") ; op("g2DStatic") op("s2wDStatic") = op("ewProd") ; 2311/10000 < op("s2wDStatic") < 2312/10000 ; 6519/10000 < op("g2DStatic") < 6520/10000
@basis D.QB.11.3, D.BT.1.1, D.QB.7.2
@math Universally over the shares, the two dressing hypotheses g2d(1 + del) = g2 and s2wd = s2w(1 + del) imply the product invariance g2d s2wd = g2 s2w and the coupling dressing law g2d^2 s2wd (1 + del) = g2^2 s2w, certifying 1/alpha_dressed = (1/alpha_floor)(1 + Delta). The exact integer ladder closes: 2 times 256 times 49 = 32 times 784, 6 times 13 = 3 times 26, 32 times 3 = 96, 49 times 13 = 637, 32^2 times 3 = 3072 and 49^2 times 13 = 31213. At the static shift 1 + 701/422500 = 423201/422500 the dressed shares g2DStatic = 13520000/20736849 and s2wDStatic = 1269603/5492500 satisfy g2DStatic (onePlusDel) = 32/49, s2wDStatic = (3/13)(onePlusDel) and g2DStatic s2wDStatic = 96/637, with the strict cleared brackets 2311/10000 < s2wDStatic < 2312/10000 and 6519/10000 < g2DStatic < 6520/10000.
@phys The electroweak floor invariant is the dressed coupling product 96/637; the dressing leaves the product fixed while moving both couplings by the same factor, exactly as the drained static shift requires.
@proof forall x, y, z, u, v : bb(Q)[i] ; (u(1 + z) = x) and (v = y(1 + z)) ==> (u v = x y) ; (u(1 + z) = x) and (v = y(1 + z)) ==> (u^2 v (1 + z) = x^2 y) | [D.QB.11.3, D.BT.1.1, D.QB.7.2]
@proof 2 times 256 times 49 = 32 times 784 ; 6 times 13 = 3 times 26 ; 32 times 3 = 96 ; 49 times 13 = 637 ; 32^2 times 3 = 3072 ; 49^2 times 13 = 31213 | [D.QB.11.3, D.BT.1.1, D.QB.7.2]
@proof 1 + 701/422500 = 423201/422500 ; op("g2DStatic") op("onePlusDel") = op("g2Floor") ; op("s2wDStatic") = op("s2wFloor") op("onePlusDel") ; op("g2DStatic") op("s2wDStatic") = op("ewProd") | [D.QB.11.3, D.BT.1.1]
@proof 2311/10000 < op("s2wDStatic") < 2312/10000 ; 6519/10000 < op("g2DStatic") < 6520/10000 | [D.QB.11.3, D.BT.1.1, D.QB.7.2]
@decl Qubiticks.QB11.QB11_ew_floor_invariant_and_dressing

-/

end QB11

end Qubiticks
