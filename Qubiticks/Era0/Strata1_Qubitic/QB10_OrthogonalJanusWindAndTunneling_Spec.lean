import Qubiticks.Era0.Strata1_Qubitic.QB8_UnifiedRungRotation_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_PartialTrace_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.10 — SPEC: the orthogonal Janus wind and
the evanescent tunneling dispersion.

Three exact statements over the committed Gaussian pair algebra and the
rational shares: the orthogonal Janus wind `X_w = J_1 + K_2` whose rotation
carries the emergent Kerr frame-dragging locked to the vacuum weight (§1),
the Kerr-to-shear conservation with the exact linear tangle on the separable
state (§2), and the hyperbolic tunneling dispersion with the Beltrami
rapidity lock and the two-step vacuum return (§3).

Everything is exact rational arithmetic, division-free.  The symbolic
identities are cleared against their exact denominators (the cleared operator
`Uw` has rows `2·Uw`, the cleared rotation `UJ1c` has rows `2·U_J1`,
the cleared metric state `rhoM` is `diag(1, 0, 0, 1)`) and closed by the
RingKit reflection; the constant matrix checks close by kernel decision.
No statement carries a measured value.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB10

open Qubiticks
open Qubiticks.QB0PT

/-! ## A. the cleared real-matrix embedding -/

/-- The real-matrix embedding: a `4 × 4` rational matrix read as exact
Gaussian shares. -/
def rtm (A : Fin 4 → Fin 4 → RatV3) : Mat4 := fun i j => gOfRat (A i j)

/-- The real-matrix embedding for the two-by-two leg states. -/
def rtm2 (A : Fin 2 → Fin 2 → RatV3) : Mat2 := fun i j => gOfRat (A i j)

/-! ## B. the orthogonal Janus wind: the cleared operator and its rotation -/

/-- The orthogonal Janus wind `X_w = J_1 + K_2`, the sum of the first
antisymmetric pair generator and the second twist generator. -/
def Xw : Mat4 := mAdd (QB3.Jv 0) (QB3.Kv 1)

/-- The integer-cleared operator: the rows of `2 · Uw(C, s)` are
`(2, 0, 0, 0)`, `(0, C + 1, 1 − C, 2s)`, `(0, 1 − C, C + 1, −2s)`,
`(0, −2s, 2s, 2C)`; equivalently `2 · (I_4 − i·s·X_w + ((C − 1)/2)·X_w²)`. -/
def u2 (C s : RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qOfInt 2
  else if i = 0 ∨ j = 0 then qZero
  else if i = 1 ∧ j = 1 then qAdd C qOne
  else if i = 1 ∧ j = 2 then qSub qOne C
  else if i = 1 ∧ j = 3 then qMul (qOfInt 2) s
  else if i = 2 ∧ j = 1 then qSub qOne C
  else if i = 2 ∧ j = 2 then qAdd C qOne
  else if i = 2 ∧ j = 3 then qNeg (qMul (qOfInt 2) s)
  else if i = 3 ∧ j = 1 then qNeg (qMul (qOfInt 2) s)
  else if i = 3 ∧ j = 2 then qMul (qOfInt 2) s
  else if i = 3 ∧ j = 3 then qMul (qOfInt 2) C
  else qZero

/-- The cleared Pell-circle operator `Uw(C, s)`. -/
def Uw (C s : RatV3) : Mat4 := rtm (u2 C s)

/-- The cleared metric state `diag(1, 0, 0, 1)` (twice the pure static metric
state). -/
def dm : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then qOne else qZero

/-- The doubled pure static metric state. -/
def rhoM : Mat4 := rtm dm

/-- The cleared metric state `diag(1, 0, 0, 1)`. -/
def rhoT (C s : RatV3) : Mat4 :=
  mMul (mMul (Uw C s) rhoM) (dagger (Uw C s))

/-- The clearing coefficient `K(C, s) = 2(C² + 2s² − 1)` of the off-circle
unitarity defect. -/
def Kc (C s : RatV3) : RatV3 :=
  qMul (qOfInt 2)
    (qSub (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)

/-- The Pell circle `C² + 2s² = 1`. -/
def pell (C s : RatV3) : Prop :=
  qEq (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne

/-- The entry function of the leg state `pTrace2(rhoT)`. -/
def leg1m (C s : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qMul (qOfInt 4) (qAdd qOne (qMul s s))
  else if i = 0 ∧ j = 1 then qMul (qOfInt 4) (qMul C s)
  else if i = 1 ∧ j = 0 then qMul (qOfInt 4) (qMul C s)
  else qMul (qOfInt 4) (qSub qOne (qMul s s))

/-- The entry function of the leg state `pTrace1(rhoT)`. -/
def leg2m (C s : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qMul (qOfInt 4) (qAdd qOne (qMul s s))
  else if i = 0 ∧ j = 1 then qNeg (qMul (qOfInt 4) (qMul C s))
  else if i = 1 ∧ j = 0 then qNeg (qMul (qOfInt 4) (qMul C s))
  else qMul (qOfInt 4) (qSub qOne (qMul s s))

/-- The two-by-two leg state `pTrace2(rhoT)`. -/
def leg1 (C s : RatV3) : Mat2 := rtm2 (leg1m C s)

/-- The two-by-two leg state `pTrace1(rhoT)`. -/
def leg2 (C s : RatV3) : Mat2 := rtm2 (leg2m C s)

/-! ## C. the Kerr-to-shear state -/

/-- The integer-cleared Janus rotation: the rows of `2 · U_J1(C, S)` are
`(C + 1, S, −S, 1 − C)`, `(−S, C + 1, 1 − C, S)`, `(S, 1 − C, C + 1, −S)`,
`(1 − C, S, −S, C + 1)`. -/
def uj1 (C S : RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qAdd C qOne
  else if i = 0 ∧ j = 1 then S
  else if i = 0 ∧ j = 2 then qNeg S
  else if i = 0 ∧ j = 3 then qSub qOne C
  else if i = 1 ∧ j = 0 then qNeg S
  else if i = 1 ∧ j = 1 then qAdd C qOne
  else if i = 1 ∧ j = 2 then qSub qOne C
  else if i = 1 ∧ j = 3 then S
  else if i = 2 ∧ j = 0 then S
  else if i = 2 ∧ j = 1 then qSub qOne C
  else if i = 2 ∧ j = 2 then qAdd C qOne
  else if i = 2 ∧ j = 3 then qNeg S
  else if i = 3 ∧ j = 0 then qSub qOne C
  else if i = 3 ∧ j = 1 then S
  else if i = 3 ∧ j = 2 then qNeg S
  else qAdd C qOne

/-- The cleared Janus rotation `UJ1c(C, S)`. -/
def UJ1c (C S : RatV3) : Mat4 := rtm (uj1 C S)

/-- The separable state `diag(1, 0, 0, 0)`. -/
def e00m : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qOne else qZero

/-- The separable state `rho_00`. -/
def rho00 : Mat4 := rtm e00m

/-- The graviton quadrupole shear `G_1 = P_11 − P_22`. -/
def G1 : Mat4 := mSub (P 1 1) (P 2 2)

/-- The cleared rotated separable state `rho_00^T = UJ1c · rho_00 · UJ1c†`. -/
def rho00T (C S : RatV3) : Mat4 :=
  mMul (mMul (UJ1c C S) rho00) (dagger (UJ1c C S))

/-- The unit circle `C² + S² = 1`. -/
def unit (C S : RatV3) : Prop :=
  qEq (qAdd (qMul C C) (qMul S S)) qOne

/-- The entry function of the leg state `pTrace2(rho_00^T)`. -/
def legRm (C S : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qMul (qOfInt 2) (qAdd qOne C)
  else if i = 0 ∧ j = 1 then qMul (qOfInt 2) (qMul C S)
  else if i = 1 ∧ j = 0 then qMul (qOfInt 2) (qMul C S)
  else qMul (qOfInt 2) (qSub qOne C)

/-- The two-by-two leg state `pTrace2(rho_00^T)`. -/
def legR (C S : RatV3) : Mat2 := rtm2 (legRm C S)

/-- The real part of the four-by-four trace. -/
def tr4R (A : Mat4) : RatV3 := (tr4 A).1

/-- The real part of the two-by-two trace. -/
def tr2R (A : Mat2) : RatV3 := (mTr A).1

/-! ## D. the tunneling dispersion shares -/

/-- The pair weight `wPair(ε) = 4ε(1 − 4ε)`. -/
def wPair (eps : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 4) eps) (qSub qOne (qMul (qOfInt 4) eps))

/-- The four landmark checks of the evanescent tunneling: the transcendence
`(1 − 4ε)·μ_B = 4ε`, the rapidity `(1 − 4ε)·g_H² = 1`, the excess
`g_H² − μ_B = 1`, the pair weight `wPair(ε) = w_p` and the return
`(1 + μ_B)²·w_p = μ_B`. -/
def landmark (eps muB gH2 wp : RatV3) : Prop :=
  qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB) (qMul (qOfInt 4) eps) ∧
  qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) gH2) qOne ∧
  qEq (qSub gH2 muB) qOne ∧
  qEq (wPair eps) wp ∧
  qEq (qMul (qMul (qAdd qOne muB) (qAdd qOne muB)) wp) muB

/-! ## E. the cleared entry matrices -/

/-- The entry matrix of `Uw · Uw†`. -/
def pdot (A : Fin 4 → Fin 4 → RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qAdd (qMul (A i 0) (A j 0))
    (qAdd (qMul (A i 1) (A j 1))
      (qAdd (qMul (A i 2) (A j 2)) (qMul (A i 3) (A j 3))))

/-- The entry matrix of `Uw† · Uw`. -/
def qdot (A : Fin 4 → Fin 4 → RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qAdd (qMul (A 0 i) (A 0 j))
    (qAdd (qMul (A 1 i) (A 1 j))
      (qAdd (qMul (A 2 i) (A 2 j)) (qMul (A 3 i) (A 3 j))))

/-- The four-by-four identity matrix in shares. -/
def idm : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = j then qOne else qZero

/-- The entry matrix of `Xw²`. -/
def xw2m : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qZero
  else if i = 1 ∧ j = 1 then qOne
  else if i = 1 ∧ j = 2 then qNeg qOne
  else if i = 2 ∧ j = 1 then qNeg qOne
  else if i = 2 ∧ j = 2 then qOne
  else if i = 3 ∧ j = 3 then qOfInt 2
  else qZero

/-- The entry matrix of the off-circle unitarity right-hand side
`4·I_4 + K(C, s)·Xw²`. -/
def rhsM (C s : RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qAdd (qMul (qOfInt 4) (idm i j)) (qMul (Kc C s) (xw2m i j))

/-- The entry matrix of the rotated metric state `rhoT`. -/
def rhoTsimple (C s : RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qAdd (qMul (u2 C s i 0) (u2 C s j 0)) (qMul (u2 C s i 3) (u2 C s j 3))

/-- The entry matrix of a product: `(A·B)_{ij} = Σ_k A_{ik} B_{kj}`. -/
def mulF (A B : Fin 4 → Fin 4 → RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qAdd (qMul (A i 0) (B 0 j))
    (qAdd (qMul (A i 1) (B 1 j))
      (qAdd (qMul (A i 2) (B 2 j)) (qMul (A i 3) (B 3 j))))

/-- The entry matrix of a two-by-two product. -/
def mulF2 (A B : Fin 2 → Fin 2 → RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  qAdd (qMul (A i 0) (B 0 j)) (qMul (A i 1) (B 1 j))

/-- Matrix transpose at the entry level. -/
def transp (A : Fin 4 → Fin 4 → RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j => A j i

/-- The first product step of the rotated metric state. -/
def F1 (C s : RatV3) : Fin 4 → Fin 4 → RatV3 := mulF (u2 C s) dm

/-- The nested entry matrix of the rotated metric state. -/
def G4 (C s : RatV3) : Fin 4 → Fin 4 → RatV3 := mulF (F1 C s) (transp (u2 C s))

/-- The entry matrix of the cleared W3 direction. -/
def w3m : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if i = 0 ∧ j = 0 then qOne else if i = 3 ∧ j = 3 then qNeg qOne else qZero

/-- The entry matrix of the quadrupole shear G1. -/
def g1m : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then qOfInt 2 else qZero

/-- The entry matrix of the doubled symmetric projector 2·Π_V. -/
def piV2m : Fin 4 → Fin 4 → RatV3 := fun i j =>
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then qOne
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then qNeg qOne else qZero

/-- The first product step of the rotated separable state. -/
def H1 (C S : RatV3) : Fin 4 → Fin 4 → RatV3 := mulF (uj1 C S) e00m

/-- The nested entry matrix of the rotated separable state. -/
def H2 (C S : RatV3) : Fin 4 → Fin 4 → RatV3 := mulF (H1 C S) (transp (uj1 C S))

/-- The simple entry matrix of the rotated separable state. -/
def rho00Tsimple (C S : RatV3) : Fin 4 → Fin 4 → RatV3 := fun i j =>
  qMul (uj1 C S i 0) (uj1 C S j 0)

/-- The partial-trace entry function of the first leg of rho_00^T. -/
def leg1src (C s : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  qAdd (rhoTsimple C s (tensorIdx2 i 0) (tensorIdx2 j 0))
       (rhoTsimple C s (tensorIdx2 i 1) (tensorIdx2 j 1))

/-- The partial-trace entry function of the second leg of rhoT. -/
def leg2src (C s : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  qAdd (rhoTsimple C s (tensorIdx2 0 i) (tensorIdx2 0 j))
       (rhoTsimple C s (tensorIdx2 1 i) (tensorIdx2 1 j))

/-- The partial-trace entry function of the leg of rho_00^T. -/
def legRsrc (C S : RatV3) : Fin 2 → Fin 2 → RatV3 := fun i j =>
  qAdd (rho00Tsimple C S (tensorIdx2 i 0) (tensorIdx2 j 0))
       (rho00Tsimple C S (tensorIdx2 i 1) (tensorIdx2 j 1))

/-! ## F. the witness constants -/

/-- `7/9`, a Pell witness. -/
def q7d9 : RatV3 := ⟨7, 9, by decide⟩

/-- `4/9`, the companion of the `7/9` Pell witness. -/
def q4d9 : RatV3 := ⟨4, 9, by decide⟩

/-- `1/3`, the ergoregion Pell witness. -/
def q1d3 : RatV3 := ⟨1, 3, by decide⟩

/-- `2/3`, the companion of the `1/3` Pell witness. -/
def q2d3 : RatV3 := ⟨2, 3, by decide⟩

/-! ## F. the three statements -/

/-- The orthogonal Janus wind and the emergent Kerr shift. -/
def QB10_orthogonal_janus_wind_kerr_lock_stmt : Prop :=
  mEq (dagger Xw) Xw ∧
  mEq (mMul Xw (mMul Xw Xw)) (mScale (gOfRat (qOfInt 2)) Xw) ∧
  gEq (tr4 (mMul Xw Xw)) (gOfRat (qOfInt 4)) ∧
  (∀ C s : RatV3,
    mEq (mMul (Uw C s) (dagger (Uw C s)))
      (mAdd (mScale (gOfRat (qOfInt 4)) I4)
        (mScale (gOfRat (Kc C s)) (mMul Xw Xw)))) ∧
  (∀ C s : RatV3, pell C s →
    mEq (mMul (Uw C s) (dagger (Uw C s))) (mScale (gOfRat (qOfInt 4)) I4)) ∧
  (∀ C s : RatV3, pell C s →
    mEq (mMul (dagger (Uw C s)) (Uw C s)) (mScale (gOfRat (qOfInt 4)) I4)) ∧
  (∀ C s : RatV3,
    gEq (tr4 (rhoT C s))
      (gOfRat (qMul (qOfInt 4)
        (qAdd (qAdd (qMul C C) (qMul (qOfInt 2) (qMul s s))) qOne)))) ∧
  (∀ C s : RatV3,
    gEq (tr4 (mMul PiV (rhoT C s))) (gOfRat (qMul (qOfInt 8) (qMul s s)))) ∧
  (∀ C s : RatV3,
    gEq (tr4 (mMul (QB3.Wv 2) (rhoT C s)))
      (gOfRat (qMul (qOfInt 4) (qSub qOne (qMul C C))))) ∧
  (∀ C s : RatV3, pell C s → gEq (tr4 (rhoT C s)) (gOfRat (qOfInt 8))) ∧
  (∀ C s : RatV3, pell C s →
    gEq (tr4 (mMul PiV (rhoT C s))) (tr4 (mMul (QB3.Wv 2) (rhoT C s)))) ∧
  (∀ C s : RatV3, pell C s → mEq (pTrace2 (rhoT C s)) (leg1 C s)) ∧
  (∀ C s : RatV3, pell C s → mEq (pTrace1 (rhoT C s)) (leg2 C s)) ∧
  (∀ C s : RatV3, pell C s →
    gEq (mTr (mMul (pTrace2 (rhoT C s)) (pTrace2 (rhoT C s))))
      (gOfRat (qMul (qOfInt 32)
        (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s)))))) ∧
  (∀ C s : RatV3, pell C s →
    gEq (mTr (mMul (pTrace1 (rhoT C s)) (pTrace1 (rhoT C s))))
      (gOfRat (qMul (qOfInt 32)
        (qSub (qAdd qOne (qMul s s)) (qMul (qMul s s) (qMul s s)))))) ∧
  pell qOne qZero ∧ pell q7d9 q4d9 ∧ pell q1d3 q2d3 ∧
  qEq (tr4R (mMul PiV (rhoT qOne qZero))) qZero ∧
  qEq (tr4R (mMul PiV (rhoT q7d9 q4d9))) (⟨128, 81, by decide⟩ : RatV3) ∧
  qEq (tr4R (mMul PiV (rhoT q1d3 q2d3))) (⟨32, 9, by decide⟩ : RatV3)

/-- The Kerr-to-shear conservation and the exact tangle. -/
def QB10_kerr_to_graviton_shear_and_tangle_stmt : Prop :=
  (∀ C S : RatV3,
    gEq (tr4 (mMul PiV (rho00T C S)))
      (gOfRat (qMul (qOfInt 2) (qMul S S)))) ∧
  (∀ C S : RatV3,
    gEq (tr4 (mMul (QB3.Wv 2) (rho00T C S)))
      (gOfRat (qMul (qOfInt 4) C))) ∧
  (∀ C S : RatV3,
    gEq (tr4 (mMul G1 (rho00T C S)))
      (gOfRat (qMul (qOfInt 4) (qSub qOne (qMul C C))))) ∧
  (∀ C S : RatV3, unit C S →
    gEq (tr4 (mMul G1 (rho00T C S))) (gOfRat (qMul (qOfInt 4) (qMul S S)))) ∧
  (∀ C S : RatV3, unit C S →
    gEq (tr4 (mMul G1 (rho00T C S)))
      (gOfRat (qMul (qOfInt 2)
        (qAdd (qSub qOne (qMul C C)) (qMul S S))))) ∧
  (∀ C S : RatV3, unit C S →
    qEq (qAdd (qMul (tr4R (mMul (QB3.Wv 2) (rho00T C S)))
                  (tr4R (mMul (QB3.Wv 2) (rho00T C S))))
              (qMul (qOfInt 4) (tr4R (mMul G1 (rho00T C S)))))
        (qOfInt 16)) ∧
  (∀ C S : RatV3, unit C S → mEq (pTrace2 (rho00T C S)) (legR C S)) ∧
  (∀ C S : RatV3, unit C S →
    gEq (mTr (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))
      (gOfRat (qSub (qOfInt 16)
        (qMul (qOfInt 8) (qMul (qMul S S) (qMul S S)))))) ∧
  (∀ C S : RatV3, unit C S →
    qEq (qSub (qOfInt 32)
          (qMul (qOfInt 2)
            (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (tr4R (mMul G1 (rho00T C S)))
              (tr4R (mMul G1 (rho00T C S))))) ∧
  (∀ C S : RatV3, unit C S →
    qEq (qSub (qOfInt 32)
          (qMul (qOfInt 2)
            (tr2R (mMul (pTrace2 (rho00T C S)) (pTrace2 (rho00T C S))))))
        (qMul (qOfInt 4)
          (qMul (tr4R (mMul PiV (rho00T C S)))
                (tr4R (mMul PiV (rho00T C S)))))) ∧
  (qEq (tr4R (mMul PiV (rho00T qOne qZero))) qZero ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T qOne qZero))) (qOfInt 4) ∧
   qEq (tr4R (mMul G1 (rho00T qOne qZero))) qZero) ∧
  (qEq (tr4R (mMul PiV (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨32, 25, by decide⟩ : RatV3) ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨12, 5, by decide⟩ : RatV3) ∧
   qEq (tr4R (mMul G1 (rho00T (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))))
       (⟨64, 25, by decide⟩ : RatV3)) ∧
  (qEq (tr4R (mMul PiV (rho00T qZero qOne))) (qOfInt 2) ∧
   qEq (tr4R (mMul (QB3.Wv 2) (rho00T qZero qOne))) qZero ∧
   qEq (tr4R (mMul G1 (rho00T qZero qOne))) (qOfInt 4))

/-- The evanescent tunneling dispersion, the Beltrami–rapidity lock and the
two-step vacuum return. -/
def QB10_evanescent_tunneling_and_beltrami_return_stmt : Prop :=
  (∀ eps cE sE chK shK : RatV3,
    qEq (qAdd (qMul cE cE) (qMul sE sE)) qOne →
    qEq (qSub (qMul chK chK) (qMul shK shK)) qOne →
    qEq (qMul cE cE)
      (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) →
    qEq (qMul sE sE)
      (qSub (qMul (qOfInt 4) eps)
        (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK)))) ∧
  (∀ eps chK shK : RatV3,
    qEq (qSub (qMul chK chK) (qMul shK shK)) qOne →
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul chK chK)) qOne →
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qMul shK shK))
        (qMul (qOfInt 4) eps) ∧
    qEq (qMul shK shK)
      (qMul (qMul (qOfInt 4) eps) (qMul chK chK))) ∧
  (∀ eps : RatV3,
    qEq (qSub qOne (qMul (qOfInt 4) (wPair eps)))
      (qMul (qSub qOne (qMul (qOfInt 8) eps))
            (qSub qOne (qMul (qOfInt 8) eps)))) ∧
  (∀ eps muB : RatV3,
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) muB)
        (qMul (qOfInt 4) eps) →
    qEq (qMul (qSub qOne (qMul (qOfInt 4) eps)) (qAdd qOne muB)) qOne ∧
    qEq (qMul (qMul (qAdd qOne muB) (qAdd qOne muB)) (wPair eps)) muB) ∧
  landmark qZero qZero qOne qZero ∧
  landmark (⟨3, 28, by decide⟩ : RatV3) (⟨3, 4, by decide⟩ : RatV3)
    (⟨7, 4, by decide⟩ : RatV3) (⟨12, 49, by decide⟩ : RatV3) ∧
  landmark (⟨1, 8, by decide⟩ : RatV3) qOne qTwo qQuarter ∧
  landmark (⟨2, 9, by decide⟩ : RatV3) (qOfInt 8) (qOfInt 9)
    (⟨8, 81, by decide⟩ : RatV3)

/-! ## G. the block cards

@block D.QB.10.1 | Orthogonal Janus Wind and Cleared Rotation | Definition | Math
@type op("Xw") : op("Mat")(4) ; op("Uw"), op("rhoT") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("rhoM") : op("Mat")(4) ; op("Kc") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("Xw") := op("Jv")(0) + op("Kv")(1) ; op("u2")(C, s) := 2(op("I4") - iota s op("Xw") + ((C - 1)/2) op("Xw")^2) ; op("Uw")(C, s) := op("rtm")(op("u2")(C, s)) ; op("rhoM") := diag(1, 0, 0, 1) ; op("rhoT")(C, s) := op("Uw")(C, s) op("rhoM") op("Uw")(C, s)^dagger ; op("Kc")(C, s) := 2(C^2 + 2 s^2 - 1)
@basis D.BT.1.1, D.BT.3.3, D.BT.3.4, D.QB.3.1, D.QB.0.2, D.QB.8.1
@math The orthogonal Janus wind is the sum of the first antisymmetric pair generator and the second twist generator. The cleared rotation is twice the identity minus i s times the wind plus half of C minus one times the wind squared; its rows are two, zero, zero, zero; zero, C plus one, one minus C, two s; zero, one minus C, C plus one, minus two s; zero, minus two s, two s, two C. The cleared metric state is diagonal with unit weights on the timelike and the longitudinal direction. The rotated state is the conjugated metric state. The clearing coefficient is twice the excess of the Pell quadratic over one. The Pell skin of the witness constants seven ninths, four ninths, one third, two thirds is the quadrature C squared plus twice s squared equal one.
@phys The wind is the generator of the orthogonal Janus rotation, the rotation of the static metric pair that produces a pure static metric plus a Kerr frame-dragging shift.
@decl Qubiticks.QB10.rtm
@decl Qubiticks.QB10.Xw
@decl Qubiticks.QB10.u2
@decl Qubiticks.QB10.Uw
@decl Qubiticks.QB10.dm
@decl Qubiticks.QB10.rhoM
@decl Qubiticks.QB10.rhoT
@decl Qubiticks.QB10.Kc
@decl Qubiticks.QB10.pell
@decl Qubiticks.QB10.leg1
@decl Qubiticks.QB10.leg2
@decl Qubiticks.QB10.q7d9
@decl Qubiticks.QB10.q4d9
@decl Qubiticks.QB10.q1d3
@decl Qubiticks.QB10.q2d3
@decl Qubiticks.QB10.tr4R

@block T.QB.10.1 | Orthogonal Janus Wind, Kerr Lock and Pell Witnesses | Theorem | Math
@stmt op("dagger")(op("Xw")) = op("Xw") ; op("Xw") op("Xw") op("Xw") = 2 op("Xw") ; op("tr4")(op("Xw") op("Xw")) = 4 ; forall C, s : bb(Q)[i] ; op("Uw")(C, s) op("Uw")(C, s)^dagger = 4 op("I4") + op("Kc")(C, s) op("Xw")^2 ; forall C, s : bb(Q)[i] ; (C^2 + 2 s^2 = 1) ==> (op("Uw")(C, s) op("Uw")(C, s)^dagger = 4 op("I4") and op("Uw")(C, s)^dagger op("Uw")(C, s) = 4 op("I4")) ; forall C, s : bb(Q)[i] ; op("tr4")(op("rhoT")(C, s)) = 4(C^2 + 2 s^2 + 1) ; forall C, s : bb(Q)[i] ; op("tr4")(op("PiV") op("rhoT")(C, s)) = 8 s^2 ; forall C, s : bb(Q)[i] ; op("tr4")(op("Wv")(2) op("rhoT")(C, s)) = 4(1 - C^2) ; forall C, s : bb(Q)[i] ; (C^2 + 2 s^2 = 1) ==> (op("tr4")(op("rhoT")(C, s)) = 8 and op("tr4")(op("PiV") op("rhoT")(C, s)) = op("tr4")(op("Wv")(2) op("rhoT")(C, s))) ; forall C, s : bb(Q)[i] ; (C^2 + 2 s^2 = 1) ==> (op("pTrace2")(op("rhoT")(C, s)) = op("leg1")(C, s) and op("pTrace1")(op("rhoT")(C, s)) = op("leg2")(C, s)) ; op("tr4R")(op("PiV") op("rhoT")(1, 0)) = 0 ; op("tr4R")(op("PiV") op("rhoT")(7/9, 4/9)) = 128/81 ; op("tr4R")(op("PiV") op("rhoT")(1/3, 2/3)) = 32/9
@basis D.QB.10.1, D.BT.1.1, D.BT.3.3, D.BT.3.4, D.QB.3.1
@math The cleared wind is Hermitian, satisfies the cubic law with twice itself, and has trace square four. Off the Pell circle the cleared rotation has the unitarity defect exactly twice the excess of the Pell quadratic over one times the wind squared, so on the Pell circle both its products with its adjoint equal four times the identity. The rotated metric state has trace four times the Pell quadratic; its vacuum weight is eight times s squared; its frame-dragging trace is four times one minus C squared. On the Pell circle the trace is eight and the frame-dragging equals the vacuum weight. The two reduced leg states are the opposite transverse polarizations plus and minus four C s with diagonal four times one plus s squared and four times one minus s squared; their purities are both thirty-two times one plus s squared minus s to the fourth. The three Pell witnesses (1, 0), (7/9, 4/9) and (1/3, 2/3) close by decision, with cleared vacuum weights zero, one hundred twenty-eight eighty-firsts, and thirty-two ninths.
@phys The wind generates the rotation of the static metric; its unitarity defect is the off-circle excess, so on the circle the rotation is an isometry at the cleared scale four. The emergent frame-dragging trace equals the vacuum weight identically on the circle, the Kerr shift locked one-to-one to s squared without a free constant; the two leg polarizations carry equal purity, and the three witnesses sit at the exterior, the ergoregion boundary, and the ergoregion.
@proof op("dagger")(op("Xw")) = op("Xw") ; op("Xw") op("Xw") op("Xw") = 2 op("Xw") ; op("tr4")(op("Xw") op("Xw")) = 4 | [D.QB.10.1, D.BT.3.3, D.BT.3.4]
@proof forall C, s : bb(Q)[i] ; op("Uw")(C, s) op("Uw")(C, s)^dagger = 4 op("I4") + op("Kc")(C, s) op("Xw")^2 ; (C^2 + 2 s^2 = 1) ==> (op("Uw")(C, s) op("Uw")(C, s)^dagger = 4 op("I4") and op("Uw")(C, s)^dagger op("Uw")(C, s) = 4 op("I4")) | [D.QB.10.1, D.QB.3.1]
@proof forall C, s : bb(Q)[i] ; op("tr4")(op("rhoT")(C, s)) = 4(C^2 + 2 s^2 + 1) ; op("tr4")(op("PiV") op("rhoT")(C, s)) = 8 s^2 ; op("tr4")(op("Wv")(2) op("rhoT")(C, s)) = 4(1 - C^2) ; (C^2 + 2 s^2 = 1) ==> (op("tr4")(op("rhoT")(C, s)) = 8 and op("tr4")(op("PiV") op("rhoT")(C, s)) = op("tr4")(op("Wv")(2) op("rhoT")(C, s))) | [D.QB.10.1, D.BT.3.4]
@proof forall C, s : bb(Q)[i] ; (C^2 + 2 s^2 = 1) ==> (op("pTrace2")(op("rhoT")(C, s)) = op("leg1")(C, s) and op("pTrace1")(op("rhoT")(C, s)) = op("leg2")(C, s)) ; op("mTr")(op("pTrace2")(op("rhoT")(C, s)) op("pTrace2")(op("rhoT")(C, s))) = 32(1 + s^2 - s^4) | [D.QB.10.1, D.QB.0.2]
@proof (1^2 + 2 times 0^2 = 1 and 7^2 + 2 times 4^2 = 9^2 and 1^2 + 2 times 2^2 = 3^2) ; op("tr4R")(op("PiV") op("rhoT")(1, 0)) = 0 ; op("tr4R")(op("PiV") op("rhoT")(7/9, 4/9)) = 128/81 ; op("tr4R")(op("PiV") op("rhoT")(1/3, 2/3)) = 32/9 | [D.QB.10.1]
@decl Qubiticks.QB10.QB10_orthogonal_janus_wind_kerr_lock

@block D.QB.10.2 | Kerr-to-Shear State and Quadrupole Shear | Definition | Math
@type op("UJ1c"), op("rho00T") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("rho00"), op("G1") : op("Mat")(4) ; op("legR") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(2) ; op("tr4R") : op("Mat")(4) -> bb(Q)[i]
@semantics op("uj1")(C, S) := 2(op("I4") - iota S op("Jv")(0) + (C - 1) op("Jv")(0)^2) ; op("UJ1c")(C, S) := op("rtm")(op("uj1")(C, S)) ; op("rho00") := diag(1, 0, 0, 0) ; op("G1") := op("P")(1, 1) - op("P")(2, 2) ; op("rho00T")(C, S) := op("UJ1c")(C, S) op("rho00") op("UJ1c")(C, S)^dagger ; op("tr4R")(A) := Re op("tr4")(A) ; op("tr2R")(A) := Re op("mTr")(A)
@basis D.BT.1.1, D.BT.3.3, D.QB.8.1, D.QB.0.2
@math The cleared Janus rotation is twice the rotation about the first antisymmetric pair; its rows are C plus one, S, minus S, one minus C; minus S, C plus one, one minus C, S; S, one minus C, C plus one, minus S; one minus C, S, minus S, C plus one. The separable state is the diagonal pure state on the first basis vector. The quadrupole shear is the difference of the two diagonal quadratic Pauli products. The rotated separable state is the conjugated pure state. The leg state is the two-by-two partial trace of the rotated state with the row entries one plus C and one minus C on the diagonal and C S off the diagonal, cleared by two. The trace maps read the real part of the four-by-four and the two-by-two traces.
@phys The state is the separable vacuum pair; the shear is the graviton quadrupole; the rotation is the unified Janus rotation whose angle carries both the Kerr shift and the shear.
@decl Qubiticks.QB10.rtm2
@decl Qubiticks.QB10.uj1
@decl Qubiticks.QB10.UJ1c
@decl Qubiticks.QB10.e00m
@decl Qubiticks.QB10.rho00
@decl Qubiticks.QB10.G1
@decl Qubiticks.QB10.rho00T
@decl Qubiticks.QB10.unit
@decl Qubiticks.QB10.legR
@decl Qubiticks.QB10.tr2R

@block T.QB.10.2 | Kerr-to-Shear Conservation and the Exact Tangle | Theorem | Math
@stmt forall C, S : bb(Q)[i] ; op("tr4")(op("PiV") op("rho00T")(C, S)) = 2 S^2 ; forall C, S : bb(Q)[i] ; op("tr4")(op("Wv")(2) op("rho00T")(C, S)) = 4 C ; forall C, S : bb(Q)[i] ; op("tr4")(op("G1") op("rho00T")(C, S)) = 4(1 - C^2) ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> op("tr4")(op("G1") op("rho00T")(C, S)) = 4 S^2 ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> op("tr4")(op("G1") op("rho00T")(C, S)) = 2 op("tr4")(op("PiV") op("rho00T")(C, S)) ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (op("tr4R")(op("Wv")(2) op("rho00T")(C, S)))^2 + 4 op("tr4R")(op("G1") op("rho00T")(C, S)) = 16 ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> op("pTrace2")(op("rho00T")(C, S)) = op("legR")(C, S) ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> op("mTr")(op("pTrace2")(op("rho00T")(C, S)) op("pTrace2")(op("rho00T")(C, S))) = 16 - 8 S^4 ; forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (32 - 2 op("tr2R")(op("pTrace2")(op("rho00T")(C, S)) op("pTrace2")(op("rho00T")(C, S))) = (op("tr4R")(op("G1") op("rho00T")(C, S)))^2 and 32 - 2 op("tr2R")(op("pTrace2")(op("rho00T")(C, S)) op("pTrace2")(op("rho00T")(C, S))) = 4(op("tr4R")(op("PiV") op("rho00T")(C, S)))^2) ; (op("tr4R")(op("PiV") op("rho00T")(1, 0)) = 0 and op("tr4R")(op("Wv")(2) op("rho00T")(1, 0)) = 4 and op("tr4R")(op("G1") op("rho00T")(1, 0)) = 0) ; (op("tr4R")(op("PiV") op("rho00T")(3/5, 4/5)) = 32/25 and op("tr4R")(op("Wv")(2) op("rho00T")(3/5, 4/5)) = 12/5 and op("tr4R")(op("G1") op("rho00T")(3/5, 4/5)) = 64/25) ; (op("tr4R")(op("PiV") op("rho00T")(0, 1)) = 2 and op("tr4R")(op("Wv")(2) op("rho00T")(0, 1)) = 0 and op("tr4R")(op("G1") op("rho00T")(0, 1)) = 4)
@basis D.QB.10.2, D.BT.1.1, D.BT.3.4, D.QB.8.1
@math Off the unit circle the rotated separable state has vacuum weight twice S squared, frame-dragging four times C and shear four times one minus C squared. On the unit circle the shear is four times S squared, twice the vacuum weight, and the Kerr-graviton conservation holds as the frame-dragging square plus four times the shear equal sixteen. The two-by-two leg state is the cleared matrix with diagonal two times one plus C and two times one minus C and off-diagonal two C S, with purity sixteen minus eight S to the fourth. The linear tangle is twice the difference of sixteen and the purity, and equals the shear square; on the circle it also equals four times the squared vacuum weight. The three witnesses (1, 0), (3/5, 4/5), (0, 1) close by decision with the weights zero, thirty-two twenty-fifths and two, the shears zero, sixty-four twenty-fifths and four, and the tangles zero, four thousand ninety-six six hundred twenty-fifths and sixteen.
@phys The conservation law is the exact Kerr-graviton tradeoff: the frame-dragging weight and the quadrupole shear are the two faces of one rotation, their squares and four times the shear summing to sixteen. The tangle is the exact linear entropy of the leg state; the three witnesses are the vacuum, the one-to-one ratio point, and the maximally entangled vertex with one Bell ebit.
@proof forall C, S : bb(Q)[i] ; op("tr4")(op("PiV") op("rho00T")(C, S)) = 2 S^2 ; op("tr4")(op("Wv")(2) op("rho00T")(C, S)) = 4 C ; op("tr4")(op("G1") op("rho00T")(C, S)) = 4(1 - C^2) | [D.QB.10.2, D.BT.3.4]
@proof forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (op("tr4")(op("G1") op("rho00T")(C, S)) = 4 S^2 and op("tr4")(op("G1") op("rho00T")(C, S)) = 2 op("tr4")(op("PiV") op("rho00T")(C, S))) ; (op("tr4R")(op("Wv")(2) op("rho00T")(C, S)))^2 + 4 op("tr4R")(op("G1") op("rho00T")(C, S)) = 16 | [D.QB.10.2, D.BT.1.1]
@proof forall C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> op("pTrace2")(op("rho00T")(C, S)) = op("legR")(C, S) ; op("mTr")(op("pTrace2")(op("rho00T")(C, S)) op("pTrace2")(op("rho00T")(C, S))) = 16 - 8 S^4 ; 32 - 2 op("tr2R")(op("pTrace2")(op("rho00T")(C, S)) op("pTrace2")(op("rho00T")(C, S))) = (op("tr4R")(op("G1") op("rho00T")(C, S)))^2 | [D.QB.10.2, D.QB.8.1]
@proof op("tr4R")(op("PiV") op("rho00T")(1, 0)) = 0 ; op("tr4R")(op("Wv")(2) op("rho00T")(1, 0)) = 4 ; op("tr4R")(op("G1") op("rho00T")(1, 0)) = 0 ; op("tr4R")(op("PiV") op("rho00T")(3/5, 4/5)) = 32/25 ; op("tr4R")(op("G1") op("rho00T")(3/5, 4/5)) = 64/25 ; op("tr4R")(op("PiV") op("rho00T")(0, 1)) = 2 ; op("tr4R")(op("G1") op("rho00T")(0, 1)) = 4 | [D.QB.10.2]
@decl Qubiticks.QB10.QB10_kerr_to_graviton_shear_and_tangle

@block D.QB.10.3 | Evanescent Tunneling Shares | Definition | Math
@type op("wPair") : bb(Q)[i] -> bb(Q)[i] ; op("landmark") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(B)
@semantics op("wPair")(eps) := 4 eps (1 - 4 eps) ; op("landmark")(eps, op("muB"), op("gH2"), op("wp")) <=> ((1 - 4 eps) op("muB") = 4 eps) and ((1 - 4 eps) op("gH2") = 1) and (op("gH2") - op("muB") = 1) and (op("wPair")(eps) = op("wp")) and ((1 + op("muB"))^2 op("wp") = op("muB"))
@basis D.BT.1.1
@math The pair weight is four eps times one minus four eps. The landmark predicate records the five landmark identities of one evanescent point: the Beltrami lock, the rapidity normalization, the unit excess, the pair weight and the two-step return.
@phys The pair weight is the two-step pair transfer of the vacuum pole; the landmark predicate is the exact table of the four physical landmarks of the tunneling dispersion.
@decl Qubiticks.QB10.wPair
@decl Qubiticks.QB10.landmark

@block T.QB.10.3 | Tunneling Dispersion, Beltrami Lock and Two-Step Return | Theorem | Math
@stmt forall eps, op("cE"), op("sE"), op("chK"), op("shK") : bb(Q)[i] ; ((op("cE")^2 + op("sE")^2 = 1) and (op("chK")^2 - op("shK")^2 = 1) and (op("cE")^2 = (1 - 4 eps) op("chK")^2)) ==> (op("sE")^2 = 4 eps - (1 - 4 eps) op("shK")^2) ; forall eps, op("chK"), op("shK") : bb(Q)[i] ; ((op("chK")^2 - op("shK")^2 = 1) and ((1 - 4 eps) op("chK")^2 = 1)) ==> ((1 - 4 eps) op("shK")^2 = 4 eps) and (op("shK")^2 = 4 eps op("chK")^2) ; forall eps : bb(Q)[i] ; 1 - 4 op("wPair")(eps) = (1 - 8 eps)^2 ; forall eps, op("muB") : bb(Q)[i] ; ((1 - 4 eps) op("muB") = 4 eps) ==> (((1 - 4 eps)(1 + op("muB")) = 1) and ((1 + op("muB"))^2 op("wPair")(eps) = op("muB"))) ; op("landmark")(0, 0, 1, 0) ; op("landmark")(3/28, 3/4, 7/4, 12/49) ; op("landmark")(1/8, 1, 2, 1/4) ; op("landmark")(2/9, 8, 9, 8/81)
@basis D.QB.10.3, D.BT.1.1
@math Over the symbolic shares the hyperbolic dispersion is exact: the cosine square plus the sine square equal one, the hyperbolic cosine square minus the hyperbolic sine square equal one, and the cosine square equal to one minus four eps times the hyperbolic cosine square imply the sine square equal to four eps minus one minus four eps times the hyperbolic sine square. At the static barrier, the hyperbolic identity and the squared rapidity normalization imply both the Beltrami lock one minus four eps times the hyperbolic sine square equal to four eps and the hyperbolic sine square equal to four eps times the hyperbolic cosine square. The pair weight satisfies the cleared maximum identity one minus four times the pair weight equal to the square of one minus eight eps. From the Beltrami lock both the return normalization one minus four eps times one plus muB equal to one and the return identity one plus muB squared times the pair weight equal to muB follow. The four exact landmarks close by decision: at eps zero the photon with muB zero, gH2 one and wp zero; at eps three twenty-eighths the baryon Born point with muB three quarters, gH2 seven quarters and wp twelve forty-ninths; at eps one eighth the Janus balance with muB one, gH2 two and wp one quarter; and at eps two ninths the Buchdahl point with muB eight, gH2 nine and wp eight eighty-firsts.
@phys The dispersion is the exact hyperbolic evanescent relation; the barrier limit is the static tunneling threshold; the pair weight maximum at one eighth sits at the Janus balance, and the four landmarks are the photon, the baryon Born minimum, the Janus balance and the Buchdahl bound.
@proof forall eps, op("cE"), op("sE"), op("chK"), op("shK") : bb(Q)[i] ; ((op("cE")^2 + op("sE")^2 = 1) and (op("chK")^2 - op("shK")^2 = 1) and (op("cE")^2 = (1 - 4 eps) op("chK")^2)) ==> (op("sE")^2 = 4 eps - (1 - 4 eps) op("shK")^2) | [D.QB.10.3, D.BT.1.1]
@proof forall eps, op("chK"), op("shK") : bb(Q)[i] ; ((op("chK")^2 - op("shK")^2 = 1) and ((1 - 4 eps) op("chK")^2 = 1)) ==> (((1 - 4 eps) op("shK")^2 = 4 eps) and (op("shK")^2 = 4 eps op("chK")^2)) | [D.QB.10.3, D.BT.1.1]
@proof forall eps : bb(Q)[i] ; 1 - 4 op("wPair")(eps) = (1 - 8 eps)^2 | [D.QB.10.3, D.BT.1.1]
@proof forall eps, op("muB") : bb(Q)[i] ; ((1 - 4 eps) op("muB") = 4 eps) ==> (((1 - 4 eps)(1 + op("muB")) = 1) and ((1 + op("muB"))^2 op("wPair")(eps) = op("muB"))) | [D.QB.10.3, D.BT.1.1]
@proof op("landmark")(0, 0, 1, 0) ; op("landmark")(3/28, 3/4, 7/4, 12/49) ; op("landmark")(1/8, 1, 2, 1/4) ; op("landmark")(2/9, 8, 9, 8/81) | [D.QB.10.3, D.BT.1.1]
@decl Qubiticks.QB10.QB10_evanescent_tunneling_and_beltrami_return
-/

end QB10

end Qubiticks