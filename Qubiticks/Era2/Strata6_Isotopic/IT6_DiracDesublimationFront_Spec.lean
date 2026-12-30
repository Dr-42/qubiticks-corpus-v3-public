import Qubiticks.Era2.Strata6_Isotopic.IT5_AbsoluteRelativityDirac_Spec

/-!
Era 2 • Strata 6 (Isotopic) — IT.6 — SPEC: the Dirac desublimation front
and the 8 x 8 unitary front dispersion.

The tier builds the isospin-doublet desublimation coin on the eight-dimensional
Dirac carrier, the directional shift front and the three-dimensional split-step
front, and proves three things exactly.

  * **The unitary desublimation step.**  The coin `C8` squares off the circle
    onto the isospin projector combination `(C_u² + S_u²) P_up + (C_d² + S_d²)
    P_dn`, the shift squares onto `(ck² + sk²) I₈`, the front is exactly
    unitary on the three circles, and the chirality generator's front conserves
    the doubled spin along the front.  All four committed Dirac generators
    satisfy the front hypotheses.

  * **The exact front dispersion.**  The energy cosine reads `2 ck (C_u P_up +
    C_d P_dn)` off the circle, the energy cosine and sine commute and square
    onto four times the front's own unitarity defect, and on the three circles
    the cleared dispersion law `4 sin² E = 4 (S_u² + C_u² sk²) P_up +
    4 (S_d² + C_d² sk²) P_dn` closes exactly — with the photon light-cone and
    the horizon flat-band freeze as corollaries.

  * **The 3D split-step chiral front.**  The three-directional front is unitary
    on the five circles by the one-directional chain, the volume-chirality
    operator identities `A₃ A₂ A₁ B_up = −G₅ P_up` and `A₃ A₂ A₁ B_dn = −G₅ P_dn`
    close exactly, the 3D traces read `4 c₁ c₂ c₃ (C_u + C_d)` and the chiral
    projections read `4 (c₁ c₂ c₃ C_u ∓ s₁ s₂ s₃ S_u)` off the circle, and the
    chiral split is `8 s₁ s₂ s₃ S_u`.

Everything is structural: the coin and shift identities are proved from the
front hypotheses by matrix algebra, never by a sixty-four entry table, and the
trace identities reduce to a constant trace table decided outright.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT6

open Qubiticks

/-! ## A. the desublimation coin, the shift and the front -/

/-- The isospin-doublet desublimation coin
`C8 = (C_u P_up − i S_u B_up) + (C_d P_dn − i S_d B_dn)` on the
eight-dimensional Dirac carrier. -/
def C8 (Cu Su Cd Sd : RatV3) : GMat 8 :=
  mAdd (mAdd (mScale (gOfRat Cu) IT5.PUp)
             (mScale (gNeg (gMul gI (gOfRat Su))) IT5.BUp))
       (mAdd (mScale (gOfRat Cd) IT5.PDn)
             (mScale (gNeg (gMul gI (gOfRat Sd))) IT5.BDn))

/-- The directional shift `shift8(X, ck, sk) = ck I₈ − i sk X`. -/
def shift8 (X : GMat 8) (ck sk : RatV3) : GMat 8 :=
  mSub (mScale (gOfRat ck) IT5.I8m)
       (mScale (gMul gI (gOfRat sk)) X)

/-- The chiral front `frontU(X, ck, sk) = shift8(X) · C8`. -/
def frontU (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3) : GMat 8 :=
  mMul (shift8 X ck sk) (C8 Cu Su Cd Sd)

/-- The cleared energy cosine `twoCosE(U) = U + U†`, division-free. -/
def twoCosE (U : GMat 8) : GMat 8 := mAdd U (dagger U)

/-- The cleared energy sine `twoSinE(U) = (−i)(U − U†)`, division-free. -/
def twoSinE (U : GMat 8) : GMat 8 := mScale (gNeg gI) (mSub U (dagger U))

/-- The three-dimensional split-step front
`U3D = shift8(A₃, c₃, s₃) · shift8(A₂, c₂, s₂) · shift8(A₁, c₁, s₁) · C8`. -/
def U3D (c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3) : GMat 8 :=
  mMul (mMul (mMul (shift8 (IT5.Am 2) c3 s3) (shift8 (IT5.Am 1) c2 s2))
         (shift8 (IT5.Am 0) c1 s1))
       (C8 Cu Su Cd Sd)

/-! ## B. the target matrices -/

/-- The off-circle coin square `(C_u² + S_u²) P_up + (C_d² + S_d²) P_dn`. -/
def coinSq (Cu Su Cd Sd : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat (qAdd (qMul Cu Cu) (qMul Su Su))) IT5.PUp)
       (mScale (gOfRat (qAdd (qMul Cd Cd) (qMul Sd Sd))) IT5.PDn)

/-- The off-circle shift square `(ck² + sk²) I₈`. -/
def shiftSq (ck sk : RatV3) : GMat 8 :=
  mScale (gOfRat (qAdd (qMul ck ck) (qMul sk sk))) IT5.I8m

/-- The energy cosine target `2 (ck C_u) P_up + 2 (ck C_d) P_dn`. -/
def energyCosT (ck Cu Cd : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cu)) IT5.PUp)
       (mScale (gOfRat (qMul (qMul (qOfInt 2) ck) Cd)) IT5.PDn)

/-- The ×4-cleared dispersion target
`4 (S_u² + C_u² sk²) P_up + 4 (S_d² + C_d² sk²) P_dn`. -/
def dispTarget (Su Cu sk Cd Sd : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul Su Su) (qMul (qMul Cu Cu) (qMul sk sk))))) IT5.PUp)
       (mScale (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul Sd Sd) (qMul (qMul Cd Cd) (qMul sk sk))))) IT5.PDn)

/-- The front hypotheses on a generator `X`: Hermitian, involutive, commuting
with both isospin projectors and anticommuting with both mass insertions. -/
def frontHyp (X : GMat 8) : Prop :=
  mEq (dagger X) X ∧
  mEq (mMul X X) IT5.I8m ∧
  mEq (mMul X IT5.PUp) (mMul IT5.PUp X) ∧
  mEq (mMul X IT5.PDn) (mMul IT5.PDn X) ∧
  mEq (IT5.acm8 X IT5.BUp) (mZero 8) ∧
  mEq (IT5.acm8 X IT5.BDn) (mZero 8)

/-! ## C. the three statements -/

/-- The unitary desublimation step: the coin squares onto the projector
combination off the circle in both orders, the shift squares onto the circle
share, the front is exactly unitary on the three circles, the chirality front
conserves the doubled spin, and all four committed Dirac generators satisfy
the front hypotheses. -/
def IT6_unitary_desublimation_step_stmt : Prop :=
  (∀ (X : GMat 8) (Cu Su Cd Sd : RatV3), frontHyp X →
    mEq (mMul (C8 Cu Su Cd Sd) (dagger (C8 Cu Su Cd Sd)))
        (coinSq Cu Su Cd Sd) ∧
    mEq (mMul (dagger (C8 Cu Su Cd Sd)) (C8 Cu Su Cd Sd))
        (coinSq Cu Su Cd Sd)) ∧
  (∀ (X : GMat 8) (ck sk : RatV3), frontHyp X →
    mEq (mMul (shift8 X ck sk) (dagger (shift8 X ck sk))) (shiftSq ck sk)) ∧
  (∀ (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3), frontHyp X →
    qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne →
    qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne →
    qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne →
    mEq (mMul (frontU X ck sk Cu Su Cd Sd)
          (dagger (frontU X ck sk Cu Su Cd Sd))) IT5.I8m ∧
    mEq (mMul (dagger (frontU X ck sk Cu Su Cd Sd))
          (frontU X ck sk Cu Su Cd Sd)) IT5.I8m) ∧
  (∀ ck sk Cu Su Cd Sd : RatV3,
    mEq (IT5.cmm8 (IT5.S2m 2) (frontU IT5.G5m ck sk Cu Su Cd Sd))
        (mZero 8)) ∧
  (frontHyp (IT5.Am 0) ∧ frontHyp (IT5.Am 1) ∧ frontHyp (IT5.Am 2) ∧
   frontHyp IT5.G5m)

/-- The exact front dispersion: off the circle the energy cosine reads
`2 ck (C_u P_up + C_d P_dn)`, the energy cosine and sine commute and their
squares sum to four times the front's own unitarity defect; on the three
circles the ×4-cleared dispersion law closes for the energy sine and for the
complement of the energy cosine square, with the photon light-cone and the
horizon flat-band freeze as corollaries. -/
def IT6_exact_front_dispersion_stmt : Prop :=
  (∀ (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3), frontHyp X →
    mEq (twoCosE (frontU X ck sk Cu Su Cd Sd))
        (energyCosT ck Cu Cd)) ∧
  (∀ (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3), frontHyp X →
    mEq (IT5.cmm8 (twoCosE (frontU X ck sk Cu Su Cd Sd))
          (twoSinE (frontU X ck sk Cu Su Cd Sd))) (mZero 8) ∧
    mEq (mAdd (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
                   (twoCosE (frontU X ck sk Cu Su Cd Sd)))
            (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
                  (twoSinE (frontU X ck sk Cu Su Cd Sd))))
         (mScale (gOfRat (qOfInt 4))
           (mMul (frontU X ck sk Cu Su Cd Sd)
                 (dagger (frontU X ck sk Cu Su Cd Sd))))) ∧
  (∀ (X : GMat 8) (ck sk Cu Su Cd Sd : RatV3), frontHyp X →
    qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne →
    qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne →
    qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne →
    mEq (mMul (twoSinE (frontU X ck sk Cu Su Cd Sd))
              (twoSinE (frontU X ck sk Cu Su Cd Sd)))
         (dispTarget Su Cu sk Cd Sd) ∧
    mEq (mSub (mScale (gOfRat (qOfInt 4)) IT5.I8m)
            (mMul (twoCosE (frontU X ck sk Cu Su Cd Sd))
                  (twoCosE (frontU X ck sk Cu Su Cd Sd))))
         (dispTarget Su Cu sk Cd Sd)) ∧
  (∀ (X : GMat 8) (ck sk : RatV3), frontHyp X →
    qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne →
    mEq (mMul (twoSinE (frontU X ck sk (qOfInt 1) qZero (qOfInt 1) qZero))
              (twoSinE (frontU X ck sk (qOfInt 1) qZero (qOfInt 1) qZero)))
         (mScale (gOfRat (qMul (qOfInt 4) (qMul sk sk))) IT5.I8m)) ∧
  (∀ (X : GMat 8) (ck sk : RatV3), frontHyp X →
    qEq (qAdd (qMul ck ck) (qMul sk sk)) qOne →
    mEq (twoCosE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1)))
        (mZero 8) ∧
    mEq (mMul (twoSinE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1)))
              (twoSinE (frontU X ck sk qZero (qOfInt 1) qZero (qOfInt 1))))
         (mScale (gOfRat (qOfInt 4)) IT5.I8m))

/-- The 3D split-step chiral front: unitarity on the five circles, the
volume-chirality operator identities, the off-circle 3D traces and the chiral
split. -/
def IT6_3d_split_step_chiral_front_stmt : Prop :=
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    qEq (qAdd (qMul c1 c1) (qMul s1 s1)) qOne →
    qEq (qAdd (qMul c2 c2) (qMul s2 s2)) qOne →
    qEq (qAdd (qMul c3 c3) (qMul s3 s3)) qOne →
    qEq (qAdd (qMul Cu Cu) (qMul Su Su)) qOne →
    qEq (qAdd (qMul Cd Cd) (qMul Sd Sd)) qOne →
    mEq (mMul (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
          (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))) IT5.I8m) ∧
  (mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BUp))
       (mScale (gNeg gOne) (mMul IT5.G5m IT5.PUp)) ∧
   mEq (mMul (mMul (IT5.Am 2) (IT5.Am 1)) (mMul (IT5.Am 0) IT5.BDn))
       (mScale (gNeg gOne) (mMul IT5.G5m IT5.PDn))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (mTr (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))
        (gOfRat (qMul (qOfInt 4)
          (qMul (qMul (qMul c1 c2) c3) (qAdd Cu Cd))))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (mTr (mMul (mMul IT5.PLm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PUp))
        (gOfRat (qMul (qOfInt 4)
          (qSub (qMul (qMul (qMul c1 c2) c3) Cu)
                (qMul (qMul (qMul s1 s2) s3) Su))))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (mTr (mMul (mMul IT5.PRm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PUp))
        (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul (qMul (qMul c1 c2) c3) Cu)
                (qMul (qMul (qMul s1 s2) s3) Su))))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (mTr (mMul (mMul IT5.PLm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PDn))
        (gOfRat (qMul (qOfInt 4)
          (qSub (qMul (qMul (qMul c1 c2) c3) Cd)
                (qMul (qMul (qMul s1 s2) s3) Sd))))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (mTr (mMul (mMul IT5.PRm
            (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                  (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
          IT5.PDn))
        (gOfRat (qMul (qOfInt 4)
          (qAdd (qMul (qMul (qMul c1 c2) c3) Cd)
                (qMul (qMul (qMul s1 s2) s3) Sd))))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (gSub
          (mTr (mMul (mMul IT5.PRm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PUp))
          (mTr (mMul (mMul IT5.PLm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PUp)))
        (gOfRat (qMul (qOfInt 8)
          (qMul (qMul (qMul s1 s2) s3) Su)))) ∧
  (∀ c1 s1 c2 s2 c3 s3 Cu Su Cd Sd : RatV3,
    gEq (gSub
          (mTr (mMul (mMul IT5.PRm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PDn))
          (mTr (mMul (mMul IT5.PLm
                  (mAdd (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd)
                        (dagger (U3D c1 s1 c2 s2 c3 s3 Cu Su Cd Sd))))
                IT5.PDn)))
        (gOfRat (qMul (qOfInt 8)
          (qMul (qMul (qMul s1 s2) s3) Sd))))

/-! ## D. the block cards

@block D.IT.6.1 | Desublimation Coin, Shift and Front Operators | Definition | Math
@type op("C8") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8) ; op("shift8") : op("Mat")(8) times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8) ; op("frontU") : op("Mat")(8) times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8) ; op("twoCosE"), op("twoSinE") : op("Mat")(8) -> op("Mat")(8) ; op("U3D") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8) ; op("coinSq") : bb(Q)[i]^4 -> op("Mat")(8) ; op("shiftSq") : bb(Q)[i]^2 -> op("Mat")(8) ; op("energyCosT") : bb(Q)[i]^3 -> op("Mat")(8) ; op("dispTarget") : bb(Q)[i]^5 -> op("Mat")(8) ; op("frontHyp") : op("Mat")(8)
@semantics op("C8")(C_u, S_u, C_d, S_d) := (C_u op("PUp") - i S_u op("BUp")) + (C_d op("PDn") - i S_d op("BDn")) ; op("shift8")(X, c_k, s_k) := c_k I_8 - i s_k X ; op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) := op("shift8")(X, c_k, s_k) op("C8")(C_u, S_u, C_d, S_d) ; op("twoCosE")(U) := U + U^dagger ; op("twoSinE")(U) := (-i) (U - U^dagger) ; op("U3D")(c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d) := op("shift8")(op("Am")(3), c_3, s_3) op("shift8")(op("Am")(2), c_2, s_2) op("shift8")(op("Am")(1), c_1, s_1) op("C8")(C_u, S_u, C_d, S_d) ; op("coinSq")(C_u, S_u, C_d, S_d) := (C_u^2 + S_u^2) op("PUp") + (C_d^2 + S_d^2) op("PDn") ; op("shiftSq")(c_k, s_k) := (c_k^2 + s_k^2) I_8 ; op("energyCosT")(c_k, C_u, C_d) := 2 (c_k C_u) op("PUp") + 2 (c_k C_d) op("PDn") ; op("dispTarget")(S_u, C_u, s_k, C_d, S_d) := 4 (S_u^2 + C_u^2 s_k^2) op("PUp") + 4 (S_d^2 + C_d^2 s_k^2) op("PDn") ; op("frontHyp")(X) := (X^dagger = X) and (X^2 = I_8) and (X op("PUp") = op("PUp") X) and (X op("PDn") = op("PDn") X) and ({X, op("BUp")} = 0) and ({X, op("BDn")} = 0)
@basis D.IT.5.1, D.QB.2.1, D.BT.3.3
@math The desublimation coin is the isospin-doublet combination of the two projectors and the two mass insertions with exact Gaussian shares; the shift is the directional front along a Dirac generator; the front is the shift composed with the coin. The energy cosine and sine are the cleared Hermitian pair of a front, division-free. The target matrices carry the off-circle coin square, the off-circle shift square, the energy cosine target and the four-times-cleared dispersion target. The front hypothesis collects Hermiticity, involution, projector commutation and mass-insertion anticommutation.
@phys The desublimation front is the exact isospin rotation of the Dirac carrier: the coin moves each doublet component into its mass-inserted partner, and the shift moves it along the chirality direction, so the composed front is the unitary desublimation step of the tier.
@decl Qubiticks.IT6.C8
@decl Qubiticks.IT6.shift8
@decl Qubiticks.IT6.frontU
@decl Qubiticks.IT6.coinSq
@decl Qubiticks.IT6.shiftSq
@decl Qubiticks.IT6.frontHyp

@block T.IT.6.1 | Unitary Desublimation Step | Theorem | Math
@stmt forall X : op("Mat")(8), forall C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> (op("C8")(C_u, S_u, C_d, S_d) op("dagger")(op("C8")(C_u, S_u, C_d, S_d)) = op("coinSq")(C_u, S_u, C_d, S_d) and op("dagger")(op("C8")(C_u, S_u, C_d, S_d)) op("C8")(C_u, S_u, C_d, S_d) = op("coinSq")(C_u, S_u, C_d, S_d)) ; forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> op("shift8")(X, c_k, s_k) op("dagger")(op("shift8")(X, c_k, s_k)) = op("shiftSq")(c_k, s_k) ; forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> ((c_k^2 + s_k^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> (op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("I8") and op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) = op("I8")) ; forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("cmm8")(op("S2")(3), op("frontU")(op("G5"), c_k, s_k, C_u, S_u, C_d, S_d)) = op("mZero")(8) ; op("frontHyp")(op("Am")(1)) ; op("frontHyp")(op("Am")(2)) ; op("frontHyp")(op("Am")(3)) ; op("frontHyp")(op("G5"))
@basis D.IT.6.1, D.IT.5.1
@math Under the front hypotheses the coin squares off the circle onto the projector combination in both orders, the shift squares onto the circle share, the front is exactly unitary on the three circles in both orders, and the chirality front conserves the doubled spin along the front. All four committed Dirac generators satisfy the front hypotheses.
@phys The desublimation step is unitary exactly when the three circles close, so the front preserves the Dirac inner product on the physical shell, and the spin projection along the front direction is conserved for the chirality generator.
@proof forall X : op("Mat")(8), forall C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> (op("C8")(C_u, S_u, C_d, S_d) op("dagger")(op("C8")(C_u, S_u, C_d, S_d)) = op("coinSq")(C_u, S_u, C_d, S_d) and op("dagger")(op("C8")(C_u, S_u, C_d, S_d)) op("C8")(C_u, S_u, C_d, S_d) = op("coinSq")(C_u, S_u, C_d, S_d)) | [D.IT.6.1, D.BT.3.3]
@proof forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> op("shift8")(X, c_k, s_k) op("dagger")(op("shift8")(X, c_k, s_k)) = op("shiftSq")(c_k, s_k) | [D.IT.6.1]
@proof forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> ((c_k^2 + s_k^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> (op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("I8") and op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) = op("I8")) | [D.IT.6.1, D.BT.3.4]
@proof forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("cmm8")(op("S2")(3), op("frontU")(op("G5"), c_k, s_k, C_u, S_u, C_d, S_d)) = op("mZero")(8) | [D.IT.6.1, D.IT.5.1]
@proof op("frontHyp")(op("Am")(1)) ; op("frontHyp")(op("Am")(2)) ; op("frontHyp")(op("Am")(3)) ; op("frontHyp")(op("G5")) | [D.IT.5.1]
@decl Qubiticks.IT6.IT6_unitary_desublimation_step

@block D.IT.6.2 | Cleared Energy Cosine, Energy Sine and Dispersion Target | Definition | Math
@type op("twoCosE"), op("twoSinE") : op("Mat")(8) -> op("Mat")(8) ; op("energyCosT") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8) ; op("dispTarget") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8)
@semantics op("twoCosE")(U) := U + U^dagger ; op("twoSinE")(U) := (-i) (U - U^dagger) ; op("energyCosT")(c_k, C_u, C_d) := 2 (c_k C_u) op("PUp") + 2 (c_k C_d) op("PDn") ; op("dispTarget")(S_u, C_u, s_k, C_d, S_d) := 4 (S_u^2 + C_u^2 s_k^2) op("PUp") + 4 (S_d^2 + C_d^2 s_k^2) op("PDn")
@basis D.IT.6.1, D.IT.5.1
@math The energy cosine and the energy sine are the cleared Hermitian pair of a front, both division-free, and the two target matrices carry the off-circle energy cosine and the four-times-cleared dispersion law of the tier.
@phys The dispersion relation is read as an operator identity on the Dirac carrier, so the energy of the front is exact rather than approximated, and the cleared form keeps every factor as a literal integer multiplier.
@decl Qubiticks.IT6.twoCosE
@decl Qubiticks.IT6.twoSinE
@decl Qubiticks.IT6.energyCosT
@decl Qubiticks.IT6.dispTarget

@block T.IT.6.2 | Exact Front Dispersion | Theorem | Math
@stmt forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("energyCosT")(c_k, C_u, C_d) ; forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> (op("cmm8")(op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)), op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d))) = op("mZero")(8) and op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) + op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = 4 op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) ; forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> ((c_k^2 + s_k^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> (op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("dispTarget")(S_u, C_u, s_k, C_d, S_d) and 4 op("I8") - op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("dispTarget")(S_u, C_u, s_k, C_d, S_d)) ; forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> (c_k^2 + s_k^2 = 1) ==> op("twoSinE")(op("frontU")(X, c_k, s_k, 1, 0, 1, 0)) op("twoSinE")(op("frontU")(X, c_k, s_k, 1, 0, 1, 0)) = 4 s_k^2 op("I8") ; forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> (c_k^2 + s_k^2 = 1) ==> (op("twoCosE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) = op("mZero")(8) and op("twoSinE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) op("twoSinE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) = 4 op("I8"))
@basis D.IT.6.2, D.IT.6.1, D.IT.5.1
@math Off the circle the energy cosine reads twice the circle share times the isospin masses, the energy cosine and sine commute, and their squares sum to four times the front's own unitarity defect. On the three circles the four-times-cleared dispersion law closes for the energy sine square and for the complement of the energy cosine square, and the two corollaries read the photon light cone and the horizon flat band freeze.
@phys The front dispersion is the operator form of the tier's energy relation: the photon moves on the light cone with the sine square proportional to the circle share, and the horizon freezes the band with the energy cosine vanishing and the sine square maximal, independent of the circle point.
@proof forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("energyCosT")(c_k, C_u, C_d) | [D.IT.6.2, D.IT.6.1]
@proof forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> (op("cmm8")(op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)), op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d))) = op("mZero")(8) and op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) + op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = 4 op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d) op("dagger")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d))) | [D.IT.6.1, D.BT.3.4]
@proof forall X : op("Mat")(8), forall c_k, s_k, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("frontHyp")(X) ==> ((c_k^2 + s_k^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> (op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoSinE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("dispTarget")(S_u, C_u, s_k, C_d, S_d) and 4 op("I8") - op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) op("twoCosE")(op("frontU")(X, c_k, s_k, C_u, S_u, C_d, S_d)) = op("dispTarget")(S_u, C_u, s_k, C_d, S_d)) | [D.IT.6.2, D.BT.3.4]
@proof forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> (c_k^2 + s_k^2 = 1) ==> op("twoSinE")(op("frontU")(X, c_k, s_k, 1, 0, 1, 0)) op("twoSinE")(op("frontU")(X, c_k, s_k, 1, 0, 1, 0)) = 4 s_k^2 op("I8") ; forall X : op("Mat")(8), forall c_k, s_k : bb(Q)[i] ; op("frontHyp")(X) ==> (c_k^2 + s_k^2 = 1) ==> (op("twoCosE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) = op("mZero")(8) and op("twoSinE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) op("twoSinE")(op("frontU")(X, c_k, s_k, 0, 1, 0, 1)) = 4 op("I8")) | [D.IT.6.1, D.QB.2.1]
@decl Qubiticks.IT6.IT6_exact_front_dispersion

@block D.IT.6.3 | Three-Dimensional Split-Step Front | Definition | Math
@type op("U3D") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(8)
@semantics op("U3D")(c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d) := op("shift8")(op("Am")(3), c_3, s_3) op("shift8")(op("Am")(2), c_2, s_2) op("shift8")(op("Am")(1), c_1, s_1) op("C8")(C_u, S_u, C_d, S_d)
@basis D.IT.6.1, D.IT.5.1
@math The three-dimensional split-step front composes the three directional shifts along the committed Dirac generators with the desublimation coin, one shift per spatial direction, so the full front is the product of three unitary steps and the coin.
@phys The split-step front is the three-dimensional desublimation sweep: each direction moves the doublet along its own chirality axis, and the composed front carries the full spatial holonomy of the tier.
@decl Qubiticks.IT6.U3D

@block T.IT.6.3 | 3D Front Unitarity, Volume Chirality and Chiral Traces | Theorem | Math
@stmt forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; ((c_1^2 + s_1^2 = 1) and (c_2^2 + s_2^2 = 1) and (c_3^2 + s_3^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> op("U3D") op("U3D")^dagger = op("I8") ; op("Am")(3) op("Am")(2) op("Am")(1) op("BUp") = -1 op("G5") op("PUp") ; op("Am")(3) op("Am")(2) op("Am")(1) op("BDn") = -1 op("G5") op("PDn") ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("U3D")) = 4 c_1 c_2 c_3 (C_u + C_d) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PUp")) = 4 (c_1 c_2 c_3 C_u - s_1 s_2 s_3 S_u) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PUp")) = 4 (c_1 c_2 c_3 C_u + s_1 s_2 s_3 S_u) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PDn")) = 4 (c_1 c_2 c_3 C_d - s_1 s_2 s_3 S_d) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PDn")) = 4 (c_1 c_2 c_3 C_d + s_1 s_2 s_3 S_d) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PUp")) - op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PUp")) = 8 s_1 s_2 s_3 S_u ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PDn")) - op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PDn")) = 8 s_1 s_2 s_3 S_d
@basis D.IT.6.3, D.IT.6.1, D.IT.5.1
@math On the five circles the three-dimensional front is unitary by the one-directional chain. The volume-chirality operator identities close exactly: the triple product of the three generators against either mass insertion is minus the chirality generator against the matching projector. Off the circle the front trace reads four times the product of the three circle shares times the mass sum, the chiral projections read four times the mass term minus or plus the sine term, and the chiral split is eight times the sine product.
@phys The split-step front is the three-dimensional desublimation sweep: its trace is the coherent sum of the three direction shares, the chiral projections separate the sine response of each doublet, and the chiral split is the exact handedness read of the sweep.
@proof forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; ((c_1^2 + s_1^2 = 1) and (c_2^2 + s_2^2 = 1) and (c_3^2 + s_3^2 = 1) and (C_u^2 + S_u^2 = 1) and (C_d^2 + S_d^2 = 1)) ==> op("U3D") op("U3D")^dagger = op("I8") | [D.IT.6.3, D.IT.6.1]
@proof op("Am")(3) op("Am")(2) op("Am")(1) op("BUp") = -1 op("G5") op("PUp") ; op("Am")(3) op("Am")(2) op("Am")(1) op("BDn") = -1 op("G5") op("PDn") | [D.IT.5.1, D.BT.3.3]
@proof forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("U3D")) = 4 c_1 c_2 c_3 (C_u + C_d) | [D.IT.6.3]
@proof forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PUp")) = 4 (c_1 c_2 c_3 C_u - s_1 s_2 s_3 S_u) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PUp")) = 4 (c_1 c_2 c_3 C_u + s_1 s_2 s_3 S_u) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PDn")) = 4 (c_1 c_2 c_3 C_d - s_1 s_2 s_3 S_d) ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PDn")) = 4 (c_1 c_2 c_3 C_d + s_1 s_2 s_3 S_d) | [D.IT.6.1, D.BT.3.4]
@proof forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PUp")) - op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PUp")) = 8 s_1 s_2 s_3 S_u ; forall c_1, s_1, c_2, s_2, c_3, s_3, C_u, S_u, C_d, S_d : bb(Q)[i] ; op("mTr")(op("PR") op("U3D") + op("U3D")^dagger op("PDn")) - op("mTr")(op("PL") op("U3D") + op("U3D")^dagger op("PDn")) = 8 s_1 s_2 s_3 S_d | [D.IT.6.3]
@decl Qubiticks.IT6.IT6_3d_split_step_chiral_front
-/

end IT6

end Qubiticks