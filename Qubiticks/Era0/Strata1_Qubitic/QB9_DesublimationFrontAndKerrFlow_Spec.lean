import Qubiticks.Era0.Strata1_Qubitic.QB8_UnifiedRungRotation_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.9 — SPEC: the desublimation front and the
Kerr velocity flow.

The integer Bell-basis matrix and its two universal coin decompositions
against the committed Janus rotations, the exact four-regime Kerr velocity
sign law read from the lapse split, and the compact-star boundary arithmetic
between the baryon dissolution compactness and the Buchdahl bound.

Everything is exact rational arithmetic: the Bell coins are closed 4 x 4
decisions plus universal entrywise polynomial identities over the exact
rational shares, and the Kerr and compact-star statements are pure share
algebra with concrete rational witnesses. No measured value enters anywhere.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB9

open Qubiticks

/-! ## A. the Bell-basis desublimation coins -/

/-- The integer Bell-basis matrix `B2`, whose columns are the unnormalized
Bell states `|Φ+⟩, |Φ−⟩, |Ψ+⟩, |Ψ−⟩` in the computational basis
`(00, 01, 10, 11)`: the rows are `(1, 1, 0, 0)`, `(0, 0, 1, 1)`,
`(0, 0, 1, −1)` and `(1, −1, 0, 0)`. -/
def B2 : Mat4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOne
    else if i.val = 0 ∧ j.val = 1 then gOne
    else if i.val = 1 ∧ j.val = 2 then gOne
    else if i.val = 1 ∧ j.val = 3 then gOne
    else if i.val = 2 ∧ j.val = 2 then gOne
    else if i.val = 2 ∧ j.val = 3 then gNeg gOne
    else if i.val = 3 ∧ j.val = 0 then gOne
    else if i.val = 3 ∧ j.val = 1 then gNeg gOne
    else gZero

/-- The triplet separation `B2ᵀ · Π_R · B2 = diag(2, 2, 2, 0)`: the three
symmetric Bell states carry the reflection share two each, the singlet none. -/
def bellTripletSep : Mat4 :=
  fun i j =>
    if i = j then
      if i.val = 3 then gZero else gOfRat qTwo
    else gZero

/-- The singlet separation `B2ᵀ · Π_V · B2 = diag(0, 0, 0, 2)`: only the
antisymmetric singlet `|Ψ−⟩` carries the vector share two. -/
def bellSingletSep : Mat4 :=
  fun i j =>
    if i = j then
      if i.val = 3 then gOfRat qTwo else gZero
    else gZero

/-- The universal `J₁` coin: `B2ᵀ · U_J1(C, S) · B2` has rows
`(2, 0, 0, 0)`, `(0, 2C, 0, 2S)`, `(0, 0, 2, 0)` and `(0, −2S, 0, 2C)`,
a literal 2 x 2 real rotation coin on the
mixed pair `{|Φ−⟩, |Ψ−⟩}` of the second and fourth columns. -/
def bellJCoins (C S : RatV3) : Mat4 :=
  fun i j =>
    if i = j ∧ i.val = 0 then gOfRat qTwo
    else if i.val = 1 ∧ j.val = 1 then gMul (gOfRat qTwo) (gOfRat C)
    else if i.val = 1 ∧ j.val = 3 then gMul (gOfRat qTwo) (gOfRat S)
    else if i = j ∧ i.val = 2 then gOfRat qTwo
    else if i.val = 3 ∧ j.val = 1 then gNeg (gMul (gOfRat qTwo) (gOfRat S))
    else if i = j ∧ i.val = 3 then gMul (gOfRat qTwo) (gOfRat C)
    else gZero

/-- The universal `K₃` coin: `B2ᵀ · U_K3(C, S) · B2` has rows
`(2, 0, 0, 0)`, `(0, 2, 0, 0)`, `(0, 0, 2C, 2iS)` and `(0, 0, 2iS, 2C)`,
a literal 2 x 2 complex unitary coin on `{|Ψ+⟩, |Ψ−⟩}`. -/
def bellKCoins (C S : RatV3) : Mat4 :=
  fun i j =>
    if i = j ∧ i.val = 0 then gOfRat qTwo
    else if i = j ∧ i.val = 1 then gOfRat qTwo
    else if i.val = 2 ∧ j.val = 2 then gMul (gOfRat qTwo) (gOfRat C)
    else if i.val = 2 ∧ j.val = 3 then
      gMul (gOfRat qTwo) (gMul gI (gOfRat S))
    else if i.val = 3 ∧ j.val = 2 then
      gMul (gOfRat qTwo) (gMul gI (gOfRat S))
    else if i = j ∧ i.val = 3 then gMul (gOfRat qTwo) (gOfRat C)
    else gZero

/-! ## B. the Kerr ergoregion velocity flow -/

/-- The plus velocity `v_P = s + N` of the two-leg Kerr radar. -/
def vP (N s : RatV3) : RatV3 := qAdd s N

/-- The minus velocity `v_M = s − N` of the two-leg Kerr radar. -/
def vM (N s : RatV3) : RatV3 := qSub s N

/-! ## C. the compact-star boundaries -/

/-- The first-order cosine sum `cosSum 1 x = 1 − x²/2`, the strict lower
bound on `cos(x)` on the open interval `(0, 2)`. -/
def qb9CosSum1 (x : RatV3) : RatV3 := qSub qOne (qMul qHalf (qMul x x))

/-- The rational upper angle `x_hi = 21/40 − δ` used for the four Zone-I
fermions, since `π/6 < 315/600 = 21/40`. -/
def xHi (delta : RatV3) : RatV3 := qSub (⟨21, 40, by decide⟩ : RatV3) delta

/-- The electron defect `δ = 2/9`. -/
def deltaE : RatV3 := ⟨2, 9, by decide⟩

/-- The neutrino defect `δ = 1/8`. -/
def deltaNu : RatV3 := ⟨1, 8, by decide⟩

/-- The down-quark defect `δ = 1/9`. -/
def deltaD : RatV3 := ⟨1, 9, by decide⟩

/-- The up-quark defect `δ = 2/27`. -/
def deltaU : RatV3 := ⟨2, 27, by decide⟩

/-! ## D. the three statements -/

/-- The Bell-basis desublimation coins: `B2` is orthogonal up to the
integer two on both sides, separates the triplet from the singlet against
the two projectors, and the two committed Janus rotations collapse onto
literal 2 x 2 coins universally over the shares `C, S`, off the circle
as well as on it. -/
def QB9_bell_basis_desublimation_coins_stmt : Prop :=
  (mEq (mMul (dagger B2) B2) (mScale (gOfRat qTwo) (mOne 4))) ∧
  (mEq (mMul B2 (dagger B2)) (mScale (gOfRat qTwo) (mOne 4))) ∧
  (mEq (mMul (dagger B2) (mMul PiR B2)) bellTripletSep) ∧
  (mEq (mMul (dagger B2) (mMul PiV B2)) bellSingletSep) ∧
  (∀ C S : RatV3,
    mEq (mMul (dagger B2) (mMul (QB8.U_J1 C S) B2)) (bellJCoins C S)) ∧
  (∀ C S : RatV3,
    mEq (mMul (dagger B2) (mMul (QB8.U_K3 C S) B2)) (bellKCoins C S))

/-- The Kerr ergoregion velocity flow: the two velocities sum to `2s`,
differ by `2N` and multiply to `s² − N²`; under the lapse split
`N² = Ω² + s²` the product is `−Ω²`, and under `Ω² = 1 − 4ε` it is
`4ε − 1`; under the two-leg radar relations the leg products read `dL`
against the negated velocities and the sum and difference of the legs read
`2N·dL` and `2s·dL` against the negated product; and the four exact regime
witnesses — exterior, ergosphere, ergoregion and Kerr horizon — close the
sign law with their rational values. -/
def QB9_kerr_ergoregion_velocity_flow_stmt : Prop :=
  (∀ N s : RatV3,
    qEq (qAdd (vP N s) (vM N s)) (qMul (qOfInt 2) s) ∧
    qEq (qSub (vP N s) (vM N s)) (qMul (qOfInt 2) N) ∧
    qEq (qMul (vP N s) (vM N s)) (qSub (qMul s s) (qMul N N))) ∧
  (∀ N s Om2 eps : RatV3,
    qEq (qMul N N) (qAdd Om2 (qMul s s)) →
    qEq (qMul (vP N s) (vM N s)) (qNeg Om2)) ∧
  (∀ N s Om2 eps : RatV3,
    qEq (qMul N N) (qAdd Om2 (qMul s s)) →
    qEq Om2 (qSub qOne (qMul (qOfInt 4) eps)) →
    qEq (qMul (vP N s) (vM N s)) (qSub (qMul (qOfInt 4) eps) qOne)) ∧
  (∀ N s dtP dtM dL : RatV3,
    qEq (qMul dtP (qSub N s)) dL →
    qEq (qMul dtM (qAdd N s)) dL →
    (qEq (qMul dtP (qNeg (vM N s))) dL ∧
     qEq (qMul dtM (vP N s)) dL ∧
     qEq (qMul (qAdd dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
         (qMul (qOfInt 2) (qMul N dL)) ∧
     qEq (qMul (qSub dtP dtM) (qNeg (qMul (vP N s) (vM N s))))
         (qMul (qOfInt 2) (qMul s dL)))) ∧
  (qEq (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
      (⟨8, 5, by decide⟩ : RatV3) ∧
   qEq (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
      (⟨-2, 5, by decide⟩ : RatV3) ∧
   qEq (qMul (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
        (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)))
      (⟨-16, 25, by decide⟩ : RatV3) ∧
   qLt qZero (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)) ∧
   qLt (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3)) qZero ∧
   qLt (qMul (vP (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))
        (vM (qOfInt 1) (⟨3, 5, by decide⟩ : RatV3))) qZero ∧
   qEq (qSub (qMul (qOfInt 1) (qOfInt 1))
        (qMul (⟨3, 5, by decide⟩ : RatV3) (⟨3, 5, by decide⟩ : RatV3)))
      (qSub qOne (qMul (qOfInt 4) (⟨9, 100, by decide⟩ : RatV3)))) ∧
  (qEq (vP (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)) qOne ∧
   qEq (vM (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)) qZero ∧
   qEq (qMul (vP (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))
        (vM (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))) qZero ∧
   qEq (qSub (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3))
        (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)))
      (qSub qOne (qMul (qOfInt 4) (⟨1, 4, by decide⟩ : RatV3)))) ∧
  (qEq (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
      (⟨7, 5, by decide⟩ : RatV3) ∧
   qEq (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
      (⟨1, 5, by decide⟩ : RatV3) ∧
   qEq (qMul (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
        (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))
      (⟨7, 25, by decide⟩ : RatV3) ∧
   qLt qZero (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)) ∧
   qLt qZero (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)) ∧
   qLt qZero (qMul (vP (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
        (vM (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))) ∧
   qEq (qSub (qMul (⟨3, 5, by decide⟩ : RatV3) (⟨3, 5, by decide⟩ : RatV3))
        (qMul (⟨4, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))
      (qSub qOne (qMul (qOfInt 4) (⟨8, 25, by decide⟩ : RatV3)))) ∧
  (qEq (vP qZero (⟨1, 2, by decide⟩ : RatV3))
      (⟨1, 2, by decide⟩ : RatV3) ∧
   qEq (vM qZero (⟨1, 2, by decide⟩ : RatV3))
      (⟨1, 2, by decide⟩ : RatV3) ∧
   qEq (qMul (vP qZero (⟨1, 2, by decide⟩ : RatV3))
        (vM qZero (⟨1, 2, by decide⟩ : RatV3)))
      (⟨1, 4, by decide⟩ : RatV3) ∧
   qLt qZero (vP qZero (⟨1, 2, by decide⟩ : RatV3)) ∧
   qLt qZero (vM qZero (⟨1, 2, by decide⟩ : RatV3)) ∧
   qLt qZero (qMul (vP qZero (⟨1, 2, by decide⟩ : RatV3))
        (vM qZero (⟨1, 2, by decide⟩ : RatV3))) ∧
   qEq (qSub (qMul qZero qZero)
        (qMul (⟨1, 2, by decide⟩ : RatV3) (⟨1, 2, by decide⟩ : RatV3)))
      (qSub qOne (qMul (qOfInt 4) (⟨5, 16, by decide⟩ : RatV3))))

/-- The compact-star two boundaries: the baryon dissolution compactness
`1/4 − 3/28 = 1/7` clears to `4·(1/7) = 4/7` and sits strictly below the
Buchdahl bound `8/9`, while the complementary boundary `1/4 − 2/9 = 1/36`
closes exactly at `1 − 4·(1/36) = 8/9`; and all four Zone-I fermions clear
the Buchdahl bound at their rational upper angles, `1 − (109/360)²/2`,
`1 − (2/5)²/2 = 23/25`, `1 − (149/360)²/2` and `1 − (487/1080)²/2`, each
strictly above `8/9`, together with the universal guard `1 − (47/100)²/2`. -/
def QB9_compact_star_two_boundaries_stmt : Prop :=
  (qEq (qSub (⟨1, 4, by decide⟩ : RatV3) (⟨3, 28, by decide⟩ : RatV3))
      (⟨1, 7, by decide⟩ : RatV3) ∧
   qEq (qMul (qOfInt 4) (⟨1, 7, by decide⟩ : RatV3))
      (⟨4, 7, by decide⟩ : RatV3) ∧
   qLt (⟨4, 7, by decide⟩ : RatV3) (⟨8, 9, by decide⟩ : RatV3) ∧
   qEq (qSub (⟨1, 4, by decide⟩ : RatV3) (⟨2, 9, by decide⟩ : RatV3))
      (⟨1, 36, by decide⟩ : RatV3) ∧
   qEq (qSub qOne (qMul (qOfInt 4) (⟨1, 36, by decide⟩ : RatV3)))
      (⟨8, 9, by decide⟩ : RatV3)) ∧
  (qEq (xHi deltaE) (⟨109, 360, by decide⟩ : RatV3) ∧
   qEq (xHi deltaNu) (⟨2, 5, by decide⟩ : RatV3) ∧
   qEq (xHi deltaD) (⟨149, 360, by decide⟩ : RatV3) ∧
   qEq (xHi deltaU) (⟨487, 1080, by decide⟩ : RatV3)) ∧
  (qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaE)) ∧
   qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaNu)) ∧
   qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaD)) ∧
   qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (xHi deltaU)) ∧
   qLt (⟨8, 9, by decide⟩ : RatV3) (qb9CosSum1 (⟨47, 100, by decide⟩ : RatV3)))

/-! ## E. the block cards

@block D.QB.9.1 | Bell-Basis Desublimation Coins | Definition | Math
@type op("B2") : op("Mat")(4) ; op("bellTripletSep"), op("bellSingletSep") : op("Mat")(4) ; op("bellJCoins"), op("bellKCoins") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4)
@semantics op("B2")(0, 0) := 1 ; op("B2")(0, 1) := 1 ; op("B2")(1, 2) := 1 ; op("B2")(1, 3) := 1 ; op("B2")(2, 2) := 1 ; op("B2")(2, 3) := -1 ; op("B2")(3, 0) := 1 ; op("B2")(3, 1) := -1 ; op("B2")(i, j) := 0 (else) ; op("bellTripletSep")(i, j) := 2 (i = j and i != 3) ; op("bellTripletSep")(i, j) := 0 (else) ; op("bellSingletSep")(i, j) := 2 (i = j and i = 3) ; op("bellSingletSep")(i, j) := 0 (else) ; op("bellJCoins")(C, S)(0, 0) := 2 ; op("bellJCoins")(C, S)(1, 1) := 2 C ; op("bellJCoins")(C, S)(1, 3) := 2 S ; op("bellJCoins")(C, S)(2, 2) := 2 ; op("bellJCoins")(C, S)(3, 1) := -2 S ; op("bellJCoins")(C, S)(3, 3) := 2 C ; op("bellJCoins")(C, S)(i, j) := 0 (else) ; op("bellKCoins")(C, S)(0, 0) := 2 ; op("bellKCoins")(C, S)(1, 1) := 2 ; op("bellKCoins")(C, S)(2, 2) := 2 C ; op("bellKCoins")(C, S)(2, 3) := 2 i S ; op("bellKCoins")(C, S)(3, 2) := 2 i S ; op("bellKCoins")(C, S)(3, 3) := 2 C ; op("bellKCoins")(C, S)(i, j) := 0 (else)
@basis D.QB.8.1, D.QB.3.1, D.BT.3.3
@math The integer Bell-basis matrix has the four unnormalized Bell states as its columns, so its transpose times itself and its transpose are both the integer two times the identity. The triplet separation is the diagonal two on the three symmetric states and the singlet separation is the diagonal two on the antisymmetric state. The two coin matrices are the exact rows of the Bell-basis read of the committed Janus rotations, a real rotation coin and a complex unitary coin, both universal over the shares and valid off the unit circle.
@phys The Bell basis is the desublimation front of the pair space: the Janus rotations act on it as literal two-by-two coins, separating the mixed pair from the pure pair with no radical anywhere.
@decl Qubiticks.QB9.B2
@decl Qubiticks.QB9.bellTripletSep
@decl Qubiticks.QB9.bellSingletSep
@decl Qubiticks.QB9.bellJCoins
@decl Qubiticks.QB9.bellKCoins

@block T.QB.9.1 | Bell-Basis Coins from the Committed Janus Rotations | Theorem | Math
@stmt op("dagger")(op("B2")) op("B2") = 2 op("mOne")(4) ; op("B2") op("dagger")(op("B2")) = 2 op("mOne")(4) ; op("dagger")(op("B2")) op("PiR") op("B2") = op("bellTripletSep") ; op("dagger")(op("B2")) op("PiV") op("B2") = op("bellSingletSep") ; forall C, S : bb(Q)[i] ; op("dagger")(op("B2")) op("U_J1")(C, S) op("B2") = op("bellJCoins")(C, S) ; forall C, S : bb(Q)[i] ; op("dagger")(op("B2")) op("U_K3")(C, S) op("B2") = op("bellKCoins")(C, S)
@basis D.QB.9.1, D.QB.8.1, D.QB.3.1, D.BT.3.3
@math The integer Bell matrix is orthogonal up to the factor two on both sides and separates the triplet from the singlet against the two projectors. Universally over the shares, the first Janus rotation collapses to the real rotation coin with rows two, two C, two S and two C, and the second Janus rotation collapses to the complex unitary coin with rows two, two, two C plus two i S and two C. Both coins hold off the unit circle as well as on it.
@phys The desublimation front is exact: the Janus horizon rotations act on the Bell basis as literal two-by-two coins, so the front carries no radical and no measured value, only the exact rational shares of the rotation.
@proof op("dagger")(op("B2")) op("B2") = 2 op("mOne")(4) ; op("B2") op("dagger")(op("B2")) = 2 op("mOne")(4) | [D.QB.9.1, D.BT.3.3]
@proof op("dagger")(op("B2")) op("PiR") op("B2") = op("bellTripletSep") ; op("dagger")(op("B2")) op("PiV") op("B2") = op("bellSingletSep") | [D.QB.9.1]
@proof forall C, S : bb(Q)[i] ; op("dagger")(op("B2")) op("U_J1")(C, S) op("B2") = op("bellJCoins")(C, S) | [D.QB.9.1, D.QB.8.2]
@proof forall C, S : bb(Q)[i] ; op("dagger")(op("B2")) op("U_K3")(C, S) op("B2") = op("bellKCoins")(C, S) | [D.QB.9.1, D.QB.8.3]
@decl Qubiticks.QB9.QB9_bell_basis_desublimation_coins

@block D.QB.9.2 | Kerr Ergoregion Velocities and the Lapse Split | Definition | Math
@type op("vP"), op("vM") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("vP")(N, s) := s + N ; op("vM")(N, s) := s - N
@basis D.QB.6.1, D.BT.1.1
@math The plus velocity is the sum of the frame shift and the lapse and the minus velocity is their difference, the two light-cone velocities of the two-leg Kerr radar. The lapse split of the previous tiers reads the lapse square as the sum of the frame square and the shift square, and the two arrival times obey the leg relations against these velocities.
@phys The ergoregion is the region where the minus velocity changes sign, so the four regimes — exterior, ergosphere, ergoregion and horizon — are read off the signs of the two velocities and of their product.
@decl Qubiticks.QB9.vP
@decl Qubiticks.QB9.vM

@block T.QB.9.2 | The Four-Regime Kerr Velocity Sign Law | Theorem | Math
@stmt forall N, s : bb(Q)[i] ; (op("vP") + op("vM") = 2 s and op("vP") - op("vM") = 2 N and op("vP") op("vM") = s^2 - N^2) ; forall N, s, Omega_2, e : bb(Q)[i] ; (N^2 = Omega_2 + s^2) ==> (op("vP") op("vM") = -Omega_2) ; forall N, s, Omega_2, e : bb(Q)[i] ; ((N^2 = Omega_2 + s^2) and (Omega_2 = 1 - 4 e)) ==> (op("vP") op("vM") = 4 e - 1) ; forall N, s, t_P, t_M, L : bb(Q)[i] ; ((t_P (N - s) = L) and (t_M (N + s) = L)) ==> (t_P (-op("vM")) = L and t_M op("vP") = L and (t_P + t_M) (-op("vP") op("vM")) = 2 N L and (t_P - t_M) (-op("vP") op("vM")) = 2 s L) ; op("vP")(1, 3/5) = 8/5 ; op("vM")(1, 3/5) = -2/5 ; op("vP")(1, 3/5) op("vM")(1, 3/5) = -16/25 ; op("vP")(1/2, 1/2) = 1 ; op("vM")(1/2, 1/2) = 0 ; op("vP")(3/5, 4/5) = 7/5 ; op("vM")(3/5, 4/5) = 1/5 ; op("vP")(3/5, 4/5) op("vM")(3/5, 4/5) = 7/25 ; op("vP")(0, 1/2) = 1/2 ; op("vM")(0, 1/2) = 1/2 ; op("vP")(0, 1/2) op("vM")(0, 1/2) = 1/4
@basis D.QB.9.2, D.QB.6.1, D.BT.1.1
@math The two velocities sum to twice the shift, differ by twice the lapse and multiply to the shift square minus the lapse square. Under the lapse split the product is the negated frame square, and under the defect substitution it is four times the defect minus one. Under the two-leg radar relations the leg products read the arrival share against the negated velocities, and the sum and difference of the legs read twice the lapse times the arrival share and twice the shift times the arrival share against the negated product. The four regime witnesses read eight fifths and minus two fifths with product minus sixteen twenty-fifths in the exterior, one and zero in the ergosphere, seven fifths and one fifth with product seven twenty-fifths in the ergoregion, and one half with product one quarter at the horizon.
@phys The sign law is the causal content of the ergoregion: the exterior radar is two-way, the ergosphere freezes the minus leg, the ergoregion forces mandatory co-rotation, and the horizon drags both legs together, all with exact rational values.
@proof forall N, s : bb(Q)[i] ; (op("vP") + op("vM") = 2 s and op("vP") - op("vM") = 2 N and op("vP") op("vM") = s^2 - N^2) | [D.QB.9.2, D.BT.1.1]
@proof forall N, s, Omega_2, e : bb(Q)[i] ; (N^2 = Omega_2 + s^2) ==> (op("vP") op("vM") = -Omega_2) ; forall N, s, Omega_2, e : bb(Q)[i] ; ((N^2 = Omega_2 + s^2) and (Omega_2 = 1 - 4 e)) ==> (op("vP") op("vM") = 4 e - 1) | [D.QB.9.2]
@proof forall N, s, t_P, t_M, L : bb(Q)[i] ; ((t_P (N - s) = L) and (t_M (N + s) = L)) ==> (t_P (-op("vM")) = L and t_M op("vP") = L and (t_P + t_M) (-op("vP") op("vM")) = 2 N L and (t_P - t_M) (-op("vP") op("vM")) = 2 s L) | [D.QB.9.2, D.QB.6.1]
@proof op("vP")(1, 3/5) = 8/5 ; op("vM")(1, 3/5) = -2/5 ; op("vP")(1, 3/5) op("vM")(1, 3/5) = -16/25 ; op("vP")(1/2, 1/2) = 1 ; op("vM")(1/2, 1/2) = 0 ; op("vP")(3/5, 4/5) = 7/5 ; op("vM")(3/5, 4/5) = 1/5 ; op("vP")(3/5, 4/5) op("vM")(3/5, 4/5) = 7/25 ; op("vP")(0, 1/2) = 1/2 ; op("vM")(0, 1/2) = 1/2 ; op("vP")(0, 1/2) op("vM")(0, 1/2) = 1/4 | [D.QB.9.2]
@decl Qubiticks.QB9.QB9_kerr_ergoregion_velocity_flow

@block D.QB.9.3 | Compact-Star Boundaries and the Cosine Guard | Definition | Math
@type op("qb9CosSum1"), op("xHi") : bb(Q)[i] -> bb(Q)[i] ; op("deltaE"), op("deltaNu"), op("deltaD"), op("deltaU") : bb(Q)[i]
@semantics op("qb9CosSum1")(x) := 1 - x^2/2 ; op("xHi")(delta) := 21/40 - delta ; op("deltaE") := 2/9 ; op("deltaNu") := 1/8 ; op("deltaD") := 1/9 ; op("deltaU") := 2/27
@basis D.QB.5.1, D.BT.1.1
@math The first-order cosine sum is one minus the half square of the angle, the strict lower bound on the cosine on the open interval of length two. The upper angle is the rational guard twenty-one fortieths minus the fermion defect, and the four defects are the exact Zone-I rationals.
@phys The compact star dissolves before the Buchdahl bound is reached, and every Zone-I fermion clears the bound at its upper angle, so the boundary arithmetic of the dissolution closes against the same rational guard.
@decl Qubiticks.QB9.qb9CosSum1
@decl Qubiticks.QB9.xHi
@decl Qubiticks.QB9.deltaE
@decl Qubiticks.QB9.deltaNu
@decl Qubiticks.QB9.deltaD
@decl Qubiticks.QB9.deltaU

@block T.QB.9.3 | Baryon Dissolution Below Buchdahl and the Fermion Guard | Theorem | Math
@stmt 1/4 - 3/28 = 1/7 ; 4 (1/7) = 4/7 ; 4/7 < 8/9 ; 1/4 - 2/9 = 1/36 ; 1 - 4 (1/36) = 8/9 ; op("xHi")(op("deltaE")) = 109/360 ; op("xHi")(op("deltaNu")) = 2/5 ; op("xHi")(op("deltaD")) = 149/360 ; op("xHi")(op("deltaU")) = 487/1080 ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaE"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaNu"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaD"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaU"))) ; 8/9 < op("qb9CosSum1")(47/100)
@basis D.QB.9.3, D.QB.5.1, D.BT.1.1
@math The baryon dissolution compactness one quarter minus three twenty-eighths is one seventh, four times one seventh is four sevenths, strictly below the Buchdahl bound eight ninths, and the complementary boundary one quarter minus two ninths is one thirty-sixth, closing exactly at eight ninths. The four upper angles are one hundred nine three hundred sixtieths, two fifths, one hundred forty-nine three hundred sixtieths and four hundred eighty-seven one thousand eighty thousandths, and each cosine guard one minus the half square clears eight ninths, together with the universal guard at forty-seven hundredths.
@phys The star dissolves at four sevenths before the Buchdahl bound is reached, and the fermion guards show that no Zone-I fermion angle can lift the bound, so the dissolution boundary is stable across the whole fermion sector.
@proof 1/4 - 3/28 = 1/7 ; 4 (1/7) = 4/7 ; 4/7 < 8/9 ; 1/4 - 2/9 = 1/36 ; 1 - 4 (1/36) = 8/9 | [D.QB.9.3, D.BT.1.1]
@proof op("xHi")(op("deltaE")) = 109/360 ; op("xHi")(op("deltaNu")) = 2/5 ; op("xHi")(op("deltaD")) = 149/360 ; op("xHi")(op("deltaU")) = 487/1080 | [D.QB.9.3]
@proof 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaE"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaNu"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaD"))) ; 8/9 < op("qb9CosSum1")(op("xHi")(op("deltaU"))) ; 8/9 < op("qb9CosSum1")(47/100) | [D.QB.9.3, D.QB.5.1]
@decl Qubiticks.QB9.QB9_compact_star_two_boundaries
-/

end QB9

end Qubiticks