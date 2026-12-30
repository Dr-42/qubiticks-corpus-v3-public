import Qubiticks.Era1.Strata2_Bosonic.BO12_PairCarrierLockAndDustUniqueness_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.13 — SPEC: the photon kinetic Schur complement
and the 1PI Ward identity on the 25D and 26D EM resolvents, the all-orders
Lippmann–Schwinger $T$-matrix at $D^+$ against the 1-bounce Born term, and the
unitary chiral AR-Dirac carrier resolvent on the two-dimensional chirality
block.

Everything is exact rational arithmetic over the Gaussian pair algebra.  The
resolvent polynomials are symbolic in the share $g$; the identities are
cleared polynomials certified by the RingKit reflection, the chiral block is
the exact $2 \times 2$ Gaussian matrix algebra of $I_2$, $\sigma_1$,
$\sigma_3$, the projectors $P_L, P_R$ and the off-diagonal mass
$M_{\mathrm{ch}}(L, b) = L I_2 + i b \sigma_1$.  Zero division, zero square
roots, zero large matrices.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO13

open Qubiticks

/-! ## A. the 25D and 26D EM resolvent polynomials -/

/-- The 25D EM numerator `p25(g) = g² + 25g + 16`. -/
def p25 (g : RatV3) : RatV3 :=
  qAdd (qMul g g) (qAdd (qMul (qOfInt 25) g) (qOfInt 16))

/-- The 25D EM denominator `d25(g) = g(g + 16)(g + 25)`. -/
def d25 (g : RatV3) : RatV3 :=
  qMul g (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 25)))

/-- The 25D EM 1PI self-energy numerator `s25(g) = 16(g + 16)`. -/
def s25 (g : RatV3) : RatV3 :=
  qMul (qOfInt 16) (qAdd g (qOfInt 16))

/-- The 26D EM numerator `p26(g) = g⁴ + 52g³ + 717g² + 1081g + 400`. -/
def p26 (g : RatV3) : RatV3 :=
  qAdd (qMul (qMul (qMul g g) g) g)
    (qAdd (qMul (qOfInt 52) (qMul (qMul g g) g))
      (qAdd (qMul (qOfInt 717) (qMul g g))
        (qAdd (qMul (qOfInt 1081) g) (qOfInt 400))))

/-- The 26D EM denominator `d26(g) = g(g + 1)(g + 16)(g + 25)(g + 26)`. -/
def d26 (g : RatV3) : RatV3 :=
  qMul (qMul (qMul (qMul g (qAdd g qOne)) (qAdd g (qOfInt 16)))
    (qAdd g (qOfInt 25))) (qAdd g (qOfInt 26))

/-- The 26D EM 1PI self-energy numerator
`s26(g) = (g + 16)(16g² + 431g + 400)`. -/
def s26 (g : RatV3) : RatV3 :=
  qMul (qAdd g (qOfInt 16))
    (qAdd (qMul (qOfInt 16) (qMul g g))
      (qAdd (qMul (qOfInt 431) g) (qOfInt 400)))

/-- The photon kinetic Schur and Ward identity theorem of BO.13. -/
def BO13_photon_kinetic_schur_and_ward_stmt : Prop :=
  (∀ g : RatV3, qEq (qSub (qMul (qAdd g (qOfInt 16)) (p25 g)) (d25 g)) (s25 g)) ∧
  (∀ g : RatV3, qEq (qSub (qMul (qAdd g (qOfInt 16)) (p26 g)) (d26 g)) (s26 g)) ∧
  (∀ g : RatV3,
    qEq (qSub (qMul (s26 g) (p25 g)) (qMul (s25 g) (p26 g)))
      (qNeg (qMul g (qMul (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 16)))
        (qAdd g (qOfInt 25)))))) ∧
  (∀ g : RatV3,
    qEq (qSub (qMul (qMul (qOfInt 25) g) (p25 g)) (d25 g))
      (qMul (qMul (qOfInt 8) (qMul g g)) (qAdd (qMul (qOfInt 3) g) (qOfInt 73)))) ∧
  (∀ g : RatV3,
    qEq (qSub (qMul (qMul (qOfInt 26) g) (p26 g)) (d26 g))
      (qMul (qMul g g)
        (qAdd (qMul (qOfInt 25) (qMul (qMul g g) g))
          (qAdd (qMul (qOfInt 1284) (qMul g g))
            (qAdd (qMul (qOfInt 17109) g) (qOfInt 16240)))))) ∧
  qEq (d25 qZero) qZero ∧
  qEq (d26 qZero) qZero ∧
  qEq (s25 qZero) (qMul (qOfInt 16) (p25 qZero)) ∧
  qEq (s26 qZero) (qMul (qOfInt 16) (p26 qZero)) ∧
  qEq (qMul (qOfInt 2) (qMul (qOfInt 8) (qOfInt 73))) (qMul (qOfInt 73) (qOfInt 16)) ∧
  qEq (qMul (qOfInt 16240) (qOfInt 5)) (qMul (qOfInt 203) (qOfInt 400)) ∧
  qEq (qSub (qMul (qOfInt 203) (qOfInt 1250)) (qMul (qOfInt 73) (qOfInt 3380)))
    (qOfInt 7010) ∧
  qEq (qMul (qOfInt 3380) (qOfInt 1250)) (qMul (qOfInt 10) (qOfInt 422500))

/-! ## B. the D+ Dyson T-matrix and the Born/resummation defects -/

/-- The exact D+ Dyson recursion `(g + N + 1)T = -(g + N)` cleared:
`(g + N)(-g(g + N)) + (-g(g + N)) = -(g + N)g(g + N + 1)`. -/
def dysonRecEq (N g : RatV3) : Prop :=
  qEq (qAdd (qMul (qAdd g N) (qNeg (qMul g (qAdd g N))))
        (qNeg (qMul g (qAdd g N))))
      (qNeg (qMul (qAdd g N) (qMul g (qAdd (qAdd g N) qOne))))

/-- The multi-bounce remainder `-(g + N) - (-(g + N + 1)) = 1`. -/
def bounceRemEq (N g : RatV3) : Prop :=
  qEq (qSub (qNeg (qAdd g N)) (qNeg (qAdd (qAdd g N) qOne))) qOne

/-- The 1-bounce Born finite shift cleared:
`(g + 1)(g + N)² - N² = g(g² + (2N + 1)g + (N² + 2N))`. -/
def bornShiftEq (N g : RatV3) : Prop :=
  qEq (qSub (qMul (qAdd g qOne) (qMul (qAdd g N) (qAdd g N))) (qMul N N))
    (qMul g
      (qAdd (qMul g g)
        (qAdd (qMul (qAdd (qMul (qOfInt 2) N) qOne) g)
          (qAdd (qMul N N) (qMul (qOfInt 2) N)))))

/-- The double-resummation defect `1 - (1 - d)(1 + d) = d²`. -/
def doubleResumEq (d : RatV3) : Prop :=
  qEq (qSub qOne (qMul (qSub qOne d) (qAdd qOne d))) (qMul d d)

/-- The all-orders D+ T-matrix versus the 1-bounce Born theorem of BO.13. -/
def BO13_dyson_tmatrix_vs_born_stmt : Prop :=
  (∀ N g : RatV3, dysonRecEq N g) ∧
  (∀ N g : RatV3, bounceRemEq N g) ∧
  (∀ N g : RatV3, bornShiftEq N g) ∧
  (∀ d : RatV3, doubleResumEq d) ∧
  qEq (qAdd (qMul (qOfInt 25) (qOfInt 25)) (qMul (qOfInt 2) (qOfInt 25))) (qOfInt 675) ∧
  qEq (qMul (qOfInt 675) (qOfInt 15625))
    (qMul (qOfInt 27) (qMul (qOfInt 625) (qOfInt 625))) ∧
  qEq (qSub (qMul (qOfInt 27) (qOfInt 422500)) (qMul (qOfInt 701) (qOfInt 15625)))
    (qOfInt 454375) ∧
  qEq (qSub (qMul (qOfInt 27) (qOfInt 676)) (qMul (qOfInt 701) (qOfInt 25))) (qOfInt 727)

/-! ## C. the unitary chiral AR-Dirac carrier resolvent on the 2×2 block -/

/-- The doubled left chirality projector `2·P_L = I_2 + σ_3` (cleared). -/
def PL : Mat2 := mAdd I2 sigma3

/-- The doubled right chirality projector `2·P_R = I_2 − σ_3` (cleared). -/
def PR : Mat2 := mSub I2 sigma3

/-- The chiral mass `M_ch(L, b) = L·I_2 + i·b·σ_1`. -/
def Mch (L b : RatV3) : Mat2 :=
  mAdd (mScale (gOfRat L) I2) (mScale (gMul gI (gOfRat b)) sigma1)

/-- The conjugate chiral mass `M_chBar(L, b) = L·I_2 − i·b·σ_1`. -/
def MchBar (L b : RatV3) : Mat2 :=
  mSub (mScale (gOfRat L) I2) (mScale (gMul gI (gOfRat b)) sigma1)

/-- The unitary chiral AR-Dirac carrier resolvent theorem of BO.13. -/
def BO13_unitary_chiral_ar_resolvent_stmt : Prop :=
  (∀ L b : RatV3,
    mEq (mMul (Mch L b) (MchBar L b))
      (mScale (gOfRat (qAdd (qMul L L) (qMul b b))) I2)) ∧
  (∀ L b : RatV3,
    mEq (mMul (mMul PL (MchBar L b)) PL) (mScale (gOfRat (qMul (qOfInt 2) L)) PL)) ∧
  (∀ L b : RatV3,
    mEq (mMul (mMul PR (MchBar L b)) PL)
      (mScale (gNeg (gMul gI (gOfRat b))) (mMul (mMul PR sigma1) PL))) ∧
  (∀ N eps : RatV3,
    qEq (qAdd
        (qSub (qMul (qAdd (qMul N N) eps)
            (qAdd (qMul (qAdd N qOne) (qAdd N qOne)) eps))
          (qMul (qMul N (qAdd qOne eps))
            (qAdd (qMul (qAdd N qOne) (qAdd N qOne)) eps)))
        (qMul (qMul (qSub N qOne) (qAdd qOne eps))
          (qAdd (qMul N N) eps)))
      (qMul (qMul N (qSub N qOne))
        (qSub (qAdd (qMul N N) (qAdd (qMul (qOfInt 3) N) qOne)) eps))) ∧
  (∀ eps : RatV3,
    qEq (qAdd
        (qSub (qMul (qAdd (qOfInt 625) eps) (qAdd (qOfInt 676) eps))
          (qMul (qMul (qOfInt 25) (qAdd qOne eps)) (qAdd (qOfInt 676) eps)))
        (qMul (qMul (qOfInt 24) (qAdd qOne eps)) (qAdd (qOfInt 625) eps)))
      (qMul (qOfInt 600) (qSub (qOfInt 701) eps))) ∧
  qEq (qMul (qOfInt 625) (qOfInt 676)) (qOfInt 422500) ∧
  qEq (qMul (qOfInt 600) (qOfInt 701)) (qOfInt 420600) ∧
  (∀ L b : RatV3, qLt qZero (qMul b b) → qLt qZero (qAdd (qMul L L) (qMul b b)))

/-! ## D. the block cards

@block D.BO.13.1 | 25D and 26D EM Resolvent Polynomials | Definition | Math
@type op("p25"), op("d25"), op("s25"), op("p26"), op("d26"), op("s26") : bb(Q)[i] -> bb(Q)[i]
@semantics op("p25")(g) := g^2 + 25 g + 16 ; op("d25")(g) := g (g + 16)(g + 25) ; op("s25")(g) := 16(g + 16) ; op("p26")(g) := g^4 + 52 g^3 + 717 g^2 + 1081 g + 400 ; op("d26")(g) := g(g + 1)(g + 16)(g + 25)(g + 26) ; op("s26")(g) := (g + 16)(16 g^2 + 431 g + 400)
@basis D.BT.3.3, D.BT.1.1, D.BO.11.2
@math The 25D EM resolvent is the pair of polynomials p25(g) = g^2 + 25g + 16 over d25(g) = g(g + 16)(g + 25), with the 1PI self-energy numerator s25(g) = 16(g + 16); the 26D EM resolvent is p26(g) = g^4 + 52g^3 + 717g^2 + 1081g + 400 over d26(g) = g(g + 1)(g + 16)(g + 25)(g + 26), with the 1PI self-energy numerator s26(g) = (g + 16)(16g^2 + 431g + 400). The two self-energy numerators are exactly the residues of the same Ward identity, and the degree-16 self-energy at g = 0 is the rank of the emergent EM sector.
@phys The EM resolvent polynomials are the exact Schur complements of the 25D and 26D carrier blocks; their self-energy numerators encode the one-loop photon vacuum polarization, whose g = 0 value is the rank of the EM direction.
@decl Qubiticks.BO13.p25
@decl Qubiticks.BO13.d25
@decl Qubiticks.BO13.s25
@decl Qubiticks.BO13.p26
@decl Qubiticks.BO13.d26
@decl Qubiticks.BO13.s26

@block T.BO.13.1 | Photon Kinetic Schur, 1PI Ward Identity and O(g^2) Shift | Theorem | Math
@stmt forall g : bb(Q)[i] ; (g + 16) op("p25")(g) - op("d25")(g) = op("s25")(g) ; forall g : bb(Q)[i] ; (g + 16) op("p26")(g) - op("d26")(g) = op("s26")(g) ; forall g : bb(Q)[i] ; op("s26")(g) op("p25")(g) - op("s25")(g) op("p26")(g) = -g (g + 16)(g + 16)(g + 25) ; forall g : bb(Q)[i] ; 25 g op("p25")(g) - op("d25")(g) = 8 g g (3 g + 73) ; forall g : bb(Q)[i] ; 26 g op("p26")(g) - op("d26")(g) = g g (25 g g g + 1284 g g + 17109 g + 16240) ; op("d25")(0) = 0 ; op("d26")(0) = 0 ; op("s25")(0) = 16 op("p25")(0) ; op("s26")(0) = 16 op("p26")(0) ; 2 times (8 times 73) = 73 times 16 ; 16240 times 5 = 203 times 400 ; 203 times 1250 - 73 times 3380 = 7010 ; 3380 times 1250 = 10 times 422500
@basis D.BO.13.1, D.BO.11.2, D.BO.12.2, D.BT.1.1, D.BT.3.3
@math The photon kinetic Schur and Ward identities hold universally over symbolic g: the cleared 1PI self-energy is (g + 16)p25 - d25 = s25 in 25D and (g + 16)p26 - d26 = s26 in 26D; the cleared 1PI shift is s26 p25 - s25 p26 = -g(g + 16)^2 (g + 25), which vanishes linearly at g = 0; and the exact kinetic Schur expansion about the zero rest mass is 25 g p25 - d25 = 8 g^2 (3 g + 73) and 26 g p26 - d26 = g^2 (25 g^3 + 1284 g^2 + 17109 g + 16240), with E_Schur(0) = 0 and linear N g. At g = 0 the denominators vanish, the Ward identity s25(0) = 16 p25(0) and s26(0) = 16 p26(0) hold with the degree-16 self-energy, and the normalized O(g^2) curvature coefficients are exact: 2(8 times 73) = 73 times 16, 16240 times 5 = 203 times 400, and the 26D - 25D curvature difference 203 times 1250 - 73 times 3380 = 7010 over 3380 times 1250 = 10 times 422500, certifying 203/(5 times 676) - 73/(2 times 625) = 701/422500.
@phys The Schur complement is the exact photon kinetic term; the Ward identity makes the photon rest mass vanish identically at g = 0, and the O(g^2) term is the one-loop curvature back-reaction of the 25D and 26D EM sectors.
@proof forall g : bb(Q)[i] ; (g + 16) op("p25")(g) - op("d25")(g) = op("s25")(g) ; (g + 16) op("p26")(g) - op("d26")(g) = op("s26")(g) | [D.BO.13.1, D.BT.1.1, D.BO.12.2]
@proof forall g : bb(Q)[i] ; op("s26")(g) op("p25")(g) - op("s25")(g) op("p26")(g) = -g (g + 16)(g + 16)(g + 25) ; 25 g op("p25")(g) - op("d25")(g) = 8 g g (3 g + 73) ; 26 g op("p26")(g) - op("d26")(g) = g g (25 g g g + 1284 g g + 17109 g + 16240) | [D.BO.13.1, D.BT.1.1, D.BO.11.2]
@proof op("d25")(0) = 0 ; op("d26")(0) = 0 ; op("s25")(0) = 16 op("p25")(0) ; op("s26")(0) = 16 op("p26")(0) | [D.BO.13.1, D.BT.1.1]
@proof 2 times (8 times 73) = 73 times 16 ; 16240 times 5 = 203 times 400 ; 203 times 1250 - 73 times 3380 = 7010 ; 3380 times 1250 = 10 times 422500 | [D.BO.13.1, D.BT.1.1]
@decl Qubiticks.BO13.BO13_photon_kinetic_schur_and_ward

@block D.BO.13.2 | D+ Dyson T-matrix, Born Defect and Resummation Defect | Definition | Math
@type op("dysonRecEq"), op("bounceRemEq"), op("bornShiftEq") : bb(Q)[i] times bb(Q)[i] -> bb(B) ; op("doubleResumEq") : bb(Q)[i] -> bb(B)
@semantics op("dysonRecEq")(N, g) <=> (g + N)(-g (g + N)) + (-g (g + N)) = -(g + N) g (g + N + 1) ; op("bounceRemEq")(N, g) <=> -(g + N) - (-(g + N + 1)) = 1 ; op("bornShiftEq")(N, g) <=> (g + 1)(g + N)(g + N) - N^2 = g (g^2 + (2 N + 1) g + (N^2 + 2 N)) ; op("doubleResumEq")(d) <=> 1 - (1 - d)(1 + d) = d^2
@basis D.BO.11.2, D.BT.1.1
@math The all-orders D+ T-matrix is T = -g(g + N) over (g + 1)(g + N + 1) with the carrier propagator c(g) G_uu = 1/(g + N); its cleared Dyson recursion is (g + N)(-g(g + N)) + (-g(g + N)) = -(g + N)g(g + N + 1), the multi-bounce remainder is -(g + N) - (-(g + N + 1)) = 1, the 1-bounce Born finite shift is (g + 1)(g + N)^2 - N^2 = g(g^2 + (2N + 1)g + (N^2 + 2N)), and the double-resummation defect is 1 - (1 - d)(1 + d) = d^2. At N = 25: 25^2 + 2 times 25 = 675, 675 times 15625 = 27 times (625 times 625) is the Born value 27/15625, and the exact static Born-minus-resummed gap 27 times 422500 - 701 times 15625 = 454375 with 27 times 676 - 701 times 25 = 727, certifying 27/15625 - 701/422500 = 727/10562500.
@phys The D+ channel is the heavy (charm-like) carrier; the all-orders Lippmann-Schwinger T-matrix is not the one-bounce Born approximation, and re-wrapping an already-resummed propagator adds a spurious positive square defect.
@decl Qubiticks.BO13.dysonRecEq
@decl Qubiticks.BO13.bounceRemEq
@decl Qubiticks.BO13.bornShiftEq
@decl Qubiticks.BO13.doubleResumEq

@block T.BO.13.2 | All-Orders Dyson T-matrix versus 1-Bounce Born | Theorem | Math
@stmt forall N, g : bb(Q)[i] ; op("dysonRecEq")(N, g) ; forall N, g : bb(Q)[i] ; op("bounceRemEq")(N, g) ; forall N, g : bb(Q)[i] ; op("bornShiftEq")(N, g) ; forall d : bb(Q)[i] ; op("doubleResumEq")(d) ; 25^2 + 2 times 25 = 675 ; 675 times 15625 = 27 times (625 times 625) ; 27 times 422500 - 701 times 15625 = 454375 ; 27 times 676 - 701 times 25 = 727
@basis D.BO.13.2, D.BO.11.2, D.BT.1.1
@math Universally over symbolic N, g the D+ Dyson recursion, the multi-bounce remainder, the 1-bounce Born shift and the double-resummation defect all hold exactly; at N = 25 the Born value is 27/15625 and the static Born-minus-resummed gap is 727/10562500, certified by 27 times 422500 - 701 times 15625 = 454375 and 27 times 676 - 701 times 25 = 727.
@phys The D+ channel is not perturbative: the all-orders T-matrix differs from the Born term by a finite nonzero shift, and the Born-minus-resummed gap is a clean rational number at N = 25.
@proof forall N, g : bb(Q)[i] ; op("dysonRecEq")(N, g) ; op("bounceRemEq")(N, g) | [D.BO.13.2, D.BT.1.1]
@proof forall N, g : bb(Q)[i] ; op("bornShiftEq")(N, g) ; forall d : bb(Q)[i] ; op("doubleResumEq")(d) | [D.BO.13.2, D.BT.1.1, D.BO.11.2]
@proof 25^2 + 2 times 25 = 675 ; 675 times 15625 = 27 times (625 times 625) | [D.BO.13.2, D.BT.1.1]
@proof 27 times 422500 - 701 times 15625 = 454375 ; 27 times 676 - 701 times 25 = 727 | [D.BO.13.2, D.BO.11.2, D.BT.1.1]
@decl Qubiticks.BO13.BO13_dyson_tmatrix_vs_born

@block D.BO.13.3 | Chiral Projectors, Off-Diagonal Mass and AR-Dirac Shares | Definition | Math
@type op("PL"), op("PR") : op("Mat")(2) ; op("Mch"), op("MchBar") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(2)
@semantics op("PL") := op("I2") + op("sigma3") ; op("PR") := op("I2") - op("sigma3") ; op("Mch")(L, b) := L op("I2") + op("gI") b op("sigma1") ; op("MchBar")(L, b) := L op("I2") - op("gI") b op("sigma1")
@basis D.BT.3.3, D.BO.11.2, D.BT.1.1
@math The two-dimensional chirality block carries the cleared doubled projectors 2P_L = I_2 + sigma_3 and 2P_R = I_2 - sigma_3, and the chiral mass M_ch(L, b) = L I_2 + i b sigma_1 with its conjugate M_chBar(L, b) = L I_2 - i b sigma_1. The AR-Dirac cleared share is the general-N identity (N^2 + eps)((N + 1)^2 + eps) - N(1 + eps)((N + 1)^2 + eps) + (N - 1)(1 + eps)(N^2 + eps) = N(N - 1)(N^2 + 3N + 1 - eps), and its N = 25 specialization (625 + eps)(676 + eps) - 25(1 + eps)(676 + eps) + 24(1 + eps)(625 + eps) = 600(701 - eps), with 625 times 676 = 422500 and 600 times 701 = 420600 at eps = 0.
@phys The chiral block is the exact two-state Dirac chirality space: the inverse M_chBar combines with M_ch to the real positive L^2 + b^2 times the identity, the left projector keeps the diagonal strictly real, and the chiral flip is purely imaginary.
@decl Qubiticks.BO13.PL
@decl Qubiticks.BO13.PR
@decl Qubiticks.BO13.Mch
@decl Qubiticks.BO13.MchBar

@block T.BO.13.3 | Unitary Chiral AR-Dirac Carrier Resolvent | Theorem | Math
@stmt forall L, b : bb(Q)[i] ; op("Mch")(L, b) op("MchBar")(L, b) = L^2 + b^2 op("I2") ; forall L, b : bb(Q)[i] ; op("PL") op("MchBar")(L, b) op("PL") = 2 L op("PL") ; forall L, b : bb(Q)[i] ; op("PR") op("MchBar")(L, b) op("PL") = - op("gI") b op("PR") op("sigma1") op("PL") ; forall N, eps : bb(Q)[i] ; (N^2 + eps)((N + 1)(N + 1) + eps) - N(1 + eps)((N + 1)(N + 1) + eps) + (N - 1)(1 + eps)(N^2 + eps) = N(N - 1)(N^2 + 3 N + 1 - eps) ; forall eps : bb(Q)[i] ; (625 + eps)(676 + eps) - 25(1 + eps)(676 + eps) + 24(1 + eps)(625 + eps) = 600(701 - eps) ; 625 times 676 = 422500 ; 600 times 701 = 420600 ; forall L, b : bb(Q)[i] ; 0 < b^2 ==> 0 < L^2 + b^2
@basis D.BO.13.3, D.BT.3.3, D.BT.1.1
@math The chiral carrier resolvent inverts exactly as M_ch M_chBar = (L^2 + b^2) I_2 with strictly positive real denominator for all b neq 0 (0 < b^2 implies 0 < L^2 + b^2), so the resolvent is invertible for every b neq 0 and degenerates only at the L = b = 0 point; the cleared left projector sandwich (2P_L) M_chBar (2P_L) = 2L (2P_L) is strictly real, and the chiral flip P_R M_chBar P_L = -i b (P_R sigma_1 P_L) is purely imaginary. The AR-Dirac cleared share holds universally in N, eps and at N = 25, with 701/422500 at eps = 0.
@phys The inverse of the chiral mass is a unitary 2 x 2 resolvent with zero dissipation: the diagonal is real, the chiral flip purely imaginary, and the denominator L^2 + b^2 is strictly positive over the rationals for all b neq 0 (vanishing only at the degenerate L = b = 0 point), so the chiral resolvent is invertible for every b neq 0.
@proof forall L, b : bb(Q)[i] ; op("Mch")(L, b) op("MchBar")(L, b) = L^2 + b^2 op("I2") ; op("PL") op("MchBar")(L, b) op("PL") = 2 L op("PL") ; op("PR") op("MchBar")(L, b) op("PL") = - op("gI") b op("PR") op("sigma1") op("PL") | [D.BO.13.3, D.BT.3.3, D.BT.1.1]
@proof forall N, eps : bb(Q)[i] ; (N^2 + eps)((N + 1)(N + 1) + eps) - N(1 + eps)((N + 1)(N + 1) + eps) + (N - 1)(1 + eps)(N^2 + eps) = N(N - 1)(N^2 + 3 N + 1 - eps) | [D.BO.13.3, D.BT.1.1]
@proof forall eps : bb(Q)[i] ; (625 + eps)(676 + eps) - 25(1 + eps)(676 + eps) + 24(1 + eps)(625 + eps) = 600(701 - eps) | [D.BO.13.3, D.BT.1.1, D.BO.11.2]
@proof 625 times 676 = 422500 ; 600 times 701 = 420600 | [D.BO.13.3, D.BT.1.1]
@proof forall L, b : bb(Q)[i] ; 0 < b^2 ==> 0 < L^2 + b^2 | [D.BO.13.3, D.BT.1.1]
@decl Qubiticks.BO13.BO13_unitary_chiral_ar_resolvent

-/

end BO13

end Qubiticks
