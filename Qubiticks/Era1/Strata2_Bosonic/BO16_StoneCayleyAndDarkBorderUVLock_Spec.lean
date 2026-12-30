import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO7_CarrierGraphAndRadiativeOptima_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO10_LieSheetAndOpenRadar_Spec

/-!
# BO.16 — Stone Cayley compactification and the dark-border UV lock

Stratum 2 (Bosonic).  Definitions and statements only; the proofs live in
BO16_StoneCayleyAndDarkBorderUVLock_Proofs.lean.

The module closes three exact rational groups, all over RatV3, with citations
restricted to Strata 0-2 (BT, QB, BO):

1. the cleared Cayley compactification of the Stone circle: the horizon
   coordinate pair (cayRe, cayIm) on the denominator cayDen, the unit-circle
   identity, the exact cleared quotient (1 - 4 i y)(cayRe + i cayIm) =
   cayDen (1 + 4 i y) shown componentwise on its re and im parts, the unique
   puncture obstruction at w = -1 (no finite epsilon solves 2 eps = -(1 - 2 eps)),
   and the four cardinal points at y = 0 and at plus or minus 1/4 (T.BO.16.1);
2. the 2x2 dark-border UV lock built from the BO.7/BO.10 spectral weights:
   the three spectral reconstructions of G_{D+D+}, G_{D+D-} and G_{D-D-}, the
   exact two-by-two determinant identity whose left-hand side cancels the soft
   lambda = 1 pole, and the floor-axis g = i b real parts with the
   scale-independent norm identity certifying the -1/25 dark lock (T.BO.16.2);
3. the dark Cesaro trapping and flavour-blindness census: the five exact
   spectral shares, the two conservation identities (each spectral family sums
   to one over its twenty-six nodes), the D+ sum-of-squares form, and the
   strict 92/100 < pDmDm < pDpDp < 93/100 self-trapping chain with the uniform
   twenty-four-node luminous weight per node (T.BO.16.3).

No real-number logarithm, no qInv, no decimal literal and no external constant
enters; every statement is a universal rational ring identity or a closed
rational comparison.
-/

namespace Qubiticks

namespace BO16

/-! ## A. the quarter and the Cayley horizon coordinates -/

/-- The exact share one quarter, the y of the two non-trivial cardinal points. -/
def qBQuarter : RatV3 := ⟨1, 4, by decide⟩

/-- The exact share minus one quarter. -/
def qBNegQuarter : RatV3 := ⟨-1, 4, by decide⟩

/-- The real part of the cleared Cayley coordinate: 1 - 16 y^2. -/
def cayRe (y : RatV3) : RatV3 :=
  qSub qOne (qMul (qOfInt 16) (qMul y y))

/-- The imaginary part of the cleared Cayley coordinate: 8 y. -/
def cayIm (y : RatV3) : RatV3 := qMul (qOfInt 8) y

/-- The cleared Cayley denominator: 1 + 16 y^2. -/
def cayDen (y : RatV3) : RatV3 :=
  qAdd qOne (qMul (qOfInt 16) (qMul y y))

/-- The real part of (1 - 4 i y)(cayRe + i cayIm): cayRe + 4 y cayIm. -/
def cayQuotRe (y : RatV3) : RatV3 :=
  qAdd (cayRe y) (qMul (qMul (qOfInt 4) y) (cayIm y))

/-- The imaginary part of (1 - 4 i y)(cayRe + i cayIm): cayIm - 4 y cayRe. -/
def cayQuotIm (y : RatV3) : RatV3 :=
  qSub (cayIm y) (qMul (qMul (qOfInt 4) y) (cayRe y))

/-! ## B. the dark-border spectral weights -/

/-- The D+ D+ spectral entry: (g + 26) + 25 g, reconstructed as 26 (g + 1). -/
def Gpp (g : RatV3) : RatV3 :=
  qAdd (qAdd g (qOfInt 26)) (qMul (qOfInt 25) g)

/-- The D+ D- spectral entry: (g + 26) - g, reconstructed as 26. -/
def Gpd (g : RatV3) : RatV3 := qSub (qAdd g (qOfInt 26)) g

/-- The D- D- spectral entry: 25 (g+1)(g+26) + 624 g (g+26) + g (g+1),
reconstructed as 650 (g^2 + 26 g + 1). -/
def Gdd (g : RatV3) : RatV3 :=
  qAdd (qAdd (qMul (qOfInt 25) (qMul (qAdd g qOne) (qAdd g (qOfInt 26))))
    (qMul (qOfInt 624) (qMul g (qAdd g (qOfInt 26)))))
    (qMul g (qAdd g qOne))

/-- The exact two-by-two border determinant before the soft pole cancellation. -/
def detB (g : RatV3) : RatV3 :=
  qSub (qMul (qAdd g qOne)
    (qAdd (qMul g g) (qAdd (qMul (qOfInt 26) g) qOne))) (qAdd g qOne)

/-- The real part a c - b d of the complex product (a + i b)(c + i d). -/
def cRe (a b c d : RatV3) : RatV3 := qSub (qMul a c) (qMul b d)

/-- The imaginary part a d + b c of the complex product (a + i b)(c + i d). -/
def cIm (a b c d : RatV3) : RatV3 := qAdd (qMul a d) (qMul b c)

/-- The floor-axis square of the argument: -b^2. -/
def floorArgSq (b : RatV3) : RatV3 := qNeg (qMul b b)

/-! ## C. the dark Cesaro spectral shares -/

/-- The D+ self-trapping share: 313/338. -/
def pDpDp : RatV3 := ⟨313, 338, by decide⟩

/-- The D+ to D- mixing share: 1/338. -/
def pDpDm : RatV3 := ⟨1, 338, by decide⟩

/-- The per-node luminous weight of the D+ family: 1/338. -/
def pDpLumEach : RatV3 := ⟨1, 338, by decide⟩

/-- The D- self-trapping share: 195001/211250. -/
def pDmDm : RatV3 := ⟨195001, 211250, by decide⟩

/-- The per-node luminous weight of the D- family: 651/211250. -/
def pDmLumEach : RatV3 := ⟨651, 211250, by decide⟩

/-- The number of luminous nodes in each family. -/
def nLum : Nat := 24

/-! ## D. statements -/

def T_BO_16_1_circle_stmt : Prop :=
  ∀ y : RatV3,
    qEq (qAdd (qMul (cayRe y) (cayRe y)) (qMul (cayIm y) (cayIm y)))
      (qMul (cayDen y) (cayDen y))

def T_BO_16_1_quotient_stmt : Prop :=
  (∀ y : RatV3, qEq (cayQuotRe y) (cayDen y)) ∧
  (∀ y : RatV3, qEq (cayQuotIm y) (qMul (qMul (qOfInt 4) y) (cayDen y)))

def T_BO_16_1_puncture_stmt : Prop :=
  (∀ eR : RatV3,
    ¬ qEq (qMul (qOfInt 2) eR) (qNeg (qSub qOne (qMul (qOfInt 2) eR)))) ∧
  (∀ y : RatV3, qEq (qAdd (cayRe y) (cayDen y)) (qOfInt 2))

def T_BO_16_1_cardinals_stmt : Prop :=
  qEq (cayRe qZero) qOne ∧ qEq (cayIm qZero) qZero ∧ qEq (cayDen qZero) qOne ∧
  qEq (cayRe qBQuarter) qZero ∧ qEq (cayIm qBQuarter) (qOfInt 2) ∧
  qEq (cayDen qBQuarter) (qOfInt 2) ∧
  qEq (cayIm qBNegQuarter) (qNeg (qOfInt 2)) ∧
  qEq (cayDen qBNegQuarter) (qOfInt 2)

def T_BO_16_2_reconstruction_stmt : Prop :=
  (∀ g : RatV3, qEq (Gpp g) (qMul (qOfInt 26) (qAdd g qOne))) ∧
  (∀ g : RatV3, qEq (Gpd g) (qOfInt 26)) ∧
  (∀ g : RatV3, qEq (Gdd g)
    (qMul (qOfInt 650) (qAdd (qMul g g) (qAdd (qMul (qOfInt 26) g) qOne))))

def T_BO_16_2_determinant_stmt : Prop :=
  ∀ g : RatV3,
    qEq (detB g) (qMul g (qMul (qAdd g qOne) (qAdd g (qOfInt 26))))

def T_BO_16_2_floor_stmt : Prop :=
  (∀ b : RatV3,
    qEq (cRe qOne b (floorArgSq b) (qNeg (qMul (qOfInt 26) b)))
      (qMul (qOfInt 25) (qMul b b))) ∧
  (∀ b : RatV3,
    qEq (cRe qOne qZero (floorArgSq b) (qNeg (qMul (qOfInt 26) b)))
      (qNeg (qMul b b))) ∧
  (∀ b : RatV3,
    qEq (cIm qOne b (floorArgSq b) (qNeg (qMul (qOfInt 26) b)))
      (qNeg (qMul b (qAdd (qMul b b) (qOfInt 26))))) ∧
  (∀ b : RatV3,
    qEq (qAdd (qMul (floorArgSq b) (floorArgSq b))
      (qMul (qMul (qOfInt 26) b) (qMul (qOfInt 26) b)))
      (qMul (qMul b b) (qAdd (qMul b b) (qOfInt 676))))

/-- The cleared normalized dark-border lock on the floor axis, guarded by the
strictly positive norm denominator b^2 (b^2 + 676) for b neq 0: the real-part
shares (-b^2)(b^2 + 676), (25 b^2)(b^2 + 676) and (-25)(-b^2) factor exactly. -/
def T_BO_16_2_normalized_lock_stmt : Prop :=
  (∀ b : RatV3, qLt qZero (qMul b b) →
    qLt qZero (qMul (qMul b b) (qAdd (qMul b b) (qOfInt 676)))) ∧
  (∀ b : RatV3,
    qEq (qMul (qNeg (qMul b b)) (qAdd (qMul b b) (qOfInt 676)))
      (qMul (qNeg qOne) (qMul (qMul b b) (qAdd (qMul b b) (qOfInt 676))))) ∧
  (∀ b : RatV3,
    qEq (qMul (qMul (qOfInt 25) (qMul b b)) (qAdd (qMul b b) (qOfInt 676)))
      (qMul (qOfInt 25) (qMul (qMul b b) (qAdd (qMul b b) (qOfInt 676))))) ∧
  (∀ b : RatV3,
    qEq (qMul (qNeg (qOfInt 25)) (qNeg (qMul b b))) (qMul (qOfInt 25) (qMul b b)))

/-- The D+ spectral sum of squares: pDpDp = (1 + (12/13)^2)/2. -/
def T_BO_16_3_sumsq_stmt : Prop :=
  qEq pDpDp (qMul ⟨1, 2, by decide⟩ (qAdd qOne (qMul ⟨12, 13, by decide⟩ ⟨12, 13, by decide⟩)))

def T_BO_16_3_conservation_stmt : Prop :=
  qEq (qAdd (qAdd pDpDp pDpDm) (qMul (qOfInt 24) pDpLumEach)) qOne ∧
  qEq (qAdd (qAdd pDmDm pDpDm) (qMul (qOfInt 24) pDmLumEach)) qOne ∧
  qEq pDpLumEach ⟨1, 338, by decide⟩ ∧
  qEq pDmLumEach ⟨651, 211250, by decide⟩

def T_BO_16_3_trapping_stmt : Prop :=
  qLt ⟨92, 100, by decide⟩ pDmDm ∧ qLt pDmDm pDpDp ∧ qLt pDpDp ⟨93, 100, by decide⟩

/-! ## D. the block cards -/

/-!
@block D.BO.16.1 | The Cleared Cayley Horizon Coordinates and the Quarter Points | Definition | Math
@type op("qBQuarter"), op("qBNegQuarter") : bb(Q) ; op("cayRe"), op("cayDen") : bb(Q) -> bb(Q) ; op("cayIm") : bb(Q) -> bb(Q) ; op("cayQuotRe"), op("cayQuotIm") : bb(Q) -> bb(Q)
@semantics op("qBQuarter") := 1/4 ; op("qBNegQuarter") := -1/4 ; op("cayRe")(y) := 1 - 16 y^2 ; op("cayIm")(y) := 8 y ; op("cayDen")(y) := 1 + 16 y^2 ; op("cayQuotRe")(y) := op("cayRe")(y) + 4 y op("cayIm")(y) ; op("cayQuotIm")(y) := op("cayIm")(y) - 4 y op("cayRe")(y)
@basis D.BT.1.1, D.QB.0.1, D.BT.3.3
@math The cleared Cayley horizon coordinate is the pair (1 - 16 y^2, 8 y) over the denominator 1 + 16 y^2: the real share one minus sixteen times the square of y, the imaginary share eight times y, and the positive denominator one plus sixteen y squared. The cleared quotient real and imaginary parts are the components of (1 - 4 i y)(cayRe + i cayIm) expanded by the complex product rule. The two quarter shares are the exact plus and minus one quarter at which the cardinal points are read.
@phys The Stone-Cayley horizon radii 1 - 16 y^2 and 8 y with the cleared denominator 1 + 16 y^2, and the two exact quarter positions of the cardinal points, are the cosmological Stone-circle readout of the bosonic tier; the values are exact rational shares and no measured numeral enters.
@decl Qubiticks.BO16.qBQuarter
@decl Qubiticks.BO16.qBNegQuarter
@decl Qubiticks.BO16.cayRe
@decl Qubiticks.BO16.cayIm
@decl Qubiticks.BO16.cayDen
@decl Qubiticks.BO16.cayQuotRe
@decl Qubiticks.BO16.cayQuotIm

@block D.BO.16.2 | The Dark-Border Spectral Weights and the Floor-Axis Complex Product | Definition | Math
@type op("Gpp"), op("Gpd"), op("Gdd"), op("detB") : bb(Q) -> bb(Q) ; op("cRe"), op("cIm") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("floorArgSq") : bb(Q) -> bb(Q)
@semantics op("Gpp")(g) := (g + 26) + 25 g ; op("Gpd")(g) := (g + 26) - g ; op("Gdd")(g) := 25 (g + 1)(g + 26) + 624 g (g + 26) + g (g + 1) ; op("detB")(g) := (g + 1)(g^2 + 26 g + 1) - (g + 1) ; op("cRe")(a, b, c, d) := a c - b d ; op("cIm")(a, b, c, d) := a d + b c ; op("floorArgSq")(b) := -b^2
@basis D.BO.16.1, D.BO.7.1, D.BO.10.1, D.BT.1.1
@math The three dark-border spectral entries are the D+ D+ weight (g + 26) + 25 g, the D+ D- weight (g + 26) - g and the D- D- weight 25 (g + 1)(g + 26) + 624 g (g + 26) + g (g + 1); the two-by-two border determinant is (g + 1)(g^2 + 26 g + 1) - (g + 1), the product of the off-diagonal-pair factors. The complex real and imaginary product maps give a c minus b d and a d plus b c of the pairs (a, b) and (c, d), and the floor-axis square share is minus b squared.
@phys The G_{D+D+}, G_{D+D-} and G_{D-D-} spectral reconstructions of the dark-border UV lock, the two-by-two border determinant with its soft lambda-one pole cancellation, and the floor-axis real and norm shares are the dark-border readouts of the bosonic tier on the BO.7/BO.10 carrier weights; all shares are exact rationals.
@decl Qubiticks.BO16.Gpp
@decl Qubiticks.BO16.Gpd
@decl Qubiticks.BO16.Gdd
@decl Qubiticks.BO16.detB
@decl Qubiticks.BO16.cRe
@decl Qubiticks.BO16.cIm
@decl Qubiticks.BO16.floorArgSq

@block D.BO.16.3 | The Dark Cesaro Spectral Shares and the Twenty-Four Luminous Nodes | Definition | Math
@type op("pDpDp"), op("pDpDm"), op("pDpLumEach"), op("pDmDm"), op("pDmLumEach") : bb(Q) ; op("nLum") : NN
@semantics op("pDpDp") := 313/338 ; op("pDpDm") := 1/338 ; op("pDpLumEach") := 1/338 ; op("pDmDm") := 195001/211250 ; op("pDmLumEach") := 651/211250 ; op("nLum") := 24
@basis D.BO.16.2, D.BO.16.1, D.BT.1.1, D.BO.10.1
@math The five exact spectral shares are the D+ self-trapping share 313/338, the mixing share 1/338, the per-node D+ luminous weight 1/338, the D- self-trapping share 195001/211250 and the per-node D- luminous weight 651/211250; the luminous-node count of each family is twenty four.
@phys The dark Cesaro spectral shares of the D+ and D- families with their twenty-four luminous nodes, the conservation of each family to one, and the strict self-trapping band 92/100 to 93/100 are the dark-matter trapping and flavour-blindness readouts of the bosonic tier; the shares are exact rationals.
@decl Qubiticks.BO16.pDpDp
@decl Qubiticks.BO16.pDpDm
@decl Qubiticks.BO16.pDpLumEach
@decl Qubiticks.BO16.pDmDm
@decl Qubiticks.BO16.pDmLumEach
@decl Qubiticks.BO16.nLum

@block T.BO.16.1 | The Stone Cayley Unit Circle, the Cleared Quotient, the Puncture and the Cardinal Points | Theorem | Math
@stmt (forall y : bb(Q) ; op("cayRe")(y)^2 + op("cayIm")(y)^2 = op("cayDen")(y)^2) and (forall y : bb(Q) ; op("cayQuotRe")(y) = op("cayDen")(y) and op("cayQuotIm")(y) = 4 y op("cayDen")(y)) and (forall r : bb(Q) ; not (2 r = -(1 - 2 r))) and (forall y : bb(Q) ; op("cayRe")(y) + op("cayDen")(y) = 2) and (op("cayRe")(0) = 1 and op("cayIm")(0) = 0 and op("cayDen")(0) = 1) and (op("cayRe")(1/4) = 0 and op("cayIm")(1/4) = 2 and op("cayDen")(1/4) = 2) and (op("cayIm")(-1/4) = -2 and op("cayDen")(-1/4) = 2)
@basis D.BO.16.1, D.BT.1.1, D.QB.0.1
@math The cleared Cayley pair lies on the Stone unit circle: the sum of the squares of one minus sixteen y squared and eight y equals the square of one plus sixteen y squared. The cleared quotient (1 - 4 i y)(cayRe + i cayIm) equals cayDen times (1 + 4 i y) componentwise: the real part cayQuotRe equals the denominator and the imaginary part cayQuotIm equals four y times the denominator. No finite share eR solves two eR equals minus one minus two eR (the unique puncture obstruction at w = -1), and the real part plus the denominator equals two. The four cardinal points read (1, 0) over 1 at y = 0, (0, 2) over 2 at y = 1/4 and (0, -2) over 2 at y = -1/4.
@phys The Stone unit circle and the cleared Cayley quotient, the unique puncture at w = -1 filled by the Stone point at infinity, and the cardinal points one, i, -i and minus one are the Stone-Cayley compactification readout of the bosonic tier; the values are exact rationals with the dark-sector naming reserved for the cosmological readout.
@proof forall y : bb(Q) ; op("cayRe")(y)^2 + op("cayIm")(y)^2 = op("cayDen")(y)^2 | [D.BO.16.1, D.BT.1.1]
@proof forall y : bb(Q) ; op("cayQuotRe")(y) = op("cayDen")(y) and op("cayQuotIm")(y) = 4 y op("cayDen")(y) | [D.BO.16.1, D.QB.0.1]
@proof forall r : bb(Q) ; not (2 r = -(1 - 2 r)) and forall y : bb(Q) ; op("cayRe")(y) + op("cayDen")(y) = 2 | [D.BO.16.1, D.BT.1.1]
@proof op("cayRe")(0) = 1 and op("cayIm")(0) = 0 and op("cayDen")(0) = 1 and op("cayRe")(1/4) = 0 and op("cayIm")(1/4) = 2 and op("cayDen")(1/4) = 2 and op("cayIm")(-1/4) = -2 and op("cayDen")(-1/4) = 2 | [D.BO.16.1, D.BT.1.1]
@decl Qubiticks.BO16.T_BO_16_1_circle
@decl Qubiticks.BO16.T_BO_16_1_quotient
@decl Qubiticks.BO16.T_BO_16_1_puncture
@decl Qubiticks.BO16.T_BO_16_1_cardinals

@block T.BO.16.2 | The Dark-Border Reconstruction, the Soft-Pole Determinant and the Floor-Axis Minus-One-Twenty-Fifth Lock | Theorem | Math
@stmt (forall g : bb(Q) ; op("Gpp")(g) = 26 (g + 1) and op("Gpd")(g) = 26 and op("Gdd")(g) = 650 (g^2 + 26 g + 1)) and (forall g : bb(Q) ; op("detB")(g) = g (g + 1)(g + 26)) and (forall b : bb(Q) ; op("cRe")(1, b, -b^2, -26 b) = 25 b^2 and op("cRe")(1, 0, -b^2, -26 b) = -b^2 and op("cIm")(1, b, -b^2, -26 b) = -b (b^2 + 26) and (-b^2)^2 + (26 b)^2 = b^2 (b^2 + 676)) and (0 < b^2 ==> 0 < b^2 (b^2 + 676) and (-b^2)(b^2 + 676) = -(b^2 (b^2 + 676)) and (25 b^2)(b^2 + 676) = 25 (b^2 (b^2 + 676)) and (-25)(-b^2) = 25 b^2)
@basis D.BO.16.2, D.BO.7.1, T.BO.7.1, D.BO.10.1, T.BO.10.2, D.BT.1.1
@math The dark-border spectral entries reconstruct exactly to 26 (g + 1), 26 and 650 (g^2 + 26 g + 1): the D+ and D- weights are anchored to the BO7 eigenvectors of lambda-equal-zero and twenty-six, with the normalized weights 1^2/26 = 1/26, 25^2/650 = 25/26, 25(-1)/650 = -1/26 and 1/26 + 25/26 = 1, and to the BO10 D- weights 1/26, 24/25 and 1/650. The two-by-two border determinant before the soft pole cancellation equals g (g + 1)(g + 26), so the soft lambda-equal-one factor (g + 1) cancels off-diagonal. On the floor axis g = i b with the explicit b neq 0 guard (0 < b^2) the real parts of the product (1 + i b)(-b^2 - 26 i b) and of 1 times (-b^2 - 26 i b) are 25 b^2 and minus b^2, the imaginary part is minus b (b^2 + 26), and the squared norm of the line element -b^2 + 26 i b is b^2 (b^2 + 676), certifying the scale-independent minus-one-twenty-fifth lock. The normalized real-part shares factor exactly: (-b^2)(b^2 + 676) = -(b^2 (b^2 + 676)), (25 b^2)(b^2 + 676) = 25 (b^2 (b^2 + 676)) and (-25)(-b^2) = 25 b^2, with the strictly positive norm denominator 0 < b^2 (b^2 + 676) whenever 0 < b^2.
@phys The reconstructed dark-border spectral weights (anchored to the BO7 lambda-zero and twenty-six eigenvectors and the BO10 D- weights), the cancelling soft lambda-one pole in the two-by-two determinant, and the floor-axis real parts with the squared norm certifying Re[G_{D+D-}(i b)] = -1/(b^2 + 676) and -25 times it equal to Re[G_{D+D+}(i b)] are the dark-border UV-lock readout of the bosonic tier; the shares are exact rationals and the b neq 0 guard is the explicit non-zero norm denominator.
@proof forall g : bb(Q) ; op("Gpp")(g) = 26 (g + 1) and op("Gpd")(g) = 26 and op("Gdd")(g) = 650 (g^2 + 26 g + 1) | [D.BO.16.2, D.BO.7.1, T.BO.7.1, D.BO.10.1, T.BO.10.2, D.BT.1.1]
@proof 1^2/26 = 1/26 and 25^2/650 = 25/26 and 25(-1)/650 = -1/26 and 1/26 + 25/26 = 1 | [D.BO.16.2, T.BO.7.1, T.BO.10.2, D.BT.1.1]
@proof forall g : bb(Q) ; op("detB")(g) = g (g + 1)(g + 26) | [D.BO.16.2, D.BO.7.1]
@proof forall b : bb(Q) ; op("cRe")(1, b, -b^2, -26 b) = 25 b^2 and op("cRe")(1, 0, -b^2, -26 b) = -b^2 | [D.BO.16.2, D.BT.1.1]
@proof forall b : bb(Q) ; op("cIm")(1, b, -b^2, -26 b) = -b (b^2 + 26) and (-b^2)^2 + (26 b)^2 = b^2 (b^2 + 676) | [D.BO.16.2, D.BT.1.1]
@proof forall b : bb(Q) ; 0 < b^2 ==> 0 < b^2 (b^2 + 676) and (-b^2)(b^2 + 676) = -(b^2 (b^2 + 676)) and (25 b^2)(b^2 + 676) = 25 (b^2 (b^2 + 676)) and (-25)(-b^2) = 25 b^2 | [D.BO.16.2, D.BT.1.1]
@decl Qubiticks.BO16.T_BO_16_2_reconstruction
@decl Qubiticks.BO16.T_BO_16_2_determinant
@decl Qubiticks.BO16.T_BO_16_2_floor
@decl Qubiticks.BO16.T_BO_16_2_normalized_lock

@block T.BO.16.3 | The Dark Cesaro Self-Trapping and Flavour Blindness | Theorem | Math
@stmt op("pDpDp") = (1 + (12/13)^2)/2 ; op("pDpDp") + op("pDpDm") + 24 op("pDpLumEach") = 1 and op("pDmDm") + op("pDpDm") + 24 op("pDmLumEach") = 1 and op("pDpLumEach") = 1/338 and op("pDmLumEach") = 651/211250 ; 92/100 < op("pDmDm") and op("pDmDm") < op("pDpDp") and op("pDpDp") < 93/100
@basis D.BO.16.3, D.BO.16.2, D.BT.1.1, D.BO.10.1
@math The D+ self-trapping share is the exact sum of squares (1 + (12/13)^2)/2. Each spectral family conserves to one over its twenty-six nodes: the D+ family sums 313/338 + 1/338 + 24 times 1/338 and the D- family sums 195001/211250 + 1/338 + 24 times 651/211250. The per-node luminous weights are exactly 1/338 and 651/211250. The self-trapping chain is strict: 92/100 is below the D- share, the D- share is below the D+ share, and the D+ share is below 93/100, so both families trap over ninety-two percent of their spectral weight with uniform luminous spillover per node.
@phys The dark Cesaro self-trapping band of the D+ and D- families, their exact conservation to one, the D+ sum-of-squares form and the uniform twenty-four-node luminous weights are the dark-matter trapping and flavour-blindness readout of the bosonic tier; the shares are exact rationals.
@proof op("pDpDp") = (1 + (12/13)^2)/2 | [D.BO.16.3, D.BT.1.1]
@proof op("pDpDp") + op("pDpDm") + 24 op("pDpLumEach") = 1 and op("pDmDm") + op("pDpDm") + 24 op("pDmLumEach") = 1 | [D.BO.16.3, D.BT.1.1]
@proof op("pDpLumEach") = 1/338 and op("pDmLumEach") = 651/211250 | [D.BO.16.3]
@proof 92/100 < op("pDmDm") and op("pDmDm") < op("pDpDp") and op("pDpDp") < 93/100 | [D.BO.16.3, D.BT.1.1]
@decl Qubiticks.BO16.T_BO_16_3_sumsq
@decl Qubiticks.BO16.T_BO_16_3_conservation
@decl Qubiticks.BO16.T_BO_16_3_trapping
-/

end BO16

end Qubiticks
