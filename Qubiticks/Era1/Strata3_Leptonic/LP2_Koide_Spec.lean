import Qubiticks.Era1.Strata3_Leptonic.LP1_Chirality_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.2 — SPEC DRAFT (definitions and statements only).

The leptonic capstone: the C3 threefold rotation with its circulant commutant
and rational obstruction, the exact Q(sqrt 2) Koide algebra with its two-defect
law and channel cubic, the twelve-cell family grid with its Koide tangent and
vacuum horizon, and the rung-1 seal angle with the constructive cut-level three
zone e/mu/tau partition and the sector negativity band.  Every object is
constructive over exact rational, Gaussian and cut shares; no square root and
no measured value enters.


The four definition cards D.LP.2.1 through D.LP.2.4 and the four theorem cards
T.LP.2.1 through T.LP.2.4 carry the block lines, the card fields and the
declaration lists.  Eight theorems, eight proofs.

@block D.LP.2.1 | C3 Rotation, Circulant Commutant and Rational Obstruction | Definition | Math
@type op("permC3") : op("Mat3") ; op("circH") : bb(Q) times bb(Q)[i] -> op("Mat3") ; op("circCharPoly") : bb(Q) times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("gCube") : bb(Q)[i] -> bb(Q)[i] ; op("circDisc") : bb(Q)[i] -> bb(Q) ; op("jkBracketSum") : op("Mat4") ; op("cycloPoly3") : bb(Q) -> bb(Q)
@semantics op("permC3") := op("permMat3")(4) ; op("circH")(a, z) := a I_3 + z op("permC3") + z^dagger op("permC3")^dagger ; op("circCharPoly")(a, z, x) := det(x I_3 - op("circH")(a, z)) ; op("gCube")(z) := z^3 ; op("circDisc")(z) := 108 ((z z^dagger)^3 - Re(z^3)^2) ; op("jkBracketSum") := op("bracket")(op("J")(0), op("K")(0)) + op("bracket")(op("J")(1), op("K")(1)) + op("bracket")(op("J")(2), op("K")(2)) ; op("cycloPoly3")(r) := r^2 + r + 1
@basis D.BT.3.3, D.BO.0.1
@math The circulant parameter is the even three-cycle, and the Hermitian circulant is the identity with the cycle and its conjugate transpose weighted by the Gaussian parameters. The characteristic polynomial is the determinant of x times the identity minus the circulant, the Gaussian cube is the third power, the discriminant is 108 times the difference of the cube of the norm square and the square of the real part of the cube, the boost bracket sum is the sum of the three u(4) boost brackets, and the cyclotomic factor is r squared plus r plus one.
@phys The threefold rotation commutes with its two-parameter Hermitian circulant family; its spectrum is controlled by the square of the imaginary part of the cube, and the cyclotomic factor is strictly positive. The boost bracket sum lands in the unique positive sector of the pair algebra.
@decl Qubiticks.LP2.permC3
@decl Qubiticks.LP2.circH
@decl Qubiticks.LP2.circCharPoly
@decl Qubiticks.LP2.gCube
@decl Qubiticks.LP2.circDisc
@decl Qubiticks.LP2.jkBracketSum
@decl Qubiticks.LP2.cycloPoly3

@block D.LP.2.2 | Exact Q(sqrt 2) Koide Algebra, Two-Defect Law and Channel Cubics | Definition | Math
@type op("RatSqrt2") := bb(Q) times bb(Q) ; op("s2Eq") : op("RatSqrt2") times op("RatSqrt2") -> op("Prop") ; op("s2OfRat") : bb(Q) -> op("RatSqrt2") ; op("s2Zero"), op("s2One"), op("sqrt2") : op("RatSqrt2") ; op("s2Add"), op("s2Sub"), op("s2Mul") : op("RatSqrt2") times op("RatSqrt2") -> op("RatSqrt2") ; op("koideRad") : op("RatSqrt2") -> op("RatSqrt2") ; op("defectC1"), op("defectC2") : op("RatSqrt2") times op("RatSqrt2") times op("RatSqrt2") -> op("RatSqrt2") ; op("koideSumR"), op("koideSumSq") : op("RatSqrt2") times op("RatSqrt2") times op("RatSqrt2") -> op("RatSqrt2") ; op("koideRadCubic"), op("koideSqCubic") : bb(Q) times bb(Q) -> bb(Q) ; op("qAbs") : bb(Q) -> bb(Q) ; op("signedSumSq3"), op("absSumSq3") : bb(Q) times bb(Q) times bb(Q) -> bb(Q)
@semantics op("s2Eq")(x, y) <=> (x_1 = y_1 and x_2 = y_2) ; op("s2OfRat")(r) := (r, 0) ; op("s2Zero") := (0, 0) ; op("s2One") := (1, 0) ; op("sqrt2") := (0, 1) ; op("s2Add")(x, y) := (x_1 + y_1, x_2 + y_2) ; op("s2Sub")(x, y) := (x_1 - y_1, x_2 - y_2) ; op("s2Mul")(x, y) := (x_1 y_1 + 2 x_2 y_2, x_1 y_2 + x_2 y_1) ; op("koideRad")(c) := op("s2Add")(op("s2One"), op("s2Mul")(op("sqrt2"), c)) ; op("defectC1")(c_0, c_1, c_2) := op("s2Add")(c_0, op("s2Add")(c_1, c_2)) ; op("defectC2")(c_0, c_1, c_2) := op("s2Sub")(op("s2Mul")(op("s2OfRat")(2), op("s2Add")(op("s2Mul")(c_0, c_0), op("s2Add")(op("s2Mul")(c_1, c_1), op("s2Mul")(c_2, c_2)))), op("s2OfRat")(3)) ; op("koideSumR")(c_0, c_1, c_2) := op("s2Add")(op("koideRad")(c_0), op("s2Add")(op("koideRad")(c_1), op("koideRad")(c_2))) ; op("koideSumSq")(c_0, c_1, c_2) := op("s2Add")(op("s2Mul")(op("koideRad")(c_0), op("koideRad")(c_0)), op("s2Add")(op("s2Mul")(op("koideRad")(c_1), op("koideRad")(c_1)), op("s2Mul")(op("koideRad")(c_2), op("koideRad")(c_2)))) ; op("koideRadCubic")(r, gamma) := 2 (r - 1)^3 - 3 (r - 1) - gamma ; op("koideSqCubic")(z, gamma) := 4 z^3 - 24 z^2 + (21 - 12 gamma) z - (gamma - 1)^2 ; op("qAbs")(r) := abs(r) ; op("signedSumSq3")(r_0, r_1, r_2) := (r_0 + r_1 + r_2)^2 ; op("absSumSq3")(r_0, r_1, r_2) := (abs(r_0) + abs(r_1) + abs(r_2))^2
@basis D.LP.1.4, D.BT.1.1
@math The quadratic extension is a pair of rational shares with componentwise equality and addition, and multiplication adds twice the second components. The Koide radius is one plus the square-root-two multiple of a cosine defect, the first defect sum is the sum of the three cosines, the second is twice the sum of their squares minus three, the radius and squared-radius sums are the three-term sums, and the two channel cubics are the stated cubic polynomials. The absolute value selects a sign, and the two sum squares are the squares of the signed sum and of the absolute-value sum.
@phys The exact square root of two closes the Koide algebra without numeric approximations; the two defect sums control the sum and sum of squares of the radii, and the channel cubics encode the rung-one three-family channel. The absolute-value square bounds the signed sum square.
@decl Qubiticks.LP2.RatSqrt2
@decl Qubiticks.LP2.s2Eq
@decl Qubiticks.LP2.s2OfRat
@decl Qubiticks.LP2.s2Zero
@decl Qubiticks.LP2.s2One
@decl Qubiticks.LP2.sqrt2
@decl Qubiticks.LP2.s2Add
@decl Qubiticks.LP2.s2Sub
@decl Qubiticks.LP2.s2Mul
@decl Qubiticks.LP2.koideRad
@decl Qubiticks.LP2.defectC1
@decl Qubiticks.LP2.defectC2
@decl Qubiticks.LP2.koideSumR
@decl Qubiticks.LP2.koideSumSq
@decl Qubiticks.LP2.koideRadCubic
@decl Qubiticks.LP2.koideSqCubic
@decl Qubiticks.LP2.qAbs
@decl Qubiticks.LP2.signedSumSq3
@decl Qubiticks.LP2.absSumSq3

@block D.LP.2.3 | Twelve-Cell Family Grid, Koide Tangent and Vacuum Horizon | Definition | Math
@type op("nColCells"), op("nLHCells"), op("nCPCells"), op("nCPNuCells"), op("nGridCells"), op("nLepCells"), op("nNuCells") : NN ; op("gridRatio") : NN times bb(Q) -> bb(Q) ; op("qTwoThirds"), op("qSevenTwelfths"), op("qFourSevenths"), op("epsVacSplit") : bb(Q)
@semantics op("nColCells") := 3 ; op("nLHCells") := 2 ; op("nCPCells") := 2 ; op("nCPNuCells") := 1 ; op("nGridCells") := op("nColCells") * op("nLHCells") * op("nCPCells") ; op("nLepCells") := op("ifaceRank")(op("S")) ; op("nNuCells") := op("ifaceRank")(op("W")) + op("ifaceRank")(op("Jm")) + op("ifaceRank")(op("Dm")) ; op("gridRatio")(n, w) := n/12 + w ; op("qTwoThirds") := 2/3 ; op("qSevenTwelfths") := 7/12 ; op("qFourSevenths") := 4/7 ; op("epsVacSplit") := (10 - 6)/16
@basis D.BO.2.1, D.LP.1.1
@math The colour, left-handed and CP cell counts multiply to the twelve-cell grid, the lepton cell count is the rank of the octet interface, and the neutrino count is the sum of the ranks of the W, J minus and D minus interfaces. The grid ratio is the cell count divided by twelve plus a drift share, and the four rational fractions and vacuum split share are listed exactly.
@phys The family grid has twelve cells with one CP neutrino cell, the lepton count eight and the neutrino count seven; the grid ratio approaches two thirds and seven twelfths without drift, and the vacuum split share is one quarter.
@decl Qubiticks.LP2.nColCells
@decl Qubiticks.LP2.nLHCells
@decl Qubiticks.LP2.nCPCells
@decl Qubiticks.LP2.nCPNuCells
@decl Qubiticks.LP2.nGridCells
@decl Qubiticks.LP2.nLepCells
@decl Qubiticks.LP2.nNuCells
@decl Qubiticks.LP2.gridRatio
@decl Qubiticks.LP2.qTwoThirds
@decl Qubiticks.LP2.qSevenTwelfths
@decl Qubiticks.LP2.qFourSevenths
@decl Qubiticks.LP2.epsVacSplit

@block D.LP.2.4 | Rung-One Seal Angle, Cut Three-Zone Partition and Sector Negativity Band | Definition | Math
@type op("qFiveSixths") : bb(Q) ; op("piTwelfthCut"), op("piSixthCut"), op("piQuarterCut"), op("piHalfCutLP"), op("threePiQuarterCut"), op("fivePiSixthCut") : op("Cut") ; op("theta0Cut"), op("theta1Cut"), op("theta2PolarCut") : bb(Q) -> op("Cut") ; op("inNegBandCut") : NN -> op("Prop") ; op("rotStep3") : op("Fin")(3) -> op("Fin")(3) ; op("inHadronicBandEps") : bb(Q) -> op("Prop")
@semantics op("qFiveSixths") := 5/6 ; op("piTwelfthCut") := (1/12) pi ; op("piSixthCut") := (1/6) pi ; op("piQuarterCut") := (1/4) pi ; op("piHalfCutLP") := (1/2) pi ; op("threePiQuarterCut") := (3/4) pi ; op("fivePiSixthCut") := (5/6) pi ; op("theta0Cut")(delta) := (1/6) pi - delta ; op("theta1Cut")(delta) := (5/6) pi - delta ; op("theta2PolarCut")(delta) := (1/2) pi + delta ; op("inNegBandCut")(rho) <=> (rho/2) pi < 4 and 4 < (3 rho/2) pi ; op("rotStep3")(k) := op("perm3")(4, k) ; op("inHadronicBandEps")(eps) <=> op("omegaSq")(eps)^2 <= 1/2
@basis D.BT.3.3, D.LP.1.4
@math The seal cuts are the rational multiples of the located pi cut from one twelfth to five sixths, the three zone angles subtract a share from the pi sixth and five pi sixth cuts and add it to the half-pi cut, the negativity band is the open interval from rho half pi to three rho half pi around four, the rotation step is the even three-cycle of the colour permutation group, and the hadronic band bounds the squared conformal factor by one half.
@phys The three zone partition places the polar angle between pi over two and three pi over four, the first zone below pi over four and the second above three pi over four. Only rank one interfaces lie in the negativity band, and the threefold rotation returns after three steps.
@decl Qubiticks.LP2.qFiveSixths
@decl Qubiticks.LP2.piTwelfthCut
@decl Qubiticks.LP2.piSixthCut
@decl Qubiticks.LP2.piQuarterCut
@decl Qubiticks.LP2.piHalfCutLP
@decl Qubiticks.LP2.threePiQuarterCut
@decl Qubiticks.LP2.fivePiSixthCut
@decl Qubiticks.LP2.theta0Cut
@decl Qubiticks.LP2.theta1Cut
@decl Qubiticks.LP2.theta2PolarCut
@decl Qubiticks.LP2.inNegBandCut
@decl Qubiticks.LP2.rotStep3
@decl Qubiticks.LP2.inHadronicBandEps

@block T.LP.2.1 | C3 Rotation, Circulant Spectrum and Rational Obstruction | Theorem | Math
@stmt op("mEq")(op("permC3")^3, I_3) ; det(op("permC3")) = 1 ; op("mEq")(op("jkBracketSum"), 2 op("Sigma")) ; op("Epp")(op("jkBracketSum")) ; (forall a in bb(Q), z in bb(Q)[i] : op("Herm")(op("circH")(a, z)) and op("mEq")(op("comm")(op("circH")(a, z), op("permC3")), 0)) ; (forall H in op("Mat3") : op("Herm")(H) and op("mEq")(op("comm")(H, op("permC3")), 0) ==> exists a in bb(Q), z in bb(Q)[i] : op("mEq")(H, op("circH")(a, z))) ; (forall a in bb(Q), z in bb(Q)[i], x in bb(Q)[i] : op("circCharPoly")(a, z, x) = (x - a)^3 - 3 abs(z)^2 (x - a) - 2 Re(op("gCube")(z))) ; (forall z in bb(Q)[i] : op("circDisc")(z) = 108 (Im(op("gCube")(z)))^2 and 0 <= op("circDisc")(z)) ; (forall r in bb(Q) : 0 < op("cycloPoly3")(r))
@basis D.LP.2.1, D.BT.3.3, D.BO.0.1
@math The even three-cycle cubes to the identity, its determinant is one, the boost bracket sum equals twice the signature operator and lies in the positive sector, and the Hermitian circulant is Hermitian and commutes with the cycle for every parameter pair. Conversely every Hermitian matrix commuting with the cycle is a circulant H(a, z). The characteristic polynomial is the cube of x minus a minus three norm-square times x minus a minus two real parts of the cube; the discriminant is 108 times the square of the imaginary part of the cube and is nonnegative; r squared plus r plus one is strictly positive on every share.
@phys The threefold rotation's commutant is exactly the two-parameter Hermitian circulant family, with a rational discriminant controlled by the imaginary part of the Gaussian cube. The cyclotomic factor never vanishes on the exact shares.
@proof op("permC3")^3 = I_3 ; det(op("permC3")) = 1 ; op("jkBracketSum") = 2 op("Sigma") | [D.LP.2.1]
@proof op("Herm")(op("circH")(a, z)) ; op("comm")(op("circH")(a, z), op("permC3")) = 0 | [D.LP.2.1]
@proof op("Herm")(H) and op("comm")(H, op("permC3")) = 0 ==> H = op("circH")(H_00, H_10) | [D.LP.2.1]
@proof op("circCharPoly")(a, z, x) = (x - a)^3 - 3 abs(z)^2 (x - a) - 2 Re(op("gCube")(z)) ; op("circDisc")(z) = 108 (Im(op("gCube")(z)))^2 >= 0 | [D.LP.2.1]
@proof 4 op("cycloPoly3")(r) = (2 r + 1)^2 + 3 > 0 | [D.LP.2.1]
@decl Qubiticks.LP2.T_LP_2_1_c3_commutant
@decl Qubiticks.LP2.T_LP_2_1_circ_cubic

@block T.LP.2.2 | Exact Koide Algebra, Two-Defect Law and Channel Cubics | Theorem | Math
@stmt op("sqrt2")^2 = 2 ; (forall x in op("RatSqrt2"), y in op("RatSqrt2"), z in op("RatSqrt2") : op("koideSumR")(x, y, z) = 3 + op("sqrt2") op("defectC1")(x, y, z)) ; (forall x in op("RatSqrt2"), y in op("RatSqrt2"), z in op("RatSqrt2") : op("koideSumSq")(x, y, z) = 6 + 2 op("sqrt2") op("defectC1")(x, y, z) + op("defectC2")(x, y, z)) ; (forall x in op("RatSqrt2"), y in op("RatSqrt2"), z in op("RatSqrt2") : (3 op("koideSumSq")(x, y, z) = 2 (op("koideSumR")(x, y, z))^2 <=> 3 op("defectC2")(x, y, z) = 6 op("sqrt2") op("defectC1")(x, y, z) + 4 (op("defectC1")(x, y, z))^2)) ; (forall x in op("RatSqrt2"), y in op("RatSqrt2"), z in op("RatSqrt2") : op("defectC1")(x, y, z) = 0 ==> op("defectC2")(x, y, z) = 0 ==> op("koideSumR")(x, y, z) = 3 and op("koideSumSq")(x, y, z) = 6 and 3 op("koideSumSq")(x, y, z) = 2 (op("koideSumR")(x, y, z))^2) ; (forall r in bb(Q), gamma in bb(Q) : op("koideRadCubic")(r, gamma) = 0 ==> op("koideSqCubic")(r * r, gamma) = 0) ; (forall w in bb(Q), j in op("Fin")(3) : 2 (w * j) = 3 w ==> w = 0) ; (forall r_0 in bb(Q), r_1 in bb(Q), r_2 in bb(Q) : op("signedSumSq3")(r_0, r_1, r_2) <= op("absSumSq3")(r_0, r_1, r_2)) ; (forall r_0 in bb(Q), r_1 in bb(Q), r_2 in bb(Q) : 0 <= r_0 and 0 <= r_1 and 0 <= r_2 ==> op("signedSumSq3")(r_0, r_1, r_2) = op("absSumSq3")(r_0, r_1, r_2))
@basis D.LP.2.2, D.BT.1.1
@math The square of the exact square root of two is two. The Koide radius sum equals three plus the square-root-two multiple of the first defect sum, the squared-radius sum equals six plus twice the square-root-two first defect sum plus the second defect sum, and the Koide identity is equivalent to the stated defect identity. If both defect sums vanish, the radius sum is three, the squared sum is six, and the stated Koide product identity holds. The radius channel cubic implies the squared channel cubic; the drift obstruction kills the drift; the signed sum square is bounded by the absolute-value sum square with equality when all three shares are nonnegative.
@phys The exact quadratic extension carries the Koide algebra without choosing an approximation to the square root, and the two defect sums isolate the regular Koide configuration. The channel cubic descends from radius to squared radius, and the signed-sum bound controls the triangle inequality.
@proof op("s2Mul")(op("sqrt2"), op("sqrt2")) = op("s2OfRat")(2) | [D.LP.2.2]
@proof op("koideSumR")(c_0, c_1, c_2) = 3 + op("sqrt2") op("defectC1")(c_0, c_1, c_2) ; op("koideSumSq")(c_0, c_1, c_2) = 6 + 2 op("sqrt2") op("defectC1")(c_0, c_1, c_2) + op("defectC2")(c_0, c_1, c_2) | [D.LP.2.2]
@proof 3 op("koideSumSq") = 2 op("koideSumR")^2 <=> 3 op("defectC2") = 6 op("sqrt2") op("defectC1") + 4 op("defectC1")^2 | [D.LP.2.2]
@proof op("koideRadCubic")(r, gamma) = 0 ==> op("koideSqCubic")(r * r, gamma) = 0 ; op("qEq")(w, 0) | [D.LP.2.2]
@proof op("qLe")(op("signedSumSq3")(r_0, r_1, r_2), op("absSumSq3")(r_0, r_1, r_2)) | [D.LP.2.2]
@decl Qubiticks.LP2.T_LP_2_2_koide_defects
@decl Qubiticks.LP2.T_LP_2_2_cubic_drift

@block T.LP.2.3 | Twelve-Cell Family Grid, Koide Tangent and Vacuum Horizon | Theorem | Math
@stmt op("nGridCells") = 12 ; op("nGridCells") = 2 * op("E_int") ; op("nGridCells") = op("ifaceRank")(op("Jp")) * 4 ; op("nLepCells") = 8 ; op("nNuCells") = 7 ; op("nNuCells") + 1 = op("nLepCells") ; op("nCPNuCells") + 1 = op("nCPCells") ; op("gridRatio")(op("nLepCells"), 0) = op("qTwoThirds") ; op("gridRatio")(op("nNuCells"), 0) = op("qSevenTwelfths") ; (forall n in NN, w in bb(Q) : 0 < w ==> op("gridRatio")(n, w) != op("gridRatio")(n, 0)) ; 3 * (1/2 * op("qTwoThirds")) = 1 ; 3 * (op("qFourSevenths") * op("qSevenTwelfths")) = 1 ; 1 + 3/4 = op("qSevenTwelfths") * 3 ; (forall t in bb(Q) : t^2 = 4 t - 1 ==> 3 (1 + t^2) = 2 (1 + t)^2) ; op("epsVacSplit") = 1/4 ; op("omegaSq")(op("epsVacSplit")) = 0 ; op("inHadronicBandEps")(op("epsVacSplit"))
@basis D.LP.2.3, D.LP.1.1, D.BO.2.1
@math The grid has twelve cells, is twice the interaction count and four times the J-plus rank; the lepton count is eight and the neutrino count seven, with the CP neutrino cell one and the CP cells two. The lepton and neutrino grid ratios at zero drift are two thirds and seven twelfths, and a positive drift changes the ratio. Three times the half of two thirds is one, three times four sevenths times seven twelfths is one, one plus three quarters is seven twelfths times three, the Koide tangent equation implies the stated quadratic identity, the vacuum split share is one quarter, the conformal factor at that split vanishes, and the resulting point lies in the hadronic band.
@phys The twelve-cell family grid pairs eight lepton cells with seven neutrino cells and one CP neutrino cell, and its zero-drift ratios are exactly two thirds and seven twelfths. The Koide tangent line meets the circle at the vacuum split share one quarter, where the conformal factor vanishes.
@proof op("nColCells") = 3 ; op("nLHCells") = 2 ; op("nCPCells") = 2 ; op("nCPNuCells") = 1 ; op("nGridCells") = 12 | [D.LP.2.3]
@proof op("nLepCells") = 8 ; op("nNuCells") = 7 ; op("nNuCells") + 1 = op("nLepCells") ; op("nCPNuCells") + 1 = op("nCPCells") | [D.LP.2.3]
@proof op("gridRatio")(8, 0) = 2/3 ; op("gridRatio")(7, 0) = 7/12 | [D.LP.2.3]
@proof op("epsVacSplit") = 1/4 ; op("omegaSq")(op("epsVacSplit")) = 0 | [D.LP.2.3]
@proof op("qEq")(t^2, 4 t - 1) ==> op("qEq")(3 (1 + t^2), 2 (1 + t)^2) | [D.LP.2.3]
@decl Qubiticks.LP2.T_LP_2_3_family_grid
@decl Qubiticks.LP2.T_LP_2_3_tangent_vacuum

@block T.LP.2.4 | Cut Three-Zone Partition, Rotation Order and Negativity Band | Theorem | Math
@stmt (forall delta in bb(Q) : 0 < delta and delta < op("piTwelfthCut") ==> 0 < op("theta0Cut")(delta) and op("theta0Cut")(delta) < op("piQuarterCut")) ; (forall delta in bb(Q) : 0 < delta and delta < op("piTwelfthCut") ==> op("threePiQuarterCut") < op("theta1Cut")(delta) and op("theta1Cut")(delta) < pi) ; (forall delta in bb(Q) : 0 < delta and delta < op("piTwelfthCut") ==> op("piHalfCutLP") < op("theta2PolarCut")(delta) and op("theta2PolarCut")(delta) < op("threePiQuarterCut")) ; op("deltaQ") < op("piTwelfthCut") ; op("deltaNu") < op("piTwelfthCut") ; op("deltaL") < op("piTwelfthCut") ; (forall k in op("Fin")(3) : op("rotStep3")(op("rotStep3")(op("rotStep3")(k))) = k) ; op("permSign3")(4) = 1 ; (forall A in op("Interface9") : op("inNegBandCut")(op("ifaceRank")(A)) <=> op("ifaceRank")(A) = 1) ; (forall A in op("Interface9") : (op("ifaceRank")(A) * (1/2)) pi != 4) ; (forall A in op("Interface9") : op("ifaceRank")(A) pi != 4) ; (2 * op("C_q")) op("deltaNu") = 4 ; op("C_q") op("deltaNu") = 2 ; (7) forall j in op("Fin")(3), delta in bb(Q) : op("theta")(j, delta) = op("phi")((j + 1) mod 3, delta) - (pi/2 + 2 delta) ; op("permSign")(4) = 1 and op("causalOrder")(4) ; forall p : op("permSign")(p) = 1 and op("nontrivialFamilyTransfer")(p) and op("causalOrder")(p) ==> p = 4 ; forall p : op("permSign")(p) = 1 and op("perm3")(p, 0) = 1 ==> p = 4 ; op("perm3")(3, 1) = 2 and op("perm3")(3, 2) = 1 and op("permSign")(3) = -1 and not op("causalOrder")(3)
@basis D.LP.2.4, D.LP.2.3, D.BT.3.3
@math The six cut-level zone inequalities hold for every positive share below pi over twelve: the first zone cut is positive and below the quarter-pi cut, the second zone cut lies above the three-quarter-pi cut and below pi, and the polar cut lies above the half-pi cut and below the three-quarter-pi cut. The three small angle shares lie below pi over twelve, the rotation step has order three, and the plus permutation sign is one. The negativity band selects exactly the rank-one interfaces, neither the half-rank nor the full-rank product equals four, and the capacity-dilation products give four and two.
@phys The constructive three-zone partition of the leptonic angle is placed strictly inside the first, second and polar bands, while the three small angles stay near the origin. Only the rank-one interfaces carry a negative sector, and the capacity-dilation identity fixes the two rational products of the neutrino defect.
@proof op("cAdd")(op("cMul")(op("ofRat")(p), pi), op("cMul")(op("ofRat")(q), pi)) = op("cMul")(op("ofRat")(p + q), pi) | [D.LP.2.4]
@proof op("cLt")(a, op("cSub")(b, op("ofRat")(r))) <=> op("cLt")(op("cAdd")(a, op("ofRat")(r)), b) | [D.LP.2.4]
@proof 0 < delta and op("cLt")(delta, op("piTwelfthCut")) ==> op("cLt")(0, op("theta0Cut")(delta)) and op("cLt")(op("theta0Cut")(delta), op("piQuarterCut")) | [D.LP.2.4]
@proof op("inNegBandCut")(rho) <=> rho = 1 | [D.LP.2.4]
@proof op("qEq")(op("qMul")(op("qOfInt")(2 op("C_q")), op("deltaNu")), 4) ; op("qEq")(op("qMul")(op("qOfInt")(op("C_q")), op("deltaNu")), 2) | [D.LP.2.4]
@proof op("permSign")(4) = 1 and op("causalOrder")(4) ; forall p : op("permSign")(p) = 1 and op("nontrivialFamilyTransfer")(p) and op("causalOrder")(p) ==> p = 4 ; forall p : op("permSign")(p) = 1 and op("perm3")(p, 0) = 1 ==> p = 4 ; op("perm3")(3, 1) = 2 and op("perm3")(3, 2) = 1 and op("permSign")(3) = -1 | [D.LP.2.4, D.QB.0.4, D.LP.1.3]
@decl Qubiticks.LP2.T_LP_2_4_three_zones_cut
@decl Qubiticks.LP2.T_LP_2_4_negativity_seal
@decl Qubiticks.LP2.T_LP_2_4_orientation
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP2

/-! ## D.LP.2.1 — the C3 rotation, the circulant commutant H(a, z) and the rational obstruction -/

/-- The threefold rotation in the permutation copy: the even three-cycle. -/
def permC3 : BO0.Mat3 := BO0.permMat3 (4 : Fin 6)

/-- The Hermitian circulant H(a, z) = a I3 + z P + z^* P^dagger. -/
def circH (a : RatV3) (z : GaussianRat) : BO0.Mat3 :=
  mAdd (mScale (gOfRat a) BO0.I3)
    (mAdd (mScale z permC3) (mScale (gConj z) (dagger permC3)))

/-- The characteristic polynomial of the circulant at the Gaussian parameter x. -/
def circCharPoly (a : RatV3) (z x : GaussianRat) : GaussianRat :=
  BO0.det3 (mSub (mScale x BO0.I3) (circH a z))

/-- The Gaussian cube. -/
def gCube (z : GaussianRat) : GaussianRat := gMul z (gMul z z)

/-- The exact rational circulant discriminant 108 (|z|^6 - (Re z^3)^2). -/
def circDisc (z : GaussianRat) : RatV3 :=
  qSub (qMul (qOfInt 108) (QB2.qPow (BO0.gNormSq z) 3))
    (qMul (qOfInt 108) (qMul (gCube z).1 (gCube z).1))

/-- The sum of the three u(4) boost brackets [J_i, K_i]. -/
def jkBracketSum : Mat4 :=
  mAdd (QB0.u4Bracket (QB0.J 0) (QB0.K 0))
    (mAdd (QB0.u4Bracket (QB0.J 1) (QB0.K 1))
      (QB0.u4Bracket (QB0.J 2) (QB0.K 2)))

/-- The cubic cyclotomic factor r^2 + r + 1. -/
def cycloPoly3 (r : RatV3) : RatV3 := qAdd (qMul r r) (qAdd r qOne)

/-! ## D.LP.2.2 — the exact Q(sqrt 2) Koide algebra, the two-defect law, the channel cubic and the drift obstruction -/

/-- The exact quadratic extension Q(sqrt 2), as a pair a + b sqrt 2. -/
abbrev RatSqrt2 := RatV3 × RatV3

/-- Equality in the quadratic extension is componentwise share equality. -/
def s2Eq (x y : RatSqrt2) : Prop := qEq x.1 y.1 ∧ qEq x.2 y.2

/-- The rational embedding r in Q(sqrt 2). -/
def s2OfRat (r : RatV3) : RatSqrt2 := (r, qZero)

/-- The zero of Q(sqrt 2). -/
def s2Zero : RatSqrt2 := (qZero, qZero)

/-- The one of Q(sqrt 2). -/
def s2One : RatSqrt2 := (qOne, qZero)

/-- The square root of two in Q(sqrt 2). -/
def sqrt2 : RatSqrt2 := (qZero, qOne)

/-- Addition in Q(sqrt 2). -/
def s2Add (x y : RatSqrt2) : RatSqrt2 := (qAdd x.1 y.1, qAdd x.2 y.2)

/-- Subtraction in Q(sqrt 2). -/
def s2Sub (x y : RatSqrt2) : RatSqrt2 := (qSub x.1 y.1, qSub x.2 y.2)

/-- Multiplication in Q(sqrt 2). -/
def s2Mul (x y : RatSqrt2) : RatSqrt2 :=
  (qAdd (qMul x.1 y.1) (qMul qTwo (qMul x.2 y.2)),
    qAdd (qMul x.1 y.2) (qMul x.2 y.1))

/-- The Koide radius 1 + sqrt 2 c. -/
def koideRad (c : RatSqrt2) : RatSqrt2 := s2Add s2One (s2Mul sqrt2 c)

/-- The first cosine defect sum C1 = c0 + c1 + c2. -/
def defectC1 (c0 c1 c2 : RatSqrt2) : RatSqrt2 :=
  s2Add c0 (s2Add c1 c2)

/-- The second cosine defect sum C2 = sum (2 c_j^2 - 1). -/
def defectC2 (c0 c1 c2 : RatSqrt2) : RatSqrt2 :=
  s2Sub (s2Mul (s2OfRat qTwo)
      (s2Add (s2Mul c0 c0) (s2Add (s2Mul c1 c1) (s2Mul c2 c2))))
    (s2OfRat qThree)

/-- The sum of the three Koide radii. -/
def koideSumR (c0 c1 c2 : RatSqrt2) : RatSqrt2 :=
  s2Add (koideRad c0) (s2Add (koideRad c1) (koideRad c2))

/-- The sum of the three squared Koide radii. -/
def koideSumSq (c0 c1 c2 : RatSqrt2) : RatSqrt2 :=
  s2Add (s2Mul (koideRad c0) (koideRad c0))
    (s2Add (s2Mul (koideRad c1) (koideRad c1))
      (s2Mul (koideRad c2) (koideRad c2)))

/-- The channel cubic in the radius. -/
def koideRadCubic (r gam : RatV3) : RatV3 :=
  qSub (qSub (qMul qTwo (QB2.qPow (qSub r qOne) 3))
      (qMul qThree (qSub r qOne))) gam

/-- The channel cubic in the squared radius. -/
def koideSqCubic (z gam : RatV3) : RatV3 :=
  qSub
    (qAdd
      (qSub (qMul qFour (QB2.qPow z 3)) (qMul (qOfInt 24) (qMul z z)))
      (qMul (qSub (qOfInt 21) (qMul (qOfInt 12) gam)) z))
    (qMul (qSub gam qOne) (qSub gam qOne))

/-- The exact absolute value of a rational share. -/
def qAbs (r : RatV3) : RatV3 := if QB0.qLtB r qZero then qNeg r else r

/-- The square of the signed three-term sum. -/
def signedSumSq3 (r0 r1 r2 : RatV3) : RatV3 :=
  qMul (qAdd r0 (qAdd r1 r2)) (qAdd r0 (qAdd r1 r2))

/-- The square of the three-term sum of absolute values. -/
def absSumSq3 (r0 r1 r2 : RatV3) : RatV3 :=
  qMul (qAdd (qAbs r0) (qAdd (qAbs r1) (qAbs r2)))
    (qAdd (qAbs r0) (qAdd (qAbs r1) (qAbs r2)))

/-! ## D.LP.2.3 — the twelve-cell family grid, the Koide tangent identity and the vacuum horizon split -/

/-- The colour cell count. -/
def nColCells : Nat := 3

/-- The left-handed cell count. -/
def nLHCells : Nat := 2

/-- The CP cell count. -/
def nCPCells : Nat := 2

/-- The CP neutrino cell count. -/
def nCPNuCells : Nat := 1

/-- The total twelve-cell family grid. -/
def nGridCells : Nat := nColCells * nLHCells * nCPCells

/-- The lepton cell count. -/
def nLepCells : Nat := BO2.ifaceRank .S

/-- The neutrino cell count. -/
def nNuCells : Nat :=
  BO2.ifaceRank .W + BO2.ifaceRank .Jm + BO2.ifaceRank .Dm

/-- The grid ratio N_f / 12 + w_f. -/
def gridRatio (n : Nat) (w : RatV3) : RatV3 :=
  qAdd (qMul (qOfInt n) QB2.qTwelfth) w

/-- Two thirds. -/
def qTwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- Seven twelfths. -/
def qSevenTwelfths : RatV3 := ⟨7, 12, by decide⟩

/-- Four sevenths. -/
def qFourSevenths : RatV3 := ⟨4, 7, by decide⟩

/-- The vacuum split share (10 - 6) / 16 = 1 / 4. -/
def epsVacSplit : RatV3 := qMul (qOfInt (10 - 6)) qSixteenth

/-! ## D.LP.2.4 — the rung-1 seal angle, the constructive cut three-zone e/mu/tau partition and the sector negativity band -/

/-- Five sixths. -/
def qFiveSixths : RatV3 := ⟨5, 6, by decide⟩

/-- The pi-twelfth cut. -/
def piTwelfthCut : Cut := cMul (ofRat QB2.qTwelfth) piCut

/-- The pi-sixth cut. -/
def piSixthCut : Cut := cMul (ofRat QB1.qSixth) piCut

/-- The quarter-pi cut. -/
def piQuarterCut : Cut := cMul (ofRat qQuarter) piCut

/-- The half-pi cut. -/
def piHalfCutLP : Cut := cMul (ofRat qHalf) piCut

/-- The three-quarter-pi cut. -/
def threePiQuarterCut : Cut := cMul (ofRat QB2.qThreeQuarters) piCut

/-- The five-sixth-pi cut. -/
def fivePiSixthCut : Cut := cMul (ofRat qFiveSixths) piCut

/-- The first zone angle pi / 6 - delta. -/
def theta0Cut (delta : RatV3) : Cut := cSub piSixthCut (ofRat delta)

/-- The second zone angle 5 pi / 6 - delta. -/
def theta1Cut (delta : RatV3) : Cut := cSub fivePiSixthCut (ofRat delta)

/-- The polar zone angle pi / 2 + delta. -/
def theta2PolarCut (delta : RatV3) : Cut := cAdd piHalfCutLP (ofRat delta)

/-- The cut-level sector negativity band pi / 2 < 4 / rho < 3 pi / 2. -/
def inNegBandCut (rho : Nat) : Prop :=
  cLt (cMul (ofRat (qMul (qOfInt rho) qHalf)) piCut) (ofRat qFour) ∧
  cLt (ofRat qFour)
    (cMul (ofRat (qMul (qOfInt rho) QB0.qThreeHalves)) piCut)

/-- The cyclic rotation of the three zones. -/
def rotStep3 (k : Fin 3) : Fin 3 := BO0.perm3 (4 : Fin 6) k

/-- The hadronic-band condition on the squared conformal factor. -/
def inHadronicBandEps (eps : RatV3) : Prop :=
  qLe (qMul (QB1.omegaSq eps) (QB1.omegaSq eps)) qHalf

/-! ## Orientation A — the family-read map and its causal orientation -/

/-- Four thirds as an exact share. -/
def qFourThirdsLP : RatV3 := ⟨4, 3, by decide⟩

/-- The zero-drift family phase of label j: delta + 2 pi j / 3 as a cut. -/
def phiCut (j : Fin 3) (delta : RatV3) : Cut :=
  if j.val = 0 then ofRat delta
  else if j.val = 1 then cAdd (ofRat delta) (cMul (ofRat qTwoThirds) piCut)
  else cAdd (ofRat delta) (cMul (ofRat qFourThirdsLP) piCut)

/-- The family-read angle of phase k: phi_k - (pi/2 + 2 delta). -/
def familyReadRaw (k : Fin 3) (delta : RatV3) : Cut :=
  cSub (phiCut k delta) (cAdd piHalfCutLP (ofRat (qAdd delta delta)))

/-- The family-read map for a candidate family permutation p. -/
def familyReadPerm (p : Fin 6) (j : Fin 3) (delta : RatV3) : Cut :=
  familyReadRaw (BO0.perm3 p j) delta

/-- The claimed proper family-read map, with the C3 cyclic shift +1. -/
def familyRead (j : Fin 3) (delta : RatV3) : Cut :=
  familyReadPerm (4 : Fin 6) j delta

/-- The causal steps of a phase label.  On the Koide circle
φ_j = δ + 2πj/3 for 0 < δ < π/12, the three slots occupy the quadrants:
slot 0 has cos φ_0 > 0 (matter pole; neutral phase, no J step);
slot 1 has cos φ_1 < 0 and sin φ_1 > 0 (left-antimatter, J+);
slot 2 has cos φ_2 < 0 and sin φ_2 < 0 (right-antimatter, J-).
Thus phase 1 contributes J+ and phase 2 contributes J-.  The cut-level
quadrant signs are those of T.LP.2.4 and the BT.3.2 trigonometric tier. -/
def phaseSteps (k : Fin 3) : List LP1.JStep :=
  if k.val = 1 then [LP1.JStep.Jp]
  else if k.val = 2 then [LP1.JStep.Jm]
  else []

/-- The causal word of a family permutation: read the images of the family
labels 0, 1, 2 in order and keep the J+ and J- phases. -/
def causalWord (p : Fin 6) : List LP1.JStep :=
  phaseSteps (BO0.perm3 p 0) ++
    (phaseSteps (BO0.perm3 p 1) ++ phaseSteps (BO0.perm3 p 2))

/-- The causal order of a family permutation: its two-step word must be the
admissible alternating word J+ J- of T.LP.1.3. -/
def causalOrder (p : Fin 6) : Prop :=
  LP1.isAdmissibleWord (causalWord p) = true

/-- A family transfer is nontrivial when it moves at least one family label. -/
def nontrivialFamilyTransfer (p : Fin 6) : Prop :=
  ∃ j : Fin 3, BO0.perm3 p j ≠ j

/-! ## T.LP.2.1 — the C3 rotation, the circulant spectrum and the rational obstruction -/

/-- The even three-cycle squares to the inverse, its cube is the identity, its
permutation sign is plus one and its determinant is one; the boost bracket sum is
twice the Sigma operator; the circulant Hermitian commutant is exactly the
two-parameter family H(a, z). -/
def T_LP_2_1_c3_commutant_stmt : Prop :=
  mEq (mMul permC3 (mMul permC3 permC3)) BO0.I3 ∧
  gEq (BO0.det3 permC3) gOne ∧
  mEq jkBracketSum (mScale (gOfRat qTwo) QB0.Sigma_op) ∧
  QB0.E_pp jkBracketSum ∧
  (∀ (a : RatV3) (z : GaussianRat),
    BO0.IsHerm3 (circH a z) ∧
    mEq (BO0.comm3 (circH a z) permC3) (mZero 3)) ∧
  (∀ H : BO0.Mat3,
    BO0.IsHerm3 H →
    mEq (BO0.comm3 H permC3) (mZero 3) →
    ∃ (a : RatV3) (z : GaussianRat), mEq H (circH a z))

/-- The circulant characteristic polynomial, its discriminant as 108 times the
square of the imaginary part of the cube, and the positivity of r^2 + r + 1. -/
def T_LP_2_1_circ_cubic_stmt : Prop :=
  (∀ (a : RatV3) (z x : GaussianRat),
    gEq (circCharPoly a z x)
      (gSub (gSub (gCube (gSub x (gOfRat a)))
          (gMul (gOfRat (qMul qThree (BO0.gNormSq z)))
            (gSub x (gOfRat a))))
        (gOfRat (qMul qTwo (gCube z).1)))) ∧
  (∀ z : GaussianRat,
    qEq (circDisc z)
      (qMul (qOfInt 108) (qMul (gCube z).2 (gCube z).2)) ∧
    qLe qZero (circDisc z)) ∧
  (∀ r : RatV3, qLt qZero (cycloPoly3 r))

/-! ## T.LP.2.2 — the algebraic Koide, the two-defect law, the channel cubic and the drift obstruction -/

/-- The square of sqrt 2, the two Koide defect identities, the defect equivalence
and the regular zero-defect form. -/
def T_LP_2_2_koide_defects_stmt : Prop :=
  s2Eq (s2Mul sqrt2 sqrt2) (s2OfRat qTwo) ∧
  (∀ c0 c1 c2 : RatSqrt2,
    s2Eq (koideSumR c0 c1 c2)
      (s2Add (s2OfRat qThree) (s2Mul sqrt2 (defectC1 c0 c1 c2))) ∧
    s2Eq (koideSumSq c0 c1 c2)
      (s2Add (s2Add (s2OfRat (qOfInt 6))
          (s2Mul (s2OfRat qTwo) (s2Mul sqrt2 (defectC1 c0 c1 c2))))
        (defectC2 c0 c1 c2)) ∧
    (s2Eq (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
        (s2Mul (s2OfRat qTwo)
          (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2))) ↔
      s2Eq (s2Mul (s2OfRat qThree) (defectC2 c0 c1 c2))
        (s2Add (s2Mul (s2OfRat (qOfInt 6))
            (s2Mul sqrt2 (defectC1 c0 c1 c2)))
          (s2Mul (s2OfRat qFour)
            (s2Mul (defectC1 c0 c1 c2) (defectC1 c0 c1 c2))))) ∧
    (s2Eq (defectC1 c0 c1 c2) s2Zero →
      s2Eq (defectC2 c0 c1 c2) s2Zero →
      s2Eq (koideSumR c0 c1 c2) (s2OfRat qThree) ∧
      s2Eq (koideSumSq c0 c1 c2) (s2OfRat (qOfInt 6)) ∧
      s2Eq (s2Mul (s2OfRat qThree) (koideSumSq c0 c1 c2))
        (s2Mul (s2OfRat qTwo)
          (s2Mul (koideSumR c0 c1 c2) (koideSumR c0 c1 c2)))))

/-- The radius cubic forces the squared cubic, the drift obstruction, the signed
sum bound and its equality on the nonnegative branch. -/
def T_LP_2_2_cubic_drift_stmt : Prop :=
  (∀ r gam : RatV3,
    qEq (koideRadCubic r gam) qZero →
    qEq (koideSqCubic (qMul r r) gam) qZero) ∧
  (∀ (w : RatV3) (j : Fin 3),
    qEq (qMul qTwo (qMul w (qOfInt j.val))) (qMul qThree w) →
    qEq w qZero) ∧
  (∀ r0 r1 r2 : RatV3, qLe (signedSumSq3 r0 r1 r2) (absSumSq3 r0 r1 r2)) ∧
  (∀ r0 r1 r2 : RatV3,
    qLe qZero r0 → qLe qZero r1 → qLe qZero r2 →
    qEq (signedSumSq3 r0 r1 r2) (absSumSq3 r0 r1 r2))

/-! ## T.LP.2.3 — the twelve-cell family grid, the Koide tangent identity and the vacuum horizon -/

/-- The twelve-cell grid counts and ratios, the uniqueness of the zero drift and
the exact fraction identities. -/
def T_LP_2_3_family_grid_stmt : Prop :=
  nGridCells = 12 ∧
  nGridCells = 2 * QB1.E_int ∧
  nGridCells = BO2.ifaceRank .Jp * 4 ∧
  nLepCells = 8 ∧
  nNuCells = 7 ∧
  nNuCells + 1 = nLepCells ∧
  nCPNuCells + 1 = nCPCells ∧
  qEq (gridRatio nLepCells qZero) qTwoThirds ∧
  qEq (gridRatio nNuCells qZero) qSevenTwelfths ∧
  (∀ (n : Nat) (w : RatV3),
    qLt qZero w → ¬ qEq (gridRatio n w) (gridRatio n qZero)) ∧
  qEq (qMul qThree (qMul qHalf qTwoThirds)) qOne ∧
  qEq (qMul qThree (qMul qFourSevenths qSevenTwelfths)) qOne ∧
  qEq (qAdd qOne QB2.qThreeQuarters) (qMul qSevenTwelfths qThree)

/-- The Koide tangent identity, the vacuum split value one quarter, the
conformal factor vanishing there and the hadronic band condition. -/
def T_LP_2_3_tangent_vacuum_stmt : Prop :=
  (∀ t : RatV3,
    qEq (qMul t t) (qSub (qMul qFour t) qOne) →
    qEq (qMul qThree (qAdd qOne (qMul t t)))
      (qMul qTwo (qMul (qAdd qOne t) (qAdd qOne t)))) ∧
  qEq epsVacSplit qQuarter ∧
  qEq (QB1.omegaSq epsVacSplit) qZero ∧
  inHadronicBandEps epsVacSplit

/-! ## T.LP.2.4 — the rung-1 seal angle, the cut-level three-zone e/mu/tau partition and the sector negativity band -/

/-- The constructive three-zone cut inequalities, the three small angles, the
threefold rotation order and the plus one permutation sign. -/
def T_LP_2_4_three_zones_cut_stmt : Prop :=
  (∀ delta : RatV3,
    qLt qZero delta →
    cLt (ofRat delta) piTwelfthCut →
    cLt zero (theta0Cut delta) ∧
    cLt (theta0Cut delta) piQuarterCut ∧
    cLt threePiQuarterCut (theta1Cut delta) ∧
    cLt (theta1Cut delta) piCut ∧
    cLt piHalfCutLP (theta2PolarCut delta) ∧
    cLt (theta2PolarCut delta) threePiQuarterCut) ∧
  cLt (ofRat QB2.deltaQ) piTwelfthCut ∧
  cLt (ofRat QB2.deltaNu) piTwelfthCut ∧
  cLt (ofRat QB2.deltaL) piTwelfthCut ∧
  (∀ k : Fin 3, rotStep3 (rotStep3 (rotStep3 k)) = k) ∧
  qEq (BO0.permSign3 (4 : Fin 6)) qOne

/-- The sector negativity band selects rank one, the two rational bounds never
equal four for any interface, and the capacity-dilation pair gives four and two. -/
def T_LP_2_4_negativity_seal_stmt : Prop :=
  (∀ A : BO2.Interface9,
    inNegBandCut (BO2.ifaceRank A) ↔ BO2.ifaceRank A = 1) ∧
  (∀ A : BO2.Interface9,
    ¬ cEq (cMul (ofRat (qMul (qOfInt (BO2.ifaceRank A)) qHalf)) piCut)
      (ofRat qFour) ∧
    ¬ cEq (cMul (ofRat (qOfInt (BO2.ifaceRank A))) piCut) (ofRat qFour)) ∧
  qEq (qMul (qOfInt (2 * C_q)) QB2.deltaNu) qFour ∧
  qEq (qMul (qOfInt C_q) QB2.deltaNu) qTwo

/-- Orientation A closed: the family-read map is the C3 shift +1, the unique
nontrivial proper orientation whose two-step causal word is admissible; the
det = -1 reflection that swaps mu and tau (permutation 3) is improper and
non-causal, and the inverse proper shift (permutation 5) is non-causal. -/
def T_LP_2_4_orientation_stmt : Prop :=
  qEq (BO0.permSign3 (4 : Fin 6)) qOne ∧
  gEq (BO0.det3 permC3) gOne ∧
  causalOrder (4 : Fin 6) ∧
  (∀ p : Fin 6,
    qEq (BO0.permSign3 p) qOne →
    nontrivialFamilyTransfer p →
    causalOrder p →
    p = 4) ∧
  (∀ p : Fin 6,
    qEq (BO0.permSign3 p) qOne →
    BO0.perm3 p (0 : Fin 3) = 1 →
    p = 4) ∧
  BO0.perm3 (3 : Fin 6) (1 : Fin 3) = 2 ∧
  BO0.perm3 (3 : Fin 6) (2 : Fin 3) = 1 ∧
  qEq (BO0.permSign3 (3 : Fin 6)) (qNeg qOne) ∧
  ¬ causalOrder (3 : Fin 6) ∧
  qEq (BO0.permSign3 (5 : Fin 6)) qOne ∧
  ¬ causalOrder (5 : Fin 6) ∧
  cEq (familyRead 0 QB2.deltaL) (theta0Cut QB2.deltaL) ∧
  cEq (familyRead 1 QB2.deltaL) (theta1Cut QB2.deltaL) ∧
  cEq (familyRead 2 QB2.deltaL) (cNeg (cAdd piHalfCutLP (ofRat QB2.deltaL)))

end LP2

end Qubiticks
