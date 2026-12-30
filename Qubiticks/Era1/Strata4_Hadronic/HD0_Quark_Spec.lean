import Qubiticks.Era1.Strata3_Leptonic.LP2_Koide_Spec

/-!
Era 1 • Strata 4 (Hadronic) — HD.0 — SPEC DRAFT (definitions and statements only).

The hadronic opening at the quark rung: the rung-three quark sector with
fractional charges, the SU(3) tensor split and anomaly cancellation; the five
Platonic solids with their local colour sealing floor and degree-sixteen defect
field; the composite protons, neutrons and mesons with their integer charges and
binomial charge-sector weights; and the baryon entropy gap with its pure pole
reads and neutron-proton splitting threshold.  Every object is constructive over
exact rational and cut shares; no measured value enters.

The four definition cards D.HD.0.1 through D.HD.0.4 and the four theorem cards
T.HD.0.1 through T.HD.0.4 carry the block lines, the card fields and the
declaration lists.  Eight theorems, eight proofs.

@block D.HD.0.1 | Rung-Three Quark Sector, Fractional Charges and Anomaly Cancellation | Definition | Math
@type op("QuarkLeg") := | op("uL") | op("dL") | op("uBarR") | op("dBarR") ; op("allQuarkLegs") : op("List")(op("QuarkLeg")) ; op("qLegT3"), op("qLegY"), op("qLegQ") : op("QuarkLeg") -> bb(Q) ; op("qLegIsLeft") : op("QuarkLeg") -> bb(B) ; op("revQuarkLeg") : op("QuarkLeg") -> op("QuarkLeg") ; op("nColors"), op("mesonRepDim"), op("baryonRepDim"), op("baryonSingletDim"), op("baryonDecupletDim"), op("baryonMixedDim") : NN ; op("genChargeSum") : bb(Q)
@semantics op("allQuarkLegs") := [op("uL"), op("dL"), op("uBarR"), op("dBarR")] ; op("qLegT3")(op("uL")) := 1/2 ; op("qLegT3")(op("dL")) := -1/2 ; op("qLegT3")(op("uBarR")) := -1/2 ; op("qLegT3")(op("dBarR")) := 1/2 ; op("qLegY")(op("uL")) := 1/6 ; op("qLegY")(op("dL")) := 1/6 ; op("qLegY")(op("uBarR")) := -1/6 ; op("qLegY")(op("dBarR")) := -1/6 ; op("qLegQ")(op("uL")) := 2/3 ; op("qLegQ")(op("dL")) := -1/3 ; op("qLegQ")(op("uBarR")) := -2/3 ; op("qLegQ")(op("dBarR")) := 1/3 ; op("qLegIsLeft")(op("uL")) := 1 ; op("qLegIsLeft")(op("dL")) := 1 ; op("qLegIsLeft")(op("uBarR")) := 0 ; op("qLegIsLeft")(op("dBarR")) := 0 ; op("revQuarkLeg")(op("uL")) := op("uBarR") ; op("revQuarkLeg")(op("dL")) := op("dBarR") ; op("revQuarkLeg")(op("uBarR")) := op("uL") ; op("revQuarkLeg")(op("dBarR")) := op("dL") ; op("nColors") := 3 ; op("mesonRepDim") := op("nColors")^2 ; op("baryonRepDim") := op("nColors")^3 ; op("baryonSingletDim") := 1 ; op("baryonDecupletDim") := 10 ; op("baryonMixedDim") := 16 ; op("genChargeSum") := 3 (op("qLegQ")(op("uL")) + op("qLegQ")(op("dL"))) + op("legQ")(op("nuBarR")) + op("legQ")(op("lBarR"))
@basis D.BT.1.1, D.BO.0.1, D.BO.2.1, D.LP.1.1
@math The rung-three quark legs carry weak isospin plus or minus one half, hypercharge plus or minus one sixth, electric charge two thirds and minus one third with the antiparticle signs, and a left flag that is one on the doublet and zero on the anti-doublet. Reversal exchanges a leg with its antiparticle, the colour number is three, the meson representation is nine, the baryon representation is twenty-seven and splits as one plus ten plus sixteen. The generation anomaly sum adds three times the up and down charges to the two anti-lepton charges and vanishes.
@phys The quarks of the rung-three sector are fractionally charged colour triplets: the up and down legs carry two thirds and minus one third, the anti-legs carry the opposite charges, and hypercharge plus weak isospin equals the electric charge on every leg. The nine meson and twenty-seven baryon colour representations split through the colour adjoint and the two anti-lepton legs cancel the quark anomaly.
@decl Qubiticks.HD0.QuarkLeg
@decl Qubiticks.HD0.allQuarkLegs
@decl Qubiticks.HD0.qLegT3
@decl Qubiticks.HD0.qLegY
@decl Qubiticks.HD0.qLegQ
@decl Qubiticks.HD0.qLegIsLeft
@decl Qubiticks.HD0.revQuarkLeg
@decl Qubiticks.HD0.nColors
@decl Qubiticks.HD0.qInvColors
@decl Qubiticks.HD0.qUpCharge
@decl Qubiticks.HD0.qDownCharge
@decl Qubiticks.HD0.quarkCharges
@decl Qubiticks.HD0.mesonRepDim
@decl Qubiticks.HD0.baryonRepDim
@decl Qubiticks.HD0.baryonSingletDim
@decl Qubiticks.HD0.baryonDecupletDim
@decl Qubiticks.HD0.baryonMixedDim
@decl Qubiticks.HD0.genChargeSum

@block D.HD.0.2 | Five Platonic Solids, the Local Colour Floor and the Degree-Sixteen Defect Field | Definition | Math
@type op("Platonic") := | op("tetra") | op("cube") | op("octa") | op("dodeca") | op("icosa") ; op("allPlatonic") : op("List")(op("Platonic")) ; op("platV"), op("platE"), op("platF"), op("platDeg"), op("platFace") : op("Platonic") -> NN ; op("platEuler") : op("Platonic") -> ZZ ; op("platDefectFrac") : op("Platonic") -> bb(Q) ; op("platFitsCap") : op("Platonic") -> bb(B) ; op("polyCubeDS"), op("polyIcosaDS"), op("polyDodecaDS") : bb(Q) -> bb(Q) ; op("defectFieldDeg") : NN
@semantics op("allPlatonic") := [op("tetra"), op("cube"), op("octa"), op("dodeca"), op("icosa")] ; op("platV")(op("tetra")) := 4 ; op("platV")(op("cube")) := 8 ; op("platV")(op("octa")) := 6 ; op("platV")(op("dodeca")) := 20 ; op("platV")(op("icosa")) := 12 ; op("platE")(op("tetra")) := 6 ; op("platE")(op("cube")) := 12 ; op("platE")(op("octa")) := 12 ; op("platE")(op("dodeca")) := 30 ; op("platE")(op("icosa")) := 30 ; op("platF")(op("tetra")) := 4 ; op("platF")(op("cube")) := 6 ; op("platF")(op("octa")) := 8 ; op("platF")(op("dodeca")) := 12 ; op("platF")(op("icosa")) := 20 ; op("platDeg")(op("tetra")) := 3 ; op("platDeg")(op("cube")) := 3 ; op("platDeg")(op("octa")) := 4 ; op("platDeg")(op("dodeca")) := 3 ; op("platDeg")(op("icosa")) := 5 ; op("platFace")(op("tetra")) := 3 ; op("platFace")(op("cube")) := 4 ; op("platFace")(op("octa")) := 3 ; op("platFace")(op("dodeca")) := 5 ; op("platFace")(op("icosa")) := 3 ; op("platEuler")(P) := op("platV")(P) - op("platE")(P) + op("platF")(P) ; op("platDefectFrac")(P) := 2/op("platV")(P) ; op("platFitsCap")(P) := [op("D_tau")(op("platDeg")(P)) <= C_q] ; op("polyCubeDS")(x) := x^2 - 4 x + 2 ; op("polyIcosaDS")(x) := x^2 - 4 x + 1 ; op("polyDodecaDS")(x) := (x - 2)^4 - 5 (x - 2)^2 + 5 ; op("defectFieldDeg") := 2 op("dot") 2 op("dot") 4
@basis D.HD.0.1, D.BT.1.1, D.BO.0.1
@math The five Platonic solids carry their vertex, edge, face, degree and face-side counts, the Euler characteristic is vertices minus edges plus faces, the vertex defect fraction is two over the vertex count, and the local colour floor fits the degree against the capacity ceiling. The tetrahedron is the minimal solid with four vertices, six edges and degree three. The cubic defect minimal polynomial is x squared minus four x plus two, the icosahedral one is x squared minus four x plus one, the dodecahedral one is the fourth power of x minus two minus five times its square plus five, and the defect field degree is sixteen.
@phys The Platonic solids are the five regular vertex figures available to a sealed colour boundary; their Euler characteristic is two and only the degree-three solids fit the capacity ceiling. Their defect fractions generate a degree-sixteen extension whose three minimal polynomials have no rational root, and the cubic root two minus the square root of two satisfies the quadratic in the quadratic extension.
@decl Qubiticks.HD0.Platonic
@decl Qubiticks.HD0.allPlatonic
@decl Qubiticks.HD0.platV
@decl Qubiticks.HD0.platE
@decl Qubiticks.HD0.platF
@decl Qubiticks.HD0.platDeg
@decl Qubiticks.HD0.platFace
@decl Qubiticks.HD0.platEuler
@decl Qubiticks.HD0.platDefectFrac
@decl Qubiticks.HD0.platFitsCap
@decl Qubiticks.HD0.polyCubeDS
@decl Qubiticks.HD0.polyIcosaDS
@decl Qubiticks.HD0.polyDodecaDS
@decl Qubiticks.HD0.defectFieldDeg

@block D.HD.0.3 | Composite Baryons, Mesons and Binomial Charge-Sector Weights | Definition | Math
@type op("LightFlavor") := | op("u") | op("d") ; op("flavorQ") : op("LightFlavor") -> bb(Q) ; op("baryonQ") : op("LightFlavor") times op("LightFlavor") times op("LightFlavor") -> bb(Q) ; op("mesonQ") : op("LightFlavor") times op("LightFlavor") -> bb(Q) ; op("IsIntShare") : bb(Q) -> bb(P) ; op("chargeWeight") : NN times ZZ -> NN ; op("chargeWeightSum") : NN -> NN ; op("qFourThirds") : bb(Q)
@semantics op("flavorQ")(op("u")) := 2/3 ; op("flavorQ")(op("d")) := -1/3 ; op("baryonQ")(a, b, c) := op("flavorQ")(a) + op("flavorQ")(b) + op("flavorQ")(c) ; op("mesonQ")(a, b) := op("flavorQ")(a) - op("flavorQ")(b) ; op("IsIntShare")(r) <=> exists k in ZZ : r = k ; op("chargeWeight")(n, Q) := binom(2 n, Q + n) (0 <= Q + n and Q + n <= 2 n) ; op("chargeWeight")(n, Q) := 0 (else) ; op("chargeWeightSum")(n) := sum_(k = 0)^(2 n) binom(2 n, k) ; op("qFourThirds") := 4/3
@basis D.HD.0.1, D.BO.1.2, D.LP.1.1
@math The two light flavours carry charges two thirds and minus one third; a three-quark baryon adds the three flavour charges and a quark-antiquark meson subtracts them, and every such charge is an integer share. The charge-sector weight at rung n and charge Q is the binomial coefficient of two n over Q plus n when the index lies in range and zero otherwise; the weight sum totals the binomial row, and four thirds is the rung-three charge unit.
@phys Composite hadrons are built from up and down quarks: three quarks give the proton and neutron charges and a quark-antiquark pair gives the mesons, all integer. The binomial row counts the charge sectors of a rung, and four thirds is the rung-three charge unit that relates the neutral and unit-charge weights.
@decl Qubiticks.HD0.LightFlavor
@decl Qubiticks.HD0.flavorQ
@decl Qubiticks.HD0.baryonQ
@decl Qubiticks.HD0.mesonQ
@decl Qubiticks.HD0.IsIntShare
@decl Qubiticks.HD0.chargeWeight
@decl Qubiticks.HD0.chargeWeightSum
@decl Qubiticks.HD0.qFourThirds

@block D.HD.0.4 | Baryon Entropy Gap, Pure Pole Reads and the Neutron-Proton Threshold | Definition | Math
@type op("sigmaBCut") : op("Cut") ; op("q28c"), op("q31c"), op("qTwoFifteenths"), op("q144th") : bb(Q) ; op("npThresholdCut") : op("Cut") ; op("nwgCount") : NN ; op("npSufficientEps") : bb(Q) ; op("poleN"), op("poleP") : NN
@semantics op("sigmaBCut") := ln 2 + ln 2 - ln 3 ; op("q28c") := 28/100 ; op("q31c") := 31/100 ; op("qTwoFifteenths") := 2/15 ; op("q144th") := 1/144 ; op("npThresholdCut") := (1/3)(2 - log_2 3) ; op("nwgCount") := op("nRegister") - op("dimCarrier") ; op("npSufficientEps") := op("nwgCount") op("q144th") ; op("poleN") := 1280 ; op("poleP") := 960
@basis D.HD.0.3, D.BT.3.1, D.BT.3.2, D.QB.1.1, D.QB.2.1
@math The baryon entropy gap is twice the natural logarithm of two minus the natural logarithm of three, bracketed by twenty-eight hundredths and thirty-one hundredths. The neutron-proton threshold cut is one third of two minus the base-two logarithm of three, the window count is the register count minus the carrier dimension, and the sufficient threshold share is that count times one over one hundred forty-four. The neutron and proton pole reads are the integers one thousand two hundred eighty and nine hundred sixty.
@phys The baryon entropy gap is the logarithm of four thirds, which names the baryon cost; the two pole reads are exact integer counts and never elementary masses. The window count is eighteen, eight times the window count is the crystal count, and the sufficient share one eighth sits strictly below the exact neutron-proton threshold and below one sixth.
@decl Qubiticks.HD0.sigmaBCut
@decl Qubiticks.HD0.q28c
@decl Qubiticks.HD0.q31c
@decl Qubiticks.HD0.qTwoFifteenths
@decl Qubiticks.HD0.q144th
@decl Qubiticks.HD0.npThresholdCut
@decl Qubiticks.HD0.nwgCount
@decl Qubiticks.HD0.npSufficientEps
@decl Qubiticks.HD0.poleN
@decl Qubiticks.HD0.poleP
@decl Qubiticks.HD0.EIntTetra

@block T.HD.0.1 | Quark Sector, SU(3) Tensor Split and Anomaly Cancellation | Theorem | Math
@stmt (1) op("inRung")(3, op("S")) = 1 ; op("inRung")(3, op("Dm")) = 0 ; 3 op("ifaceRank")(op("S")) = op("nQuark") ; 3 op("deltaQ") = op("deltaL") ; (2) forall q in op("QuarkLeg") : op("qLegT3")(q) + op("qLegY")(q) = op("qLegQ")(q) ; (3) forall q in op("QuarkLeg") : op("revQuarkLeg")(op("revQuarkLeg")(q)) = q and op("qLegT3")(op("revQuarkLeg")(q)) = -op("qLegT3")(q) and op("qLegY")(op("revQuarkLeg")(q)) = -op("qLegY")(q) and op("qLegQ")(op("revQuarkLeg")(q)) = -op("qLegQ")(q) and op("qLegIsLeft")(op("revQuarkLeg")(q)) = 1 - op("qLegIsLeft")(q) ; (4) op("genChargeSum") = 0 ; op("len")(op("allQuarkLegs")) = 4 ; (5) op("mesonRepDim") = 1 + op("su3Dim") ; op("baryonRepDim") = op("baryonSingletDim") + op("baryonDecupletDim") + op("baryonMixedDim") ; op("baryonMixedDim") = C_q ; op("baryonMixedDim") = 2 op("su3Dim") ; (6) op("dimFamilyCarrier") = 9 and op("dimFamilyCarrier") = op("mesonRepDim") and op("dimColoredFamilyCarrier") = 27 and op("dimColoredFamilyCarrier") = op("baryonRepDim") and op("baryonRepDim") = op("nColors") op("mesonRepDim") and op("nColour") = op("nColors")
@basis D.HD.0.1, D.BO.0.1, D.BO.2.1, D.QB.1.1, D.QB.2.1, D.QB.2.4, D.LP.1.1
@math The rung-three activation selects the singlet interface and not the down interface, three times its rank is the quark count, and three times the quark defect equals the lepton defect. Every quark leg satisfies weak isospin plus hypercharge equals electric charge; reversal is an involution that negates the three quantum numbers and complements the left flag; the generation anomaly sum vanishes and there are four legs. The meson dimension is one plus the colour adjoint, the baryon dimension is the sum of the singlet, decuplet and mixed dimensions, and the mixed dimension is the capacity ceiling and twice the colour adjoint.
@phys The three colour quarks and the lepton doublet cancel the generation anomaly exactly. The quark charge table is the fractional isospin-hypercharge decomposition, and the colour tensor split makes nine equal one plus eight and twenty-seven equal one plus ten plus sixteen.
@proof op("inRung")(3, op("S")) = 1 ; op("inRung")(3, op("Dm")) = 0 | [D.BO.2.1]
@proof forall q in op("QuarkLeg") : op("qLegT3")(q) + op("qLegY")(q) = op("qLegQ")(q) | [D.HD.0.1]
@proof op("revQuarkLeg")(op("revQuarkLeg")(q)) = q ; op("qLegT3")(op("revQuarkLeg")(q)) = -op("qLegT3")(q) ; op("qLegY")(op("revQuarkLeg")(q)) = -op("qLegY")(q) ; op("qLegQ")(op("revQuarkLeg")(q)) = -op("qLegQ")(q) ; op("qLegIsLeft")(op("revQuarkLeg")(q)) = 1 - op("qLegIsLeft")(q) | [D.HD.0.1]
@proof 3 (op("qLegQ")(op("uL")) + op("qLegQ")(op("dL"))) + op("legQ")(op("nuBarR")) + op("legQ")(op("lBarR")) = 0 | [D.HD.0.1, D.LP.1.1]
@proof op("mesonRepDim") = 9 ; op("baryonRepDim") = 27 ; op("baryonMixedDim") = 16 ; 9 = 1 + 8 ; 27 = 1 + 10 + 16 | [D.HD.0.1]
@proof op("dimFamilyCarrier") = 9 and op("mesonRepDim") = 9 ; op("dimColoredFamilyCarrier") = 27 and op("baryonRepDim") = 27 ; op("nColour") = op("nColors") | [D.HD.0.1, D.QB.2.4]
@decl Qubiticks.HD0.T_HD_0_1_quark_sector
@decl Qubiticks.HD0.T_HD_0_1_su3_decomp
@decl Qubiticks.HD0.T_HD_0_1_fractional_charges_unique
@decl Qubiticks.HD0.T_HD_0_1_koide_colour_bridge

@block T.HD.0.2 | Platonic Solids, Local Colour Floor and Degree-Sixteen Defect Field | Theorem | Math
@stmt (1) forall P in op("Platonic") : op("platEuler")(P) = 2 and 2 op("platE")(P) = op("platV")(P) op("platDeg")(P) and 2 op("platE")(P) = op("platF")(P) op("platFace")(P) and op("platV")(P) op("platDefectFrac")(P) = 2 ; (2) forall P in op("Platonic") : op("platFitsCap")(P) = 1 <=> (P = op("tetra") or P = op("cube") or P = op("dodeca")) ; (3) op("platV")(op("tetra")) = 4 and op("platE")(op("tetra")) = op("E_int") and op("platDeg")(op("tetra")) = op("nColors") and forall P in op("Platonic") : op("platV")(op("tetra")) <= op("platV")(P) ; op("len")(op("allPlatonic")) = 5 ; (4) op("defectFieldDeg") = C_q ; forall x in bb(Q) : op("polyCubeDS")(x) != 0 ; forall x in bb(Q) : op("polyIcosaDS")(x) != 0 ; forall x in bb(Q) : op("polyDodecaDS")(x) != 0 ; op("s2Eq")(op("s2Add")(op("s2Sub")(op("s2Mul")((2, -1), (2, -1)), op("s2Mul")(op("s2OfRat")(4), (2, -1))), op("s2OfRat")(2)), op("s2Zero"))
@basis D.HD.0.2, D.BO.0.1, D.QB.1.1, D.BO.1.1, D.LP.2.2
@math Every Platonic solid has Euler characteristic two, the vertex-edge-face identities hold, and the vertex count times the defect fraction is two. Exactly the tetrahedron, the cube and the dodecahedron fit the colour capacity ceiling; the tetrahedron has four vertices, six edges and degree three and is the minimal solid. The defect field degree is sixteen, none of the three defect minimal polynomials has a rational root, and two minus the square root of two satisfies the cubic quadratic in the quadratic extension.
@phys The five Platonic solids obey the exact Euler and degree identities; only the degree-three solids survive the capacity ceiling, and the tetrahedron is the minimal colour solid. The defect fractions generate a degree-sixteen field whose minimal polynomials are irreducible over the rational shares, with the cubic root represented exactly in the quadratic extension.
@proof forall P in op("Platonic") : op("platV")(P) - op("platE")(P) + op("platF")(P) = 2 | [D.HD.0.2]
@proof forall P in op("Platonic") : 2 op("platE")(P) = op("platV")(P) op("platDeg")(P) ; 2 op("platE")(P) = op("platF")(P) op("platFace")(P) | [D.HD.0.2]
@proof forall P in op("Platonic") : op("platV")(P) op("platDefectFrac")(P) = 2 | [D.HD.0.2]
@proof forall P in op("Platonic") : op("platFitsCap")(P) = 1 <=> (P = op("tetra") or P = op("cube") or P = op("dodeca")) | [D.HD.0.2]
@proof forall x in bb(Q) : not op("qEq")(op("polyCubeDS")(x), 0) ; forall x in bb(Q) : not op("qEq")(op("polyIcosaDS")(x), 0) ; forall x in bb(Q) : not op("qEq")(op("polyDodecaDS")(x), 0) | [D.HD.0.2]
@decl Qubiticks.HD0.T_HD_0_2_platonic_euler
@decl Qubiticks.HD0.T_HD_0_2_defect_field

@block T.HD.0.3 | Composite Charges and Binomial Charge-Sector Weights | Theorem | Math
@stmt (1) op("baryonQ")(op("u"), op("u"), op("d")) = 1 ; op("baryonQ")(op("u"), op("d"), op("d")) = 0 ; op("baryonQ")(op("u"), op("u"), op("u")) = 2 ; op("baryonQ")(op("d"), op("d"), op("d")) = -1 ; op("mesonQ")(op("u"), op("d")) = 1 ; op("mesonQ")(op("d"), op("u")) = -1 ; op("mesonQ")(op("u"), op("u")) = 0 ; op("mesonQ")(op("d"), op("d")) = 0 ; forall a in op("LightFlavor"), b in op("LightFlavor"), c in op("LightFlavor") : op("IsIntShare")(op("baryonQ")(a, b, c)) ; forall a in op("LightFlavor"), b in op("LightFlavor") : op("IsIntShare")(op("mesonQ")(a, b)) ; (2) op("chargeWeight")(3, 0) = 20 ; op("chargeWeight")(3, 1) = 15 ; op("chargeWeight")(3, -1) = 15 ; op("chargeWeight")(3, 2) = 6 ; op("chargeWeight")(3, 3) = 1 ; forall Q in ZZ : op("chargeWeight")(3, Q) = op("chargeWeight")(3, -Q) ; op("chargeWeightSum")(3) = 64 ; forall n in NN : op("chargeWeightSum")(n) = 2^(2 n) ; 3 op("chargeWeight")(3, 0) = 4 op("chargeWeight")(3, 1) ; op("qFourThirds") op("chargeWeight")(3, 1) = op("chargeWeight")(3, 0)
@basis D.HD.0.3, D.HD.0.1, D.LP.1.1, D.BO.1.2
@math The proton, neutron, doubly charged, negative baryon and the four mesons have integer charges, and every three-quark and quark-antiquark charge is an integer share. The rung-three charge weights are twenty, fifteen, fifteen, six and one, are symmetric in the charge, sum to sixty-four and to four to the n at every rung, and three times the neutral weight equals four times the unit-charge weight.
@phys The composite hadron charges are the exact sums of quark charges, so protons and mesons are integer charged. The binomial charge-sector weights form the row of rung three whose symmetry and total are exact, and their neutral-to-unit ratio fixes four thirds as the rung-three charge unit.
@proof forall a in op("LightFlavor"), b in op("LightFlavor"), c in op("LightFlavor") : op("IsIntShare")(op("baryonQ")(a, b, c)) | [D.HD.0.3, D.HD.0.1]
@proof forall a in op("LightFlavor"), b in op("LightFlavor") : op("IsIntShare")(op("mesonQ")(a, b)) | [D.HD.0.3, D.HD.0.1]
@proof op("chargeWeight")(3, 0) = 20 ; op("chargeWeight")(3, 1) = 15 ; op("chargeWeight")(3, 2) = 6 ; op("chargeWeight")(3, 3) = 1 | [D.HD.0.3]
@proof forall n in NN : op("chargeWeightSum")(n) = 2^(2 n) | [D.HD.0.3]
@proof 3 op("chargeWeight")(3, 0) = 4 op("chargeWeight")(3, 1) ; op("qFourThirds") = 4/3 | [D.HD.0.3]
@decl Qubiticks.HD0.T_HD_0_3_composite_charges
@decl Qubiticks.HD0.T_HD_0_3_charge_weights

@block T.HD.0.4 | Baryon Entropy Gap, Pole Read Ratio and Neutron-Proton Threshold | Theorem | Math
@stmt (1) op("IsReal")(op("sigmaBCut")) ; 0 < op("sigmaBCut") ; 28/100 < op("sigmaBCut") ; op("sigmaBCut") < 31/100 ; op("poleN") = 2^8 5 ; op("poleP") = 2^6 3 5 ; op("poleN") op("chargeWeight")(3, 1) = op("poleP") op("chargeWeight")(3, 0) ; 3 op("poleN") = 4 op("poleP") ; (2) op("nwgCount") = 18 ; op("nwgCount") = 3 op("E_int") ; 8 op("nwgCount") = op("nCrystal") ; op("npSufficientEps") = 1/8 ; op("npSufficientEps") < 2/15 ; 2/15 < op("npThresholdCut") ; op("npSufficientEps") < op("npThresholdCut") ; op("npThresholdCut") < 1/6
@basis D.HD.0.4, D.HD.0.3, D.BT.3.1, D.BT.3.2, D.QB.1.1, D.QB.2.1
@math The baryon entropy gap is a located real strictly positive and bracketed by twenty-eight and thirty-one hundredths. The two pole reads are two to the eighth times five and two to the sixth times three times five, their weighted and unweighted ratios agree, and three times the neutron read is four times the proton read. The window count is eighteen, three times the interaction count and one eighth of the crystal count; the sufficient threshold share is one eighth and lies below two fifteenths, which lies below the neutron-proton threshold, which lies below one sixth.
@phys The baryon entropy gap is located between the rational brackets, and the two pure pole reads are exact integers whose weighted ratio equals the unweighted one. The window count is eighteen and the sufficient threshold share one eighth is strictly below both the two-fifteenths bracket and the exact neutron-proton threshold, which itself lies below one sixth.
@proof op("cLt")(28/100, op("sigmaBCut")) ; op("cLt")(op("sigmaBCut"), 31/100) | [D.HD.0.4, D.BT.3.2]
@proof op("poleN") = 2^8 5 ; op("poleP") = 2^6 3 5 ; 3 op("poleN") = 4 op("poleP") | [D.HD.0.4]
@proof op("nwgCount") = 44 - 26 ; 44 - 26 = 18 ; 18 = 3 op("E_int") ; 8 op("nwgCount") = op("nCrystal") | [D.HD.0.4, D.QB.1.1]
@proof op("qEq")(op("npSufficientEps"), 1/8) ; op("qLt")(1/8, 2/15) ; op("cLt")(2/15, op("npThresholdCut")) ; op("cLt")(op("npThresholdCut"), 1/6) | [D.HD.0.4]
@decl Qubiticks.HD0.T_HD_0_4_sigmaB_cut
@decl Qubiticks.HD0.T_HD_0_4_np_threshold
@decl Qubiticks.HD0.T_HD_0_4_pole_reads
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace HD0

/-! ## D.HD.0.1 — rung-three quark sector, fractional charges and anomaly cancellation -/

/-- The four quark legs of the rung-three sector: left-handed doublet and
right-handed anti-doublet. -/
inductive QuarkLeg
  | uL
  | dL
  | uBarR
  | dBarR
  deriving DecidableEq

/-- The four quark legs in canonical order. -/
def allQuarkLegs : List QuarkLeg := [.uL, .dL, .uBarR, .dBarR]

/-- The weak isospin of each quark leg. -/
def qLegT3 : QuarkLeg → RatV3
  | .uL => qHalf
  | .dL => qNeg qHalf
  | .uBarR => qNeg qHalf
  | .dBarR => qHalf

/-- The number of colours. -/
def nColors : Nat := 3

/-- The reciprocal of the colour number as an exact share. -/
def qInvColors : RatV3 := ⟨1, nColors, by decide⟩

/-- The up-quark internal charge: one half of the colour reciprocal plus the
doublet splitting one. -/
def qUpCharge : RatV3 := qMul qHalf (qAdd qInvColors qOne)

/-- The down-quark internal charge: one half of the colour reciprocal minus the
doublet splitting one. -/
def qDownCharge : RatV3 := qMul qHalf (qSub qInvColors qOne)

/-- The electric charge table of the four legs from the two internal charges. -/
def quarkCharges (qu qd : RatV3) : QuarkLeg → RatV3
  | .uL => qu
  | .dL => qd
  | .uBarR => qNeg qu
  | .dBarR => qNeg qd

/-- The electric charge of each quark leg, derived from the unique internal pair. -/
def qLegQ : QuarkLeg → RatV3 := quarkCharges qUpCharge qDownCharge

/-- The hypercharge of each quark leg, derived from the weak isospin and the
electric charge through Q = T_3 + Y. -/
def qLegY (q : QuarkLeg) : RatV3 := qSub (qLegQ q) (qLegT3 q)

/-- The left-handed flag of each quark leg. -/
def qLegIsLeft : QuarkLeg → Bool
  | .uL => true
  | .dL => true
  | .uBarR => false
  | .dBarR => false

/-- Leg reversal exchanges a left-handed quark with its right-handed antiparticle. -/
def revQuarkLeg : QuarkLeg → QuarkLeg
  | .uL => .uBarR
  | .dL => .dBarR
  | .uBarR => .uL
  | .dBarR => .dL

/-- The meson representation dimension: nine equals one plus eight. -/
def mesonRepDim : Nat := nColors * nColors

/-- The baryon representation dimension: twenty-seven equals one plus ten plus sixteen. -/
def baryonRepDim : Nat := nColors * nColors * nColors

/-- The baryon singlet dimension. -/
def baryonSingletDim : Nat := 1

/-- The baryon decuplet dimension. -/
def baryonDecupletDim : Nat := 10

/-- The baryon mixed dimension. -/
def baryonMixedDim : Nat := 16

/-- The per-generation anomaly cancellation sum: three times the up plus down
charges plus the two neutral and charged anti-lepton charges. -/
def genChargeSum : RatV3 :=
  qAdd (qMul (qOfInt nColors) (qAdd (qLegQ .uL) (qLegQ .dL)))
    (qAdd (LP1.legQ .nuBarR) (LP1.legQ .lBarR))

/-! ## D.HD.0.2 — the five Platonic solids, the local colour floor and the defect field -/

/-- The five Platonic solids. -/
inductive Platonic
  | tetra
  | cube
  | octa
  | dodeca
  | icosa
  deriving DecidableEq

/-- The five Platonic solids in canonical order. -/
def allPlatonic : List Platonic := [.tetra, .cube, .octa, .dodeca, .icosa]

/-- The number of vertices of each Platonic solid. -/
def platV : Platonic → Nat
  | .tetra => 4
  | .cube => 8
  | .octa => 6
  | .dodeca => 20
  | .icosa => 12

/-- The number of edges of each Platonic solid. -/
def platE : Platonic → Nat
  | .tetra => 6
  | .cube => 12
  | .octa => 12
  | .dodeca => 30
  | .icosa => 30

/-- The number of faces of each Platonic solid. -/
def platF : Platonic → Nat
  | .tetra => 4
  | .cube => 6
  | .octa => 8
  | .dodeca => 12
  | .icosa => 20

/-- The vertex degree of each Platonic solid. -/
def platDeg : Platonic → Nat
  | .tetra => 3
  | .cube => 3
  | .octa => 4
  | .dodeca => 3
  | .icosa => 5

/-- The face side count of each Platonic solid. -/
def platFace : Platonic → Nat
  | .tetra => 3
  | .cube => 4
  | .octa => 3
  | .dodeca => 5
  | .icosa => 3

/-- The Euler characteristic of each Platonic solid. -/
def platEuler (P : Platonic) : Int := (platV P : Int) - (platE P : Int) + (platF P : Int)

/-- The exact vertex defect fraction two over the vertex count. -/
def platDefectFrac (P : Platonic) : RatV3 := ⟨2, platV P, by cases P <;> decide⟩

/-- The local colour sealing floor: the degree fits the capacity ceiling. -/
def platFitsCap (P : Platonic) : Bool := decide (D_tau (platDeg P) ≤ C_q)

/-- The cubic defect minimal polynomial x squared minus four x plus two. -/
def polyCubeDS (x : RatV3) : RatV3 := qAdd (qSub (qMul x x) (qMul qFour x)) qTwo

/-- The icosahedral defect minimal polynomial x squared minus four x plus one. -/
def polyIcosaDS (x : RatV3) : RatV3 := qAdd (qSub (qMul x x) (qMul qFour x)) qOne

/-- The dodecahedral defect minimal polynomial in x minus two. -/
def polyDodecaDS (x : RatV3) : RatV3 :=
  qAdd
    (qSub (QB2.qPow (qSub x qTwo) 4)
      (qMul (qOfInt 5) (qMul (qSub x qTwo) (qSub x qTwo))))
    (qOfInt 5)

/-- The degree of the defect field: sixteen equals the capacity ceiling. -/
def defectFieldDeg : Nat := 2 * 2 * 4

/-! ## D.HD.0.3 — composite baryons, mesons and binomial charge-sector weights -/

/-- The two light quark flavours. -/
inductive LightFlavor
  | u
  | d
  deriving DecidableEq

/-- The electric charge of each light flavour. -/
def flavorQ : LightFlavor → RatV3
  | .u => LP2.qTwoThirds
  | .d => qNeg qThird

/-- The charge of a three-quark baryon. -/
def baryonQ (a b c : LightFlavor) : RatV3 :=
  qAdd (flavorQ a) (qAdd (flavorQ b) (flavorQ c))

/-- The charge of a quark-antiquark meson. -/
def mesonQ (a b : LightFlavor) : RatV3 := qSub (flavorQ a) (flavorQ b)

/-- A rational share is an integer share when it is exactly an integer. -/
def IsIntShare (r : RatV3) : Prop := ∃ k : Int, qEq r (qOfInt k)

/-- The binomial charge-sector weight W_n(Q) = choose(2n, Q+n). -/
def chargeWeight (n : Nat) (Q : Int) : Nat :=
  if (0 ≤ Q + (n : Int)) ∧ (Q + (n : Int) ≤ (2 * n : Int)) then
    BO1.chooseNat (2 * n) (Int.toNat (Q + (n : Int)))
  else 0

/-- The sum of the charge-sector weights at rung n. -/
def chargeWeightSum (n : Nat) : Nat :=
  BO2.natSum ((List.range (2 * n + 1)).map (fun k => BO1.chooseNat (2 * n) k))

/-- Four thirds, the rung-three charge unit. -/
def qFourThirds : RatV3 := ⟨4, 3, by decide⟩

/-! ## D.HD.0.4 — baryon entropy gap, pure pole reads and the neutron-proton threshold -/

/-- The baryon entropy gap: two log two minus log three equals log four thirds. -/
def sigmaBCut : Cut := cSub (cAdd ln2Cut ln2Cut) ln3Cut

/-- The lower entropy-gap bracket, twenty-eight hundredths. -/
def q28c : RatV3 := ⟨28, 100, by decide⟩

/-- The upper entropy-gap bracket, thirty-one hundredths. -/
def q31c : RatV3 := ⟨31, 100, by decide⟩

/-- Two fifteenths, the lower neutron-proton threshold bracket. -/
def qTwoFifteenths : RatV3 := ⟨2, 15, by decide⟩

/-- One over one hundred forty-four, the crystal-cell share. -/
def q144th : RatV3 := ⟨1, 144, by decide⟩

/-- The neutron-proton splitting threshold: two minus log base two of three, over three. -/
def npThresholdCut : Cut := cMul (ofRat qThird) (cSub (ofRat qTwo) (log2Cut 3))

/-- The window count: the register count minus the carrier dimension. -/
def nwgCount : Nat := QB1.nRegister - QB1.dimCarrier

/-- The sufficient neutron-proton threshold share: eighteen times one over one
hundred forty-four, equal to one eighth. -/
def npSufficientEps : RatV3 := qMul (qOfInt nwgCount) q144th

/-- The internal energy rank of the tetrahedron: its edge count. -/
def EIntTetra : Nat := platE .tetra

/-- The neutron pole read: two to the tetrahedral energy rank times the neutral
charge-sector weight. -/
def poleN : Nat := 2 ^ EIntTetra * chargeWeight 3 0

/-- The proton pole read: two to the tetrahedral energy rank times the unit
charge-sector weight. -/
def poleP : Nat := 2 ^ EIntTetra * chargeWeight 3 1

/-! ## T.HD.0.1 — quark sector, SU(3) tensor split and anomaly cancellation -/

/-- The four quark legs satisfy T3 plus Y equals Q, reversal is an involution
negating the three quantum numbers and flipping the chirality flag, the rung
three activation selects S and not Dm, three times the S rank is the quark
count, three times deltaQ is deltaL, and the generation charge sum vanishes. -/
def T_HD_0_1_quark_sector_stmt : Prop :=
  BO2.inRung 3 .S = true ∧
  BO2.inRung 3 .Dm = false ∧
  3 * BO2.ifaceRank .S = QB1.nQuark ∧
  qEq (qMul qThree QB2.deltaQ) QB2.deltaL ∧
  (∀ q : QuarkLeg, qEq (qAdd (qLegT3 q) (qLegY q)) (qLegQ q)) ∧
  (∀ q : QuarkLeg,
    revQuarkLeg (revQuarkLeg q) = q ∧
    qEq (qLegT3 (revQuarkLeg q)) (qNeg (qLegT3 q)) ∧
    qEq (qLegY (revQuarkLeg q)) (qNeg (qLegY q)) ∧
    qEq (qLegQ (revQuarkLeg q)) (qNeg (qLegQ q)) ∧
    qLegIsLeft (revQuarkLeg q) = !(qLegIsLeft q)) ∧
  qEq genChargeSum qZero ∧
  allQuarkLegs.length = 4

/-- The two premises that open the internal charge problem: a lone colour leg is
sealed to zero, and every registered electromagnetic chain charge is integral. -/
def QuarkChargeBridge : Prop :=
  (∀ F : BO0.Mat3, mEq (BO0.sealedStrong 1 F) (mZero 3)) ∧
  BO0.T_BO_0_3_charge_quant_stmt

/-- The fractional quark charges are the unique solution of the doublet splitting
one and the generation anomaly cancellation against the lepton doublet; the
hypercharge values follow as one sixth on both left-handed legs. -/
def T_HD_0_1_fractional_charges_unique_stmt : Prop :=
  QuarkChargeBridge →
  (∀ qu qd : RatV3,
    qEq (qSub (qLegT3 .uL) (qLegT3 .dL)) qOne →
    qEq (qSub qu qd) qOne →
    qEq (qAdd (qMul (qOfInt (nColors : Int)) (qAdd qu qd))
      (qAdd (LP1.legQ .nuBarR) (LP1.legQ .lBarR))) qZero →
    qEq qu qUpCharge ∧
    qEq qd qDownCharge ∧
    qEq (qSub qu (qLegT3 .uL)) QB1.qSixth ∧
    qEq (qSub qd (qLegT3 .dL)) QB1.qSixth)

/-- The colour tensor split: nine equals one plus eight, twenty-seven equals one
plus ten plus sixteen, and the mixed dimension is sixteen and twice the colour
adjoint dimension. -/
def T_HD_0_1_su3_decomp_stmt : Prop :=
  mesonRepDim = 1 + BO0.su3Dim ∧
  baryonRepDim = baryonSingletDim + baryonDecupletDim + baryonMixedDim ∧
  baryonMixedDim = C_q ∧
  baryonMixedDim = 2 * BO0.su3Dim

/-- The Koide colour bridge: the colour multiplicity three, the uncoloured family
carrier nine and the coloured family carrier twenty-seven agree with the colour
space dimension and the meson and baryon representation dimensions. -/
def T_HD_0_1_koide_colour_bridge_stmt : Prop :=
  QB2.nColour = nColors ∧
  nColors = 3 ∧
  QB2.dimFamilyCarrier = mesonRepDim ∧
  QB2.dimColoredFamilyCarrier = baryonRepDim ∧
  QB2.dimColoredFamilyCarrier = 27 ∧
  baryonRepDim = 27 ∧
  baryonRepDim = nColors * mesonRepDim

/-! ## T.HD.0.2 — Platonic solids, local colour floor and the degree-sixteen defect field -/

/-- All five Platonic solids have Euler characteristic two, the vertex-edge-face
degree identities, vertex defect product two, and exactly the cubic solids fit
the colour cap; the tetrahedron is the minimal solid with four vertices and six
edges and degree three. -/
def T_HD_0_2_platonic_euler_stmt : Prop :=
  (∀ P : Platonic,
    platEuler P = 2 ∧
    2 * platE P = platV P * platDeg P ∧
    2 * platE P = platF P * platFace P ∧
    qEq (qMul (qOfInt (platV P)) (platDefectFrac P)) qTwo) ∧
  (∀ P : Platonic,
    platFitsCap P = true ↔ (P = .tetra ∨ P = .cube ∨ P = .dodeca)) ∧
  (platV .tetra = 4 ∧
    platE .tetra = QB1.E_int ∧
    platDeg .tetra = nColors ∧
    ∀ P : Platonic, platV .tetra ≤ platV P) ∧
  allPlatonic.length = 5

/-- The defect field has degree sixteen and none of the three defect minimal
polynomials has a rational root; the cubic quadratic vanishes on two minus the
exact square root of two in the quadratic extension. -/
def T_HD_0_2_defect_field_stmt : Prop :=
  defectFieldDeg = C_q ∧
  (∀ x : RatV3, ¬ qEq (polyCubeDS x) qZero) ∧
  (∀ x : RatV3, ¬ qEq (polyIcosaDS x) qZero) ∧
  (∀ x : RatV3, ¬ qEq (polyDodecaDS x) qZero) ∧
  LP2.s2Eq
    (LP2.s2Add
      (LP2.s2Sub
        (LP2.s2Mul (qTwo, qNeg qOne) (qTwo, qNeg qOne))
        (LP2.s2Mul (LP2.s2OfRat qFour) (qTwo, qNeg qOne)))
      (LP2.s2OfRat qTwo))
    LP2.s2Zero

/-! ## T.HD.0.3 — composite baryon and meson charges and binomial charge weights -/

/-- The proton, neutron, doubly charged, negative baryon and four meson charges
are exact integer shares, and every three-quark and quark-antiquark combination
has an integer charge share. -/
def T_HD_0_3_composite_charges_stmt : Prop :=
  qEq (baryonQ .u .u .d) qOne ∧
  qEq (baryonQ .u .d .d) qZero ∧
  qEq (baryonQ .u .u .u) qTwo ∧
  qEq (baryonQ .d .d .d) (qNeg qOne) ∧
  qEq (mesonQ .u .d) qOne ∧
  qEq (mesonQ .d .u) (qNeg qOne) ∧
  qEq (mesonQ .u .u) qZero ∧
  qEq (mesonQ .d .d) qZero ∧
  (∀ a b c : LightFlavor, IsIntShare (baryonQ a b c)) ∧
  (∀ a b : LightFlavor, IsIntShare (mesonQ a b))

/-- The rung-three charge-sector weights are twenty, fifteen, fifteen, six and
one, are symmetric in the charge, sum to sixty-four and to four to the n at
every rung, and three times the neutral weight equals four times the
unit-charge weight. -/
def T_HD_0_3_charge_weights_stmt : Prop :=
  chargeWeight 3 0 = 20 ∧
  chargeWeight 3 1 = 15 ∧
  chargeWeight 3 (-1) = 15 ∧
  chargeWeight 3 2 = 6 ∧
  chargeWeight 3 3 = 1 ∧
  (∀ Q : Int, chargeWeight 3 Q = chargeWeight 3 (-Q)) ∧
  chargeWeightSum 3 = 64 ∧
  (∀ n : Nat, chargeWeightSum n = 2 ^ (2 * n)) ∧
  3 * chargeWeight 3 0 = 4 * chargeWeight 3 1 ∧
  qEq (qMul qFourThirds (qOfInt (chargeWeight 3 1))) (qOfInt (chargeWeight 3 0))

/-! ## T.HD.0.4 — the baryon entropy gap, the pole read ratio and the neutron-proton threshold -/

/-- The baryon entropy gap is a located real strictly positive and between the
rational brackets twenty-eight and thirty-one hundredths; the two pole reads are
two to the eighth times five and two to the sixth times three times five, their
weighted and unweighted ratios agree. -/
def T_HD_0_4_sigmaB_cut_stmt : Prop :=
  IsReal sigmaBCut ∧
  cLt zero sigmaBCut ∧
  cLt (ofRat q28c) sigmaBCut ∧
  cLt sigmaBCut (ofRat q31c) ∧
  poleN = 2 ^ 8 * 5 ∧
  poleP = 2 ^ 6 * 3 * 5 ∧
  poleN * chargeWeight 3 1 = poleP * chargeWeight 3 0 ∧
  3 * poleN = 4 * poleP

/-- The window count is eighteen, three times the interaction count and one
eighth of the crystal count; the sufficient threshold share is one eighth and
lies below two fifteenths, which lies below the neutron-proton threshold, which
lies below one sixth. -/
def T_HD_0_4_np_threshold_stmt : Prop :=
  nwgCount = 18 ∧
  nwgCount = 3 * QB1.E_int ∧
  8 * nwgCount = QB1.nCrystal ∧
  qEq npSufficientEps QB2.qEighth ∧
  qLt npSufficientEps qTwoFifteenths ∧
  cLt (ofRat qTwoFifteenths) npThresholdCut ∧
  cLt (ofRat npSufficientEps) npThresholdCut ∧
  cLt npThresholdCut (ofRat QB1.qSixth)

/-- The pole reads are forced by the tetrahedral energy rank six and the rung-three
charge weights twenty and fifteen. -/
def T_HD_0_4_pole_reads_stmt : Prop :=
  EIntTetra = QB1.E_int ∧
  EIntTetra = 6 ∧
  poleN = 2 ^ QB1.E_int * chargeWeight 3 0 ∧
  poleP = 2 ^ QB1.E_int * chargeWeight 3 1 ∧
  poleN = 1280 ∧
  poleP = 960 ∧
  poleN * 3 = poleP * 4

end HD0

end Qubiticks
