import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.2 — SPEC (definitions and statements only).

The Era-0 capstone.  The metric tier gave every edge a field; this tier reads the
field as a THERMODYNAMIC object and closes Era 0 onto the Born scale of Era 1:
entropy is a second-order relative quantity, the thermal affine step contracts by
the conformal factor, the rest and kinetic metric of a registration meet the
gravitational coupling through the Born radius, and the four reads of a seat place
where a quantum may sit.  Nothing below leaves the integers: every constant is an
exact share and the one horizon statement compares cuts.

  D.QB.2.1  the second-order relative entropy, the Pauli-15 norm, the quadratic
            modular variance and the site summation over partner states.
  D.QB.2.2  the exact rational constants, the thermal affine contraction, the
            traceless quadratic correction and the second-order thermal step.
  D.QB.2.3  the Born-radius rest/kinetic bridge, the local gravitational
            coupling and the critical horizon count.
  D.QB.2.4  the four-read taxonomy of a seat and the Koide channel step lock.

  T.QB.2.1  positive definiteness of the Pauli norm, the Pauli-15 trace law, the
            two extremes, unitary invariance and site additivity.
  T.QB.2.2  the thermal contraction identity, its iterate and the sector
            squaring of the quadratic correction.
  T.QB.2.3  the Born-radius duality, the ADM rest-plus-kinetic split and the
            logarithm-of-two horizon criticality.
  T.QB.2.4  the four-read hierarchy, the horizon separation and the Koide lock.

Every definition and every statement below is locked by spec.sha256 and proved in
QB2_Entropy_Proofs.lean: the eight blocks carry the two-layer card (the symbolic
mathematics in @stmt/@type/@semantics and the symbolic proof chain in @proof) and
Appendix A audits every declaration they list.  The three clauses tightened before
the proofs are the law: the second-order thermal step is wired into the sector
block, the local coupling carries its strict brackets, and the Koide index names
its three channels.
-/


/-!
@block D.QB.2.1 | The Second-Order Entropy, the Pauli Norm and the Site Summation | Definition | Math
@stmt (1) op("dev")(rho) := rho - op("circ") ; (2) op("hs")(X) := Re op("Tr")(X X) ; (3) S_2(rho) := 2 op("hs")(op("dev")(rho)) ; (4) K_2(rho) := 16 op("hs")(op("dev")(rho)) ; (5) op("pauli")(r) := (1/4) sum_(a = 1)^(15) r_a G_a ; (6) op("nrm")(r) := sum_(a = 1)^(15) r_a r_a ; (7) op("site")(L) := sum_(p in L) S_2(p) ; (8) op("svar")(L) := sum_(p in L) K_2(p)
@type op("dev"), op("pauli") : op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i]) ; op("hs"), S_2, K_2 : op("Mat")_4(bb(Q)[i]) -> bb(Q) ; op("nrm") : ([15] -> bb(Q)) -> bb(Q) ; op("site"), op("svar") : [op("Mat")_4(bb(Q)[i])] -> bb(Q)
@semantics op("dev")(rho) := rho - op("circ") ; op("hs")(X) := Re op("Tr")(X X) ; S_2(rho) := 2 op("hs")(op("dev")(rho)) ; K_2(rho) := 16 op("hs")(op("dev")(rho)) ; op("pauli")(r) := (1/4) sum_(a = 1)^(15) r_a G_a ; op("nrm")(r) := sum_(a = 1)^(15) r_a r_a ; op("site")(L) := sum_(p in L) S_2(p) ; op("svar")(L) := sum_(p in L) K_2(p)
@basis D.BT.3.3, D.BT.1.1, D.QB.0.2, D.QB.1.1
@math The second-order relative entropy of a pair state is twice the Hilbert-Schmidt squared norm of its deviation from the circular state, and the quadratic modular variance is sixteen times the same squared norm: the two readings differ by a fixed factor of eight. The deviation is the matrix difference against the circular state, and the squared norm is the real part of the trace of the square, so nothing here leaves the exact shares. The fifteen non-identity directions of the pair algebra enter with rational coefficients and an overall quarter, the coefficient norm is the finite sum of their squares, and a site hosts a finite list of partner states whose entropies and variances add.
@phys The entropy of a state is a distance, and the distance is measured from the circular state rather than from zero: the circle is the reference registration, and a partner state carries entropy in proportion to how far its matrix has moved away from the circle. The variance is the same distance with a factor eight, which is why the tier can read either and never lose information. A site is a place with several partners on it, and what a site carries is the sum of what its partners carry.
@decl Qubiticks.QB2.deltaRho
@decl Qubiticks.QB2.hsNormSq
@decl Qubiticks.QB2.deltaS2
@decl Qubiticks.QB2.varK2
@decl Qubiticks.QB2.pauliVec15
@decl Qubiticks.QB2.vecNormSq15
@decl Qubiticks.QB2.siteDeltaS2
@decl Qubiticks.QB2.siteVarK2
-/

/-!
@block D.QB.2.2 | The Thermal Affine Contraction and the Sector Correction | Definition | Math
@stmt (1) 8, 1/8, 3/4, 7/4, 9/16, 7/16, 7/8, 1/12 : bb(Q) ; (2) x^0 := 1 ; x^(k + 1) := x x^k ; (3) op("amp")(gamma) := 1 - gamma/4 ; (4) op("def")(gamma) := (gamma/8)(8 - gamma) ; (5) op("con")(gamma) := op("amp")(gamma) op("amp")(gamma) ; (6) op("quad")(d) := d d - (1/4) op("hs")(d) 1 ; (7) op("step")(gamma, d) := op("amp")(gamma) d - op("def")(gamma) op("quad")(d)
@type op("amp"), op("def"), op("con") : bb(Q) -> bb(Q) ; op("pa") : bb(Q) times NN -> bb(Q) ; op("quad"), op("step") : op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i]) ; op("stepl") : bb(Q) times op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i])
@semantics op("amp")(gamma) := 1 - gamma/4 ; op("def")(gamma) := (gamma/8)(8 - gamma) ; op("con")(gamma) := op("amp")(gamma) op("amp")(gamma) ; x^0 := 1 ; x^(k + 1) := x x^k ; op("quad")(d) := d d - (1/4) op("hs")(d) 1 ; op("step")(gamma, d) := op("amp")(gamma) d - op("def")(gamma) op("quad")(d)
@basis D.QB.2.1, D.QB.1.1, D.BT.3.3
@math The thermal amplitude is one minus a quarter of the conformal factor, the thermal defect is the conformal factor times eight minus itself over eight, and the contraction is the square of the amplitude. The eight exact constants of the first clause are the values the tier reads at the critical factor and at half of it. The quadratic correction of a pair matrix is its square with a quarter of its own squared norm removed from the identity direction, which is exactly the traceless part the second-order step needs; the second-order thermal step is the amplitude times the matrix minus the defect times that correction, and the power of a share is the structural recursion of the last clause.
@phys The conformal factor measures how far an edge has been dilated, and the thermal step is what that dilation does to a partner state: the amplitude pulls it toward the circle, and the defect supplies the second-order correction that keeps the traceless part honest. At the critical factor the amplitude is three quarters, the defect is seven eighths and the contraction is nine sixteenths, which is the arithmetic the horizon then compares against the logarithm of two.
@decl Qubiticks.QB2.qEight
@decl Qubiticks.QB2.qEighth
@decl Qubiticks.QB2.qThreeQuarters
@decl Qubiticks.QB2.qSevenQuarters
@decl Qubiticks.QB2.qNineSixteenths
@decl Qubiticks.QB2.qSevenSixteenths
@decl Qubiticks.QB2.qSevenEighths
@decl Qubiticks.QB2.qTwelfth
@decl Qubiticks.QB2.qPow
@decl Qubiticks.QB2.thermC
@decl Qubiticks.QB2.thermD
@decl Qubiticks.QB2.thermContract
@decl Qubiticks.QB2.quadTraceless
@decl Qubiticks.QB2.thermStep2
-/

/-!
@block D.QB.2.3 | The Born-Radius Bridge and the Gravitational Coupling | Definition | Math
@stmt (1) mu(h_0^(-1), l^2, E) := E l^2 h_0^(-1) ; (2) Delta x(h_0, l^(-2), E^(-1)) := h_0 (E^(-1) l^(-2)) ; (3) r_s(h_0, E) := (1/2) h_0 E ; (4) G_N(h_0, l^(-2)) := (1/4) h_0 h_0 l^(-2) ; (5) op("gloc")(eps, h_0, l^(-2)) := omega^2(eps) G_N(h_0, l^(-2)) ; (6) k(l^2, E) := (1/2) E E l^2 ; (7) E^2(eps, m, p^2) := omega^2(eps)(m m + p^2) ; (8) p^2_min(m) := (3/4) m m ; E^2_min(m) := (7/4) m m ; (9) kappa(E) := (1/2) E E ln 2
@type mu, op("gloc"), op("kcr") : bb(Q) times bb(Q) times NN -> bb(Q) ; Delta x, r_s, G_N, E^2, p^2_min, E^2_min : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("minP"), op("minE") : bb(Q) -> bb(Q) ; kappa : NN -> bb(R) ; op("kcut") : NN -> bb(R)
@semantics mu(h_0^(-1), l^2, E) := E l^2 h_0^(-1) ; Delta x(h_0, l^(-2), E^(-1)) := h_0 (E^(-1) l^(-2)) ; r_s(h_0, E) := (1/2) h_0 E ; G_N(h_0, l^(-2)) := (1/4) h_0 h_0 l^(-2) ; op("gloc")(eps, h_0, l^(-2)) := omega^2(eps) G_N(h_0, l^(-2)) ; k(l^2, E) := (1/2) E E l^2 ; E^2(eps, m, p^2) := omega^2(eps)(m m + p^2) ; p^2_min(m) := (3/4) m m ; E^2_min(m) := (7/4) m m ; kappa(E) := (1/2) E E ln 2
@basis D.QB.2.1, D.QB.1.1, D.BT.3.1
@math The hidden rest mass of a registration is its internal energy times the squared width over the bare action, the Born width is the bare action over the internal energy times the inverse squared width, and the two are reciprocal: their product is the unit whenever the three inverse arguments are inverses. The half Schwarz radius is a half of the bare action times the energy, the Newton coupling of the stratum is a quarter of the squared bare action times the inverse squared width, and the local coupling of an edge is the conformal factor times the Newton coupling. The critical coincidence count is a half of the squared energy times the squared width, the admissible squared energy is the factor times the squared rest mass plus the squared momentum, and the two ground values are three quarters and seven quarters of the squared mass. The horizon statement is a cut: a half of the squared energy times the located logarithm of two.
@phys The Born bridge is a reciprocity: the hidden mass and the Born width are inverse, so a registration that is heavy is narrow and one that is light is wide. The Schwarz radius of the registration is twice the coupling times the hidden mass, and the product of the width and the radius is twice the coupling, which is the same statement read from the other side. The local coupling is the conformal factor applied to the Newton coupling, so an edge that has been dilated upward sees a weaker coupling, and the critical count is the number of coincidences at which the horizon closes.
@decl Qubiticks.QB2.muHid
@decl Qubiticks.QB2.bornWidth
@decl Qubiticks.QB2.rSchw
@decl Qubiticks.QB2.gNewton
@decl Qubiticks.QB2.gLocal
@decl Qubiticks.QB2.kCrit
@decl Qubiticks.QB2.admEnergySq
@decl Qubiticks.QB2.bornMinPSq
@decl Qubiticks.QB2.bornMinESq
@decl Qubiticks.QB2.kCritCut
@decl Qubiticks.QB2.CoarseGrainingGR
@decl Qubiticks.QB2.NewtonMatching
-/

/-!
@block D.QB.2.4 | The Four Reads of a Seat and the Koide Channel Step | Definition | Math
@stmt (1) op("Read") := { op("floor"), op("pole"), op("family"), op("reality") } ; (2) op("dom")(op("floor"), eps) <=> eps approx 0 ; op("dom")(op("pole"), eps) <=> eps approx 0 ; op("dom")(op("family"), eps) <=> 0 <= eps and eps <= 1/2 ; op("dom")(op("reality"), eps) <=> 0 <= eps and eps < 1/4 ; (3) delta_q := 2/27 ; delta_nu := 1/8 ; delta_l := 2/9 ; (4) op("K")(k) := delta_q (k = 0) ; op("K")(k) := delta_nu (k = 1) ; op("K")(k) := delta_l (k = 2)
@type op("dom") : bb(NN) times bb(Q) -> bb(F)_2 ; op("K") : [3] -> bb(Q) ; delta_q, delta_nu, delta_l : bb(Q)
@semantics op("dom")(op("floor"), eps) <=> eps approx 0 ; op("dom")(op("pole"), eps) <=> eps approx 0 ; op("dom")(op("family"), eps) <=> 0 <= eps and eps <= 1/2 ; op("dom")(op("reality"), eps) <=> 0 <= eps and eps < 1/4 ; delta_q := 2/27 ; delta_nu := 1/8 ; delta_l := 2/9 ; op("K")(k) := delta_q (k = 0) ; op("K")(k) := delta_nu (k = 1) ; op("K")(k) := delta_l (k = 2)
@basis D.QB.2.1, D.QB.1.1
@math The four reads of a seat are the four places a registration can sit against the conformal factor: the Born floor and the virtual pole sit at the vanishing share, the family band is the closed share interval up to a half, and the reality window is the half-open interval up to a quarter. The three channel steps of a family are exact shares, two over twenty-seven for the quark, one over eight for the neutrino and two over nine for the lepton, and the channel step of an index is the first, the second or the third by its value.
@phys A seat is where a registration can be observed, and the four reads are the four ways it can answer: at the floor the conformal factor is the unit, the family band is where the registration is still ordinary, and inside the reality window the factor is positive. The three channel steps are the Koide spacings, and they are exactly locked: nine lepton steps are two, sixteen neutrino steps are two, and twenty-seven quark steps are two, so three quark steps are one lepton step.
@decl Qubiticks.QB2.ReadSeat
@decl Qubiticks.QB2.seatDomain
@decl Qubiticks.QB2.dimK1
@decl Qubiticks.QB2.dimRotationTriple
@decl Qubiticks.QB2.c3TransferTrace
@decl Qubiticks.QB2.dimFamilyCarrier
@decl Qubiticks.QB2.nColour
@decl Qubiticks.QB2.dimColoredFamilyCarrier
@decl Qubiticks.QB2.qNatRatio
@decl Qubiticks.QB2.deltaQ
@decl Qubiticks.QB2.deltaNu
@decl Qubiticks.QB2.deltaL
@decl Qubiticks.QB2.koideStep
-/


/-!
@block T.QB.2.1 | Positivity, the Trace Law, the Extremes and the Site Sum | Theorem | Math
@stmt (1) 0 <= op("hs")(X) and (op("hs")(X) approx 0 <=> X approx 0) ; 0 <= S_2(rho) and (S_2(rho) approx 0 <=> rho approx op("circ")) ; (2) op("hs")(op("pauli")(r)) approx (1/4) op("nrm")(r) and S_2(op("circ") + op("pauli")(r)) approx (1/2) op("nrm")(r) and K_2(rho) approx 8 S_2(rho) ; (3) op("hs")(op("dev")(Pi_V)) approx 3/4 and op("hs")(op("dev")((1/3) Pi_R)) approx 1/12 and S_2(Pi_V) approx 3/2 and S_2((1/3) Pi_R) approx 1/6 ; (4) op("unitary")(U) ==> S_2(op("gauge")(U, U, rho)) approx S_2(rho) ; (5) op("site")([]) approx 0 and op("site")(op("cat")(L_1, L_2)) approx op("site")(L_1) + op("site")(L_2) and op("svar")(L) approx 8 op("site")(L) and op("site")(op("rep")(p, n)) approx n S_2(p)
@basis D.QB.2.1, D.QB.0.1, D.BT.3.3, D.BT.1.1, T.QB.1.2
@math The squared norm of a Hermitian matrix is a sum of sixteen squares of integer pairs, so it is nonnegative and vanishes only at the zero matrix, and the same reading carries to the entropy of the deviation. The fifteen non-identity directions are trace orthogonal with weight four, which turns the squared norm of a Pauli combination into a quarter of its coefficient norm, its entropy into a half and the variance into eight times the entropy. The two extremes of the pair algebra read three quarters and one twelfth, three halves and one sixth. A unitary conjugation leaves the circular state fixed and does not change the entropy, and the site function is additive over concatenation and homogeneous in the number of copies.
@phys The entropy is a distance and a distance is nonnegative, and it is zero exactly at the reference registration: that is the first clause. The second says the Pauli directions are an orthogonal frame with equal weights, so a coefficient vector and the state it builds carry the same information up to fixed factors. The two extremes are the antisymmetric projector, which is as far from the circle as a projection can be, and a third of the symmetric one. A unitary gauge step is a change of description and cannot change a distance, and a site with several partners carries the sum of their distances.
@proof sum_(i, k) ((X_(i, k))_1 (X_(i, k))_1 + (X_(i, k))_2 (X_(i, k))_2) >= 0 and (sum_(i, k) ((X_(i, k))_1 (X_(i, k))_1 + (X_(i, k))_2 (X_(i, k))_2) approx 0 <=> forall i, k : X_(i, k) approx 0) | [D.QB.2.1, D.BT.1.1]
@proof op("Tr")(P_a P_b) approx 4 delta_(a, b) ==> sum_(a, b) op("Tr")(P_a P_b) approx 4 sum_(a) 1 | [D.QB.2.1, D.BT.3.3]
@proof op("hs")(op("dev")(Pi_V)) approx 3/4 and op("hs")(op("dev")((1/3) Pi_R)) approx 1/12 and S_2 := 2 op("hs") | [D.QB.2.1, D.QB.0.1]
@proof op("Tr")((U D U^dagger)(U D U^dagger)) approx op("Tr")(D D) U^dagger U approx 1 and op("Tr")(A B) approx op("Tr")(B A) ==> | [D.QB.2.1, T.QB.1.2]
@proof op("site")(op("cat")(L_1, L_2)) = op("site")(L_1) + op("site")(L_2) | [D.QB.2.1, D.QB.1.1]
@decl Qubiticks.QB2.T_QB_2_1_hs_posdef
@decl Qubiticks.QB2.T_QB_2_1_pauli_norm
@decl Qubiticks.QB2.T_QB_2_1_extremes
@decl Qubiticks.QB2.T_QB_2_1_unitary_inv
@decl Qubiticks.QB2.T_QB_2_1_site_sum
-/

/-!
@block T.QB.2.2 | The Thermal Contraction and the Sector Squaring | Theorem | Math
@stmt (1) 1 - op("def")(gamma)/2 approx op("con")(gamma) ; (0 < gamma and gamma <= 1) ==> 0 < op("con")(gamma) and op("con")(gamma) < 1 and 0 < op("def")(gamma) ; op("amp")(1) approx 3/4 and op("def")(1) approx 7/8 and op("con")(1) approx 9/16 and 1 - op("con")(1) approx 7/16 ; (2) (0 < gamma and gamma <= 1) ==> 0 < op("con")(gamma)^k and op("con")(gamma)^(k + 1) < op("con")(gamma)^k ; (3) op("herm")(d) ==> op("herm")(op("quad")(d)) and op("Tr")(op("quad")(d)) approx 0 ; op("herm")(d) ==> op("herm")(op("step")(gamma, d)) and (op("Tr")(d) approx 0 ==> op("Tr")(op("step")(gamma, d)) approx 0) ; op("sector")(s, t, d) ==> op("pp")(d d) and op("pp")(op("quad")(d))
@basis D.QB.2.2, D.QB.2.1, D.QB.0.1, D.BT.1.1
@math The contraction is the complement of half the thermal defect, because one minus the defect over two is exactly the square of the amplitude; on the first unit interval the amplitude stays between three quarters and one, so the contraction is a strict contraction and the defect is positive, and at the critical factor the four exact values are the ones the block records. Every iterate of the contraction is positive and the iterates strictly decrease, which is the discrete picture of a cooling sequence. The quadratic correction of a Hermitian matrix is Hermitian and traceless, the second-order thermal step preserves both, and a direction that sits in one of the four sectors squares into the even-even sector together with its correction.
@phys A contraction that is strictly between zero and one is a cooling step: each application pulls the state closer to the circle and never reaches it, which is why the iterate is positive and decreasing. The traceless quadratic correction is the second-order part of the pull: without it the step would move the trace as well as the distance. The sector clause is the precise sense in which the thermal step respects the four-way split of the pair algebra: a sector direction squares back into the even-even sector, and so does its correction.
@proof 1 - op("def")(gamma)/2 = 1 - gamma/2 + gamma^2/16 = (1 - gamma/4)^2 = op("con")(gamma) | [D.QB.2.2, D.BT.1.1]
@proof 0 < gamma <= 1 ==> 3/4 <= op("amp")(gamma) < 1 and op("con")(gamma) = op("amp")(gamma)^2 < 1 | [D.QB.2.2, T.BT.1.3]
@proof 0 < op("con")(gamma) < 1 ==> op("con")(gamma)^(k + 1) = op("con")(gamma) op("con")(gamma)^k < op("con")(gamma)^k | [D.QB.2.2, D.BT.1.1]
@proof op("Tr")(op("quad")(d)) = op("Tr")(d d) - 4 (1/4) op("hs")(d) = 0 and op("Herm")(d) ==> op("Tr")(d d) approx op("hs")(d) + i 0 | [D.QB.2.2, D.QB.2.1]
@proof s^2 = 1 and t^2 = 1 and op("S")(op("S")(A)) approx A and op("T")(op("T")(A)) approx A and op("S")(A B) approx op("S")(A) op("S")(B) ==> op("pp")(d d) and op("pp")(op("quad")(d)) | [D.QB.2.2, D.QB.0.1]
@decl Qubiticks.QB2.T_QB_2_2_contraction
@decl Qubiticks.QB2.T_QB_2_2_iter
@decl Qubiticks.QB2.T_QB_2_2_quad_sector
-/

/-!
@block T.QB.2.3 | The Born Duality, the Admissible Split and the Horizon | Theorem | Math
@stmt (1) h h^(-1) approx 1 and l^2 l^(-2) approx 1 and E E^(-1) approx 1 ==> mu Delta x approx 1 and r_s approx 2 G_N mu and Delta x r_s approx 2 G_N and r_s approx k Delta x ; (2) op("gloc")(eps) approx omega^2(eps) G_N and op("gloc")(0) approx G_N and E^2(eps, m, 0) approx omega^2(eps) m m and ((0 < omega^2(eps) and 0 < p^2) ==> E^2(eps, m, 0) < E^2(eps, m, p^2)) and ((0 < h_0 and 0 < l^(-2) and 0 < eps and eps < 1/4) ==> 0 < op("gloc") and op("gloc") < G_N) and E^2(0, m, p^2_min(m)) approx E^2_min(m) ; (3) 2 <= E ==> 1 < kappa(E) ; (4) 4 G_N ln 2 approx h_0^2 and kappa^2 ln 2 approx 2 pi h_0^2
@basis D.QB.2.3, D.QB.1.1, D.BT.1.1, T.BT.3.1
@math The hidden mass and the Born width are reciprocal whenever the three inverse arguments are inverses, and the same hypotheses give the radius as twice the coupling times the mass, the width times the radius as twice the coupling, and the radius as the critical count times the width. The local coupling is the conformal factor times the Newton coupling, it is the Newton coupling at the bare real pole, the squared energy is the factor times the squared rest mass when the momentum vanishes and grows with the momentum while the factor is positive, and at the bare real pole it is the squared ground energy of the Born width. The horizon statement is a comparison of cuts: for every registration count of at least two the critical count exceeds the unit, read against the located logarithm of two and its bracket.
@phys The bridge is one reciprocity read four ways: the stronger the registration the narrower its Born width, and the four identities are the same statement in four arithmetical disguises. The admissible split is the rest-plus-kinetic reading of the squared energy, and its third clause is the one that costs something: over the first quarter the local coupling is squeezed strictly between zero and the Newton coupling, which is what makes the horizon a horizon. The last clause is the only statement in the tier that leaves the shares: it compares the critical count against the located logarithm of two, and the bracket of the transcendental tier is exactly what it needs.
@proof mu Delta x = (E l^2 h^(-1))(h E^(-1) l^(-2)) = 1 | [D.QB.2.3, D.BT.1.1]
@proof 2 G_N mu = 2 (1/4) h h l^(-2) E l^2 h^(-1) = (1/2) h E = r_s | [D.QB.2.3, D.BT.1.1]
@proof Delta x r_s = h E^(-1) l^(-2) (1/2) h E = 2 G_N and r_s = k Delta x | [D.QB.2.3, D.BT.1.1]
@proof 0 < eps < 1/4 ==> 0 < omega^2(eps) < 1 and 0 < G_N ==> 0 < op("gloc") < G_N | [D.QB.2.3, D.QB.1.1]
@proof 69/100 < ln 2 and 2 <= E ==> 1 < (1/2) E E (69/100) <= kappa(E) | [D.QB.2.3, T.BT.3.1]
@proof op("cEq")(op("cMul")(op("cMul")(4, G_N), ln 2), h_0^2) and op("cEq")(op("cMul")(kappa^2, ln 2), 2 pi op("cMul")(h_0^2)) | [D.QB.2.3, D.BT.2.2]
@decl Qubiticks.QB2.T_QB_2_3_born_duality
@decl Qubiticks.QB2.T_QB_2_3_adm_split
@decl Qubiticks.QB2.T_QB_2_3_kcrit_cut
@decl Qubiticks.QB2.T_QB_2_3_newton_bridge
@decl Qubiticks.QB2.T_QB_2_3_newton_bridge_cut
-/

/-!
@block T.QB.2.4 | The Four Reads and the Koide Lock | Theorem | Math
@stmt (1) (op("dom")(op("floor"), eps) or op("dom")(op("pole"), eps)) ==> op("dom")(op("reality"), eps) and omega^2(eps) approx 1 ; op("dom")(op("reality"), eps) ==> op("dom")(op("family"), eps) and 0 < omega^2(eps) ; exists eps : op("dom")(op("family"), eps) and not op("dom")(op("reality"), eps) and omega^2(eps) < 0 ; (2) op("K")(0) approx delta_q and op("K")(1) approx delta_nu and op("K")(2) approx delta_l and 27 delta_q approx 2 and 16 delta_nu approx 2 and 9 delta_l approx 2 and 3 delta_q approx delta_l and delta_q < delta_nu and delta_nu < delta_l
@basis D.QB.2.4, D.QB.2.3, D.QB.1.1, D.BT.1.1
@math The four reads are a hierarchy: the floor and the pole are the reality window at the unit conformal factor, the reality window sits inside the family band where the factor is positive, and the family band reaches past the quarter where the factor turns negative, one share of it being the witness. The Koide lock is an exact share identity: twenty-seven quark steps, sixteen neutrino steps and nine lepton steps are all the share two, three quark steps are one lepton step, and the steps increase from the quark to the lepton.
@phys The hierarchy is what makes a seat a seat: the two special reads sit at the same place, the ordinary band contains the window where the factor is still positive, and the band continues past the quarter into the region where the factor has changed sign. The Koide lock is the arithmetic of a family: the three channels carry the same total step with three, sixteen and twenty-seven copies, and the ordering of the steps is the ordering of the channel masses.
@proof eps approx 0 ==> 0 <= eps and eps < 1/4 and omega^2(eps) approx 1 | [D.QB.2.4, D.QB.2.3]
@proof 0 <= eps < 1/4 ==> 0 <= eps <= 1/2 and 0 < 1 - 4 eps | [D.QB.2.4, D.QB.1.1]
@proof eps = 1/3 : 0 <= 1/3 <= 1/2 and not (1/3 < 1/4) and 1 - 4/3 < 0 | [D.QB.2.4, D.QB.1.1]
@proof 27 (2/27) = 16 (1/8) = 9 (2/9) = 2 and 3 (2/27) = 2/9 | [D.QB.2.4, D.BT.1.1]
@proof 2/27 < 1/8 < 2/9 | [D.QB.2.4, D.BT.1.1]
@decl Qubiticks.QB2.T_QB_2_4_seats
@decl Qubiticks.QB2.T_QB_2_4_koide_lock
-/

namespace Qubiticks

namespace QB2

open Qubiticks.QB0
open Qubiticks.QB1

/-! ## D.QB.2.1 — relative entropy, the Pauli-15 norm and site summation -/

/-- The deviation of a pair state from the circular state. -/
def deltaRho (rho : Mat4) : Mat4 := mSub rho rho_circ

/-- The Hilbert-Schmidt squared norm of a pair matrix: the real part of its
squared trace. -/
def hsNormSq (X : Mat4) : RatV3 := gRe (tr4 (mMul X X))

/-- The second-order relative entropy of a pair state against the circular one. -/
def deltaS2 (rho : Mat4) : RatV3 := qMul qTwo (hsNormSq (deltaRho rho))

/-- The quadratic modular variance: sixteen times the squared deviation, which is
eight times the second-order entropy. -/
def varK2 (rho : Mat4) : RatV3 := qMul (qOfInt 16) (hsNormSq (deltaRho rho))

/-- The fifteen non-identity Pauli directions with rational coefficients. -/
def pauliVec15 (r : Fin 15 -> RatV3) : Mat4 :=
  mScale gQuarter (mSum 4 ((List.finRange 15).map (fun k => mScale (gOfRat (r k)) (pauliP k))))

/-- The squared norm of a fifteen-coefficient vector, summed exactly. -/
def vecNormSq15 (r : Fin 15 -> RatV3) : RatV3 :=
  QB1.qSum ((List.finRange 15).map (fun k => qMul (r k) (r k)))

/-- The site entropy: the sum of the second-order entropies of the partner
states hosted at one site. -/
def siteDeltaS2 (ps : List Mat4) : RatV3 := QB1.qSum (ps.map deltaS2)

/-- The site variance: the sum of the quadratic modular variances. -/
def siteVarK2 (ps : List Mat4) : RatV3 := QB1.qSum (ps.map varK2)

/-! ## D.QB.2.2 — the thermal affine contraction and sector squaring -/

/-- The whole number eight. -/
def qEight : RatV3 := qOfInt 8

/-- The eighth of the share line, exactly. -/
def qEighth : RatV3 := ⟨1, 8, by decide⟩

/-- Three quarters of the share line, exactly. -/
def qThreeQuarters : RatV3 := ⟨3, 4, by decide⟩

/-- Seven quarters of the share line, exactly. -/
def qSevenQuarters : RatV3 := ⟨7, 4, by decide⟩

/-- Nine sixteenths of the share line, exactly. -/
def qNineSixteenths : RatV3 := ⟨9, 16, by decide⟩

/-- Seven sixteenths of the share line, exactly. -/
def qSevenSixteenths : RatV3 := ⟨7, 16, by decide⟩

/-- Seven eighths of the share line, exactly. -/
def qSevenEighths : RatV3 := ⟨7, 8, by decide⟩

/-- The twelfth of the share line, exactly. -/
def qTwelfth : RatV3 := ⟨1, 12, by decide⟩

/-- The k-th power of a share by structural recursion. -/
def qPow (x : RatV3) : Nat -> RatV3
  | 0 => qOne
  | k + 1 => qMul x (qPow x k)

/-- The contracted thermal amplitude: one minus a quarter of the conformal
factor. -/
def thermC (gamma : RatV3) : RatV3 := qSub qOne (qMul qQuarter gamma)

/-- The thermal defect: the conformal factor times eight minus itself, over
eight. -/
def thermD (gamma : RatV3) : RatV3 := qMul (qMul qEighth gamma) (qSub qEight gamma)

/-- The squared contraction. -/
def thermContract (gamma : RatV3) : RatV3 := qMul (thermC gamma) (thermC gamma)

/-- The traceless quadratic correction of a pair matrix: its square with a quarter
of its own Hilbert-Schmidt norm removed from the identity direction. -/
def quadTraceless (d : Mat4) : Mat4 :=
  mSub (mMul d d) (mScale (gOfRat (qMul qQuarter (hsNormSq d))) E0)

/-- The second-order thermal affine step: the contracted direction minus the
thermal defect times its traceless quadratic correction. -/
def thermStep2 (gamma : RatV3) (d : Mat4) : Mat4 :=
  mSub (mScale (gOfRat (thermC gamma)) d)
    (mScale (gOfRat (thermD gamma)) (quadTraceless d))

/-! ## D.QB.2.3 — the Born-radius bridge and the gravitational coupling -/

/-- The hidden rest mass of a registration: the internal energy times the
logarithm of two over the bare action.  The reciprocal of the action enters as an
explicit argument, so no reciprocal operator appears in any statement. -/
def muHid (h0inv l2 : RatV3) (E : Nat) : RatV3 := qMul (qMul (qOfInt (E : Int)) l2) h0inv

/-- The Born width of a registration: the bare action over the internal energy
times the logarithm of two. -/
def bornWidth (h0 l2inv Einv : RatV3) : RatV3 := qMul h0 (qMul Einv l2inv)

/-- The half Schwarz radius of a registration. -/
def rSchw (h0 : RatV3) (E : Nat) : RatV3 := qMul qHalf (qMul h0 (qOfInt (E : Int)))

/-- The Newton coupling of the stratum: the squared bare action over four times
the logarithm of two. -/
def gNewton (h0 l2inv : RatV3) : RatV3 := qMul qQuarter (qMul (qMul h0 h0) l2inv)

/-- The local gravitational coupling of an edge: its conformal factor times the
Newton coupling. -/
def gLocal (eps h0 l2inv : RatV3) : RatV3 := qMul (omegaSq eps) (gNewton h0 l2inv)

/-- The critical coincidence count of the horizon. -/
def kCrit (l2 : RatV3) (E : Nat) : RatV3 :=
  qMul qHalf (qMul (qMul (qOfInt (E : Int)) (qOfInt (E : Int))) l2)

/-- The squared energy of an admissible registration: the conformal factor times
the squared rest mass plus the squared momentum. -/
def admEnergySq (eps m pSq : RatV3) : RatV3 := qMul (omegaSq eps) (qAdd (qMul m m) pSq)

/-- The squared momentum of the ground Born width. -/
def bornMinPSq (m : RatV3) : RatV3 := qMul qThreeQuarters (qMul m m)

/-- The squared energy of the ground Born width. -/
def bornMinESq (m : RatV3) : RatV3 := qMul qSevenQuarters (qMul m m)

/-- The critical count as a cut, compared against the located logarithm of two. -/
def kCritCut (E : Nat) : Cut :=
  cMul (ofRat (qMul qHalf (qOfInt ((E * E : Nat) : Int)))) ln2Cut

/-! ## D.QB.2.4 — the four-read taxonomy and the Koide channel step -/

/-- The dimension of the core pair algebra K_1: the pair capacity. -/
def dimK1 : Nat := QB1.dimPair

/-- The rank of the rotation triple generating the J-plus family. -/
def dimRotationTriple : Nat := QB0.mpDim

/-- The populations of the four pair states of the transfer rule T(1):
(0,0), (0,1)/(1,0) and (1,1), with populations 0, 1, 1 and 2. -/
def transferStateWeight (i : Fin 4) : Nat :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 1 else 2

/-- The pair-state transfer matrix T(1) of the family tier: entry one when the
sum of the two state populations is at most three. -/
def familyTransfer (i j : Fin 4) : Nat :=
  if transferStateWeight i + transferStateWeight j ≤ 3 then 1 else 0

/-- The trace of the family transfer operator T(1). -/
def familyTransferTrace : Nat :=
  familyTransfer 0 0 + familyTransfer 1 1 + familyTransfer 2 2 + familyTransfer 3 3

/-- The C3 transfer trace: the trace of the pair-state transfer operator T(1).
This is the v2 `tr T(1) = 3`; the bridge `T_BO_0_1_family_carrier_bridge`
ties the resulting family-carrier dimension nine to the full three-by-three
Hermitian algebra. -/
def c3TransferTrace : Nat := familyTransferTrace

/-- The family carrier dimension rho(J+) times the C3 transfer trace. -/
def dimFamilyCarrier : Nat := dimRotationTriple * c3TransferTrace

/-- The colour multiplicity: one less than the base-two logarithm of the pair
capacity `dimK1 = C_q = 16`, i.e. `log2 16 - 1 = 3`.  This is the v2 relation
`N_colour = log2 C_cap - 1`; the bridge `T_HD_0_1_koide_colour_bridge` in HD.0
identifies it with the colour-space dimension `nColors`.  The earlier proxy
`QB0.pmDim` was a different sector dimension and is removed. -/
def nColour : Nat := Nat.log2 dimK1 - 1

/-- The coloured family carrier dimension. -/
def dimColoredFamilyCarrier : Nat := dimFamilyCarrier * nColour

/-- The exact quotient of a share by a positive natural number. -/
def qNatRatio (a : RatV3) (b : Nat) (h : 0 < b) : RatV3 :=
  qMul a ⟨1, b, h⟩

/-- The four reads of a seat: the Born floor, the virtual pole, the family band
and the reality window. -/
inductive ReadSeat
  | floor
  | pole
  | family
  | reality

/-- The domain of a read: the shares at which that read is taken. -/
def seatDomain : ReadSeat -> RatV3 -> Prop
  | ReadSeat.floor, eps => qEq eps qZero
  | ReadSeat.pole, eps => qEq eps qZero
  | ReadSeat.family, eps => qLe qZero eps ∧ qLe eps qHalf
  | ReadSeat.reality, eps => qLe qZero eps ∧ qLt eps qQuarter

/-- The quark channel step: two over the coloured family carrier. -/
def deltaQ : RatV3 := qNatRatio qTwo dimColoredFamilyCarrier (by decide)

/-- The neutrino channel step: two over the core pair algebra dimension. -/
def deltaNu : RatV3 := qNatRatio qTwo dimK1 (by decide)

/-- The lepton channel step: two over the family carrier dimension. -/
def deltaL : RatV3 := qNatRatio qTwo dimFamilyCarrier (by decide)

/-- The Koide channel step of a family: zero is the quark, one the neutrino and
two the lepton. -/
def koideStep (k : Fin 3) : RatV3 :=
  if k.val = 0 then deltaQ else if k.val = 1 then deltaNu else deltaL

/-! ## T.QB.2.1 — positivity, the trace law, the extremes and the site sum -/

/-- The squared Hilbert-Schmidt norm is nonnegative and vanishes only at the zero
matrix; the second-order entropy is nonnegative and vanishes only at the circular
state. -/
def T_QB_2_1_hs_posdef_stmt : Prop :=
  (∀ X : Mat4, IsHerm4 X →
    qLe qZero (hsNormSq X) ∧ (qEq (hsNormSq X) qZero ↔ mEq X (mZero 4))) ∧
  (∀ rho : Mat4, IsHerm4 rho →
    qLe qZero (deltaS2 rho) ∧ (qEq (deltaS2 rho) qZero ↔ mEq rho rho_circ))

/-- The Pauli-15 trace law: the squared norm of a Pauli combination is a quarter
of the squared coefficient vector, its entropy is half of it, and the quadratic
variance is eight times the entropy. -/
def T_QB_2_1_pauli_norm_stmt : Prop :=
  (∀ r : Fin 15 -> RatV3,
    qEq (hsNormSq (pauliVec15 r)) (qMul qQuarter (vecNormSq15 r)) ∧
    qEq (deltaS2 (mAdd rho_circ (pauliVec15 r))) (qMul qHalf (vecNormSq15 r))) ∧
  (∀ rho : Mat4, qEq (varK2 rho) (qMul qEight (deltaS2 rho)))

/-- The two extremes of the pair algebra: the antisymmetric projector and a third
of the symmetric one. -/
def T_QB_2_1_extremes_stmt : Prop :=
  qEq (hsNormSq (deltaRho PiV)) qThreeQuarters ∧
  qEq (hsNormSq (deltaRho (mScale gThird PiR))) qTwelfth ∧
  qEq (deltaS2 PiV) qThreeHalves ∧
  qEq (deltaS2 (mScale gThird PiR)) qSixth

/-- The second-order entropy is invariant under a unitary gauge step. -/
def T_QB_2_1_unitary_inv_stmt : Prop :=
  ∀ (U : Mat4) (rho : Mat4), QB1.IsUnitary4 U → IsHerm4 rho →
    qEq (deltaS2 (QB1.gaugeStep U U rho)) (deltaS2 rho)

/-- The site sums: the empty site carries no entropy, the site entropy is additive
under concatenation, the site variance is eight times the site entropy, and n
copies of one partner state carry n times its entropy. -/
def T_QB_2_1_site_sum_stmt : Prop :=
  qEq (siteDeltaS2 []) qZero ∧
  (∀ a b : List Mat4,
    qEq (siteDeltaS2 (a ++ b)) (qAdd (siteDeltaS2 a) (siteDeltaS2 b))) ∧
  (∀ ps : List Mat4, qEq (siteVarK2 ps) (qMul qEight (siteDeltaS2 ps))) ∧
  (∀ (n : Nat) (rho : Mat4),
    qEq (siteDeltaS2 (List.replicate n rho)) (qMul (qOfInt (n : Int)) (deltaS2 rho)))

/-! ## T.QB.2.2 — the thermal contraction and sector squaring -/

/-- The contraction is the square of one minus a quarter of the conformal factor,
so it is the complement of half the thermal defect; for a conformal factor between
zero and one it lies strictly between zero and one, and at the critical factor it
is nine sixteenths. -/
def T_QB_2_2_contraction_stmt : Prop :=
  (∀ gamma : RatV3, qEq (qSub qOne (qMul qHalf (thermD gamma))) (thermContract gamma)) ∧
  (∀ gamma : RatV3, qLt qZero gamma → qLe gamma qOne →
    qLt qZero (thermContract gamma) ∧ qLt (thermContract gamma) qOne ∧
    qLt qZero (thermD gamma)) ∧
  (qEq (thermC qOne) qThreeQuarters ∧ qEq (thermD qOne) qSevenEighths ∧
    qEq (thermContract qOne) qNineSixteenths ∧
    qEq (qSub qOne (thermContract qOne)) qSevenSixteenths)

/-- Every iterate of the contraction is positive and the iterates decrease. -/
def T_QB_2_2_iter_stmt : Prop :=
  ∀ (gamma : RatV3) (k : Nat), qLt qZero gamma → qLe gamma qOne →
    qLt qZero (qPow (thermContract gamma) k) ∧
    qLt (qPow (thermContract gamma) (k + 1)) (qPow (thermContract gamma) k)

/-- The quadratic correction of a Hermitian matrix is Hermitian and traceless, the
second-order thermal step preserves hermiticity and trace freeness, and a sector
direction squares into the even-even sector, as does its correction. -/
def T_QB_2_2_quad_sector_stmt : Prop :=
  (∀ d : Mat4, IsHerm4 d →
    IsHerm4 (quadTraceless d) ∧ gEq (tr4 (quadTraceless d)) gZero) ∧
  (∀ (gamma : RatV3) (d : Mat4), IsHerm4 d →
    IsHerm4 (thermStep2 gamma d) ∧
    (gEq (tr4 d) gZero → gEq (tr4 (thermStep2 gamma d)) gZero)) ∧
  (∀ (s t : RatV3) (d : Mat4),
    (qEq s sPlus ∨ qEq s sMinus) → (qEq t sPlus ∨ qEq t sMinus) →
    InSector s t d → E_pp (mMul d d) ∧ E_pp (quadTraceless d))

/-! ## T.QB.2.3 — the Born duality, the ADM split and the horizon -/

/-- The Born-radius duality: the hidden mass and the Born width are reciprocal,
the Schwarz radius is twice the Newton coupling times the hidden mass, the product
of the width and the radius is twice the coupling, and the radius is the critical
count times the width. -/
def T_QB_2_3_born_duality_stmt : Prop :=
  ∀ (h0 h0inv l2 l2inv Einv : RatV3) (E : Nat),
    qEq (qMul h0 h0inv) qOne → qEq (qMul l2 l2inv) qOne →
    qEq (qMul (qOfInt (E : Int)) Einv) qOne →
    qEq (qMul (muHid h0inv l2 E) (bornWidth h0 l2inv Einv)) qOne ∧
    qEq (rSchw h0 E) (qMul qTwo (qMul (gNewton h0 l2inv) (muHid h0inv l2 E))) ∧
    qEq (qMul (bornWidth h0 l2inv Einv) (rSchw h0 E)) (qMul qTwo (gNewton h0 l2inv)) ∧
    qEq (rSchw h0 E) (qMul (kCrit l2 E) (bornWidth h0 l2inv Einv))

/-- The admissible split: the local coupling is the conformal factor times the
Newton coupling, it is the Newton coupling at the bare real pole, the squared
energy is the factor times the squared rest mass when the momentum vanishes, it
grows with the momentum while the factor is positive, and at the bare pole it is
the squared ground energy of the Born width. -/
def T_QB_2_3_adm_split_stmt : Prop :=
  (∀ (eps h0 l2inv : RatV3),
    qEq (gLocal eps h0 l2inv) (qMul (omegaSq eps) (gNewton h0 l2inv))) ∧
  (∀ (h0 l2inv : RatV3), qEq (gLocal qZero h0 l2inv) (gNewton h0 l2inv)) ∧
  (∀ (eps m : RatV3), qEq (admEnergySq eps m qZero) (qMul (omegaSq eps) (qMul m m))) ∧
  (∀ (eps m pSq : RatV3), qLt qZero (omegaSq eps) → qLt qZero pSq →
    qLt (admEnergySq eps m qZero) (admEnergySq eps m pSq)) ∧
  (∀ (eps h0 l2inv : RatV3), qLt qZero h0 → qLt qZero l2inv → qLt qZero eps →
    qLt eps qQuarter →
    qLt qZero (gLocal eps h0 l2inv) ∧ qLt (gLocal eps h0 l2inv) (gNewton h0 l2inv)) ∧
  (∀ m : RatV3, qEq (admEnergySq qZero m (bornMinPSq m)) (bornMinESq m))

/-- The critical count exceeds one for every registration count of at least two,
read against the located logarithm of two. -/
def T_QB_2_3_kcrit_cut_stmt : Prop := ∀ E : Nat, 2 <= E → cLt one (kCritCut E)

/-! ## T.QB.2.4 — the four reads and the Koide lock -/

/-- The four reads are a hierarchy: the floor and the pole are the reality window
at the unit factor, the reality window sits inside the family band where the
factor is positive, and the family band reaches past the quarter where the factor
turns negative. -/
def T_QB_2_4_seats_stmt : Prop :=
  (∀ eps : RatV3, (seatDomain ReadSeat.floor eps ∨ seatDomain ReadSeat.pole eps) →
    seatDomain ReadSeat.reality eps ∧ qEq (omegaSq eps) qOne) ∧
  (∀ eps : RatV3, seatDomain ReadSeat.reality eps →
    seatDomain ReadSeat.family eps ∧ qLt qZero (omegaSq eps)) ∧
  (∃ eps : RatV3, seatDomain ReadSeat.family eps ∧ ¬ seatDomain ReadSeat.reality eps ∧
    qLt (omegaSq eps) qZero)

/-- The Koide channel step lock: twenty-seven quark steps, sixteen neutrino steps
and nine lepton steps are all the share two, three quark steps are one lepton
step, and the steps increase from the quark to the lepton. -/
def T_QB_2_4_koide_lock_stmt : Prop :=
  koideStep 0 = deltaQ ∧ koideStep 1 = deltaNu ∧ koideStep 2 = deltaL ∧
  qEq (qMul (qOfInt 27) deltaQ) qTwo ∧
  qEq (qMul (qOfInt 16) deltaNu) qTwo ∧
  qEq (qMul (qOfInt 9) deltaL) qTwo ∧
  qEq (qMul qThree deltaQ) deltaL ∧
  qLt deltaQ deltaNu ∧ qLt deltaNu deltaL

end QB2

end Qubiticks