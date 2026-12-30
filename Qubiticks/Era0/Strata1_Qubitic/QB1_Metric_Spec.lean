import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — SPEC (definitions and statements only).

The first tier above the algebra: the pair algebra of QB.0 is given a metric by
handing each edge a local field, and the field is driven by exact shares.  Nothing
below leaves the integers: every phase charge is a rational share, every interval
is a finite sum of shares, and the two constants of the calibration are cuts from
the transcendental tier, never evaluated numbers.

  D.QB.1.1  the rung- and family-indexed edge field, the emergent metric, the
            Poisson tick dilation, the projection spread and the action
            calibration against the cuts of the transcendental tier.
  D.QB.1.2  discrete chains, the path-ordered holonomy, Wilson loops, gauge
            steps and the non-abelian plaquette.
  D.QB.1.3  the nine-interface ladder and the matter-register closure.
  D.QB.1.4  rung saturation, the complex circle and the Bloch sphere, the
            signed real-pole phase charge, the quadrant predicates and the
            reflection group.

  T.QB.1.1  three regimes of the field, the density-driven contraction, the
            emergent Lorentzian signature, the projection band, the action
            calibration and the finite-order non-closure brackets.
  T.QB.1.2  holonomy, backtrack cancellation, gauge invariance of the Wilson
            loop and the non-abelian plaquette witness.
  T.QB.1.3  the carrier ladder and the register closure counts.
  T.QB.1.4  the saturation identity, the pole identity, the circle closure with
            an explicit pole-crossing witness, and the reflection laws.

The tier is PROMOTED.  Every statement below is proved in the QB.1 proof modules
(QB1_Alg_Proofs and QB1_Cut_Proofs, re-exported by QB1_Metric_Proofs), and the
eight Blueprint cards D.QB.1.1 through T.QB.1.4 carry the block lines, the card
fields and the declaration lists.  Eighteen statements, eighteen proofs, and the
kernel footprint of every one of them is propext and Quot.sound at most: no
choice principle is used anywhere in the tier.
-/

/-!
@block D.QB.1.1 | The Edge Field, the Emergent Metric and the Calibration | Definition | Math
@stmt (1) cal(E) := { op("vac"), op("neu"), op("lep"), op("qua") } ; (2) cal(F) := { 1, 2, 3 } ; (3) e : cal(E) times cal(F) -> bb(Q)[i] ; (4) cal(C) := NN -> [cal(E) times cal(F)] ; (5) op("sum")([]) := 0 ; op("sum")(op("cons")(p, L)) := p + op("sum")(L) ; (6) op("eps")(c, e) := op("sum")({ e(p) : p in c(e) }) ; (7) omega^2(e_q) := 1 - 4 e_q ; (8) op("band")(e_0, delta) := omega^2(e_0) - omega^2(e_0 + delta) ; (9) op("field")(c, e) := omega^2(op("eps")(c, e)) dot.c op("bare") ; (10) op("rate")(c, e) := omega^2(op("eps")(c, e)) dot.c lambda_0 ; (11) eta(mu) := -1 (mu = 0) ; eta(mu) := 1 (mu != 0) ; (12) g(mu, mu) := omega^2(e_q) eta(mu) ; (13) op("flat2")(op("dx")) := sum_(mu = 0)^3 eta(mu) op("dx")_mu op("dx")_mu ; (14) op("ds2")(op("dx")) := sum_(mu = 0)^3 g(mu, mu) op("dx")_mu op("dx")_mu ; (15) h_(op("act")) := ln 3 + ln 3 ; (16) op("twopi") := pi + pi ; (17) op("fourpi") := op("twopi") + op("twopi") ; (18) op("minunc")(u) <=> op("fourpi") dot.c u approx h_(op("act")) ; (19) op("app")(c, e, p)(e') := op("cons")(p, c(e')) (e' = e) ; op("app")(c, e, p)(e') := c(e') (e' != e) ; (20) op("tick")(c, n) := op("sum")(op("rep")(c, n)) ; (21) 1/6, 1/5, 17/100, 18/100, 218/100, 220/100 : bb(Q)[i]
@type cal(E) := [4] ; cal(F) := [3] ; e : cal(E) times cal(F) -> bb(Q) ; cal(C) : NN -> [cal(E) times cal(F)] ; op("sum") : [bb(Q)] -> bb(Q) ; op("rep") : bb(Q) times NN -> [bb(Q)] ; op("eps") : (cal(E) times cal(F) -> bb(Q)) times cal(C) times NN -> bb(Q) ; omega^2, op("band") : bb(Q) times bb(Q) -> bb(Q) ; op("field"), op("rate") : bb(Q) times (cal(E) times cal(F) -> bb(Q)) times cal(C) times NN -> bb(Q) ; eta : [4] -> bb(Q) ; g : [4] times [4] -> bb(Q) ; op("flat2"), op("ds2") : ([4] -> bb(Q)) -> bb(Q) ; h_(op("act")), op("twopi"), op("fourpi") : bb(R) ; op("minunc") : bb(R) -> bb(F)_2 ; op("app") : cal(C) times NN times (cal(E) times cal(F)) -> cal(C) ; op("tick") : bb(Q) times NN -> bb(Q) ; 1/6, 1/5, 17/100, 18/100, 218/100, 220/100 : bb(Q)
@semantics cal(E) := { op("vac"), op("neu"), op("lep"), op("qua") } ; cal(F) := { 1, 2, 3 } ; e : cal(E) times cal(F) -> bb(Q)[i] ; cal(C) : NN -> [cal(E) times cal(F)] ; op("sum")([]) := 0 ; op("sum")(op("cons")(p, L)) := p + op("sum")(L) ; op("rep")(c, 0) := [] ; op("rep")(c, n + 1) := op("cons")(c, op("rep")(c, n)) ; op("eps")(c, e) := op("sum")({ e(p) : p in c(e) }) ; omega^2(e_q) := 1 - 4 e_q ; op("band")(e_0, delta) := omega^2(e_0) - omega^2(e_0 + delta) ; op("field")(c, e) := omega^2(op("eps")(c, e)) dot.c op("bare") ; op("rate")(c, e) := omega^2(op("eps")(c, e)) dot.c lambda_0 ; eta(mu) := -1 (mu = 0) ; eta(mu) := 1 (mu != 0) ; g(mu, mu) := omega^2(e_q) eta(mu) ; op("flat2")(op("dx")) := sum_(mu = 0)^3 eta(mu) op("dx")_mu op("dx")_mu ; op("ds2")(op("dx")) := sum_(mu = 0)^3 g(mu, mu) op("dx")_mu op("dx")_mu ; h_(op("act")) := ln 3 + ln 3 ; op("twopi") := pi + pi ; op("fourpi") := op("twopi") + op("twopi") ; op("minunc")(u) <=> op("fourpi") dot.c u approx h_(op("act")) ; op("app")(c, e, p)(e') := op("cons")(p, c(e')) (e' = e) ; op("app")(c, e, p)(e') := c(e') (e' != e) ; op("tick")(c, n) := op("sum")(op("rep")(c, n))
@basis D.BT.3.1, D.BT.3.2, D.BT.1.1, D.BT.2.2, D.QB.0.4
@math The metric tier hands each edge of the pair a local field, and the field is driven by exact shares. A rung is one of the four levels of the capacity ladder and a family one of the three widths, so a bare charge is a share indexed by the pair; an edge hosts a finite list of excitations and its local density is the finite sum of their charges. The conformal factor is one minus four times the density, and it is the only place where the density enters: the local action field and the Poisson tick rate are the same factor applied to two bare constants, the projection band is the drop of the factor across a share interval, and every diagonal entry of the emergent metric is the factor times one signature entry. The interval of the metric is the four-term sum over the directions, and the flat interval is the same sum with the bare signature. The two calibration constants are built from the transcendental tier and never evaluated: the action constant is the logarithm of three added to itself, and the circle constants are the circle constant added to itself once and twice. The six exact shares of the last clause are the endpoints of the two certified brackets. Nothing in this block leaves the integers: a share is a pair of integers, a sum is a finite recursion, and both calibration constants are cuts of the transcendental stratum.
@phys An edge is a place where the pair can be excited, and what a field sees is the total charge parked there. The conformal factor is the reading of that charge: below a quarter the factor is positive and the edge is metrically ordinary, at a quarter it vanishes, and above it the factor turns negative and the edge has become a gain rather than a loss. The action constant and the circle constant are thresholds, not numbers, and the brackets on them say how far a finite registration can be from either.
@decl Qubiticks.QB1.Rung
@decl Qubiticks.QB1.Family
@decl Qubiticks.QB1.EpsTable
@decl Qubiticks.QB1.EdgeConfig
@decl Qubiticks.QB1.qSum
@decl Qubiticks.QB1.edgeEps
@decl Qubiticks.QB1.omegaSq
@decl Qubiticks.QB1.projBandWidth
@decl Qubiticks.QB1.hSqField
@decl Qubiticks.QB1.poissonRateSq
@decl Qubiticks.QB1.etaDiag
@decl Qubiticks.QB1.metricDiag
@decl Qubiticks.QB1.etaInterval
@decl Qubiticks.QB1.metricInterval
@decl Qubiticks.QB1.hActionCut
@decl Qubiticks.QB1.twoPiCut
@decl Qubiticks.QB1.fourPiCut
@decl Qubiticks.QB1.minUncRel
@decl Qubiticks.QB1.qSixth
@decl Qubiticks.QB1.qFifth
@decl Qubiticks.QB1.q17c
@decl Qubiticks.QB1.q18c
@decl Qubiticks.QB1.q218c
@decl Qubiticks.QB1.q220c
@decl Qubiticks.QB1.appendExc
@decl Qubiticks.QB1.tickEps
@decl Qubiticks.QB1.RMat4
@decl Qubiticks.QB1.RMat3
@decl Qubiticks.QB1.qComp
@decl Qubiticks.QB1.spatialEntry
@decl Qubiticks.QB1.spatialBlock
@decl Qubiticks.QB1.gBar
@decl Qubiticks.QB1.rmScale
@decl Qubiticks.QB1.gMetric
@decl Qubiticks.QB1.spatialTrace
@decl Qubiticks.QB1.hhat0
@decl Qubiticks.QB1.hhat1
@decl Qubiticks.QB1.hhat2
@decl Qubiticks.QB1.hhatTrace
@decl Qubiticks.QB1.det3
@decl Qubiticks.QB1.adj3
@decl Qubiticks.QB1.minor4
@decl Qubiticks.QB1.det4
@decl Qubiticks.QB1.detBar
@decl Qubiticks.QB1.sum3
@decl Qubiticks.QB1.dot3
@decl Qubiticks.QB1.matVec3
@decl Qubiticks.QB1.quad3
@decl Qubiticks.QB1.inv3
@decl Qubiticks.QB1.PositiveDefinite3
@decl Qubiticks.QB1.Tensor4
@decl Qubiticks.QB1.sym3
@decl Qubiticks.QB1.gaugeShiftTensor
@decl Qubiticks.QB1.gaugeShift
@decl Qubiticks.QB1.sum4
@decl Qubiticks.QB1.etaMat
@decl Qubiticks.QB1.boxH
@decl Qubiticks.QB1.ddTrace
@decl Qubiticks.QB1.dmuDivH
@decl Qubiticks.QB1.dnuDivH
@decl Qubiticks.QB1.traceField
@decl Qubiticks.QB1.boxTrace
@decl Qubiticks.QB1.divDivH
@decl Qubiticks.QB1.linEinsteinCore
@decl Qubiticks.QB1.linEinstein
@decl Qubiticks.QB1.TranslationRotationLock
-/

/-!
@block D.QB.1.2 | Chains, the Path-Ordered Holonomy and the Plaquette | Definition | Math
@stmt (1) cal(K) := [op("Mat")_4(bb(Q)[i])] ; (2) op("holonomy")([]) := 1 ; op("holonomy")(op("cons")(U, g)) := U dot.c op("holonomy")(g) ; (3) op("wilson")(g) := op("Tr")(op("holonomy")(g)) ; (4) op("gauge")(V_u, V_v, U) := V_u U V_v^dagger ; (5) op("plaq")(U_1, U_2, U_3, U_4) := U_1 U_2 U_3^dagger U_4^dagger ; (6) op("unitary")(U) <=> U^dagger U approx 1 and U U^dagger approx 1
@type cal(K) := [op("Mat")_4(bb(Q)[i])] ; op("holonomy") : cal(K) -> op("Mat")_4(bb(Q)[i]) ; op("wilson") : cal(K) -> bb(Q)[i] ; op("gauge") : op("Mat")_4 times op("Mat")_4 times op("Mat")_4 -> op("Mat")_4 ; op("plaq") : op("Mat")_4 times op("Mat")_4 times op("Mat")_4 times op("Mat")_4 -> op("Mat")_4 ; op("unitary") : op("Mat")_4 -> bb(F)_2
@semantics cal(K) := [op("Mat")_4(bb(Q)[i])] ; op("holonomy")([]) := 1 ; op("holonomy")(op("cons")(U, g)) := U dot.c op("holonomy")(g) ; op("wilson")(g) := op("Tr")(op("holonomy")(g)) ; op("gauge")(V_u, V_v, U) := V_u U V_v^dagger ; op("plaq")(U_1, U_2, U_3, U_4) := U_1 U_2 U_3^dagger U_4^dagger ; op("unitary")(U) <=> U^dagger U approx 1 and U U^dagger approx 1
@basis D.BT.3.3, D.BT.3.4, D.QB.0.4
@math A chain is a finite list of link matrices, and its holonomy is the path-ordered product read from the left, starting at the identity. The Wilson loop is the trace of the holonomy, one gauge step conjugates the first link by a unitary on the left and the second by its conjugate transpose on the right, and the plaquette is the product of two links followed by the two conjugate links, which is the curvature around one square. A link is unitary when both products with its conjugate transpose are the identity. The four blocks of this tier are therefore the four readings of one chain: its transport, its trace, its gauge motion and its curvature.
@phys A chain is a walk on the edges of the pair, and the holonomy is what the walk does to a direction. The Wilson loop is the closed reading of the walk, and the plaquette is the smallest closed walk there is: if it is not the identity then the stratum has curvature and the pair algebra is not a product of the edges.
@decl Qubiticks.QB1.Chain4
@decl Qubiticks.QB1.holonomy4
@decl Qubiticks.QB1.wilsonLoop4
@decl Qubiticks.QB1.gaugeStep
@decl Qubiticks.QB1.plaquette
@decl Qubiticks.QB1.IsUnitary4
-/

/-!
@block D.QB.1.3 | The Interface Ladder and the Register Closure | Definition | Math
@stmt (1) d_(op("anti")) := 6 ; (2) d_(op("pair")) := C_q ; (3) d_(op("vac")) := 17 ; (4) d_(op("col")) := 25 ; (5) d_(op("car")) := 26 ; (6) n_(op("Maj")) := 6 ; (7) n_(op("lep")) := 12 ; (8) n_(op("qua")) := 24 ; (9) n_(op("D-")) := 1 ; (10) n_(op("vac")) := 1 ; (11) n_(op("reg")) := 44 ; (12) E_(op("int")) := 6 ; (13) n_(op("base")) := 82 ; (14) n_(op("tot")) := 126 ; (15) n_(op("cry")) := 144 ; (16) op("d")(i) := 18 + i
@type d_(op("anti")), d_(op("pair")), d_(op("vac")), d_(op("col")), d_(op("car")), n_(op("Maj")), n_(op("lep")), n_(op("qua")), n_(op("D-")), n_(op("vac")), n_(op("reg")), E_(op("int")), n_(op("base")), n_(op("tot")), n_(op("cry")) : NN ; op("d") : [9] -> NN
@semantics d_(op("anti")) := 6 ; d_(op("pair")) := C_q ; d_(op("vac")) := 17 ; d_(op("col")) := 25 ; d_(op("car")) := 26 ; n_(op("Maj")) := 6 ; n_(op("lep")) := 12 ; n_(op("qua")) := 24 ; n_(op("D-")) := 1 ; n_(op("vac")) := 1 ; n_(op("reg")) := 6 + 12 + 24 + 1 + 1 ; E_(op("int")) := 6 ; n_(op("base")) := 82 ; n_(op("cry")) := 8 (n_(op("reg")) - d_(op("car"))) ; n_(op("tot")) := n_(op("base")) + n_(op("reg")) ; op("d")(i) := 18 + i
@basis D.QB.0.1, D.BT.1.1, T.BT.0.1
@math The carrier is built in four steps and the ladder that reaches it climbs one rank at a time: the pair block plus the antisymmetric block gives ten and six, the vacuum node is appended, then the colour octet, then the closing node which is the carrier of the stratum. The nine interfaces are one rank apart and the ladder closes on the carrier. The register is the sum of the five registration families, the excess of the register over the carrier is three internal ranks, the crystal count is eight times that excess, and the base plus the register is the closure count. Every number in this block is an integer, and every identity is a finite count.
@phys The carrier is the room a stratum has, and the register is what is actually written in it. The register is larger than the carrier, and the excess is not an error: it is the three internal ranks that the next stratum reads as its own capacity, and the crystal count is the eightfold of that excess.
@decl Qubiticks.QB1.dimAntisym
@decl Qubiticks.QB1.dimPair
@decl Qubiticks.QB1.dimVacExt
@decl Qubiticks.QB1.dimColorExt
@decl Qubiticks.QB1.dimCarrier
@decl Qubiticks.QB1.nMajorana
@decl Qubiticks.QB1.nLepton
@decl Qubiticks.QB1.nQuark
@decl Qubiticks.QB1.nDminus
@decl Qubiticks.QB1.nVac
@decl Qubiticks.QB1.nRegister
@decl Qubiticks.QB1.E_int
@decl Qubiticks.QB1.AtomicShellReference
@decl Qubiticks.QB1.stratum5ShellRef
@decl Qubiticks.QB1.nClosureBase
@decl Qubiticks.QB1.nClosureTotal
@decl Qubiticks.QB1.nCrystal
@decl Qubiticks.QB1.interfaceDim
-/

/-!
@block D.QB.1.4 | Saturation, the Circle, the Pole Charge and the Reflections | Definition | Math
@stmt (1) op("rung")(n) := 2^n ; (2) op("lev")(n) := (n + 1) 2^n ; (3) op("cum")(0) := 0 ; op("cum")(n + 1) := op("cum")(n) + op("lev")(n + 1) ; (4) op("chan")(n) := op("cum")(n) / n ; (5) op("circle")(z) <=> z_1 z_1 + z_2 z_2 approx 1 ; (6) op("bloch")(v) <=> v_1 v_1 + v_(2,1) v_(2,1) + v_(2,2) v_(2,2) approx 1 ; (7) op("pole")(x) := (1/4)(1 - x) ; (8) op("matter")(z) <=> 0 < z_1 ; (9) op("anti")(z) <=> z_1 < 0 ; (10) op("virt")(z) <=> z_1 approx 0 ; (11) op("left")(z) <=> 0 < z_2 ; (12) op("right")(z) <=> z_2 < 0 ; (13) op("realpole")(z) <=> z_2 approx 0 ; (14) op("refl")_("LR")(z) := (-z_1, z_2) ; (15) op("refl")_("UD")(z) := (z_1, -z_2) ; (16) op("refl")_("CPT")(z) := (-z_1, -z_2)
@type op("rung"), op("lev"), op("chan"), op("cum") : NN -> NN ; op("circle"), op("matter"), op("anti"), op("virt"), op("left"), op("right"), op("realpole") : bb(Q)[i] times bb(Q)[i] -> bb(F)_2 ; op("bloch") : bb(Q) times bb(Q) times bb(Q) -> bb(F)_2 ; op("pole") : bb(Q) -> bb(Q) ; op("refl")_("LR"), op("refl")_("UD"), op("refl")_("CPT") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] times bb(Q)[i]
@semantics op("rung")(n) := 2^n ; op("lev")(n) := (n + 1) 2^n ; op("cum")(0) := 0 ; op("cum")(n + 1) := op("cum")(n) + op("lev")(n + 1) ; op("chan")(n) := op("cum")(n) / n ; op("circle")(z) <=> z_1 z_1 + z_2 z_2 approx 1 ; op("bloch")(v) <=> v_1 v_1 + v_(2,1) v_(2,1) + v_(2,2) v_(2,2) approx 1 ; op("pole")(x) := (1/4)(1 - x) ; op("matter")(z) <=> 0 < z_1 ; op("anti")(z) <=> z_1 < 0 ; op("virt")(z) <=> z_1 approx 0 ; op("left")(z) <=> 0 < z_2 ; op("right")(z) <=> z_2 < 0 ; op("realpole")(z) <=> z_2 approx 0 ; op("refl")_("LR")(z) := (-z_1, z_2) ; op("refl")_("UD")(z) := (z_1, -z_2) ; op("refl")_("CPT")(z) := (-z_1, -z_2)
@basis D.BT.3.3, D.BT.3.4, T.BT.0.1, T.QB.0.1
@math Saturation is a count: the rung dimension doubles with the level, the node information of a level is the level count times the rung dimension, the cumulative information is the sum of the levels, and the information per channel is that sum divided by the level. The circle and the sphere are the two exact quadratic loci of the tier: a pair of shares lies on the unit circle when the sum of the two squares is one, and a triple of shares lies on the Bloch sphere when the sum of the three squares is one. The signed real-pole charge is a quarter of one minus the sign share, which inverts the conformal factor of the metric block. The four quadrants sort a pair by the signs of its two shares, the real pole is the vanishing of the imaginary share, and the three reflections act on the signs of the two shares: the left-right reflection on the real share, the up-down reflection on the imaginary share, and the charge-parity-time reflection on both, which is the negation of the pair.
@phys The saturated rungs are the small levels of the capacity ladder, and the quarter of the pole charge is the same quarter threshold the metric reads: the conformal factor and the pole charge are inverse readings of one sign. The reflections are the three ways a pair can be turned around, and the reflections that carry an antimatter quadrant into matter are the ones a ledger must name before it can call a registration a particle.
@decl Qubiticks.QB1.rungDim
@decl Qubiticks.QB1.levelInfo
@decl Qubiticks.QB1.cumInfo
@decl Qubiticks.QB1.chanInfo
@decl Qubiticks.QB1.OnUnitCircle
@decl Qubiticks.QB1.BlochVec
@decl Qubiticks.QB1.OnBlochSphere
@decl Qubiticks.QB1.poleEps
@decl Qubiticks.QB1.IsMatter
@decl Qubiticks.QB1.IsAntimatter
@decl Qubiticks.QB1.IsVirtualPole
@decl Qubiticks.QB1.IsLeftHanded
@decl Qubiticks.QB1.IsRightHanded
@decl Qubiticks.QB1.IsRealPole
@decl Qubiticks.QB1.reflLR
@decl Qubiticks.QB1.reflUD
@decl Qubiticks.QB1.reflCPT
-/

/-!
@block T.QB.1.1 | Three Regimes, Dilation, Signature and the Calibration | Theorem | Math
@stmt (1) e_q < 1/4 <=> 0 < omega^2(e_q) ; e_q approx 1/4 <=> omega^2(e_q) approx 0 ; 1/4 < e_q <=> omega^2(e_q) < 0 ; omega^2(0) approx 1 ; (2) op("band")(e_0, delta) approx 4 delta ; 0 < delta ==> 0 < op("band")(e_0, delta) ; (3) c(e) = [] ==> op("field")(c, e) approx op("bare") and op("rate")(c, e) approx lambda_0 ; (4) 0 < e(p) ==> op("eps")(c, e) < op("eps")(op("app")(c, e, p), e) and omega^2(op("app")(c, e, p), e) < omega^2(op("eps")(c, e)) ; (5) 0 < e(p) and 0 < op("bare") and 0 < lambda_0 and 0 < omega^2(op("eps")(c, e)) ==> op("field")(op("app")(c, e, p), e) < op("field")(c, e) and op("rate")(op("app")(c, e, p), e) < op("rate")(c, e) ; (6) 0 < c ==> exists n : 1/4 < op("tick")(c, n) ; (7) 0 <= e_q and e_q < 1/4 ==> g(0, 0) < 0 and 0 < g(mu, mu) (mu = 1, 2, 3) ; (8) op("ds2")(op("dx")) approx omega^2(e_q) op("flat2")(op("dx")) ; (9) op("isReal")(h_(op("act"))) and 218/100 < h_(op("act")) < 220/100 ; (10) op("isReal")(u) ==> (op("minunc")(u) <=> op("twopi") dot.c u approx ln 3) ; (11) 1/6 dot.c op("twopi") < ln 3 < 1/5 dot.c op("twopi") and 17/100 dot.c op("twopi") < ln 3 < 18/100 dot.c op("twopi")
@basis D.QB.1.1, D.BT.3.1, D.BT.3.2, D.BT.2.2, D.BT.1.1, T.BT.3.1, T.BT.3.2
@math The conformal factor is linear in the phase charge, so its three regimes are the three signs of one integer numerator: the factor is positive exactly below a quarter, vanishes exactly at a quarter and is negative exactly above it, and the bare real pole carries the unit factor. The projection band is four times the share interval, because the factor of a sum is the factor minus four times the increment, so any nonvanishing interval opens a positive band. An empty edge carries the bare fields; appending a positive excitation raises the density, contracts the conformal factor, and dilates both the local action field and the Poisson tick rate once the factor stays positive; finitely many copies of one charge cross the quarter, which is the Archimedean step of the tier. Inside the sub-critical window the emergent metric carries the Lorentzian signature, one minus entry and three plus entries, and every interval is the conformal factor times the flat interval, because the factor is distributed over the four directions of the sum. The action constant is a located cut between two and eighteen hundredths and two and twenty hundredths; on a located share the minimum-uncertainty relation holds exactly when twice pi times the share is the logarithm of three, since four pi is twice two pi and the action constant is twice the logarithm, and both sides are scaled by one half; and the ratio of the logarithm of three to twice pi lies between a sixth and a fifth and between seventeen and eighteen hundredths, each gap closed by two exact rational comparisons.
@phys The three regimes are the three things a density can do to an edge: below a quarter the edge dilates, at a quarter it is metrically silent, above it the factor changes sign and the edge has turned from a loss into a gain. The action constant and the circle constant are the two thresholds of the calibration, and the brackets say how close a finite registration can come to either. The two non-closure brackets are not defects: they say that the pair channel and the triple channel never synchronise, and they are the reason the ledger needs a bracket rather than an equality.
@proof op("sum")([]) = 0 and op("sum")(op("cons")(p, L)) = p + op("sum")(L) ==> op("eps")(op("app")(c, e, p), e) approx e(p) + op("eps")(c, e) | [D.QB.1.1, D.BT.1.1]
@proof 0 < delta ==> op("band")(e_0, delta) = 4 delta and 0 < 4 delta | [D.QB.1.1, D.BT.1.1]
@proof op("tick")(c, n) approx n dot.c c ; 0 < c ==> 1/4 < op("den")(c) dot.c c | [D.QB.1.1, D.BT.1.1]
@proof op("ds2")(op("dx")) = sum_(mu = 0)^3 omega^2(e_q) eta(mu) op("dx")_mu op("dx")_mu approx omega^2(e_q) sum_(mu = 0)^3 eta(mu) op("dx")_mu op("dx")_mu = omega^2(e_q) op("flat2")(op("dx")) | [D.QB.1.1, D.QB.0.4]
@proof h_(op("act")) = ln 3 + ln 3 = 2 dot.c ln 3 and op("fourpi") = op("twopi") + op("twopi") = 2 dot.c op("twopi") ; u dot.c op("fourpi") approx h_(op("act")) <=> u dot.c op("twopi") approx ln 3 | [D.BT.3.1, D.QB.1.1, D.BT.2.2]
@proof 1/6 dot.c 630/100 = 105/100 < 109/100 < ln 3 and ln 3 < 110/100 < 628/500 = 1/5 dot.c 628/100 < 1/5 dot.c op("twopi") | [T.BT.3.1, T.BT.3.2, D.BT.3.2]
@decl Qubiticks.QB1.T_QB_1_1_regimes
@decl Qubiticks.QB1.T_QB_1_1_projband
@decl Qubiticks.QB1.T_QB_1_1_density
@decl Qubiticks.QB1.T_QB_1_1_signature
@decl Qubiticks.QB1.T_QB_1_1_action
@decl Qubiticks.QB1.T_QB_1_1_minunc
@decl Qubiticks.QB1.T_QB_1_1_bracket
@decl Qubiticks.QB1.T_QB_1_1_full_signature
@decl Qubiticks.QB1.T_QB_1_1_lin_einstein_gauge
@decl Qubiticks.QB1.T_QB_1_1_spin2_polarization
@decl Qubiticks.QB1.T_QB_1_1_offpole
@decl Qubiticks.QB1.T_QB_1_1_action_lock
-/

/-!
@block T.QB.1.2 | Holonomy, Backtracking and the Wilson Loop | Theorem | Math
@stmt (1) op("holonomy")([]) approx 1 ; (2) op("holonomy")(op("cat")(g_1, g_2)) approx op("holonomy")(g_1) op("holonomy")(g_2) ; (3) op("unitary")(1) ; (4) op("unitary")(U) ==> op("unitary")(U^dagger) ; (5) op("unitary")(U) and op("unitary")(V) ==> op("unitary")(U V) ; (6) op("unitary")(U) (forall U in g) ==> op("unitary")(op("holonomy")(g)) ; (7) op("unitary")(U) ==> op("holonomy")(op("cat")(U, U^dagger)) approx 1 ; (8) op("unitary")(V) ==> op("wilson")(op("gauge")(V, V, U)) approx op("wilson")(U) ; (9) op("unitary")(V_0) and op("unitary")(V_1) ==> op("wilson")(op("cat")(op("gauge")(V_0, V_1, U_1), op("gauge")(V_1, V_0, U_2))) approx op("wilson")(op("cat")(U_1, U_2)) ; (10) op("unitary")(op("sq")(op("Uc"))) and op("unitary")(P_(0 1)) and not (op("plaq")(op("sq")(op("Uc")), P_(0 1), op("sq")(op("Uc")), P_(0 1)) approx 1)
@basis D.QB.1.2, D.QB.0.4, D.BT.3.3, D.BT.3.4
@math The holonomy of the empty chain is the identity and the holonomy of a concatenation is the product of the holonomies, read in the order the two chains are walked. The unitaries are closed under the identity, the conjugate transpose, the product and the holonomy of a chain whose links are all unitary, so a chain of unitary links transports unitarily. A link followed by its own conjugate transpose closes the loop, so the backtracking holonomy is the identity. The Wilson loop of a link conjugated by a unitary is the Wilson loop of the link: the conjugation is absorbed by the cyclicity of the trace, and the same holds for a two-link loop, where the two intermediate unitaries cancel against their conjugate transposes. The curvature does not vanish: the tensor square of the cyclic unitary and a pair direction are both unitary, and their plaquette is not the identity, which is the finite statement that the pair algebra is not a product of the edges.
@phys A closed walk on the pair must return to where it started, and the backtracking statement is exactly that: a step and its inverse give the identity. The plaquette that is not the identity is the curvature of the stratum, and it is what makes the algebra of the pair non-abelian rather than a product of its edges.
@proof op("holonomy")([]) = 1 and op("holonomy")(op("cons")(U, g)) = U dot.c op("holonomy")(g) ==> op("holonomy")(op("cat")(g_1, g_2)) approx op("holonomy")(g_1) op("holonomy")(g_2) | [D.QB.1.2, D.BT.3.3]
@proof (U V)^dagger (U V) = V^dagger (U^dagger U) V and U^dagger U approx 1 ==> op("unitary")(U V) | [D.QB.1.2, D.BT.3.4]
@proof op("Tr")(V U V^dagger) = op("Tr")((U V^dagger) V) = op("Tr")(U (V^dagger V)) approx op("Tr")(U) | [D.QB.1.2, D.BT.3.3]
@proof op("sq")(op("Uc"))^3 approx 1 and P_(0 1) P_(0 1) approx 1 and op("plaq")(op("sq")(op("Uc")), P_(0 1), op("sq")(op("Uc")), P_(0 1)) not approx 1 | [D.QB.0.4, D.QB.1.2]
@decl Qubiticks.QB1.T_QB_1_2_holonomy
@decl Qubiticks.QB1.T_QB_1_2_backtrack
@decl Qubiticks.QB1.T_QB_1_2_gauge
@decl Qubiticks.QB1.T_QB_1_2_plaquette
-/

/-!
@block T.QB.1.3 | The Carrier Ladder and the Register Closure | Theorem | Math
@stmt (1) d_(op("pair")) = 10 + d_(op("anti")) and d_(op("vac")) = d_(op("pair")) + 1 and d_(op("col")) = d_(op("vac")) + 8 and d_(op("car")) = d_(op("col")) + 1 and d_(op("car")) = 26 ; (2) i < j ==> op("d")(i) < op("d")(j) ; op("d")(7) = d_(op("col")) ; op("d")(8) = d_(op("car")) ; (3) n_(op("Maj")) + n_(op("lep")) + n_(op("qua")) + n_(op("D-")) + n_(op("vac")) = n_(op("reg")) and n_(op("reg")) = 44 and n_(op("reg")) - d_(op("car")) = 3 E_(op("int")) and n_(op("cry")) = 8 (n_(op("reg")) - d_(op("car"))) and n_(op("base")) + n_(op("reg")) = n_(op("tot")) and n_(op("tot")) = 126
@basis D.QB.1.3, T.QB.0.1, D.QB.0.2, D.BT.1.1
@math The carrier is reached in four steps and the ladder closes on it: the pair block is ten plus the antisymmetric six, the vacuum node is one more, the colour octet eight more, and the closing node one more, which is the carrier of six and twenty. The nine interfaces are strictly increasing in their rank, the seventh lands on the carrier with the colour octet appended and the eighth on the carrier itself. The register is the sum of the five registration families and equals four and forty; the excess over the carrier is three times the internal energy rank; the crystal count is eightfold that excess; and the base plus the register is the closure count of one hundred and twenty-six.
@phys The ladder is the shape of the room a stratum has: two blocks, a node, an octet and a closing node. The register is what the stratum writes into it, and the closure count is the sum the next stratum starts from.
@proof n_(op("Maj")) + n_(op("lep")) + n_(op("qua")) + n_(op("D-")) + n_(op("vac")) = 6 + 12 + 24 + 1 + 1 = 44 | [D.QB.1.3]
@proof d_(op("pair")) = 10 + 6 = 16 ; d_(op("vac")) = 17 ; d_(op("col")) = 25 ; d_(op("car")) = 26 | [D.QB.1.3, T.QB.0.1]
@proof 44 - 26 = 18 = 3 dot.c 6 ; 8 dot.c 18 = 144 ; 82 + 44 = 126 | [D.QB.1.3, D.QB.0.2]
@decl Qubiticks.QB1.T_QB_1_3_ladder
@decl Qubiticks.QB1.T_QB_1_3_interface
@decl Qubiticks.QB1.T_QB_1_3_register
-/

/-!
@block T.QB.1.4 | Saturation, the Pole, the Circle and the Reflections | Theorem | Math
@stmt (1) op("cum")(n) = n D_tau(n) ; op("chan")(3) = C_q ; 4 <= n ==> C_q < D_tau(n) ; op("rung")(n + 1) = 2 op("rung")(n) ; op("rung")(0) = 1, op("rung")(1) = 2, op("rung")(2) = 4, op("rung")(3) = 8 ; (2) omega^2(op("pole")(x)) approx x ; op("matter")(z) <=> op("pole")(z_1) < 1/4 ; op("virt")(z) <=> op("pole")(z_1) approx 1/4 ; op("anti")(z) <=> 1/4 < op("pole")(z_1) ; op("circle")(z) and op("realpole")(z) ==> op("pole")(z_1) approx 0 or op("pole")(z_1) approx 1/2 ; op("bloch")(v) ==> (v_1 v_1 approx 1 <=> v_(2,1) approx 0 and v_(2,2) approx 0) ; (3) op("circle")(z_1) and op("circle")(z_2) ==> op("circle")(z_1 z_2) ; exists z : op("circle")(z) and op("matter")(z) and op("left")(z) and op("anti")(z z) and op("left")(z z) ; (4) op("circle")(z) ==> op("circle")(op("refl")_("LR")(z)) and op("circle")(op("refl")_("UD")(z)) and op("circle")(op("refl")_("CPT")(z)) ; op("refl")_("LR")(op("refl")_("LR")(z)) approx z and op("refl")_("UD")(op("refl")_("UD")(z)) approx z and op("refl")_("CPT")(op("refl")_("CPT")(z)) approx z ; op("pole")(z_1) + op("pole")(op("refl")_("LR")(z)_1) approx 1/2 ; op("pole")(z_1) + op("pole")(op("refl")_("CPT")(z)_1) approx 1/2 ; op("refl")_("CPT")(z) approx op("refl")_("UD")(op("refl")_("LR")(z)) approx -z ; op("anti")(z) and op("left")(z) ==> op("matter")(op("refl")_("LR")(z)) and op("left")(op("refl")_("LR")(z)) ; op("anti")(z) and op("right")(z) ==> op("matter")(op("refl")_("CPT")(z)) and op("left")(op("refl")_("CPT")(z)) ; op("left")(z) ==> op("right")(op("refl")_("UD")(z)) and op("right")(z) ==> op("left")(op("refl")_("UD")(z))
@basis D.QB.1.4, D.BT.3.3, D.BT.3.4, T.QB.0.1
@math The cumulative node information saturates the rung dimension: it is the level count times the rung dimension, the third level carries one pair capacity per channel, and every rung from the fourth on exceeds the pair capacity. The signed real-pole charge inverts the conformal factor of the metric block, and it sorts the three quadrants against the quarter threshold: matter below, the virtual pole at the quarter, antimatter above. On the unit circle with a vanishing imaginary share the pole charge is either zero or one half, the two ends of the segment the inversion sweeps; and on the Bloch sphere a triple with first squared share one is exactly a triple with both remaining shares zero. The unit circle is closed under the product of shares, because the product of the conjugate pairs is the product of the moduli, and one share of it squares from the left-handed matter quadrant into the left-handed antimatter quadrant, which is the creation pole crossed once. The three reflections preserve the circle, are involutions, commute, and carry the pole charge to its complement to one half; the left-right reflection carries an antimatter left-handed quadrant into matter, the charge-parity-time reflection carries an antimatter right-handed quadrant into matter, and the up-down reflection swaps the two hands.
@phys The pole charge is the other half of the metric reading: the conformal factor and the pole charge are inverse, so the quarter threshold sorts both. The circle is closed under multiplication, which is what lets one share of it be squared without leaving the circle, and the square of a left-handed matter share is a left-handed antimatter share: the creation pole is crossed once and the handedness survives. The three reflections are the three ways to turn a pair around, and the two that carry antimatter into matter are the ones a ledger must name before it can call a registration a particle.
@proof op("cum")(n + 1) = op("cum")(n) + (n + 2) 2^(n + 1) and D_tau(n + 1) = 2 D_tau(n) ==> op("cum")(n) = n D_tau(n) | [D.QB.1.4, D.QB.1.3]
@proof op("pole")(x) = (1/4)(1 - x) and omega^2(y) = 1 - 4 y ==> omega^2(op("pole")(x)) approx x ; op("pole")(x) < 1/4 <=> 0 < x | [D.QB.1.4, D.QB.1.1]
@proof (a c - b d)^2 + (a d + b c)^2 = (a^2 + b^2)(c^2 + d^2) ==> op("circle")(z_1) and op("circle")(z_2) ==> op("circle")(z_1 z_2) | [D.QB.1.4, D.BT.3.3]
@proof op("pole")(x) + op("pole")(-x) = (1/4)(1 - x) + (1/4)(1 + x) = 1/2 ; op("refl")_("CPT")(z) approx op("refl")_("UD")(op("refl")_("LR")(z)) approx -z | [D.QB.1.4, D.BT.1.1]
@decl Qubiticks.QB1.T_QB_1_4_saturation
@decl Qubiticks.QB1.T_QB_1_4_pole
@decl Qubiticks.QB1.T_QB_1_4_circle
@decl Qubiticks.QB1.T_QB_1_4_cpt
-/

namespace Qubiticks

namespace QB1

open Qubiticks.QB0

/-! ## D.QB.1.1 — the edge field, the emergent metric and the calibration -/

/-- The four rungs: vacuum, neutrino, lepton and quark. -/
abbrev Rung := Fin 4

/-- The three families of one rung. -/
abbrev Family := Fin 3

/-- The bare phase charge of a rung and family. -/
abbrev EpsTable := Rung → Family → RatV3

/-- The local excitations hosted on each edge. -/
abbrev EdgeConfig := Nat → List (Rung × Family)

/-- The finite sum of shares over a list. -/
def qSum : List RatV3 → RatV3
  | [] => qZero
  | x :: xs => qAdd x (qSum xs)

/-- The local information density of an edge: the sum of the charges it hosts. -/
def edgeEps (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat) : RatV3 :=
  qSum ((cfg e).map (fun p => tbl p.1 p.2))

/-- The conformal factor of the metric: one minus four times the phase charge. -/
def omegaSq (eps_q : RatV3) : RatV3 := qSub qOne (qMul qFour eps_q)

/-- The radiative projection-band width across a share interval: the spread of the
conformal factor induced by translation-rotation incommensurability. -/
def projBandWidth (eps0 delta : RatV3) : RatV3 :=
  qSub (omegaSq eps0) (omegaSq (qAdd eps0 delta))

/-- The local action field squared of an edge, driven by the local density.  This is
a field and not the action constant of Planck, which is named separately below. -/
def hSqField (h0Sq : RatV3) (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat) : RatV3 :=
  qMul (omegaSq (edgeEps tbl cfg e)) h0Sq

/-- The local Poisson tick rate squared: the same conformal dilation applied to the
bare rate, which is the discrete reading of the gravitational time dilation. -/
def poissonRateSq (lam0Sq : RatV3) (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat) : RatV3 :=
  qMul (omegaSq (edgeEps tbl cfg e)) lam0Sq

/-- The diagonal of the signature: minus one on the time direction, plus one else. -/
def etaDiag (mu : Fin 4) : RatV3 := etaOf 0 mu

/-- The diagonal of the emergent metric. -/
def metricDiag (eps_q : RatV3) (mu : Fin 4) : RatV3 := qMul (omegaSq eps_q) (etaDiag mu)

/-- The interval of the flat signature on a share displacement. -/
def etaInterval (dx : Fin 4 → RatV3) : RatV3 :=
  qSum ((List.finRange 4).map (fun mu => qMul (etaDiag mu) (qMul (dx mu) (dx mu))))

/-- The interval of the emergent metric. -/
def metricInterval (eps_q : RatV3) (dx : Fin 4 → RatV3) : RatV3 :=
  qSum ((List.finRange 4).map (fun mu => qMul (metricDiag eps_q mu) (qMul (dx mu) (dx mu))))

/-- The action constant of the calibration: twice the natural logarithm of three. -/
def hActionCut : Cut := cAdd ln3Cut ln3Cut

/-- Twice the circle constant. -/
def twoPiCut : Cut := cAdd piCut piCut

/-- Four times the circle constant. -/
def fourPiCut : Cut := cAdd twoPiCut twoPiCut

/-- The minimum-uncertainty relation: the action constant over four pi is the
uncertainty share u. -/
def minUncRel (u : Cut) : Prop := cEq (cMul fourPiCut u) hActionCut

/-- One sixth, one fifth, seventeen and eighteen hundredths, and the two action
brackets, all as exact shares. -/
def qSixth : RatV3 := ⟨1, 6, by decide⟩

/-- One fifth. -/
def qFifth : RatV3 := ⟨1, 5, by decide⟩

/-- Seventeen hundredths. -/
def q17c : RatV3 := ⟨17, 100, by decide⟩

/-- Eighteen hundredths. -/
def q18c : RatV3 := ⟨18, 100, by decide⟩

/-- Two and eighteen hundredths. -/
def q218c : RatV3 := ⟨218, 100, by decide⟩

/-- Two and twenty hundredths. -/
def q220c : RatV3 := ⟨220, 100, by decide⟩

/-- One edge more: the same configuration with one excitation appended. -/
def appendExc (cfg : EdgeConfig) (e : Nat) (p : Rung × Family) : EdgeConfig :=
  fun e' => if e' = e then p :: cfg e' else cfg e'

/-- The sum of n copies of one bare charge. -/
def tickEps (c : RatV3) (n : Nat) : RatV3 := qSum (List.replicate n c)

/-! ## D.QB.1.2 — chains, holonomy and the plaquette -/

/-- A discrete path of link matrices. -/
abbrev Chain4 := List Mat4

/-- The path-ordered holonomy of a chain, starting at the identity. -/
def holonomy4 : Chain4 → Mat4
  | [] => I4
  | U :: rest => mMul U (holonomy4 rest)

/-- The Wilson loop: the trace of the holonomy. -/
def wilsonLoop4 (g : Chain4) : GaussianRat := tr4 (holonomy4 g)

/-- One gauge step: the conjugated link. -/
def gaugeStep (Vu Vv U : Mat4) : Mat4 := mMul (mMul Vu U) (dagger Vv)

/-- The plaquette of four links: the curvature around one square. -/
def plaquette (U1 U2 U3 U4 : Mat4) : Mat4 :=
  mMul (mMul U1 U2) (mMul (dagger U3) (dagger U4))

/-- A matrix is unitary when both products with its conjugate transpose are the
identity. -/
def IsUnitary4 (U : Mat4) : Prop :=
  mEq (mMul (dagger U) U) I4 ∧ mEq (mMul U (dagger U)) I4

/-! ## D.QB.1.3 — the interface ladder and the register closure -/

/-- The antisymmetric block of the carrier. -/
def dimAntisym : Nat := 6

/-- The pair block of the carrier, the capacity of the pair channel. -/
def dimPair : Nat := C_q

/-- The carrier with the vacuum node appended. -/
def dimVacExt : Nat := 17

/-- The carrier with the colour octet appended. -/
def dimColorExt : Nat := 25

/-- The carrier dimension of the stratum. -/
def dimCarrier : Nat := 26

/-- The six Majorana directions. -/
def nMajorana : Nat := 6

/-- The twelve lepton registrations. -/
def nLepton : Nat := 12

/-- The twenty-four quark registrations. -/
def nQuark : Nat := 24

/-- The single D-minus registration. -/
def nDminus : Nat := 1

/-- The single vacuum registration. -/
def nVac : Nat := 1

/-- The matter register. -/
def nRegister : Nat := 44

/-- The internal energy rank. -/
def E_int : Nat := 6

/-- The atomic shell-closure reference.  The base 82 and the total 126 are no longer
external calibrated inputs: they are the exact Stratum-1 4D magic-tower values
82 = (5 dot.c 6 dot.c 7)/3 + 2 dot.c 6 = magicSO 4 and
126 = (6 dot.c 7 dot.c 8)/3 + 2 dot.c 7 = magicSO 5, proved universally in
T.QB.7.3 within Stratum 1, with 126 - 82 = 44 = nRegister.  The typed reference
keeps the counts named (the future D.AT.1.1 anchor) without importing any
un-derived atomic number into the QB.1 ladder. -/
structure AtomicShellReference where
  base : Nat
  total : Nat
  base_value : base = 82
  total_value : total = 126

/-- The canonical Stratum-5 shell-closure reference. -/
def stratum5ShellRef : AtomicShellReference :=
  ⟨82, 126, rfl, rfl⟩

/-- The base of the closure count, read from the Stratum-5 reference. -/
def nClosureBase : Nat := stratum5ShellRef.base

/-- The closure count, read from the Stratum-5 reference. -/
def nClosureTotal : Nat := stratum5ShellRef.total

/-- The crystal count. -/
def nCrystal : Nat := 144

/-- The dimension of the interface of a given rank: the ladder climbs from the
vacuum extension to the carrier and closes on the carrier. -/
def interfaceDim (i : Fin 9) : Nat := 18 + i.val

/-! ## D.QB.1.4 — saturation, the circle, the pole charge and the reflections -/

/-- The dimension of the n-th rung. -/
def rungDim (n : Nat) : Nat := 2 ^ n

/-- The node information of the n-th level. -/
def levelInfo (n : Nat) : Nat := (n + 1) * (2 ^ n)

/-- The cumulative node information. -/
def cumInfo : Nat → Nat
  | 0 => 0
  | n + 1 => cumInfo n + levelInfo (n + 1)

/-- The information carried per channel at the n-th level. -/
def chanInfo (n : Nat) : Nat := cumInfo n / n

/-- A Gaussian share lies on the unit circle when the sum of the squares of its two
shares is one. -/
def OnUnitCircle (z : GaussianRat) : Prop :=
  qEq (qAdd (qMul z.1 z.1) (qMul z.2 z.2)) qOne

/-- A point of the Bloch sphere, read as three real shares. -/
abbrev BlochVec := RatV3 × RatV3 × RatV3

/-- A real triple lies on the Bloch sphere when its squared length is one. -/
def OnBlochSphere (v : BlochVec) : Prop :=
  qEq (qAdd (qMul v.1 v.1) (qAdd (qMul v.2.1 v.2.1) (qMul v.2.2 v.2.2))) qOne

/-- The signed real-pole phase charge of a sign share. -/
def poleEps (x : RatV3) : RatV3 := qMul qQuarter (qSub qOne x)

/-- A matter quadrant: the real share is positive. -/
def IsMatter (z : GaussianRat) : Prop := qLt qZero z.1

/-- An antimatter quadrant: the real share is negative. -/
def IsAntimatter (z : GaussianRat) : Prop := qLt z.1 qZero

/-- The virtual pole: the real share vanishes. -/
def IsVirtualPole (z : GaussianRat) : Prop := qEq z.1 qZero

/-- The left-handed quadrant: the imaginary share is positive, the creation pole. -/
def IsLeftHanded (z : GaussianRat) : Prop := qLt qZero z.2

/-- The right-handed quadrant: the imaginary share is negative, the dissolution
pole. -/
def IsRightHanded (z : GaussianRat) : Prop := qLt z.2 qZero

/-- The real pole: the imaginary share vanishes. -/
def IsRealPole (z : GaussianRat) : Prop := qEq z.2 qZero

/-- The left-right reflection. -/
def reflLR (z : GaussianRat) : GaussianRat := (qNeg z.1, z.2)

/-- The up-down reflection. -/
def reflUD (z : GaussianRat) : GaussianRat := (z.1, qNeg z.2)

/-- The charge-parity-time reflection. -/
def reflCPT (z : GaussianRat) : GaussianRat := (qNeg z.1, qNeg z.2)

/-! ## T.QB.1.1 — three regimes, dilation, signature and the calibration -/

/-- The conformal factor separates the three regimes: sub-critical below a quarter,
the virtual pole at a quarter, and the gain-loss region above it; the bare real pole
carries the unit factor. -/
def T_QB_1_1_regimes_stmt : Prop :=
  (∀ eps_q : RatV3,
      (qLt eps_q qQuarter ↔ qLt qZero (omegaSq eps_q)) ∧
      (qEq eps_q qQuarter ↔ qEq (omegaSq eps_q) qZero) ∧
      (qLt qQuarter eps_q ↔ qLt (omegaSq eps_q) qZero)) ∧
  qEq (omegaSq qZero) qOne

/-- The projection band is four times the share interval, so any nonvanishing
interval opens a strictly positive band. -/
def T_QB_1_1_projband_stmt : Prop :=
  (∀ eps0 delta : RatV3, qEq (projBandWidth eps0 delta) (qMul qFour delta)) ∧
  (∀ eps0 delta : RatV3, qLt qZero delta → qLt qZero (projBandWidth eps0 delta))

/-- An empty edge carries the bare fields; one more positive excitation raises the
density, contracts the conformal factor and dilates both the action field and the
Poisson tick; finitely many copies cross the quarter threshold. -/
def T_QB_1_1_density_stmt : Prop :=
  (∀ (h0Sq lam0Sq : RatV3) (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat),
      cfg e = [] →
      qEq (hSqField h0Sq tbl cfg e) h0Sq ∧ qEq (poissonRateSq lam0Sq tbl cfg e) lam0Sq) ∧
  (∀ (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat) (r : Rung) (f : Family),
      qLt qZero (tbl r f) →
      qLt (edgeEps tbl cfg e) (edgeEps tbl (appendExc cfg e (r, f)) e) ∧
      qLt (omegaSq (edgeEps tbl (appendExc cfg e (r, f)) e)) (omegaSq (edgeEps tbl cfg e))) ∧
  (∀ (h0Sq lam0Sq : RatV3) (tbl : EpsTable) (cfg : EdgeConfig) (e : Nat)
      (r : Rung) (f : Family),
      qLt qZero (tbl r f) → qLt qZero h0Sq → qLt qZero lam0Sq →
      qLt qZero (omegaSq (edgeEps tbl cfg e)) →
      qLt (hSqField h0Sq tbl (appendExc cfg e (r, f)) e) (hSqField h0Sq tbl cfg e) ∧
      qLt (poissonRateSq lam0Sq tbl (appendExc cfg e (r, f)) e)
        (poissonRateSq lam0Sq tbl cfg e)) ∧
  (∀ c : RatV3, qLt qZero c → ∃ n : Nat, qLt qQuarter (tickEps c n))

/-- Inside the sub-critical window the emergent metric carries the Lorentzian
signature, and every interval is the conformal factor times the flat interval. -/
def T_QB_1_1_signature_stmt : Prop :=
  (∀ eps_q : RatV3, qLe qZero eps_q → qLt eps_q qQuarter →
      qLt (metricDiag eps_q 0) qZero ∧
      (∀ i : Fin 3, qLt qZero (metricDiag eps_q (succ3 i)))) ∧
  (∀ (eps_q : RatV3) (dx : Fin 4 → RatV3),
      qEq (metricInterval eps_q dx) (qMul (omegaSq eps_q) (etaInterval dx)))

/-- The action constant is a located cut, bracketed strictly between two and
eighteen hundredths and two and twenty hundredths. -/
def T_QB_1_1_action_stmt : Prop :=
  IsReal hActionCut ∧ cLt (ofRat q218c) hActionCut ∧ cLt hActionCut (ofRat q220c)

/-- The calibration is equivalent to the plain equation of cuts: on a located
share, the minimum-uncertainty relation holds exactly when twice pi times the share
is the natural logarithm of three. -/
def T_QB_1_1_minunc_stmt : Prop :=
  ∀ u : Cut, IsReal u → (minUncRel u ↔ cEq (cMul twoPiCut u) ln3Cut)

/-- The two certified non-closure brackets: the ratio of the logarithm of three to
twice pi lies between a sixth and a fifth, and between seventeen and eighteen
hundredths. -/
def T_QB_1_1_bracket_stmt : Prop :=
  cLt (cMul (ofRat qSixth) twoPiCut) ln3Cut ∧
  cLt ln3Cut (cMul (ofRat qFifth) twoPiCut) ∧
  cLt (cMul (ofRat q17c) twoPiCut) ln3Cut ∧
  cLt ln3Cut (cMul (ofRat q18c) twoPiCut)

/-! ## T.QB.1.2 — holonomy, Wilson loops and curvature -/

/-- The holonomy of the empty chain is the identity, it is multiplicative under
concatenation, and the unitary links are closed under the identity, the conjugate
transpose, the product and the holonomy. -/
def T_QB_1_2_holonomy_stmt : Prop :=
  mEq (holonomy4 []) I4 ∧
  (∀ a b : Chain4, mEq (holonomy4 (a ++ b)) (mMul (holonomy4 a) (holonomy4 b))) ∧
  IsUnitary4 I4 ∧
  (∀ U : Mat4, IsUnitary4 U → IsUnitary4 (dagger U)) ∧
  (∀ U V : Mat4, IsUnitary4 U → IsUnitary4 V → IsUnitary4 (mMul U V)) ∧
  (∀ g : Chain4, (∀ U : Mat4, U ∈ g → IsUnitary4 U) → IsUnitary4 (holonomy4 g))

/-- A link followed by its own conjugate transpose closes the loop. -/
def T_QB_1_2_backtrack_stmt : Prop :=
  ∀ U : Mat4, IsUnitary4 U → mEq (holonomy4 [U, dagger U]) I4

/-- The Wilson loop of a gauge-transformed chain is the Wilson loop of the chain,
for one link and for a two-link loop. -/
def T_QB_1_2_gauge_stmt : Prop :=
  (∀ (V U : Mat4), IsUnitary4 V →
      gEq (wilsonLoop4 [gaugeStep V V U]) (wilsonLoop4 [U])) ∧
  (∀ (V0 V1 U1 U2 : Mat4), IsUnitary4 V0 → IsUnitary4 V1 →
      gEq (wilsonLoop4 [gaugeStep V0 V1 U1, gaugeStep V1 V0 U2])
        (wilsonLoop4 [U1, U2]))

/-- The cyclic unitary and a pair direction are both unitary, and their plaquette is
not the identity: the curvature of the stratum does not vanish. -/
def T_QB_1_2_plaquette_stmt : Prop :=
  IsUnitary4 (kronSq U_c) ∧ IsUnitary4 (P 0 1) ∧
  ¬ mEq (plaquette (kronSq U_c) (P 0 1) (kronSq U_c) (P 0 1)) I4

/-! ## T.QB.1.3 — the ladder and the register closure -/

/-- The carrier ladder: the pair block plus the antisymmetric block, then the
vacuum node, then the colour octet, then the closing node, which is the carrier of
the stratum. -/
def T_QB_1_3_ladder_stmt : Prop :=
  dimPair = 10 + dimAntisym ∧
  dimVacExt = dimPair + 1 ∧
  dimColorExt = dimVacExt + 8 ∧
  dimCarrier = dimColorExt + 1 ∧
  dimCarrier = 26

/-- The interface ladder is monotone in the interface rank and closes on the
carrier. -/
def T_QB_1_3_interface_stmt : Prop :=
  (∀ i j : Fin 9, i.val < j.val → interfaceDim i < interfaceDim j) ∧
  interfaceDim ⟨7, by decide⟩ = dimColorExt ∧
  interfaceDim ⟨8, by decide⟩ = dimCarrier

/-- The register closure: the five registration families fill the matter register,
the excess over the carrier is three internal ranks, the crystal count is eight
times that excess, and the base plus the register is the closure count. -/
def T_QB_1_3_register_stmt : Prop :=
  nMajorana + nLepton + nQuark + nDminus + nVac = nRegister ∧
  nRegister = 44 ∧
  nRegister - dimCarrier = 3 * E_int ∧
  nCrystal = 8 * (nRegister - dimCarrier) ∧
  nClosureBase + nRegister = nClosureTotal ∧
  nClosureTotal = 126

/-! ## T.QB.1.4 — saturation, the pole identity, the circle and the reflections -/

/-- The cumulative node information saturates the rung dimension: it is the level
count times the rung dimension, the third level carries one capacity per channel,
and every rung from the fourth on exceeds the pair capacity. -/
def T_QB_1_4_saturation_stmt : Prop :=
  (∀ n : Nat, cumInfo n = n * D_tau n) ∧
  chanInfo 3 = C_q ∧
  (∀ n : Nat, 4 ≤ n → C_q < D_tau n) ∧
  (∀ n : Nat, D_tau n = 2 * rungDim n) ∧
  rungDim 0 = 1 ∧ rungDim 1 = 2 ∧ rungDim 2 = 4 ∧ rungDim 3 = 8

/-- The signed real-pole charge inverts the conformal factor, and it sorts the three
quadrants against the quarter threshold. -/
def T_QB_1_4_pole_stmt : Prop :=
  (∀ x : RatV3, qEq (omegaSq (poleEps x)) x) ∧
  (∀ z : GaussianRat, IsMatter z ↔ qLt (poleEps z.1) qQuarter) ∧
  (∀ z : GaussianRat, IsVirtualPole z ↔ qEq (poleEps z.1) qQuarter) ∧
  (∀ z : GaussianRat, IsAntimatter z ↔ qLt qQuarter (poleEps z.1)) ∧
  (∀ z : GaussianRat, OnUnitCircle z → IsRealPole z →
      qEq (poleEps z.1) qZero ∨ qEq (poleEps z.1) qHalf) ∧
  (∀ v : BlochVec, OnBlochSphere v →
      (qEq (qMul v.1 v.1) qOne ↔ qEq v.2.1 qZero ∧ qEq v.2.2 qZero))

/-- The unit circle is closed under the product of Gaussian shares, and one share of
it squares from the left-handed matter quadrant into the left-handed antimatter
quadrant: the creation pole crossed once. -/
def T_QB_1_4_circle_stmt : Prop :=
  (∀ z1 z2 : GaussianRat, OnUnitCircle z1 → OnUnitCircle z2 →
      OnUnitCircle (gMul z1 z2)) ∧
  (∃ z : GaussianRat, OnUnitCircle z ∧ IsMatter z ∧ IsLeftHanded z ∧
      IsAntimatter (gMul z z) ∧ IsLeftHanded (gMul z z))

/-- The three reflections preserve the circle, square to the identity, commute, and
the left-right and charge-parity-time reflections carry the pole charge to its
complement to one half; both antimatter quadrants map into left-handed matter. -/
def T_QB_1_4_cpt_stmt : Prop :=
  (∀ z : GaussianRat, OnUnitCircle z → OnUnitCircle (reflLR z)) ∧
  (∀ z : GaussianRat, OnUnitCircle z → OnUnitCircle (reflUD z)) ∧
  (∀ z : GaussianRat, OnUnitCircle z → OnUnitCircle (reflCPT z)) ∧
  (∀ z : GaussianRat, gEq (reflLR (reflLR z)) z) ∧
  (∀ z : GaussianRat, gEq (reflUD (reflUD z)) z) ∧
  (∀ z : GaussianRat, gEq (reflCPT (reflCPT z)) z) ∧
  (∀ z : GaussianRat,
      gEq (reflLR (reflUD z)) (reflUD (reflLR z)) ∧
      gEq (reflLR (reflCPT z)) (reflCPT (reflLR z))) ∧
  (∀ z : GaussianRat,
      qEq (qAdd (poleEps z.1) (poleEps (reflLR z).1)) qHalf ∧
      qEq (qAdd (poleEps z.1) (poleEps (reflCPT z).1)) qHalf) ∧
  (∀ z : GaussianRat, gEq (reflCPT z) (reflUD (reflLR z)) ∧ gEq (reflCPT z) (gNeg z)) ∧
  (∀ z : GaussianRat, IsAntimatter z → IsLeftHanded z →
      IsMatter (reflLR z) ∧ IsLeftHanded (reflLR z)) ∧
  (∀ z : GaussianRat, IsAntimatter z → IsRightHanded z →
      IsMatter (reflCPT z) ∧ IsLeftHanded (reflCPT z)) ∧
  (∀ z : GaussianRat,
      (IsLeftHanded z → IsRightHanded (reflUD z)) ∧
      (IsRightHanded z → IsLeftHanded (reflUD z)))

-- The predicates are transparent for elaboration, so a finite check of the tier can
-- read a share equality as an integer identity.  The attributes are stated after the
-- definitions so that no annotation line starts with the ledger sigil.
attribute [reducible] OnUnitCircle OnBlochSphere IsMatter IsAntimatter IsVirtualPole
  IsLeftHanded IsRightHanded IsRealPole IsUnitary4 minUncRel

end QB1

end Qubiticks