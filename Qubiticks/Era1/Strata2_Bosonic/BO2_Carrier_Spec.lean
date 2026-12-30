import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.2 — SPEC (definitions and statements only).

The bosonic capstone: the nine-interface twenty-six-dimensional carrier and its
rung activation, the nineteen-plus-seven signed split, the unitary conjugation
and the additive obstruction of an involution, the routed two-by-two blocks with
their discriminant, the Pi24 split, the exhaustion of propagation to the photon
and the sealed rung tower with the Ihara zeta pole coincidence.  Every definition
is constructive over the exact shares; no square root and no measurement enters.

The tier is PROMOTED.  Every definition and every statement below is proved in
BO2_Carrier_Proofs.lean, and the eight Blueprint cards D.BO.2.1 through T.BO.2.4
carry the block lines, the card fields and the declaration lists.  Eleven
theorems, eleven proofs, and the kernel footprint of every one of them is propext
and Quot.sound at most: no choice principle is used anywhere in the tier.

@block D.BO.2.1 | The Nine-Interface Carrier, Rung Activation and the Coset Split | Definition | Math
@stmt (1) op("Iface") := { op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("EM"), op("S"), op("Dm") } ; op("all") := [op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("EM"), op("S"), op("Dm")] ; (2) op("rank")(op("Jp")) := 3 ; op("rank")(op("Jm")) := 3 ; op("rank")(op("G")) := 5 ; op("rank")(op("W")) := 3 ; op("rank")(op("H")) := 1 ; op("rank")(op("Dp")) := 1 ; op("rank")(op("EM")) := 1 ; op("rank")(op("S")) := 8 ; op("rank")(op("Dm")) := 1 ; (3) op("in")(n, op("Jp")) := 1 ; op("in")(n, op("Jm")) := 1 ; op("in")(n, A) := [1 <= n] (A in { op("G"), op("W"), op("H"), op("Dp") }) ; op("in")(n, op("EM")) := [2 <= n] ; op("in")(n, op("S")) := [3 <= n] ; op("in")(n, op("Dm")) := [4 <= n] ; (4) op("sum")([]) := 0 ; op("sum")(x :: L) := x + op("sum")(L) ; op("dim")(n) := op("sum")([op("rank")(A) : A in op("all"), op("in")(n, A)]) ; (5) op("sign")(A) := 1 (A in { op("G"), op("H"), op("Dp"), op("Jp"), op("EM"), op("S") }) ; op("sign")(A) := -1 (A in { op("W"), op("Jm"), op("Dm") }) ; op("reach")(A) := op("sign")(op("EM")) - op("sign")(A) ; op("reachable")(A) := [op("reach")(A) != 0] ; (6) op("dim")(+) := op("sum")([op("rank")(A) : op("sign")(A) = 1]) ; op("dim")(-) := op("sum")([op("rank")(A) : op("sign")(A) = -1]) ; op("half")(op("coset")) := op("dim")(+) op("dim")(-) ; op("real")(op("coset")) := 2 op("half")(op("coset")) ; (7) op("trace")(Theta) := 11 + Theta
@type op("Iface") := { op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("EM"), op("S"), op("Dm") } ; op("rank") : op("Iface") -> NN ; op("in") : NN times op("Iface") -> bb(B) ; op("dim") : NN -> NN ; op("sign") : op("Iface") -> bb(Q) ; op("reach") : op("Iface") -> bb(Q) ; op("reachable") : op("Iface") -> bb(B) ; op("dim")(+), op("dim")(-), op("half")(op("coset")), op("real")(op("coset")) : NN ; op("trace") : bb(Q) -> bb(Q)
@semantics (1) op("Iface") := { op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("EM"), op("S"), op("Dm") } ; op("all") := [op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("EM"), op("S"), op("Dm")] ; (2) op("rank")(op("Jp")) := 3 ; op("rank")(op("Jm")) := 3 ; op("rank")(op("G")) := 5 ; op("rank")(op("W")) := 3 ; op("rank")(op("H")) := 1 ; op("rank")(op("Dp")) := 1 ; op("rank")(op("EM")) := 1 ; op("rank")(op("S")) := 8 ; op("rank")(op("Dm")) := 1 ; (3) op("in")(n, op("Jp")) := 1 ; op("in")(n, op("Jm")) := 1 ; op("in")(n, A) := [1 <= n] (A in { op("G"), op("W"), op("H"), op("Dp") }) ; op("in")(n, op("EM")) := [2 <= n] ; op("in")(n, op("S")) := [3 <= n] ; op("in")(n, op("Dm")) := [4 <= n] ; (4) op("sum")([]) := 0 ; op("sum")(x :: L) := x + op("sum")(L) ; op("dim")(n) := op("sum")([op("rank")(A) : A in op("all"), op("in")(n, A)]) ; (5) op("sign")(A) := 1 (A in { op("G"), op("H"), op("Dp"), op("Jp"), op("EM"), op("S") }) ; op("sign")(A) := -1 (A in { op("W"), op("Jm"), op("Dm") }) ; op("reach")(A) := op("sign")(op("EM")) - op("sign")(A) ; op("reachable")(A) := [op("reach")(A) != 0] ; (6) op("dim")(+) := op("sum")([op("rank")(A) : op("sign")(A) = 1]) ; op("dim")(-) := op("sum")([op("rank")(A) : op("sign")(A) = -1]) ; op("half")(op("coset")) := op("dim")(+) op("dim")(-) ; op("real")(op("coset")) := 2 op("half")(op("coset")) ; (7) op("trace")(Theta) := 11 + Theta
@basis D.BO.1.3, D.QB.1.1, D.BO.0.1, D.BT.1.2
@math The carrier is the disjoint union of nine interfaces with exact ranks three, three, five, three, one, one, one, eight and one, whose sum is the twenty-six-dimensional carrier. A rung switches an interface on by an exact threshold: the two junction interfaces are always on, the four intermediate ones from the first rung, the electromagnetic one from the second, the colour one from the third and the dark one from the fourth. The carrier dimension of a rung is the sum of the ranks that are on, so the tower climbs six, sixteen, seventeen, twenty-five and then stays at twenty-six. The signed charge separates the interfaces into a positive part and a negative part of dimensions nineteen and seven; the coset of the two parts has half dimension one hundred thirty-three and real dimension two hundred sixty-six. Reachability from the electromagnetic interface is the vanishing of the signed difference, and the carrier trace is eleven plus the ambient pole.
@phys Stratum two is one carrier seen through nine interfaces, and a rung is the threshold at which an interface joins the carrier. The nineteen-plus-seven split counts the plus modes against the minus modes, which is the two hundred sixty-six-mode coset the unitary conjugation acts on. The trace of the carrier is the eleven non-dark directions plus the ambient pole.
@decl Qubiticks.BO2.Interface9
@decl Qubiticks.BO2.allInterfaces
@decl Qubiticks.BO2.spatialDim
@decl Qubiticks.BO2.dimSpatialSym
@decl Qubiticks.BO2.dimQuadrupole
@decl Qubiticks.BO2.dimSigma
@decl Qubiticks.BO2.dimTimeScalar
@decl Qubiticks.BO2.su3Rank
@decl Qubiticks.BO2.dimCenterU2
@decl Qubiticks.BO2.dimOverflow
@decl Qubiticks.BO2.ifaceLayer
@decl Qubiticks.BO2.ifaceRank
@decl Qubiticks.BO2.inRung
@decl Qubiticks.BO2.natSum
@decl Qubiticks.BO2.rungCarrierDim
@decl Qubiticks.BO2.ifaceSign
@decl Qubiticks.BO2.emReachDiff
@decl Qubiticks.BO2.isReachableEM
@decl Qubiticks.BO2.dimPlus
@decl Qubiticks.BO2.dimMinus
@decl Qubiticks.BO2.cosetHalfDim
@decl Qubiticks.BO2.cosetRealDim
@decl Qubiticks.BO2.carrierTrace

@block D.BO.2.2 | Unitary Conjugation, the Additive Obstruction and the Routed Blocks | Definition | Math
@stmt (1) op("inv")(F) <=> F F = 1 ; op("anti")(K) <=> K^dagger = -K ; op("uni")(U) <=> U^dagger U = 1 and U U^dagger = 1 ; (2) op("conj")(U, F) := U F U^dagger ; op("vertex")(theta, K, F) := theta [K, F] ; (3) op("routed")(a, b, c)_(0 0) := a ; op("routed")(a, b, c)_(1 1) := b ; op("routed")(a, b, c)_(i j) := c (i != j) ; (4) op("det")(M) := M_(0 0) M_(1 1) - M_(0 1) M_(1 0) ; (5) op("char")(a, b, c, lam) := (a - lam)(b - lam) - c c ; (6) op("disc")(a, b, c) := (a - b)^2 + 4 c^2 ; (7) op("dim")(Pi_24) := 26 - op("rank")(op("Dp")) - op("rank")(op("Dm"))
@type op("inv"), op("anti"), op("uni") : op("Mat")_4(bb(Q)[i]) -> bb(P) ; op("conj") : op("Mat")_4(bb(Q)[i]) times op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i]) ; op("vertex") : bb(Q) times op("Mat")_4(bb(Q)[i]) times op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i]) ; op("routed") : bb(Q) times bb(Q) times bb(Q) -> op("Mat")_2(bb(Q)[i]) ; op("det") : op("Mat")_2(bb(Q)[i]) -> bb(Q)[i] ; op("char"), op("disc") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("dim")(Pi_24) : NN
@semantics (1) op("inv")(F) <=> F F = 1 ; op("anti")(K) <=> K^dagger = -K ; op("uni")(U) <=> U^dagger U = 1 and U U^dagger = 1 ; (2) op("conj")(U, F) := U F U^dagger ; op("vertex")(theta, K, F) := theta [K, F] ; (3) op("routed")(a, b, c)_(0 0) := a ; op("routed")(a, b, c)_(1 1) := b ; op("routed")(a, b, c)_(i j) := c (i != j) ; (4) op("det")(M) := M_(0 0) M_(1 1) - M_(0 1) M_(1 0) ; (5) op("char")(a, b, c, lam) := (a - lam)(b - lam) - c c ; (6) op("disc")(a, b, c) := (a - b)^2 + 4 c^2 ; (7) op("dim")(Pi_24) := 26 - op("rank")(op("Dp")) - op("rank")(op("Dm"))
@basis D.BO.2.1, D.BT.3.3, D.QB.0.4, D.BT.1.1
@math The full field is the unitary conjugate of the involution, the vertex is the coupling times the commutator of an anti-Hermitian direction with the involution, and the routed block is the two-by-two matrix with the two rational diagonal entries and the rational off-diagonal entry. The determinant of the routed block is the product of the diagonal entries minus the square of the off-diagonal entry, its characteristic polynomial at the eigenvalue is the same product with the shift subtracted, and the discriminant is the squared diagonal difference plus four times the squared off-diagonal entry. The Pi24 block is the carrier dimension minus the two dark ranks.
@phys The gauge step acts on the full field by conjugation, and the vertex is a commutator, so both stay inside the algebra. The routed block is the two-level problem a single interface presents, and its discriminant separates the two real eigenvalues from the complex pair. Removing the two dark directions leaves the twenty-four-dimensional block.
@decl Qubiticks.BO2.IsInvolution
@decl Qubiticks.BO2.IsAntiHerm
@decl Qubiticks.BO2.IsUnitaryG
@decl Qubiticks.BO2.conjMat
@decl Qubiticks.BO2.linVertex
@decl Qubiticks.BO2.routed2
@decl Qubiticks.BO2.det2
@decl Qubiticks.BO2.routedCharPoly
@decl Qubiticks.BO2.routedDisc
@decl Qubiticks.BO2.dimPi24

@block D.BO.2.3 | Propagation Exhaustion | Definition | Math
@stmt (1) op("dyn")(A) := 1 (A in { op("EM"), op("S") }) ; op("dyn")(A) := 0 (else) ; (2) op("massless")(A) := 1 (A in { op("EM"), op("S") }) ; op("massless")(A) := 0 (else) ; (3) op("propInf")(A) := op("massless")(A) and [op("rank")(A) = 1] and op("dyn")(A) ; (4) op("pol")(A) := 2 (op("massless")(A)) ; op("pol")(A) := 3 (else) ; (5) op("transverse") := op("pol")(op("EM")) op("rank")(op("EM"))
@type op("dyn"), op("massless"), op("propInf") : op("Iface") -> bb(B) ; op("pol") : op("Iface") -> NN ; op("transverse") : NN
@semantics (1) op("dyn")(A) := 1 (A in { op("EM"), op("S") }) ; op("dyn")(A) := 0 (else) ; (2) op("massless")(A) := 1 (A in { op("EM"), op("S") }) ; op("massless")(A) := 0 (else) ; (3) op("propInf")(A) := op("massless")(A) and [op("rank")(A) = 1] and op("dyn")(A) ; (4) op("pol")(A) := 2 (op("massless")(A)) ; op("pol")(A) := 3 (else) ; (5) op("transverse") := op("pol")(op("EM")) op("rank")(op("EM"))
@basis D.BO.2.1, D.BO.0.4, D.BT.1.1
@math A dynamical interface is one of the electromagnetic and the colour interfaces; a massless sector is the same pair. Infinite-range propagation asks for a massless interface of rank one that is dynamical, so the electromagnetic interface is the unique candidate. The polarisation count of a massless sector is two and of a massive sector three, and the transverse state count of the electromagnetic interface is the polarisation count times its rank.
@phys Only the photon propagates to infinity: the colour interface is massless but confined, every other interface is massive, and the two polarisation states of a massless vector saturate the rank-one electromagnetic block.
@decl Qubiticks.BO2.isDynamical
@decl Qubiticks.BO2.photonMassSq
@decl Qubiticks.BO2.colourMassSq
@decl Qubiticks.BO2.sectorMassSq
@decl Qubiticks.BO2.isMasslessSector
@decl Qubiticks.BO2.propInf
@decl Qubiticks.BO2.sectorPol
@decl Qubiticks.BO2.emTransverseStates

@block D.BO.2.4 | The Sealed Rung Tower and the Ihara Zeta Pole | Definition | Math
@stmt (1) op("cum")(n) := 0 (n <= 3) ; op("cum")(n) := op("cum")(n - 1) + O(n) (4 <= n) ; (2) op("ihara")(d, u) := 1 - d u + (d - 1) u^2 ; op("pole")(d, u) <=> (d - 1) u = 1 ; (3) op("zetaReg")(v) := -(2 C_q) v ; op("zetaFin")(v) := -(2 C_q) ; op("Fstar") := -1
@type op("cum") : NN -> NN ; op("ihara") : NN times bb(Q) -> bb(Q) ; op("pole") : NN times bb(Q) -> bb(P) ; op("zetaReg") : bb(Q) -> bb(Q) ; op("zetaFin"), op("Fstar") : bb(Q)
@semantics (1) op("cum")(n) := 0 (n <= 3) ; op("cum")(n) := op("cum")(n - 1) + O(n) (4 <= n) ; (2) op("ihara")(d, u) := 1 - d u + (d - 1) u^2 ; op("pole")(d, u) <=> (d - 1) u = 1 ; (3) op("zetaReg")(v) := -(2 C_q) v ; op("zetaFin")(v) := -(2 C_q) ; op("Fstar") := -1
@basis D.BO.1.1, D.BT.1.2, D.BT.1.1
@math The cumulative overflow adds the rung overflows from the fourth rung on and vanishes below it. The top Ihara polynomial of a regular graph at a spectral parameter is the unit share minus the degree times the parameter plus the degree minus one times the parameter squared, and the pole condition is the vanishing of the second factor, which puts the parameter at the inverse of the degree minus one. The regular part of the zeta logarithm derivative is minus twice the capacity times the inverse of the dilated factor, its finite part is minus twice the capacity, and the sealed-sector operator sign is minus one.
@phys The sealed rung tower counts every overflow the carrier has accumulated, and at the third degree the Ihara pole sits exactly at one half, which is where the zeta function of the tower changes behaviour. The finite part of the derivative is minus thirty-two once the capacity sixteen is counted twice, and the sealed operator carries sign minus one.
@decl Qubiticks.BO2.cumOverflow
@decl Qubiticks.BO2.iharaTopPoly
@decl Qubiticks.BO2.iharaPoleCond
@decl Qubiticks.BO2.zetaRegPart
@decl Qubiticks.BO2.zetaFinitePart
@decl Qubiticks.BO2.fStarSign


@block T.BO.2.1 | The Carrier, Rung Activation and the Coset Reach | Theorem | Math
@stmt (1) op("len")(op("all")) = 9 ; op("sum")([op("rank")(A) : A in op("all")]) = 26 ; op("dim")(0) = 6 ; op("dim")(1) = C_q ; op("dim")(2) = 17 ; op("dim")(3) = 25 ; forall n : 4 <= n ==> op("dim")(n) = 26 ; (2) forall n : op("in")(n, op("EM")) = 1 <=> 2 <= n ; forall n : op("in")(n, op("S")) = 1 <=> 3 <= n ; forall n : op("in")(n, op("Dm")) = 1 <=> 4 <= n ; forall n : n <= 1 ==> op("in")(n, op("EM")) = 0 and op("in")(n, op("S")) = 0 and op("in")(n, op("Dm")) = 0 ; (3) op("dim")(+) = 19 ; op("dim")(-) = 7 ; op("dim")(+) + op("dim")(-) = 26 ; op("half")(op("coset")) = 133 ; op("real")(op("coset")) = 266 ; forall A : op("reachable")(A) = 1 <=> (A = op("W") or A = op("Jm") or A = op("Dm")) ; op("sum")([op("rank")(A) : op("reachable")(A) = 1]) = 7 ; op("trace")(1) = 2 op("E")_(op("int"))
@basis D.BO.2.1, D.BO.1.3, D.QB.1.1, D.BT.1.1
@math The nine interfaces sum to twenty-six and the five rung carrier dimensions are six, sixteen, seventeen, twenty-five and twenty-six. The activation thresholds are exact: the electromagnetic interface from the second rung, the colour interface from the third and the dark interface from the fourth, and none of the three below the second rung. The positive part has dimension nineteen, the negative part seven, their sum is the carrier, the coset half dimension is one hundred thirty-three and its real dimension two hundred sixty-six. The reachable interfaces are exactly the three negative ones, they sum to seven, and the carrier trace at the unit ambient pole is twice the interaction count.
@phys The carrier is saturated at the fourth rung and no further rung adds a dimension. The nineteen-plus-seven split exhausts the twenty-six directions, and the reachable set is the massless complement the photon can rotate into. The trace of the carrier at unit ambient pole is twelve.
@proof op("rank")(op("Jp")) + op("rank")(op("Jm")) + op("rank")(op("G")) + op("rank")(op("W")) + op("rank")(op("H")) + op("rank")(op("Dp")) + op("rank")(op("EM")) + op("rank")(op("S")) + op("rank")(op("Dm")) = 3 + 3 + 5 + 3 + 1 + 1 + 1 + 8 + 1 = 26 | [D.BO.2.1]
@proof op("dim")(4) = op("sum")([op("rank")(A) : op("in")(4, A)]) and (forall k : 1 <= k and k <= 4 ==> op("in")(4, A) = 1) ==> op("dim")(4) = 26 ; 4 <= n ==> op("in")(n, A) = 1 ==> op("dim")(n) = 26 | [D.BO.2.1, D.BT.1.1]
@proof op("in")(n, op("EM")) = [2 <= n] ; op("in")(n, op("S")) = [3 <= n] ; op("in")(n, op("Dm")) = [4 <= n] ; n <= 1 ==> [2 <= n] = 0 and [3 <= n] = 0 and [4 <= n] = 0 | [D.BO.2.1, D.BT.1.1]
@proof op("sign")(A) = 1 (A in { op("G"), op("H"), op("Dp"), op("Jp"), op("EM"), op("S") }) ; op("dim")(+) = 5 + 1 + 1 + 3 + 1 + 8 = 19 ; op("sign")(A) = -1 (A in { op("W"), op("Jm"), op("Dm") }) ; op("dim")(-) = 3 + 3 + 1 = 7 ; 19 + 7 = 26 ; 19 op("dot") 7 = 133 ; 2 op("dot") 133 = 266 | [D.BO.2.1, D.BT.1.1]
@proof op("reach")(A) = op("sign")(op("EM")) - op("sign")(A) = 1 - op("sign")(A) ; op("reach")(A) != 0 <=> op("sign")(A) = -1 <=> A in { op("W"), op("Jm"), op("Dm") } ; op("trace")(1) = 11 + 1 = 12 = 2 op("E")_(op("int")) | [D.BO.2.1, D.QB.1.1]
@decl Qubiticks.BO2.T_BO_2_1_carrier_ranks
@decl Qubiticks.BO2.T_BO_2_1_rung_activation
@decl Qubiticks.BO2.T_BO_2_1_coset_reach
@decl Qubiticks.BO2.T_BO_2_1_rung_derivation
@decl Qubiticks.BO2.T_BO_2_1_signs_from_twist

@block T.BO.2.2 | Unitary Conjugation, the Additive Obstruction and the Routed Blocks | Theorem | Math
@stmt (1) forall U, F : op("uni")(U) and op("Herm")(F) ==> op("Herm")(op("conj")(U, F)) ; forall U, F : op("uni")(U) and op("inv")(F) ==> op("inv")(op("conj")(U, F)) ; forall U, F : op("uni")(U) ==> op("Tr")(op("conj")(U, F)) = op("Tr")(F) ; forall theta, K, F : op("anti")(K) and op("Herm")(F) ==> op("Herm")(op("vertex")(theta, K, F)) ; (2) forall F, W : op("inv")(F) and op("Herm")(W) and F W + W F = 0 ==> ((F + W)(F + W) = 1 <=> W = 0) ; (3) forall a, b, c, lam : op("Tr")(op("routed")(a, b, c)) = a + b and op("det")(op("routed")(a, b, c)) = a b - c c and op("char")(a, b, c, lam) = lam^2 - (a + b) lam + (a b - c c) and op("disc")(a, b, c) = (a + b)^2 - 4 (a b - c c) ; op("disc")(1, -1, 1) = 8 ; op("disc")(1, 1, 1/2) = 1 ; op("char")(1, 1, 1/2, 3/2) = 0 ; op("char")(1, 1, 1/2, 1/2) = 0 ; op("disc")(1, -1, 3/10) = 109/25 ; op("disc")(1, -1, 1/10) = 101/25 ; (4) op("dim")(Pi_24) = 24 ; op("dim")(Pi_24) = 6 op("dot") 4 ; 26 op("mod") 4 = 2 ; op("dim")(Pi_24) op("mod") 4 = 0
@basis D.BO.2.2, D.BO.2.1, D.QB.0.4, D.QB.2.1, D.BT.3.3, D.BT.1.1
@math Conjugation by a unitary matrix preserves hermiticity, preserves the involution, leaves the trace unchanged and keeps the commutator vertex with an anti-Hermitian direction Hermitian. A nonzero Hermitian perturbation that anticommutes with an involution strictly breaks the square identity: the square of the sum is the identity plus the square of the perturbation, so the identity survives exactly when the perturbation vanishes. The routed block has trace the sum of the two diagonal entries, determinant the product minus the squared off-diagonal entry, characteristic polynomial the shifted quadratic and discriminant the squared diagonal sum minus four times the determinant, and the six recorded discriminants and characteristic values are exact. The Pi24 block is twenty-four and the carrier is two modulo four.
@phys The gauge step and the vertex are symmetries of the algebra, while an additive perturbation is not: anticommuting with the involution forces every nonzero correction to destroy the involution. The routed block is a two-level problem whose discriminant says whether the two eigenvalues are real, and the six exact values cover the degenerate, the split and the complex cases. The dark directions are what has to come out of the carrier for the Clifford block to be a multiple of four.
@proof op("dagger")(U F U^dagger) = U F^dagger U^dagger = U F U^dagger ; op("uni")(U) and op("Herm")(F) ==> op("Herm")(op("conj")(U, F)) | [D.BO.2.2, D.BT.3.3]
@proof (U F U^dagger)(U F U^dagger) = U F (U^dagger U) F U^dagger = U F F U^dagger = U U^dagger = 1 ; op("Tr")(U F U^dagger) = op("Tr")(F U^dagger U) = op("Tr")(F) | [D.BO.2.2, D.QB.0.4]
@proof op("vertex")(theta, K, F)^dagger = theta (F^dagger K^dagger - K^dagger F^dagger) = theta (K F - F K) = op("vertex")(theta, K, F) | [D.BO.2.2, D.BT.1.1]
@proof (F + W)(F + W) = F F + (F W + W F) + W W = 1 + W W ; op("Herm")(W) and W W = 0 <=> W = 0 ; op("hs")(W) = 0 <=> W = 0 | [D.BO.2.2, D.QB.2.1]
@proof op("Tr")(op("routed")(a, b, c)) = a + b ; op("det")(op("routed")(a, b, c)) = a b - c c ; op("char")(a, b, c, lam) = lam^2 - (a + b) lam + (a b - c c) ; op("disc")(a, b, c) = (a + b)^2 - 4 (a b - c c) | [D.BO.2.2, D.BT.1.1]
@proof 26 - 1 - 1 = 24 ; 24 = 6 op("dot") 4 ; 26 = 4 op("dot") 6 + 2 ; 24 = 4 op("dot") 6 + 0 | [D.BO.2.1, D.BO.2.2]
@decl Qubiticks.BO2.T_BO_2_2_unitary_conj
@decl Qubiticks.BO2.T_BO_2_2_additive_obstruction
@decl Qubiticks.BO2.T_BO_2_2_routed_blocks
@decl Qubiticks.BO2.T_BO_2_2_pi24_split

@block T.BO.2.3 | Propagation Exhaustion | Theorem | Math
@stmt forall A : op("propInf")(A) = 1 <=> A = op("EM") ; forall A : op("dyn")(A) = 1 <=> (A = op("EM") or A = op("S")) ; op("pol")(op("EM")) = 2 ; op("pol")(op("S")) = 2 ; op("pol")(op("W")) = 3 ; op("pol")(op("H")) = 3 ; op("transverse") = 2
@basis D.BO.2.3, D.BO.2.1, D.BO.0.4, D.BT.1.1
@math The photon is the unique interface with infinite-range propagation, the dynamical pair is the electromagnetic and the colour interface, the polarisation counts of the massless sectors are two and of the massive sectors three, and the transverse state count of the electromagnetic interface is two. The exhaustion is exact over all nine interfaces.
@phys Only the photon reaches infinity. The colour interface is massless but confined to rank eight, so it fails the rank-one condition, and every other interface is massive.
@proof op("propInf")(A) = op("massless")(A) and [op("rank")(A) = 1] and op("dyn")(A) ; op("massless")(A) = 1 (A in { op("EM"), op("S") }) ; op("rank")(op("EM")) = 1 ; op("rank")(op("S")) = 8 != 1 | [D.BO.2.3, D.BO.2.1]
@proof op("propInf")(A) = 1 (A = op("EM")) ; op("propInf")(A) = 0 (A in { op("Jp"), op("Jm"), op("G"), op("W"), op("H"), op("Dp"), op("S"), op("Dm") }) | [D.BO.2.3]
@proof op("dyn")(A) = 1 <=> A in { op("EM"), op("S") } ; op("pol")(A) = 2 (op("massless")(A)) ; op("pol")(A) = 3 (else) ; op("transverse") = op("pol")(op("EM")) op("rank")(op("EM")) = 2 op("dot") 1 = 2 | [D.BO.2.3, D.BO.0.4]
@decl Qubiticks.BO2.T_BO_2_3_propagation_exhaustion
@decl Qubiticks.BO2.T_BO_2_3_massless_from_gram

@block T.BO.2.4 | The Sealed Rung Tower and the Ihara Zeta Pole Coincidence | Theorem | Math
@stmt (1) forall n : 3 <= n ==> op("cum")(n) + 16 n = 4 2^n + 16 ; op("cum")(4) = C_q ; forall n : 4 < n ==> C_q < op("cum")(n) ; (2) forall d, u : 1 <= d ==> op("ihara")(d, u) = (1 - u)(1 - (d - 1) u) ; forall d : 2 <= d ==> (op("pole")(d, 1/2) <=> d = 3) ; forall u : op("pole")(3, u) ==> op("ihara")(3, u) = 0 ; (3) forall eps, v : (1 + 2 eps) v = 1 ==> op("zetaReg")(v) - op("zetaFin")(1) = (4 C_q) eps v ; op("zetaReg")(1) = op("zetaFin")(1) ; op("zetaFin")(1) = -32 ; op("Fstar")^2 = 1 ; op("Fstar") (2 C_q) = op("zetaFin")(1)
@basis D.BO.2.4, D.BO.1.1, D.BT.1.2, D.BT.1.1
@math The cumulative overflow obeys the closed form from the third rung on, is the capacity at the fourth rung and strictly exceeds the capacity afterwards. The top Ihara polynomial factors into the unit share minus the parameter times the unit share minus the degree minus one times the parameter, the pole at one half is the order-three pole and at that pole the polynomial vanishes. The regular part of the zeta logarithm minus its finite part is four times the capacity times the dilation times the inverse factor, the regular part at the unit share is the finite part, the finite part is minus thirty-two, the sealed operator sign squares to one and carries the finite part when multiplied by twice the capacity.
@phys The sealed tower accumulates sixteen at the fourth rung, sixty-four at the fifth and one hundred seventy-six at the sixth, and never falls back. The half pole is only the third-degree pole, which is why the tower's zeta function changes behaviour exactly there, and the sealed operator contributes sign minus one to the finite part minus thirty-two.
@proof op("cum")(n + 1) = op("cum")(n) + O(n + 1) ; op("cum")(3) = 0 ; op("cum")(3 + k) + 16 (3 + k) = 4 2^(3 + k) + 16 ; (2^(k + 5) - 16) + 16 = 4 2^(k + 4) | [D.BO.2.4, D.BO.1.1, D.BT.1.1]
@proof op("cum")(4) = O(4) = C_q ; op("cum")(n + 1) = op("cum")(n) + O(n + 1) and O(n + 1) > 0 ==> op("cum")(n) < op("cum")(n + 1) ; 4 < n ==> C_q < op("cum")(n) | [D.BO.2.4, D.BO.1.1]
@proof 1 - d u + (d - 1) u^2 = (1 - u)(1 - (d - 1) u) ; (d - 1) (1/2) = 1 <=> d - 1 = 2 <=> d = 3 ; (d - 1) u = 1 ==> (1 - u)(1 - (d - 1) u) = (1 - u) op("dot") 0 = 0 | [D.BO.2.4, D.BT.1.1]
@proof op("zetaReg")(v) - op("zetaFin")(1) = -(2 C_q) v + 2 C_q = 2 C_q (1 - v) ; (1 + 2 eps) v = 1 ==> 1 - v = 2 eps v ; 2 C_q op("dot") 2 eps v = 4 C_q eps v | [D.BO.2.4, D.BT.1.1]
@proof -(2 C_q) op("dot") 1 = -(2 C_q) ; 2 C_q = 32 ; (-1)^2 = 1 ; (-1) op("dot") 32 = -32 | [D.BO.2.4, D.BT.1.1]
@decl Qubiticks.BO2.T_BO_2_4_cum_overflow
@decl Qubiticks.BO2.T_BO_2_4_ihara_coincidence
@decl Qubiticks.BO2.T_BO_2_4_zeta_sign
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO2

open Qubiticks.QB0

/-! ## D.BO.2.1 — the nine-interface carrier, rung activation and the coset split -/

/-- The nine interfaces of the bosonic carrier. -/
inductive Interface9
  | Jp
  | Jm
  | G
  | W
  | H
  | Dp
  | EM
  | S
  | Dm
  deriving DecidableEq

/-- The nine interfaces in the canonical order. -/
def allInterfaces : List Interface9 :=
  [.Jp, .Jm, .G, .W, .H, .Dp, .EM, .S, .Dm]

/-- The spatial dimension: the rank of the boost triple of the pair algebra. -/
def spatialDim : Nat := QB0.pmDim

/-- The dimension of the symmetric spatial three-by-three block. -/
def dimSpatialSym : Nat := spatialDim * (spatialDim + 1) / 2

/-- The five traceless spatial quadrupoles. -/
def dimQuadrupole : Nat := dimSpatialSym - 1

/-- The one-dimensional spatial trace direction. -/
def dimSigma : Nat := dimSpatialSym - dimQuadrupole

/-- The one-dimensional time scalar direction. -/
def dimTimeScalar : Nat := QB0.ppDim - dimSpatialSym

/-- The rank of the special unitary colour algebra at three colours. -/
def su3Rank : Nat := spatialDim * spatialDim - 1

/-- The dimension of the centre of u(2): one. -/
def dimCenterU2 : Nat := 1

/-- The dimension of the saturated overflow channel: one. -/
def dimOverflow : Nat := 1

/-- The rank of each interface, derived from the sector dimensions of the pair
algebra and the colour and centre ranks. -/
def ifaceRank : Interface9 → Nat
  | .Jp => QB0.mpDim
  | .Jm => QB0.mmDim
  | .G => dimQuadrupole
  | .W => QB0.pmDim
  | .H => dimTimeScalar
  | .Dp => dimSigma
  | .EM => dimCenterU2
  | .S => su3Rank
  | .Dm => dimOverflow

/-- The layered activation of the interfaces: the antisymmetric core is present
from rung zero, the full pair algebra from rung one, the centre of u(2) from rung
two, the colour adjoint from rung three and the saturated overflow channel from
rung four. -/
def ifaceLayer : Interface9 → Nat
  | .Jp => 0
  | .Jm => 0
  | .G => 1
  | .W => 1
  | .H => 1
  | .Dp => 1
  | .EM => 2
  | .S => 3
  | .Dm => 4

/-- Membership of an interface in the n-th rung, computed from its activation layer. -/
def inRung (n : Nat) (A : Interface9) : Bool :=
  decide (ifaceLayer A ≤ n)

/-- The sum of a list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- The carrier dimension of the n-th rung. -/
def rungCarrierDim (n : Nat) : Nat :=
  natSum (allInterfaces.map (fun A => if inRung n A then ifaceRank A else 0))

/-- The signed charge of each interface. -/
def ifaceSign : Interface9 → RatV3
  | .Jp => qOne
  | .Jm => qNeg qOne
  | .G => qOne
  | .W => qNeg qOne
  | .H => qOne
  | .Dp => qOne
  | .EM => qOne
  | .S => qOne
  | .Dm => qNeg qOne

/-- The difference between the electromagnetic sign and the sign of A. -/
def emReachDiff (A : Interface9) : RatV3 :=
  qSub (ifaceSign .EM) (ifaceSign A)

/-- Reachability from the electromagnetic interface. -/
def isReachableEM (A : Interface9) : Bool :=
  !qEqB (emReachDiff A) qZero

/-- The dimension of the positive-sign coset. -/
def dimPlus : Nat :=
  natSum (allInterfaces.map
    (fun A => if qEqB (ifaceSign A) qOne then ifaceRank A else 0))

/-- The dimension of the negative-sign coset. -/
def dimMinus : Nat :=
  natSum (allInterfaces.map
    (fun A => if qEqB (ifaceSign A) (qNeg qOne) then ifaceRank A else 0))

/-- The half dimension of the symmetric plus skew coset. -/
def cosetHalfDim : Nat := dimPlus * dimMinus

/-- The real dimension of the coset. -/
def cosetRealDim : Nat := 2 * cosetHalfDim

/-- The carrier trace: the difference of the two block counts plus the ambient pole. -/
def carrierTrace (thetaStar : RatV3) : RatV3 := qAdd (qOfInt 11) thetaStar

/-! ## D.BO.2.2 — unitary conjugation, the additive obstruction and the routed blocks -/

/-- An involution of the order-n matrix algebra. -/
def IsInvolution {n : Nat} (F : GMat n) : Prop := mEq (mMul F F) (mOne n)

/-- An anti-Hermitian matrix. -/
def IsAntiHerm {n : Nat} (K : GMat n) : Prop := mEq (dagger K) (mNeg K)

/-- A unitary matrix of the order-n algebra. -/
def IsUnitaryG {n : Nat} (U : GMat n) : Prop :=
  mEq (mMul (dagger U) U) (mOne n) ∧ mEq (mMul U (dagger U)) (mOne n)

/-- Unitary conjugation of F by U. -/
def conjMat {n : Nat} (U F : GMat n) : GMat n := mMul (mMul U F) (dagger U)

/-- The linear vertex theta times the commutator of K and F. -/
def linVertex {n : Nat} (theta : RatV3) (K F : GMat n) : GMat n :=
  mScale (gOfRat theta) (mComm K F)

/-- The routed two-by-two matrix with diagonal entries fa, fb and off-diagonal c. -/
def routed2 (fa fb c : RatV3) : Mat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then gOfRat fa
    else if i.val = 1 ∧ j.val = 1 then gOfRat fb
    else gOfRat c

/-- The determinant of a two-by-two Gaussian matrix. -/
def det2 (M : Mat2) : GaussianRat :=
  gSub (gMul (M 0 0) (M 1 1)) (gMul (M 0 1) (M 1 0))

/-- The characteristic polynomial of the routed two-by-two block at lam. -/
def routedCharPoly (fa fb c lam : RatV3) : RatV3 :=
  qSub (qMul (qSub fa lam) (qSub fb lam)) (qMul c c)

/-- The discriminant of the routed two-by-two block. -/
def routedDisc (fa fb c : RatV3) : RatV3 :=
  qAdd (qMul (qSub fa fb) (qSub fa fb)) (qMul qFour (qMul c c))

/-- The dimension of the Pi24 block. -/
def dimPi24 : Nat := QB1.dimCarrier - ifaceRank .Dp - ifaceRank .Dm

/-! ## D.BO.2.3 — propagation exhaustion -/

/-- Whether an interface is dynamical. -/
def isDynamical : Interface9 → Bool
  | .EM => true
  | .S => true
  | _ => false

/-- The squared photon mass read from the unit-coupling electroweak Gram matrix. -/
def photonMassSq : RatV3 :=
  BO0.qsumL ((List.finRange 4).map (fun a =>
    qMul (BO0.matVec4 (BO0.ewGram qOne qOne qOne) (BO0.photonVec qOne qOne) a)
      (BO0.matVec4 (BO0.ewGram qOne qOne qOne) (BO0.photonVec qOne qOne) a)))

/-- The squared colour-octet mass term: the adjoint commutator of each Gell-Mann
generator with the colour-singlet background identity, summed over the entries
with both real and imaginary squares. -/
def colourMassSq : RatV3 :=
  BO0.qsumL ((List.finRange 8).map (fun a =>
    BO0.qsumL ((List.finRange 3).map (fun i =>
      BO0.qsumL ((List.finRange 3).map (fun j =>
        qAdd
          (qMul ((BO0.comm3 (BO0.gm8 a) BO0.I3) i j).1
            ((BO0.comm3 (BO0.gm8 a) BO0.I3) i j).1)
          (qMul ((BO0.comm3 (BO0.gm8 a) BO0.I3) i j).2
            ((BO0.comm3 (BO0.gm8 a) BO0.I3) i j).2)))))))

/-- The mass square of an interface: photon kernel mass, colour commutator mass,
the charged and neutral electroweak mass squares, and a nonzero placeholder for
the remaining non-gauge interfaces. -/
def sectorMassSq : Interface9 → RatV3
  | .EM => photonMassSq
  | .S => colourMassSq
  | .W => BO0.mWSq qOne qOne
  | .H => BO0.mZSq qOne qOne qOne
  | _ => qOne

/-- Whether an interface is a massless sector, computed from its mass square. -/
def isMasslessSector (A : Interface9) : Bool :=
  qEqB (sectorMassSq A) qZero

/-- Whether the interface propagates an infinite-range massless field of rank one. -/
def propInf (A : Interface9) : Bool :=
  isMasslessSector A && decide (ifaceRank A = 1) && isDynamical A

/-- The polarisation count of a sector. -/
def sectorPol (A : Interface9) : Nat := BO0.nPol (isMasslessSector A)

/-- The number of transverse electromagnetic states. -/
def emTransverseStates : Nat := sectorPol .EM * ifaceRank .EM

/-! ## D.BO.2.4 — the sealed rung tower and the Ihara zeta pole coincidence -/

/-- The cumulative overflow of the sealed rung tower. -/
def cumOverflow : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => cumOverflow (n + 3) + O (n + 4)

/-- The top Ihara polynomial of a d-regular graph at u. -/
def iharaTopPoly (d : Nat) (u : RatV3) : RatV3 :=
  qAdd (qSub qOne (qMul (qOfInt d) u))
    (qMul (qOfInt (d - 1)) (qMul u u))

/-- The Ihara pole condition u = 1 / (d - 1). -/
def iharaPoleCond (d : Nat) (u : RatV3) : Prop :=
  qEq (qMul (qOfInt (d - 1)) u) qOne

/-- The regular part of the derivative of the zeta logarithm. -/
def zetaRegPart (inv1p2e : RatV3) : RatV3 :=
  qNeg (qMul (qOfInt (2 * C_q)) inv1p2e)

/-- The finite part of the zeta logarithm derivative. -/
def zetaFinitePart : RatV3 := qNeg (qOfInt (2 * C_q))

/-- The sealed-sector operator sign F_* = F_{D^-} = -1. -/
def fStarSign : RatV3 := qNeg qOne

/-! ## T.BO.2.1 — the carrier, rung activation and the coset reach -/

/-- The nine interfaces, their rank sum and the five rung carrier dimensions. -/
def T_BO_2_1_carrier_ranks_stmt : Prop :=
  allInterfaces.length = 9 ∧
  natSum (allInterfaces.map ifaceRank) = QB1.dimCarrier ∧
  rungCarrierDim 0 = 6 ∧
  rungCarrierDim 1 = C_q ∧
  rungCarrierDim 2 = QB1.dimVacExt ∧
  rungCarrierDim 3 = QB1.dimColorExt ∧
  (∀ n, 4 ≤ n → rungCarrierDim n = QB1.dimCarrier)

/-- The activation thresholds of the electromagnetic, strong and dark interfaces. -/
def T_BO_2_1_rung_activation_stmt : Prop :=
  (∀ n, inRung n .EM = true ↔ 2 ≤ n) ∧
  (∀ n, inRung n .S = true ↔ 3 ≤ n) ∧
  (∀ n, inRung n .Dm = true ↔ 4 ≤ n) ∧
  (∀ n, n ≤ 1 → inRung n .EM = false ∧ inRung n .S = false ∧ inRung n .Dm = false)

/-- The nineteen plus seven signed split, the coset dimensions, the reachable
interfaces and the carrier trace. -/
def T_BO_2_1_coset_reach_stmt : Prop :=
  dimPlus = 19 ∧
  dimMinus = 7 ∧
  dimPlus + dimMinus = QB1.dimCarrier ∧
  cosetHalfDim = 133 ∧
  cosetRealDim = 266 ∧
  (∀ A : Interface9, isReachableEM A = true ↔ (A = .W ∨ A = .Jm ∨ A = .Dm)) ∧
  natSum (allInterfaces.map (fun A => if isReachableEM A then ifaceRank A else 0)) = 7 ∧
  qEq (carrierTrace qOne) (qOfInt (2 * QB1.E_int))

/-- The rung carrier dimensions are derived from the pair-algebra sector
dimensions, the centre of u(2), the colour adjoint rank and the saturated
overflow channel; no su(N) with N at least four fits. -/
def T_BO_2_1_rung_derivation_stmt : Prop :=
  dimSpatialSym = 6 ∧
  dimQuadrupole = 5 ∧
  dimSigma = 1 ∧
  dimTimeScalar = 1 ∧
  QB0.mpDim + QB0.mmDim = 6 ∧
  QB0.ppDim + QB0.pmDim = 10 ∧
  QB0.ppDim + QB0.pmDim + QB0.mpDim + QB0.mmDim = C_q ∧
  rungCarrierDim 0 = QB0.mpDim + QB0.mmDim ∧
  rungCarrierDim 1 = C_q ∧
  rungCarrierDim 2 = C_q + dimCenterU2 ∧
  rungCarrierDim 3 = C_q + dimCenterU2 + su3Rank ∧
  rungCarrierDim 4 = 26 ∧
  25 + dimOverflow = 26 ∧
  (∀ N : Nat, 4 ≤ N → 9 < N * N - 1)

/-- The plus and minus interface signs are the twist eigenvalues of the sixteen
dimensional core: ten plus directions in the even and J-plus sectors, six minus
directions in the odd and J-minus sectors; the electromagnetic centre, the colour
adjoint and the dark overflow channel extend the split to nineteen plus seven. -/
def T_BO_2_1_signs_from_twist_stmt : Prop :=
  QB0.ppDim + QB0.pmDim = 10 ∧
  QB0.mpDim + QB0.mmDim = 6 ∧
  dimPlus = (QB0.ppDim + QB0.pmDim) + dimCenterU2 + su3Rank ∧
  dimMinus = (QB0.mpDim + QB0.mmDim) + dimOverflow ∧
  dimPlus = 19 ∧
  dimMinus = 7 ∧
  dimPlus + dimMinus = 26 ∧
  qEq fStarSign (qNeg qOne)

/-! ## T.BO.2.2 — unitary conjugation, the additive obstruction and the routed blocks -/

/-- Conjugation by a unitary matrix preserves hermiticity and involution, the
trace, and the commutator vertex with an anti-Hermitian direction. -/
def T_BO_2_2_unitary_conj_stmt : Prop :=
  (∀ (U F : Mat4), IsUnitaryG U → IsHerm4 F → IsHerm4 (conjMat U F)) ∧
  (∀ (U F : Mat4), IsUnitaryG U → IsInvolution F → IsInvolution (conjMat U F)) ∧
  (∀ (U F : Mat4), IsUnitaryG U → gEq (tr4 (conjMat U F)) (tr4 F)) ∧
  (∀ (theta : RatV3) (K F : Mat4),
    IsAntiHerm K → IsHerm4 F → IsHerm4 (linVertex theta K F))

/-- A nonzero Hermitian additive perturbation that anticommutes with an
involution strictly breaks the square identity. -/
def T_BO_2_2_additive_obstruction_stmt : Prop :=
  ∀ (F W : Mat4), IsInvolution F → IsHerm4 W →
    mEq (mAdd (mMul F W) (mMul W F)) (mZero 4) →
    (mEq (mMul (mAdd F W) (mAdd F W)) I4 ↔ mEq W (mZero 4))

/-- The routed two-by-two blocks: trace, determinant, characteristic polynomial
and the concrete discriminant and characteristic values. -/
def T_BO_2_2_routed_blocks_stmt : Prop :=
  (∀ fa fb c lam : RatV3,
    gEq (mTr (routed2 fa fb c)) (gOfRat (qAdd fa fb)) ∧
    gEq (det2 (routed2 fa fb c))
      (gOfRat (qSub (qMul fa fb) (qMul c c))) ∧
    qEq (routedCharPoly fa fb c lam)
      (qAdd (qSub (qMul lam lam) (qMul (qAdd fa fb) lam))
        (qSub (qMul fa fb) (qMul c c))) ∧
    qEq (routedDisc fa fb c)
      (qSub (qMul (qAdd fa fb) (qAdd fa fb))
        (qMul qFour (qSub (qMul fa fb) (qMul c c))))) ∧
  qEq (routedDisc qOne (qNeg qOne) qOne) (qOfInt 8) ∧
  qEq (routedDisc qOne qOne qHalf) qOne ∧
  qEq (routedCharPoly qOne qOne qHalf QB0.qThreeHalves) qZero ∧
  qEq (routedCharPoly qOne qOne qHalf qHalf) qZero ∧
  qEq (routedDisc qOne (qNeg qOne) ⟨3, 10, by decide⟩) ⟨109, 25, by decide⟩ ∧
  qEq (routedDisc qOne (qNeg qOne) ⟨1, 10, by decide⟩) ⟨101, 25, by decide⟩

/-- The Pi24 block has dimension twenty-four and the carrier dimension is two
modulo four. -/
def T_BO_2_2_pi24_split_stmt : Prop :=
  dimPi24 = 24 ∧
  dimPi24 = 6 * 4 ∧
  QB1.dimCarrier % 4 = 2 ∧
  dimPi24 % 4 = 0

/-! ## T.BO.2.3 — propagation exhaustion -/

/-- The massless sectors are derived from the mass matrices: the photon is in the
electroweak Gram kernel, the colour-octet commutator mass vanishes on the colour
singlet background, the charged and neutral electroweak masses are strictly
positive, and the massless interfaces are exactly the electromagnetic and strong
ones. -/
def T_BO_2_3_massless_from_gram_stmt : Prop :=
  (∀ (muSq g g' : RatV3), ∀ a : Fin 4,
    qEq (BO0.matVec4 (BO0.ewGram muSq g g') (BO0.photonVec g g') a) qZero) ∧
  qEq photonMassSq qZero ∧
  qEq colourMassSq qZero ∧
  qLt qZero (BO0.mWSq qOne qOne) ∧
  qLt qZero (BO0.mZSq qOne qOne qOne) ∧
  (∀ A : Interface9, isMasslessSector A = true ↔ (A = .EM ∨ A = .S))

/-- The photon is the unique interface with infinite-range quantum propagation,
the dynamical sectors are the photon and the strong interface, and the
polarisation counts are the two recorded values. -/
def T_BO_2_3_propagation_exhaustion_stmt : Prop :=
  (∀ A : Interface9, propInf A = true ↔ A = .EM) ∧
  (∀ A : Interface9, isDynamical A = true ↔ (A = .EM ∨ A = .S)) ∧
  sectorPol .EM = 2 ∧
  sectorPol .S = 2 ∧
  sectorPol .W = 3 ∧
  sectorPol .H = 3 ∧
  emTransverseStates = 2

/-! ## T.BO.2.4 — the sealed rung tower and the Ihara zeta pole coincidence -/

/-- The cumulative overflow satisfies the closed form from the third rung on,
starts at the capacity at the fourth rung and exceeds the capacity afterwards. -/
def T_BO_2_4_cum_overflow_stmt : Prop :=
  (∀ n, 3 ≤ n → cumOverflow n + 16 * n = 4 * 2 ^ n + 16) ∧
  cumOverflow 4 = C_q ∧
  (∀ n, 4 < n → C_q < cumOverflow n)

/-- The top Ihara polynomial factors, the pole at one half is the order-three
pole, and at that pole the polynomial vanishes. -/
def T_BO_2_4_ihara_coincidence_stmt : Prop :=
  (∀ (d : Nat) (u : RatV3), 1 ≤ d →
    qEq (iharaTopPoly d u)
      (qMul (qSub qOne u) (qSub qOne (qMul (qOfInt (d - 1)) u)))) ∧
  (∀ d : Nat, 2 ≤ d → (iharaPoleCond d qHalf ↔ d = 3)) ∧
  (∀ u : RatV3, iharaPoleCond 3 u → qEq (iharaTopPoly 3 u) qZero)

/-- The zeta regular part, the finite part, its value at the unit share, the
sign square and the sign times the finite coefficient. 

-/
def T_BO_2_4_zeta_sign_stmt : Prop :=
  (∀ eps inv1p2e : RatV3,
    qEq (qMul (qAdd qOne (qMul qTwo eps)) inv1p2e) qOne →
    qEq (qSub (zetaRegPart inv1p2e) zetaFinitePart)
      (qMul (qOfInt (4 * C_q)) (qMul eps inv1p2e))) ∧
  qEq (zetaRegPart qOne) zetaFinitePart ∧
  qEq zetaFinitePart (qOfInt (-32)) ∧
  qEq (qMul fStarSign fStarSign) qOne ∧
  qEq (qMul fStarSign (qOfInt (2 * C_q))) zetaFinitePart

end BO2

end Qubiticks
