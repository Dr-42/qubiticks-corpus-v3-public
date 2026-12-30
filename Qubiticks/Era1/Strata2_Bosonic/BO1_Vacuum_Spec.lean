import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.1 — SPEC (definitions and statements only).

The vacuum tier.  Where BO.0 gave the colour and electroweak sectors their exact
finite algebras, BO.1 gives the vacuum a two-fluid reading: the dark overflow of
the capacity counts beyond the four-rung threshold, the admissible fraction and
the Platonic dark densities, the two-fluid equipartition with its ambient field,
the mass-dimension ledger with its scale invariance and locked-sector exclusion,
and the Z_2-graded matrix algebra whose supertrace is cyclic.  Nothing leaves
the exact shares: every constant is a rational share and two statements are
finite arithmetic identities.

  D.BO.1.1  the Pascal binomial, the admissible fraction of a count and the
            regular and Platonic dark densities.
  D.BO.1.2  the two-fluid vacuum of the dark sectors and the ambient field.
  D.BO.1.3  the mass-dimension ledger, the critical energy and the sector rank.
  D.BO.1.4  the Z_2 grading of the four-by-four matrices, the supertrace and the
            graded commutator.

  T.BO.1.1  the overflow onset, the admissible cutoff, the admissible step and
            the Platonic dark densities.
  T.BO.1.2  the two-fluid equipartition and the ambient pole.
  T.BO.1.3  the dimension ledger, the scale invariance and the locked exclusion.
  T.BO.1.4  the supertrace cyclicity and the graded commutator trace.

The tier is PROMOTED.  Every definition and every statement below is proved in
BO1_Vacuum_Proofs.lean, and the eight Blueprint cards D.BO.1.1 through T.BO.1.4
carry the block lines, the card fields and the declaration lists.  Ten theorems,
ten proofs, and the kernel footprint of every one of them is propext and
Quot.sound at most: no choice principle is used anywhere in the tier.

@block D.BO.1.1 | The Pascal Binomial, the Admissible Fraction and the Platonic Dark Densities | Definition | Math
@stmt (1) op("choose")(n, 0) := 1 ; op("choose")(0, k + 1) := 0 ; op("choose")(n + 1, k + 1) := op("choose")(n, k) + op("choose")(n, k + 1) ; (2) op("term")(n, k, p) := op("choose")(n, k) p^k (1 - p)^(n - k) ; (3) op("adm")(n, p) := sum_(k = 0)^(min(3, n)) op("term")(n, k, p) ; (4) op("dark")(n, p) := 1 - op("adm")(n, p) ; (5) op("regDark")(V, deg, p) := (V O(deg)) op("dark")(deg, p) ; (6) op("polyDark")(m, p) := op("regDark")(m, 4, p)
@type op("choose") : NN times NN -> NN ; op("term"), op("adm"), op("dark") : NN times NN times bb(Q) -> bb(Q) ; op("regDark") : NN times NN times bb(Q) -> bb(Q) ; op("polyDark") : NN times bb(Q) -> bb(Q)
@semantics (1) op("choose")(n, 0) := 1 ; op("choose")(0, k + 1) := 0 ; op("choose")(n + 1, k + 1) := op("choose")(n, k) + op("choose")(n, k + 1) ; (2) op("term")(n, k, p) := op("choose")(n, k) p^k (1 - p)^(n - k) ; (3) op("adm")(n, p) := sum_(k = 0)^(min(3, n)) op("term")(n, k, p) ; (4) op("dark")(n, p) := 1 - op("adm")(n, p) ; (5) op("regDark")(V, deg, p) := (V O(deg)) op("dark")(deg, p) ; (6) op("polyDark")(m, p) := op("regDark")(m, 4, p)
@basis D.BT.1.2, D.QB.2.2, D.BT.3.3, D.BT.1.1
@math The dark overflow is read from the Pascal binomial: the admissible fraction keeps the terms of the first three trials plus the zero-th one, so its complement is the exact probability of four or more overflows. The binomial is the structural recurrence of Pascal with the two boundary values one and zero. The regular dark density of a representation scales with its dimension times the overflow count of the degree, and the Platonic dark density fixes the degree to four. No square root and no measurement enters: every coefficient is a natural count and every share is rational.
@phys The capacity overflows after the third rung, and the admissible fraction is the part of the binomial that stays inside the first three rungs. The dark part is what remains, and Plato's densities read the same dark share weighted by the representation dimension.
@decl Qubiticks.BO1.chooseNat
@decl Qubiticks.BO1.binomTerm
@decl Qubiticks.BO1.fAdm
@decl Qubiticks.BO1.pDMinus
@decl Qubiticks.BO1.regDarkDensity
@decl Qubiticks.BO1.polyDarkDensity

@block D.BO.1.2 | The Two-Fluid Vacuum and the Ambient Field | Definition | Math
@stmt (1) op("w")(+) := -1 ; op("w")(-) := 0 ; (2) op("rho")(a, b) := a + b ; op("press")(a, b) := -a ; (3) op("x")(+, a, v) := a v ; op("x")(-, b, v) := b v ; op("w")(a, v) := -op("x")(+, a, v) ; (4) op("theta")(eps, theta_0) := op("omega")(eps)^2 theta_0
@type op("w")(+), op("w")(-), op("rho"), op("press"), op("x")(+), op("x")(-), op("w"), op("theta") : bb(Q) times bb(Q) -> bb(Q)
@semantics (1) op("w")(+) := -1 ; op("w")(-) := 0 ; (2) op("rho")(a, b) := a + b ; op("press")(a, b) := -a ; (3) op("x")(+, a, v) := a v ; op("x")(-, b, v) := b v ; op("w")(a, v) := -op("x")(+, a, v) ; (4) op("theta")(eps, theta_0) := op("omega")(eps)^2 theta_0
@basis D.BO.1.1, D.QB.1.1, D.BT.1.1
@math The dark vacuum is a two-fluid mixture: the positive fluid is stiff with weight minus one, the negative fluid is dust with weight zero, and the vacuum pressure is the negative of the positive density alone. The two fluid fractions are the densities times the inverse vacuum density; the effective weight is minus the positive fraction, and the ambient field is the conformal factor times the bare pole. The pressure times the inverse density is therefore the effective weight exactly.
@phys Two dark fluids share the vacuum: the stiff one carries negative weight and the dust carries none. The effective weight is fixed by the single positive fraction, and when the two densities coincide the mixture sits at minus one half. The ambient field weakens away from the bare pole by the conformal factor.
@decl Qubiticks.BO1.wDPlus
@decl Qubiticks.BO1.wDMinus
@decl Qubiticks.BO1.rhoVac
@decl Qubiticks.BO1.pVac
@decl Qubiticks.BO1.xDPlus
@decl Qubiticks.BO1.xDMinus
@decl Qubiticks.BO1.wVac
@decl Qubiticks.BO1.thetaStar

@block D.BO.1.3 | The Mass-Dimension Ledger, the Critical Energy and the Sector Rank | Definition | Math
@stmt (1) op("dim")(h) := -1/2 ; op("dim")(l) := -1/2 ; op("dim")(A) := -1 ; op("dim")(E) := 1/2 ; op("dim")(G_N) := -1 ; op("dim")(kappa^2) := -1 ; op("dim")(R) := 1 ; op("dim")(Theta) := 1 ; op("dim")(sigma) := 2 ; op("dim")(S) := 0 ; op("dim")(F) := 0 ; op("dim")(Theta^star) := 0 ; (2) op("E")(crit)(r, h_0^(-1)) := 2 r h_0^(-1) ; (3) op("dim")(su(n)) := n^2 - 1 ; op("max")(rho) := 8
@type op("dim") : bb(Q) -> bb(Q) ; op("E")(crit) : bb(Q) times bb(Q) -> bb(Q) ; op("dim")(su(n)) : NN -> NN ; op("max")(rho) : NN
@semantics (1) op("dim")(h) := -1/2 ; op("dim")(l) := -1/2 ; op("dim")(A) := -1 ; op("dim")(E) := 1/2 ; op("dim")(G_N) := -1 ; op("dim")(kappa^2) := -1 ; op("dim")(R) := 1 ; op("dim")(Theta) := 1 ; op("dim")(sigma) := 2 ; op("dim")(S) := 0 ; op("dim")(F) := 0 ; op("dim")(Theta^star) := 0 ; (2) op("E")(crit)(r, h_0^(-1)) := 2 r h_0^(-1) ; (3) op("dim")(su(n)) := n^2 - 1 ; op("max")(rho) := 8
@basis D.BO.1.2, D.QB.2.3, D.BO.0.1, D.BT.1.1
@math The mass ledger records half-integer dimensions as exact shares: the length and the bare action field are minus a half, the area and the Newton coupling are minus one, the energy is a half, the curvature and the ambient field are one, the stress is two, and the action, the full field strength and the ambient pole are dimensionless. The curvature also equals the ambient field and the sum of the squared curvature coupling and the stress. The critical energy is twice the radius times the inverse bare action, the rank of the order-n special unitary algebra is n squared minus one, and the locked sector has rank eight.
@phys Dimensions are a bookkeeping of the vacuum fields in exact shares: the stress is the only weight-two object, and the action is dimensionless. The colour sector of order three has rank eight, which is the locked ceiling; every higher order has strictly larger rank.
@decl Qubiticks.BO1.dimH
@decl Qubiticks.BO1.dimL
@decl Qubiticks.BO1.dimArea
@decl Qubiticks.BO1.dimE
@decl Qubiticks.BO1.dimGN
@decl Qubiticks.BO1.dimKappaSq
@decl Qubiticks.BO1.dimCurv
@decl Qubiticks.BO1.dimTheta
@decl Qubiticks.BO1.dimStress
@decl Qubiticks.BO1.dimAction
@decl Qubiticks.BO1.dimFfull
@decl Qubiticks.BO1.dimThetaStar
@decl Qubiticks.BO1.eCrit
@decl Qubiticks.BO1.suDim
@decl Qubiticks.BO1.maxSectorRank

@block D.BO.1.4 | The Z_2 Grading, the Supertrace and the Graded Commutator | Definition | Math
@stmt (1) op("eta") := op("diag")(1, 1, -1, -1) ; (2) op("even")(X) <=> forall i, j : ((i < 2 and 2 <= j) or (2 <= i and j < 2)) ==> X_(i j) approx 0 ; op("odd")(X) <=> forall i, j : ((i < 2 and j < 2) or (2 <= i and 2 <= j)) ==> X_(i j) approx 0 ; (3) op("str")(M) := M_(0 0) + M_(1 1) - M_(2 2) - M_(3 3) ; (4) op("scomm")(o_X, o_Y, X, Y) := X Y + Y X (o_X and o_Y) ; X Y - Y X (else)
@type op("eta") : op("Mat")_4(bb(Q)[i]) ; op("even"), op("odd") : op("Mat")_4(bb(Q)[i]) -> bb(P) ; op("str") : op("Mat")_4(bb(Q)[i]) -> bb(Q)[i] ; op("scomm") : bb(B) times bb(B) times op("Mat")_4(bb(Q)[i]) times op("Mat")_4(bb(Q)[i]) -> op("Mat")_4(bb(Q)[i])
@semantics (1) op("eta") := op("diag")(1, 1, -1, -1) ; (2) op("even")(X) <=> forall i, j : ((i < 2 and 2 <= j) or (2 <= i and j < 2)) ==> X_(i j) approx 0 ; op("odd")(X) <=> forall i, j : ((i < 2 and j < 2) or (2 <= i and 2 <= j)) ==> X_(i j) approx 0 ; (3) op("str")(M) := M_(0 0) + M_(1 1) - M_(2 2) - M_(3 3) ; (4) op("scomm")(o_X, o_Y, X, Y) := X Y + Y X (o_X and o_Y) ; X Y - Y X (else)
@basis D.BT.3.3, D.QB.0.4, D.BO.0.1
@math The four-by-four algebra is graded by the diagonal sign matrix with plus on the first two directions and minus on the last two. An even matrix has zero entries in the two off-diagonal blocks and an odd matrix has zero entries in the two diagonal blocks. The supertrace is the trace of the first block minus the trace of the second block, and the graded commutator is the anticommutator when both parities are odd and the commutator otherwise.
@phys The grading divides the pair algebra into a plus block and a minus block. The supertrace reads the plus side against the minus side, and the graded commutator is the ordinary one except for two odd matrices, where the anticommutator is the graded choice.
@decl Qubiticks.BO1.gradingMat4
@decl Qubiticks.BO1.IsEvenMat4
@decl Qubiticks.BO1.IsOddMat4
@decl Qubiticks.BO1.str4
@decl Qubiticks.BO1.superComm4

@block T.BO.1.1 | The Dark Overflow, the Admissible Cutoff and the Platonic Dark Densities | Theorem | Math
@stmt (1) forall n : 4 <= n ==> O(n) = 2^(n + 1) - 16 and 0 < O(n) ; O(4) = C_q ; O(6) = 112 ; O(8) = 496 ; O(10) = 2032 ; O(12) = 8176 ; (2) forall n : 3 <= n ==> forall p : op("adm")(n + 1, p) approx op("adm")(n, p) - op("choose")(n, 3) p^4 (1 - p)^(n - 3) ; (3) forall n <= 3 : forall p : op("adm")(n, p) approx 1 and op("dark")(n, p) approx 0 ; forall n : 4 <= n ==> forall p : 0 < p and p <= 1 ==> 0 < op("dark")(n, p) ; (4) forall m, p : op("polyDark")(m, p) approx (16 m) p^4 ; forall V, deg : op("regDark")(V, deg, 0) approx 0 ; op("regDark")(4, 6, 1) approx 448 and op("regDark")(8, 6, 1) approx 896 and op("regDark")(6, 8, 1) approx 2976 and op("regDark")(20, 6, 1) approx 2240 and op("regDark")(12, 10, 1) approx 24384 ; op("regDark")(4, 6, 1/2) approx 154 and op("regDark")(8, 6, 1/2) approx 308 and op("regDark")(6, 8, 1/2) approx 15159/8 and op("regDark")(20, 6, 1/2) approx 770 and op("regDark")(12, 10, 1/2) approx 20193
@basis D.BO.1.1, D.QB.2.2, D.BT.1.2, D.BT.1.1
@math Beyond the third rung the overflow is the next power of two minus sixteen and it is positive; the five recorded values start at sixteen and double past it. The admissible fraction loses exactly the fourth Pascal term when one trial is added. Below the fourth rung the admissible fraction is one and the dark probability vanishes; from the fourth rung on it is strictly positive for every share between zero and one. Every four-degree Platonic density is sixteen times the cell count times p to the fourth, the regular density vanishes at zero, and the ten recorded values at p equal to one and p equal to a half are exact.
@phys The fourth rung is the threshold: below it the admissibility covers everything, and at it the dark overflow opens as the fourth power. The admissible step is the Pascal recurrence seen from the fourth term, and the Platonic densities are the same dark share weighted by the dimension and the cells.
@proof O(n) := D_tau(n) - 16 ; 5 <= n + 1 ==> 32 <= 2^(n + 1) ; 0 < 2^(n + 1) - 16 | [D.BO.1.1, D.BT.1.2]
@proof op("adm")(n + 1, p) := sum_(k = 0)^3 op("choose")(n + 1, k) p^k (1 - p)^(n + 1 - k) ; op("choose")(n + 1, k + 1) := op("choose")(n, k) + op("choose")(n, k + 1) ; sum_(k = 0)^3 op("adm")(n, k) + sum_(k = 0)^3 op("adm")(n + 1, k) = op("choose")(n, 3) p^4 (1 - p)^(n - 3) | [D.BO.1.1, D.BT.1.1]
@proof n = 0, 1, 2, 3 : op("adm")(n, p) approx (1 - p)^n + n p (1 - p)^(n - 1) + op("choose")(n, 2) p^2 (1 - p)^(n - 2) approx 1 ; op("dark")(n, p) := 1 - op("adm")(n, p) approx 0 | [D.BO.1.1, D.BT.1.1]
@proof op("dark")(4, p) approx p^4 and 0 < p^4 ; op("dark")(n + 1, p) approx op("dark")(n, p) + op("choose")(n, 3) p^4 (1 - p)^(n - 3) ; 0 <= op("choose")(n, 3) p^4 (1 - p)^(n - 3) | [D.BO.1.1, D.BT.1.2]
@proof op("regDark")(m, 4, p) := (m O(4)) p^4 := (16 m) p^4 ; op("adm")(deg, 0) approx 1 ; op("regDark")(V, deg, 1) = V O(deg) ; op("regDark")(V, deg, 1/2) = V O(deg) (1 - op("adm")(deg, 1/2)) | [D.BO.1.1, D.BT.1.2]
@decl Qubiticks.BO1.T_BO_1_1_overflow_onset
@decl Qubiticks.BO1.T_BO_1_1_adm_step
@decl Qubiticks.BO1.T_BO_1_1_adm_cutoff
@decl Qubiticks.BO1.T_BO_1_1_platonic_dark

@block T.BO.1.2 | The Two-Fluid Equipartition and the Ambient Pole | Theorem | Math
@stmt (1) not (op("w")(+) approx op("w")(-)) ; forall a, b, v : 0 < a and 0 <= b and (a + b) v approx 1 ==> op("x")(+, a, v) + op("x")(-, b, v) approx 1 and op("press")(a, b) v approx op("w")(a, v) and op("w")(a, v) approx -1 + op("x")(-, b, v) and -1 <= op("w")(a, v) and op("w")(a, v) < 0 and (op("w")(a, v) approx -1 <=> b approx 0) and (op("w")(a, v) approx -1/2 <=> b approx a) and (op("w")(a, v) approx -1/2 ==> a + b approx 2 a) ; (2) forall theta_0 : 0 < theta_0 ==> op("theta")(0, theta_0) approx theta_0 and forall eps : 0 <= eps and eps <= 1/4 ==> 0 <= op("theta")(eps, theta_0) and op("theta")(eps, theta_0) <= theta_0 and forall eps : 0 < eps and eps < 1/4 ==> 0 < op("theta")(eps, theta_0) and op("theta")(eps, theta_0) < theta_0
@basis D.BO.1.2, D.QB.1.1, D.BO.1.1, D.BT.1.1
@math The two weights differ, the positive fraction and the negative fraction sum to one, and the pressure identity holds. The effective weight lies in the closed interval from minus one to zero and is strictly negative; it equals minus one exactly when the dust density vanishes, and it equals minus one half exactly when the two densities are equal, which doubles the vacuum density over the positive fluid. The ambient field is the bare pole at vanishing charge, stays between zero and the bare pole over the first quarter, and is strictly inside for a strictly positive charge.
@phys The dust endpoint and the equipartition point are the two boundary readings of the effective weight: only dust gives minus one, and equal densities give minus one half. The ambient field never exceeds the bare pole and never changes sign over the first quarter; inside that quarter it is strict in both bounds.
@proof op("w")(+) := -1 ; op("w")(-) := 0 ; not (-1 approx 0) | [D.BO.1.2, D.BT.1.1]
@proof op("press")(a, b) v := (-a) v := -(a v) := op("w")(a, v) ; op("x")(+, a, v) + op("x")(-, b, v) := (a + b) v approx 1 ; op("w")(a, v) := -(a v) := -1 + b v | [D.BO.1.2, D.BT.1.1]
@proof 0 < a and 0 <= b ==> 0 < a + b and 0 < v ; op("x")(+, a, v) + op("x")(-, b, v) approx 1 ==> 0 < op("x")(+, a, v) <= 1 and 0 < op("x")(-, b, v) <= 1 | [D.BO.1.2, D.BT.1.2]
@proof op("w")(a, v) approx -1 <=> a v approx 1 <=> b v approx 0 <=> b approx 0 ; op("w")(a, v) approx -1/2 <=> a v approx 1/2 <=> b v approx a v <=> b approx a | [D.BO.1.2, D.BT.1.1]
@proof op("omega")(0)^2 approx 1 ; 0 <= eps <= 1/4 ==> 0 <= op("omega")(eps)^2 <= 1 ; 0 < eps < 1/4 ==> 0 < op("omega")(eps)^2 < 1 ; theta_0 > 0 ==> 0 < op("theta")(eps, theta_0) < theta_0 | [D.BO.1.2, D.QB.1.1]
@decl Qubiticks.BO1.T_BO_1_2_two_fluid
@decl Qubiticks.BO1.T_BO_1_2_ambient_pole

@block T.BO.1.3 | The Dimension Ledger, the Scale Invariance and the Locked Exclusion | Theorem | Math
@stmt (1) op("dim")(G_N) approx 2 op("dim")(h) and op("dim")(A) approx 2 op("dim")(l) and op("dim")(Theta^star) approx op("dim")(Theta) + 2 op("dim")(h) and op("dim")(sigma) approx op("dim")(Theta) - op("dim")(kappa^2) and op("dim")(sigma) approx (-4) op("dim")(h) and op("dim")(E) approx -op("dim")(h) and op("dim")(S) approx 0 and op("dim")(F) approx 0 and op("dim")(R) approx op("dim")(Theta) and op("dim")(R) approx op("dim")(kappa^2) + op("dim")(sigma) ; (2) forall lam, lam^-1, h, h^-1, l^(-2), r : lam lam^-1 approx 1 ==> G_N(lam h, l^(-2)) approx (lam lam) G_N(h, l^(-2)) and op("E")(crit)(r, lam^-1 h^-1) approx lam^-1 op("E")(crit)(r, h^-1) ; (3) op("dim")(su(3)) = op("max")(rho) and forall n : 4 <= n ==> op("max")(rho) < op("dim")(su(n)) and 15 <= op("dim")(su(n))
@basis D.BO.1.3, D.BO.0.1, D.QB.2.3, D.BT.1.1
@math The ledger equations hold as exact share identities: the Newton coupling is twice the half-dimension, the area twice the length dimension, the ambient pole adds twice the half-dimension to the ambient field, the stress is the ambient field minus the squared curvature coupling and also minus four half-dimensions, the energy is the negative half-dimension, the action and the full field strength are dimensionless, and the curvature equals the ambient field and the sum of the squared curvature coupling and the stress. The Newton coupling scales quadratically with the dilation and the critical energy inversely. The colour sector has rank eight, and every higher order has strictly larger rank and rank at least fifteen.
@phys The dimension ledger is the exact arithmetic of the vacuum weights; it closes the curvature row with the stress and the squared curvature coupling. Under a dilation the Newton coupling is quadratic and the critical energy is linear. The locked colour sector is the rank-eight order-three algebra, and no higher order can sit in it.
@proof op("dim")(G_N) := -1 := 2(-1/2) ; op("dim")(A) := -1 := 2(-1/2) ; op("dim")(Theta_(star)) = op("dim")(Theta) + 2 op("dim")(h) ; op("dim")(sigma) = op("dim")(Theta) - op("dim")(kappa^2) | [D.BO.1.3, D.BT.1.1]
@proof G_N(lam h, l^(-2)) := (lam h)^2 l^(-2) / 4 := lam^2 (h^2 l^(-2) / 4) ; op("E")(crit)(r, lam^-1 h^-1) := 2 r lam^-1 h^-1 := lam^-1 op("E")(crit)(r, h^-1) | [D.BO.1.3, D.QB.2.3]
@proof op("dim")(su(3)) := 3^2 - 1 := 8 := op("max")(rho) ; 4 <= n ==> 16 <= n^2 ==> 8 < n^2 - 1 and 15 <= n^2 - 1 | [D.BO.1.3, D.BO.0.1]
@decl Qubiticks.BO1.T_BO_1_3_dim_ledger
@decl Qubiticks.BO1.T_BO_1_3_scale_inv
@decl Qubiticks.BO1.T_BO_1_3_locked_exclusion

@block T.BO.1.4 | The Supertrace Cyclicity and the Graded Commutator | Theorem | Math
@stmt (1) forall M : op("str")(M) approx op("Tr")(op("eta") M) ; (2) op("str")(I_4) approx 0 ; (3) op("str")(op("eta")) approx 4 ; (4) forall X, Y : op("even")(X) and op("even")(Y) ==> op("str")(X Y) approx op("str")(Y X) and op("str")(op("scomm")(0, 0, X, Y)) approx 0 ; (5) forall X, Y : op("even")(X) and op("odd")(Y) ==> op("str")(X Y) approx 0 and op("str")(Y X) approx 0 and op("str")(op("scomm")(0, 1, X, Y)) approx 0 and op("str")(op("scomm")(1, 0, Y, X)) approx 0 ; (6) forall X, Y : op("odd")(X) and op("odd")(Y) ==> op("str")(X Y) approx -op("str")(Y X) and op("str")(op("scomm")(1, 1, X, Y)) approx 0
@basis D.BO.1.4, D.BO.0.4, D.BT.3.3, D.BT.1.1
@math The supertrace is the trace against the grading matrix, it vanishes on the identity, and it is four on the grading matrix. It is cyclic on two even matrices and kills their commutator; it kills every even-odd product and every mixed graded commutator; and on two odd matrices it is antisymmetric while their graded anticommutator has zero supertrace.
@phys The grading makes the supertrace the trace of the graded matrix, and its cyclicity is the ordinary cyclic trace read block by block. The mixed products are off-diagonal and vanish, while two odd matrices close back into the diagonal blocks and exchange their signs.
@proof op("eta") := op("diag")(1, 1, -1, -1) ; op("str")(M) := M_(0 0) + M_(1 1) - M_(2 2) - M_(3 3) := op("Tr")(op("eta") M) | [D.BO.1.4, D.BT.3.3]
@proof op("str")(I_4) := 1 + 1 - 1 - 1 := 0 ; op("str")(op("eta")) := 1 + 1 - (-1) - (-1) := 4 | [D.BO.1.4, D.BT.1.1]
@proof op("even")(X) and op("even")(Y) ==> X Y = op("blk")(A B, C D) ; op("str")(op("blk")(A, B)) = op("Tr")(A) - op("Tr")(B) ; op("Tr")(A C) = op("Tr")(C A) | [D.BO.1.4, D.BO.0.4]
@proof op("even")(X) and op("odd")(Y) ==> X Y = op("off")(A B, C D) ; op("str")(op("off")(A, B)) = 0 | [D.BO.1.4, D.BO.0.4]
@proof op("odd")(X) and op("odd")(Y) ==> X Y = op("blk")(A, B) and Y X = op("blk")(B, A) ; op("str")(X Y) = -op("str")(Y X) ; op("str")(X Y + Y X) = 0 | [D.BO.1.4, D.BO.0.4]
@decl Qubiticks.BO1.T_BO_1_4_supertrace

-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO1

open Qubiticks.QB0

/-! ## D.BO.1.1 — the dark overflow and the Platonic dark densities -/

/-- The exact Pascal binomial by structural recursion on the first index. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- The k-th Pascal term of n Bernoulli trials with success share p. -/
def binomTerm (n k : Nat) (p : RatV3) : RatV3 :=
  qMul (qOfInt (chooseNat n k)) (qMul (QB2.qPow p k) (QB2.qPow (qSub qOne p) (n - k)))

/-- The admissible fraction: the sum of the first three Pascal terms and the
zero-th one, truncated at min 3 n. -/
def fAdm (n : Nat) (p : RatV3) : RatV3 :=
  QB1.qSum ((List.range (min 3 n + 1)).map (fun k => binomTerm n k p))

/-- The dark overflow probability of n trials with success share p. -/
def pDMinus (n : Nat) (p : RatV3) : RatV3 := qSub qOne (fAdm n p)

/-- The regular dark density of a representation of dimension V and degree deg. -/
def regDarkDensity (V deg : Nat) (p : RatV3) : RatV3 :=
  qMul (qOfInt (V * O deg)) (pDMinus deg p)

/-- The Platonic dark density of a polytope with m cells. -/
def polyDarkDensity (m : Nat) (p : RatV3) : RatV3 := regDarkDensity m 4 p

/-! ## D.BO.1.2 — the two-fluid vacuum and the ambient field -/

/-- The equation-of-state weight of the positive dark fluid. -/
def wDPlus : RatV3 := qNeg qOne

/-- The equation-of-state weight of the negative dark fluid. -/
def wDMinus : RatV3 := qZero

/-- The vacuum energy density of the two dark fluids. -/
def rhoVac (rhoDp rhoDm : RatV3) : RatV3 := qAdd rhoDp rhoDm

/-- The vacuum pressure: the positive fluid is stiff, the negative one is dust. -/
def pVac (rhoDp _ : RatV3) : RatV3 := qNeg rhoDp

/-- The positive-fluid fraction of the vacuum. -/
def xDPlus (rhoDp rhoVacInv : RatV3) : RatV3 := qMul rhoDp rhoVacInv

/-- The negative-fluid fraction of the vacuum. -/
def xDMinus (rhoDm rhoVacInv : RatV3) : RatV3 := qMul rhoDm rhoVacInv

/-- The effective equation-of-state weight of the two-fluid vacuum. -/
def wVac (rhoDp rhoVacInv : RatV3) : RatV3 := qNeg (xDPlus rhoDp rhoVacInv)

/-- The ambient field of the vacuum: the conformal factor times the bare pole. -/
def thetaStar (eps theta0 : RatV3) : RatV3 := qMul (QB1.omegaSq eps) theta0

/-! ## D.BO.1.3 — the mass-dimension ledger and the sector rank -/

/-- The half-integer mass dimension of the bare action field. -/
def dimH : RatV3 := qNeg qHalf

/-- The half-integer mass dimension of a length. -/
def dimL : RatV3 := qNeg qHalf

/-- The mass dimension of an area. -/
def dimArea : RatV3 := qNeg qOne

/-- The mass dimension of an energy. -/
def dimE : RatV3 := qHalf

/-- The mass dimension of the Newton coupling. -/
def dimGN : RatV3 := qNeg qOne

/-- The mass dimension of the squared curvature coupling. -/
def dimKappaSq : RatV3 := qNeg qOne

/-- The mass dimension of the curvature. -/
def dimCurv : RatV3 := qOne

/-- The mass dimension of the ambient field. -/
def dimTheta : RatV3 := qOne

/-- The mass dimension of the stress. -/
def dimStress : RatV3 := qTwo

/-- The mass dimension of the action. -/
def dimAction : RatV3 := qZero

/-- The mass dimension of the full field strength. -/
def dimFfull : RatV3 := qZero

/-- The mass dimension of the ambient pole. -/
def dimThetaStar : RatV3 := qZero

/-- The critical energy of a radius r and an inverse bare action. -/
def eCrit (r h0Inv : RatV3) : RatV3 := qMul qTwo (qMul r h0Inv)

/-- The real dimension of the special unitary algebra of order n. -/
def suDim (n : Nat) : Nat := n * n - 1

/-- The largest sector rank of the locked collection. -/
def maxSectorRank : Nat := 8

/-! ## D.BO.1.4 — the Z_2 grading, the supertrace and the graded commutator -/

/-- The Z_2 grading matrix of the four-by-four algebra: plus on the first two
directions and minus on the last two. -/
def gradingMat4 : Mat4 :=
  fun i j => if i = j then (if i.val < 2 then gOne else gNeg gOne) else gZero

/-- A block-diagonal (even) four-by-four matrix: the off-block entries vanish. -/
def IsEvenMat4 (X : Mat4) : Prop :=
  ∀ i j : Fin 4,
    ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)) → gEq (X i j) gZero

/-- A block-off-diagonal (odd) four-by-four matrix: the diagonal-block entries
vanish. -/
def IsOddMat4 (X : Mat4) : Prop :=
  ∀ i j : Fin 4,
    ((i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val)) → gEq (X i j) gZero

/-- The supertrace: the trace of the two positive blocks minus the trace of the
two negative blocks. -/
def str4 (M : Mat4) : GaussianRat :=
  gSub (gAdd (M 0 0) (M 1 1)) (gAdd (M 2 2) (M 3 3))

/-- The graded commutator of two matrices of given parities: commutator for two
even or mixed directions, anticommutator for two odd directions. -/
def superComm4 (oddX oddY : Bool) (X Y : Mat4) : Mat4 :=
  if oddX && oddY then mAdd (mMul X Y) (mMul Y X) else mSub (mMul X Y) (mMul Y X)

/-! ## T.BO.1.1 — the dark overflow, the admissible cutoff and the Platonic dark densities -/

/-- The overflow onset: beyond the third rung the overflow is the next power of
two minus sixteen and it is positive, with the five recorded values. -/
def T_BO_1_1_overflow_onset_stmt : Prop :=
  (∀ n, 4 ≤ n → O n = 2 ^ (n + 1) - 16 ∧ 0 < O n) ∧
  O 4 = C_q ∧ O 6 = 112 ∧ O 8 = 496 ∧ O 10 = 2032 ∧ O 12 = 8176

/-- The admissible cutoff: below the fourth rung the admissible fraction is one
and the dark overflow vanishes, and from the fourth rung on the overflow is
strictly positive for every share between zero and one. -/
def T_BO_1_1_adm_cutoff_stmt : Prop :=
  (∀ n, n ≤ 3 → ∀ p : RatV3, qEq (fAdm n p) qOne ∧ qEq (pDMinus n p) qZero) ∧
  (∀ n, 4 ≤ n → ∀ p : RatV3, qLt qZero p → qLe p qOne → qLt qZero (pDMinus n p))

/-- The admissible step: adding one trial removes exactly the fourth Pascal term
from the admissible fraction. -/
def T_BO_1_1_adm_step_stmt : Prop :=
  ∀ n, 3 ≤ n → ∀ p : RatV3,
    qEq (fAdm (n + 1) p)
      (qSub (fAdm n p)
        (qMul (qOfInt (chooseNat n 3))
          (qMul (QB2.qPow p 4) (QB2.qPow (qSub qOne p) (n - 3)))))

/-- The Platonic dark densities: every four-degree Platonic density is sixteen
times m times p to the fourth, the density at p = 0 vanishes, and the five
recorded regular densities at p = 1 and p = 1/2 take their exact values. -/
def T_BO_1_1_platonic_dark_stmt : Prop :=
  (∀ m : Nat, ∀ p : RatV3,
    qEq (polyDarkDensity m p) (qMul (qOfInt (16 * m)) (QB2.qPow p 4))) ∧
  (∀ V deg : Nat, qEq (regDarkDensity V deg qZero) qZero) ∧
  (qEq (regDarkDensity 4 6 qOne) (qOfInt 448) ∧
    qEq (regDarkDensity 8 6 qOne) (qOfInt 896) ∧
    qEq (regDarkDensity 6 8 qOne) (qOfInt 2976) ∧
    qEq (regDarkDensity 20 6 qOne) (qOfInt 2240) ∧
    qEq (regDarkDensity 12 10 qOne) (qOfInt 24384)) ∧
  (qEq (regDarkDensity 4 6 qHalf) (qOfInt 154) ∧
    qEq (regDarkDensity 8 6 qHalf) (qOfInt 308) ∧
    qEq (regDarkDensity 6 8 qHalf) ⟨15159, 8, by decide⟩ ∧
    qEq (regDarkDensity 20 6 qHalf) (qOfInt 770) ∧
    qEq (regDarkDensity 12 10 qHalf) (qOfInt 20193))

/-! ## T.BO.1.2 — the two-fluid vacuum and the ambient pole -/

/-- The two-fluid vacuum: the two weights differ, the fluid fractions sum to
one, the effective weight lies in the closed unit interval and is negative, its
two endpoints are the two dust and equipartition cases, and equipartition makes
the vacuum density twice the positive fluid. -/
def T_BO_1_2_two_fluid_stmt : Prop :=
  (¬ qEq wDPlus wDMinus) ∧
  (∀ rhoDp rhoDm rhoVacInv : RatV3,
    qLt qZero rhoDp → qLe qZero rhoDm →
    qEq (qMul (rhoVac rhoDp rhoDm) rhoVacInv) qOne →
    qEq (qAdd (xDPlus rhoDp rhoVacInv) (xDMinus rhoDm rhoVacInv)) qOne ∧
    qEq (qMul (pVac rhoDp rhoDm) rhoVacInv) (wVac rhoDp rhoVacInv) ∧
    qEq (wVac rhoDp rhoVacInv) (qAdd (qNeg qOne) (xDMinus rhoDm rhoVacInv)) ∧
    qLe (qNeg qOne) (wVac rhoDp rhoVacInv) ∧
    qLt (wVac rhoDp rhoVacInv) qZero ∧
    (qEq (wVac rhoDp rhoVacInv) (qNeg qOne) ↔ qEq rhoDm qZero) ∧
    (qEq (wVac rhoDp rhoVacInv) (qNeg qHalf) ↔ qEq rhoDm rhoDp) ∧
    (qEq (wVac rhoDp rhoVacInv) (qNeg qHalf) →
      qEq (rhoVac rhoDp rhoDm) (qMul qTwo rhoDp)))

/-- The ambient pole: at vanishing conformal charge the ambient field is the
bare pole, and over the first quarter the field stays between zero and the bare
pole, strictly inside for a strictly positive charge. -/
def T_BO_1_2_ambient_pole_stmt : Prop :=
  ∀ theta0 : RatV3, qLt qZero theta0 →
    qEq (thetaStar qZero theta0) theta0 ∧
    (∀ eps, qLe qZero eps → qLe eps qQuarter →
      qLe qZero (thetaStar eps theta0) ∧ qLe (thetaStar eps theta0) theta0) ∧
    (∀ eps, qLt qZero eps → qLt eps qQuarter →
      qLt qZero (thetaStar eps theta0) ∧ qLt (thetaStar eps theta0) theta0)

/-! ## T.BO.1.3 — the dimension ledger, scale invariance and locked exclusion -/

/-- The mass-dimension ledger: the Newton coupling is twice a half-dimension,
the area twice a length dimension, the ambient pole adds twice the half-dimension
to the ambient field, the stress is the ambient field minus the squared curvature
coupling and also minus four half-dimensions, the energy is minus the half
dimension, and the action and the full field strength are dimensionless. -/
def T_BO_1_3_dim_ledger_stmt : Prop :=
  qEq dimGN (qMul qTwo dimH) ∧
  qEq dimArea (qMul qTwo dimL) ∧
  qEq dimThetaStar (qAdd dimTheta (qMul qTwo dimH)) ∧
  qEq dimStress (qSub dimTheta dimKappaSq) ∧
  qEq dimStress (qMul (qNeg qFour) dimH) ∧
  qEq dimE (qNeg dimH) ∧
  qEq dimAction qZero ∧
  qEq dimFfull qZero ∧
  qEq dimCurv dimTheta ∧
  qEq dimCurv (qAdd dimKappaSq dimStress)

/-- The scale invariance of the Newton coupling and the critical energy under
the dilation by a scale and its inverse. -/
def T_BO_1_3_scale_inv_stmt : Prop :=
  ∀ lam lamInv h0 h0Inv l2inv r : RatV3,
    qEq (qMul lam lamInv) qOne →
    qEq (QB2.gNewton (qMul lam h0) l2inv)
        (qMul (qMul lam lam) (QB2.gNewton h0 l2inv)) ∧
    qEq (eCrit r (qMul lamInv h0Inv)) (qMul lamInv (eCrit r h0Inv))

/-- The locked-sector exclusion: the rank of the colour sector is the rank of
the order-three algebra, and every higher order has strictly larger rank and at
least fifteen. -/
def T_BO_1_3_locked_exclusion_stmt : Prop :=
  suDim 3 = maxSectorRank ∧
  (∀ n : Nat, 4 ≤ n → maxSectorRank < suDim n ∧ 15 ≤ suDim n)

/-! ## T.BO.1.4 — the Z_2-graded supertrace and its cyclicity -/

/-- The supertrace is the trace against the grading matrix, it vanishes on the
identity, it is four on the grading matrix, it is cyclic on two even matrices,
it kills the even-odd products and their graded commutators, and it is
antisymmetric on two odd matrices while the odd-odd graded commutator has zero
trace. -/
def T_BO_1_4_supertrace_stmt : Prop :=
  (∀ M : Mat4, gEq (str4 M) (tr4 (mMul gradingMat4 M))) ∧
  gEq (str4 I4) gZero ∧
  gEq (str4 gradingMat4) (gOfRat qFour) ∧
  (∀ X Y : Mat4, IsEvenMat4 X → IsEvenMat4 Y →
    gEq (str4 (mMul X Y)) (str4 (mMul Y X)) ∧
    gEq (str4 (superComm4 false false X Y)) gZero) ∧
  (∀ X Y : Mat4, IsEvenMat4 X → IsOddMat4 Y →
    gEq (str4 (mMul X Y)) gZero ∧
    gEq (str4 (mMul Y X)) gZero ∧
    gEq (str4 (superComm4 false true X Y)) gZero ∧
    gEq (str4 (superComm4 true false Y X)) gZero) ∧
  (∀ X Y : Mat4, IsOddMat4 X → IsOddMat4 Y →
    gEq (str4 (mMul X Y)) (gNeg (str4 (mMul Y X))) ∧
    gEq (str4 (superComm4 true true X Y)) gZero)

end BO1

end Qubiticks
