import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.0 — SPEC (definitions and statements only).

The first bosonic tier, and the first tier with no coarse graining left: colour is
an exact three-by-three symmetry over the Gaussian shares, the electromagnetic
edge is a signed flux on a chain, and the electroweak sector is a four-generator
Gram matrix whose photon and neutral vector are exact rational eigenvectors.  No
square root appears anywhere: the diagonal Gell-Mann generator is twice the
Cartan direction as an integer matrix, the Weinberg angle is never evaluated, and
the mass eigenvalues are read off exact shares.

  D.BO.0.1  the exact three-by-three colour algebra, the rational Gell-Mann
            basis and its brackets, the permutation copy of the symmetric group
            and the two explicit adjoint moves.
  D.BO.0.2  colour vectors, the meson pairing and the baryon determinant, the
            exact pairing count and the colour sealing indicator.
  D.BO.0.3  the signed edge flux and the chain charge, the Maxwell trace in four
            dimensions and the discrete conjugations of a chain datum.
  D.BO.0.4  the electroweak generators, the exact Gram matrix, its photon and
            neutral eigenvectors and the rational mass squares.

  T.BO.0.1  the permutation copy is faithful and closed, the Gell-Mann basis is
            trace orthogonal, the algebra splits as the sum of the colour algebra
            and its centre, the three commutators and the Cartan annihilation,
            and no generator survives an adjoint move.
  T.BO.0.2  the meson pairing and the baryon determinant are invariant, the
            pairing count is the seven recorded values, and sealing kills every
            open colour boundary.
  T.BO.0.3  the chain charge is quantised and telescopes, the Maxwell trace
            vanishes in four dimensions, and the discrete conjugations are
            involutions preserving the norm square.
  T.BO.0.4  the Gram matrix has the block form, it is symmetric and positive
            semidefinite, the photon is massless and the neutral vector is
            massive, and the Weinberg relation holds with a unit rho.

The tier is PROMOTED.  Every definition and every statement below is proved in
the BO.0 proof modules, and the eight Blueprint cards D.BO.0.1 through T.BO.0.4
carry the block lines, the card fields and the declaration lists.  Fourteen
statements, fourteen proofs, and the kernel footprint of every one of them is
propext and Quot.sound at most: no choice principle is used anywhere in the tier.

@block D.BO.0.1 | The Exact Colour Algebra and the Permutation Copy | Definition | Math
@stmt (1) op("Mat")_3 := op("Mat")_3(bb(Q)[i]) ; (2) I_3 := (delta_(i j))_(i j) ; op("Tr"_3)(A) := sum_(i = 0)^2 A_(i i) ; comm(A, B) := A B - B A ; op("Herm"_3)(A) <=> A^dagger = A ; op("Uni"_3)(U) <=> U^dagger U approx I_3 and U U^dagger approx I_3 ; (3) det(M) := M_(0 0)(M_(1 1) M_(2 2) - M_(1 2) M_(2 1)) - M_(0 1)(M_(1 0) M_(2 2) - M_(1 2) M_(2 0)) + M_(0 2)(M_(1 0) M_(2 1) - M_(1 1) M_(2 0)) ; (4) op("SU")(3)(U) <=> op("Uni"_3)(U) and det(U) approx 1 ; op("alg")(3)(X) <=> op("Herm"_3)(X) and op("Tr"_3)(X) approx 0 ; (5) op("perm")(0) := (0, 1, 2) ; op("perm")(1) := (1, 0, 2) ; op("perm")(2) := (2, 1, 0) ; op("perm")(3) := (0, 2, 1) ; op("perm")(4) := (1, 2, 0) ; op("perm")(5) := (2, 0, 1) ; op("sgn")(p) := -1 (p = 1 or p = 2 or p = 3) ; op("sgn")(p) := 1 (else) ; P(p) := (delta_(i, op("perm")(p)(j)))_(i j) ; op("order")(S_3) := 6 ; (6) lambda_0 := P_(0 1) + P_(1 0) ; lambda_1 := -i P_(0 1) + i P_(1 0) ; lambda_2 := P_(0 0) - P_(1 1) ; lambda_3 := P_(0 2) + P_(2 0) ; lambda_4 := -i P_(0 2) + i P_(2 0) ; lambda_5 := P_(1 2) + P_(2 1) ; lambda_6 := -i P_(1 2) + i P_(2 1) ; lambda_7 := P_(0 0) + P_(1 1) - 2 P_(2 2) ; op("norm")(a) := 6 (a = 7) ; op("norm")(a) := 2 (else) ; (7) op("bracket")(X, Y) := (-i)(X Y - Y X) ; op("comb")(c) := sum_(a = 0)^7 c_a lambda_a ; u3(c_0, c) := c_0 I_3 + op("comb")(c) ; op("dim")(u3) := 9 ; op("dim")(su3) := 8 ; (8) U_2 := P_(0 1) - P_(1 0) + P_(2 2) ; U_5 := P_(0 2) + P_(1 1) - P_(2 0) ; op("ad")(U, X) := U X U^dagger
@type op("Mat")_3 := op("Mat")_3(bb(Q)[i]) ; op("Tr"_3), det : op("Mat")_3 -> bb(Q)[i] ; comm, op("bracket"), op("ad") : op("Mat")_3 times op("Mat")_3 -> op("Mat")_3 ; op("SU")(3), op("alg")(3), op("Herm"_3), op("Uni"_3) : op("Mat")_3 -> bb(P) ; op("perm") : [6] -> [3] -> [3] ; op("sgn") : [6] -> bb(Q) ; P : [6] -> op("Mat")_3 ; lambda : [8] -> op("Mat")_3 ; op("comb") : ([8] -> bb(Q)) -> op("Mat")_3 ; u3 : bb(Q) times ([8] -> bb(Q)) -> op("Mat")_3 ; op("norm") : [8] -> bb(Q) ; U_2, U_5 : op("Mat")_3 ; 9, 8, 6 : NN
@semantics (1) op("Mat")_3 := op("Mat")_3(bb(Q)[i]) ; (2) I_3 := (delta_(i j))_(i j) ; op("Tr"_3)(A) := sum_(i = 0)^2 A_(i i) ; comm(A, B) := A B - B A ; op("Herm"_3)(A) <=> A^dagger = A ; op("Uni"_3)(U) <=> U^dagger U approx I_3 and U U^dagger approx I_3 ; (3) det(M) := M_(0 0)(M_(1 1) M_(2 2) - M_(1 2) M_(2 1)) - M_(0 1)(M_(1 0) M_(2 2) - M_(1 2) M_(2 0)) + M_(0 2)(M_(1 0) M_(2 1) - M_(1 1) M_(2 0)) ; (4) op("SU")(3)(U) <=> op("Uni"_3)(U) and det(U) approx 1 ; op("alg")(3)(X) <=> op("Herm"_3)(X) and op("Tr"_3)(X) approx 0 ; (5) op("perm")(0) := (0, 1, 2) ; op("perm")(1) := (1, 0, 2) ; op("perm")(2) := (2, 1, 0) ; op("perm")(3) := (0, 2, 1) ; op("perm")(4) := (1, 2, 0) ; op("perm")(5) := (2, 0, 1) ; op("sgn")(p) := -1 (p = 1 or p = 2 or p = 3) ; op("sgn")(p) := 1 (else) ; P(p) := (delta_(i, op("perm")(p)(j)))_(i j) ; op("order")(S_3) := 6 ; (6) lambda_0 := P_(0 1) + P_(1 0) ; lambda_1 := -i P_(0 1) + i P_(1 0) ; lambda_2 := P_(0 0) - P_(1 1) ; lambda_3 := P_(0 2) + P_(2 0) ; lambda_4 := -i P_(0 2) + i P_(2 0) ; lambda_5 := P_(1 2) + P_(2 1) ; lambda_6 := -i P_(1 2) + i P_(2 1) ; lambda_7 := P_(0 0) + P_(1 1) - 2 P_(2 2) ; op("norm")(a) := 6 (a = 7) ; op("norm")(a) := 2 (else) ; (7) op("bracket")(X, Y) := (-i)(X Y - Y X) ; op("comb")(c) := sum_(a = 0)^7 c_a lambda_a ; u3(c_0, c) := c_0 I_3 + op("comb")(c) ; op("dim")(u3) := 9 ; op("dim")(su3) := 8 ; (8) U_2 := P_(0 1) - P_(1 0) + P_(2 2) ; U_5 := P_(0 2) + P_(1 1) - P_(2 0) ; op("ad")(U, X) := U X U^dagger
@basis D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The first bosonic block is the exact three-by-three algebra over the Gaussian shares: the trace, the commutator, the Hermiticity test, the unitarity test, the adjoint action and the six-term Leibniz determinant. The permutation copy puts the symmetric group of order six into three-by-three matrices through the six explicit index permutations and their signs, so the order and the sign of every element are finite. The rational Gell-Mann basis writes the eight colour directions over the Gaussian shares: the seven off-Cartan directions are the off-diagonal pairs with unit and imaginary couplings, the Cartan direction is the diagonal matrix with entries one, one and minus two, and the first two off-Cartan directions are combined into the last diagonal one. The colour combinations take eight rational coefficients and the full algebra adds one central coefficient on the identity; the dimensions are recorded as eight and nine. The bracket is minus the imaginary unit times the commutator, which is the real bracket of the Hermitian directions, and the two explicit group elements are the quarter turns in the first pair and across the first and third directions.
@phys Colour is a threefold symmetry exact over the Gaussian shares, with no square root and no measurement: the eight traceless directions are the colour generators and the ninth is the centre. The permutation copy is the discrete symmetry that keeps the colour index addressed, and the two quarter turns are the first explicit adjoint moves that no direction survives.
@decl Qubiticks.BO0.gsumL
@decl Qubiticks.BO0.qsumL
@decl Qubiticks.BO0.gsumF3
@decl Qubiticks.BO0.gsumF2
@decl Qubiticks.BO0.qsumF4
@decl Qubiticks.BO0.qsumF44
@decl Qubiticks.BO0.Mat3
@decl Qubiticks.BO0.I3
@decl Qubiticks.BO0.tr3
@decl Qubiticks.BO0.comm3
@decl Qubiticks.BO0.IsHerm3
@decl Qubiticks.BO0.IsUnitary3
@decl Qubiticks.BO0.m3
@decl Qubiticks.BO0.det3
@decl Qubiticks.BO0.IsSU3
@decl Qubiticks.BO0.IsSU3Alg
@decl Qubiticks.BO0.perm3
@decl Qubiticks.BO0.permSign3
@decl Qubiticks.BO0.permMat3
@decl Qubiticks.BO0.s3Order
@decl Qubiticks.BO0.gm8
@decl Qubiticks.BO0.gmNorm
@decl Qubiticks.BO0.su3Bracket
@decl Qubiticks.BO0.su3Comb
@decl Qubiticks.BO0.u3Comb
@decl Qubiticks.BO0.u3Dim
@decl Qubiticks.BO0.su3Dim
@decl Qubiticks.BO0.U2_col
@decl Qubiticks.BO0.U5_col
@decl Qubiticks.BO0.ad3

@block D.BO.0.2 | Colour Vectors, the Pairing, the Baryon Determinant and Sealing | Definition | Math
@stmt (1) op("Col") := [3] -> bb(Q)[i] ; (2) op("act")(U, q)(i) := sum_(j = 0)^2 U_(i j) q_j ; op("dual")(U, r)(i) := sum_(j = 0)^2 r_j (U_(i j))^* ; (3) op("meson")(r, q) := sum_(i = 0)^2 r_i q_i ; op("baryon")(q_1, q_2, q_3) := sum_(sigma in S_3) op("sgn")(sigma) q_1(sigma(0)) q_2(sigma(1)) q_3(sigma(2)) ; (4) N(0) := 1 ; N(1) := 0 ; N(2) := 1 ; N(n + 3) := (n + 2) N(n + 1) + (((n + 2)(n + 1))/2) N(n) ; (5) op("seal")(k) := 1 (k = 0) ; op("seal")(k) := 0 (else) ; op("sealed")(k, F) := op("seal")(k) F
@type op("Col") := [3] -> bb(Q)[i] ; op("act"), op("dual") : op("Mat")_3 times op("Col") -> op("Col") ; op("meson") : op("Col") times op("Col") -> bb(Q)[i] ; op("baryon") : op("Col") times op("Col") times op("Col") -> bb(Q)[i] ; N : NN -> NN ; op("seal") : NN -> NN ; op("sealed") : NN times op("Mat")_3 -> op("Mat")_3
@semantics (1) op("Col") := [3] -> bb(Q)[i] ; (2) op("act")(U, q)(i) := sum_(j = 0)^2 U_(i j) q_j ; op("dual")(U, r)(i) := sum_(j = 0)^2 r_j (U_(i j))^* ; (3) op("meson")(r, q) := sum_(i = 0)^2 r_i q_i ; op("baryon")(q_1, q_2, q_3) := sum_(sigma in S_3) op("sgn")(sigma) q_1(sigma(0)) q_2(sigma(1)) q_3(sigma(2)) ; (4) N(0) := 1 ; N(1) := 0 ; N(2) := 1 ; N(n + 3) := (n + 2) N(n + 1) + (((n + 2)(n + 1))/2) N(n) ; (5) op("seal")(k) := 1 (k = 0) ; op("seal")(k) := 0 (else) ; op("sealed")(k, F) := op("seal")(k) F
@basis D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The colour vector is a triple of Gaussian shares and the colour group acts on it through the three-by-three matrix, with the dual action using the conjugate entries so that the pairing of a dual vector with a vector is invariant. The baryon invariant is the exact determinant of the three colour vectors read as columns, which is the finite sum over the six permutations with their signs. The pairing count is a recursion on three steps that starts from the three values one, zero and one, and every later value combines the previous two with the triangular coefficient. The sealing indicator is one exactly at a closed colour boundary and zero otherwise, and the strong operator of a boundary is scaled by it.
@phys A meson is a colour vector paired with its dual and a baryon is three colour vectors in a determinant: the first is invariant by unitarity of the group action and the second by the determinant law. The pairing count counts the singlet words of a given length, and sealing says that an open colour boundary carries no strong operator at all.
@decl Qubiticks.BO0.ColVec
@decl Qubiticks.BO0.mat3Vec
@decl Qubiticks.BO0.dualMat3Vec
@decl Qubiticks.BO0.baryon3
@decl Qubiticks.BO0.meson3
@decl Qubiticks.BO0.pairCount
@decl Qubiticks.BO0.sealInd
@decl Qubiticks.BO0.sealedStrong

@block D.BO.0.3 | The Signed Edge Flux, the Maxwell Trace and Discrete Conjugations | Definition | Math
@stmt (1) op("Sign") := bb(Q) ; op("isSign")(s) <=> s approx 1 or s approx -1 ; (2) op("vflux")(s_(op("out")), s_(op("in"))) := (s_(op("out")) - s_(op("in")))/2 ; op("charge")(s_0, s_1) := (s_0 - s_1)/2 ; (3) op("fluxsum")(L) := sum_(j = 0)^(abs(L) - 2) op("vflux")(L_(j + 1), L_j) ; (4) op("fsq")(F) := sum_(alpha = 0)^3 sum_(beta = 0)^3 eta_alpha eta_beta F_(alpha beta) F_(alpha beta) ; (5) op("stress")(F, mu) := sum_(rho = 0)^3 eta_rho F_(mu rho) F_(mu rho) ; op("mstress")(F, mu) := op("stress")(F, mu) - (1/4) eta_mu op("fsq")(F) ; op("mtrace")(F) := sum_(mu = 0)^3 eta_mu op("mstress")(F, mu) ; (6) op("ChainDatum") := { op("edges") : NN, op("winding") : ZZ, op("weight") : bb(Q)[i] } ; (7) op("signNat")(k) := 1 (k mod 2 = 0) ; op("signNat")(k) := -1 (else) ; op("signInt")(w) := 1 (w mod 2 = 0) ; op("signInt")(w) := -1 (else) ; (8) op("c")(d) := { d_(op("edges")), d_(op("winding")), op("signNat")(d_(op("edges"))) d_(op("weight")) } ; op("p")(d) := { d_(op("edges")), d_(op("winding")), op("signInt")(d_(op("winding"))) (d_(op("weight")))^* } ; op("rev")(d) := { d_(op("edges")), d_(op("winding")), (d_(op("weight")))^* } ; op("cpt")(d) := op("c")(op("p")(op("rev")(d))) ; (9) op("nrm")(z) := (op("Re")(z))^2 + (op("Im")(z))^2
@type op("Sign") := bb(Q) ; op("isSign") : bb(Q) -> bb(P) ; op("vflux"), op("charge") : bb(Q) times bb(Q) -> bb(Q) ; op("fluxsum") : [bb(Q)] -> bb(Q) ; op("fsq") : ([4] times [4] -> bb(Q)) -> bb(Q) ; op("stress"), op("mstress") : ([4] times [4] -> bb(Q)) times [4] -> bb(Q) ; op("mtrace") : ([4] times [4] -> bb(Q)) -> bb(Q) ; op("ChainDatum") := { op("edges") : NN, op("winding") : ZZ, op("weight") : bb(Q)[i] } ; op("signNat") : NN -> bb(Q) ; op("signInt") : ZZ -> bb(Q) ; op("c"), op("p"), op("rev"), op("cpt") : op("ChainDatum") -> op("ChainDatum") ; op("nrm") : bb(Q)[i] -> bb(Q)
@semantics (1) op("Sign") := bb(Q) ; op("isSign")(s) <=> s approx 1 or s approx -1 ; (2) op("vflux")(s_(op("out")), s_(op("in"))) := (s_(op("out")) - s_(op("in")))/2 ; op("charge")(s_0, s_1) := (s_0 - s_1)/2 ; (3) op("fluxsum")(L) := sum_(j = 0)^(abs(L) - 2) op("vflux")(L_(j + 1), L_j) ; (4) op("fsq")(F) := sum_(alpha = 0)^3 sum_(beta = 0)^3 eta_alpha eta_beta F_(alpha beta) F_(alpha beta) ; (5) op("stress")(F, mu) := sum_(rho = 0)^3 eta_rho F_(mu rho) F_(mu rho) ; op("mstress")(F, mu) := op("stress")(F, mu) - (1/4) eta_mu op("fsq")(F) ; op("mtrace")(F) := sum_(mu = 0)^3 eta_mu op("mstress")(F, mu) ; (6) op("ChainDatum") := { op("edges") : NN, op("winding") : ZZ, op("weight") : bb(Q)[i] } ; (7) op("signNat")(k) := 1 (k mod 2 = 0) ; op("signNat")(k) := -1 (else) ; op("signInt")(w) := 1 (w mod 2 = 0) ; op("signInt")(w) := -1 (else) ; (8) op("c")(d) := { d_(op("edges")), d_(op("winding")), op("signNat")(d_(op("edges"))) d_(op("weight")) } ; op("p")(d) := { d_(op("edges")), d_(op("winding")), op("signInt")(d_(op("winding"))) (d_(op("weight")))^* } ; op("rev")(d) := { d_(op("edges")), d_(op("winding")), (d_(op("weight")))^* } ; op("cpt")(d) := op("c")(op("p")(op("rev")(d))) ; (9) op("nrm")(z) := (op("Re")(z))^2 + (op("Im")(z))^2
@basis D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The electromagnetic edge is a signed edge: a sign is plus or minus the unit share, and the flux across two adjacent signs is half their difference while the charge between two signs is the same half difference of the endpoints. The flux sum of a chain adds the adjacent edge fluxes, which telescopes to minus the endpoint charge. The four-dimensional field strength enters through the signature weights on both indices; the diagonal stress is the single-index contraction minus a quarter of the signature weight times the squared field strength, and the Maxwell trace contracts that diagonal with the signature weights. A chain datum carries an edge count, an integer winding and a Gaussian weight; charge conjugation multiplies the weight by the parity of the edge count, parity conjugation multiplies it by the parity of the winding and conjugates it, reversal conjugates it, and the combined conjugation composes the three. The squared Gaussian norm is the sum of the squares of the real and imaginary shares.
@phys The electric charge of a chain lives on its edges: the flux between two edge signs is a half difference, and a closed chain carries no charge because the sum telescopes. The Maxwell stress is traceless in four dimensions, which is why no field strength can carry a scalar weight in the stress trace. The discrete conjugations are exact parity operations on the Gaussian weight of a datum: charge, parity and reversal commute pairwise and square to the identity, and their combination leaves the norm square unchanged.
@decl Qubiticks.BO0.SignBit
@decl Qubiticks.BO0.IsSign
@decl Qubiticks.BO0.vFlux
@decl Qubiticks.BO0.chainCharge
@decl Qubiticks.BO0.chainFluxSum
@decl Qubiticks.BO0.fSq
@decl Qubiticks.BO0.stressTerm
@decl Qubiticks.BO0.maxwellStressDiag
@decl Qubiticks.BO0.maxwellTrace
@decl Qubiticks.BO0.ChainData
@decl Qubiticks.BO0.signPowNat
@decl Qubiticks.BO0.signPowInt
@decl Qubiticks.BO0.cOp
@decl Qubiticks.BO0.pOp
@decl Qubiticks.BO0.revOp
@decl Qubiticks.BO0.cptOp
@decl Qubiticks.BO0.gNormSq

@block D.BO.0.4 | The Electroweak Sector, the Gram Matrix and the Mass Squares | Definition | Math
@stmt (1) op("vac") := (0, 1) ; op("mat2")(M, v)(i) := sum_(j = 0)^1 M_(i j) v_j ; (2) op("gen")(g, g', 0) := (g/2) sigma_1 ; op("gen")(g, g', 1) := (g/2) sigma_2 ; op("gen")(g, g', 2) := (g/2) sigma_3 ; op("gen")(g, g', 3) := (g'/2) sigma_0 ; (3) op("inner")(r, s) := sum_(i = 0)^1 (r_i)^* s_i ; op("act")(g, g', a) := op("gen")(g, g', a) op("vac") ; (4) op("Gram")(mu^2, g, g')(a, b) := mu^2 op("Re")(op("inner")(op("act")(g, g', a), op("act")(g, g', b))) ; (5) op("block")(mu^2, g, g')(a, b) := (mu^2 (g')^2)/4 (a = 3 and b = 3) ; op("block")(mu^2, g, g')(a, b) := -((mu^2 g g')/4) (a = 3 and b = 2 or a = 2 and b = 3) ; op("block")(mu^2, g, g')(a, b) := (mu^2 g^2)/4 (a = b and a < 3) ; op("block")(mu^2, g, g')(a, b) := 0 (else) ; (6) op("photon")(g, g')(a) := g' (a = 2) ; op("photon")(g, g')(a) := g (a = 3) ; op("photon")(g, g')(a) := 0 (else) ; op("zboson")(g, g')(a) := g (a = 2) ; op("zboson")(g, g')(a) := -g' (a = 3) ; op("zboson")(g, g')(a) := 0 (else) ; (7) op("mW2")(mu^2, g) := (mu^2 g^2)/4 ; op("mZ2")(mu^2, g, g') := (mu^2 (g^2 + (g')^2))/4 ; (8) op("emCharge") := (1/2)(sigma_3 + sigma_0) ; op("nPol")(1) := 2 ; op("nPol")(0) := 3 ; (9) op("matVec")(M, v)(a) := sum_(b = 0)^3 M_(a b) v_b ; op("quad")(M, v) := sum_(a = 0)^3 sum_(b = 0)^3 v_a M_(a b) v_b
@type op("vac") : [2] -> bb(Q)[i] ; op("mat2") : op("Mat")_2 times ([2] -> bb(Q)[i]) -> [2] -> bb(Q)[i] ; op("gen") : bb(Q) times bb(Q) times [4] -> op("Mat")_2 ; op("inner") : ([2] -> bb(Q)[i]) times ([2] -> bb(Q)[i]) -> bb(Q)[i] ; op("act") : bb(Q) times bb(Q) times [4] -> [2] -> bb(Q)[i] ; op("Gram"), op("block") : bb(Q) times bb(Q) times bb(Q) -> [4] times [4] -> bb(Q) ; op("photon"), op("zboson") : bb(Q) times bb(Q) -> [4] -> bb(Q) ; op("mW2") : bb(Q) times bb(Q) -> bb(Q) ; op("mZ2") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("emCharge") : op("Mat")_2 ; op("nPol") : bb(B) -> NN ; op("matVec") : ([4] times [4] -> bb(Q)) times ([4] -> bb(Q)) -> [4] -> bb(Q) ; op("quad") : ([4] times [4] -> bb(Q)) times ([4] -> bb(Q)) -> bb(Q)
@semantics (1) op("vac") := (0, 1) ; op("mat2")(M, v)(i) := sum_(j = 0)^1 M_(i j) v_j ; (2) op("gen")(g, g', 0) := (g/2) sigma_1 ; op("gen")(g, g', 1) := (g/2) sigma_2 ; op("gen")(g, g', 2) := (g/2) sigma_3 ; op("gen")(g, g', 3) := (g'/2) sigma_0 ; (3) op("inner")(r, s) := sum_(i = 0)^1 (r_i)^* s_i ; op("act")(g, g', a) := op("gen")(g, g', a) op("vac") ; (4) op("Gram")(mu^2, g, g')(a, b) := mu^2 op("Re")(op("inner")(op("act")(g, g', a), op("act")(g, g', b))) ; (5) op("block")(mu^2, g, g')(a, b) := (mu^2 (g')^2)/4 (a = 3 and b = 3) ; op("block")(mu^2, g, g')(a, b) := -((mu^2 g g')/4) (a = 3 and b = 2 or a = 2 and b = 3) ; op("block")(mu^2, g, g')(a, b) := (mu^2 g^2)/4 (a = b and a < 3) ; op("block")(mu^2, g, g')(a, b) := 0 (else) ; (6) op("photon")(g, g')(a) := g' (a = 2) ; op("photon")(g, g')(a) := g (a = 3) ; op("photon")(g, g')(a) := 0 (else) ; op("zboson")(g, g')(a) := g (a = 2) ; op("zboson")(g, g')(a) := -g' (a = 3) ; op("zboson")(g, g')(a) := 0 (else) ; (7) op("mW2")(mu^2, g) := (mu^2 g^2)/4 ; op("mZ2")(mu^2, g, g') := (mu^2 (g^2 + (g')^2))/4 ; (8) op("emCharge") := (1/2)(sigma_3 + sigma_0) ; op("nPol")(1) := 2 ; op("nPol")(0) := 3 ; (9) op("matVec")(M, v)(a) := sum_(b = 0)^3 M_(a b) v_b ; op("quad")(M, v) := sum_(a = 0)^3 sum_(b = 0)^3 v_a M_(a b) v_b
@basis D.BT.3.3, D.QB.0.4, D.BT.1.1
@math The electroweak sector is a two-dimensional block over the Gaussian shares. Four generators act on the aligned vacuum: three are half the coupling times the three Pauli matrices and the fourth is half the other coupling times the identity. The Gram matrix is the squared mass scale times the real part of the Hermitian pairing of the generator images, and its block form puts the squared charged mass on the first three diagonal slots, the squared neutral coupling on the last diagonal slot and the negative mixed coupling on the two off-diagonal corners. The photon direction carries the two couplings on the two last slots and the neutral direction the exchanged couplings, so the mass squares are a quarter of the squared scale times the squared coupling for the charged vector and a quarter of the squared scale times the sum of the two coupling squares for the neutral one. The charge matrix is half the sum of the third Pauli matrix and the identity, and the polarisation count is two for a massless vector and three for a massive one. The action on a four-component rational vector and its quadratic form close the block.
@phys The four electroweak generators are the three weak directions and the hypercharge direction, all acting on a two-component vacuum aligned on the lower slot. The Gram matrix is what the vacuum sees of those generators, and its block form is why the photon is massless and the neutral vector is heavy: the photon is the orthogonal direction to the neutral coupling. The Weinberg relation with a unit rho and the charge annihilation of the vacuum are the two exact checks the next theorem block reads, and the polarisation counts are the two readings of a massless and a massive vector.
@decl Qubiticks.BO0.vacVec2
@decl Qubiticks.BO0.mat2Vec
@decl Qubiticks.BO0.ewGen
@decl Qubiticks.BO0.inner2
@decl Qubiticks.BO0.ewAct
@decl Qubiticks.BO0.ewGram
@decl Qubiticks.BO0.ewBlock
@decl Qubiticks.BO0.photonVec
@decl Qubiticks.BO0.zBosonVec
@decl Qubiticks.BO0.mWSq
@decl Qubiticks.BO0.mZSq
@decl Qubiticks.BO0.emChargeMat2
@decl Qubiticks.BO0.nPol
@decl Qubiticks.BO0.matVec4
@decl Qubiticks.BO0.quadForm4

@block T.BO.0.1 | The Colour Algebra, the Permutation Copy and the Adjoint Moves | Theorem | Math
@stmt (1) forall p : op("Uni"_3)(P(p)) and (P(p) approx I_3 <=> p = 0) ; forall p, q : exists r : P(p) P(q) approx P(r) ; forall p : det(P(p)) approx op("sgn")(p) ; op("order")(S_3) = 6 ; (2) forall a : op("Herm"_3)(lambda_a) and op("Tr"_3)(lambda_a) approx 0 ; forall a, b : op("Tr"_3)(lambda_a lambda_b) approx op("norm")(a) (a = b) ; op("Tr"_3)(lambda_a lambda_b) approx 0 (a != b) ; (3) forall X : op("Herm"_3)(X) ==> exists c_0, c : X approx u3(c_0, c) ; u3(c_0, c) approx 0 ==> c_0 approx 0 and forall a : c_a approx 0 ; 9 = 8 + 1 and 8 = 8 ; (4) op("bracket")(lambda_0, lambda_1) approx 2 lambda_2 ; op("bracket")(lambda_3, lambda_4) approx lambda_2 + lambda_7 ; op("bracket")(lambda_5, lambda_6) approx lambda_7 - lambda_2 ; forall a < 3 : op("bracket")(lambda_7, lambda_a) approx 0 ; (5) op("SU")(3)(U_2) and op("SU")(3)(U_5) ; forall a : (not exists c : op("ad")(U_2, lambda_a) approx c lambda_a) or (not exists c : op("ad")(U_5, lambda_a) approx c lambda_a) ; (6) op("familyTransferTrace") = 3 and op("dimFamilyCarrier") = 9 and op("dimFamilyCarrier") = op("u3Dim") and op("dimFamilyCarrier") = 3 * 3
@basis D.BO.0.1, D.QB.2.4, D.BT.3.3, D.BT.1.1
@math The permutation copy is a faithful unitary copy of the six permutations, closed under products, with determinant equal to the permutation sign, and the identity is the only permutation whose matrix is the identity. The Gell-Mann basis is Hermitian and traceless, and its trace table is diagonal with norm two on the seven off-Cartan directions and norm six on the Cartan direction. The Hermitian algebra splits as a unique rational combination of the eight colour directions and one central identity term, the coefficients are independent, and the dimensions are nine and eight. The three recorded commutators hold exactly, and the Cartan direction annihilates the first three directions. Both explicit moves are in the special unitary group, and no colour generator is fixed up to a rational multiple by both of them at once.
@phys The permutation copy is the discrete action on colour, exact and faithful. The Gell-Mann basis is an orthogonal frame of the colour algebra, so every colour matrix is a unique rational linear combination of the eight directions plus the centre. The two quarter turns are the adjoint moves that break every direction: no generator survives both, which is why the adjoint action is nontrivial on the whole colour algebra.
@proof op("perm")(p) : [3] -> [3] ; P(p)_(i j) = delta_(i, op("perm")(p)(j)) ; P(p) P(q) = P(op("compose")(p, q)) ; det(P(p)) = op("sgn")(p) | [D.BO.0.1, D.BT.3.3]
@proof lambda_a^dagger = lambda_a ; op("Tr"_3)(lambda_a) = 0 ; op("Tr"_3)(lambda_a lambda_b) = op("norm")(a) delta_(a b) (forall k : k in [0, 1, 2] ==> lambda_k lambda_k != 0) | [D.BO.0.1, D.BT.3.3]
@proof X = c_0 I_3 + sum_(a = 0)^7 c_a lambda_a ; c_0 = (1/3) op("Tr"_3)(X) ; c_a = (1/op("norm")(a)) op("Tr"_3)(lambda_a X) ; op("comb")(c) = 0 ==> c = 0 | [D.BO.0.1, D.BT.3.3]
@proof (-i)(lambda_0 lambda_1 - lambda_1 lambda_0) = 2 lambda_2 ; (-i)(lambda_3 lambda_4 - lambda_4 lambda_3) = lambda_2 + lambda_7 ; (-i)(lambda_5 lambda_6 - lambda_6 lambda_5) = lambda_7 - lambda_2 ; (-i)(lambda_7 lambda_a - lambda_a lambda_7) = 0 (a = 0, 1, 2) | [D.BO.0.1, D.BT.1.1]
@proof op("SU")(3)(U_2) ; op("SU")(3)(U_5) ; (forall a : op("ad")(U_2, lambda_a) != mu lambda_a) or (forall a : op("ad")(U_5, lambda_a) != mu lambda_a) | [D.BO.0.1, D.BT.1.1]
@proof op("familyTransferTrace") = 3 ; op("dimFamilyCarrier") = 3 * 3 ; 9 = op("u3Dim") | [D.QB.2.4, D.BO.0.1]
@decl Qubiticks.BO0.T_BO_0_1_s3_faithful
@decl Qubiticks.BO0.T_BO_0_1_gm_orth
@decl Qubiticks.BO0.T_BO_0_1_u3_split
@decl Qubiticks.BO0.T_BO_0_1_su3_brackets
@decl Qubiticks.BO0.T_BO_0_1_adjoint_moves
@decl Qubiticks.BO0.T_BO_0_1_family_carrier_bridge

@block T.BO.0.2 | Colour Invariants, the Pairing Count and Sealing | Theorem | Math
@stmt (1) forall U : op("SU")(3)(U) ==> forall r, q : op("meson")(op("dual")(U, r), op("act")(U, q)) approx op("meson")(r, q) ; forall q_1, q_2, q_3 : op("baryon")(op("act")(U, q_1), op("act")(U, q_2), op("act")(U, q_3)) approx op("baryon")(q_1, q_2, q_3) ; (2) N(1) = 0 and N(2) = 1 and N(3) = 1 and N(4) = 3 and N(5) = 10 and N(6) = 25 and N(7) = 105 ; (3) forall k, F : k != 0 ==> op("sealed")(k, F) approx 0 ; forall F : op("sealed")(0, F) approx F
@basis D.BO.0.2, D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The meson pairing of a dual colour vector with an acted vector is invariant under the special unitary group, and the baryon determinant of three acted colour vectors is invariant as well: the first uses the conjugate unitarity of the action and the second the multiplicativity of the determinant. The pairing count takes the seven values zero, one, one, three, ten, twenty-five and one hundred five at the seven lengths one through seven, read from the three-step recursion. Sealing kills the strong operator of an open colour boundary and leaves the operator of a closed boundary unchanged.
@phys Colour invariants are what a colour singlet can hold: a meson is a pairing and a baryon is a determinant, and both are unchanged by a colour rotation. The pairing count lists how many singlet words occur at each word length, and sealing says that an open colour boundary cannot transmit the strong operator.
@proof op("dual")(U, r)(i) = sum_(j = 0)^2 r_j (U_(i j))^* ; U^dagger U = I_3 ==> sum_(i = 0)^2 op("dual")(U, r)(i) op("act")(U, q)(i) = op("meson")(r, q) | [D.BO.0.2, D.BO.0.1, D.BT.3.3]
@proof op("baryon")(q_1, q_2, q_3) = det(q_1, q_2, q_3) ; op("act")(U, q) = U q ; det(U) = 1 ; det(U B) = det(U) det(B) | [D.BO.0.2, D.BO.0.1, D.BT.3.3]
@proof N(3) = 1 ; N(4) = 3 ; N(5) = 10 ; N(6) = 25 ; N(7) = 105 | [D.BO.0.2, D.BT.1.1]
@proof k != 0 ==> op("seal")(k) := 0 ==> op("sealed")(k, F) := 0 ; op("seal")(0) := 1 ==> op("sealed")(0, F) := F | [D.BO.0.2, D.BT.1.1]
@decl Qubiticks.BO0.T_BO_0_2_invariants
@decl Qubiticks.BO0.T_BO_0_2_pair_counts
@decl Qubiticks.BO0.T_BO_0_2_sealing

@block T.BO.0.3 | Quantised Charge, the Maxwell Trace and Discrete Conjugations | Theorem | Math
@stmt (1) forall s_0, s_1 : op("isSign")(s_0) and op("isSign")(s_1) ==> op("charge")(s_0, s_1) approx -1 or op("charge")(s_0, s_1) approx 0 or op("charge")(s_0, s_1) approx 1 ; forall s_0, s_(op("end")), L : op("fluxsum")(op("cat")([s_0], op("cat")(L, [s_(op("end"))]))) approx -op("charge")(s_0, s_(op("end"))) ; forall s : op("charge")(s, s) approx 0 ; (2) forall F : op("mtrace")(F) approx 0 ; (3) forall d : (op("c")(op("c")(d)))_(op("weight")) approx d_(op("weight")) and (op("p")(op("p")(d)))_(op("weight")) approx d_(op("weight")) and (op("rev")(op("rev")(d)))_(op("weight")) approx d_(op("weight")) and (op("cpt")(op("cpt")(d)))_(op("weight")) approx d_(op("weight")) and (op("c")(op("p")(d)))_(op("weight")) approx (op("p")(op("c")(d)))_(op("weight")) and (op("c")(op("rev")(d)))_(op("weight")) approx (op("rev")(op("c")(d)))_(op("weight")) and (op("p")(op("rev")(d)))_(op("weight")) approx (op("rev")(op("p")(d)))_(op("weight")) and op("nrm")((op("cpt")(d))_(op("weight"))) approx op("nrm")(d_(op("weight")))
@basis D.BO.0.3, D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The chain charge between two edge signs is an element of the three values minus one, zero and one, because the half difference of two signs can only take those values. The flux sum of a chain telescopes to minus the endpoint charge, and a closed chain carries no charge. The Maxwell trace of any antisymmetric field strength vanishes in four dimensions: the contracted stress and the quarter of the signature weight times the squared field strength cancel exactly. The three discrete conjugations are involutions of the Gaussian weight, they commute pairwise, their combination is an involution, and the combination preserves the squared Gaussian norm.
@phys The charge of a chain is quantised because an edge sign is a sign and a half difference of two signs is an integer. The Maxwell stress is traceless in four dimensions, so the field strength contributes nothing to the scalar trace. Charge, parity and reversal are exact parity operations on the weight of a datum; they commute and square to the identity, and their combination is the exact discrete symmetry that preserves the norm.
@proof s_0, s_1 in {1, -1} ==> s_0 - s_1 in {-2, 0, 2} ==> (s_0 - s_1)/2 in {-1, 0, 1} | [D.BO.0.3, D.BT.1.1]
@proof sum_(j = 0)^(abs(L) - 2) (L_(j + 1) - L_j)/2 = (L_(op("last")) - L_0)/2 ; forall j : 0 < j and j < abs(L) - 1 ==> (L_(j + 1) - L_j) + (L_j - L_(j - 1)) = L_(j + 1) - L_(j - 1) | [D.BO.0.3, D.BT.1.1]
@proof eta_alpha eta_beta = eta_beta eta_alpha ; F_(alpha beta) = -F_(beta alpha) ; sum_(mu) eta_mu (op("stress")(F, mu) - (1/4) eta_mu op("fsq")(F)) = (1 - 1) op("fsq")(F) = 0 | [D.BO.0.3, D.BO.0.1, D.BT.1.1]
@proof op("signNat")(k)^2 = 1 ; op("signInt")(w)^2 = 1 ; op("nrm")(op("conj")(z)) = op("nrm")(z) ; op("c")(op("p")(d)) = op("p")(op("c")(d)) ; op("c")(op("rev")(d)) = op("rev")(op("c")(d)) ; op("p")(op("rev")(d)) = op("rev")(op("p")(d)) | [D.BO.0.3, D.BT.1.1]
@decl Qubiticks.BO0.T_BO_0_3_charge_quant
@decl Qubiticks.BO0.T_BO_0_3_maxwell_trace
@decl Qubiticks.BO0.T_BO_0_3_cpt_laws

@block T.BO.0.4 | The Electroweak Gram Matrix, the Photon and the Weinberg Relation | Theorem | Math
@stmt (1) forall mu^2, g, g', a, b : op("Gram")(mu^2, g, g')(a, b) approx op("block")(mu^2, g, g')(a, b) ; op("Gram")(mu^2, g, g')(a, b) approx op("Gram")(mu^2, g, g')(b, a) ; forall v : 0 <= mu^2 ==> 0 <= op("quad")(op("Gram")(mu^2, g, g'), v) ; (2) forall mu^2, g, g' : forall a : op("matVec")(op("Gram")(mu^2, g, g'), op("photon")(g, g'))(a) approx 0 ; op("matVec")(op("Gram")(mu^2, g, g'), op("zboson")(g, g'))(a) approx op("mZ2")(mu^2, g, g') op("zboson")(g, g')(a) ; (3) forall mu^2, g, g' : op("mW2")(mu^2, g) (g^2 + (g')^2) approx op("mZ2")(mu^2, g, g') g^2 ; forall g, g', mu^2 : 0 < g and 0 < g' and 0 < mu^2 ==> 0 < op("mW2")(mu^2, g) and op("mW2")(mu^2, g) < op("mZ2")(mu^2, g, g') ; forall i : op("mat2")(op("emCharge"), op("vac"))(i) approx 0 ; op("nPol")(1) = 2 and op("nPol")(0) = 3
@basis D.BO.0.4, D.BO.0.1, D.BT.3.3, D.BT.1.1
@math The electroweak Gram matrix has the exact block form, it is symmetric in its two indices, and its quadratic form is nonnegative whenever the squared mass scale is nonnegative. The photon direction is in the kernel of the Gram matrix, so its mass square vanishes, and the neutral direction is an eigenvector with the neutral mass square as eigenvalue. The Weinberg relation holds with a unit rho: the charged mass square times the sum of the two coupling squares equals the neutral mass square times the squared charged coupling. For positive couplings and a positive mass scale the charged mass square is positive and strictly smaller than the neutral one. The charge matrix annihilates the aligned vacuum, and the polarisation count is two for the massless vector and three for the massive one.
@phys The Gram matrix is the exact mass matrix of the electroweak vacuum: the photon is the direction the vacuum does not see and the neutral vector is the direction it sees with the full neutral mass square. The Weinberg relation is the exact ratio of the two mass squares, with rho equal to one, and the charge matrix annihilates the vacuum because the vacuum is neutral. The polarisation count is the difference between the massless and massive vector readings.
@proof op("act")(g, g', 0) = (g/2, 0) ; op("act")(g, g', 1) = (-i g/2, 0) ; op("act")(g, g', 2) = (0, -g/2) ; op("act")(g, g', 3) = (0, g'/2) ; op("block")(a, b) = mu^2 op("Re")((op("act")(a))^* op("act")(b)) | [D.BO.0.4, D.BT.3.3]
@proof op("block")(a, b) = op("block")(b, a) ; op("quad")(op("block"), v) = (mu^2/4)((g v_0)^2 + (g v_1)^2 + (g v_2 - g' v_3)^2) ; mu^2 >= 0 ==> op("quad")(op("block"), v) >= 0 | [D.BO.0.4, D.BO.0.1, D.BT.1.1]
@proof op("block")(a, b) op("photon")(b) = 0 ; op("block")(a, b) op("zboson")(b) = op("mZ2") op("zboson")(a) ; op("mZ2") = (mu^2 (g^2 + (g')^2))/4 | [D.BO.0.4, D.BT.1.1]
@proof op("emCharge") op("vac") = (1/2)(sigma_3 + sigma_0)(0, 1) = 0 ; op("mW2")(g^2 + (g')^2) = (mu^2 g^2 (g^2 + (g')^2))/4 = op("mZ2") g^2 ; 0 < g and 0 < g' ==> 0 < g^2 < g^2 + (g')^2 | [D.BO.0.4, D.BO.0.1, D.BT.1.1]
@decl Qubiticks.BO0.T_BO_0_4_gram_entries
@decl Qubiticks.BO0.T_BO_0_4_photon_Z
@decl Qubiticks.BO0.T_BO_0_4_weinberg
-/

namespace Qubiticks

namespace BO0

open Qubiticks.QB0

/-! ## The finite sums used by the tier -/

/-- The finite sum of a list of Gaussian shares. -/
def gsumL (l : List GaussianRat) : GaussianRat := l.foldr (fun x acc => gAdd x acc) gZero

/-- The finite sum of a list of rational shares. -/
def qsumL (l : List RatV3) : RatV3 := QB1.qSum l

/-- The finite sum over three indices. -/
def gsumF3 (f : Fin 3 -> GaussianRat) : GaussianRat := gsumL ((List.finRange 3).map f)

/-- The finite sum over two indices. -/
def gsumF2 (f : Fin 2 -> GaussianRat) : GaussianRat := gsumL ((List.finRange 2).map f)

/-- The finite sum over four rational indices. -/
def qsumF4 (f : Fin 4 -> RatV3) : RatV3 := qsumL ((List.finRange 4).map f)

/-- The double finite sum over two four-index families. -/
def qsumF44 (f : Fin 4 -> Fin 4 -> RatV3) : RatV3 :=
  qsumL ((List.finRange 4).map (fun a => qsumL ((List.finRange 4).map (fun b => f a b))))

/-! ## D.BO.0.1 — the exact colour algebra -/

/-- Three-by-three matrices over the Gaussian shares. -/
abbrev Mat3 := GMat 3

/-- The identity of the three-by-three algebra. -/
def I3 : Mat3 := mOne 3

/-- The trace of a three-by-three matrix. -/
def tr3 (A : Mat3) : GaussianRat := mTr A

/-- The commutator of two three-by-three matrices. -/
def comm3 (A B : Mat3) : Mat3 := mComm A B

/-- Hermiticity of a three-by-three matrix. -/
def IsHerm3 (A : Mat3) : Prop := mHerm A

/-- Unitarity of a three-by-three matrix. -/
def IsUnitary3 (U : Mat3) : Prop :=
  mEq (mMul (dagger U) U) I3 ∧ mEq (mMul U (dagger U)) I3

/-- A three-by-three matrix written out entry by entry. -/
def m3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : GaussianRat) : Mat3 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a00 else if j.val = 1 then a01 else a02)
    else if i.val = 1 then (if j.val = 0 then a10 else if j.val = 1 then a11 else a12)
    else (if j.val = 0 then a20 else if j.val = 1 then a21 else a22)

/-- The exact determinant: the six-term Leibniz sum. -/
def det3 (M : Mat3) : GaussianRat :=
  gAdd (gMul (M 0 0) (gSub (gMul (M 1 1) (M 2 2)) (gMul (M 1 2) (M 2 1))))
    (gAdd (gNeg (gMul (M 0 1) (gSub (gMul (M 1 0) (M 2 2)) (gMul (M 1 2) (M 2 0)))))
      (gMul (M 0 2) (gSub (gMul (M 1 0) (M 2 1)) (gMul (M 1 1) (M 2 0)))))

/-- The special unitary group of the three-by-three algebra. -/
def IsSU3 (U : Mat3) : Prop := IsUnitary3 U ∧ gEq (det3 U) gOne

/-- The traceless Hermitian generators of the colour algebra. -/
def IsSU3Alg (X : Mat3) : Prop := IsHerm3 X ∧ gEq (tr3 X) gZero

/-- The p-th permutation of three indices. -/
def perm3 (p : Fin 6) (i : Fin 3) : Fin 3 :=
  if p.val = 0 then i
  else if p.val = 1 then (if i.val = 0 then 1 else if i.val = 1 then 0 else 2)
  else if p.val = 2 then (if i.val = 0 then 2 else if i.val = 1 then 1 else 0)
  else if p.val = 3 then (if i.val = 0 then 0 else if i.val = 1 then 2 else 1)
  else if p.val = 4 then (if i.val = 0 then 1 else if i.val = 1 then 2 else 0)
  else (if i.val = 0 then 2 else if i.val = 1 then 0 else 1)

/-- The sign of the p-th permutation. -/
def permSign3 (p : Fin 6) : RatV3 :=
  if p.val = 1 then qNeg qOne else if p.val = 2 then qNeg qOne
  else if p.val = 3 then qNeg qOne else qOne

/-- The permutation matrix of the p-th permutation. -/
def permMat3 (p : Fin 6) : Mat3 := fun i j => if perm3 p j = i then gOne else gZero

/-- The order of the permutation copy. -/
def s3Order : Nat := 6

/-- The rational Gell-Mann basis: the seven off-Cartan directions and the doubled
Cartan generator. -/
def gm8 (a : Fin 8) : Mat3 :=
  if a.val = 0 then m3 gZero gOne gZero gOne gZero gZero gZero gZero gZero
  else if a.val = 1 then m3 gZero (gNeg gI) gZero gI gZero gZero gZero gZero gZero
  else if a.val = 2 then m3 gOne gZero gZero gZero (gNeg gOne) gZero gZero gZero gZero
  else if a.val = 3 then m3 gZero gZero gOne gZero gZero gZero gOne gZero gZero
  else if a.val = 4 then m3 gZero gZero (gNeg gI) gZero gZero gZero gI gZero gZero
  else if a.val = 5 then m3 gZero gZero gZero gZero gZero gOne gZero gOne gZero
  else if a.val = 6 then m3 gZero gZero gZero gZero gZero (gNeg gI) gZero gI gZero
  else m3 gOne gZero gZero gZero gOne gZero gZero gZero (gNeg (gOfRat qTwo))

/-- The trace norm of the a-th Gell-Mann direction. -/
def gmNorm (a : Fin 8) : RatV3 := if a.val = 7 then qOfInt (6 : Int) else qTwo

/-- The Hermitian colour bracket: minus the imaginary unit times the commutator. -/
def su3Bracket (X Y : Mat3) : Mat3 := mScale (gNeg gI) (comm3 X Y)

/-- The eight-term rational combination of the Gell-Mann basis. -/
def su3Comb (c : Fin 8 -> RatV3) : Mat3 :=
  mSum 3 ((List.finRange 8).map (fun a => mScale (gOfRat (c a)) (gm8 a)))

/-- The nine-dimensional algebra: the colour algebra plus its central direction. -/
def u3Comb (c0 : RatV3) (c : Fin 8 -> RatV3) : Mat3 :=
  mAdd (mScale (gOfRat c0) I3) (su3Comb c)

/-- The dimension of the full three-by-three Hermitian algebra. -/
def u3Dim : Nat := 9

/-- The dimension of the traceless colour algebra. -/
def su3Dim : Nat := 8

/-- The first explicit adjoint move: a quarter turn in the first two directions. -/
def U2_col : Mat3 := m3 gZero gOne gZero (gNeg gOne) gZero gZero gZero gZero gOne

/-- The second explicit adjoint move: a quarter turn across the first and third
directions. -/
def U5_col : Mat3 := m3 gZero gZero gOne gZero gOne gZero (gNeg gOne) gZero gZero

/-- The adjoint action of a matrix on a generator. -/
def ad3 (U X : Mat3) : Mat3 := mMul (mMul U X) (dagger U)

/-! ## Koide family-carrier bridge (QB.2 → BO.0) -/

/-- The transfer operator T(1) and its trace live in QB.2
(`QB2.familyTransfer` and `QB2.familyTransferTrace`).  The bridge reads their
trace as three and ties the family carrier to the three-by-three Hermitian
algebra dimension `u3Dim = 9`. -/
def T_BO_0_1_family_carrier_bridge_stmt : Prop :=
  QB2.familyTransferTrace = 3 ∧
  QB2.c3TransferTrace = QB2.familyTransferTrace ∧
  QB2.dimRotationTriple = 3 ∧
  QB2.dimFamilyCarrier = 9 ∧
  QB2.dimFamilyCarrier = u3Dim ∧
  QB2.dimFamilyCarrier = QB2.dimRotationTriple * QB2.c3TransferTrace

/-! ## D.BO.0.2 — colour invariants, the pairing count and sealing -/

/-- A colour vector. -/
abbrev ColVec := Fin 3 -> GaussianRat

/-- The action of a matrix on a colour vector. -/
def mat3Vec (U : Mat3) (q : ColVec) : ColVec :=
  fun i => gsumF3 (fun j => gMul (U i j) (q j))

/-- The dual action of a matrix on a colour vector. -/
def dualMat3Vec (U : Mat3) (r : ColVec) : ColVec :=
  fun i => gsumF3 (fun j => gMul (r j) (gConj (U i j)))

/-- The baryon invariant: the determinant of the three colour vectors. -/
def baryon3 (q1 q2 q3 : ColVec) : GaussianRat :=
  det3 (fun i j => if j.val = 0 then q1 i else if j.val = 1 then q2 i else q3 i)

/-- The meson invariant: the pairing of a colour vector with its dual. -/
def meson3 (r q : ColVec) : GaussianRat := gsumF3 (fun i => gMul (r i) (q i))

/-- The exact pairing count of a colour-singlet word. -/
def pairCount : Nat -> Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => (n + 2) * pairCount (n + 1) + ((n + 2) * (n + 1) / 2) * pairCount n

/-- The indicator of a sealed colour boundary. -/
def sealInd (openColBdry : Nat) : Nat := if openColBdry = 0 then 1 else 0

/-- The strong operator of a registration with a given open colour boundary. -/
def sealedStrong (openColBdry : Nat) (F_S : Mat3) : Mat3 :=
  mScale (gOfRat (qOfInt (sealInd openColBdry))) F_S

/-! ## D.BO.0.3 — the electromagnetic edge, the Maxwell trace and discrete CPT -/

/-- A binary edge sign, carried as a rational share. -/
abbrev SignBit := RatV3

/-- The two admissible edge signs. -/
def IsSign (s : RatV3) : Prop := qEq s sPlus ∨ qEq s sMinus

/-- The flux of an edge across a sign change. -/
def vFlux (sOut sIn : RatV3) : RatV3 := qMul qHalf (qSub sOut sIn)

/-- The charge carried between two edge signs. -/
def chainCharge (sStart sEnd : RatV3) : RatV3 := qMul qHalf (qSub sStart sEnd)

/-- The telescoping flux sum of a chain of signs. -/
def chainFluxSum : List RatV3 -> RatV3
  | [] => qZero
  | [_] => qZero
  | s :: t :: rest => qAdd (vFlux t s) (chainFluxSum (t :: rest))

/-- The squared field strength of an antisymmetric tensor. -/
def fSq (F : Fin 4 -> Fin 4 -> RatV3) : RatV3 :=
  qsumF44 (fun al be => qMul (qMul (QB1.etaDiag al) (QB1.etaDiag be)) (qMul (F al be) (F al be)))

/-- The single-index contraction of the field strength. -/
def stressTerm (F : Fin 4 -> Fin 4 -> RatV3) (mu : Fin 4) : RatV3 :=
  qsumF4 (fun rho => qMul (QB1.etaDiag rho) (qMul (F mu rho) (F mu rho)))

/-- The diagonal Maxwell stress of an antisymmetric tensor. -/
def maxwellStressDiag (F : Fin 4 -> Fin 4 -> RatV3) (mu : Fin 4) : RatV3 :=
  qSub (stressTerm F mu) (qMul qQuarter (qMul (QB1.etaDiag mu) (fSq F)))

/-- The trace of the Maxwell stress in four dimensions. -/
def maxwellTrace (F : Fin 4 -> Fin 4 -> RatV3) : RatV3 :=
  qsumF4 (fun mu => qMul (QB1.etaDiag mu) (maxwellStressDiag F mu))

/-- A chain datum: an edge count, a winding and a Gaussian weight. -/
structure ChainData where
  /-- The number of edges of the chain. -/
  edges : Nat
  /-- The winding of the chain. -/
  winding : Int
  /-- The Gaussian weight of the chain. -/
  weight : GaussianRat

/-- The sign of a natural count. -/
def signPowNat (k : Nat) : RatV3 := if k % 2 = 0 then qOne else qNeg qOne

/-- The sign of an integer winding. -/
def signPowInt (w : Int) : RatV3 := if w % 2 = 0 then qOne else qNeg qOne

/-- The charge conjugation of a chain datum. -/
def cOp (d : ChainData) : ChainData :=
  ⟨d.edges, d.winding, gMul (gOfRat (signPowNat d.edges)) d.weight⟩

/-- The parity conjugation of a chain datum. -/
def pOp (d : ChainData) : ChainData :=
  ⟨d.edges, d.winding, gMul (gOfRat (signPowInt d.winding)) (gConj d.weight)⟩

/-- The reversal of a chain datum. -/
def revOp (d : ChainData) : ChainData := ⟨d.edges, d.winding, gConj d.weight⟩

/-- The discrete charge-parity-time conjugation of a chain datum. -/
def cptOp (d : ChainData) : ChainData := cOp (pOp (revOp d))

/-- The squared Gaussian norm. -/
def gNormSq (z : GaussianRat) : RatV3 := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

/-! ## D.BO.0.4 — the electroweak sector -/

/-- The aligned vacuum of the two-dimensional electroweak block. -/
def vacVec2 : Fin 2 -> GaussianRat := fun i => if i.val = 0 then gZero else gOne

/-- The action of a two-by-two matrix on a two-component vector. -/
def mat2Vec (M : Mat2) (v : Fin 2 -> GaussianRat) : Fin 2 -> GaussianRat :=
  fun i => gsumF2 (fun j => gMul (M i j) (v j))

/-- The four electroweak generators. -/
def ewGen (g g' : RatV3) (a : Fin 4) : Mat2 :=
  if a.val = 0 then mScale (gOfRat (qMul qHalf g)) sigma1
  else if a.val = 1 then mScale (gOfRat (qMul qHalf g)) sigma2
  else if a.val = 2 then mScale (gOfRat (qMul qHalf g)) sigma3
  else mScale (gOfRat (qMul qHalf g')) sigma0

/-- The two-component Hermitian pairing. -/
def inner2 (r s : Fin 2 -> GaussianRat) : GaussianRat :=
  gsumF2 (fun i => gMul (gConj (r i)) (s i))

/-- The image of the aligned vacuum under a generator. -/
def ewAct (g g' : RatV3) (a : Fin 4) : Fin 2 -> GaussianRat :=
  mat2Vec (ewGen g g' a) vacVec2

/-- The rational electroweak Gram matrix. -/
def ewGram (muSq g g' : RatV3) : Fin 4 -> Fin 4 -> RatV3 :=
  fun a b => qMul muSq (gRe (inner2 (ewAct g g' a) (ewAct g g' b)))

/-- The block form of the electroweak Gram matrix. -/
def ewBlock (muSq g g' : RatV3) : Fin 4 -> Fin 4 -> RatV3 :=
  fun a b =>
    if a.val = 3 ∧ b.val = 3 then qMul qQuarter (qMul muSq (qMul g' g'))
    else if a.val = 3 ∧ b.val = 2 then qNeg (qMul qQuarter (qMul muSq (qMul g g')))
    else if a.val = 2 ∧ b.val = 3 then qNeg (qMul qQuarter (qMul muSq (qMul g g')))
    else if a = b then qMul qQuarter (qMul muSq (qMul g g))
    else qZero

/-- The photon direction in the generator basis. -/
def photonVec (g g' : RatV3) : Fin 4 -> RatV3 :=
  fun a => if a.val = 2 then g' else if a.val = 3 then g else qZero

/-- The neutral vector direction in the generator basis. -/
def zBosonVec (g g' : RatV3) : Fin 4 -> RatV3 :=
  fun a => if a.val = 2 then g else if a.val = 3 then qNeg g' else qZero

/-- The rational charged mass square. -/
def mWSq (muSq g : RatV3) : RatV3 := qMul qQuarter (qMul muSq (qMul g g))

/-- The rational neutral mass square. -/
def mZSq (muSq g g' : RatV3) : RatV3 :=
  qMul qQuarter (qMul muSq (qAdd (qMul g g) (qMul g' g')))

/-- The electromagnetic charge matrix of the two-dimensional block. -/
def emChargeMat2 : Mat2 := mScale gHalf (mAdd sigma3 sigma0)

/-- The number of polarisations of a vector boson. -/
def nPol (isMassless : Bool) : Nat := if isMassless then 2 else 3

/-- The action of a four-by-four rational matrix on a vector. -/
def matVec4 (M : Fin 4 -> Fin 4 -> RatV3) (v : Fin 4 -> RatV3) : Fin 4 -> RatV3 :=
  fun a => qsumF4 (fun b => qMul (M a b) (v b))

/-- The quadratic form of a four-by-four rational matrix. -/
def quadForm4 (M : Fin 4 -> Fin 4 -> RatV3) (v : Fin 4 -> RatV3) : RatV3 :=
  qsumF44 (fun a b => qMul (v a) (qMul (M a b) (v b)))

/-! ## T.BO.0.1 — the colour algebra and the permutation copy -/

/-- The permutation copy is unitary and faithful, and it is closed under products. -/
def T_BO_0_1_s3_faithful_stmt : Prop :=
  (∀ p : Fin 6, IsUnitary3 (permMat3 p) ∧ (mEq (permMat3 p) I3 ↔ p.val = 0)) ∧
  (∀ p q : Fin 6, ∃ r : Fin 6, mEq (mMul (permMat3 p) (permMat3 q)) (permMat3 r)) ∧
  (∀ p : Fin 6, gEq (det3 (permMat3 p)) (gOfRat (permSign3 p))) ∧
  s3Order = 6

/-- The Gell-Mann basis is traceless and Hermitian, and it is trace orthogonal with
the recorded norms. -/
def T_BO_0_1_gm_orth_stmt : Prop :=
  (∀ a : Fin 8, IsSU3Alg (gm8 a)) ∧
  (∀ a b : Fin 8, gEq (tr3 (mMul (gm8 a) (gm8 b)))
    (if a = b then gOfRat (gmNorm a) else gZero))

/-- The nine-dimensional Hermitian algebra splits as the colour algebra plus its
centre, and the rational combinations separate the coefficients. -/
def T_BO_0_1_u3_split_stmt : Prop :=
  (∀ X : Mat3, IsHerm3 X → ∃ c0 : RatV3, ∃ c : Fin 8 -> RatV3, mEq X (u3Comb c0 c)) ∧
  (∀ (c0 : RatV3) (c : Fin 8 -> RatV3), mEq (u3Comb c0 c) (mZero 3) →
    qEq c0 qZero ∧ ∀ a : Fin 8, qEq (c a) qZero) ∧
  u3Dim = su3Dim + 1 ∧ su3Dim = 8

/-- The three recorded colour commutators and the annihilation of the off-Cartan
directions by the Cartan generator. -/
def T_BO_0_1_su3_brackets_stmt : Prop :=
  mEq (su3Bracket (gm8 0) (gm8 1)) (mScale (gOfRat qTwo) (gm8 2)) ∧
  mEq (su3Bracket (gm8 3) (gm8 4)) (mAdd (gm8 2) (gm8 7)) ∧
  mEq (su3Bracket (gm8 5) (gm8 6)) (mSub (gm8 7) (gm8 2)) ∧
  (∀ a : Fin 3, mEq (su3Bracket (gm8 7) (gm8 ⟨a.val, by omega⟩)) (mZero 3))

/-- The two explicit adjoint moves are in the group, and no generator is fixed by
both of them up to a rational multiple. -/
def T_BO_0_1_adjoint_moves_stmt : Prop :=
  IsSU3 U2_col ∧ IsSU3 U5_col ∧
  (∀ a : Fin 8,
    (¬ ∃ c : RatV3, mEq (ad3 U2_col (gm8 a)) (mScale (gOfRat c) (gm8 a))) ∨
    (¬ ∃ c : RatV3, mEq (ad3 U5_col (gm8 a)) (mScale (gOfRat c) (gm8 a))))

/-! ## T.BO.0.2 — the colour invariants, the pairing count and sealing -/

/-- The meson pairing and the baryon determinant are invariant under the colour
group. -/
def T_BO_0_2_invariants_stmt : Prop :=
  ∀ U : Mat3, IsSU3 U →
    (∀ r q : ColVec, gEq (meson3 (dualMat3Vec U r) (mat3Vec U q)) (meson3 r q)) ∧
    (∀ q1 q2 q3 : ColVec,
      gEq (baryon3 (mat3Vec U q1) (mat3Vec U q2) (mat3Vec U q3)) (baryon3 q1 q2 q3))

/-- The first seven values of the exact pairing count. -/
def T_BO_0_2_pair_counts_stmt : Prop :=
  pairCount 1 = 0 ∧ pairCount 2 = 1 ∧ pairCount 3 = 1 ∧ pairCount 4 = 3 ∧
  pairCount 5 = 10 ∧ pairCount 6 = 25 ∧ pairCount 7 = 105

/-- An open colour boundary seals the strong operator to zero, and a closed one
leaves it alone. -/
def T_BO_0_2_sealing_stmt : Prop :=
  (∀ (k : Nat) (F : Mat3), k ≠ 0 → mEq (sealedStrong k F) (mZero 3)) ∧
  (∀ F : Mat3, mEq (sealedStrong 0 F) F)

/-! ## T.BO.0.3 — the charge, the Maxwell trace and discrete CPT -/

/-- The chain charge between two edge signs is quantised, the chain flux sum
telescopes, and a closed chain carries no charge. -/
def T_BO_0_3_charge_quant_stmt : Prop :=
  (∀ s1 s2 : RatV3, IsSign s1 → IsSign s2 →
    qEq (chainCharge s1 s2) (qNeg qOne) ∨ qEq (chainCharge s1 s2) qZero ∨
      qEq (chainCharge s1 s2) qOne) ∧
  (∀ (s0 sEnd : RatV3) (rest : List RatV3),
    qEq (chainFluxSum (s0 :: rest ++ [sEnd])) (qNeg (chainCharge s0 sEnd))) ∧
  (∀ s : RatV3, qEq (chainCharge s s) qZero)

/-- The Maxwell stress of any antisymmetric tensor is traceless in four
dimensions. -/
def T_BO_0_3_maxwell_trace_stmt : Prop :=
  ∀ F : Fin 4 -> Fin 4 -> RatV3, qEq (maxwellTrace F) qZero

/-- The three discrete conjugations are involutions on the weight, and the
charge-parity-time conjugation preserves the norm square. -/
def T_BO_0_3_cpt_laws_stmt : Prop :=
  ∀ d : ChainData,
    gEq (cOp (cOp d)).weight d.weight ∧
    gEq (pOp (pOp d)).weight d.weight ∧
    gEq (revOp (revOp d)).weight d.weight ∧
    gEq (cptOp (cptOp d)).weight d.weight ∧
    gEq (cOp (pOp d)).weight (pOp (cOp d)).weight ∧
    gEq (cOp (revOp d)).weight (revOp (cOp d)).weight ∧
    gEq (pOp (revOp d)).weight (revOp (pOp d)).weight ∧
    qEq (gNormSq (cptOp d).weight) (gNormSq d.weight)

/-! ## T.BO.0.4 — the electroweak Gram matrix and the Weinberg relations -/

/-- The Gram matrix has the exact block form, it is symmetric, and it is positive
semidefinite for a nonnegative mass square. -/
def T_BO_0_4_gram_entries_stmt : Prop :=
  (∀ (muSq g g' : RatV3) (a b : Fin 4), qEq (ewGram muSq g g' a b) (ewBlock muSq g g' a b)) ∧
  (∀ (muSq g g' : RatV3) (a b : Fin 4), qEq (ewGram muSq g g' a b) (ewGram muSq g g' b a)) ∧
  (∀ (muSq g g' : RatV3), qLe qZero muSq →
    ∀ v : Fin 4 -> RatV3, qLe qZero (quadForm4 (ewGram muSq g g') v))

/-- The photon direction is massless and the neutral direction is a massive
eigenvector. -/
def T_BO_0_4_photon_Z_stmt : Prop :=
  ∀ (muSq g g' : RatV3),
    (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') (photonVec g g') a) qZero) ∧
    (∀ a : Fin 4, qEq (matVec4 (ewGram muSq g g') (zBosonVec g g') a)
      (qMul (mZSq muSq g g') (zBosonVec g g' a)))

/-- The Weinberg relation holds with a unit rho, the neutral mass exceeds the
charged one, the charge matrix annihilates the aligned vacuum, and the
polarisation counts are the two recorded values. -/
def T_BO_0_4_weinberg_stmt : Prop :=
  (∀ (muSq g g' : RatV3),
    qEq (qMul (mWSq muSq g) (qAdd (qMul g g) (qMul g' g')))
      (qMul (mZSq muSq g g') (qMul g g))) ∧
  (∀ (g g' : RatV3), qLt qZero g → qLt qZero g' → ∀ muSq : RatV3, qLt qZero muSq →
    qLt qZero (mWSq muSq g) ∧ qLt (mWSq muSq g) (mZSq muSq g g')) ∧
  (∀ i : Fin 2, gEq (mat2Vec emChargeMat2 vacVec2 i) gZero) ∧
  nPol true = 2 ∧ nPol false = 3

end BO0

end Qubiticks