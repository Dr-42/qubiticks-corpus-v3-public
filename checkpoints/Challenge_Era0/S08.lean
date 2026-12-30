import Challenge_Era0.S07

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 8, generated from Qubiticks/Era0/Strata1_Qubitic/QB0_Algebra_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — SPEC (definitions and statements only).

Stratum 1 opens on the algebra of the pair, not on a new carrier: every object
below is built over `GaussianRat`, `Mat4` and `Mat2` from tier BT.3b, so the whole
stratum still stands on integer shares and no measured quantity enters.

  D.QB.0.1  the signed (S, T) eigenspaces, the four sectors pp, pm, mp, mm and
            the real Hermitian Lie bracket of u(4).
  D.QB.0.2  the sixteen generators E0, Sigma, the five quadrupoles E_hat, the
            three boosts W, the three rotations J and the three twist
            generators K, plus the span combinator gen16Comb.
  D.QB.0.3  the fifteen Pauli directions, the thirty Clifford frames of four
            strictly ordered mutually anticommuting directions, the chirality
            operator gammaF and its two projectors.
  D.QB.0.4  the generalized Lorentzian signatures etaOf, the twist T_eta, the
            exact cyclic unitary U_c with its conjugation Ad_Uc, and the
            real/virtual pair predicates with their threshold eps_q.

  T.QB.0.1  four sectors with dimensions (7, 3, 3, 3), the swapped 10/6 split
            and the sector projections.
  T.QB.0.2  the u(4) bracket table, the center and the traceless subspace.
  T.QB.0.3  thirty frames, the double cover of the fifteen Pauli directions,
            and the W-commutant obstruction.
  T.QB.0.4  the twist orbits, the real/virtual split, the eps_q < 1/4 window
            and the degree ceiling.

The tier is PROMOTED.  Every statement below is proved in the QB.0 proof modules
(QB0_Test_Proofs through QB0_Sector_Proofs, re-exported by QB0_Algebra_Proofs),
and the eight Blueprint cards D.QB.0.1 through T.QB.0.4 carry the block lines,
the card fields and the declaration lists.  Fifty-five statements, fifty-five
proofs, and the kernel footprint of every one of them is propext and Quot.sound
at most: no choice principle is used anywhere in the tier.

Each claim below was measured first with exact rational arithmetic, and two
statements were corrected against the briefed form because the briefed form is
false:

  * the cyclic unitary satisfies U_c^3 = -I2, not U_c^3 = I2 (it has order six:
    U_c^6 = I2).  The conjugation Ad_Uc it induces has order three because
    U_c^3 = -I2, so the tensor square (U_c kron U_c)^3 = I4.
  * gammaF is order sensitive: the canonical frame read in the briefed order
    (P 1 2, P 2 2, P 3 2, P 0 1) gives +P 0 3, while the strictly increasing
    order of the same four directions gives -P 0 3.  Both are stated.
-/

/-!
@block D.QB.0.1 | Signed Eigenspaces and the Real Bracket | Definition | Math
@stmt (1) op("sgn")_+, op("sgn")_- in bb(Q) ; (2) op("sector")(s, t)(X) <=> op("Herm")(X) and op("S")(X) approx s X and op("T")(X) approx t X ; (3) op("bracket")(X, Y) := (-i) dot.c (X Y - Y X) ; (4) op("ev")(X) <=> op("sector")(op("sgn")_+, op("sgn")_+)(X) ; (5) op("mx")(X) <=> op("sector")(op("sgn")_+, op("sgn")_-)(X) ; (6) op("sp")(X) <=> op("sector")(op("sgn")_-, op("sgn")_+)(X) ; (7) op("od")(X) <=> op("sector")(op("sgn")_-, op("sgn")_-)(X) ; (8) op("eqB")(a, b) := op("dec")(a_num b_den = b_num a_den) ; (9) op("leB")(a, b) := op("dec")(a_num b_den <= b_num a_den) ; (10) op("eqB")(z, w) := op("eqB")(z_1, w_1) and op("eqB")(z_2, w_2) ; (11) op("mEqB")(A, B) := op("and")(i, j)(op("eqB")(A_(i j), B_(i j))) ; (12) op("hermB")(A) := op("and")(i, j)(op("eqB")(A_(i j), "conj"(A_(j i))))
@type op("S"), op("T") : op("Mat")(4) -> op("Mat")(4) ; op("sgn")_+, op("sgn")_- : bb(Q) ; op("sector") : bb(Q) times bb(Q) -> op("Mat")(4) -> bb(F)_2 ; op("bracket") : op("Mat")(4) times op("Mat")(4) -> op("Mat")(4) ; op("ev"), op("mx"), op("sp"), op("od") : op("Mat")(4) -> bb(F)_2 ; op("eqB"), op("leB") : bb(Q) times bb(Q) -> bb(F)_2 ; op("eqB") : bb(Q)[i] times bb(Q)[i] -> bb(F)_2 ; op("mEqB"), op("hermB") : op("Mat")(4) -> bb(F)_2 ; op("frame") := [15] times [15] times [15] times [15] ; op("select") : (op("frame") -> bb(F)_2) -> [op("frame")] -> [op("frame")]
@semantics op("sgn")_+ := 1 ; op("sgn")_- := -1 ; op("sector")(s, t)(X) <=> op("Herm")(X) and op("S")(X) approx s X and op("T")(X) approx t X ; op("ev")(X) <=> op("sector")(op("sgn")_+, op("sgn")_+)(X) ; op("mx")(X) <=> op("sector")(op("sgn")_+, op("sgn")_-)(X) ; op("sp")(X) <=> op("sector")(op("sgn")_-, op("sgn")_+)(X) ; op("od")(X) <=> op("sector")(op("sgn")_-, op("sgn")_-)(X) ; op("bracket")(X, Y) := (-i) dot.c (X Y - Y X) ; op("eqB")(a, b) := op("dec")(a_num b_den = b_num a_den) ; op("leB")(a, b) := op("dec")(a_num b_den <= b_num a_den) ; op("ltB")(a, b) := op("dec")(a_num b_den < b_num a_den) ; op("eqB")(z, w) := op("eqB")(z_1, w_1) and op("eqB")(z_2, w_2) ; op("mEqB")(A, B) := op("and")(i, j)(op("eqB")(A_(i j), B_(i j))) ; op("hermB")(A) := op("and")(i, j)(op("eqB")(A_(i j), "conj"(A_(j i))))
@basis D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The swap conjugation and the twist are commuting involutions of the sixteen real directions of the pair algebra, so each of them splits that space into a plus part and a minus part and the pair of the two splits it into four. This block names the four joint pieces by their two signs, fixes the real Hermitian bracket as minus the imaginary unit times the commutator, and opens with the exact Boolean mirror of every share test the tier needs. The mirrors are decided, not evaluated: an equality of shares is an equation of integers and the mirror reads that equation directly, so a finite check of the tier never leaves the integers. Two Hermitian matrices bracket to a Hermitian matrix, which is what makes the algebra of the pair a real Lie algebra rather than only a spanning set of sixteen directions.
@phys A sector is everything the ledger can say about a direction of the pair at once: even or odd under the swap, even or odd under the twist. The four sectors are the four answers, and the bracket is the real algebra the two symmetries leave behind.
@decl Qubiticks.QB0.qEqB
@decl Qubiticks.QB0.qLtB
@decl Qubiticks.QB0.qLeB
@decl Qubiticks.QB0.gEqB
@decl Qubiticks.QB0.mEqB
@decl Qubiticks.QB0.hermB
@decl Qubiticks.QB0.filterFrames
@decl Qubiticks.QB0.sPlus
@decl Qubiticks.QB0.sMinus
@decl Qubiticks.QB0.InSector
@decl Qubiticks.QB0.E_pp
@decl Qubiticks.QB0.E_pm
@decl Qubiticks.QB0.E_mp
@decl Qubiticks.QB0.E_mm
@decl Qubiticks.QB0.u4Bracket
-/

/-!
@block D.QB.0.2 | The Sixteen Generators | Definition | Math
@stmt (1) E_0 := P_(0 0) ; (2) Sigma := P_(1 1) + P_(2 2) + P_(3 3) ; (3) op("W")(i) := (1/2)(P_(0, i+1) + P_(i+1, 0)) ; (4) op("K")(i) := (1/2)(P_(0, i+1) - P_(i+1, 0)) ; (5) op("J")(i) := (1/2) sum_(a = 0)^2 sum_(b = 0)^2 epsilon_(i a b) P_(a+1, b+1) ; (6) op("E")(i, j) := (1/2)(P_(i+1, j+1) + P_(j+1, i+1)) ; (7) op("Ehat")(i, j) := op("E")(i, j) - (1/3) delta_(i j) Sigma ; (8) op("gen")(k) := E_0, Sigma, op("Ehat")(0,0), op("Ehat")(1,1), op("Ehat")(0,1), op("Ehat")(0,2), op("Ehat")(1,2), op("W")(0), op("W")(1), op("W")(2), op("J")(0), op("J")(1), op("J")(2), op("K")(0), op("K")(1), op("K")(2) ; (9) op("comb")(c) := sum_(k = 0)^15 c_k op("gen")(k) ; (10) 7, 3, 3, 3, 16 : NN ; (11) op("ppc")(c) := sum_(k = 0)^6 c_k op("gen")(k) ; (12) op("pmc")(c) := sum_(k = 7)^9 c_k op("gen")(k) ; (13) op("mpc")(c) := sum_(k = 10)^12 c_k op("gen")(k) ; (14) op("mmc")(c) := sum_(k = 13)^15 c_k op("gen")(k) ; (15) op("eps")(i, j, F) := sum_(k = 0)^2 epsilon_(i j k) F_k ; (16) op("hat")(a, i, j) := sum_(k = 0)^2 epsilon_(a i k) op("Ehat")(k, j) + sum_(k = 0)^2 epsilon_(a j k) op("Ehat")(i, k)
@type E_0, Sigma : op("Mat")(4) ; op("W"), op("J"), op("K") : [3] -> op("Mat")(4) ; op("E"), op("Ehat") : [3] times [3] -> op("Mat")(4) ; op("Ehat5") : [5] -> op("Mat")(4) ; op("gen") : [16] -> op("Mat")(4) ; op("comb") : ([16] -> bb(Q)) -> op("Mat")(4) ; op("ppc") : ([7] -> bb(Q)) -> op("Mat")(4) ; op("pmc"), op("mpc"), op("mmc") : ([3] -> bb(Q)) -> op("Mat")(4) ; op("eps") : [3] times [3] times ([3] -> op("Mat")(4)) -> op("Mat")(4) ; op("hat") : [3] times [3] times [3] -> op("Mat")(4) ; epsilon : [3] times [3] times [3] -> bb(Q) ; delta : [3] times [3] -> bb(Q) ; 7, 3, 3, 3, 16 : NN
@semantics E_0 := P_(0 0) ; Sigma := P_(1 1) + P_(2 2) + P_(3 3) ; op("W")(i) := (1/2)(P_(0, i+1) + P_(i+1, 0)) ; op("K")(i) := (1/2)(P_(0, i+1) - P_(i+1, 0)) ; op("J")(i) := (1/2) sum_(a = 0)^2 sum_(b = 0)^2 epsilon_(i a b) P_(a+1, b+1) ; epsilon_(i a b) := 0 (i = a or i = b or a = b) ; epsilon_(i a b) := 1 (b - a = 1 mod 3) ; epsilon_(i a b) := -1 (else) ; op("E")(i, j) := (1/2)(P_(i+1, j+1) + P_(j+1, i+1)) ; delta_(i j) := 1 (i = j) ; delta_(i j) := 0 (i != j) ; op("Ehat")(i, j) := op("E")(i, j) - (1/3) delta_(i j) Sigma ; op("Ehat5")(k) := op("Ehat")(0,0), op("Ehat")(1,1), op("Ehat")(0,1), op("Ehat")(0,2), op("Ehat")(1,2) ; op("gen")(k) := E_0, Sigma, op("Ehat")(0,0), op("Ehat")(1,1), op("Ehat")(0,1), op("Ehat")(0,2), op("Ehat")(1,2), op("W")(0), op("W")(1), op("W")(2), op("J")(0), op("J")(1), op("J")(2), op("K")(0), op("K")(1), op("K")(2) ; op("comb")(c) := sum_(k = 0)^15 c_k op("gen")(k) ; op("ppc")(c) := sum_(k = 0)^6 c_k op("gen")(k) ; op("pmc")(c) := sum_(k = 7)^9 c_k op("gen")(k) ; op("mpc")(c) := sum_(k = 10)^12 c_k op("gen")(k) ; op("mmc")(c) := sum_(k = 13)^15 c_k op("gen")(k) ; op("eps")(i, j, F) := sum_(k = 0)^2 epsilon_(i j k) F_k ; op("hat")(a, i, j) := sum_(k = 0)^2 epsilon_(a i k) op("Ehat")(k, j) + sum_(k = 0)^2 epsilon_(a j k) op("Ehat")(i, k)
@basis D.QB.0.1, D.BT.3.3, D.BT.3.4
@math The spine of the algebra of the pair, in one list of sixteen: the identity direction, the signature direction, five traceless symmetric quadrupoles, three boosts, three rotations and three twist generators. The rotations are the finite Levi-Civita sum over the space directions, never a closed form, and the three twist generators are the antisymmetric halves of the time-space pairs. The quadrupoles have the third of the signature direction removed, which makes them traceless, so the four sector combinators read the same sixteen terms in the order seven, three, three and three named by the sector block. Every coefficient is an exact share: nothing here is a measured number, and the two bracket tables of the theorem tier are the finite sums named in the last two clauses.
@phys The sixteen directions are the pair capacity of the capacity axiom, cut into the four sectors of the ledger. The identity and the signature are the two global directions, the quadrupoles the traceless part of the space slice, the boosts the time-space mixing, the rotations the space rotation and the twist generators its antisymmetric twin.
@decl Qubiticks.QB0.E0
@decl Qubiticks.QB0.Sigma_op
@decl Qubiticks.QB0.succ3
@decl Qubiticks.QB0.W
@decl Qubiticks.QB0.eps3
@decl Qubiticks.QB0.J
@decl Qubiticks.QB0.K
@decl Qubiticks.QB0.E_sym
@decl Qubiticks.QB0.dlt3
@decl Qubiticks.QB0.E_hat
@decl Qubiticks.QB0.E_hat5
@decl Qubiticks.QB0.gen16Val
@decl Qubiticks.QB0.gen16
@decl Qubiticks.QB0.gen16Comb
@decl Qubiticks.QB0.ppDim
@decl Qubiticks.QB0.pmDim
@decl Qubiticks.QB0.mpDim
@decl Qubiticks.QB0.mmDim
@decl Qubiticks.QB0.genDim
@decl Qubiticks.QB0.ppComb
@decl Qubiticks.QB0.pmComb
@decl Qubiticks.QB0.mpComb
@decl Qubiticks.QB0.mmComb
@decl Qubiticks.QB0.epsComb
@decl Qubiticks.QB0.hatBracket
-/
/-!
@block D.QB.0.3 | Thirty Clifford Frames | Definition | Math
@stmt (1) op("pauli")(k) := P_(op("mu")(k), op("nu")(k)) ; (2) op("anti")(A, B) <=> A B + B A approx 0 ; (3) op("frame")(a, b, c, d) <=> a < b and b < c and c < d and op("anti")(op("pauli")(x), op("pauli")(y)) (all six pairs) ; (4) op("gamma")(f) := op("pauli")(f_1) op("pauli")(f_2) op("pauli")(f_3) op("pauli")(f_4) ; (5) op("pplus")(f) := (1/2)(1 + op("gamma")(f)) ; (6) op("pminus")(f) := (1/2)(1 - op("gamma")(f)) ; (7) op("F0") := (5, 9, 13, 0) ; (8) op("F0s") := (0, 5, 9, 13) ; (9) op("carry")(k) := op("select")(op("gamma")(f) approx op("pauli")(k) or op("gamma")(f) approx -op("pauli")(k))(op("frames"))
@type op("pauli") : [15] -> op("Mat")(4) ; op("anti") : op("Mat")(4) times op("Mat")(4) -> bb(F)_2 ; op("frame") : [15] times [15] times [15] times [15] -> bb(F)_2 ; op("gamma"), op("pplus"), op("pminus") : op("frame") -> op("Mat")(4) ; op("frames") : [op("frame")] ; op("F0"), op("F0s") : op("frame") ; op("member") : op("frame") times [4] -> [15] ; op("carry") : [15] -> [op("frame")] ; op("mu"), op("nu") : [15] -> [4]
@semantics op("mu")(k) := (k + 1) div 4 ; op("nu")(k) := (k + 1) mod 4 ; op("pauli")(k) := P_(op("mu")(k), op("nu")(k)) ; op("anti")(A, B) <=> A B + B A approx 0 ; op("frame")(a, b, c, d) <=> a < b and b < c and c < d and op("anti")(op("pauli")(a), op("pauli")(b)) and op("anti")(op("pauli")(a), op("pauli")(c)) and op("anti")(op("pauli")(a), op("pauli")(d)) and op("anti")(op("pauli")(b), op("pauli")(c)) and op("anti")(op("pauli")(b), op("pauli")(d)) and op("anti")(op("pauli")(c), op("pauli")(d)) ; op("member")(f, k) := f_1, f_2, f_3, f_4 ; op("gamma")(f) := op("pauli")(f_1) op("pauli")(f_2) op("pauli")(f_3) op("pauli")(f_4) ; op("pplus")(f) := (1/2)(1 + op("gamma")(f)) ; op("pminus")(f) := (1/2)(1 - op("gamma")(f)) ; op("F0") := (5, 9, 13, 0) ; op("F0s") := (0, 5, 9, 13) ; op("frames") := (0,1,6,10), (0,1,6,14), (0,1,10,14), (0,2,5,9), (0,2,5,13), (0,2,9,13), (0,5,9,13), (0,6,10,14), (1,2,4,8), (1,2,4,12), (1,2,8,12), (1,4,8,12), (1,6,10,14), (2,4,8,12), (2,5,9,13), (3,7,12,13), (3,7,12,14), (3,7,13,14), (3,8,9,10), (3,8,9,11), (3,8,10,11), (3,9,10,11), (3,12,13,14), (4,5,6,7), (4,5,6,11), (4,5,7,11), (4,6,7,11), (5,6,7,11), (7,12,13,14), (8,9,10,11) ; op("carry")(k) := op("select")(op("gamma")(f) approx op("pauli")(k) or op("gamma")(f) approx -op("pauli")(k))(op("frames"))
@basis D.QB.0.2, D.BT.3.3
@math The fifteen non-identity pair directions are the Pauli directions of the pair, and a Clifford frame is a set of four of them, strictly ordered, that pairwise anticommute. The frame is read as an ordered tuple because the product of the four directions is order sensitive: the canonical frame read in the briefed order gives plus one diagonal direction while the same four read in increasing order give its negative, and both are named here. The chirality operator is that product and the two projectors are its half sum and half difference with the identity. The explicit list of thirty frames is written out, so the count, the soundness, the completeness and the double cover of the fifteen directions are all finite checks of that one list rather than quantifications over a search space.
@phys A frame is what a chirality is built from: four directions of the pair that are independent in the strongest sense, and the product that turns them into a handedness. Thirty of them cover fifteen directions twice, the double cover of the pair.
@decl Qubiticks.QB0.pauli15
@decl Qubiticks.QB0.pauliMu
@decl Qubiticks.QB0.pauliNu
@decl Qubiticks.QB0.pauliP
@decl Qubiticks.QB0.anticomm4
@decl Qubiticks.QB0.anticomm4B
@decl Qubiticks.QB0.IsCliffordFrame
@decl Qubiticks.QB0.allFrames
@decl Qubiticks.QB0.frameMember
@decl Qubiticks.QB0.gammaF
@decl Qubiticks.QB0.P_plus
@decl Qubiticks.QB0.P_minus
@decl Qubiticks.QB0.F0
@decl Qubiticks.QB0.F0sorted
@decl Qubiticks.QB0.framesCarrying
-/

/-!
@block D.QB.0.4 | Signatures, Cyclic Unitary and Real Pairs | Definition | Math
@stmt (1) eta(o)(a) := -1 (a = o) ; eta(o)(a) := 1 (a != o) ; (2) eta_(o mu nu) := eta(o)(mu) eta(o)(nu) ; (3) op("coef")(X, mu, nu) := (1/4) op("Tr")(P_(mu nu) X) ; (4) op("pcombG")(c) := sum_(mu = 0)^3 sum_(nu = 0)^3 c_(mu nu) P_(mu nu) ; (5) op("Teta")(o)(X) := op("pcombG")(eta_(o mu nu) op("coef")(X, mu, nu)) ; (6) op("Uc") := (1/2)(1 - i(sigma_1 + sigma_2 + sigma_3)) ; (7) op("sq")(U) := op("kron")(U, U) ; (8) op("Ad")(X) := op("sq")(op("Uc")) X op("dagger")(op("sq")(op("Uc"))) ; (9) op("real")(eps, rho) <=> Re op("vshare")(rho) <= eps or 1 - eps <= Re op("vshare")(rho) ; (10) op("virtual")(eps, rho) <=> not op("real")(eps, rho) ; (11) op("phase")(eps, rho) := 0 (op("leB")(Re op("vshare")(rho), eps)) ; op("phase")(eps, rho) := 1 (else) ; (12) 3/2 : bb(Q)
@type eta : [4] -> [4] -> bb(Q) ; eta_(o mu nu) : bb(Q)[i] ; op("coef") : op("Mat")(4) times [4] times [4] -> bb(Q)[i] ; op("pcombG") : ([4] times [4] -> bb(Q)[i]) -> op("Mat")(4) ; op("Teta") : [4] -> op("Mat")(4) -> op("Mat")(4) ; op("Uc") : op("Mat")(2) ; op("sq") : op("Mat")(2) -> op("Mat")(4) ; op("Ad") : op("Mat")(4) -> op("Mat")(4) ; op("real"), op("virtual") : bb(Q) -> op("Mat")(4) -> bb(F)_2 ; op("realB") : bb(Q) -> op("Mat")(4) -> bb(F)_2 ; op("ind") : bb(Q) -> op("Mat")(4) -> bb(F)_2 ; op("phase") : bb(Q) -> op("Mat")(4) -> bb(F)_2 ; 3/2 : bb(Q)
@semantics eta(o)(a) := -1 (a = o) ; eta(o)(a) := 1 (a != o) ; eta_(o mu nu) := eta(o)(mu) eta(o)(nu) ; op("coef")(X, mu, nu) := (1/4) op("Tr")(P_(mu nu) X) ; op("pcombG")(c) := sum_(mu = 0)^3 sum_(nu = 0)^3 c_(mu nu) P_(mu nu) ; op("Teta")(o)(X) := op("pcombG")(eta_(o mu nu) op("coef")(X, mu, nu)) ; op("Uc") := (1/2)(1 - i(sigma_1 + sigma_2 + sigma_3)) ; op("sq")(U) := op("kron")(U, U) ; op("Ad")(X) := op("sq")(op("Uc")) X op("dagger")(op("sq")(op("Uc"))) ; op("real")(eps, rho) <=> Re op("vshare")(rho) <= eps or 1 - eps <= Re op("vshare")(rho) ; op("virtual")(eps, rho) <=> not op("real")(eps, rho) ; op("realB")(eps, rho) := op("leB")(Re op("vshare")(rho), eps) or op("leB")(1 - eps, Re op("vshare")(rho)) ; op("ind")(eps, rho) := 1 (op("realB")(eps, rho)) ; op("ind")(eps, rho) := 0 (else) ; op("phase")(eps, rho) := 0 (op("leB")(Re op("vshare")(rho), eps)) ; op("phase")(eps, rho) := 1 (else)
@basis D.QB.0.2, D.QB.0.1, D.BT.3.4, D.BT.3.3
@math The twist of the pair tier is a signature with the minus sign on the identity direction. Moving that sign to any one of the four directions gives the four signatures, and the twist they define is diagonal on the sixteen pair directions with the signature product as its eigenvalue: the identity signature reproduces the twist of the pair tier exactly, which the theorem tier states rather than assumes. The expansion coefficient is a quarter of the trace against a pair operator, the exact inverse of the sixteen-term expansion. The cyclic unitary is the exact Gaussian half of the identity minus the imaginary unit times the sum of the three Pauli directions; it cubes to minus the identity and its tensor square cubes to the identity, so the conjugation it induces has order three. A pair state is real at a threshold when its vector share sits in the low window or in the high window and virtual otherwise, and the pair phase reads the two windows as the two classic bits.
@phys The timelike direction is the one the cyclic conjugation leaves alone, and that is exactly what singles it out among the four signatures. A pair is real when its vector share is near the aligned or the anti-aligned pole and virtual between them: the threshold is where the ledger chooses between the two chiralities.
@decl Qubiticks.QB0.etaOf
@decl Qubiticks.QB0.etaOfPair
@decl Qubiticks.QB0.pauliCoef
@decl Qubiticks.QB0.pCombG
@decl Qubiticks.QB0.T_eta
@decl Qubiticks.QB0.U_c
@decl Qubiticks.QB0.kronSq
@decl Qubiticks.QB0.Ad_Uc
@decl Qubiticks.QB0.IsRealPair
@decl Qubiticks.QB0.IsVirtualPair
@decl Qubiticks.QB0.IsRealPairB
@decl Qubiticks.QB0.virtualInd
@decl Qubiticks.QB0.pairPhase
@decl Qubiticks.QB0.qThreeHalves
-/
/-!
@block T.QB.0.1 | Four Sectors, the Ten-Six Split and the Projections | Theorem | Math
@stmt (1) op("eqB")(A, B) <=> A approx B ; op("leB")(a, b) <=> a <= b ; op("ltB")(a, b) <=> a < b ; op("hermB")(A) <=> op("Herm")(A) ; (2) op("ev")(E_0) and op("ev")(Sigma) and op("ev")(op("Ehat5")(k)) and op("mx")(op("W")(i)) and op("sp")(op("J")(i)) and op("od")(op("K")(i)) ; (3) op("ev")(X) ==> exists c : [7] -> bb(Q) : X approx op("ppc")(c) ; op("mx")(X) ==> exists c : [3] -> bb(Q) : X approx op("pmc")(c) ; op("sp")(X) ==> exists c : [3] -> bb(Q) : X approx op("mpc")(c) ; op("od")(X) ==> exists c : [3] -> bb(Q) : X approx op("mmc")(c) ; (4) op("ppc")(c) approx 0 ==> forall k : c_k approx 0 ; op("pmc")(c) approx 0 ==> forall k : c_k approx 0 ; op("mpc")(c) approx 0 ==> forall k : c_k approx 0 ; op("mmc")(c) approx 0 ==> forall k : c_k approx 0 ; (5) 7 + 3 + 3 + 3 = 16 = C_q ; (6) 7 + 3 = 10 and 3 + 3 = 6 and 10 = 6 + 4 ; (7) op("S") approx (1/2)(1 + Sigma) ; (8) Pi_R approx (1/4)(3 + Sigma) ; (9) Pi_V approx (1/4)(1 - Sigma) ; (10) sum_(i = 0)^2 op("W")(i) op("W")(i) approx (3/2) + (1/2) Sigma ; sum_(i = 0)^2 op("W")(i) op("W")(i) approx 2 Pi_R ; (11) op("W")(i) Pi_V approx 0 ; (12) sum_(i = 0)^2 op("Ehat")(i, i) approx 0 ; (13) op("Herm")(A) ==> exists c : [16] -> bb(Q) : A approx op("comb")(c) ; (14) op("comb")(c) approx 0 ==> forall k : c_k approx 0
@basis D.QB.0.1, D.QB.0.2, D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The four joint eigenspaces of the swap and the twist are each exactly the rational span of their own generators, and each of the four spanning sets is independent, so the dimensions seven, three, three and three are exact and not merely upper bounds. The four add up to the sixteen directions of the pair capacity: ten are symmetric under the swap and six antisymmetric, and the difference of the two counts is four, which is the supertrace reading of the swap asymmetry. The projections are closed in exact shares: the swap operator is half of the identity plus the signature direction, the symmetric projector a quarter of three identities plus the signature direction, the antisymmetric projector a quarter of the identity minus it. The three boosts square to twice the symmetric projector and the boosts annihilate the antisymmetric projector, and the three diagonal quadrupoles cancel exactly, so the diagonal traceless slice is four-dimensional rather than five. The sixteen generators span every Hermitian matrix over the rational shares and are independent, so the pair algebra has exactly sixteen directions.
@phys The pair splits into four sectors of sizes seven, three, three and three, and the split is not even: the swap-symmetric side carries ten directions against six. That asymmetry is the supertrace, and it is what the ledger of the next stratum reads as the difference between the registered and the complementary side.
@proof op("comb")(c) := sum_(k = 0)^15 c_k op("gen")(k) ; op("coef")(op("gen")(j))(k) := delta_(j k) ; op("comb")(c) approx 0 ==> c_j approx 0 (forall j) | [D.QB.0.2, D.BT.3.3]
@proof op("S")(op("gen")(k)) approx op("sgn")(k) op("gen")(k) and op("T")(op("gen")(k)) approx op("tgs")(k) op("gen")(k) ; op("S")(op("comb")(c)) approx op("comb")(op("sgn") dot.c c) and op("T")(op("comb")(c)) approx op("comb")(op("tgs") dot.c c) | [D.QB.0.1, D.QB.0.2]
@proof op("ev")(X) and X approx op("comb")(c) ==> op("sgn")(k) c_k approx c_k ==> c_k approx 0 (op("sgn")(k) = -1) ; surviving seven coefficients reproduce op("ppc") ; surviving three reproduce op("pmc"), op("mpc"), op("mmc") | [D.QB.0.2, T.BT.3.3]
@proof op("S") := (1/2)(1 + Sigma) ; Pi_R := (1/4)(3 + Sigma) ; Pi_V := (1/4)(1 - Sigma) ; sum_(i = 0)^2 op("W")(i) op("W")(i) = (3/2) + (1/2) Sigma = 2 Pi_R ; op("W")(i) Pi_V = 0 ; sum_(i = 0)^2 op("Ehat")(i, i) = 0 | [D.QB.0.2, D.BT.3.4]
@decl Qubiticks.QB0.T_QB_0_0_hermB
@decl Qubiticks.QB0.T_QB_0_0_mEqB
@decl Qubiticks.QB0.T_QB_0_0_qLeB
@decl Qubiticks.QB0.T_QB_0_1_Ehat_sum
@decl Qubiticks.QB0.T_QB_0_1_PiR
@decl Qubiticks.QB0.T_QB_0_1_PiV
@decl Qubiticks.QB0.T_QB_0_1_S_mat
@decl Qubiticks.QB0.T_QB_0_1_W_PiV
@decl Qubiticks.QB0.T_QB_0_1_W_sq
@decl Qubiticks.QB0.T_QB_0_1_dim_sum
@decl Qubiticks.QB0.T_QB_0_1_generator_indep
@decl Qubiticks.QB0.T_QB_0_1_generator_sectors
@decl Qubiticks.QB0.T_QB_0_1_generator_span
@decl Qubiticks.QB0.T_QB_0_1_sector_indep
@decl Qubiticks.QB0.T_QB_0_1_sector_span
@decl Qubiticks.QB0.T_QB_0_1_supertrace
-/

/-!
@block T.QB.0.2 | The Bracket Table and the Center | Theorem | Math
@stmt (1) op("Herm")(op("bracket")(X, Y)) ; (2) op("bracket")(E_0, X) approx 0 ; (3) op("bracket")(op("W")(i), op("W")(j)) approx op("eps")(i, j, op("W")) ; (4) op("bracket")(op("J")(i), op("J")(j)) approx op("eps")(i, j, op("W")) ; (5) op("bracket")(op("K")(i), op("K")(j)) approx op("eps")(i, j, op("W")) ; (6) op("bracket")(Sigma, op("J")(i)) approx 4 op("K")(i) and op("bracket")(Sigma, op("K")(i)) approx -4 op("J")(i) and op("bracket")(Sigma, op("W")(i)) approx 0 ; (7) op("bracket")(op("J")(i), op("K")(j)) approx delta_(i j) Sigma - op("E")(i, j) ; (8) op("bracket")(op("W")(i), op("J")(j)) approx op("eps")(i, j, op("J")) and op("bracket")(op("W")(i), op("K")(j)) approx op("eps")(i, j, op("K")) ; (9) op("bracket")(op("W")(a), op("Ehat")(i, j)) approx op("hat")(a, i, j) ; (10) (forall Y : X Y - Y X approx 0) <=> exists c in bb(Q)[i] : X approx c E_0 ; (11) not (exists c : c != 0 and E_0 approx c Sigma) ; (12) op("Herm")(A) and op("Tr")(A) approx 0 ==> exists c : c_0 approx 0 and A approx op("comb")(c)
@basis D.QB.0.1, D.QB.0.2, D.BT.3.3, D.BT.3.4
@math The real bracket of the pair is closed on Hermitian matrices and the whole bracket table is finite and exact. The three boosts close with the Levi-Civita structure constants, so do the three rotations and so do the three twist generators; the signature direction acts on the rotations and on the twist generators as a quarter turn of the two-planes and annihilates the boosts; a rotation bracketed with a twist generator gives the signature direction on its diagonal and minus the symmetric combination off it; the boosts act on the rotations and on the twist generators as the adjoint representation of the three space directions, and on the five quadrupoles as the five-dimensional representation. The center of the algebra is exactly the identity direction, so a matrix that commutes with everything is a Gaussian multiple of the identity, and the identity direction is not a rational multiple of the signature direction, which is what makes the even and the odd parts of the sector picture genuinely distinct. The traceless Hermitian matrices are spanned by the fifteen generators that are not the identity direction, so the traceless part has dimension fifteen.
@phys The bracket table is the multiplication of the ledger's own algebra: three boosts, three rotations and three twist generators closing on themselves, with the signature direction turning one three into the other. The center is the single identity line, so nothing but the trace can be seen by every direction at once.
@proof op("bracket")(X, Y) := (-i)(X Y - Y X) ; op("dagger")(X) approx X and op("dagger")(Y) approx Y ==> op("dagger")(X Y - Y X) approx -(X Y - Y X) ==> op("Herm")(op("bracket")(X, Y)) | [D.QB.0.1, D.BT.3.3]
@proof op("W")(i) op("W")(j) - op("W")(j) op("W")(i) = i epsilon_(i j k) op("W")(k) ; op("J")(i) op("J")(j) - op("J")(j) op("J")(i) = i epsilon_(i j k) op("W")(k) ; op("K")(i) op("K")(j) - op("K")(j) op("K")(i) = i epsilon_(i j k) op("W")(k) | [D.QB.0.2]
@proof Sigma op("J")(i) - op("J")(i) Sigma = 4 i op("K")(i) ; Sigma op("K")(i) - op("K")(i) Sigma = -4 i op("J")(i) ; Sigma op("W")(i) - op("W")(i) Sigma = 0 ; op("J")(i) op("K")(j) - op("K")(j) op("J")(i) = i(delta_(i j) Sigma - op("E")(i, j)) | [D.QB.0.2]
@proof op("W")(a) op("Ehat")(i, j) - op("Ehat")(i, j) op("W")(a) = i op("hat")(a, i, j) ; X op("gen")(k) - op("gen")(k) X approx 0 (all k) ==> X approx c E_0 ; op("Herm")(A) and op("Tr")(A) approx 0 ==> A approx op("comb")(c) and c_0 approx 0 | [D.QB.0.2, D.BT.3.4]
@decl Qubiticks.QB0.T_QB_0_2_E0_ne_Sigma
@decl Qubiticks.QB0.T_QB_0_2_J_K
@decl Qubiticks.QB0.T_QB_0_2_J_alg
@decl Qubiticks.QB0.T_QB_0_2_K_alg
@decl Qubiticks.QB0.T_QB_0_2_Sigma_alg
@decl Qubiticks.QB0.T_QB_0_2_W_Ehat
@decl Qubiticks.QB0.T_QB_0_2_W_J
@decl Qubiticks.QB0.T_QB_0_2_W_K
@decl Qubiticks.QB0.T_QB_0_2_W_alg
@decl Qubiticks.QB0.T_QB_0_2_center
@decl Qubiticks.QB0.T_QB_0_2_center_E0
@decl Qubiticks.QB0.T_QB_0_2_herm
@decl Qubiticks.QB0.T_QB_0_2_traceless
-/
/-!
@block T.QB.0.3 | Thirty Frames, the Double Cover and the Obstruction | Theorem | Math
@stmt (1) op("len")(op("frames")) = 30 ; op("nodup")(op("frames")) ; (2) forall f : (f in op("frames")) <=> op("frame")(f_1, f_2, f_3, f_4) ; (3) forall f in op("frames") : op("Herm")(op("gamma")(f)) and op("gamma")(f) op("gamma")(f) approx 1 and op("Tr")(op("gamma")(f)) approx 0 and op("Tr")(op("pplus")(f)) approx 2 and op("Tr")(op("pminus")(f)) approx 2 ; (4) forall f in op("frames") : op("anti")(op("gamma")(f), op("pauli")(op("member")(f, k))) ; (5) op("len")(op("carry")(k)) = 2 ; (6) op("gamma")(op("F0")) approx P_(0 3) and op("gamma")(op("F0s")) approx -P_(0 3) and op("F0s") in op("frames") ; (7) op("gamma")(f) op("S") approx op("S") op("gamma")(f) <=> (exists i : op("gamma")(f) approx P_(i+1, i+1) or op("gamma")(f) approx -P_(i+1, i+1)) ; (8) (forall i : M op("W")(i) - op("W")(i) M approx 0) <=> (exists a, b : M approx a Pi_R + b Pi_V) ; (9) (forall i : M op("W")(i) + op("W")(i) M approx 0) <=> (exists c : M approx c Pi_V) ; (10) (a Pi_R + b Pi_V)^2 approx 1 ==> op("Tr")(a Pi_R + b Pi_V) != 0
@basis D.QB.0.3, D.QB.0.2, D.QB.0.1, D.BT.3.3, D.BT.3.4
@math The list of thirty Clifford frames is sound, complete and free of repetitions, and the count is exactly thirty, so the four strictly ordered mutually anticommuting directions are enumerated once rather than searched for. Every chirality operator of a frame is Hermitian, squares to the identity and is traceless, and its two projectors carry trace two each; it anticommutes with the four directions of its own frame. Every one of the fifteen Pauli directions is the chirality operator of exactly two frames up to sign, the double cover of the fifteen by the thirty. The canonical frame is order sensitive: read in the briefed order it gives plus one diagonal direction and read in increasing order it gives the negative of that direction, and both are named. The commutant of the three boosts is exactly the two-dimensional span of the two projectors and the anticommutant is exactly the antisymmetric projector alone; no combination of the two projectors is at once an involution and traceless, because the four possible traces are four, two, minus two and minus four, and that is the obstruction the next stratum consumes.
@phys Thirty frames cover fifteen directions twice: a chirality is not a direction, it is a direction up to sign, which is the double cover the pair needs. The boost commutant is two-dimensional and its anticommutant one-dimensional, and no traceless involution lives in that two-dimensional span.
@proof op("frames") := thirty tuples, written out ; op("frame")(a, b, c, d) <=> a < b and b < c and c < d and op("anti")(op("pauli")(x), op("pauli")(y)) (six pairs) ; op("len")(op("frames")) = 30 and op("nodup")(op("frames")) and (f in op("frames") <=> op("frame")(f)) | [D.QB.0.3]
@proof op("gamma")(f) := op("pauli")(f_1) op("pauli")(f_2) op("pauli")(f_3) op("pauli")(f_4) ; op("anti")(op("pauli")(x), op("pauli")(y)) and op("Herm")(op("pauli")(x)) ==> op("gamma")(f) op("gamma")(f) approx 1 and op("Tr")(op("gamma")(f)) approx 0 | [D.QB.0.3, D.BT.3.3]
@proof op("pplus")(f) := (1/2)(1 + op("gamma")(f)) ; op("pminus")(f) := (1/2)(1 - op("gamma")(f)) ; op("Tr")(op("gamma")(f)) = 0 ==> op("Tr")(op("pplus")(f)) = 2 and op("Tr")(op("pminus")(f)) = 2 ; op("gamma")(f) op("pauli")(x) + op("pauli")(x) op("gamma")(f) approx 0 | [D.QB.0.3, D.BT.3.4]
@proof op("carry")(k) := op("select")(op("gamma")(f) approx +-op("pauli")(k))(op("frames")) ; op("len")(op("carry")(k)) = 2 ; op("gamma")(op("F0")) = op("pauli")(0 3) and op("gamma")(op("F0s")) = -op("pauli")(0 3) | [D.QB.0.3]
@proof M op("W")(i) - op("W")(i) M approx 0 (forall i) <=> M approx a Pi_R + b Pi_V ; M op("W")(i) + op("W")(i) M approx 0 (forall i) <=> M approx c Pi_V ; (a Pi_R + b Pi_V)^2 approx 1 ==> op("Tr")(a Pi_R + b Pi_V) in {4, 2, -2, -4} ==> op("Tr")(a Pi_R + b Pi_V) != 0 | [D.QB.0.2, D.BT.3.4]
@decl Qubiticks.QB0.T_QB_0_3_F0
@decl Qubiticks.QB0.T_QB_0_3_W_anticommutant
@decl Qubiticks.QB0.T_QB_0_3_W_commutant
@decl Qubiticks.QB0.T_QB_0_3_W_obstruction
@decl Qubiticks.QB0.T_QB_0_3_chirality
@decl Qubiticks.QB0.T_QB_0_3_chirality_anticomm
@decl Qubiticks.QB0.T_QB_0_3_chirality_swap
@decl Qubiticks.QB0.T_QB_0_3_double_cover
@decl Qubiticks.QB0.T_QB_0_3_frame_count
@decl Qubiticks.QB0.T_QB_0_3_frames_complete
@decl Qubiticks.QB0.T_QB_0_3_frames_distinct
@decl Qubiticks.QB0.T_QB_0_3_frames_sound
-/

/-!
@block T.QB.0.4 | Twist Orbits, the Split, the Threshold and the Ceiling | Theorem | Math
@stmt (1) op("dagger")(op("Uc")) op("Uc") approx 1 ; (2) op("Uc") op("Uc") op("Uc") approx -1 ; (3) op("Uc")^6 approx 1 ; (4) op("sq")(op("Uc")) op("sq")(op("Uc")) op("sq")(op("Uc")) approx 1 ; (5) op("Ad")(P_(1 1)) approx P_(2 2) and op("Ad")(P_(2 2)) approx P_(3 3) and op("Ad")(P_(3 3)) approx P_(1 1) ; (6) op("Teta")(0)(X) approx op("T")(X) ; (7) op("Teta")(0)(op("Ad")(X)) approx op("Ad")(op("Teta")(0)(X)) ; (8) op("Ad")(op("Teta")(1)(X)) approx op("Teta")(2)(op("Ad")(X)) and op("Ad")(op("Teta")(2)(X)) approx op("Teta")(3)(op("Ad")(X)) and op("Ad")(op("Teta")(3)(X)) approx op("Teta")(1)(op("Ad")(X)) ; (9) op("real")(eps, rho) or op("virtual")(eps, rho) ; not (op("real")(eps, rho) and op("virtual")(eps, rho)) ; (10) 0 <= eps and eps <= 1 ==> op("real")(eps, (1/3) Pi_R) and op("real")(eps, Pi_V) ; (11) 0 <= eps and eps <= 1 ==> (op("virtual")(eps, rho_"circ") <=> eps < 1/4) ; (12) eps < 1/4 ==> eps < 1/2 and 1/2 < 1 - eps ; (13) 0 <= eps and eps < 1/4 ==> op("phase")(eps, (1/3) Pi_R) = 0 and sigma(op("phase")(eps, (1/3) Pi_R)) = 1 and op("phase")(eps, Pi_V) = 1 and sigma(op("phase")(eps, Pi_V)) = -1 ; (14) eps < 1/2 and op("real")(eps, rho) ==> (op("phase")(eps, rho) = 0 <=> Re op("V")(rho) <= eps) and (op("phase")(eps, rho) = 1 <=> 1 - eps <= Re op("V")(rho)) ; (15) D_tau(n) <= C_q <=> n <= 3 ; (16) 2 <= d and 4 <= 2 d ==> 0 < O(2 d)
@basis D.QB.0.4, D.QB.0.3, D.QB.0.2, D.BT.3.3, D.BT.3.4
@math The cyclic unitary is unitary, its cube is minus the identity and its sixth power is the identity, so it has order six; the tensor square cubes to the identity, which is why the conjugation of the pair algebra has order three, and that conjugation cycles the three space directions of the pair. The identity signature reproduces the twist of the pair tier exactly, that twist commutes with the cyclic conjugation and so leaves the timelike direction alone, and the cyclic conjugation carries the three spacelike signatures into each other, which is exactly what isolates the timelike one. The real and the virtual windows split the states exhaustively and exclusively at every threshold, the two extremes of the window are attained, the circular state is virtual exactly below the quarter threshold, and below that quarter the two windows are separated by the whole interval between them. The pair phase takes exactly the two classic bits, and it reads the low window as bit zero and the high window as bit one. The degree ceiling fits the pair capacity exactly up to the third rung, and every doubled rung from the second on overflows it by a positive amount.
@phys A half turn of the phase is what separates the aligned pole from the anti-aligned one, and the pair phase is the two-valued reading of that separation. Below the quarter threshold the circular state sits between the two windows, so the ledger cannot call it real, and above it the state falls into one window and the ledger can.
@proof op("Uc") := (1/2)(1 - i(sigma_1 + sigma_2 + sigma_3)) ; op("Uc") op("Uc") = (1/2)(-1 - i(sigma_1 + sigma_2 + sigma_3)) ; op("Uc")^3 = -1 and op("Uc")^6 = 1 ; op("sq")(op("Uc"))^3 = 1 | [D.QB.0.4, D.BT.3.3]
@proof op("Ad")(X) := op("sq")(op("Uc")) X op("dagger")(op("sq")(op("Uc"))) ; op("Ad")(P_(1 1)) = P_(2 2) and op("Ad")(P_(2 2)) = P_(3 3) and op("Ad")(P_(3 3)) = P_(1 1) | [D.QB.0.4, D.QB.0.2]
@proof op("Teta")(o)(X) := op("pcombG")(eta_(o mu nu) op("coef")(X, mu, nu)) ; eta_(0 mu nu) = (1, -1, -1, -1)_(mu nu) ==> op("Teta")(0)(X) = op("T")(X) ; op("Teta")(0)(op("Ad")(X)) = op("Ad")(op("Teta")(0)(X)) | [D.QB.0.4, D.QB.0.1]
@proof op("Ad")(op("Teta")(1)(X)) = op("Teta")(2)(op("Ad")(X)) and op("Ad")(op("Teta")(2)(X)) = op("Teta")(3)(op("Ad")(X)) and op("Ad")(op("Teta")(3)(X)) = op("Teta")(1)(op("Ad")(X)) | [D.QB.0.4]
@proof op("real")(eps, rho) or op("virtual")(eps, rho) ; not (op("real")(eps, rho) and op("virtual")(eps, rho)) ; Re op("V")(rho_"circ") = 1/4 ; op("virtual")(eps, rho_"circ") <=> eps < 1/4 | [D.QB.0.4, D.QB.0.1]
@proof op("phase")(eps, (1/3) Pi_R) = 0 and sigma(op("phase")(eps, (1/3) Pi_R)) = 1 ; op("phase")(eps, Pi_V) = 1 and sigma(op("phase")(eps, Pi_V)) = -1 ; D_tau(n) <= C_q <=> n <= 3 ; 2 <= d and 4 <= 2 d ==> 0 < O(2 d) | [D.QB.0.4, T.QB.0.1]
@decl Qubiticks.QB0.T_QB_0_4_Ad_cycle
@decl Qubiticks.QB0.T_QB_0_4_T_eta_comm
@decl Qubiticks.QB0.T_QB_0_4_T_eta_orbit
@decl Qubiticks.QB0.T_QB_0_4_T_eta_zero
@decl Qubiticks.QB0.T_QB_0_4_Uc_cube
@decl Qubiticks.QB0.T_QB_0_4_Uc_sixth
@decl Qubiticks.QB0.T_QB_0_4_Uc_unitary
@decl Qubiticks.QB0.T_QB_0_4_ceiling
@decl Qubiticks.QB0.T_QB_0_4_extremes
@decl Qubiticks.QB0.T_QB_0_4_phase
@decl Qubiticks.QB0.T_QB_0_4_split
@decl Qubiticks.QB0.T_QB_0_4_tensor_cube
@decl Qubiticks.QB0.T_QB_0_4_threshold
@decl Qubiticks.QB0.T_QB_0_4_window
-/
namespace Qubiticks

namespace QB0

/-! ## D.QB.0.0 — the exact Bool test layer

`check_all.sh` audits statements through the kernel, and a statement has to *decide*
its own instances to be checkable.  The Prop-valued predicates of BT.3b are
reducible, but instance search across `∀ i j : Fin n` is fragile.  The tier therefore
carries a small Bool-valued mirror of every test it needs, and each mirror is
tied back to its Prop by a stated link (see T.QB.0.0 below).  Nothing here
computes a quotient: an equality of shares is an equation of integers, and the
Bool test reads that equation directly. -/

-- The three share tests are written with an explicit `decide` for a measured
-- reason: the boolean equality operator on `Int` in this toolchain routes through
-- a decidable instance that carries Classical.choice, and a choice axiom in the
-- *type* of a definition is exactly what the statement audit of the gate hunts.
-- `decide` on the same integer equation, order or non-strict order is axiom free.

/-- Exact equality of two shares, as a Bool test. -/
def qEqB (a b : RatV3) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))

/-- Strict order of two shares, as a Bool test. -/
def qLtB (a b : RatV3) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Non-strict order of two shares, as a Bool test. -/
def qLeB (a b : RatV3) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Exact equality of two Gaussian rationals, as a Bool test. -/
def gEqB (z w : GaussianRat) : Bool := qEqB z.1 w.1 && qEqB z.2 w.2

/-- Pointwise equality of two square matrices, as a Bool test. -/
def mEqB {n : Nat} (A B : GMat n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => gEqB (A i j) (B i j)))

/-- Hermiticity of a square matrix, as a Bool test. -/
def hermB {n : Nat} (A : GMat n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => gEqB (A i j) (gConj (A j i))))

/-- A four-tuple of Pauli directions: the shape of a Clifford frame. -/
abbrev Frame := Fin 15 × Fin 15 × Fin 15 × Fin 15

/-- A local list filter with a Bool predicate: the ledger keeps its list algebra
in the tier instead of leaning on the shape of `List.filter` in this toolchain. -/
def filterFrames (p : Frame → Bool) : List Frame → List Frame
  | [] => []
  | f :: rest => if p f then f :: filterFrames p rest else filterFrames p rest

/-- The test layer agrees with the Prop layer: equality. -/
def T_QB_0_0_mEqB_stmt : Prop := ∀ (n : Nat) (A B : GMat n), mEqB A B = true ↔ mEq A B

/-- The test layer agrees with the Prop layer: hermiticity. -/
def T_QB_0_0_hermB_stmt : Prop := ∀ (n : Nat) (A : GMat n), hermB A = true ↔ mHerm A

/-- The test layer agrees with the Prop layer: order. -/
def T_QB_0_0_qLeB_stmt : Prop :=
  ∀ a b : RatV3, ((qLeB a b = true ↔ qLe a b) ∧ (qLtB a b = true ↔ qLt a b))

/-! ## D.QB.0.1 — signed (S, T) eigenspaces and the u(4) bracket

The swap conjugation S_op and the twist T_op of BT.3b are commuting involutions
of the sixteen-dimensional real space of Hermitian matrices.  Their four joint
eigenspaces are the sectors of the algebraic spine; the signs are the shares
plus one and minus one, so a sector is again a statement about integers. -/

/-- The plus sign of a sector: the share one. -/
def sPlus : RatV3 := qOne

/-- The minus sign of a sector: the share minus one. -/
def sMinus : RatV3 := qNeg qOne

/-- Membership in the (s, t) sector: Hermitian, an eigenvector of the swap
conjugation with eigenvalue s, and an eigenvector of the twist with eigenvalue t. -/
def InSector (s t : RatV3) (X : Mat4) : Prop :=
  IsHerm4 X ∧ mEq (S_op X) (mScale (gOfRat s) X) ∧ mEq (T_op X) (mScale (gOfRat t) X)

/-- The sector with both signs plus: the even, swap-symmetric, signature-positive part. -/
def E_pp (X : Mat4) : Prop := InSector sPlus sPlus X

/-- The sector (+, -): swap-symmetric, signature-negative. -/
def E_pm (X : Mat4) : Prop := InSector sPlus sMinus X

/-- The sector (-, +): swap-antisymmetric, signature-positive. -/
def E_mp (X : Mat4) : Prop := InSector sMinus sPlus X

/-- The sector (-, -): swap-antisymmetric, signature-negative. -/
def E_mm (X : Mat4) : Prop := InSector sMinus sMinus X

/-- The real Hermitian Lie bracket of u(4): minus the imaginary unit times the
commutator.  It sends two Hermitian matrices to a Hermitian matrix, which is
what makes the sixteen generators a real Lie algebra and not merely a spanning
set. -/
def u4Bracket (X Y : Mat4) : Mat4 := mScale (gNeg gI) (comm4 X Y)

/-! ## D.QB.0.2 — the sixteen generators

The spine of the algebra: the identity direction E0, the signature direction
Sigma, the five traceless symmetric quadrupoles E_hat, the three boosts W, the
three rotations J and the three twist generators K.  Wherever a closed form
exists it is a statement of T.QB.0.2, never a definition: J is built from the
Levi-Civita symbol by a finite sum, and the closed forms appear only as claims. -/

/-- The identity direction: the pair operator P 0 0, which is I4. -/
def E0 : Mat4 := P 0 0

/-- The signature direction: the sum of the three space-space directions. -/
def Sigma_op : Mat4 := mAdd (P 1 1) (mAdd (P 2 2) (P 3 3))

/-- The successor of a space index: 0, 1, 2 map to 1, 2, 3. -/
def succ3 (i : Fin 3) : Fin 4 := ⟨i.val + 1, by omega⟩

/-- The three boosts: the symmetric pair of a time-space direction. -/
def W (i : Fin 3) : Mat4 := mScale gHalf (mAdd (P 0 (succ3 i)) (P (succ3 i) 0))

/-- The Levi-Civita symbol on three indices, as an exact share: one for a cyclic
order, minus one for the reverse, zero when two indices agree. -/
def eps3 (a b c : Fin 3) : RatV3 :=
  if a = b ∨ a = c ∨ b = c then qZero
  else if (b.val + 3 - a.val) % 3 = 1 then qOne else qNeg qOne

/-- The three rotations, as the finite Levi-Civita sum over the space-space
directions.  No closed form is built in: that J 0 is half of P 2 3 minus P 3 2
is a claim, not a definition. -/
def J (i : Fin 3) : Mat4 :=
  mScale gHalf
    (mSum 4
      ((List.finRange 3).foldr
        (fun a acc =>
          (List.finRange 3).map
            (fun b => mScale (gOfRat (eps3 i a b)) (P (succ3 a) (succ3 b))) ++ acc)
        []))

/-- The three twist generators: the antisymmetric pair of a time-space direction. -/
def K (i : Fin 3) : Mat4 := mScale gHalf (mSub (P 0 (succ3 i)) (P (succ3 i) 0))

/-- The nine symmetric space-space combinations. -/
def E_sym (i j : Fin 3) : Mat4 :=
  mScale gHalf (mAdd (P (succ3 i) (succ3 j)) (P (succ3 j) (succ3 i)))

/-- The Kronecker delta on the three space directions, as an exact share. -/
def dlt3 (i j : Fin 3) : RatV3 := if i = j then qOne else qZero

/-- The traceless symmetric quadrupoles: the symmetric combination with a third
of the signature direction removed. -/
def E_hat (i j : Fin 3) : Mat4 :=
  mSub (E_sym i j) (mScale (gOfRat (qMul qThird (dlt3 i j))) Sigma_op)

/-- The explicit five-element basis of the traceless symmetric quadrupoles:
the two diagonal directions and the three distinct off-diagonal ones, exactly
as many as the traceless part of a symmetric three-by-three matrix. -/
def E_hat5 (k : Fin 5) : Mat4 :=
  if k.val = 0 then E_hat 0 0
  else if k.val = 1 then E_hat 1 1
  else if k.val = 2 then E_hat 0 1
  else if k.val = 3 then E_hat 0 2 else E_hat 1 2

/-- The sixteen generators, enumerated by their position. -/
def gen16Val (n : Nat) : Mat4 :=
  if n = 0 then E0
  else if n = 1 then Sigma_op
  else if n = 2 then E_hat5 0
  else if n = 3 then E_hat5 1
  else if n = 4 then E_hat5 2
  else if n = 5 then E_hat5 3
  else if n = 6 then E_hat5 4
  else if n = 7 then W 0
  else if n = 8 then W 1
  else if n = 9 then W 2
  else if n = 10 then J 0
  else if n = 11 then J 1
  else if n = 12 then J 2
  else if n = 13 then K 0
  else if n = 14 then K 1 else K 2

/-- The sixteen generators as a function of a Fin 16 index. -/
def gen16 (k : Fin 16) : Mat4 := gen16Val k.val

/-- The linear combination of the sixteen generators with rational coefficients. -/
def gen16Comb (c : Fin 16 → RatV3) : Mat4 :=
  mSum 4
    [ mScale (gOfRat (c 0)) (gen16 0), mScale (gOfRat (c 1)) (gen16 1),
      mScale (gOfRat (c 2)) (gen16 2), mScale (gOfRat (c 3)) (gen16 3),
      mScale (gOfRat (c 4)) (gen16 4), mScale (gOfRat (c 5)) (gen16 5),
      mScale (gOfRat (c 6)) (gen16 6), mScale (gOfRat (c 7)) (gen16 7),
      mScale (gOfRat (c 8)) (gen16 8), mScale (gOfRat (c 9)) (gen16 9),
      mScale (gOfRat (c 10)) (gen16 10), mScale (gOfRat (c 11)) (gen16 11),
      mScale (gOfRat (c 12)) (gen16 12), mScale (gOfRat (c 13)) (gen16 13),
      mScale (gOfRat (c 14)) (gen16 14), mScale (gOfRat (c 15)) (gen16 15) ]

/-- The dimensions of the four sectors, as the arities of their spanning
combinators below.  A claim that names a dimension only means something when
the combinator it measures is fixed, so the numbers live here and the spanning
statements of T.QB.0.1 are what make them true. -/
def ppDim : Nat := 7

/-- The dimension of the sector (+, -). -/
def pmDim : Nat := 3

/-- The dimension of the sector (-, +). -/
def mpDim : Nat := 3

/-- The dimension of the sector (-, -). -/
def mmDim : Nat := 3

/-- The number of generators, which is the pair capacity of the capacity tier. -/
def genDim : Nat := 16

/-- The combination of the seven sector-(+,+) generators. -/
def ppComb (c : Fin 7 → RatV3) : Mat4 :=
  mSum 4
    [ mScale (gOfRat (c 0)) E0, mScale (gOfRat (c 1)) Sigma_op,
      mScale (gOfRat (c 2)) (E_hat 0 0), mScale (gOfRat (c 3)) (E_hat 1 1),
      mScale (gOfRat (c 4)) (E_hat 0 1), mScale (gOfRat (c 5)) (E_hat 0 2),
      mScale (gOfRat (c 6)) (E_hat 1 2) ]

/-- The combination of the three sector-(+,-) generators. -/
def pmComb (c : Fin 3 → RatV3) : Mat4 :=
  mSum 4 [ mScale (gOfRat (c 0)) (W 0), mScale (gOfRat (c 1)) (W 1),
           mScale (gOfRat (c 2)) (W 2) ]

/-- The combination of the three sector-(-,+) generators. -/
def mpComb (c : Fin 3 → RatV3) : Mat4 :=
  mSum 4 [ mScale (gOfRat (c 0)) (J 0), mScale (gOfRat (c 1)) (J 1),
           mScale (gOfRat (c 2)) (J 2) ]

/-- The combination of the three sector-(-,-) generators. -/
def mmComb (c : Fin 3 → RatV3) : Mat4 :=
  mSum 4 [ mScale (gOfRat (c 0)) (K 0), mScale (gOfRat (c 1)) (K 1),
           mScale (gOfRat (c 2)) (K 2) ]

/-- The Levi-Civita combination of a three-element family: eps i j k times F k,
summed over the three space directions. -/
def epsComb (i j : Fin 3) (F : Fin 3 → Mat4) : Mat4 :=
  mSum 4
    [ mScale (gOfRat (eps3 i j 0)) (F 0), mScale (gOfRat (eps3 i j 1)) (F 1),
      mScale (gOfRat (eps3 i j 2)) (F 2) ]

/-- The bracket of a boost with a quadrupole: eps a i k times E_hat k j plus
eps a j k times E_hat i k, summed over the space directions. -/
def hatBracket (a i j : Fin 3) : Mat4 :=
  mAdd
    (mSum 4
      [ mScale (gOfRat (eps3 a i 0)) (E_hat 0 j), mScale (gOfRat (eps3 a i 1)) (E_hat 1 j),
        mScale (gOfRat (eps3 a i 2)) (E_hat 2 j) ])
    (mSum 4
      [ mScale (gOfRat (eps3 a j 0)) (E_hat i 0), mScale (gOfRat (eps3 a j 1)) (E_hat i 1),
        mScale (gOfRat (eps3 a j 2)) (E_hat i 2) ])

/-! ## D.QB.0.3 — thirty Clifford frames

The fifteen non-identity pair operators are the Pauli directions of the pair.
A Clifford frame is a set of four strictly ordered directions whose pair
operators pairwise anticommute.  The chirality operator is their product, and
the two projectors are its half sum and half difference with the identity; the
sign of the product depends on the order in which the four factors are read,
which is why the tuple below is ordered and why the canonical frame is stated
in the briefed order rather than in increasing order. -/

/-- The fifteen Pauli directions, in lexicographic order of their index pair,
with the identity direction removed.  Position k holds the pair whose flat
position among the sixteen pair operators is k + 1. -/
def pauli15 : List (Fin 4 × Fin 4) :=
  [ (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
    (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3) ]

/-- The first index of the k-th Pauli direction. -/
def pauliMu (k : Fin 15) : Fin 4 := ⟨(k.val + 1) / 4, by omega⟩

/-- The second index of the k-th Pauli direction. -/
def pauliNu (k : Fin 15) : Fin 4 := ⟨(k.val + 1) % 4, by omega⟩

/-- The k-th Pauli direction as a pair operator. -/
def pauliP (k : Fin 15) : Mat4 := P (pauliMu k) (pauliNu k)

/-- Two matrices anticommute when their anticommutator vanishes. -/
def anticomm4 (A B : Mat4) : Prop := mEq (mAdd (mMul A B) (mMul B A)) (mZero 4)

/-- Anticommutation as a Bool test. -/
def anticomm4B (A B : Mat4) : Bool := mEqB (mAdd (mMul A B) (mMul B A)) (mZero 4)

/-- A Clifford frame: four strictly ordered Pauli directions whose pair
operators pairwise anticommute, all six pairs checked. -/
def IsCliffordFrame (a b c d : Fin 15) : Prop :=
  a < b ∧ b < c ∧ c < d ∧
  anticomm4 (pauliP a) (pauliP b) ∧ anticomm4 (pauliP a) (pauliP c) ∧
  anticomm4 (pauliP a) (pauliP d) ∧ anticomm4 (pauliP b) (pauliP c) ∧
  anticomm4 (pauliP b) (pauliP d) ∧ anticomm4 (pauliP c) (pauliP d)

/-- The explicit decidable list of the thirty Clifford frames, each written as
the four positions of its directions in increasing order. -/
def allFrames : List Frame :=
  [ (0, 1, 6, 10), (0, 1, 6, 14), (0, 1, 10, 14), (0, 2, 5, 9), (0, 2, 5, 13),
    (0, 2, 9, 13), (0, 5, 9, 13), (0, 6, 10, 14), (1, 2, 4, 8), (1, 2, 4, 12),
    (1, 2, 8, 12), (1, 4, 8, 12), (1, 6, 10, 14), (2, 4, 8, 12), (2, 5, 9, 13),
    (3, 7, 12, 13), (3, 7, 12, 14), (3, 7, 13, 14), (3, 8, 9, 10), (3, 8, 9, 11),
    (3, 8, 10, 11), (3, 9, 10, 11), (3, 12, 13, 14), (4, 5, 6, 7), (4, 5, 6, 11),
    (4, 5, 7, 11), (4, 6, 7, 11), (5, 6, 7, 11), (7, 12, 13, 14), (8, 9, 10, 11) ]

/-- The k-th member of a frame. -/
def frameMember (f : Frame) (k : Fin 4) : Fin 15 :=
  if k.val = 0 then f.1
  else if k.val = 1 then f.2.1
  else if k.val = 2 then f.2.2.1 else f.2.2.2

/-- The chirality operator of a frame: the product of its four pair operators,
read in the order of the tuple. -/
def gammaF (f : Frame) : Mat4 :=
  mMul (mMul (mMul (pauliP f.1) (pauliP f.2.1)) (pauliP f.2.2.1)) (pauliP f.2.2.2)

/-- The positive chirality projector: half of the identity plus the chirality
operator. -/
def P_plus (f : Frame) : Mat4 := mScale gHalf (mAdd I4 (gammaF f))

/-- The negative chirality projector: half of the identity minus the chirality
operator. -/
def P_minus (f : Frame) : Mat4 := mScale gHalf (mSub I4 (gammaF f))

/-- The canonical frame, read in the briefed order: the directions P 1 2, P 2 2,
P 3 2 and P 0 1, whose positions in the fifteen-direction list are 5, 9, 13 and
0.  The product is read in exactly this order, and that order is what makes the
chirality operator come out as plus P 0 3 rather than as its negative. -/
def F0 : Frame := (5, 9, 13, 0)

/-- The same four directions in strictly increasing order. -/
def F0sorted : Frame := (0, 5, 9, 13)

/-- The frames whose chirality operator is plus or minus a fixed Pauli
direction: the double cover of the fifteen directions by the thirty frames. -/
def framesCarrying (k : Fin 15) : List Frame :=
  filterFrames
    (fun f => mEqB (gammaF f) (pauliP k) || mEqB (gammaF f) (mNeg (pauliP k)))
    allFrames

/-! ## D.QB.0.4 — generalized signatures, the cyclic unitary, real and virtual pairs

The twist of BT.3b is the signature with the minus sign on the identity direction.
Moving that minus sign to any one of the four directions gives the four
generalized signatures, and the twist they define is a diagonal map on the
sixteen pair directions rather than a conjugation: no Pauli conjugation flips
exactly one direction, so the definition expands in the pair basis and the fact
that the identity signature reproduces T_op is a statement, not a definition.

The cyclic unitary is the exact Gaussian half of the identity minus the imaginary
unit times the sum of the three Pauli directions.  It satisfies U_c^3 = -I2, so
the conjugation it induces has order three; the minus sign is carried by the
scalar and cancels in the tensor square. -/

/-- The generalized signature: minus one on the direction o, plus one elsewhere. -/
def etaOf (o : Fin 4) (a : Fin 4) : RatV3 := if a = o then qNeg qOne else qOne

/-- The signature product on a pair of directions. -/
def etaOfPair (o : Fin 4) (mu nu : Fin 4) : RatV3 := qMul (etaOf o mu) (etaOf o nu)

/-- The expansion coefficient of a matrix along a pair operator: a quarter of
the trace against that operator.  This is the exact inverse of the sixteen-term
expansion of BT.3b. -/
def pauliCoef (X : Mat4) (mu nu : Fin 4) : GaussianRat :=
  gMul gQuarter (tr4 (mMul (P mu nu) X))

/-- A combination of the sixteen pair operators with Gaussian coefficients. -/
def pCombG (c : Fin 4 → Fin 4 → GaussianRat) : Mat4 :=
  mSum 4
    ((List.finRange 4).foldr
      (fun mu acc => (List.finRange 4).map (fun nu => mScale (c mu nu) (P mu nu)) ++ acc)
      [])

/-- The generalized twist: the identity on every pair direction except that the
signature product multiplies its coefficient.  At the identity direction this
reproduces the twist of BT.3b. -/
def T_eta (o : Fin 4) (X : Mat4) : Mat4 :=
  pCombG (fun mu nu => gMul (gOfRat (etaOfPair o mu nu)) (pauliCoef X mu nu))

/-- The exact cyclic unitary of the one-qubit algebra: half of the identity
minus the imaginary unit times the sum of the three Pauli directions. -/
def U_c : Mat2 :=
  mScale gHalf (mSub sigma0 (mScale gI (mAdd sigma1 (mAdd sigma2 sigma3))))

/-- The Kronecker square of a one-qubit matrix. -/
def kronSq (U : Mat2) : Mat4 := kron U U

/-- Conjugation by the cyclic unitary, acting on the pair algebra. -/
def Ad_Uc (X : Mat4) : Mat4 := mMul (mMul (kronSq U_c) X) (dagger (kronSq U_c))

/-- A pair state is real at threshold eps_q when its vector share sits in the
low window or in the high window. -/
def IsRealPair (eps_q : RatV3) (rho : Mat4) : Prop :=
  qLe (gRe (pV rho)) eps_q ∨ qLe (qSub qOne eps_q) (gRe (pV rho))

/-- A pair state is virtual at threshold eps_q when its vector share sits in
neither window. -/
def IsVirtualPair (eps_q : RatV3) (rho : Mat4) : Prop := ¬ IsRealPair eps_q rho

/-- The same test as a Bool. -/
def IsRealPairB (eps_q : RatV3) (rho : Mat4) : Bool :=
  qLeB (gRe (pV rho)) eps_q || qLeB (qSub qOne eps_q) (gRe (pV rho))

/-- The real/virtual indicator as a bit: one on the real branch at this
threshold and zero on the virtual branch.  This is the indicator the previous
draft called the pair phase. -/
def virtualInd (eps_q : RatV3) (rho : Mat4) : A2.Bit :=
  if IsRealPairB eps_q rho then A2.one else A2.zero

/-- The binary pair phase of a real pair: the low window of the vector share
carries the classic bit zero, whose registration sign is plus one, and the high
window carries the classic bit one, whose registration sign is minus one.  The
threshold is the boundary of the low window, so a pair whose share sits below it
is in phase zero and a pair above it is in phase one. -/
def pairPhase (eps_q : RatV3) (rho : Mat4) : A2.Bit :=
  if qLeB (gRe (pV rho)) eps_q then A2.zero else A2.one

/-- Three halves of the share line, exactly. -/
def qThreeHalves : RatV3 := ⟨3, 2, by decide⟩

/-! ## T.QB.0.1 — four sectors, the 10/6 swap asymmetry and the projections -/

/-- Every generator lies in its own sector: E0, Sigma and the five quadrupoles
in (+,+), the boosts in (+,-), the rotations in (-,+) and the twist generators
in (-,-). -/
def T_QB_0_1_generator_sectors_stmt : Prop :=
  E_pp E0 ∧ E_pp Sigma_op ∧ (∀ k : Fin 5, E_pp (E_hat5 k)) ∧
  (∀ i : Fin 3, E_pm (W i)) ∧ (∀ i : Fin 3, E_mp (J i)) ∧ (∀ i : Fin 3, E_mm (K i))

/-- Each sector is exactly the rational span of its own generators. -/
def T_QB_0_1_sector_span_stmt : Prop :=
  (∀ X : Mat4, E_pp X → ∃ c : Fin ppDim → RatV3, mEq X (ppComb c)) ∧
  (∀ X : Mat4, E_pm X → ∃ c : Fin pmDim → RatV3, mEq X (pmComb c)) ∧
  (∀ X : Mat4, E_mp X → ∃ c : Fin mpDim → RatV3, mEq X (mpComb c)) ∧
  (∀ X : Mat4, E_mm X → ∃ c : Fin mmDim → RatV3, mEq X (mmComb c))

/-- Each sector's spanning set is independent, so the dimensions are exactly
(7, 3, 3, 3) and not merely bounded by them. -/
def T_QB_0_1_sector_indep_stmt : Prop :=
  (∀ c : Fin ppDim → RatV3, mEq (ppComb c) (mZero 4) → ∀ k, qEq (c k) qZero) ∧
  (∀ c : Fin pmDim → RatV3, mEq (pmComb c) (mZero 4) → ∀ k, qEq (c k) qZero) ∧
  (∀ c : Fin mpDim → RatV3, mEq (mpComb c) (mZero 4) → ∀ k, qEq (c k) qZero) ∧
  (∀ c : Fin mmDim → RatV3, mEq (mmComb c) (mZero 4) → ∀ k, qEq (c k) qZero)

/-- The sixteen generators span every Hermitian matrix over the rationals. -/
def T_QB_0_1_generator_span_stmt : Prop :=
  ∀ A : Mat4, IsHerm4 A → ∃ c : Fin genDim → RatV3, mEq A (gen16Comb c)

/-- The sixteen generators are independent, so the Hermitian algebra has exactly
the sixteen directions of the pair channel. -/
def T_QB_0_1_generator_indep_stmt : Prop :=
  ∀ c : Fin genDim → RatV3, mEq (gen16Comb c) (mZero 4) → ∀ k, qEq (c k) qZero

/-- The four sector dimensions add up to the capacity of the pair channel. -/
def T_QB_0_1_dim_sum_stmt : Prop :=
  ppDim + pmDim + mpDim + mmDim = genDim ∧ genDim = C_q

/-- The swap asymmetry: seven plus three generators are swap-symmetric and three
plus three are antisymmetric, and their difference is the supertrace. -/
def T_QB_0_1_supertrace_stmt : Prop :=
  ppDim + pmDim = 10 ∧ mpDim + mmDim = 6 ∧ ppDim + pmDim = (mpDim + mmDim) + 4

/-- The swap operator is half of the identity plus the signature direction. -/
def T_QB_0_1_S_mat_stmt : Prop := mEq S_mat (mScale gHalf (mAdd E0 Sigma_op))

/-- The symmetric projector is a quarter of three identities plus the signature
direction. -/
def T_QB_0_1_PiR_stmt : Prop :=
  mEq PiR (mScale gQuarter (mAdd (mScale (gOfRat qThree) E0) Sigma_op))

/-- The antisymmetric projector is a quarter of the identity minus the signature
direction. -/
def T_QB_0_1_PiV_stmt : Prop := mEq PiV (mScale gQuarter (mSub E0 Sigma_op))

/-- The sum of the squared boosts is three halves of the identity plus half the
signature direction, which is twice the symmetric projector. -/
def T_QB_0_1_W_sq_stmt : Prop :=
  mEq (mAdd (mMul (W 0) (W 0)) (mAdd (mMul (W 1) (W 1)) (mMul (W 2) (W 2))))
      (mAdd (mScale (gOfRat qThreeHalves) E0) (mScale gHalf Sigma_op)) ∧
  mEq (mAdd (mMul (W 0) (W 0)) (mAdd (mMul (W 1) (W 1)) (mMul (W 2) (W 2))))
      (mScale (gOfRat qTwo) PiR)

/-- Every boost annihilates the antisymmetric projector. -/
def T_QB_0_1_W_PiV_stmt : Prop := ∀ i : Fin 3, mEq (mMul (W i) PiV) (mZero 4)

/-- The three diagonal quadrupoles cancel exactly: the traceless part is
four-dimensional in its diagonal slice, not five. -/
def T_QB_0_1_Ehat_sum_stmt : Prop :=
  mEq (mAdd (E_hat 0 0) (mAdd (E_hat 1 1) (E_hat 2 2))) (mZero 4)

/-! ## T.QB.0.2 — the u(4) bracket table and the even-sector algebra -/

/-- The bracket of two Hermitian matrices is Hermitian: the algebra is real. -/
def T_QB_0_2_herm_stmt : Prop :=
  ∀ X Y : Mat4, IsHerm4 X → IsHerm4 Y → IsHerm4 (u4Bracket X Y)

/-- The identity direction is central. -/
def T_QB_0_2_center_E0_stmt : Prop := ∀ X : Mat4, mEq (u4Bracket E0 X) (mZero 4)

/-- The boosts close on themselves with the Levi-Civita structure constants. -/
def T_QB_0_2_W_alg_stmt : Prop :=
  ∀ i j : Fin 3, mEq (u4Bracket (W i) (W j)) (epsComb i j W)

/-- The signature direction acts on the rotations and the twist generators. -/
def T_QB_0_2_Sigma_alg_stmt : Prop :=
  (∀ i : Fin 3, mEq (u4Bracket Sigma_op (J i)) (mScale (gOfRat qFour) (K i))) ∧
  (∀ i : Fin 3, mEq (u4Bracket Sigma_op (K i)) (mScale (gOfRat (qNeg qFour)) (J i))) ∧
  (∀ i : Fin 3, mEq (u4Bracket Sigma_op (W i)) (mZero 4))

/-- The rotations close with the same Levi-Civita structure constants. -/
def T_QB_0_2_J_alg_stmt : Prop :=
  ∀ i j : Fin 3, mEq (u4Bracket (J i) (J j)) (epsComb i j W)

/-- The twist generators close with the same Levi-Civita structure constants. -/
def T_QB_0_2_K_alg_stmt : Prop :=
  ∀ i j : Fin 3, mEq (u4Bracket (K i) (K j)) (epsComb i j W)

/-- A rotation bracketed with a twist generator gives the signature direction on
the diagonal and minus the symmetric combination off it. -/
def T_QB_0_2_J_K_stmt : Prop :=
  ∀ i j : Fin 3,
    mEq (u4Bracket (J i) (K j)) (mSub (mScale (gOfRat (dlt3 i j)) Sigma_op) (E_sym i j))

/-- The boosts act on the rotations as the adjoint representation. -/
def T_QB_0_2_W_J_stmt : Prop :=
  ∀ i j : Fin 3, mEq (u4Bracket (W i) (J j)) (epsComb i j J)

/-- The boosts act on the twist generators as the adjoint representation. -/
def T_QB_0_2_W_K_stmt : Prop :=
  ∀ i j : Fin 3, mEq (u4Bracket (W i) (K j)) (epsComb i j K)

/-- The boosts act on the quadrupoles: the five-dimensional representation. -/
def T_QB_0_2_W_Ehat_stmt : Prop :=
  ∀ a i j : Fin 3, mEq (u4Bracket (W a) (E_hat i j)) (hatBracket a i j)

/-- The center of the algebra is exactly the identity direction: a matrix
commutes with everything if and only if it is a Gaussian multiple of E0. -/
def T_QB_0_2_center_stmt : Prop :=
  ∀ X : Mat4, (∀ Y : Mat4, mEq (comm4 X Y) (mZero 4)) ↔ ∃ c : GaussianRat, mEq X (mScale c E0)

/-- The identity direction is not a rational multiple of the signature direction,
so the two directions the sector picture singles out are genuinely distinct. -/
def T_QB_0_2_E0_ne_Sigma_stmt : Prop :=
  ¬ ∃ c : RatV3, (¬ qEq c qZero) ∧ mEq E0 (mScale (gOfRat c) Sigma_op)

/-- The traceless part of the Hermitian algebra is spanned by the fifteen
generators other than the identity direction, so it has dimension fifteen. -/
def T_QB_0_2_traceless_stmt : Prop :=
  ∀ A : Mat4, IsHerm4 A → gEq (tr4 A) gZero →
    ∃ c : Fin genDim → RatV3, qEq (c ⟨0, by decide⟩) qZero ∧ mEq A (gen16Comb c)

/-! ## T.QB.0.3 — thirty Clifford frames and the W-commutant obstruction -/

/-- A combination of the two projectors: a times the symmetric one plus b times
the antisymmetric one.  Stated as a top-level definition so that no statement
carries a local binding in its type. -/
def projComb (a b : GaussianRat) : Mat4 := mAdd (mScale a PiR) (mScale b PiV)

/-- There are exactly thirty Clifford frames. -/
def T_QB_0_3_frame_count_stmt : Prop := allFrames.length = 30

/-- Every frame in the list is a Clifford frame. -/
def T_QB_0_3_frames_sound_stmt : Prop :=
  ∀ f : Frame, f ∈ allFrames → IsCliffordFrame f.1 f.2.1 f.2.2.1 f.2.2.2

/-- The list is complete: every Clifford frame occurs in it. -/
def T_QB_0_3_frames_complete_stmt : Prop :=
  ∀ a b c d : Fin 15, IsCliffordFrame a b c d → (a, b, c, d) ∈ allFrames

/-- The frames are distinct. -/
def T_QB_0_3_frames_distinct_stmt : Prop := allFrames.Nodup

/-- Every chirality operator is Hermitian, squares to the identity and is
traceless, and its two projectors each carry trace two. -/
def T_QB_0_3_chirality_stmt : Prop :=
  ∀ f : Frame, f ∈ allFrames →
    IsHerm4 (gammaF f) ∧ mEq (mMul (gammaF f) (gammaF f)) I4 ∧
    gEq (tr4 (gammaF f)) gZero ∧
    gEq (tr4 (P_plus f)) (gOfRat qTwo) ∧ gEq (tr4 (P_minus f)) (gOfRat qTwo)

/-- Every chirality operator anticommutes with the four directions of its own
frame. -/
def T_QB_0_3_chirality_anticomm_stmt : Prop :=
  ∀ f : Frame, f ∈ allFrames → ∀ k : Fin 4, anticomm4 (gammaF f) (pauliP (frameMember f k))

/-- The double cover: each of the fifteen Pauli directions is the chirality
operator of exactly two frames, up to sign. -/
def T_QB_0_3_double_cover_stmt : Prop := ∀ k : Fin 15, (framesCarrying k).length = 2

/-- The canonical frame is the four directions P 1 2, P 2 2, P 3 2, P 0 1, and
its chirality operator is plus P 0 3 when it is read in that order and minus
P 0 3 when it is read in increasing order. -/
def T_QB_0_3_F0_stmt : Prop :=
  mEq (pauliP F0.1) (P 1 2) ∧ mEq (pauliP F0.2.1) (P 2 2) ∧
  mEq (pauliP F0.2.2.1) (P 3 2) ∧ mEq (pauliP F0.2.2.2) (P 0 1) ∧
  mEq (gammaF F0) (P 0 3) ∧ mEq (gammaF F0sorted) (mNeg (P 0 3)) ∧
  F0sorted ∈ allFrames

/-- A chirality operator commutes with the swap exactly when it is plus or minus
one of the three diagonal directions of the space part. -/
def T_QB_0_3_chirality_swap_stmt : Prop :=
  ∀ f : Frame, f ∈ allFrames →
    (mEq (comm4 (gammaF f) S_mat) (mZero 4) ↔
      ∃ i : Fin 3,
        mEq (gammaF f) (P (succ3 i) (succ3 i)) ∨
        mEq (gammaF f) (mNeg (P (succ3 i) (succ3 i))))

/-- The commutant of the three boosts is exactly the span of the two projectors. -/
def T_QB_0_3_W_commutant_stmt : Prop :=
  ∀ M : Mat4,
    (∀ i : Fin 3, mEq (comm4 M (W i)) (mZero 4)) ↔
      ∃ a b : GaussianRat, mEq M (mAdd (mScale a PiR) (mScale b PiV))

/-- The anticommutant of the three boosts is exactly the antisymmetric projector. -/
def T_QB_0_3_W_anticommutant_stmt : Prop :=
  ∀ M : Mat4,
    (∀ i : Fin 3, mEq (mAdd (mMul M (W i)) (mMul (W i) M)) (mZero 4)) ↔
      ∃ c : GaussianRat, mEq M (mScale c PiV)

/-- No combination of the two projectors is at once an involution and traceless:
the four possible traces are four, two, minus two and minus four. -/
def T_QB_0_3_W_obstruction_stmt : Prop :=
  ∀ a b : GaussianRat,
    mEq (mMul (projComb a b) (projComb a b)) I4 → ¬ gEq (tr4 (projComb a b)) gZero

/-! ## T.QB.0.4 — twist orbits, the exclusive split, the threshold and the ceiling -/

/-- The cyclic unitary is unitary. -/
def T_QB_0_4_Uc_unitary_stmt : Prop := mEq (mMul (dagger U_c) U_c) I2

/-- The cyclic unitary cubes to minus the identity, which is why the conjugation
it induces has order three. -/
def T_QB_0_4_Uc_cube_stmt : Prop := mEq (mMul (mMul U_c U_c) U_c) (mNeg I2)

/-- The sixth power is the identity: the unitary has order six. -/
def T_QB_0_4_Uc_sixth_stmt : Prop :=
  mEq (mMul (mMul (mMul U_c U_c) U_c) (mMul (mMul U_c U_c) U_c)) I2

/-- The tensor square of the cyclic unitary cubes to the identity, so the
conjugation of the pair algebra has order three. -/
def T_QB_0_4_tensor_cube_stmt : Prop :=
  mEq (mMul (mMul (kronSq U_c) (kronSq U_c)) (kronSq U_c)) I4

/-- The conjugation cycles the three space directions of the pair. -/
def T_QB_0_4_Ad_cycle_stmt : Prop :=
  mEq (Ad_Uc (P 1 1)) (P 2 2) ∧ mEq (Ad_Uc (P 2 2)) (P 3 3) ∧
  mEq (Ad_Uc (P 3 3)) (P 1 1)

/-- The identity-signature twist is the twist of BT.3b. -/
def T_QB_0_4_T_eta_zero_stmt : Prop := ∀ X : Mat4, mEq (T_eta 0 X) (T_op X)

/-- The identity-signature twist commutes with the cyclic conjugation, so the
timelike direction is left alone. -/
def T_QB_0_4_T_eta_comm_stmt : Prop :=
  ∀ X : Mat4, mEq (T_eta 0 (Ad_Uc X)) (Ad_Uc (T_eta 0 X))

/-- The cyclic conjugation carries the three spacelike signatures into each
other, which is exactly what isolates the timelike direction. -/
def T_QB_0_4_T_eta_orbit_stmt : Prop :=
  (∀ X : Mat4, mEq (Ad_Uc (T_eta 1 X)) (T_eta 2 (Ad_Uc X))) ∧
  (∀ X : Mat4, mEq (Ad_Uc (T_eta 2 X)) (T_eta 3 (Ad_Uc X))) ∧
  (∀ X : Mat4, mEq (Ad_Uc (T_eta 3 X)) (T_eta 1 (Ad_Uc X)))

/-- The split is exhaustive and exclusive at every threshold and every state. -/
def T_QB_0_4_split_stmt : Prop :=
  (∀ eps_q : RatV3, ∀ rho : Mat4, IsRealPair eps_q rho ∨ IsVirtualPair eps_q rho) ∧
  (∀ eps_q : RatV3, ∀ rho : Mat4, ¬ (IsRealPair eps_q rho ∧ IsVirtualPair eps_q rho))

/-- The two extremes of the window are attained: the vanishing share of a third
of the symmetric projector and the unit share of the antisymmetric projector are
real at every threshold. -/
def T_QB_0_4_extremes_stmt : Prop :=
  ∀ eps_q : RatV3, qLe qZero eps_q → qLe eps_q qOne →
    IsRealPair eps_q (mScale gThird PiR) ∧ IsRealPair eps_q PiV

/-- The circular state is virtual exactly below the quarter threshold. -/
def T_QB_0_4_threshold_stmt : Prop :=
  ∀ eps_q : RatV3, qLe qZero eps_q → qLe eps_q qOne →
    (IsVirtualPair eps_q rho_circ ↔ qLt eps_q qQuarter)

/-- Below the quarter threshold the two windows are separated by the whole
interval between them. -/
def T_QB_0_4_window_stmt : Prop :=
  ∀ eps_q : RatV3, qLt eps_q qQuarter → qLt eps_q qHalf ∧ qLt qHalf (qSub qOne eps_q)

/-- The pair phase takes exactly the two shares zero and one, and it is zero
exactly on the real branch. -/
def T_QB_0_4_phase_stmt : Prop :=
  (∀ eps_q : RatV3, qLe qZero eps_q → qLt eps_q qQuarter →
    pairPhase eps_q (mScale gThird PiR) = A2.zero ∧
    A2.sigma (pairPhase eps_q (mScale gThird PiR)) = 1 ∧
    pairPhase eps_q PiV = A2.one ∧
    A2.sigma (pairPhase eps_q PiV) = -1) ∧
  (∀ (eps_q : RatV3) (rho : Mat4), qLt eps_q qHalf → IsRealPair eps_q rho →
    (pairPhase eps_q rho = A2.zero ↔ qLe (gRe (pV rho)) eps_q) ∧
    (pairPhase eps_q rho = A2.one ↔ qLe (qSub qOne eps_q) (gRe (pV rho))))

/-- The degree ceiling and the pair-sharing overflow: the rung count fits the
capacity exactly up to the third rung, and every doubled rung from the second
on overflows it by a positive amount. -/
def T_QB_0_4_ceiling_stmt : Prop :=
  (∀ n : Nat, D_tau n ≤ C_q ↔ n ≤ 3) ∧
  (∀ d : Nat, 2 ≤ d → 4 ≤ 2 * d → 0 < O (2 * d))

-- The Prop-valued predicates are transparent for elaboration, so a later proof
-- can unfold them and read a share equality as an integer identity.  The
-- attributes are stated after the definitions so that no annotation line starts
-- with the ledger sigil.
attribute [reducible] qEqB qLtB qLeB gEqB mEqB hermB InSector E_pp E_pm E_mp E_mm
  anticomm4 IsCliffordFrame IsRealPair IsVirtualPair IsRealPairB

end QB0

end Qubiticks
