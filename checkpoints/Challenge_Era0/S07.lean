import Challenge_Era0.S06

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 7, generated from Qubiticks/Era0/Strata0_Bitic/BT3b_Lift_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 0 (Bitic) — T.BT.3 — SPEC (definitions and statements).

Tier BT.3 sits on top of BT.1b (the exact rational shares) and BT.2 (the
cut-valued continuum).  It carries four things:

  D.BT.3.3  the complexified qubit: the Gaussian rationals, the one-qubit and
            two-qubit carriers, the 2×2 and 4×4 matrix algebra over them, the
            Pauli family sigma 0..sigma 3, the Kronecker product and the sixteen
            pair operators P mu nu, together with the classical diagonal
            subalgebra IsDiag4.
  D.BT.3.4  the swap S, the twist T, the Lorentzian signature eta, the
            symmetric/antisymmetric projectors PiR and PiV, the maximally mixed
            state rho_circ and the exact finite Pauli twirl.
  T.BT.3.3  the statements: the sixteen P are Hermitian, trace-orthogonal and
            span every Hermitian 4×4 over the same sixteen directions as C_q;
            the swap and the twist are commuting involutions, the twist is
            anti-multiplicative with eigenvalues eta mu eta nu on P mu nu; the
            projectors split the identity with traces 3 and 1; and the twirl is
            exactly (tr rho / 4) I4.
  T.BT.3.4  the Bitic ceiling: the classical diagonal states span only four
            commuting directions, the circular value pV rho_circ = 1/4 is a
            strict interior share that no {0,1} registration attains, and no
            scalar counting retraction of the pair algebra exists.

CARRIER.  Every matrix is built over the exact Gaussian rationals
GaussianRat := RatV3 × RatV3, never over Cut.  Addition, multiplication,
negation and conjugation are the pair formulas of the share line, so every
identity is a statement about integers and naturals; the embedding gEmbed sends
a Gaussian rational into the cut-valued ComplexV3 and is additive,
multiplicative and conjugation-preserving.  Cut-valued matrices would carry the
order-theoretic weight of D.BT.2.2 into a purely algebraic tier for no gain.

THE TWIRL REPLACES AN IMPORTED MEASURE.  The finite average over the sixteen
pair operators, twirl4, is a finite exact sum with the scalar 1/16 of the share
line.  It stands in for the Haar average of quantum information theory: the
group here is the finite Pauli group, so the average is a finite exact sum and
no measure, no integration and no choice principle enters.  The tier therefore
stays inside pure Init.

This file declares definitions and statements only: every theorem appears as a
def ending in _stmt whose body is the claim.  Every one of those statements is now
PROVED in the BT3b proof modules (BT3b_Lift_Proofs.lean and the BT3b_Ext_* chain),
and the four blocks D.BT.3.3, D.BT.3.4, T.BT.3.3, T.BT.3.4 carry their Blueprint
cards.
-/

/-!
@block D.BT.3.3 | Gaussian Qubit and Pair Algebra | Definition | Math
@stmt bb(Q)[i] := bb(Q) times bb(Q) ; i dot.c i := -1 ; "conj"("conj"(z)) := z ; iota(z + w) approx iota(z) + iota(w) ; iota(z dot.c w) approx iota(z) dot.c iota(w) ; iota("conj"(z)) approx "conj"(iota(z)) ; op("Herm")(sigma_a) (a = 0, 1, 2, 3) ; P_(mu nu) := op("kron")(sigma_mu, sigma_nu) ; forall A : op("Herm")(A) ==> exists c : [4] times [4] -> bb(Q) : A approx op("comb")(c) ; forall A : op("diag")(A) ==> exists c : [2] times [2] -> bb(Q) : A approx op("dcomb")(c) ; op("dim")(H_(p q)) = C_q = 16
@type bb(Q)[i] := bb(Q) times bb(Q) ; H_q := (bb(Q)[i])^2 ; H_(p q) := (bb(Q)[i])^4 ; op("Mat")(2) := [2] times [2] -> bb(Q)[i] ; op("Mat")(4) := [4] times [4] -> bb(Q)[i] ; op("Re"), op("Im") : bb(Q)[i] -> bb(Q) ; iota : bb(Q) -> bb(Q)[i] ; 0, 1, i, 1/2, 1/3, 1/4, 1/16, 3, 4 : bb(Q)[i] ; +, - : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; dot.c : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; "conj" : bb(Q)[i] -> bb(Q)[i] ; sigma_0, sigma_1, sigma_2, sigma_3 : op("Mat")(2) ; sigma : [4] -> op("Mat")(2) ; op("kron") : op("Mat")(2) times op("Mat")(2) -> op("Mat")(4) ; P : [4] times [4] -> op("Mat")(4) ; +, - : op("Mat")(4) times op("Mat")(4) -> op("Mat")(4) ; dot.c, op("comm") : op("Mat")(4) times op("Mat")(4) -> op("Mat")(4) ; op("Tr") : op("Mat")(4) -> bb(Q)[i] ; op("dagger") : op("Mat")(4) -> op("Mat")(4) ; op("Herm"), op("diag") : op("Mat")(4) -> bb(F)_2 ; op("comb") : ([4] times [4] -> bb(Q)) -> op("Mat")(4) ; op("dcomb") : ([2] times [2] -> bb(Q)) -> op("Mat")(4) ; iota : bb(Q)[i] -> bb(C) ; C_q := 16
@semantics (a, b) + (c, d) := (a + c, b + d) ; -(a, b) := (-a, -b) ; (a, b) dot.c (c, d) := (a c - b d, a d + b c) ; "conj"(a, b) := (a, -b) ; i := (0, 1) ; iota(r) := (r, 0) ; sigma_0 := ((1, 0), (0, 1)) ; sigma_1 := ((0, 1), (1, 0)) ; sigma_2 := ((0, -i), (i, 0)) ; sigma_3 := ((1, 0), (0, -1)) ; sigma(0) := sigma_0 ; sigma(1) := sigma_1 ; sigma(2) := sigma_2 ; sigma(3) := sigma_3 ; op("kron")(A, B)_(2x+y, 2u+v) := A_(x u) dot.c B_(y v) ; P_(mu nu) := op("kron")(sigma_mu, sigma_nu) ; delta_(a b) := 1 (a = b) ; delta_(a b) := 0 (a != b) ; op("Tr")(A) := sum_(i = 0)^3 A_(i i) ; op("dagger")(A)_(i j) := "conj"(A_(j i)) ; op("comm")(A, B) := A B - B A ; op("Herm")(A) <=> forall i, j : A_(i j) = "conj"(A_(j i)) ; op("diag")(A) <=> forall i, j : i != j ==> A_(i j) = 0 ; op("comb")(c) := sum_(mu = 0)^3 sum_(nu = 0)^3 c_(mu nu) P_(mu nu) ; d(0) := 0 ; d(1) := 3 ; op("dcomb")(c) := sum_(a = 0)^1 sum_(b = 0)^1 c_(a b) P_(d(a), d(b)) ; iota(r + s) approx iota(r) + iota(s) ; iota(r dot.c s) approx iota(r) dot.c iota(s) ; iota("conj"(z)) approx "conj"(iota(z)) ; C_q = 2^(2^2) = 16
@basis D.BT.1.1, D.BT.2.2, D.BT.2.3, T.BT.1.1
@math The carriers of the pair tier are finite: one qubit is two Gaussian shares, the pair is four, and a matrix is a finite square array of them. The Gaussian ring carries the exact imaginary unit as a share pair, so the Pauli family sigma 0, sigma 1, sigma 2, sigma 3 is written without any cut and every entry of every matrix is an integer share; all identities of the tier are identities of integers and naturals. The Kronecker product doubles the qubit, and the sixteen pair operators are its products over the four directions of each factor, the same sixteen as the pair capacity of the capacity tier. Hermitian matrices form a sixteen-dimensional real space, so the span of the pair operators is taken with rational coefficients only. The four classical directions are sigma 0 and sigma 3 on each factor, and the classical subalgebra is the set of matrices diagonal in the computational basis. The embedding into the cut-valued complex numbers sends a Gaussian pair to the pair of cuts of its shares, and it is additive, multiplicative and conjugation-preserving.
@phys A qubit of the stratum is a pair of exact shares: the ledger counts one registration on two chiralities at once. The sixteen pair operators are the sixteen pair channels of the capacity axiom, and the commutative part of the algebra is what a classical registration can read, the diagonal alone.
@decl Qubiticks.GaussianRat
@decl Qubiticks.gRe
@decl Qubiticks.gIm
@decl Qubiticks.gEq
@decl Qubiticks.gZero
@decl Qubiticks.gOne
@decl Qubiticks.gI
@decl Qubiticks.qThree
@decl Qubiticks.qFour
@decl Qubiticks.qThird
@decl Qubiticks.qQuarter
@decl Qubiticks.qSixteenth
@decl Qubiticks.gHalf
@decl Qubiticks.gThird
@decl Qubiticks.gQuarter
@decl Qubiticks.gSixteenth
@decl Qubiticks.gOfRat
@decl Qubiticks.gAdd
@decl Qubiticks.gNeg
@decl Qubiticks.gSub
@decl Qubiticks.gMul
@decl Qubiticks.gConj
@decl Qubiticks.gEmbed
@decl Qubiticks.D_BT_3_3_gEmbed_add
@decl Qubiticks.D_BT_3_3_gEmbed_mul
@decl Qubiticks.D_BT_3_3_gEmbed_conj
@decl Qubiticks.H_q
@decl Qubiticks.H_pq
@decl Qubiticks.GMat
@decl Qubiticks.Mat4
@decl Qubiticks.Mat2
@decl Qubiticks.mZero
@decl Qubiticks.mOne
@decl Qubiticks.I2
@decl Qubiticks.I4
@decl Qubiticks.mAdd
@decl Qubiticks.mNeg
@decl Qubiticks.mSub
@decl Qubiticks.mScale
@decl Qubiticks.mMul
@decl Qubiticks.mSum
@decl Qubiticks.mTranspose
@decl Qubiticks.dagger
@decl Qubiticks.mTr
@decl Qubiticks.mComm
@decl Qubiticks.mEq
@decl Qubiticks.mHerm
@decl Qubiticks.tr4
@decl Qubiticks.comm4
@decl Qubiticks.IsHerm4
@decl Qubiticks.IsHerm2
@decl Qubiticks.IsDiag4
@decl Qubiticks.sigma0
@decl Qubiticks.sigma1
@decl Qubiticks.sigma2
@decl Qubiticks.sigma3
@decl Qubiticks.sigma
@decl Qubiticks.ki4
@decl Qubiticks.kj4
@decl Qubiticks.kron
@decl Qubiticks.P
@decl Qubiticks.qTwist4
@decl Qubiticks.dlt
@decl Qubiticks.diagIdx
@decl Qubiticks.pComb
@decl Qubiticks.dComb
@decl Qubiticks.pairDim
@decl Qubiticks.diagDim
@block D.BT.3.4 | Swap, Twist and Pauli Twirl | Definition | Math
@stmt S, Pi_R, Pi_V : op("Mat")(4) ; tau := sigma_2 times sigma_2 ; op("S")(X) := S X S ; "twist"(A) := sigma_2 A^T sigma_2 ; op("T")(X) := tau X^T tau ; eta : [4] -> { -1, 1 } ; eta_(mu nu) := eta_mu dot.c eta_nu ; Pi_R := (I + S)/2 ; Pi_V := (I - S)/2 ; p_V(rho) := op("Tr")(Pi_V rho) ; rho_"circ" := I/4 ; op("twirl")(rho) := (1/16) sum_(mu = 0)^3 sum_(nu = 0)^3 P_(mu nu) rho P_(mu nu)
@type op("S") : op("Mat")(4) -> op("Mat")(4) ; "twist" : op("Mat")(2) -> op("Mat")(2) ; op("T") : op("Mat")(4) -> op("Mat")(4) ; eta : [4] -> bb(Q) ; eta_(mu nu) : bb(Q)[i] ; Pi_R, Pi_V : op("Mat")(4) ; p_V : op("Mat")(4) -> bb(Q)[i] ; rho_"circ" : op("Mat")(4) ; op("twirl") : op("Mat")(4) -> op("Mat")(4) ; 1/2, 1/4, 1/16 : bb(Q)[i]
@semantics S_(2x+y, 2u+v) := delta_(x v) dot.c delta_(y u) ; op("S")(X) := S X S ; "twist"(A) := sigma_2 A^T sigma_2 ; tau := sigma_2 times sigma_2 ; op("T")(X) := tau X^T tau ; eta(0) := -1 ; eta(a) := 1 (a != 0) ; eta_(mu nu) := (eta_mu dot.c eta_nu, 0) ; Pi_R := (1/2)(I + S) ; Pi_V := (1/2)(I - S) ; p_V(rho) := op("Tr")(Pi_V rho) ; rho_"circ" := (1/4) I ; op("twirl")(rho) := (1/16) sum_(mu = 0)^3 sum_(nu = 0)^3 P_(mu nu) rho P_(mu nu)
@basis D.BT.3.3
@math The swap exchanges the two factors of the pair; the twist conjugates by the tensor square of the second Pauli direction. The signature places minus one on the identity direction and plus one on the three others, and the two projectors are the half sum and the half difference of the identity with the swap, so they split the identity, are mutually orthogonal, and have traces three and one. The vector share of a state is its trace against the antisymmetric projector. The maximally mixed state is the quarter of the identity, and the twirl is the average of the sixteen conjugated pair operators with the exact share one sixteenth: the averaging group is finite, so the average is a finite exact sum of shares and no measure, no integration and no choice principle enters.
@phys The symmetric part of the pair algebra is three-dimensional and the antisymmetric part one-dimensional, the three space directions of the pair against the single singlet line. The twirl is the exact depolarisation of the ledger, a finite average that replaces an imported measure.
@decl Qubiticks.S_mat
@decl Qubiticks.S_op
@decl Qubiticks.twist2
@decl Qubiticks.T_op
@decl Qubiticks.eta
@decl Qubiticks.etaShare
@decl Qubiticks.PiR
@decl Qubiticks.PiV
@decl Qubiticks.pV
@decl Qubiticks.rho_circ
@decl Qubiticks.pauliTerms
@decl Qubiticks.twirl4
@block T.BT.3.3 | Pair Operators and Twirl | Theorem | Math
@basis D.BT.3.3, D.BT.3.4, D.BT.1.1, T.BT.1.1
@stmt (1) forall mu, nu : op("Herm")(P_(mu nu)) ; (2) forall mu, nu, a, b : op("Tr")(P_(mu nu) P_(a b)) approx 4 dot.c delta_(mu a) dot.c delta_(nu b) ; (3) forall A : op("Herm")(A) ==> exists c : [4] times [4] -> bb(Q) : A approx op("comb")(c) ; (4) op("dim")(H_(p q)) = C_q ; (5) S S approx I ; (6) forall X : op("S")(op("S")(X)) approx X ; (7) forall X : op("T")(op("T")(X)) approx X ; (8) forall X : op("S")(op("T")(X)) approx op("T")(op("S")(X)) ; (9) forall mu, nu : op("T")(P_(mu nu)) approx eta_(mu nu) P_(mu nu) ; (10) forall X, Y : op("T")(X Y) approx op("T")(Y) op("T")(X) ; (11) op("Tr")(Pi_R) approx 3 ; (12) op("Tr")(Pi_V) approx 1 ; (13) Pi_R + Pi_V approx I ; (14) Pi_R Pi_V approx 0 ; (15) forall rho : op("twirl")(rho) approx (op("Tr")(rho)/4) I ; (16) p_V(rho_"circ") approx 1/4 ; (17) p_V((1/3) Pi_R) approx 0 ; (18) p_V(Pi_V) approx 1
@math The sixteen pair operators are Hermitian, trace-orthogonal with normalisation four, and they span every Hermitian matrix with rational coefficients, so the Hermitian algebra of the pair is exactly sixteen-dimensional and its dimension is the pair capacity of the capacity tier. The swap conjugation and the twist conjugation are commuting involutions, and the twist is diagonal on the pair operators with the Lorentzian eigenvalue product, which is what makes it a signature, and it reverses the order of a product while preserving the involution. The projectors split the identity with traces three and one and vanish against each other. The finite twirl of any matrix is the maximally mixed share of its trace, the exact form of the depolarising channel, and the vector share of the circular state is one quarter while the symmetric projector carries none and the antisymmetric projector carries one.
@phys Three space directions and one singlet: the pair algebra splits as the ledger's own three plus one. The twirl erases everything but the trace, exactly and finitarily, as the sixteen-element average over the pair group and not an integral.
@proof P_(mu nu) := op("kron")(sigma_mu, sigma_nu) ; op("Herm")(sigma_a) (a = 0, 1, 2, 3) ==> op("Herm")(P_(mu nu)) | [D.BT.3.3]
@proof op("Tr")(P_(mu nu) P_(a b)) = op("Tr")(sigma_mu sigma_a) dot.c op("Tr")(sigma_nu sigma_b) = 4 dot.c delta_(mu a) dot.c delta_(nu b) | [D.BT.3.3]
@proof op("Herm")(A) ==> A approx op("comb")(c) (c_(mu nu) := op("Tr")(P_(mu nu) A)/4) ; op("dim")(H_(p q)) = 2^(2^2) = C_q | [D.BT.3.3, T.BT.1.1]
@proof S S approx I and op("S")(op("S")(X)) approx X ; tau := sigma_2 times sigma_2 ; op("T")(op("T")(X)) approx X ; op("S")(op("T")(X)) approx op("T")(op("S")(X)) | [D.BT.3.4, D.BT.3.3]
@proof op("T")(P_(mu nu)) = (sigma_2 sigma_mu sigma_2) times (sigma_2 sigma_nu sigma_2) = (eta_mu sigma_mu) times (eta_nu sigma_nu) = eta_(mu nu) P_(mu nu) ; op("T")(X Y) = tau (X Y)^T tau = (tau Y^T tau)(tau X^T tau) = op("T")(Y) op("T")(X) | [D.BT.3.4, D.BT.3.3]
@proof op("Tr")(S) = 2 ; op("Tr")(Pi_R) = (4 + 2)/2 = 3 and op("Tr")(Pi_V) = (4 - 2)/2 = 1 and Pi_R + Pi_V = I and Pi_R Pi_V = 0 | [D.BT.3.4]
@proof op("twirl")(rho) = (1/16) sum_(mu = 0)^3 sum_(nu = 0)^3 P_(mu nu) rho P_(mu nu) = (op("Tr")(rho)/4) I ; p_V(rho_"circ") = (1/4) op("Tr")(Pi_V) = 1/4 and p_V((1/3) Pi_R) = (1/3) op("Tr")(Pi_V Pi_R) = 0 and p_V(Pi_V) = op("Tr")(Pi_V) = 1 | [D.BT.3.4, D.BT.3.3]
@decl Qubiticks.T_BT_3_3_pauli_herm
@decl Qubiticks.T_BT_3_3_pauli_trace_orth
@decl Qubiticks.T_BT_3_3_pauli_span
@decl Qubiticks.T_BT_3_3_pair_dim
@decl Qubiticks.T_BT_3_3_S_sq
@decl Qubiticks.T_BT_3_3_Sop_invol
@decl Qubiticks.T_BT_3_3_Top_invol
@decl Qubiticks.T_BT_3_3_Sop_Top_comm
@decl Qubiticks.T_BT_3_3_Top_eigen
@decl Qubiticks.T_BT_3_3_Top_antimult
@decl Qubiticks.T_BT_3_3_tr_PiR
@decl Qubiticks.T_BT_3_3_tr_PiV
@decl Qubiticks.T_BT_3_3_PiR_add_PiV
@decl Qubiticks.T_BT_3_3_PiR_mul_PiV
@decl Qubiticks.T_BT_3_3_twirl
@decl Qubiticks.T_BT_3_3_pV_rho_circ
@decl Qubiticks.T_BT_3_3_pV_PiR
@decl Qubiticks.T_BT_3_3_pV_PiV
@block T.BT.3.4 | Bitic Ceiling | Theorem | Math
@basis D.BT.3.3, D.BT.3.4, D.BT.1.1, T.BT.3.3
@stmt (1) forall A, B : op("diag")(A) and op("diag")(B) ==> op("comm")(A, B) approx 0 ; (2) forall A : op("diag")(A) and op("Herm")(A) ==> exists c : [2] times [2] -> bb(Q) : A approx op("dcomb")(c) ; (3) not (op("comm")(P_(0 1), P_(0 2)) approx 0) ; (4) op("dim")(H_(p q)) = 4 + 12 ; (5) 0 < p_V(rho_"circ") < 1 ; (6) forall rho : op("bit")(rho) ==> (p_V(rho) approx 0 or p_V(rho) approx 1/2) and not (p_V(rho) approx p_V(rho_"circ")) ; (7) not (exists R : op("Mat")(4) -> op("Mat")(4) : (forall A : op("diag")(R(A))) and (forall A : op("diag")(A) ==> R(A) approx A) and (forall A, B : R(A B) approx R(A) R(B)))
@math The classical part of the pair algebra is the diagonal subalgebra: it is commutative, four-dimensional, and it spans every diagonal Hermitian matrix. Two of the off-diagonal pair directions fail to commute, so twelve of the sixteen directions are genuinely quantum. The circular vector share is a strict interior share, and a registration state that holds only bits reaches nothing but zero or one half as its vector share, so the circular quarter is never attained by a classical registration. No counting retraction of the pair algebra onto its commuting part exists, and the obstruction is purely algebraic: the two matrix units of the off-diagonal directions multiply to diagonal matrices in the two orders, and those two products differ, so a multiplicative retraction onto the commuting part would make two different diagonal matrices equal. The arithmetic incommensurability of the logarithms is recorded as the hypothesis the stratum above consumes, but the ceiling does not need it.
@phys The binary ledger cannot count the pair algebra: it sees four of the sixteen directions, and the circular share that the pair requires lies strictly between nothing and one, where no bit can stand.
@proof op("diag")(A) and op("diag")(B) ==> A B = B A ==> op("comm")(A, B) approx 0 | [D.BT.3.3]
@proof op("diag")(A) and op("Herm")(A) ==> A approx op("dcomb")(c) (c_(a b) := op("Tr")(P_(d(a), d(b)) A)/4) | [D.BT.3.3]
@proof op("comm")(P_(0 1), P_(0 2)) = sigma_0 times (sigma_1 sigma_2 - sigma_2 sigma_1) = 2 i sigma_0 times sigma_3 != 0 | [D.BT.3.3]
@proof op("dim")(H_(p q)) = 16 and 16 = 4 + 12 | [D.BT.3.3, T.BT.1.1]
@proof p_V(rho_"circ") = (1/4) op("Tr")(Pi_V) = 1/4 ; 0 < 1/4 < 1 | [D.BT.3.4, T.BT.3.3]
@proof op("bit")(rho) ==> p_V(rho) approx 0 or p_V(rho) approx 1/2 ; 1/4 != 0 and 1/4 != 1/2 | [D.BT.3.4, T.BT.3.3]
@proof op("diag")(P_(1 0) P_(2 0)) and op("diag")(P_(2 0) P_(1 0)) and P_(1 0) P_(2 0) approx -P_(2 0) P_(1 0) ; R(P_(1 0) P_(2 0)) = R(P_(1 0)) R(P_(2 0)) = R(P_(2 0)) R(P_(1 0)) = R(P_(2 0) P_(1 0)) ==> 0 = 1 | [D.BT.3.3, D.BT.3.4]
@decl Qubiticks.IsBitEntry
@decl Qubiticks.IsBitState
@decl Qubiticks.IncommensurableLog2Three
@decl Qubiticks.T_BT_3_4_classical_comm
@decl Qubiticks.T_BT_3_4_classical_span
@decl Qubiticks.T_BT_3_4_offdiag_witness
@decl Qubiticks.T_BT_3_4_offdiag_count
@decl Qubiticks.T_BT_3_4_pV_strict
@decl Qubiticks.T_BT_3_4_no_bit_attains
@decl Qubiticks.T_BT_3_4_scalar_ceiling
-/
namespace Qubiticks

-- ---------------------------------------------------------------------------
-- D.BT.3.3 — the Gaussian rationals and the embedding into ComplexV3
-- ---------------------------------------------------------------------------

/-- The exact Gaussian rationals: a real share and an imaginary share. -/
abbrev GaussianRat := RatV3 × RatV3

/-- The real share of a Gaussian rational. -/
abbrev gRe (z : GaussianRat) : RatV3 := z.1

/-- The imaginary share of a Gaussian rational. -/
abbrev gIm (z : GaussianRat) : RatV3 := z.2

/-- Equality of Gaussian rationals: both shares agree up to cross-multiplication. -/
def gEq (z w : GaussianRat) : Prop := qEq z.1 w.1 ∧ qEq z.2 w.2

/-- The Gaussian zero. -/
def gZero : GaussianRat := (qZero, qZero)

/-- The Gaussian one. -/
def gOne : GaussianRat := (qOne, qZero)

/-- The exact imaginary unit. -/
def gI : GaussianRat := (qZero, qOne)

/-- Three of the share line. -/
def qThree : RatV3 := ⟨3, 1, by decide⟩

/-- Four of the share line. -/
def qFour : RatV3 := ⟨4, 1, by decide⟩

/-- The third of the share line, exactly. -/
def qThird : RatV3 := ⟨1, 3, by decide⟩

/-- The quarter of the share line, exactly. -/
def qQuarter : RatV3 := ⟨1, 4, by decide⟩

/-- The sixteenth of the share line, exactly. -/
def qSixteenth : RatV3 := ⟨1, 16, by decide⟩

/-- The canonical half of the share line as a Gaussian rational. -/
def gHalf : GaussianRat := (qHalf, qZero)

/-- The third of the share line as a Gaussian rational. -/
def gThird : GaussianRat := (qThird, qZero)

/-- The quarter of the share line as a Gaussian rational. -/
def gQuarter : GaussianRat := (qQuarter, qZero)

/-- The sixteenth of the share line as a Gaussian rational. -/
def gSixteenth : GaussianRat := (qSixteenth, qZero)

/-- A share of the rational line, seen as a Gaussian rational. -/
def gOfRat (r : RatV3) : GaussianRat := (r, qZero)

/-- Gaussian addition, share by share. -/
def gAdd (z w : GaussianRat) : GaussianRat := (qAdd z.1 w.1, qAdd z.2 w.2)

/-- Gaussian negation, share by share. -/
def gNeg (z : GaussianRat) : GaussianRat := (qNeg z.1, qNeg z.2)

/-- Gaussian subtraction. -/
def gSub (z w : GaussianRat) : GaussianRat := gAdd z (gNeg w)

/-- Gaussian multiplication: (a + bi)(c + di) = (ac − bd) + (ad + bc)i. -/
def gMul (z w : GaussianRat) : GaussianRat :=
  (qSub (qMul z.1 w.1) (qMul z.2 w.2), qAdd (qMul z.1 w.2) (qMul z.2 w.1))

/-- Gaussian conjugation: the imaginary share changes sign. -/
def gConj (z : GaussianRat) : GaussianRat := (z.1, qNeg z.2)

/-- The embedding of the Gaussian rationals into the cut-valued complex numbers. -/
def gEmbed (z : GaussianRat) : ComplexV3 := ⟨ofRat z.1, ofRat z.2⟩

/-- The embedding preserves addition. -/
def D_BT_3_3_gEmbed_add_stmt : Prop :=
  ∀ z w : GaussianRat, cpxEq (gEmbed (gAdd z w)) (cpxAdd (gEmbed z) (gEmbed w))

/-- The embedding preserves multiplication. -/
def D_BT_3_3_gEmbed_mul_stmt : Prop :=
  ∀ z w : GaussianRat, cpxEq (gEmbed (gMul z w)) (cpxMul (gEmbed z) (gEmbed w))

/-- The embedding preserves conjugation. -/
def D_BT_3_3_gEmbed_conj_stmt : Prop :=
  ∀ z : GaussianRat, cpxEq (gEmbed (gConj z)) (conj (gEmbed z))

-- ---------------------------------------------------------------------------
-- D.BT.3.3 — the one-qubit and two-qubit carriers and the matrix algebra
-- ---------------------------------------------------------------------------

/-- The one-qubit carrier: two Gaussian shares. -/
abbrev H_q := Fin 2 → GaussianRat

/-- The two-qubit carrier: four Gaussian shares. -/
abbrev H_pq := Fin 4 → GaussianRat

/-- Square matrices of order n over the Gaussian rationals. -/
abbrev GMat (n : Nat) := Fin n → Fin n → GaussianRat

/-- The two-qubit matrix algebra: 4×4 over the Gaussian rationals. -/
abbrev Mat4 := GMat 4

/-- The one-qubit matrix algebra: 2×2 over the Gaussian rationals. -/
abbrev Mat2 := GMat 2

/-- The zero matrix. -/
def mZero (n : Nat) : GMat n := fun _ _ => gZero

/-- The identity matrix. -/
def mOne (n : Nat) : GMat n := fun i j => if i = j then gOne else gZero

/-- The identity of the one-qubit algebra. -/
def I2 : Mat2 := mOne 2

/-- The identity of the two-qubit algebra. -/
def I4 : Mat4 := mOne 4

/-- Matrix addition. -/
def mAdd {n : Nat} (A B : GMat n) : GMat n := fun i j => gAdd (A i j) (B i j)

/-- Matrix negation. -/
def mNeg {n : Nat} (A : GMat n) : GMat n := fun i j => gNeg (A i j)

/-- Matrix subtraction. -/
def mSub {n : Nat} (A B : GMat n) : GMat n := fun i j => gSub (A i j) (B i j)

/-- The scalar multiple of a matrix. -/
def mScale {n : Nat} (c : GaussianRat) (A : GMat n) : GMat n := fun i j => gMul c (A i j)

/-- Matrix multiplication, summed over the intermediate index. -/
def mMul {n : Nat} (A B : GMat n) : GMat n :=
  fun i j => (List.finRange n).foldr (fun k acc => gAdd (gMul (A i k) (B k j)) acc) gZero

/-- The sum of a finite list of matrices. -/
def mSum (n : Nat) : List (GMat n) → GMat n
  | [] => mZero n
  | A :: rest => mAdd A (mSum n rest)

/-- The transpose: entries are moved, nothing is conjugated. -/
def mTranspose {n : Nat} (A : GMat n) : GMat n := fun i j => A j i

/-- The conjugate transpose. -/
def dagger {n : Nat} (A : GMat n) : GMat n := fun i j => gConj (A j i)

/-- The trace. -/
def mTr {n : Nat} (A : GMat n) : GaussianRat :=
  (List.finRange n).foldr (fun i acc => gAdd (A i i) acc) gZero

/-- The commutator A B − B A. -/
def mComm {n : Nat} (A B : GMat n) : GMat n := mSub (mMul A B) (mMul B A)

/-- Pointwise equality of matrices. -/
def mEq {n : Nat} (A B : GMat n) : Prop := ∀ i j, gEq (A i j) (B i j)

/-- Hermiticity: every entry is the conjugate of the transposed entry. -/
def mHerm {n : Nat} (A : GMat n) : Prop := ∀ i j, gEq (A i j) (gConj (A j i))

/-- The trace of a 4×4 matrix. -/
def tr4 (A : Mat4) : GaussianRat := mTr A

/-- The commutator of two 4×4 matrices. -/
def comm4 (A B : Mat4) : Mat4 := mComm A B

/-- Hermiticity of a 4×4 matrix. -/
def IsHerm4 (A : Mat4) : Prop := mHerm A

/-- Hermiticity of a 2×2 matrix. -/
def IsHerm2 (A : Mat2) : Prop := mHerm A

/-- Diagonality of a 4×4 matrix in the computational basis: the classical
subalgebra of the two-qubit pair space. -/
def IsDiag4 (A : Mat4) : Prop := ∀ i j, i ≠ j → gEq (A i j) gZero

-- ---------------------------------------------------------------------------
-- D.BT.3.3 — the Pauli family, the Kronecker product and the pair operators
-- ---------------------------------------------------------------------------

/-- The Pauli sigma 0: the identity of the one-qubit algebra. -/
def sigma0 : Mat2 := mOne 2

/-- The Pauli sigma 1. -/
def sigma1 : Mat2 :=
  fun i j => if i.val = 0 ∧ j.val = 1 then gOne else if i.val = 1 ∧ j.val = 0 then gOne else gZero

/-- The Pauli sigma 2: the exact imaginary chirality flip. -/
def sigma2 : Mat2 :=
  fun i j => if i.val = 0 ∧ j.val = 1 then gNeg gI else if i.val = 1 ∧ j.val = 0 then gI else gZero

/-- The Pauli sigma 3. -/
def sigma3 : Mat2 :=
  fun i j => if i.val = 0 ∧ j.val = 0 then gOne else if i.val = 1 ∧ j.val = 1 then gNeg gOne else gZero

/-- The Pauli family, indexed by the four directions. -/
def sigma (a : Fin 4) : Mat2 :=
  if a.val = 0 then sigma0 else if a.val = 1 then sigma1 else if a.val = 2 then sigma2 else sigma3

/-- The high index of a two-qubit index: the first tensor factor. -/
-- The proof term MUST be choice-free.  Nat.div_lt_of_lt_mul is proved with
-- Classical.choice, and axioms leak through a definition into the TYPE of every
-- statement that mentions it: with it, 21 of the 28 BT.3b statements carried
-- Classical.choice in their own type and could not have been proved inside
-- {propext, Quot.sound}.  omega proves the same bound without choice.
def ki4 (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩

/-- The low index of a two-qubit index: the second tensor factor. -/
def kj4 (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩

/-- The Kronecker product of two 2×2 matrices, as a 4×4 matrix. -/
def kron (A B : Mat2) : Mat4 := fun i j => gMul (A (ki4 i) (ki4 j)) (B (kj4 i) (kj4 j))

/-- The sixteen pair operators P mu nu = sigma mu ⊗ sigma nu.  Each index runs
over the four Pauli directions of one qubit, so the pair of indices enumerates
4 × 4 = 16 operators, the dimension of the two-qubit Hermitian algebra. -/
def P (mu nu : Fin 4) : Mat4 := kron (sigma mu) (sigma nu)

/-- The Kronecker square of sigma 2. -/
def qTwist4 : Mat4 := kron sigma2 sigma2

/-- The Kronecker delta on the pair directions, as an exact share. -/
def dlt (a b : Fin 4) : RatV3 := if a = b then qOne else qZero

/-- The four classical directions: sigma 0 and sigma 3 on each factor. -/
def diagIdx (a : Fin 2) : Fin 4 := if a.val = 0 then 0 else 3

/-- A REAL combination of the sixteen pair operators: the coefficients are rational
shares, not Gaussian ones.  Hermitian matrices are a 16-dimensional REAL space, so
the span statement below must be taken over RatV3 (Gaussian coefficients would
also work but would make "dimension 16 over R" untrue as stated). -/
def pComb (c : Fin 4 → Fin 4 → RatV3) : Mat4 :=
  mSum 4
    ((List.finRange 4).foldr
      (fun mu acc => (List.finRange 4).map (fun nu => mScale (gOfRat (c mu nu)) (P mu nu)) ++ acc)
      [])

/-- A rational combination of the four classical pair directions. -/
def dComb (c : Fin 2 → Fin 2 → RatV3) : Mat4 :=
  mSum 4
    ((List.finRange 2).foldr
      (fun mu acc =>
        (List.finRange 2).map (fun nu => mScale (gOfRat (c mu nu)) (P (diagIdx mu) (diagIdx nu)))
          ++ acc)
      [])

/-- The number of pair directions: sixteen, the capacity of the pair channel. -/
def pairDim : Nat := 16

/-- The number of classical diagonal directions. -/
def diagDim : Nat := 4

-- ---------------------------------------------------------------------------
-- D.BT.3.4 — swap, twist, signature, projectors, twirl
-- ---------------------------------------------------------------------------

/-- The swap of the two qubits: |x, y> is sent to |y, x>. -/
def S_mat : Mat4 :=
  fun i j => if ki4 i = kj4 j ∧ kj4 i = ki4 j then gOne else gZero

/-- The swap acting on a 4×4 matrix by conjugation. -/
def S_op (X : Mat4) : Mat4 := mMul (mMul S_mat X) S_mat

/-- The twist on the one-qubit algebra: sigma 2 A transpose sigma 2. -/
def twist2 (A : Mat2) : Mat2 := mMul (mMul sigma2 (mTranspose A)) sigma2

/-- The twist on the two-qubit algebra: the same formula with sigma 2 ⊗ sigma 2. -/
def T_op (X : Mat4) : Mat4 := mMul (mMul qTwist4 (mTranspose X)) qTwist4

/-- The Lorentzian signature of the four pair directions. -/
def eta (a : Fin 4) : RatV3 := if a.val = 0 then qNeg qOne else qOne

/-- The signature as a Gaussian share, eta mu eta nu. -/
def etaShare (mu nu : Fin 4) : GaussianRat := (qMul (eta mu) (eta nu), qZero)

/-- The symmetric projector: one half of the identity plus the swap. -/
def PiR : Mat4 := mScale gHalf (mAdd I4 S_mat)

/-- The antisymmetric projector: one half of the identity minus the swap. -/
def PiV : Mat4 := mScale gHalf (mSub I4 S_mat)

/-- The vector share of a state: the trace against the antisymmetric projector. -/
def pV (rho : Mat4) : GaussianRat := tr4 (mMul PiV rho)

/-- The maximally mixed state. -/
def rho_circ : Mat4 := mScale gQuarter I4

/-- The sixteen conjugated pair operators, one per Pauli direction. -/
def pauliTerms (rho : Mat4) : List Mat4 :=
  (List.finRange 4).foldr
    (fun mu acc => (List.finRange 4).map (fun nu => mMul (mMul (P mu nu) rho) (P mu nu)) ++ acc)
    []

/-- The exact finite Pauli twirl: the average of the sixteen conjugated pair
operators with the exact scalar 1/16.  This replaces any imported Haar measure:
the averaging group is finite, so the average is a finite exact sum of rational
shares and the tier stays inside pure Init. -/
def twirl4 (rho : Mat4) : Mat4 := mScale gSixteenth (mSum 4 (pauliTerms rho))

-- ---------------------------------------------------------------------------
-- T.BT.3.3 — the sixteen pair operators, the swap and the twist
-- ---------------------------------------------------------------------------

/-- Every pair operator is Hermitian. -/
def T_BT_3_3_pauli_herm_stmt : Prop := ∀ mu nu : Fin 4, IsHerm4 (P mu nu)

/-- The pair operators are trace-orthogonal: four on the diagonal, zero elsewhere. -/
def T_BT_3_3_pauli_trace_orth_stmt : Prop :=
  ∀ mu nu al be : Fin 4,
    gEq (tr4 (mMul (P mu nu) (P al be)))
      (gOfRat (qMul (qMul qFour (dlt mu al)) (dlt nu be)))

/-- The sixteen pair operators span every Hermitian 4×4 matrix. -/
def T_BT_3_3_pauli_span_stmt : Prop :=
  ∀ A : Mat4, IsHerm4 A → ∃ c : Fin 4 → Fin 4 → RatV3, mEq A (pComb c)

/-- The pair algebra has exactly the sixteen directions of the pair channel. -/
def T_BT_3_3_pair_dim_stmt : Prop := pairDim = C_q

/-- The swap squares to the identity. -/
def T_BT_3_3_S_sq_stmt : Prop := mEq (mMul S_mat S_mat) I4

/-- The swap conjugation is an involution. -/
def T_BT_3_3_Sop_invol_stmt : Prop := ∀ X : Mat4, mEq (S_op (S_op X)) X

/-- The twist conjugation is an involution. -/
def T_BT_3_3_Top_invol_stmt : Prop := ∀ X : Mat4, mEq (T_op (T_op X)) X

/-- The swap and the twist commute. -/
def T_BT_3_3_Sop_Top_comm_stmt : Prop := ∀ X : Mat4, mEq (S_op (T_op X)) (T_op (S_op X))

/-- The twist is diagonal on the pair operators, with the signature eigenvalues. -/
def T_BT_3_3_Top_eigen_stmt : Prop :=
  ∀ mu nu : Fin 4, mEq (T_op (P mu nu)) (mScale (etaShare mu nu) (P mu nu))

/-- The twist reverses products. -/
def T_BT_3_3_Top_antimult_stmt : Prop :=
  ∀ X Y : Mat4, mEq (T_op (mMul X Y)) (mMul (T_op Y) (T_op X))

/-- The symmetric projector has trace three. -/
def T_BT_3_3_tr_PiR_stmt : Prop := gEq (tr4 PiR) (gOfRat qThree)

/-- The antisymmetric projector has trace one. -/
def T_BT_3_3_tr_PiV_stmt : Prop := gEq (tr4 PiV) (gOfRat qOne)

/-- The two projectors add up to the identity. -/
def T_BT_3_3_PiR_add_PiV_stmt : Prop := mEq (mAdd PiR PiV) I4

/-- The two projectors are orthogonal. -/
def T_BT_3_3_PiR_mul_PiV_stmt : Prop := mEq (mMul PiR PiV) (mZero 4)

/-- The twirl of any matrix is the maximally mixed share of its trace. -/
def T_BT_3_3_twirl_stmt : Prop :=
  ∀ rho : Mat4, mEq (twirl4 rho) (mScale (gMul (tr4 rho) gQuarter) I4)

/-- The circular state has vector share one quarter. -/
def T_BT_3_3_pV_rho_circ_stmt : Prop := gEq (pV rho_circ) gQuarter

/-- A third of the symmetric projector has no vector share. -/
def T_BT_3_3_pV_PiR_stmt : Prop := gEq (pV (mScale gThird PiR)) gZero

/-- The antisymmetric projector is a pure vector share. -/
def T_BT_3_3_pV_PiV_stmt : Prop := gEq (pV PiV) gOne

-- ---------------------------------------------------------------------------
-- T.BT.3.4 — the Bitic ceiling and the Stratum-0 exit
-- ---------------------------------------------------------------------------

/-- A share that a registration can hold: nothing or one. -/
def IsBitEntry (a : GaussianRat) : Prop := gEq a gZero ∨ gEq a gOne

/-- A classical registration state: diagonal, every entry a bit, trace one. -/
def IsBitState (rho : Mat4) : Prop :=
  IsDiag4 rho ∧ (∀ i, IsBitEntry (rho i i)) ∧ gEq (tr4 rho) gOne

/-- The classical diagonal states commute. -/
def T_BT_3_4_classical_comm_stmt : Prop :=
  ∀ A B : Mat4, IsDiag4 A → IsDiag4 B → mEq (comm4 A B) (mZero 4)

/-- The four classical directions span every diagonal Hermitian matrix. -/
def T_BT_3_4_classical_span_stmt : Prop :=
  ∀ A : Mat4, IsDiag4 A → IsHerm4 A → ∃ c : Fin 2 → Fin 2 → RatV3, mEq A (dComb c)

/-- The two pair directions sigma 0 ⊗ sigma 1 and sigma 0 ⊗ sigma 2 do not commute. -/
def T_BT_3_4_offdiag_witness_stmt : Prop :=
  ¬ mEq (comm4 (P 0 1) (P 0 2)) (mZero 4)

/-- Four commuting directions out of sixteen leave twelve off-diagonal ones. -/
def T_BT_3_4_offdiag_count_stmt : Prop := pairDim = diagDim + 12

/-- The circular vector share is a strict interior share of (0, 1). -/
def T_BT_3_4_pV_strict_stmt : Prop :=
  qLt qZero (gRe (pV rho_circ)) ∧ qLt (gRe (pV rho_circ)) qOne

/-- A classical {0,1} registration never attains the circular share. -/
def T_BT_3_4_no_bit_attains_stmt : Prop :=
  -- NOT "pV rho = 0": PiV = (I4 - S_mat)/2 has diagonal (0, 1/2, 1/2, 0), so a
  -- computational-basis bit state |01> carries share 1/2, not 0.  What is true is
  -- that a classical state only ever reaches 0 or 1/2, and never the circular 1/4.
  ∀ rho : Mat4, IsBitState rho →
    (gEq (pV rho) gZero ∨ gEq (pV rho) gHalf) ∧ ¬ gEq (pV rho) (pV rho_circ)

/-- The incommensurability of log2 3, supplied by tier BT.3.1: no two positive
naturals satisfy 2^n = 3^k.  Recorded here as the hypothesis the exit consumes,
so this file never re-proves it. -/
def IncommensurableLog2Three : Prop := ∀ n k : Nat, 1 ≤ n → 1 ≤ k → 2 ^ n ≠ 3 ^ k

/-- The scalar ceiling: no algebra retraction of the sixteen-direction pair
algebra onto its four-direction commuting part exists, so scalar Bitic counting
cannot track the pair algebra. -/
def T_BT_3_4_scalar_ceiling_stmt : Prop :=
  -- Unconditional: the no-retraction obstruction is purely algebraic (the
  -- non-commuting matrix units E01, E10 multiply to E00 and E11 in the two
  -- orders), so it does not need the arithmetic incommensurability as a premise.
  (¬ ∃ retract : Mat4 → Mat4,
        (∀ A : Mat4, IsDiag4 (retract A)) ∧
        (∀ A : Mat4, IsDiag4 A → mEq (retract A) A) ∧
        (∀ A B : Mat4, mEq (retract (mMul A B)) (mMul (retract A) (retract B))))

-- The Prop-valued predicates are transparent for elaboration, so a later proof
-- can unfold them and read a share equality as an integer identity.  The
-- attributes are stated here rather than on the definition lines so that no
-- annotation line starts with the ledger sigil.
attribute [reducible] gEq mEq mHerm IsHerm4 IsHerm2 IsDiag4 IsBitEntry IsBitState

end Qubiticks
