import Qubiticks.Era0.Strata1_Qubitic.QB8_UnifiedRungRotation_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.12 — SPEC: the pair-carrier block trace and
the mean-field lock, the universal general-$N$ cone-vertex Schur theorem with
the gateway recoil and the Kirchhoff spanning-tree invariance, and the
universal $k$-attachment quotient spectrum with the $k=1$ pressureless dust
uniqueness.

Everything is exact rational arithmetic.  The symbolic identities are stated
division-free over the exact rational shares and are cleared against their
exact denominators; the pair-carrier lock is a trace-linearity identity over
the Gaussian pair algebra, and the $k$-attachment determinant is given by the
exact row-4 and $(0,0)$ Laplace expansions with zero huge matrix sums.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace BO12

open Qubiticks

/-! ## A. the pair-carrier block and the pair states -/

/-- The `(i, j)` carrier block of the zero-parameter operator
`L_tot = I_4 ⊗ L_26 + Π_V ⊗ I_26`: the `4 × 4` Gaussian matrix
`L_ij · I_4 + d_ij · Π_V`, with the exact `1:1` coefficient on the vector
share `p_V(ρ)` and zero free coupling constants. -/
def pairCarrierBlk (Lij dij : RatV3) : Mat4 :=
  mAdd (mScale (gOfRat Lij) I4) (mScale (gOfRat dij) PiV)

/-- The `2T`-twirled Werner state of the pair space,
`ρ_W(p) = ((1 − p)/3) · Π_R + p · Π_V`, as an explicit `4 × 4` matrix over the
exact rational shares. -/
def rhoW (p : RatV3) : Mat4 :=
  mAdd (mScale (gOfRat (qMul qThird (qSub qOne p))) PiR)
    (mScale (gOfRat p) PiV)

/-- The rung-1 future-bit lift `ι_fut(ρ_1) = ρ_1 ⊗ I_2/2`, the `QB8` lift. -/
def iotaFut (rx ry rz : RatV3) : Mat4 := QB8.rung1 rx ry rz

/-! ## B. the general-N cone-vertex Schur shares -/

/-- The Sherman–Morrison denominator clear over symbolic `g, N`:
`g(g + N)(g + 1) + g(g + 1) = g(g + 1)(g + N + 1)`, certifying
`1 + c(g) G_uu = (g + N + 1)/(g + N)` for `c(g) = g/(g + 1)` and
`G_uu = (g + 1)/(g(g + N))`. -/
def smClearEq (g N : RatV3) : Prop :=
  qEq
    (qAdd
      (qMul g (qMul (qAdd g N) (qAdd g qOne)))
      (qMul g (qAdd g qOne)))
    (qMul g (qMul (qAdd g qOne) (qAdd g (qAdd N qOne))))

/-- The luminous finite non-zero shift clear over symbolic `g, N`:
`(g + 1)(g + N)(g + N + 1) − N(N + 1) = g(g² + (2N + 2)g + (N² + 3N + 1))`. -/
def luminousShiftEq (g N : RatV3) : Prop :=
  qEq
    (qSub
      (qMul (qAdd g qOne) (qMul (qAdd g N) (qAdd g (qAdd N qOne))))
      (qMul N (qAdd N qOne)))
    (qMul g
      (qAdd
        (qMul g g)
        (qAdd
          (qMul (qAdd (qMul (qOfInt 2) N) (qOfInt 2)) g)
          (qAdd (qMul N N) (qAdd (qMul (qOfInt 3) N) qOne)))))

/-- The constant-layer identity `N² + 3N + 1 = (N + 1)² + N`. -/
def coneConstEq (N : RatV3) : Prop :=
  qEq
    (qAdd (qMul N N) (qAdd (qMul (qOfInt 3) N) qOne))
    (qAdd (qMul (qAdd N qOne) (qAdd N qOne)) N)

/-- The cone-vertex (`D⁺`) gateway recoil clear over symbolic `g, N`:
`(g + N)(g + N + 1) − N(N + 1)(g + 1) = g(g + 1 + N − N²)`. -/
def gatewayRecoilEq (g N : RatV3) : Prop :=
  qEq
    (qSub
      (qMul (qAdd g N) (qAdd g (qAdd N qOne)))
      (qMul (qMul N (qAdd N qOne)) (qAdd g qOne)))
    (qMul g (qSub (qAdd (qAdd g qOne) N) (qMul N N)))

/-- The Kirchhoff `1`-loop determinant polynomial: `(g + 1)(g + N + 1) =
g(g + N + 2) + (N + 1)`, whose `g = 0` value is `N + 1`. -/
def kirchhoffDetEq (g N : RatV3) : Prop :=
  qEq
    (qMul (qAdd g qOne) (qAdd g (qAdd N qOne)))
    (qAdd (qMul g (qAdd g (qAdd N (qOfInt 2)))) (qAdd N qOne))

/-! ## C. the k-attachment quotient spectrum -/

/-- The exact `3 × 3` determinant over the rational shares (division-free). -/
def det3R (a b c d e f g h i : RatV3) : RatV3 :=
  qAdd
    (qMul a (qSub (qMul e i) (qMul f h)))
    (qAdd
      (qNeg (qMul b (qSub (qMul d i) (qMul f g))))
      (qMul c (qSub (qMul d h) (qMul e g))))

/-- The exact `4 × 4` determinant by the row-4 Laplace expansion over the
rational shares (division-free, zero huge matrix sums). -/
def det4R
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : RatV3) :
    RatV3 :=
  qAdd
    (qNeg (qMul m30
      (det3R m01 m02 m03 m11 m12 m13 m21 m22 m23)))
    (qAdd
      (qMul m31
        (det3R m00 m02 m03 m10 m12 m13 m20 m22 m23))
      (qAdd
        (qNeg (qMul m32
          (det3R m00 m01 m03 m10 m11 m13 m20 m21 m23)))
        (qMul m33
          (det3R m00 m01 m02 m10 m11 m12 m20 m21 m22))))

/-- The `4 × 4` minor `minor44`: the top-left block of the `5 × 5` quotient
matrix `Q_k(g)` (rows and columns `0..3`). -/
def minor44 (g k : RatV3) : RatV3 :=
  det4R
    (qAdd g (qOfInt 16)) (qNeg k) (qNeg (qSub (qOfInt 16) k)) qZero
    (qNeg qOne) (qSub (qAdd g (qOfInt 26)) k) (qNeg (qSub (qOfInt 16) k)) (qNeg (qOfInt 8))
    (qNeg qOne) (qNeg k) (qAdd (qAdd g (qOfInt 9)) k) (qNeg (qOfInt 8))
    qZero (qNeg k) (qNeg (qSub (qOfInt 16) k)) (qAdd g (qOfInt 16))

/-- The `4 × 4` minor `minor41`: rows `0..3`, columns `{0, 2, 3, 4}` of
`Q_k(g)`. -/
def minor41 (g k : RatV3) : RatV3 :=
  det4R
    (qAdd g (qOfInt 16)) (qNeg (qSub (qOfInt 16) k)) qZero qZero
    (qNeg qOne) (qNeg (qSub (qOfInt 16) k)) (qNeg (qOfInt 8)) (qNeg qOne)
    (qNeg qOne) (qAdd (qAdd g (qOfInt 9)) k) (qNeg (qOfInt 8)) qZero
    qZero (qNeg (qSub (qOfInt 16) k)) (qAdd g (qOfInt 16)) qZero

/-- The row-4 Laplace determinant of `Q_k(g)`:
`detQ5(g, k) = (g + k) · minor44(g, k) + k · minor41(g, k)`. -/
def detQ5 (g k : RatV3) : RatV3 :=
  qAdd
    (qMul (qAdd g k) (minor44 g k))
    (qMul k (minor41 g k))

/-- The `3 × 3` sub-determinant `detSub33` of the `(0,0)` cofactor expansion. -/
def detSub33 (g k : RatV3) : RatV3 :=
  det3R
    (qSub (qAdd g (qOfInt 26)) k) (qNeg (qSub (qOfInt 16) k)) (qNeg (qOfInt 8))
    (qNeg k) (qAdd (qAdd g (qOfInt 9)) k) (qNeg (qOfInt 8))
    (qNeg k) (qNeg (qSub (qOfInt 16) k)) (qAdd g (qOfInt 16))

/-- The `3 × 3` sub-determinant `detSub30` of the `(0,0)` cofactor expansion. -/
def detSub30 (g k : RatV3) : RatV3 :=
  det3R
    (qNeg (qSub (qOfInt 16) k)) (qNeg (qOfInt 8)) (qNeg qOne)
    (qAdd (qAdd g (qOfInt 9)) k) (qNeg (qOfInt 8)) qZero
    (qNeg (qSub (qOfInt 16) k)) (qAdd g (qOfInt 16)) qZero

/-- The `(0,0)` cofactor of `Q_k(g)`:
`cofQ4(g, k) = (g + k) · detSub33(g, k) + k · detSub30(g, k)`. -/
def cofQ4 (g k : RatV3) : RatV3 :=
  qAdd
    (qMul (qAdd g k) (detSub33 g k))
    (qMul k (detSub30 g k))

/-- The cubic self-interaction `cubicD(k) = k(k − 1)` on the naturals. -/
def cubicD (k : Nat) : Nat := k * (k - 1)

/-! ## D. the three statements -/

/-- The pair-carrier mean-field lock: the universal block trace, the Werner
and rung-1 instantiations, and the three cleared mean-field / quenched /
hard-Zeno comparison identities. -/
def BO12_pair_carrier_lock_stmt : Prop :=
  (∀ (rho : Mat4) (Lij dij : RatV3),
    gEq
      (tr4 (mMul rho (pairCarrierBlk Lij dij)))
      (gAdd
        (gMul (gOfRat Lij) (tr4 rho))
        (gMul (gOfRat dij) (tr4 (mMul rho PiV))))) ∧
  (∀ (Lij dij p : RatV3),
    gEq
      (tr4 (mMul (rhoW p) (pairCarrierBlk Lij dij)))
      (gAdd (gOfRat Lij) (gMul (gOfRat p) (gOfRat dij)))) ∧
  (∀ (rx ry rz Lij dij : RatV3),
    gEq
      (gMul (gOfRat (qOfInt 4))
        (tr4 (mMul (iotaFut rx ry rz) (pairCarrierBlk Lij dij))))
      (gOfRat (qAdd (qMul (qOfInt 4) Lij) dij))) ∧
  (∀ p : RatV3,
    qEq (qSub (qMul (qAdd qOne p) (qSub (qOfInt 2) p)) (qOfInt 2))
      (qMul p (qSub qOne p))) ∧
  (∀ p : RatV3,
    qEq (qSub qOne (qMul (qSub qOne p) (qAdd qOne p))) (qMul p p)) ∧
  (∀ p : RatV3,
    qEq (qSub (qSub (qOfInt 2) p) (qMul (qOfInt 2) (qSub qOne p))) p)

/-- The universal general-$N$ cone-vertex Schur theorem: the five cleared
identities, the Kirchhoff spanning-tree invariance in division-free cleared
form, and the `N = 25` specialization recovering `BO.11`. -/
def BO12_general_cone_schur_stmt : Prop :=
  (∀ g N : RatV3, smClearEq g N) ∧
  (∀ g N : RatV3, luminousShiftEq g N) ∧
  (∀ N : RatV3, coneConstEq N) ∧
  (∀ g N : RatV3, gatewayRecoilEq g N) ∧
  (∀ g N : RatV3, kirchhoffDetEq g N) ∧
  (∀ N dN dN1 tN tN1 : RatV3,
    qEq dN1 (qMul (qAdd N qOne) tN1) →
    qEq dN (qMul N tN) →
    qEq (qMul N dN1) (qMul (qAdd N qOne) dN) →
    qEq (qMul N (qMul (qAdd N qOne) tN1))
      (qMul (qAdd N qOne) (qMul N tN))) ∧
  qEq (qAdd (qMul (qOfInt 2) (qOfInt 25)) (qOfInt 2)) (qOfInt 52) ∧
  qEq (qAdd (qMul (qOfInt 25) (qOfInt 25))
        (qAdd (qMul (qOfInt 3) (qOfInt 25)) (qOfInt 1)))
    (qOfInt 701) ∧
  qEq (qMul (qOfInt 25) (qOfInt 26)) (qOfInt 650) ∧
  qEq (qSub (qAdd (qOfInt 1) (qOfInt 25)) (qMul (qOfInt 25) (qOfInt 25)))
    (qOfInt (-599)) ∧
  qEq (⟨26, 25, by decide⟩ : RatV3)
    (qAdd qOne (⟨1, 25, by decide⟩ : RatV3))

/-- The universal $k$-attachment quotient spectrum and the $k = 1$
pressureless dust uniqueness: the `detQ5` factorization, the `cofQ4`
expansion, the two cleared `EM` identities, the cubic self-interaction
uniqueness, and the four exact witnesses. -/
def BO12_k_attachment_dust_stmt : Prop :=
  (∀ g k : RatV3,
    qEq (detQ5 g k)
      (qMul g
        (qMul (qAdd g k)
          (qMul (qAdd g (qOfInt 16))
            (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))))) ∧
  (∀ g k : RatV3,
    qEq (cofQ4 g k)
      (qAdd
        (qMul g (qMul g (qMul g g)))
        (qAdd
          (qMul (qMul g (qMul g g)) k)
          (qAdd
            (qMul (qOfInt 51) (qMul g (qMul g g)))
            (qAdd
              (qMul (qOfInt 51) (qMul (qMul g g) k))
              (qAdd
                (qMul (qOfInt 666) (qMul g g))
                (qAdd
                  (qMul (qOfInt 665) (qMul g k))
                  (qAdd (qMul (qOfInt 416) g) (qMul (qOfInt 400) k))))))))) ∧
  (∀ g k : RatV3,
    qEq
      (qSub (cofQ4 g k)
        (qMul (qAdd (qAdd (qMul g g) (qMul (qOfInt 25) g)) (qOfInt 16))
          (qMul (qAdd g k) (qAdd g (qOfInt 26)))))
      (qNeg (qMul k (qAdd g (qOfInt 16))))) ∧
  (∀ g k : RatV3,
    qEq
      (qSub (qMul (qAdd g k) (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))
        (qMul (qOfInt 650) k))
      (qMul g
        (qAdd
          (qAdd (qMul g g) (qMul g k))
          (qAdd (qMul (qOfInt 51) g)
            (qAdd (qMul (qOfInt 51) k) (qOfInt 650)))))) ∧
  (∀ k : Nat, 1 ≤ k → (cubicD k = 0 ↔ k = 1)) ∧
  (cubicD 1 = 0 ∧ (650 + 51 * 1) * 422500 = 701 * (422500 * 1)) ∧
  (cubicD 5 = 20 ∧ (650 + 51 * 5) * 422500 = 181 * (422500 * 5)) ∧
  (cubicD 6 = 30 ∧ (650 + 51 * 6) * 633750 = 239 * (422500 * 6)) ∧
  (cubicD 16 = 240 ∧ (650 + 51 * 16) * 3380000 = 733 * (422500 * 16))

/-! ## E. the block cards

@block D.BO.12.1 | Pair-Carrier Block, Werner State and Rung-1 Lift | Definition | Math
@type op("pairCarrierBlk") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("rhoW") : bb(Q)[i] -> op("Mat")(4) ; op("iotaFut") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(4)
@semantics op("pairCarrierBlk")(op("Lij"), op("dij")) := op("Lij") op("I4") + op("dij") op("PiV") ; op("rhoW")(p) := ((1 - p)/3) op("PiR") + p op("PiV") ; op("iotaFut")(r_x, r_y, r_z) := op("rung1")(r_x, r_y, r_z)
@basis D.BT.3.3, D.BT.3.4, D.QB.8.1
@math The pair-carrier block is the four-by-four Gaussian matrix that the zero-parameter total operator induces on a single carrier slot: the carrier share times the pair identity plus the carrier share times the vector projector, with the exact one-to-one coefficient on the vector share and no free coupling constant. The Werner state is the twirled mixture of the reflecting and vector projectors placing weight p on the vector channel. The rung-1 lift is the future-bit Kronecker lift of the first-rung qubit state.
@phys The block is the (i, j) carrier block of the coupled pair-carrier operator; the lock that follows fixes its trace against every pair state coefficient-exactly.
@decl Qubiticks.BO12.pairCarrierBlk
@decl Qubiticks.BO12.rhoW
@decl Qubiticks.BO12.iotaFut

@block T.BO.12.1 | Pair-Carrier Mean-Field Lock and Instantiations | Theorem | Math
@stmt forall rho : op("Mat")(4); forall op("Lij"), op("dij") : bb(Q)[i] ; op("tr4")(rho op("pairCarrierBlk")(op("Lij"), op("dij"))) = op("Lij") op("tr4")(rho) + op("dij") op("tr4")(rho op("PiV")) ; forall op("Lij"), op("dij"), p : bb(Q)[i] ; op("tr4")(op("rhoW")(p) op("pairCarrierBlk")(op("Lij"), op("dij"))) = op("Lij") + p op("dij") ; forall r_x, r_y, r_z, op("Lij"), op("dij") : bb(Q)[i] ; 4 op("tr4")(op("iotaFut")(r_x, r_y, r_z) op("pairCarrierBlk")(op("Lij"), op("dij"))) = 4 op("Lij") + op("dij") ; forall p : bb(Q)[i] ; (1 + p)(2 - p) - 2 = p(1 - p) ; forall p : bb(Q)[i] ; 1 - (1 - p)(1 + p) = p^2 ; forall p : bb(Q)[i] ; (2 - p) - 2(1 - p) = p
@basis D.BO.12.1, D.BT.3.3, D.BT.3.4, D.QB.8.1
@math The block trace is locked: against every pair state the carrier block traces to the first carrier share times the state trace plus the second carrier share times the vector share, the one-to-one coefficient on the vector share fixed exactly. On the Werner state the lock reads the first share plus p times the second, so p equal to zero returns the first share and p equal to one returns their sum. On the rung-1 lift the cleared trace is four times the first share plus the second, the exact quarter vector coefficient for every Bloch direction. The three comparison identities lock the mean-field, quenched and hard-Zeno eigenvalue shifts: quenched minus mean-field is p(1 - p), mean-field minus hard-Zeno is p squared, and quenched minus hard-Zeno is p.
@phys The lock is the mean-field closure of the coupled pair-carrier operator; the Werner and rung-1 instantiations are the two committed pair states, and the three comparisons are the exact eigenvalue shifts between the three closure schemes.
@proof forall rho : op("Mat")(4); forall op("Lij"), op("dij") : bb(Q)[i] ; op("tr4")(rho op("pairCarrierBlk")(op("Lij"), op("dij"))) = op("Lij") op("tr4")(rho) + op("dij") op("tr4")(rho op("PiV")) | [D.BO.12.1, D.BT.3.3, D.BT.3.4]
@proof forall op("Lij"), op("dij"), p : bb(Q)[i] ; op("tr4")(op("rhoW")(p) op("pairCarrierBlk")(op("Lij"), op("dij"))) = op("Lij") + p op("dij") | [D.BO.12.1, D.QB.8.1]
@proof forall r_x, r_y, r_z, op("Lij"), op("dij") : bb(Q)[i] ; 4 op("tr4")(op("iotaFut")(r_x, r_y, r_z) op("pairCarrierBlk")(op("Lij"), op("dij"))) = 4 op("Lij") + op("dij") | [D.BO.12.1, D.QB.8.1]
@proof forall p : bb(Q)[i] ; (1 + p)(2 - p) - 2 = p(1 - p) ; 1 - (1 - p)(1 + p) = p^2 ; (2 - p) - 2(1 - p) = p | [D.BO.12.1, D.BT.1.1]
@decl Qubiticks.BO12.BO12_pair_carrier_lock

@block D.BO.12.2 | General-N Cone-Vertex Schur Shares | Definition | Math
@type op("smClearEq"), op("luminousShiftEq"), op("gatewayRecoilEq"), op("kirchhoffDetEq") : bb(Q)[i] times bb(Q)[i] -> bb(B) ; op("coneConstEq") : bb(Q)[i] -> bb(B)
@semantics op("smClearEq")(g, N) <=> g(g + N)(g + 1) + g(g + 1) = g(g + 1)(g + N + 1) ; op("luminousShiftEq")(g, N) <=> (g + 1)(g + N)(g + N + 1) - N(N + 1) = g(g^2 + (2 N + 2) g + (N^2 + 3 N + 1)) ; op("coneConstEq")(N) <=> N^2 + 3 N + 1 = (N + 1)^2 + N ; op("gatewayRecoilEq")(g, N) <=> (g + N)(g + N + 1) - N(N + 1)(g + 1) = g(g + 1 + N - N^2) ; op("kirchhoffDetEq")(g, N) <=> (g + 1)(g + N + 1) = g(g + N + 2) + (N + 1)
@basis D.BO.11.2, D.BT.1.1
@math The five cleared shares of the universal cone-vertex Schur theorem over a symbolic vertex count N and a symbolic share g. The Sherman-Morrison denominator clear certifies the cone self-energy one plus c(g) times the cone Green entry; the luminous finite non-zero shift clear carries the quadratic g squared plus (2N + 2) g plus (N squared + 3N + 1); the constant-layer identity rewrites N squared + 3N + 1 as (N + 1) squared + N; the cone-vertex gateway recoil clear is g times g + 1 + N - N squared; and the Kirchhoff one-loop determinant is g times g + N + 2 plus N + 1, whose g equal to zero value is N + 1.
@phys These are the division-free, denominator-cleared forms of the general-N cone resolvent, its gateway recoil and the Kirchhoff spanning-tree determinant, specializing to the twenty-five-to-twenty-six pair at N = 25.
@decl Qubiticks.BO12.smClearEq
@decl Qubiticks.BO12.luminousShiftEq
@decl Qubiticks.BO12.coneConstEq
@decl Qubiticks.BO12.gatewayRecoilEq
@decl Qubiticks.BO12.kirchhoffDetEq

@block T.BO.12.2 | Universal General-N Cone Schur, Recoil and Kirchhoff | Theorem | Math
@stmt forall g, N : bb(Q)[i] ; (op("smClearEq")(g, N) and op("luminousShiftEq")(g, N) and op("gatewayRecoilEq")(g, N) and op("kirchhoffDetEq")(g, N)) ; forall N : bb(Q)[i] ; op("coneConstEq")(N) ; forall N, op("dN"), op("dN1"), op("tN"), op("tN1") : bb(Q)[i] ; ((op("dN1") = (N + 1) op("tN1")) and (op("dN") = N op("tN")) and (N op("dN1") = (N + 1) op("dN"))) ==> (N((N + 1) op("tN1")) = (N + 1)(N op("tN"))) ; 2 times 25 + 2 = 52 ; 25^2 + 3 times 25 + 1 = 701 ; 25 times 26 = 650 ; 1 + 25 - 25^2 = -599 ; 26/25 = 1 + 1/25
@basis D.BO.12.2, D.BO.11.2, D.BT.1.1
@math Over every symbolic vertex count N and share g the four cleared identities hold exactly: the Sherman-Morrison denominator clear, the luminous finite non-zero shift with its quadratic numerator, the cone-vertex gateway recoil, and the Kirchhoff one-loop determinant whose constant term is N + 1. The constant layer satisfies N squared + 3N + 1 = (N + 1) squared + N. The Kirchhoff spanning-tree invariance is division-free: the reduced determinants of the cone-lift pair obey N times det-prime of the (N+1)-vertex line graph equal to (N + 1) times det-prime of the N-vertex line graph, and with det-prime equal to the vertex count times the spanning-tree count this forces the cleared product identity, the exact spanning-tree invariance. At N = 25 the shares recover the twenty-five-to-twenty-six pair: two times twenty-five plus two is fifty-two, the quadratic constant is seven hundred one, the product is six hundred fifty, the recoil constant is minus five hundred ninety-nine, and the Kirchhoff ratio is twenty-six twenty-fifths.
@phys The general-N cone-vertex Schur theorem unifies the luminous resolvent, the D-plus gateway recoil and the Kirchhoff spanning-tree count; the pendant-leaf cone lift leaves the spanning-tree count invariant, and the N = 25 slice is the committed bosonic pair.
@proof forall g, N : bb(Q)[i] ; op("smClearEq")(g, N) ; op("luminousShiftEq")(g, N) | [D.BO.12.2, D.BT.1.1]
@proof forall g, N : bb(Q)[i] ; op("gatewayRecoilEq")(g, N) ; op("kirchhoffDetEq")(g, N) ; forall N : bb(Q)[i] ; op("coneConstEq")(N) | [D.BO.12.2]
@proof forall N, op("dN"), op("dN1"), op("tN"), op("tN1") : bb(Q)[i] ; ((op("dN1") = (N + 1) op("tN1")) and (op("dN") = N op("tN")) and (N op("dN1") = (N + 1) op("dN"))) ==> (N((N + 1) op("tN1")) = (N + 1)(N op("tN"))) | [D.BO.12.2, D.BO.11.2]
@proof 2 times 25 + 2 = 52 ; 25^2 + 3 times 25 + 1 = 701 ; 25 times 26 = 650 ; 1 + 25 - 25^2 = -599 ; 26/25 = 1 + 1/25 | [D.BO.12.2, D.BO.11.2, D.BT.1.1]
@decl Qubiticks.BO12.BO12_general_cone_schur

@block D.BO.12.3 | k-Attachment Quotient Spectrum and Dust Uniqueness | Definition | Math
@type op("minor44"), op("minor41"), op("detQ5"), op("detSub33"), op("detSub30"), op("cofQ4") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("cubicD") : bb(N) -> bb(N)
@semantics op("detQ5")(g, k) := (g + k) op("minor44")(g, k) + k op("minor41")(g, k) ; op("cofQ4")(g, k) := (g + k) op("detSub33")(g, k) + k op("detSub30")(g, k) ; op("cubicD")(k) := k(k - 1)
@basis D.BO.11.3, D.BO.9.1, D.BT.1.1
@math The five-by-five quotient matrix of the negative-parity node attached directly to k core nodes has rows g + 16, minus k, minus (16 - k), zero, zero; minus one, g + 26 - k, minus (16 - k), minus eight, minus one; minus one, minus k, g + 9 + k, minus eight, zero; zero, minus k, minus (16 - k), g + 16, zero; and zero, minus k, zero, zero, g + k. Its row-four Laplace determinant is detQ5, the sum of (g + k) times the top-left 4 by 4 minor and k times the column-one-deleted 4 by 4 minor; its (0,0) cofactor is cofQ4, the sum of (g + k) times the 3 by 3 sub-detSub33 and k times the 3 by 3 sub-detSub30, both by exact Laplace expansion with zero huge matrix sums. The cubic self-interaction is cubicD of k equal to k times k - 1.
@phys The quotient spectrum is the active pole set of the k-attached carrier; the detQ5 factorization exposes it for every k, and the cubicD uniqueness isolates the single pressureless dust attachment.
@decl Qubiticks.BO12.minor44
@decl Qubiticks.BO12.minor41
@decl Qubiticks.BO12.detQ5
@decl Qubiticks.BO12.detSub33
@decl Qubiticks.BO12.detSub30
@decl Qubiticks.BO12.cofQ4
@decl Qubiticks.BO12.cubicD

@block T.BO.12.3 | k-Attachment Spectrum, EM Resolvents and Dust Uniqueness | Theorem | Math
@stmt forall g, k : bb(Q)[i] ; op("detQ5")(g, k) = g(g + k)(g + 16)(g + 25)(g + 26) ; forall g, k : bb(Q)[i] ; op("cofQ4")(g, k) = g^4 + g^3 k + 51 g^3 + 51 g^2 k + 666 g^2 + 665 g k + 416 g + 400 k ; forall g, k : bb(Q)[i] ; op("cofQ4")(g, k) - (g^2 + 25 g + 16)(g + k)(g + 26) = -k(g + 16) ; forall g, k : bb(Q)[i] ; (g + k)(g + 25)(g + 26) - 650 k = g(g^2 + g k + 51 g + 51 k + 650) ; forall k : bb(N) ; ((1 <= k) ==> (op("cubicD")(k) = 0 <=> k = 1)) ; (op("cubicD")(1) = 0 and (650 + 51 times 1) times 422500 = 701 times (422500 times 1)) ; (op("cubicD")(5) = 20 and (650 + 51 times 5) times 422500 = 181 times (422500 times 5)) ; (op("cubicD")(6) = 30 and (650 + 51 times 6) times 633750 = 239 times (422500 times 6)) ; (op("cubicD")(16) = 240 and (650 + 51 times 16) times 3380000 = 733 times (422500 times 16))
@basis D.BO.12.3, D.BO.11.3, D.BO.9.1, D.BT.1.1
@math The row-four Laplace determinant factors for every attachment count k as g times (g + k) times (g + 16) times (g + 25) times (g + 26), so the active spectrum is zero, k, 16, 25, 26. The (0,0) cofactor expands to the quartic g to the fourth plus g cubed k plus 51 g cubed plus 51 g squared k plus 666 g squared plus 665 g k plus 416 g plus 400 k. The full electromagnetic resolvent difference clears to minus k times (g + 16), and the non-zero finite electromagnetic shift clears to g times g squared plus g k plus 51 g plus 51 k plus 650. The cubic self-interaction vanishes only at k = 1: for every k at least one, cubicD k = 0 if and only if k = 1, the single pressureless dust attachment. The four witnesses at k = 1, 5, 6, 16 give the cubic values zero, twenty, thirty, two hundred forty together with the exact clearing identities.
@phys The k-attachment quotient spectrum is exact for every k; the electromagnetic resolvent differences are the radiative shifts of the attached carrier, and the dust uniqueness isolates the one attachment with no cubic self-interaction.
@proof forall g, k : bb(Q)[i] ; op("detQ5")(g, k) = g(g + k)(g + 16)(g + 25)(g + 26) | [D.BO.12.3, D.BT.1.1]
@proof forall g, k : bb(Q)[i] ; op("cofQ4")(g, k) = g^4 + g^3 k + 51 g^3 + 51 g^2 k + 666 g^2 + 665 g k + 416 g + 400 k | [D.BO.12.3]
@proof forall g, k : bb(Q)[i] ; op("cofQ4")(g, k) - (g^2 + 25 g + 16)(g + k)(g + 26) = -k(g + 16) ; (g + k)(g + 25)(g + 26) - 650 k = g(g^2 + g k + 51 g + 51 k + 650) | [D.BO.12.3, D.BO.11.3]
@proof forall k : bb(N) ; ((1 <= k) ==> (op("cubicD")(k) = 0 <=> k = 1)) | [D.BO.12.3]
@proof (op("cubicD")(1) = 0 and (650 + 51 times 1) times 422500 = 701 times (422500 times 1)) ; (op("cubicD")(5) = 20 and (650 + 51 times 5) times 422500 = 181 times (422500 times 5)) ; (op("cubicD")(6) = 30 and (650 + 51 times 6) times 633750 = 239 times (422500 times 6)) ; (op("cubicD")(16) = 240 and (650 + 51 times 16) times 3380000 = 733 times (422500 times 16)) | [D.BO.12.3, D.BT.1.1]
@decl Qubiticks.BO12.BO12_k_attachment_dust
-/

end BO12

end Qubiticks