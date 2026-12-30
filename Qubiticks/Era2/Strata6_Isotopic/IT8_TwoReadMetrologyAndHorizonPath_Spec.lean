import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 - Strata 6 (Isotopic) - IT.8 - two-read metrology and the horizon path:
SPEC (definitions and statements).

Pure `RatV3` and `Int` algebra: finite geometric path closures, the `K_A`
Markov eigenvalue, the AR-Dirac gamma-capture and optical reduced-mass
identities, the weak-neutral-current nuclear charge, the Diophantine
uncertainty bounds and the colour-blind `p <-> n` transmutation partition.
Zero floats, zero division, zero square roots.

  IT8_finite_horizon_path_and_deadbeat_alpha_stmt
        the five- and six-tick geometric closures, the cleared alpha-valve
        Markov link, the `G_26` ultraviolet extinction checks, and the `K_A`
        eigenvalue stability trichotomy.
  IT8_two_read_nuclear_metrology_stmt
        the universal AR-Dirac gamma-capture and gamma-recoil identities, the
        reduced-mass isotope shift with and without the optical binding
        imprint, and the weak-neutral-current nuclear charge `Q_W = -N`.
  IT8_hact_incommensurability_and_weak_pn_partition_stmt
        the symbolic `x` bracket bounds for cycles `q = 1..6` with the
        irreducible gap at `q = 6`, and the colour-blind `p <-> n` edge
        partition.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT8

open Qubiticks

/-! ## A. the finite horizon path and the K_A alpha valve -/

/-- The share `1/4`. -/
def q1_4 : RatV3 := ⟨1, 4, by decide⟩

/-- The share `1/26`. -/
def q1_26 : RatV3 := ⟨1, 26, by decide⟩

/-- The share `1/10000000` (ten to the minus seven). -/
def q1_10000000 : RatV3 := ⟨1, 10000000, by decide⟩

/-- The share `3/4`. -/
def q3_4 : RatV3 := ⟨3, 4, by decide⟩

/-- The share `1/2`. -/
def q1_2 : RatV3 := ⟨1, 2, by decide⟩

/-- The five-tick geometric sum `geom5(r) = 1 + r + r^2 + r^3 + r^4`. -/
def geom5 (r : RatV3) : RatV3 :=
  qAdd
    (qAdd
      (qAdd (qAdd qOne r) (qMul r r))
      (qMul r (qMul r r)))
    (qMul r (qMul r (qMul r r)))

/-- The six-tick geometric sum `geom6(r) = geom5(r) + r^5`. -/
def geom6 (r : RatV3) : RatV3 :=
  qAdd (geom5 r) (qMul r (qMul r (qMul r (qMul r r))))

/-- The `K_A` Markov eigenvalue `evKA(A) = 1 - (1/4) A`. -/
def evKA (A : RatV3) : RatV3 :=
  qSub qOne (qMul q1_4 A)

/-- The finite horizon path and alpha-valve theorem of IT.8: the five- and
six-tick geometric closures `(1 - r) geom5(r) = 1 - r^5` and
`(1 - r) geom6(r) = 1 - r^6`, the cleared Markov link
`4 evKA(A) = 4 - A`, the `G_26` ultraviolet extinction `26^5 = 11881376`,
`10000000 < 26^5`, `(1/26)^5 < 10^-7`, the one-tick extinction
`1 - 26 (1/26) = 0` with `geom5(0) = 1`, and the `K_A` eigenvalue
trichotomy `3/4, 1/2, 1/4, 0, -1/4` for `A = 1..5`. -/
def IT8_finite_horizon_path_and_deadbeat_alpha_stmt : Prop :=
  (∀ r : RatV3,
    qEq (qMul (qSub qOne r) (geom5 r))
      (qSub qOne (qMul r (qMul r (qMul r (qMul r r)))))) ∧
  (∀ r : RatV3,
    qEq (qMul (qSub qOne r) (geom6 r))
      (qSub qOne (qMul r (qMul r (qMul r (qMul r (qMul r r))))))) ∧
  (∀ A : RatV3,
    qEq (qMul (qOfInt 4) (evKA A)) (qSub (qOfInt 4) A)) ∧
  (26 ^ 5 = 11881376 ∧ 10000000 < 26 ^ 5 ∧
   qLt (qMul q1_26 (qMul q1_26 (qMul q1_26 (qMul q1_26 q1_26))))
     q1_10000000 ∧
   qEq (qSub qOne (qMul (qOfInt 26) q1_26)) qZero ∧
   qEq (geom5 qZero) qOne ∧
   qEq (evKA qOne) q3_4 ∧ qLt qZero (evKA qOne) ∧
   qEq (evKA qTwo) q1_2 ∧ qLt qZero (evKA qTwo) ∧
   qEq (evKA qThree) q1_4 ∧ qLt qZero (evKA qThree) ∧
   qEq (evKA qFour) qZero ∧
   qEq (evKA (qOfInt 5)) (qNeg q1_4) ∧
   qLt (evKA (qOfInt 5)) qZero)

/-! ## B. the two-read nuclear metrology and the weak-neutral-current charge -/

/-- The AR-Dirac gamma-capture recoil equation
`2 (Mf + Q) Egam = Q (2 Mf + Q)`. -/
def gamRecEq (Mf Q Egam : RatV3) : Prop :=
  qEq (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam)
      (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))

/-- The leptonic-shell optical reduced-mass readout `(M + me) nu = nui M`. -/
def optReadEq (M me nui nu : RatV3) : Prop :=
  qEq (qMul (qAdd M me) nu) (qMul nui M)

/-- The weak-neutral-current nuclear charge
`qWeak(Z, N) = 2 (Z 0 + N (-1/2))` with the proton coupling zero and the
neutron coupling minus one half. -/
def qWeak (Z N : RatV3) : RatV3 :=
  qMul (qOfInt 2) (qAdd (qMul Z qZero) (qMul N (qNeg qHalf)))

/-- The two-read nuclear metrology theorem of IT.8: the universal AR-Dirac
gamma-capture shell identity, the exact gamma-recoil identity and its
`gamRecEq` consequence, the leptonic-shell reduced-mass isotope shift, the
optical binding imprint, and the weak-neutral-current charge `Q_W = -N`
with the five light-nucleus readouts. -/
def IT8_two_read_nuclear_metrology_stmt : Prop :=
  (∀ Mf Q Egam : RatV3,
    qEq
      (qSub
        (qSub
          (qMul (qSub (qAdd Mf Q) Egam) (qSub (qAdd Mf Q) Egam))
          (qMul Egam Egam))
        (qMul Mf Mf))
      (qSub
        (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
        (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam))) ∧
  (∀ Mf Q Egam : RatV3,
    qEq
      (qMul (qMul (qOfInt 2) (qAdd Mf Q)) (qSub Q Egam))
      (qAdd (qMul Q Q)
        (qSub
          (qMul Q (qAdd (qMul (qOfInt 2) Mf) Q))
          (qMul (qMul (qOfInt 2) (qAdd Mf Q)) Egam)))) ∧
  (∀ Mf Q Egam : RatV3, gamRecEq Mf Q Egam →
    qEq (qMul (qMul (qOfInt 2) (qAdd Mf Q)) (qSub Q Egam)) (qMul Q Q)) ∧
  (∀ M1 M2 me nui nu1 nu2 : RatV3,
    optReadEq M1 me nui nu1 → optReadEq M2 me nui nu2 →
    qEq
      (qMul (qMul (qAdd M1 me) (qAdd M2 me)) (qSub nu2 nu1))
      (qMul (qMul nui me) (qSub M2 M1))) ∧
  (∀ M0 B me nui nu1 nu2 : RatV3,
    optReadEq M0 me nui nu1 → optReadEq (qSub M0 B) me nui nu2 →
    qEq
      (qMul (qMul (qAdd M0 me) (qAdd (qSub M0 B) me)) (qSub nu2 nu1))
      (qNeg (qMul (qMul nui me) B))) ∧
  (∀ Z N : RatV3, qEq (qWeak Z N) (qNeg N)) ∧
  (qEq (qWeak qOne qZero) qZero ∧
   qEq (qWeak qOne qOne) (qNeg qOne) ∧
   qEq (qWeak qOne qTwo) (qNeg qTwo) ∧
   qEq (qWeak qTwo qOne) (qNeg qOne) ∧
   qEq (qWeak qTwo qTwo) (qNeg qTwo))

/-! ## C. the Diophantine uncertainty bounds and the p <-> n partition -/

/-- The share `1/10`. -/
def q1_10 : RatV3 := ⟨1, 10, by decide⟩

/-- The share `9/10`. -/
def q9_10 : RatV3 := ⟨9, 10, by decide⟩

/-- The share `17/100`. -/
def q17_100 : RatV3 := ⟨17, 100, by decide⟩

/-- The share `18/100`. -/
def q18_100 : RatV3 := ⟨18, 100, by decide⟩

/-- The share `102/100`. -/
def q102_100 : RatV3 := ⟨102, 100, by decide⟩

/-- The share `108/100`. -/
def q108_100 : RatV3 := ⟨108, 100, by decide⟩

/-- The share `1/50`. -/
def q1_50 : RatV3 := ⟨1, 50, by decide⟩

/-- The share `2/25`. -/
def q2_25 : RatV3 := ⟨2, 25, by decide⟩

/-- The `p <-> n` pair count `n_pn(Z, N) = Z N`. -/
def nPn (Z N : RatV3) : RatV3 := qMul Z N

/-- The `h_act = 2 ln 3` Diophantine uncertainty floor and the `p <-> n`
partition theorem of IT.8: over the symbolic bracket
`17/100 < x < 18/100` every cycle `q = 1..5` keeps `q x` strictly inside
`(1/10, 9/10)`, the cycle `q = 6` has `102/100 < 6 x < 108/100` and gap
`1/50 < 6 x - 1 < 2/25`, and the colour-blind edge counts satisfy
`Z(Z-1) + N(N-1) + 2 Z N = (Z+N)(Z+N-1)` with the concrete counts
`0, 1, 2, 2, 4`. -/
def IT8_hact_incommensurability_and_weak_pn_partition_stmt : Prop :=
  (∀ x : RatV3,
    qLt q17_100 x → qLt x q18_100 →
    ((qLt q1_10 x ∧ qLt x q9_10) ∧
     (qLt q1_10 (qMul (qOfInt 2) x) ∧
      qLt (qMul (qOfInt 2) x) q9_10) ∧
     (qLt q1_10 (qMul (qOfInt 3) x) ∧
      qLt (qMul (qOfInt 3) x) q9_10) ∧
     (qLt q1_10 (qMul (qOfInt 4) x) ∧
      qLt (qMul (qOfInt 4) x) q9_10) ∧
     (qLt q1_10 (qMul (qOfInt 5) x) ∧
      qLt (qMul (qOfInt 5) x) q9_10) ∧
     (qLt q102_100 (qMul (qOfInt 6) x) ∧
      qLt (qMul (qOfInt 6) x) q108_100 ∧
      qLt q1_50 (qSub (qMul (qOfInt 6) x) qOne) ∧
      qLt (qSub (qMul (qOfInt 6) x) qOne) q2_25))) ∧
  (∀ Z N : RatV3,
    qEq
      (qAdd (qAdd (qMul Z (qSub Z qOne)) (qMul N (qSub N qOne)))
        (qMul (qOfInt 2) (nPn Z N)))
      (qMul (qAdd Z N) (qSub (qAdd Z N) qOne))) ∧
  (qEq (nPn qZero qTwo) qZero ∧
   qEq (nPn qOne qOne) qOne ∧
   qEq (nPn qOne qTwo) qTwo ∧
   qEq (nPn qTwo qOne) qTwo ∧
   qEq (nPn qTwo qTwo) (qOfInt 4))

/-!
## E. the block cards

@block D.IT.8.1 | Geometric Horizon Shares and the K_A Eigenvalue | Definition | Math
@type op("geom5"), op("geom6"), op("evKA") : bb(Q)[i] -> bb(Q)[i] ; op("q1_4"), op("q1_26"), op("q1_10000000"), op("q3_4"), op("q1_2") : bb(Q)[i]
@semantics op("q1_4") := 1/4 ; op("q1_26") := 1/26 ; op("q1_10000000") := 1/10000000 ; op("q3_4") := 3/4 ; op("q1_2") := 1/2 ; op("geom5")(r) := 1 + r + r^2 + r^3 + r^4 ; op("geom6")(r) := op("geom5")(r) + r^5 ; op("evKA")(A) := 1 - (1/4) A
@basis D.BT.1.1, D.BT.3.3
@math The five-tick geometric sum is geom5(r) = 1 + r + r^2 + r^3 + r^4 and the six-tick sum is geom6(r) = geom5(r) + r^5. The K_A Markov eigenvalue is evKA(A) = 1 - (1/4) A. The rational shares are one quarter, one twenty-sixth, one ten-millionth, three quarters and one half.
@phys The geometric sum is the finite horizon path integral over five and six K-ticks: the residual r is the one-tick leakage ratio. The K_A eigenvalue is the Markov survival rate of a nucleus with mass share A; it hits one quarter at A = 3 and vanishes at A = 4, the dead-beat alpha seal.
@decl Qubiticks.IT8.q1_4
@decl Qubiticks.IT8.q1_26
@decl Qubiticks.IT8.q1_10000000
@decl Qubiticks.IT8.q3_4
@decl Qubiticks.IT8.q1_2
@decl Qubiticks.IT8.geom5
@decl Qubiticks.IT8.geom6
@decl Qubiticks.IT8.evKA

@block T.IT.8.1 | Finite Horizon Path and the Dead-Beat Alpha Valve | Theorem | Math
@stmt forall r : bb(Q)[i] ; (1 - r) op("geom5")(r) = 1 - r^5 ; forall r : bb(Q)[i] ; (1 - r) op("geom6")(r) = 1 - r^6 ; forall A : bb(Q)[i] ; 4 op("evKA")(A) = 4 - A ; 26^5 = 11881376 ; 10000000 < 26^5 ; op("q1_26")^5 < op("q1_10000000") ; 1 - 26 op("q1_26") = 0 ; op("geom5")(0) = 1 ; op("evKA")(1) = 3/4 ; 0 < op("evKA")(1) ; op("evKA")(2) = 1/2 ; 0 < op("evKA")(2) ; op("evKA")(3) = 1/4 ; 0 < op("evKA")(3) ; op("evKA")(4) = 0 ; op("evKA")(5) = -1/4 ; op("evKA")(5) < 0
@basis D.IT.8.1, D.BT.1.1, D.BT.3.3
@math The finite geometric closures hold universally: (1 - r) geom5(r) = 1 - r^5 and (1 - r) geom6(r) = 1 - r^6. The alpha-valve Markov link, cleared by four, is 4 evKA(A) = 4 - A, matching minus A times the quarter-minus-reciprocal expression when that reciprocal is cleared. The G_26 ultraviolet extinction at the five-tick horizon reads 26^5 = 11881376 with 10000000 < 26^5, which certifies (1/26)^5 < 10^-7, and 1 - 26 (1/26) = 0 is the one-tick exact extinction with geom5(0) = 1. The K_A stability trichotomy closes: evKA(1) = 3/4 > 0, evKA(2) = 1/2 > 0, evKA(3) = 1/4 > 0, evKA(4) = 0 is the exact one-tick dead-beat seal of helium, and evKA(5) = -1/4 < 0 is the sign-flip oscillation instability of helium-five.
@phys The horizon path integral closes after five and six ticks at the committed BO5 bulk horizon; the twenty-sixth power is the ultraviolet extinction of the G_26 carrier, and the K_A eigenvalue shows the stable diffusion for A = 1, 2, 3, the exact dead-beat seal at A = 4, and the oscillating sign flip at A = 5.
@proof forall r : bb(Q)[i] ; (1 - r) op("geom5")(r) = 1 - r^5 ; forall r : bb(Q)[i] ; (1 - r) op("geom6")(r) = 1 - r^6 ; forall A : bb(Q)[i] ; 4 op("evKA")(A) = 4 - A | [D.IT.8.1, D.BT.1.1, D.BT.3.3]
@proof 26^5 = 11881376 ; 10000000 < 26^5 ; op("q1_26")^5 < op("q1_10000000") ; 1 - 26 op("q1_26") = 0 ; op("geom5")(0) = 1 | [D.IT.8.1, D.BT.1.1]
@proof op("evKA")(1) = 3/4 ; 0 < op("evKA")(1) ; op("evKA")(2) = 1/2 ; 0 < op("evKA")(2) ; op("evKA")(3) = 1/4 ; 0 < op("evKA")(3) | [D.IT.8.1, D.BT.1.1]
@proof op("evKA")(4) = 0 ; op("evKA")(5) = -1/4 ; op("evKA")(5) < 0 | [D.IT.8.1, D.BT.1.1]
@decl Qubiticks.IT8.IT8_finite_horizon_path_and_deadbeat_alpha

@block D.IT.8.2 | Gamma Recoil, Optical Readout and the Weak Charge | Definition | Math
@type op("gamRecEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("optReadEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("qWeak") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("gamRecEq")(x, Q, E) <=> (2 (x + Q) E = Q (2 x + Q)) ; op("optReadEq")(M, m, u, v) <=> ((M + m) v = u M) ; op("qWeak")(Z, N) := 2 (Z 0 + N (-1/2))
@basis D.BT.1.1, D.BT.3.3
@math The gamma-capture recoil equation is 2 (x + Q) E = Q (2 x + Q), the optical readout is (M + m) v = u M, and the weak-neutral-current nuclear charge is qWeak(Z, N) = 2 (Z 0 + N (-1/2)) with the proton coupling zero and the neutron coupling minus one half.
@phys Standard Math (standard nuclear-metrology formulas; ref in docs/STANDARD_MATH_REFS.md): the weak-neutral-current nuclear charge Q_W = -N, the relativistic gamma-capture recoil and the reduced-mass optical isotope-shift equations are standard nuclear-metrology readouts evaluated on the corpus shares; the gamma-capture recoil is the AR-Dirac shell readout of a photon emitted from a nucleus of mass share Q; the optical readout is the reduced-mass spectral shift of a leptonic shell. The weak charge sums the proton and neutron neutral-current couplings, and only the neutron contributes.
@decl Qubiticks.IT8.gamRecEq
@decl Qubiticks.IT8.optReadEq
@decl Qubiticks.IT8.qWeak

@block T.IT.8.2 | Gamma Recoil, Reduced-Mass Shift and the Weak Charge | Theorem | Math
@stmt forall x, Q, E : bb(Q)[i] ; ((x + Q) - E)^2 - E^2 - x^2 = Q (2 x + Q) - 2 (x + Q) E ; forall x, Q, E : bb(Q)[i] ; 2 (x + Q) (Q - E) = Q^2 + (Q (2 x + Q) - 2 (x + Q) E) ; forall x, Q, E : bb(Q)[i] ; op("gamRecEq")(x, Q, E) ==> 2 (x + Q) (Q - E) = Q^2 ; forall x_1, x_2, m, u, v_1, v_2 : bb(Q)[i] ; op("optReadEq")(x_1, m, u, v_1) ==> op("optReadEq")(x_2, m, u, v_2) ==> (x_1 + m) (x_2 + m) (v_2 - v_1) = u m (x_2 - x_1) ; forall x_0, B, m, u, v_1, v_2 : bb(Q)[i] ; op("optReadEq")(x_0, m, u, v_1) ==> op("optReadEq")(x_0 - B, m, u, v_2) ==> (x_0 + m) ((x_0 - B) + m) (v_2 - v_1) = - (u m B) ; forall Z, N : bb(Q)[i] ; op("qWeak")(Z, N) = - N ; op("qWeak")(1, 0) = 0 ; op("qWeak")(1, 1) = -1 ; op("qWeak")(1, 2) = -2 ; op("qWeak")(2, 1) = -1 ; op("qWeak")(2, 2) = -2
@basis D.IT.8.2, D.BT.1.1, D.BT.3.3
@math The AR-Dirac gamma-capture shell identity holds universally: ((x + Q) - E)^2 - E^2 - x^2 = Q (2 x + Q) - 2 (x + Q) E. The exact gamma-recoil identity reads 2 (x + Q) (Q - E) = Q^2 + (Q (2 x + Q) - 2 (x + Q) E), so the recoil equation implies 2 (x + Q) (Q - E) = Q^2. Assuming the two optical readouts the reduced-mass isotope shift is (x_1 + m)(x_2 + m)(v_2 - v_1) = u m (x_2 - x_1), and with the bound mass x_2 = x_0 - B against the unbound x_1 = x_0 it becomes (x_0 + m)((x_0 - B) + m)(v_2 - v_1) = - (u m B). Universally qWeak(Z, N) = -N, and the five light nuclei read out 0, -1, -2, -1 and -2.
@phys Standard Math (standard nuclear-metrology formulas; ref in docs/STANDARD_MATH_REFS.md): the weak-neutral-current nuclear charge Q_W = -N, the relativistic gamma-capture recoil and the reduced-mass optical isotope-shift equations are standard nuclear-metrology readouts evaluated on the corpus shares; the gamma-capture shell identity is the squared-free recoil relation of the AR-Dirac carrier; it turns the photon energy into the mass-share recoil. The optical readout ties the leptonic reduced mass to the nuclear mass, so the isotope shift is proportional to the mass difference, and binding shifts it by the exact optical imprint. The weak charge is blind to the proton and counts only the neutrons.
@proof forall x, Q, E : bb(Q)[i] ; ((x + Q) - E)^2 - E^2 - x^2 = Q (2 x + Q) - 2 (x + Q) E ; forall x, Q, E : bb(Q)[i] ; 2 (x + Q) (Q - E) = Q^2 + (Q (2 x + Q) - 2 (x + Q) E) | [D.IT.8.2, D.BT.1.1]
@proof forall x, Q, E : bb(Q)[i] ; op("gamRecEq")(x, Q, E) ==> 2 (x + Q) (Q - E) = Q^2 | [D.IT.8.2, D.BT.1.1]
@proof forall x_1, x_2, m, u, v_1, v_2 : bb(Q)[i] ; op("optReadEq")(x_1, m, u, v_1) ==> op("optReadEq")(x_2, m, u, v_2) ==> (x_1 + m) (x_2 + m) (v_2 - v_1) = u m (x_2 - x_1) ; forall x_0, B, m, u, v_1, v_2 : bb(Q)[i] ; op("optReadEq")(x_0, m, u, v_1) ==> op("optReadEq")(x_0 - B, m, u, v_2) ==> (x_0 + m) ((x_0 - B) + m) (v_2 - v_1) = - (u m B) | [D.IT.8.2, D.BT.1.1]
@proof forall Z, N : bb(Q)[i] ; op("qWeak")(Z, N) = - N ; op("qWeak")(1, 0) = 0 ; op("qWeak")(1, 1) = -1 ; op("qWeak")(1, 2) = -2 ; op("qWeak")(2, 1) = -1 ; op("qWeak")(2, 2) = -2 | [D.IT.8.2, D.BT.1.1]
@decl Qubiticks.IT8.IT8_two_read_nuclear_metrology

@block D.IT.8.3 | Stride Bracket Shares and the Pair Counts | Definition | Math
@type op("nPn") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q1_10"), op("q9_10"), op("q17_100"), op("q18_100"), op("q102_100"), op("q108_100"), op("q1_50"), op("q2_25") : bb(Q)[i]
@semantics op("q1_10") := 1/10 ; op("q9_10") := 9/10 ; op("q17_100") := 17/100 ; op("q18_100") := 18/100 ; op("q102_100") := 102/100 ; op("q108_100") := 108/100 ; op("q1_50") := 1/50 ; op("q2_25") := 2/25 ; op("nPn")(Z, N) := Z N
@basis D.BT.1.1, D.BT.3.3
@math The bracket shares are one tenth, nine tenths, seventeen hundredths, eighteen hundredths, one hundred two hundredths, one hundred eight hundredths, one fiftieth and two twenty-fifths. The proton-neutron pair count is nPn(Z, N) = Z N.
@phys The bracket shares are the rational interval that contains ln 3/(2 pi); the pair count is the number of proton-neutron edges in the colour-blind p-to-n transmutation graph, so the total edge count is the nucleon pair count.
@decl Qubiticks.IT8.q1_10
@decl Qubiticks.IT8.q9_10
@decl Qubiticks.IT8.q17_100
@decl Qubiticks.IT8.q18_100
@decl Qubiticks.IT8.q102_100
@decl Qubiticks.IT8.q108_100
@decl Qubiticks.IT8.q1_50
@decl Qubiticks.IT8.q2_25
@decl Qubiticks.IT8.nPn

@block T.IT.8.3 | Diophantine Uncertainty Bounds and the Pair Partition | Theorem | Math
@stmt forall x : bb(Q)[i] ; 17/100 < x ==> x < 18/100 ==> (1/10 < x and x < 9/10) and (1/10 < 2 x and 2 x < 9/10) and (1/10 < 3 x and 3 x < 9/10) and (1/10 < 4 x and 4 x < 9/10) and (1/10 < 5 x and 5 x < 9/10) and (102/100 < 6 x and 6 x < 108/100 and 1/50 < 6 x - 1 and 6 x - 1 < 2/25) ; forall Z, N : bb(Q)[i] ; Z (Z - 1) + N (N - 1) + 2 op("nPn")(Z, N) = (Z + N) (Z + N - 1) ; op("nPn")(0, 2) = 0 ; op("nPn")(1, 1) = 1 ; op("nPn")(1, 2) = 2 ; op("nPn")(2, 1) = 2 ; op("nPn")(2, 2) = 4
@basis D.IT.8.3, D.BT.1.1, D.BT.3.3
@math Universally over the bracket 17/100 < x < 18/100 every cycle q = 1, 2, 3, 4, 5 keeps q x strictly inside (1/10, 9/10), the first K_4 baryon cycle q = 6 has 102/100 < 6 x < 108/100 and the strict irreducible gap 1/50 < 6 x - 1 < 2/25, and the colour-blind edge partition closes: Z (Z - 1) + N (N - 1) + 2 nPn(Z, N) = (Z + N)(Z + N - 1). The concrete pair counts of the dineutron, deuteron, triton, helion and helium are 0, 1, 2, 2 and 4.
@phys The bracket is the committed bound on ln 3/(2 pi), the action share divided by four pi. The five-tick bulk horizon never reaches unity, and the sixth tick is the first to cross one by the irreducible gap, which is the Diophantine uncertainty floor. The colour-blind p-to-n graph splits its edges into proton-proton, neutron-neutron and proton-neutron pairs, and the last count is Z N.
@proof forall x : bb(Q)[i] ; 17/100 < x ==> x < 18/100 ==> (1/10 < x and x < 9/10) and (1/10 < 2 x and 2 x < 9/10) and (1/10 < 3 x and 3 x < 9/10) and (1/10 < 4 x and 4 x < 9/10) and (1/10 < 5 x and 5 x < 9/10) and (102/100 < 6 x and 6 x < 108/100 and 1/50 < 6 x - 1 and 6 x - 1 < 2/25) | [D.IT.8.3, D.BT.1.1]
@proof forall Z, N : bb(Q)[i] ; Z (Z - 1) + N (N - 1) + 2 op("nPn")(Z, N) = (Z + N) (Z + N - 1) | [D.IT.8.3, D.BT.1.1]
@proof op("nPn")(0, 2) = 0 ; op("nPn")(1, 1) = 1 ; op("nPn")(1, 2) = 2 | [D.IT.8.3, D.BT.1.1]
@proof op("nPn")(2, 1) = 2 ; op("nPn")(2, 2) = 4 | [D.IT.8.3, D.BT.1.1]
@decl Qubiticks.IT8.IT8_hact_incommensurability_and_weak_pn_partition

-/

end IT8

end Qubiticks
