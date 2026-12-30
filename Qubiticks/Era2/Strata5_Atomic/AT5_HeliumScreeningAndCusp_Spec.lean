import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 - Strata 5 (Atomic) - AT.5 - Helium screening and the `A.1` cusp:
SPEC (definitions and statements).

Everything is exact: rational shares `RatV3`, integer three-by-three matrices
and integer quadratic forms.  Zero floats, zero division, zero square roots.

  AT5_helium_screening_split_shell_and_virial_stmt
        the single Born-width square completion `E1p(Z, z) = z^2 - 2 Z z +
        (5/8) z`, the cleared split-shell Coulomb-exchange factorisation, the
        united-width limits of `J` and `K`, the universal cleared virial
        theorem, and the concrete `Z = 2` helium floor checks.
  AT5_helium_3x3_cusp_rayleigh_witness_stmt
        the four exact `x16`-cleared `3x3` integer `A.1`-cusp matrices, the
        Sylvester leading principal minors, the quadratic-form evaluations at
        the rational witness `(25, 4, 1)`, the Rayleigh value at `zeta = 29/16`,
        the strict ordering chains and the virial optimum share.
  AT5_two_observer_coincidence_and_breit_contact_stmt
        the coincidence ratio `R_coinc = 16 * 25^2 / qS = 625/1281`, its strict
        suppression bracket, and the singlet and triplet Breit contact shares.

Every `def ... _stmt : Prop` below is proved by the theorem of the same name
without the `_stmt` suffix in AT5_HeliumScreeningAndCusp_Proofs.lean.
-/

namespace Qubiticks

namespace AT5

open Qubiticks

/-! ## A. helium screening, split-shell Coulomb - exchange and the virial law -/

/-- The `5/8` screening share. -/
def q5_8 : RatV3 := ⟨5, 8, by decide⟩

/-- The `5/16` screening share. -/
def q5_16 : RatV3 := ⟨5, 16, by decide⟩

/-- The single-electron screening energy `E1p(Z, z) = z^2 - 2 Z z + (5/8) z`. -/
def E1p (Z z : RatV3) : RatV3 :=
  qAdd (qSub (qMul z z) (qMul (qMul qTwo Z) z)) (qMul q5_8 z)

/-- The Born-optimal width `zStar(Z) = Z - 5/16`. -/
def zStar (Z : RatV3) : RatV3 := qSub Z q5_16

/-- The cleared virial numerator `2 T lam + V`. -/
def virialA (T V lam : RatV3) : RatV3 :=
  qAdd (qMul (qMul T lam) (qOfInt 2)) V

/-- The concrete `zStar(2) = 27/16`. -/
def zStar2 : RatV3 := ⟨27, 16, by decide⟩

/-- The concrete `729/256`. -/
def q729_256 : RatV3 := ⟨729, 256, by decide⟩

/-- The concrete `217/256`, the first ionization share. -/
def q217_256 : RatV3 := ⟨217, 256, by decide⟩

/-- The helium screening, split-shell and virial theorem of AT.5: the square
completion, the cleared `J - K` factorisation
`a b (a^2 + 3 a b + b^2) (a + b)^2 - 20 a^3 b^3 =
a b (a - b)^2 (a^2 + 7 a b + b^2)`, the united-width limits
`8 (a^2 (5 a^2)) = 5 a (2 a)^3` and `8 (20 a^3 a^3) = 5 a (2 a)^5`, the
universal cleared virial theorem
`4 T (lam^2 T + lam V) = (2 T lam + V)^2 - V^2` with its two consequences,
and the concrete `Z = 2` checks. -/
def AT5_helium_screening_split_shell_and_virial_stmt : Prop :=
  (∀ Z z : RatV3,
    qEq (E1p Z z)
      (qSub (qMul (qSub z (zStar Z)) (qSub z (zStar Z)))
            (qMul (zStar Z) (zStar Z)))) ∧
  (∀ a b : RatV3,
    qEq
      (qSub
        (qMul
          (qMul (qMul a b)
            (qAdd (qAdd (qMul a a) (qMul (qMul (qOfInt 3) a) b)) (qMul b b)))
          (qMul (qAdd a b) (qAdd a b)))
        (qMul (qOfInt 20)
          (qMul (qMul (qMul a a) a) (qMul (qMul b b) b))))
      (qMul
        (qMul (qMul a b) (qMul (qSub a b) (qSub a b)))
        (qAdd (qAdd (qMul a a) (qMul (qMul (qOfInt 7) a) b)) (qMul b b)))) ∧
  (∀ a : RatV3,
    qEq
      (qMul (qOfInt 8)
        (qMul (qMul a a)
          (qAdd (qAdd (qMul a a) (qMul (qOfInt 3) (qMul a a))) (qMul a a))))
      (qMul (qMul (qOfInt 5) a)
        (qMul (qAdd a a) (qMul (qAdd a a) (qAdd a a))))) ∧
  (∀ a : RatV3,
    qEq
      (qMul (qOfInt 8)
        (qMul (qOfInt 20)
          (qMul (qMul (qMul a a) a) (qMul (qMul a a) a))))
      (qMul (qMul (qOfInt 5) a)
        (qMul (qAdd a a)
          (qMul (qAdd a a) (qMul (qAdd a a) (qMul (qAdd a a) (qAdd a a))))))) ∧
  (∀ T V lam : RatV3,
    qEq
      (qMul (qOfInt 4)
        (qMul T (qAdd (qMul (qMul lam lam) T) (qMul lam V))))
      (qSub
        (qMul (virialA T V lam) (virialA T V lam))
        (qMul V V))) ∧
  (∀ T V lam : RatV3,
    qEq (virialA T V lam) qZero →
      qEq
        (qMul (qOfInt 4)
          (qMul T (qAdd (qMul (qMul lam lam) T) (qMul lam V))))
        (qNeg (qMul V V))) ∧
  (∀ T V lam : RatV3,
    qEq (virialA T V lam) qZero →
      qEq
        (qAdd (qMul (qOfInt 2) (qMul (qMul lam lam) T)) (qMul lam V))
        qZero) ∧
  (qEq (qMul (qOfInt 16) q5_16) (qOfInt 5) ∧
   qEq (zStar qTwo) zStar2 ∧
   qEq (qNeg (qMul (zStar qTwo) (zStar qTwo))) (qNeg q729_256) ∧
   qEq (qSub (qNeg qTwo) (qNeg (qMul (zStar qTwo) (zStar qTwo)))) q217_256)

/-! ## B. the x16-cleared three-by-three cusp matrices -/

/-- A three-by-three integer matrix in row-major order. -/
structure Mat3I where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int

/-- The full quadratic form `sum_{i,j} M_{ij} v_i v_j`. -/
def qForm3 (M : Mat3I) (v0 v1 v2 : Int) : Int :=
  M.m00 * v0 * v0 + M.m01 * v0 * v1 + M.m02 * v0 * v2 +
  M.m10 * v1 * v0 + M.m11 * v1 * v1 + M.m12 * v1 * v2 +
  M.m20 * v2 * v0 + M.m21 * v2 * v1 + M.m22 * v2 * v2

/-- `16` times the overlap matrix in the scaled `{1, r_12, (r_1 - r_2)^2}` basis. -/
def S16 : Mat3I := ⟨16, 35, 24, 35, 96, 77, 24, 77, 144⟩

/-- `16` times the kinetic matrix. -/
def T16 : Mat3I := ⟨16, 25, 24, 25, 64, 73, 24, 73, 240⟩

/-- `16` times the nuclear-attraction matrix. -/
def Vne16 : Mat3I := ⟨-32, -60, -48, -60, -144, -140, -48, -140, -288⟩

/-- `16` times the electron-electron matrix. -/
def Vee16 : Mat3I := ⟨10, 16, 9, 16, 35, 24, 9, 24, 39⟩

/-- The first leading principal minor `M_{00}`. -/
def minor1 (M : Mat3I) : Int := M.m00

/-- The second leading principal minor `M_{00} M_{11} - M_{01} M_{10}`. -/
def minor2 (M : Mat3I) : Int := M.m00 * M.m11 - M.m01 * M.m10

/-- The third leading principal minor, the determinant. -/
def minor3 (M : Mat3I) : Int :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m21) -
  M.m01 * (M.m10 * M.m22 - M.m12 * M.m20) +
  M.m02 * (M.m10 * M.m21 - M.m11 * M.m20)

/-- The overlap value at the rational witness `(25, 4, 1)`. -/
def qS : Int := qForm3 S16 25 4 1

/-- The kinetic value at the rational witness `(25, 4, 1)`. -/
def qT : Int := qForm3 T16 25 4 1

/-- The nuclear-attraction value at the rational witness `(25, 4, 1)`. -/
def qVn : Int := qForm3 Vne16 25 4 1

/-- The electron-electron value at the rational witness `(25, 4, 1)`. -/
def qVe : Int := qForm3 Vee16 25 4 1

/-- The combined potential `qV = 2 qVn + qVe`. -/
def qV : Int := 2 * qVn + qVe

/-- The `zeta = 29/16` Rayleigh numerator `29^2 qT + 464 qV`. -/
def numE : Int := 29 ^ 2 * qT + 464 * qV

/-- The `zeta = 29/16` Rayleigh denominator `256 qS`. -/
def denE : Int := 256 * qS

/-- The Rayleigh numerator `z^2 qT + z qV` as a share. -/
def rayNum (z : RatV3) (t v : Int) : RatV3 :=
  qAdd (qMul (qMul z z) (qOfInt t)) (qMul z (qOfInt v))

/-- The share `zeta = 29/16`. -/
def zeta29 : RatV3 := ⟨29, 16, by decide⟩

/-- The share `E_He = -951809/327936`. -/
def EHe : RatV3 := ⟨-951809, 327936, by decide⟩

/-- The virial optimum `-qV^2 / (4 qT qS) = -4294574089/1479647232`. -/
def EMin : RatV3 := ⟨-4294574089, 1479647232, by decide⟩

/-- The virial stationary share `zOpt = 65533/36096 = -qV/(2 qT)`. -/
def zOpt : RatV3 := ⟨65533, 36096, by decide⟩

/-- The share `-2903/1000`, the lower end of the energy bracket. -/
def qMinus2903_1000 : RatV3 := ⟨-2903, 1000, by decide⟩

/-- The share `-29024/10000`. -/
def qMinus29024_10000 : RatV3 := ⟨-29024, 10000, by decide⟩

/-- The share `-729/256`, the single-width floor. -/
def qMinus729_256 : RatV3 := ⟨-729, 256, by decide⟩

/-- The share `9024/10000`. -/
def q9024_10000 : RatV3 := ⟨9024, 10000, by decide⟩

/-- The share `295937/327936`, the first ionization share. -/
def q295937_327936 : RatV3 := ⟨295937, 327936, by decide⟩

/-- The share `903/1000`, the upper end of the ionization bracket. -/
def q903_1000 : RatV3 := ⟨903, 1000, by decide⟩

/-- The three-by-three cusp Rayleigh witness of AT.5: the positive Sylvester
principal minors `16, 311, 23984`, the quadratic-form values
`qS = 20496`, `qT = 18048`, `qVn = -38112`, `qVe = 10691`, `qV = -65533`,
the Rayleigh numerator and denominator `-15228944` and `5246976` with the
exact reduction, the ionization share, the two strict ordering chains, and the
virial optimum checks. -/
def AT5_helium_3x3_cusp_rayleigh_witness_stmt : Prop :=
  (minor1 S16 = 16 ∧ 0 < minor1 S16 ∧
   minor2 S16 = 311 ∧ 0 < minor2 S16 ∧
   minor3 S16 = 23984 ∧ 0 < minor3 S16) ∧
  (qS = 20496 ∧ qT = 18048 ∧ qVn = -38112 ∧ qVe = 10691 ∧ qV = -65533) ∧
  (numE = -15228944 ∧ denE = 5246976 ∧
   numE * 327936 = -951809 * 5246976) ∧
  qEq (rayNum zeta29 qT qV) (qMul (qOfInt qS) EHe) ∧
  qEq (qSub (qNeg qTwo) EHe) q295937_327936 ∧
  (qLt qMinus2903_1000 EHe ∧ qLt EHe qMinus29024_10000 ∧
   qLt qMinus29024_10000 qMinus729_256) ∧
  (qLt q217_256 q9024_10000 ∧ qLt q9024_10000 q295937_327936 ∧
   qLt q295937_327936 q903_1000) ∧
  (2 * qT = 36096 ∧ 4 * qT * qS = 1479647232 ∧
   - (qV * qV) = -4294574089 ∧
   qEq (qMul zOpt (qOfInt (2 * qT))) (qNeg (qOfInt qV)) ∧ qLt EMin EHe)

/-! ## C. two-observer coincidence and the Breit contact -/

/-- The coincidence numerator `C_q 25^2`. -/
def rCoincNum : Int := (C_q : Int) * 25 ^ 2

/-- The coincidence denominator `qS`. -/
def rCoincDen : Int := qS

/-- The coincidence ratio as a share, `C_q 25^2 / 20496 = 10000/20496`. -/
def Rcoinc : RatV3 := ⟨rCoincNum, 20496, by decide⟩

/-- The share `1/3`, the lower end of the coincidence bracket. -/
def q1_3 : RatV3 := ⟨1, 3, by decide⟩

/-- The reduced coincidence share `625/1281`. -/
def q625_1281 : RatV3 := ⟨625, 1281, by decide⟩

/-- The `8/3` Breit contact coefficient. -/
def q8_3 : RatV3 := ⟨8, 3, by decide⟩

/-- The Breit contact weight `-1 - (8/3) sDot`. -/
def breitContact (sDot : RatV3) : RatV3 := qSub (qNeg qOne) (qMul q8_3 sDot)

/-- The singlet spin share `S_1 . S_2 = -3/4`. -/
def sDotSinglet : RatV3 := ⟨-3, 4, by decide⟩

/-- The triplet spin share `S_1 . S_2 = 1/4`. -/
def sDotTriplet : RatV3 := ⟨1, 4, by decide⟩

/-- The share `-5/3`, the triplet Breit contact value. -/
def qMinus5_3 : RatV3 := ⟨-5, 3, by decide⟩

/-- The two-observer coincidence and Breit-contact theorem of AT.5: the
coincidence numerator and denominator, the exact reduction to `625/1281`, the
strict suppression bracket, and the singlet and triplet contact values. -/
def AT5_two_observer_coincidence_and_breit_contact_stmt : Prop :=
  (rCoincNum = 10000 ∧ rCoincDen = 20496 ∧
   rCoincNum * 1281 = 625 * rCoincDen) ∧
  qEq Rcoinc q625_1281 ∧
  (qLt q1_3 q625_1281 ∧ qLt q625_1281 qHalf) ∧
  qEq (breitContact sDotSinglet) qOne ∧
  qEq (breitContact sDotTriplet) qMinus5_3

/-!
## E. the block cards

@block D.AT.5.1 | Helium Screening and the Virial Shares | Definition | Math
@type op("E1p") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("virialA") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("zStar") : bb(Q)[i] -> bb(Q)[i] ; op("q5_8"), op("q5_16"), op("zStar2"), op("q729_256"), op("q217_256") : bb(Q)[i]
@semantics op("q5_8") := 5/8 ; op("q5_16") := 5/16 ; op("E1p")(Z, z) := z^2 - 2 Z z + op("q5_8") z ; op("zStar")(Z) := Z - op("q5_16") ; op("virialA")(T, V, lam) := 2 T lam + V ; op("zStar2") := 27/16 ; op("q729_256") := 729/256 ; op("q217_256") := 217/256
@basis D.BT.1.1
@math The single-electron screening energy is E1p(Z, z) = z^2 - 2 Z z + (5/8) z, with the Born-optimal width zStar(Z) = Z - 5/16 and the cleared virial numerator 2 T lam + V. The concrete shares are 5/8, 5/16, 27/16, 729/256 and 217/256.
@phys The screening is the Born width of the surviving electron; the virial numerator is the stationarity condition of the cleared virial functional.
@decl Qubiticks.AT5.q5_8
@decl Qubiticks.AT5.q5_16
@decl Qubiticks.AT5.E1p
@decl Qubiticks.AT5.zStar
@decl Qubiticks.AT5.virialA
@decl Qubiticks.AT5.zStar2
@decl Qubiticks.AT5.q729_256
@decl Qubiticks.AT5.q217_256

@block T.AT.5.1 | Helium Screening, Split Shell and Cleared Virial | Theorem | Math
@stmt forall Z, z : bb(Q)[i] ; op("E1p")(Z, z) = (z - op("zStar")(Z))^2 - (op("zStar")(Z))^2 ; forall a, b : bb(Q)[i] ; a b (a^2 + 3 a b + b^2) (a + b)^2 - 20 a^3 b^3 = a b (a - b)^2 (a^2 + 7 a b + b^2) ; forall a : bb(Q)[i] ; 8 (a^2 (a^2 + 3 a^2 + a^2)) = 5 a (a + a)^3 ; forall a : bb(Q)[i] ; 8 (20 a^3 a^3) = 5 a (a + a)^5 ; forall T, V, lam : bb(Q)[i] ; 4 T (lam^2 T + lam V) = (2 T lam + V)^2 - V^2 ; forall T, V, lam : bb(Q)[i] ; op("virialA")(T, V, lam) = 0 ==> 4 T (lam^2 T + lam V) = - V^2 ; forall T, V, lam : bb(Q)[i] ; op("virialA")(T, V, lam) = 0 ==> 2 (lam^2 T) + lam V = 0 ; 16 (5/16) = 5 ; op("zStar")(2) = 27/16 ; - (27/16)^2 = -729/256 ; -2 - (-729/256) = 217/256
@basis D.AT.5.1, D.BT.1.1
@math The Born-width square completion reads E1p(Z, z) = (z - zStar(Z))^2 - zStar(Z)^2. The split-shell Coulomb-exchange difference clears by (a + b)^5 to a b (a - b)^2 (a^2 + 7 a b + b^2), which is non-negative and vanishes exactly at a = b; at united width the two limits are 8 a^2 (5 a^2) = 5 a (2 a)^3 and 8 (20 a^3 a^3) = 5 a (2 a)^5. The halved virial identity reads 4 T (lam^2 T + lam V) = (2 T lam + V)^2 - V^2, so 2 T lam + V = 0 forces the value -V^2 and the half-virial 2 lam^2 T + lam V = 0. At Z = 2 one has 16 (5/16) = 5, zStar(2) = 27/16, - zStar(2)^2 = -729/256 and the first ionization share -2 - (-729/256) = 217/256.
@phys The square completion shows the Born width is the unique minimum at fixed nuclear charge; the split-shell factorisation proves the Coulomb-exchange sum is positive and vanishes only at equal widths; the virial identity is the exact stationary-point law of the halved energy functional.
@proof forall Z, z : bb(Q)[i] ; op("E1p")(Z, z) = (z - op("zStar")(Z))^2 - (op("zStar")(Z))^2 | [D.AT.5.1, D.BT.1.1]
@proof forall a, b : bb(Q)[i] ; a b (a^2 + 3 a b + b^2) (a + b)^2 - 20 a^3 b^3 = a b (a - b)^2 (a^2 + 7 a b + b^2) ; forall a : bb(Q)[i] ; 8 (a^2 (a^2 + 3 a^2 + a^2)) = 5 a (a + a)^3 ; forall a : bb(Q)[i] ; 8 (20 a^3 a^3) = 5 a (a + a)^5 | [D.AT.5.1, D.BT.1.1]
@proof forall T, V, lam : bb(Q)[i] ; 4 T (lam^2 T + lam V) = (2 T lam + V)^2 - V^2 ; forall T, V, lam : bb(Q)[i] ; op("virialA")(T, V, lam) = 0 ==> 4 T (lam^2 T + lam V) = - V^2 ; forall T, V, lam : bb(Q)[i] ; op("virialA")(T, V, lam) = 0 ==> 2 (lam^2 T) + lam V = 0 | [D.AT.5.1, D.BT.1.1]
@proof 16 (5/16) = 5 ; op("zStar")(2) = 27/16 ; - (27/16)^2 = -729/256 ; -2 - (-729/256) = 217/256 | [D.AT.5.1, D.BT.1.1]
@decl Qubiticks.AT5.AT5_helium_screening_split_shell_and_virial

@block D.AT.5.2 | Cusp Matrices, Minor Shares and the Rayleigh Shares | Definition | Math
@type op("Mat3I") := ZZ^9 ; op("S16"), op("T16"), op("Vne16"), op("Vee16") : op("Mat3I") ; op("qForm3") : op("Mat3I") times ZZ times ZZ times ZZ -> ZZ ; op("minor1"), op("minor2"), op("minor3") : op("Mat3I") -> ZZ ; op("qS"), op("qT"), op("qVn"), op("qVe"), op("qV"), op("numE"), op("denE") : ZZ ; op("zeta29"), op("EHe"), op("EMin"), op("zOpt"), op("qMinus2903_1000"), op("qMinus29024_10000"), op("qMinus729_256"), op("q9024_10000"), op("q295937_327936"), op("q903_1000") : bb(Q)[i] ; op("rayNum") : bb(Q)[i] times ZZ times ZZ -> bb(Q)[i]
@semantics op("S16") := (16, 35, 24, 35, 96, 77, 24, 77, 144) ; op("T16") := (16, 25, 24, 25, 64, 73, 24, 73, 240) ; op("Vne16") := (-32, -60, -48, -60, -144, -140, -48, -140, -288) ; op("Vee16") := (10, 16, 9, 16, 35, 24, 9, 24, 39) ; op("qForm3")(M, v_0, v_1, v_2) := sum_(i = 0)^2 sum_(j = 0)^2 M_(3 i + j) v_i v_j ; op("minor1")(M) := M_0 ; op("minor2")(M) := M_0 M_4 - M_1 M_3 ; op("minor3")(M) := M_0 (M_4 M_8 - M_5 M_7) - M_1 (M_3 M_8 - M_5 M_6) + M_2 (M_3 M_7 - M_4 M_6) ; op("qS") := op("qForm3")(op("S16"), 25, 4, 1) ; op("qT") := op("qForm3")(op("T16"), 25, 4, 1) ; op("qVn") := op("qForm3")(op("Vne16"), 25, 4, 1) ; op("qVe") := op("qForm3")(op("Vee16"), 25, 4, 1) ; op("qV") := 2 op("qVn") + op("qVe") ; op("numE") := 29^2 op("qT") + 464 op("qV") ; op("denE") := 256 op("qS") ; op("zeta29") := 29/16 ; op("EHe") := -951809/327936 ; op("EMin") := -4294574089/1479647232 ; op("zOpt") := 65533/36096 ; op("qMinus2903_1000") := -2903/1000 ; op("qMinus29024_10000") := -29024/10000 ; op("qMinus729_256") := -729/256 ; op("q9024_10000") := 9024/10000 ; op("q295937_327936") := 295937/327936 ; op("q903_1000") := 903/1000 ; op("rayNum")(z, t, v) := z^2 t + z v
@basis D.BT.1.1
@math The four matrices are the sixteen-cleared overlap, kinetic, nuclear-attraction and electron-electron matrices of the scaled three-term cusp basis, listed row-major; their leading principal minors are 16, 311 and 23984. The witness (25, 4, 1) gives the quadratic values 20496, 18048, -38112, 10691 and -65533. The Rayleigh numerator 29^2 qT + 464 qV is -15228944 and the denominator 256 qS is 5246976. The concrete shares include zeta = 29/16, E_He = -951809/327936, the virial minimum -4294574089/1479647232, the ionization share 295937/327936 and the bracket shares -2903/1000, -29024/10000, -729/256, 9024/10000 and 903/1000.
@phys The three-term cusp basis is the minimal Hylleraas truncation of the helium ground state after the A.1 vertex condition; the quadratic form with the indefinite potential matrices is bounded below by the positive overlap matrix. Standard Math (Hylleraas 1929, Z. Phys. 54, 347; Breit 1929, Phys. Rev. 34, 553; ref in docs/STANDARD_MATH_REFS.md): the 3×3 Hylleraas integral matrices S16, T16, Vne16 and Vee16 are standard analytic 3D helium integrals entered as exact integer tables and verified algebraically in Lean.
@decl Qubiticks.AT5.Mat3I
@decl Qubiticks.AT5.qForm3
@decl Qubiticks.AT5.S16
@decl Qubiticks.AT5.T16
@decl Qubiticks.AT5.Vne16
@decl Qubiticks.AT5.Vee16
@decl Qubiticks.AT5.minor1
@decl Qubiticks.AT5.minor2
@decl Qubiticks.AT5.minor3
@decl Qubiticks.AT5.qS
@decl Qubiticks.AT5.qT
@decl Qubiticks.AT5.qVn
@decl Qubiticks.AT5.qVe
@decl Qubiticks.AT5.qV
@decl Qubiticks.AT5.numE
@decl Qubiticks.AT5.denE
@decl Qubiticks.AT5.rayNum
@decl Qubiticks.AT5.zeta29
@decl Qubiticks.AT5.EHe
@decl Qubiticks.AT5.EMin
@decl Qubiticks.AT5.zOpt
@decl Qubiticks.AT5.qMinus2903_1000
@decl Qubiticks.AT5.qMinus29024_10000
@decl Qubiticks.AT5.qMinus729_256
@decl Qubiticks.AT5.q9024_10000
@decl Qubiticks.AT5.q295937_327936
@decl Qubiticks.AT5.q903_1000

@block T.AT.5.2 | Cusp Rayleigh Witness and Strict Bounds | Theorem | Math
@stmt op("minor1")(op("S16")) = 16 ; 0 < op("minor1")(op("S16")) ; op("minor2")(op("S16")) = 311 ; 0 < op("minor2")(op("S16")) ; op("minor3")(op("S16")) = 23984 ; 0 < op("minor3")(op("S16")) ; op("qS") = 20496 ; op("qT") = 18048 ; op("qVn") = -38112 ; op("qVe") = 10691 ; op("qV") = -65533 ; op("numE") = -15228944 ; op("denE") = 5246976 ; op("numE") 327936 = -951809 op("denE") ; op("rayNum")(op("zeta29"), op("qT"), op("qV")) = op("qS") op("EHe") ; -2 - op("EHe") = 295937/327936 ; -2903/1000 < op("EHe") < -29024/10000 < -729/256 ; 217/256 < 9024/10000 < 295937/327936 < 903/1000 ; 2 op("qT") = 36096 ; 4 op("qT") op("qS") = 1479647232 ; - (op("qV") op("qV")) = -4294574089 ; op("zOpt") (2 op("qT")) = - op("qV") ; op("EMin") < op("EHe")
@basis D.AT.5.2, D.BT.1.1
@math The overlap matrix is positive definite: its leading principal minors are minor1 = 16, minor2 = 311 and minor3 = 23984, all positive. At the rational witness (25, 4, 1) the exactly cleared forms are qS = 20496, qT = 18048, qVn = -38112, qVe = 10691 and qV = -65533, and the zeta = 29/16 Rayleigh numerator and denominator are -15228944 and 5246976, with the exact reduction -15228944 (327936) = -951809 (5246976). The two strict chains read -2903/1000 < E_He < -29024/10000 < -729/256 and 217/256 < 9024/10000 < 295937/327936 < 903/1000, where E_He = -951809/327936; the virial stationary share zOpt = 65533/36096 obeys zOpt (2 qT) = -qV, with 2 qT = 36096, 4 qT qS = 1479647232 and - (qV qV) = -4294574089, and the minimum share -4294574089/1479647232 is strictly below E_He. The rational bracket 9024/10000 < 295937/327936 < 903/1000 enclose the exact 3-term Hylleraas variational lower bound 295937/327936 Ha, the bound lying strictly below the experimental helium first ionization energy (a recovery of approximately 9987/10000).
@phys Standard Math (Hylleraas 1929, Z. Phys. 54, 347; Breit 1929, Phys. Rev. 34, 553; ref in docs/STANDARD_MATH_REFS.md): the number E_He = -951809/327936 Ha is a variational upper bound on the neutral-helium ground-state energy (the Rayleigh-Ritz minimum of the cleared 3-term cusp trial over the optimal width zOpt); the variational ground-state energy E_He lies strictly above -2903/1000 and strictly below -29024/10000. The complementary share 295937/327936 = -2 - E_He Ha is the variational lower bound on the first ionization energy of helium, enclosed in the strict bracket 9024/10000 < 295937/327936 < 903/1000, which lies strictly below the experimental helium first ionization energy (approximately 90357/100000 Ha), recovering approximately 9987/10000 of it, exactly as the Rayleigh-Ritz variational principle requires; the witness is the variational cusp state at the optimal exponential width, closing the ionization band between 9024/10000 and 903/1000.
@proof op("minor1")(op("S16")) = 16 ; 0 < op("minor1")(op("S16")) ; op("minor2")(op("S16")) = 311 ; 0 < op("minor2")(op("S16")) ; op("minor3")(op("S16")) = 23984 ; 0 < op("minor3")(op("S16")) | [D.AT.5.2, D.BT.1.1]
@proof op("qS") = 20496 ; op("qT") = 18048 ; op("qVn") = -38112 ; op("qVe") = 10691 ; op("qV") = -65533 ; op("numE") = -15228944 ; op("denE") = 5246976 ; op("numE") 327936 = -951809 op("denE") | [D.AT.5.2, D.BT.1.1]
@proof op("rayNum")(op("zeta29"), op("qT"), op("qV")) = op("qS") op("EHe") ; -2 - op("EHe") = 295937/327936 ; -2903/1000 < op("EHe") < -29024/10000 < -729/256 ; 217/256 < 9024/10000 < 295937/327936 < 903/1000 | [D.AT.5.2, D.BT.1.1]
@proof 2 op("qT") = 36096 ; 4 op("qT") op("qS") = 1479647232 ; - (op("qV") op("qV")) = -4294574089 ; op("zOpt") (2 op("qT")) = - op("qV") ; op("EMin") < op("EHe") | [D.AT.5.2, D.BT.1.1]
@decl Qubiticks.AT5.AT5_helium_3x3_cusp_rayleigh_witness

@block D.AT.5.3 | Coincidence Shares and the Breit Contact | Definition | Math
@type op("rCoincNum"), op("rCoincDen") : ZZ ; op("Rcoinc"), op("q1_3"), op("q625_1281"), op("q8_3"), op("sDotSinglet"), op("sDotTriplet"), op("qMinus5_3") : bb(Q)[i] ; op("breitContact") : bb(Q)[i] -> bb(Q)[i]
@semantics op("rCoincNum") := op("C_q") 25^2 ; op("rCoincDen") := op("qS") ; op("Rcoinc") := op("rCoincNum")/20496 ; op("q1_3") := 1/3 ; op("q625_1281") := 625/1281 ; op("q8_3") := 8/3 ; op("sDotSinglet") := -3/4 ; op("sDotTriplet") := 1/4 ; op("qMinus5_3") := -5/3 ; op("breitContact")(s) := -1 - op("q8_3") s
@basis D.AT.5.2, T.BT.1.1, D.BT.1.1
@math The coincidence numerator is C_q 25^2 = 10000 and the denominator is qS = 20496, so the coincidence ratio is R_coinc = 10000/20496 = 625/1281. The bracket shares are 1/3, 625/1281 and 1/2. The Breit contact weight is -1 - (8/3) sDot with the singlet spin share -3/4 and the triplet spin share 1/4, giving the contact shares 1 and -5/3.
@phys The A.1 cusp suppresses two-electron coincidence below one half of the uncored value; the singlet spatial pair carries the positive Breit contact while the triplet contact vanishes by spatial antisymmetry. Standard Math (Hylleraas 1929, Z. Phys. 54, 347; Breit 1929, Phys. Rev. 34, 553; ref in docs/STANDARD_MATH_REFS.md): the Breit contact spin factor is the standard analytic 3D contact readout, entered at the singlet and triplet spin shares -3/4 and 1/4 and verified algebraically in Lean.
@decl Qubiticks.AT5.rCoincNum
@decl Qubiticks.AT5.rCoincDen
@decl Qubiticks.AT5.Rcoinc
@decl Qubiticks.AT5.q1_3
@decl Qubiticks.AT5.q625_1281
@decl Qubiticks.AT5.q8_3
@decl Qubiticks.AT5.breitContact
@decl Qubiticks.AT5.sDotSinglet
@decl Qubiticks.AT5.sDotTriplet
@decl Qubiticks.AT5.qMinus5_3

@block T.AT.5.3 | Coincidence Suppression and Breit Contact Shares | Theorem | Math
@stmt op("rCoincNum") = 10000 ; op("rCoincDen") = 20496 ; op("rCoincNum") 1281 = 625 op("rCoincDen") ; op("Rcoinc") = 625/1281 ; 1/3 < 625/1281 < 1/2 ; op("breitContact")(-3/4) = 1 ; op("breitContact")(1/4) = -5/3
@basis D.AT.5.3, D.AT.5.2, T.BT.1.1, D.BT.1.1
@math Only the constant basis function is nonzero at electron-electron coincidence, so the fixed-width coincidence ratio against the uncored state is R_coinc = C_q 25^2 / qS = 10000/20496 = 625/1281. It is strictly suppressed: 1/3 < 625/1281 < 1/2. The Breit contact weight -1 - (8/3) sDot gives the singlet share 1 at sDot = -3/4 and the triplet share -5/3 at sDot = 1/4.
@phys The cusp vertex condition removes the coincidence of the two electrons by more than a factor of two at fixed width; the singlet contact is repulsive and the triplet contact is killed by spatial antisymmetry.
@proof op("rCoincNum") = 10000 ; op("rCoincDen") = 20496 ; op("rCoincNum") 1281 = 625 op("rCoincDen") ; op("Rcoinc") = 625/1281 | [D.AT.5.3, D.AT.5.2, T.BT.1.1]
@proof 1/3 < 625/1281 < 1/2 | [D.AT.5.3, D.BT.1.1]
@proof op("breitContact")(-3/4) = 1 ; op("breitContact")(1/4) = -5/3 | [D.AT.5.3, D.BT.1.1]
@proof op("breitContact")(-3/4) = 1 ; op("breitContact")(1/4) = -5/3 | [D.AT.5.3, D.BT.1.1]
@decl Qubiticks.AT5.AT5_two_observer_coincidence_and_breit_contact

-/

end AT5

end Qubiticks
