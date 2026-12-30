import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO1_Vacuum_Spec
import Qubiticks.Era2.Strata5_Atomic.AT4_NuclearShellTower_Spec

/-!
Era 2 - Strata 6 (Isotopic) - IT.7 - multi-quark simplex and clusters:
SPEC (definitions and statements).

Pure `RatV3` and `Nat` algebra: the exact SU(6) colour-magnetic Casimir of the
`3A`-quark bags, the Wigner `SU(4)` pair split with the Harvey parentage and
the twelve-dimensional particle-hole duality, the stride-pairing
delta-shares, the `K_A` simplex coefficients, and the universal AR-Dirac
nonlinear lapse binding law.  Zero floats, zero division, zero square roots.

  IT7_su6_color_magnetic_casimir_stmt
        the three-cleared colour-magnetic Casimir `mcm3(N,S,T)`, its gap
        `dmcm3(A,S,T)` against `A` isolated nucleons, the seven s-shell
        landmarks, the `9:7` core barrier ratio, and the gap shares against
        `C_q` and `cumInfo 4`.
  IT7_wigner_pair_split_and_parentage_stmt
        the universal eight-cleared Wigner pair counts `n31x8`, `n13x8`,
        their sum and difference laws, the four light-nucleus pairs, the
        Harvey `6q` parentage partition and the `12D` particle-hole duality
        through `BO1.chooseNat`.
  IT7_open_floodgates_simplex_binding_stmt
        the stride-pairing recursion `strideG`, the delta share `gDelta`
        against the all-baryon `AT4.Geps`, the three reduced delta-shares, the
        strong-Kerr and weak-isospin `K_A` simplex shares `cStr` and `cIso`
        for the five light nuclei, and the universal AR-Dirac nonlinear lapse
        binding law with its equivalent core condition.

Every `def ... _stmt : Prop` below is proved by the theorem of the same name
without the `_stmt` suffix in IT7_MultiQuarkSimplexAndClusters_Proofs.lean.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT7

open Qubiticks

/-! ## A. the SU(6) colour-magnetic Casimir and the gap against isolated nucleons -/

/-- The share `3/2`. -/
def q3_2 : RatV3 := ⟨3, 2, by decide⟩

/-- The three-cleared colour-magnetic Casimir
`mcm3(N, S, T) = 4 N^2 - 24 N + 12 T (T + 1) + 4 S (S + 1)`; this is three
times `M_CM = (4/3) N^2 - 8 N + 4 T(T + 1) + (4/3) S(S + 1)`. -/
def mcm3 (N S T : RatV3) : RatV3 :=
  qAdd
    (qAdd (qSub (qMul (qOfInt 4) (qMul N N)) (qMul (qOfInt 24) N))
      (qMul (qOfInt 12) (qMul T (qAdd T qOne))))
    (qMul (qOfInt 4) (qMul S (qAdd S qOne)))

/-- The gap of a `3A`-quark bag against `A` isolated nucleons:
`dmcm3(A, S, T) = mcm3(3 A, S, T) + 24 A`. -/
def dmcm3 (A S T : RatV3) : RatV3 :=
  qAdd (mcm3 (qMul (qOfInt 3) A) S T) (qMul (qOfInt 24) A)

/-- The SU(6) colour-magnetic Casimir and the nuclear core barriers of IT.7:
the seven s-shell landmarks
`(1, 1/2, 1/2) -> (-24, 0)`, `(1, 3/2, 3/2) -> (24, 48)`,
`(2, 1, 0) -> (8, 56)`, `(2, 0, 1) -> (24, 72)`, `(2, 3, 0) -> (48, 96)`,
`(3, 1/2, 1/2) -> (120, 192)`, `(4, 0, 0) -> (288, 384)`; the `9:7` hard-core
ratio `72 * 7 = 56 * 9 = 504`; and the gap shares
`48 = 3 C_q`, `64 = 4 C_q`, `128 = 8 C_q`, `192 = 3 * 64`,
`384 = 3 * 128`, `cumInfo 4 = 128`. -/
def IT7_su6_color_magnetic_casimir_stmt : Prop :=
  (qEq (mcm3 (qOfInt 3) qHalf qHalf) (qOfInt (-24)) ∧
   qEq (dmcm3 qOne qHalf qHalf) qZero) ∧
  (qEq (mcm3 (qOfInt 3) q3_2 q3_2) (qOfInt 24) ∧
   qEq (dmcm3 qOne q3_2 q3_2) (qOfInt 48)) ∧
  (qEq (mcm3 (qOfInt 6) qOne qZero) (qOfInt 8) ∧
   qEq (dmcm3 qTwo qOne qZero) (qOfInt 56)) ∧
  (qEq (mcm3 (qOfInt 6) qZero qOne) (qOfInt 24) ∧
   qEq (dmcm3 qTwo qZero qOne) (qOfInt 72)) ∧
  (qEq (mcm3 (qOfInt 6) (qOfInt 3) qZero) (qOfInt 48) ∧
   qEq (dmcm3 qTwo (qOfInt 3) qZero) (qOfInt 96)) ∧
  (qEq (mcm3 (qOfInt 9) qHalf qHalf) (qOfInt 120) ∧
   qEq (dmcm3 (qOfInt 3) qHalf qHalf) (qOfInt 192)) ∧
  (qEq (mcm3 (qOfInt 12) qZero qZero) (qOfInt 288) ∧
   qEq (dmcm3 (qOfInt 4) qZero qZero) (qOfInt 384)) ∧
  (C_q = 16 ∧ 48 = 3 * C_q ∧ 64 = 4 * C_q ∧ 128 = 8 * C_q ∧
   192 = 3 * 64 ∧ 384 = 3 * 128 ∧
   72 * 7 = 56 * 9 ∧ 56 * 9 = 504 ∧
   QB1.cumInfo 4 = 128)

/-! ## B. the Wigner SU(4) pair split and the Harvey parentage -/

/-- The share `1/9`. -/
def q1_9 : RatV3 := ⟨1, 9, by decide⟩

/-- The share `4/45`. -/
def q4_45 : RatV3 := ⟨4, 45, by decide⟩

/-- The share `4/5`. -/
def q4_5 : RatV3 := ⟨4, 5, by decide⟩

/-- The eight-cleared Wigner `3S1` pair count
`n31x8(A, S) = 3 A (A - 2) + 4 S (S + 1)`. -/
def n31x8 (A S : RatV3) : RatV3 :=
  qAdd (qMul (qMul (qOfInt 3) A) (qSub A qTwo))
       (qMul (qOfInt 4) (qMul S (qAdd S qOne)))

/-- The eight-cleared Wigner `1S0` pair count
`n13x8(A, S) = A (A + 2) - 4 S (S + 1)`. -/
def n13x8 (A S : RatV3) : RatV3 :=
  qSub (qMul A (qAdd A qTwo))
       (qMul (qOfInt 4) (qMul S (qAdd S qOne)))

/-- The Wigner pair split and parentage theorem of IT.7: the universal sum
law `n31x8 + n13x8 = 4 A (A - 1)` and difference law
`n31x8 - 3 n13x8 = 16 S (S + 1) - 12 A`; the four light-nucleus pairs
`(8, 0)`, `(0, 8)`, `(12, 12)` and `(24, 24)`; the Harvey `6q` parentage
partition `1/9 + 4/45 + 4/5 = 1` with its cleared form `5 + 4 + 36 = 45`;
and the twelve-dimensional particle-hole duality
`C(12, 3) = C(12, 9) = 220`, `C(12, 6) = 924`, `C(12, 12) = 1`. -/
def IT7_wigner_pair_split_and_parentage_stmt : Prop :=
  (∀ A S : RatV3,
    qEq (qAdd (n31x8 A S) (n13x8 A S))
        (qMul (qOfInt 4) (qMul A (qSub A qOne)))) ∧
  (∀ A S : RatV3,
    qEq (qSub (n31x8 A S) (qMul (qOfInt 3) (n13x8 A S)))
        (qSub (qMul (qOfInt 16) (qMul S (qAdd S qOne)))
              (qMul (qOfInt 12) A))) ∧
  (qEq (n31x8 qTwo qOne) (qOfInt 8) ∧
   qEq (n13x8 qTwo qOne) qZero ∧
   qEq (n31x8 qTwo qZero) qZero ∧
   qEq (n13x8 qTwo qZero) (qOfInt 8) ∧
   qEq (n31x8 qThree qHalf) (qOfInt 12) ∧
   qEq (n13x8 qThree qHalf) (qOfInt 12) ∧
   qEq (n31x8 qFour qZero) (qOfInt 24) ∧
   qEq (n13x8 qFour qZero) (qOfInt 24) ∧
   qEq (qAdd (qAdd q1_9 q4_45) q4_5) qOne ∧
   5 + 4 + 36 = 45 ∧
   BO1.chooseNat 12 3 = 220 ∧
   BO1.chooseNat 12 9 = 220 ∧
   BO1.chooseNat 12 6 = 924 ∧
   BO1.chooseNat 12 12 = 1)

/-! ## C. the stride pairing, the simplex shares and the lapse binding law -/

/-- The share `3/4`. -/
def q3_4 : RatV3 := ⟨3, 4, by decide⟩

/-- The share `3/5`. -/
def q3_5 : RatV3 := ⟨3, 5, by decide⟩

/-- The `3/28` coefficient of the strong-Kerr share. -/
def q3_28 : RatV3 := ⟨3, 28, by decide⟩

/-- The share `9/11`. -/
def q9_11 : RatV3 := ⟨9, 11, by decide⟩

/-- The share `387/427`. -/
def q387_427 : RatV3 := ⟨387, 427, by decide⟩

/-- The share `33/70`. -/
def q33_70 : RatV3 := ⟨33, 70, by decide⟩

/-- The share `2943/1232`. -/
def q2943_1232 : RatV3 := ⟨2943, 1232, by decide⟩

/-- The share `2322/427`. -/
def q2322_427 : RatV3 := ⟨2322, 427, by decide⟩

/-- The share `9/44`. -/
def q9_44 : RatV3 := ⟨9, 44, by decide⟩

/-- The recursive stride pairing
`g(0) = 1`, `g(1) = 0`, `g(2) = 1`,
`g(n + 3) = (n + 2) g(n + 1) + ((n + 2)(n + 1)/2) g(n)`. -/
def strideG : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => (n + 2) * strideG (n + 1) + ((n + 2) * (n + 1) / 2) * strideG n

/-- The delta-count table `g_delta = (0, 15, 1260, 148995)`. -/
def gDelta : Nat → Nat
  | 1 => 0
  | 2 => 15
  | 3 => 1260
  | 4 => 148995
  | _ => 0

/-- The dimensionless strong-Kerr simplex share
`cStr(eNN, S2, fDel) = (eNN - (3/28) S2) fDel`. -/
def cStr (eNN S2 fDel : RatV3) : RatV3 :=
  qMul (qSub eNN (qMul q3_28 S2)) fDel

/-- The weak-isospin simplex share, in its `A`-cleared form: the share `c`
satisfies `A c = T2 fDel`, so no division is ever formed. -/
def cIso (A T2 fDel c : RatV3) : Prop :=
  qEq (qMul A c) (qMul T2 fDel)

/-- The left side of the AR-Dirac nonlinear lapse binding law:
`(M - Bar)^2 - M^2 (1 - 4 eps)`. -/
def lapseL (M Bar eps : RatV3) : RatV3 :=
  qSub (qMul (qSub M Bar) (qSub M Bar))
       (qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps)))

/-- The right side of the AR-Dirac nonlinear lapse binding law:
`4 eps M^2 - Bar (2 M - Bar)`. -/
def lapseR (M Bar eps : RatV3) : RatV3 :=
  qSub (qMul (qMul (qOfInt 4) eps) (qMul M M))
       (qMul Bar (qSub (qMul (qOfInt 2) M) Bar))

/-- The binding square `bindL = (M - Bar)^2`. -/
def bindL (M Bar eps : RatV3) : RatV3 :=
  qMul (qSub M Bar) (qSub M Bar)

/-- The lapse side `bindR = M^2 (1 - 4 eps)`. -/
def bindR (M Bar eps : RatV3) : RatV3 :=
  qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps))

/-- The core side `coreL = Bar (2 M - Bar)`. -/
def coreL (M Bar eps : RatV3) : RatV3 :=
  qMul Bar (qSub (qMul (qOfInt 2) M) Bar)

/-- The core side `coreR = 4 eps M^2`. -/
def coreR (M Bar eps : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 4) eps) (qMul M M)

/-- The open-floodgates simplex and lapse theorem of IT.7: the stride values
`1, 25, 1540, 164395`; the delta table as the all-baryon excess
`g_delta = strideG(3A) - G_eps(A)` with the three reduced delta-shares
`15 * 5 = 3 * 25`, `1260 * 11 = 9 * 1540`, `148995 * 427 = 387 * 164395`;
the strong-Kerr and weak-isospin simplex shares of the five light nuclei;
the universal lapse identity and the equivalent core condition. -/
def IT7_open_floodgates_simplex_binding_stmt : Prop :=
  (strideG 3 = 1 ∧ strideG 6 = 25 ∧ strideG 9 = 1540 ∧
   strideG 12 = 164395 ∧
   gDelta 1 = strideG 3 - AT4.Geps 1 ∧
   gDelta 2 = strideG 6 - AT4.Geps 2 ∧
   gDelta 3 = strideG 9 - AT4.Geps 3 ∧
   gDelta 4 = strideG 12 - AT4.Geps 4 ∧
   gDelta 2 * 5 = 3 * strideG 6 ∧
   gDelta 3 * 11 = 9 * strideG 9 ∧
   gDelta 4 * 427 = 387 * strideG 12 ∧
   qEq (cStr qOne qTwo q3_5) q33_70 ∧
   qEq (cStr qOne qZero q3_5) q3_5 ∧
   qEq (cStr qThree q3_4 q9_11) q2943_1232 ∧
   qEq (cStr (qOfInt 6) qZero q387_427) q2322_427 ∧
   cIso qTwo qZero q3_5 qZero ∧
   cIso qTwo qTwo q3_5 q3_5 ∧
   cIso qThree q3_4 q9_11 q9_44 ∧
   cIso qFour qZero q387_427 qZero) ∧
  (∀ M Bar eps : RatV3, qEq (lapseL M Bar eps) (lapseR M Bar eps)) ∧
  (∀ M Bar eps : RatV3,
    qEq (bindL M Bar eps) (bindR M Bar eps) ↔
    qEq (coreL M Bar eps) (coreR M Bar eps))

/-!
## E. the block cards

@block D.IT.7.1 | Colour-Magnetic Casimir and the Nuclear Gap Shares | Definition | Math
@type op("mcm3"), op("dmcm3") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q3_2") : bb(Q)[i]
@semantics op("q3_2") := 3/2 ; op("mcm3")(N, S, T) := 4 N^2 - 24 N + 12 T (T + 1) + 4 S (S + 1) ; op("dmcm3")(A, S, T) := op("mcm3")(3 A, S, T) + 24 A
@basis D.BT.1.1
@math The three-cleared SU(6) colour-magnetic Casimir is mcm3(N, S, T) = 4 N^2 - 24 N + 12 T (T + 1) + 4 S (S + 1), where N is the quark number, S the spin share and T the isospin share. The gap against A isolated nucleons is dmcm3(A, S, T) = mcm3(3 A, S, T) + 24 A, because each isolated nucleon carries the Casimir -24. The three-halves share is the isospin share of the spin-three-halves baryon.
@phys The Casimir measures the colour-magnetic energy of a multi-quark bag: the nucleon sits at minus twenty-four, the Delta at plus twenty-four, and the gap dmcm3 is the extra magnetic cost over A isolated nucleons. The dibaryon and dineutron bags differ only by their spin and isospin shares. Standard Math (Wigner 1937, Phys. Rev. 51, 106; Jaffe 1977, Phys. Rev. Lett. 38, 195; Harvey 1981, Nucl. Phys. A 352, 326; ref in docs/STANDARD_MATH_REFS.md): the SU(6)_CS Jaffe color-magnetic Casimir formula is the standard nuclear quark-model readout, evaluated algebraically on the corpus color-spin-isospin shares.
@decl Qubiticks.IT7.q3_2
@decl Qubiticks.IT7.mcm3
@decl Qubiticks.IT7.dmcm3

@block T.IT.7.1 | Colour-Magnetic Landmarks and the Nine-to-Seven Core Ratio | Theorem | Math
@stmt op("mcm3")(3, 1/2, 1/2) = -24 ; op("dmcm3")(1, 1/2, 1/2) = 0 ; op("mcm3")(3, 3/2, 3/2) = 24 ; op("dmcm3")(1, 3/2, 3/2) = 48 ; op("mcm3")(6, 1, 0) = 8 ; op("dmcm3")(2, 1, 0) = 56 ; op("mcm3")(6, 0, 1) = 24 ; op("dmcm3")(2, 0, 1) = 72 ; op("mcm3")(6, 3, 0) = 48 ; op("dmcm3")(2, 3, 0) = 96 ; op("mcm3")(9, 1/2, 1/2) = 120 ; op("dmcm3")(3, 1/2, 1/2) = 192 ; op("mcm3")(12, 0, 0) = 288 ; op("dmcm3")(4, 0, 0) = 384 ; op("C_q") = 16 ; 48 = 3 op("C_q") ; 64 = 4 op("C_q") ; 128 = 8 op("C_q") ; 192 = 3 times 64 ; 384 = 3 times 128 ; 72 times 7 = 56 times 9 ; 56 times 9 = 504 ; op("cumInfo")(4) = 128
@basis D.IT.7.1, D.BT.1.1, T.BT.1.1, D.QB.1.4
@math The seven s-shell colour-singlet landmarks close exactly: the nucleon (1, 1/2, 1/2) gives (mcm3, dmcm3) = (-24, 0), the Delta (1, 3/2, 3/2) gives (24, 48), the deuteron bag (2, 1, 0) gives (8, 56), the dineutron bag (2, 0, 1) gives (24, 72), the dibaryon (2, 3, 0) gives (48, 96), the triton/helion bag (3, 1/2, 1/2) gives (120, 192), and the twelve-quark helium bag (4, 0, 0) gives (288, 384). The hard-core ratio favoring the deuteron over the dineutron reads 72 times 7 = 56 times 9 = 504. The gap shares are 48 = 3 C_q, 64 = 4 C_q, 128 = 8 C_q, 192 = 3 times 64, 384 = 3 times 128, and 128 = cumInfo(4).
@phys The nucleon and Delta sit on opposite sides of the Casimir zero, with the Delta gap sixteen (one capacity unit) above; the deuteron lies below the dineutron by the nine-to-seven core ratio. The three-quark and four-quark gaps are the cumulative information counts of the third and fourth levels.
@proof op("mcm3")(3, 1/2, 1/2) = -24 ; op("dmcm3")(1, 1/2, 1/2) = 0 ; op("mcm3")(3, 3/2, 3/2) = 24 ; op("dmcm3")(1, 3/2, 3/2) = 48 ; op("mcm3")(6, 1, 0) = 8 ; op("dmcm3")(2, 1, 0) = 56 | [D.IT.7.1, D.BT.1.1]
@proof op("mcm3")(6, 0, 1) = 24 ; op("dmcm3")(2, 0, 1) = 72 ; op("mcm3")(6, 3, 0) = 48 ; op("dmcm3")(2, 3, 0) = 96 ; op("mcm3")(9, 1/2, 1/2) = 120 ; op("dmcm3")(3, 1/2, 1/2) = 192 | [D.IT.7.1, D.BT.1.1]
@proof op("mcm3")(12, 0, 0) = 288 ; op("dmcm3")(4, 0, 0) = 384 ; 72 times 7 = 56 times 9 ; 56 times 9 = 504 | [D.IT.7.1, D.BT.1.1]
@proof op("C_q") = 16 ; 48 = 3 op("C_q") ; 64 = 4 op("C_q") ; 128 = 8 op("C_q") ; 192 = 3 times 64 ; 384 = 3 times 128 ; op("cumInfo")(4) = 128 | [D.IT.7.1, T.BT.1.1, D.QB.1.4]
@decl Qubiticks.IT7.IT7_su6_color_magnetic_casimir

@block D.IT.7.2 | Wigner Pair Counts and the Harvey Shares | Definition | Math
@type op("n31x8"), op("n13x8") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q1_9"), op("q4_45"), op("q4_5") : bb(Q)[i]
@semantics op("q1_9") := 1/9 ; op("q4_45") := 4/45 ; op("q4_5") := 4/5 ; op("n31x8")(A, S) := 3 A (A - 2) + 4 S (S + 1) ; op("n13x8")(A, S) := A (A + 2) - 4 S (S + 1)
@basis D.BT.1.1
@math The eight-cleared Wigner SU(4) pair counts are n31x8(A, S) = 3 A (A - 2) + 4 S (S + 1) for the spin-triplet pair and n13x8(A, S) = A (A + 2) - 4 S (S + 1) for the spin-singlet pair, where A is the nucleon number and S the spin share. The Harvey parentage shares are one ninth, four forty-fifths and four fifths.
@phys The two Wigner counts are the numbers of spin-triplet and spin-singlet nucleon pairs in an A-nucleon shell; the eight clears the pair denominators so the counts stay exact. The Harvey shares partition the six-quark parentage. Standard Math (Wigner 1937, Phys. Rev. 51, 106; Jaffe 1977, Phys. Rev. Lett. 38, 195; Harvey 1981, Nucl. Phys. A 352, 326; ref in docs/STANDARD_MATH_REFS.md): the Wigner SU(4) pair counts and the Harvey 6q parentage partition are standard nuclear quark-model formulas evaluated algebraically on corpus shares.
@decl Qubiticks.IT7.q1_9
@decl Qubiticks.IT7.q4_45
@decl Qubiticks.IT7.q4_5
@decl Qubiticks.IT7.n31x8
@decl Qubiticks.IT7.n13x8

@block T.IT.7.2 | Wigner Pair Split, Harvey Parentage and Particle-Hole Duality | Theorem | Math
@stmt forall A, S : bb(Q)[i] ; op("n31x8")(A, S) + op("n13x8")(A, S) = 4 A (A - 1) ; forall A, S : bb(Q)[i] ; op("n31x8")(A, S) - 3 op("n13x8")(A, S) = 16 S (S + 1) - 12 A ; op("n31x8")(2, 1) = 8 ; op("n13x8")(2, 1) = 0 ; op("n31x8")(2, 0) = 0 ; op("n13x8")(2, 0) = 8 ; op("n31x8")(3, 1/2) = 12 ; op("n13x8")(3, 1/2) = 12 ; op("n31x8")(4, 0) = 24 ; op("n13x8")(4, 0) = 24 ; 1/9 + 4/45 + 4/5 = 1 ; 5 + 4 + 36 = 45 ; op("chooseNat")(12, 3) = 220 ; op("chooseNat")(12, 9) = 220 ; op("chooseNat")(12, 6) = 924 ; op("chooseNat")(12, 12) = 1
@basis D.IT.7.2, D.BT.1.1, D.BO.1.1
@math Universally, the two eight-cleared Wigner counts add to four A (A - 1) and their spin-weighted difference n31x8 - 3 n13x8 is sixteen S (S + 1) - 12 A. The concrete pairs read (8, 0) for the deuteron, (0, 8) for the dineutron, (12, 12) for the triton and helion, and (24, 24) for helium. The Harvey parentage partition is 1/9 + 4/45 + 4/5 = 1, cleared by forty-five as 5 + 4 + 36 = 45. The twelve-dimensional particle-hole duality reads C(12, 3) = C(12, 9) = 220, C(12, 6) = 924 and C(12, 12) = 1.
@phys The universal sum law is the total-pair count and the difference law is the spin-weighted pair asymmetry; the four pairs are the s-shell nuclei, and the Harvey shares partition the six-quark parentage. The particle-hole duality pairs three holes with nine particles in the twelve-dimensional s-shell.
@proof forall A, S : bb(Q)[i] ; op("n31x8")(A, S) + op("n13x8")(A, S) = 4 A (A - 1) | [D.IT.7.2, D.BT.1.1]
@proof forall A, S : bb(Q)[i] ; op("n31x8")(A, S) - 3 op("n13x8")(A, S) = 16 S (S + 1) - 12 A | [D.IT.7.2, D.BT.1.1]
@proof op("n31x8")(2, 1) = 8 ; op("n13x8")(2, 1) = 0 ; op("n31x8")(2, 0) = 0 ; op("n13x8")(2, 0) = 8 ; op("n31x8")(3, 1/2) = 12 ; op("n13x8")(3, 1/2) = 12 ; op("n31x8")(4, 0) = 24 ; op("n13x8")(4, 0) = 24 ; 1/9 + 4/45 + 4/5 = 1 ; 5 + 4 + 36 = 45 | [D.IT.7.2, D.BT.1.1]
@proof op("chooseNat")(12, 3) = 220 ; op("chooseNat")(12, 9) = 220 ; op("chooseNat")(12, 6) = 924 ; op("chooseNat")(12, 12) = 1 | [D.BO.1.1, D.BT.1.1]
@decl Qubiticks.IT7.IT7_wigner_pair_split_and_parentage

@block D.IT.7.3 | Stride Pairing, Simplex Shares and the Lapse Sides | Definition | Math
@type op("strideG"), op("gDelta") : NN -> NN ; op("cStr") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("cIso") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("lapseL"), op("lapseR"), op("bindL"), op("bindR"), op("coreL"), op("coreR") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q3_4"), op("q3_5"), op("q3_28"), op("q9_11"), op("q387_427"), op("q33_70"), op("q2943_1232"), op("q2322_427"), op("q9_44") : bb(Q)[i]
@semantics op("q3_4") := 3/4 ; op("q3_5") := 3/5 ; op("q3_28") := 3/28 ; op("q9_11") := 9/11 ; op("q387_427") := 387/427 ; op("q33_70") := 33/70 ; op("q2943_1232") := 2943/1232 ; op("q2322_427") := 2322/427 ; op("q9_44") := 9/44 ; op("strideG")(0) := 1 ; op("strideG")(1) := 0 ; op("strideG")(2) := 1 ; op("strideG")(n + 3) := (n + 2) op("strideG")(n + 1) + ((n + 2) times (n + 1) / 2) op("strideG")(n) ; op("gDelta")(1) := 0 ; op("gDelta")(2) := 15 ; op("gDelta")(3) := 1260 ; op("gDelta")(4) := 148995 ; op("cStr")(e, s, f) := (e - (3/28) s) f ; op("cIso")(A, t, f, c) <=> (A c = t f) ; op("lapseL")(M, B, eps) := (M - B)^2 - M^2 (1 - 4 eps) ; op("lapseR")(M, B, eps) := 4 eps M^2 - B (2 M - B) ; op("bindL")(M, B, eps) := (M - B)^2 ; op("bindR")(M, B, eps) := M^2 (1 - 4 eps) ; op("coreL")(M, B, eps) := B (2 M - B) ; op("coreR")(M, B, eps) := 4 eps M^2
@basis D.BT.1.1
@math The stride pairing is the recursion g(0) = 1, g(1) = 0, g(2) = 1, g(n + 3) = (n + 2) g(n + 1) + ((n + 2)(n + 1)/2) g(n), and the delta table is (0, 15, 1260, 148995). The strong-Kerr share is cStr(eNN, S2, fDel) = (eNN - (3/28) S2) fDel; the weak-isospin share is stated in its A-cleared form, cIso(A, T2, fDel, c) meaning A c = T2 fDel. The lapse sides are (M - Bar)^2 - M^2 (1 - 4 eps) and 4 eps M^2 - Bar (2 M - Bar), with the two binding sides (M - Bar)^2 and M^2 (1 - 4 eps) against the two core sides Bar (2 M - Bar) and 4 eps M^2.
@phys The stride pairing counts the pairings of baryon ladders by stride; the delta table is the excess of the stride count over the all-baryon shell count. The strong-Kerr and weak-isospin shares measure the two K_A simplex coefficients of the light nuclei, and the lapse sides are the squared binding and the core term of the AR-Dirac dispersion.
@decl Qubiticks.IT7.q3_4
@decl Qubiticks.IT7.q3_5
@decl Qubiticks.IT7.q3_28
@decl Qubiticks.IT7.q9_11
@decl Qubiticks.IT7.q387_427
@decl Qubiticks.IT7.q33_70
@decl Qubiticks.IT7.q2943_1232
@decl Qubiticks.IT7.q2322_427
@decl Qubiticks.IT7.q9_44
@decl Qubiticks.IT7.strideG
@decl Qubiticks.IT7.gDelta
@decl Qubiticks.IT7.cStr
@decl Qubiticks.IT7.cIso
@decl Qubiticks.IT7.lapseL
@decl Qubiticks.IT7.lapseR
@decl Qubiticks.IT7.bindL
@decl Qubiticks.IT7.bindR
@decl Qubiticks.IT7.coreL
@decl Qubiticks.IT7.coreR

@block T.IT.7.3 | Open Floodgates, Simplex Shares and the Lapse Binding Law | Theorem | Math
@stmt op("strideG")(3) = 1 ; op("strideG")(6) = 25 ; op("strideG")(9) = 1540 ; op("strideG")(12) = 164395 ; op("gDelta")(1) = op("strideG")(3) - op("Geps")(1) ; op("gDelta")(2) = op("strideG")(6) - op("Geps")(2) ; op("gDelta")(3) = op("strideG")(9) - op("Geps")(3) ; op("gDelta")(4) = op("strideG")(12) - op("Geps")(4) ; op("gDelta")(2) times 5 = 3 op("strideG")(6) ; op("gDelta")(3) times 11 = 9 op("strideG")(9) ; op("gDelta")(4) times 427 = 387 op("strideG")(12) ; op("cStr")(1, 2, 3/5) = 33/70 ; op("cStr")(1, 0, 3/5) = 3/5 ; op("cStr")(3, 3/4, 9/11) = 2943/1232 ; op("cStr")(6, 0, 387/427) = 2322/427 ; op("cIso")(2, 0, 3/5, 0) ; op("cIso")(2, 2, 3/5, 3/5) ; op("cIso")(3, 3/4, 9/11, 9/44) ; op("cIso")(4, 0, 387/427, 0) ; forall M, B, eps : bb(Q)[i] ; op("lapseL")(M, B, eps) = op("lapseR")(M, B, eps) ; forall M, B, eps : bb(Q)[i] ; (op("bindL")(M, B, eps) = op("bindR")(M, B, eps) <=> op("coreL")(M, B, eps) = op("coreR")(M, B, eps))
@basis D.IT.7.3, D.AT.4.1, D.BT.1.1
@math The stride pairing closes at 1, 25, 1540 and 164395. The delta table is the all-baryon excess: g_delta(1) = 0, g_delta(2) = 15, g_delta(3) = 1260 and g_delta(4) = 148995 equal strideG(3A) - G_eps(A), with the reduced delta-shares 15 times 5 = 3 times 25 (three fifths), 1260 times 11 = 9 times 1540 (nine elevenths) and 148995 times 427 = 387 times 164395 (three hundred eighty-seven four hundred twenty-sevenths). The strong-Kerr shares read 33/70 for the deuteron, 3/5 for the dineutron, 2943/1232 for triton and helion, and 2322/427 for helium. The A-cleared weak-isospin shares read zero for the deuteron with A = 2 and T2 = 0, three fifths for the dineutron with A = 2 and T2 = 2, nine forty-fourths for triton and helion with A = 3 and T2 = 3/4, and zero for helium with A = 4 and T2 = 0. Universally, the lapse identity (M - Bar)^2 - M^2 (1 - 4 eps) = 4 eps M^2 - Bar (2 M - Bar) holds, and the binding equality (M - Bar)^2 = M^2 (1 - 4 eps) is equivalent to the core condition Bar (2 M - Bar) = 4 eps M^2.
@phys The open floodgates are the stride-pairing excesses over the all-baryon shell counts, with the reduced delta-shares of three fifths, nine elevenths and three hundred eighty-seven four hundred twenty-sevenths. The strong-Kerr share and the weak-isospin share are the two K_A simplex coefficients of the light nuclei. The nonlinear lapse binding law squares the AR-Dirac dispersion, so binding is exactly the core condition.
@proof op("strideG")(3) = 1 ; op("strideG")(6) = 25 ; op("strideG")(9) = 1540 ; op("strideG")(12) = 164395 ; op("gDelta")(1) = op("strideG")(3) - op("Geps")(1) ; op("gDelta")(2) = op("strideG")(6) - op("Geps")(2) ; op("gDelta")(3) = op("strideG")(9) - op("Geps")(3) ; op("gDelta")(4) = op("strideG")(12) - op("Geps")(4) | [D.IT.7.3, D.AT.4.1]
@proof op("gDelta")(2) times 5 = 3 op("strideG")(6) ; op("gDelta")(3) times 11 = 9 op("strideG")(9) ; op("gDelta")(4) times 427 = 387 op("strideG")(12) | [D.IT.7.3, D.AT.4.1]
@proof op("cStr")(1, 2, 3/5) = 33/70 ; op("cStr")(1, 0, 3/5) = 3/5 ; op("cStr")(3, 3/4, 9/11) = 2943/1232 ; op("cStr")(6, 0, 387/427) = 2322/427 ; op("cIso")(2, 0, 3/5, 0) ; op("cIso")(2, 2, 3/5, 3/5) ; op("cIso")(3, 3/4, 9/11, 9/44) ; op("cIso")(4, 0, 387/427, 0) | [D.IT.7.3, D.BT.1.1]
@proof forall M, B, eps : bb(Q)[i] ; op("lapseL")(M, B, eps) = op("lapseR")(M, B, eps) ; forall M, B, eps : bb(Q)[i] ; (op("bindL")(M, B, eps) = op("bindR")(M, B, eps) <=> op("coreL")(M, B, eps) = op("coreR")(M, B, eps)) | [D.IT.7.3, D.BT.1.1]
@decl Qubiticks.IT7.IT7_open_floodgates_simplex_binding

-/

end IT7

end Qubiticks
