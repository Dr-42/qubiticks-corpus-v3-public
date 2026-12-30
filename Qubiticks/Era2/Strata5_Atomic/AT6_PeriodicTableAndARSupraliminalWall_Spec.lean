import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec

/-!
Era 2 - Strata 5 (Atomic) - AT.6 - Periodic table, Slater table and the
AR supraliminal wall:
SPEC (definitions and statements).

Everything is exact rational and natural arithmetic.  The ten hydrogenic
Slater shares on the corpus n = 1, 2 orbitals are the standard analytic
three-dimensional radial integrals, specialised to exact rational shares.
The Hund ladder is the exact angular-momentum exchange coefficient on 2p^k.
The Madelung ladder and the capacity wall use only natural numbers.  The
AR-Dirac certificate uses the closed rational inverse-alpha bracket carried
by QB.14.  Zero floats, zero division, zero square roots.

  AT6_slater_table_aufbau_and_hund_kink_stmt
        the ten exact n = 1, 2 Slater shares, the 2s < 2p penetration
        comparison, and the exact zero-gain N -> O exchange kink.
  AT6_madelung_ladder_and_capacity_wall_stmt
        the universal subshell capacity wall, the Madelung period ladder
        through Z = 118, and the 5g shell ending at Z = 138.
  AT6_ar_dirac_circular_law_and_supraliminal_wall_stmt
        the all-orders AR-Dirac circular binding polynomial bridge and the
        electronic 1s landmarks plus the strict Z = 137 / Z = 138 flip.

Every def ... _stmt : Prop below is proved by the theorem of the same name
without the _stmt suffix in AT6_PeriodicTableAndARSupraliminalWall_Proofs.lean.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false

namespace Qubiticks

namespace AT6

open Qubiticks

/-! ## A. exact n = 1, 2 Slater shares and the Hund ladder -/

/-- The 1s-1s Coulomb share F^0(1s,1s). -/
def f0_11 : RatV3 := ⟨5, 8, by decide⟩

/-- The 1s-2s Coulomb share F^0(1s,2s). -/
def f0_12s : RatV3 := ⟨17, 81, by decide⟩

/-- The 1s-2s exchange share G^0(1s,2s). -/
def g0_12s : RatV3 := ⟨16, 729, by decide⟩

/-- The 1s-2p Coulomb share F^0(1s,2p). -/
def f0_12p : RatV3 := ⟨59, 243, by decide⟩

/-- The 1s-2p exchange share G^1(1s,2p). -/
def g1_12p : RatV3 := ⟨112, 2187, by decide⟩

/-- The 2s-2s Coulomb share F^0(2s,2s). -/
def f0_2s2s : RatV3 := ⟨77, 512, by decide⟩

/-- The 2s-2p Coulomb share F^0(2s,2p). -/
def f0_2s2p : RatV3 := ⟨83, 512, by decide⟩

/-- The 2s-2p exchange share G^1(2s,2p). -/
def g1_2s2p : RatV3 := ⟨45, 512, by decide⟩

/-- The 2p-2p Coulomb share F^0(2p,2p). -/
def f0_2p2p : RatV3 := ⟨93, 512, by decide⟩

/-- The 2p-2p exchange share F^2(2p,2p). -/
def f2_2p2p : RatV3 := ⟨45, 512, by decide⟩

/-- The Hund exchange coefficient at 2p^1. -/
def c2H1 : RatV3 := ⟨0, 1, by decide⟩

/-- The Hund exchange coefficient at 2p^2. -/
def c2H2 : RatV3 := ⟨-1, 5, by decide⟩

/-- The Hund exchange coefficient at 2p^3. -/
def c2H3 : RatV3 := ⟨-3, 5, by decide⟩

/-- The Hund exchange coefficient at 2p^4. -/
def c2H4 : RatV3 := ⟨-3, 5, by decide⟩

/-- The Hund exchange coefficient at 2p^5. -/
def c2H5 : RatV3 := ⟨-4, 5, by decide⟩

/-- The Hund exchange coefficient at 2p^6. -/
def c2H6 : RatV3 := ⟨-6, 5, by decide⟩

/-- The n = 1, 2 Slater table, the 2s < 2p Aufbau penetration comparison,
the same-shell ordering, and the exact Hund 2p^k ladder with its zero-gain
N -> O kink. -/
def AT6_slater_table_aufbau_and_hund_kink_stmt : Prop :=
  (81 = 3 ^ 4 ∧ 243 = 3 ^ 5 ∧ 729 = 3 ^ 6 ∧ 2187 = 3 ^ 7 ∧
    512 = 2 * C_q ^ 2) ∧
  qEq g1_2s2p f2_2p2p ∧
  qLt f0_12s f0_12p ∧
  qEq (qSub (qMul qTwo f0_12s) g0_12s) ⟨290, 729, by decide⟩ ∧
  qEq (qSub (qMul qTwo f0_12p)
        (qMul ⟨1, 3, by decide⟩ g1_12p)) ⟨3074, 6561, by decide⟩ ∧
  qLt ⟨290, 729, by decide⟩ ⟨3074, 6561, by decide⟩ ∧
  qEq (qSub ⟨3074, 6561, by decide⟩ ⟨290, 729, by decide⟩)
    ⟨464, 6561, by decide⟩ ∧
  qLt f0_2s2s f0_2s2p ∧
  qLt f0_2s2p f0_2p2p ∧
  (qEq (qMul c2H1 f2_2p2p) qZero ∧
   qEq (qMul c2H2 f2_2p2p) (qNeg ⟨9, 512, by decide⟩) ∧
   qEq (qMul c2H3 f2_2p2p) (qNeg ⟨27, 512, by decide⟩) ∧
   qEq (qMul c2H4 f2_2p2p) (qNeg ⟨27, 512, by decide⟩) ∧
   qEq (qMul c2H5 f2_2p2p) (qNeg ⟨36, 512, by decide⟩) ∧
   qEq (qMul c2H6 f2_2p2p) (qNeg ⟨54, 512, by decide⟩)) ∧
  (qEq (qMul (qSub c2H2 c2H1) f2_2p2p) (qNeg ⟨9, 512, by decide⟩) ∧
   qEq (qMul (qSub c2H3 c2H2) f2_2p2p) (qNeg ⟨18, 512, by decide⟩) ∧
   qEq (qMul (qSub c2H4 c2H3) f2_2p2p) qZero ∧
   qEq (qMul (qSub c2H5 c2H4) f2_2p2p) (qNeg ⟨9, 512, by decide⟩) ∧
   qEq (qMul (qSub c2H6 c2H5) f2_2p2p) (qNeg ⟨18, 512, by decide⟩))

/-! ## B. Madelung periods and the subshell capacity wall -/

/-- The subshell capacity 2 (2 l + 1). -/
def subCap (l : Nat) : Nat := 2 * (2 * l + 1)

/-- The Madelung period length 2 ((P + 2) / 2)^2. -/
def periodLen (P : Nat) : Nat := 2 * ((P + 2) / 2) ^ 2

/-- The cumulative noble closure through period P. -/
def periodPrefix : Nat → Nat
  | 0 => 0
  | P + 1 => periodPrefix P + periodLen (P + 1)

/-- The A.2 subshell capacity wall s, p, d, f only, the Madelung period
ladder through Z = 118, and the 5g shell ending at Z = 138. -/
def AT6_madelung_ladder_and_capacity_wall_stmt : Prop :=
  (∀ l : Nat, subCap l ≤ C_q ↔ l ≤ 3) ∧
  (subCap 0 + subCap 1 + subCap 2 + subCap 3 = 32) ∧
  (periodLen 1 = 2 ∧ periodLen 2 = 8 ∧ periodLen 3 = 8 ∧
   periodLen 4 = 18 ∧ periodLen 5 = 18 ∧ periodLen 6 = 32 ∧
   periodLen 7 = 32 ∧ periodLen 8 = 50) ∧
  (periodPrefix 1 = 2 ∧ periodPrefix 2 = 10 ∧ periodPrefix 3 = 18 ∧
   periodPrefix 4 = 36 ∧ periodPrefix 5 = 54 ∧ periodPrefix 6 = 86 ∧
   periodPrefix 7 = 118) ∧
  (periodPrefix 7 + 2 = 120 ∧ 120 + 18 = 138) ∧
  (subCap 4 = 18 ∧ 120 + subCap 4 = 138)

/-! ## C. the all-orders AR-Dirac circular law and the supraliminal wall -/

/-- The cleared left side of the AR-Dirac circular bridge. -/
def arDiracLHS (m B Za n eps : RatV3) : RatV3 :=
  qSub
    (qMul (qMul n n)
      (qSub (qMul (qSub m B) (qSub m B))
            (qMul (qMul m m) (qSub qOne (qMul (qOfInt 4) eps)))))
    (qSub
      (qMul (qMul n n) (qMul (qSub m B) (qSub m B)))
      (qMul (qMul m m) (qSub (qMul n n) (qMul Za Za))))

/-- The cleared right side of the AR-Dirac circular bridge. -/
def arDiracRHS (m B Za n eps : RatV3) : RatV3 :=
  qMul (qMul m m)
    (qSub (qMul (qMul (qOfInt 4) (qMul n n)) eps) (qMul Za Za))

/-- The all-orders AR-Dirac circular binding identity, the electronic 1s
Buchdahl-Koide landmarks, and the strict Z = 137 / Z = 138 horizon flip. -/
def AT6_ar_dirac_circular_law_and_supraliminal_wall_stmt : Prop :=
  (∀ m B Za n eps : RatV3,
    qEq (arDiracLHS m B Za n eps) (arDiracRHS m B Za n eps)) ∧
  (qLt (qMul qTwo (qMul (qOfInt 96) (qOfInt 96)))
      (qMul QB14.ar1 QB14.ar1) ∧
   qLt (qMul QB14.ar2 QB14.ar2)
      (qMul qTwo (qMul (qOfInt 97) (qOfInt 97))) ∧
   qLt (qMul (qOfInt 3) (qMul (qOfInt 111) (qOfInt 111)))
      (qMul qTwo (qMul QB14.ar1 QB14.ar1)) ∧
   qLt (qMul qTwo (qMul QB14.ar2 QB14.ar2))
      (qMul (qOfInt 3) (qMul (qOfInt 112) (qOfInt 112))) ∧
   qLt (qMul (qOfInt 9) (qMul (qOfInt 129) (qOfInt 129)))
      (qMul (qOfInt 8) (qMul QB14.ar1 QB14.ar1)) ∧
   qLt (qMul (qOfInt 8) (qMul QB14.ar2 QB14.ar2))
      (qMul (qOfInt 9) (qMul (qOfInt 130) (qOfInt 130)))) ∧
  (qLt (qOfInt 137) QB14.ar1 ∧
   qLt QB14.ar2 (qOfInt 138) ∧
   qLt (qMul (qOfInt 137) (qOfInt 137))
      (qMul QB14.ar1 QB14.ar1) ∧
   qLt (qMul QB14.ar2 QB14.ar2)
      (qMul (qOfInt 138) (qOfInt 138)))

/-!
## D. the block cards

@block D.AT.6.1 | Exact Slater Table, Aufbau Penetration and Hund Kink | Definition | Math
@type op("f0_11"), op("f0_12s"), op("g0_12s"), op("f0_12p"), op("g1_12p"), op("f0_2s2s"), op("f0_2s2p"), op("g1_2s2p"), op("f0_2p2p"), op("f2_2p2p"), op("c2H1"), op("c2H2"), op("c2H3"), op("c2H4"), op("c2H5"), op("c2H6") : bb(Q)
@semantics op("f0_11") := 5/8 ; op("f0_12s") := 17/81 ; op("g0_12s") := 16/729 ; op("f0_12p") := 59/243 ; op("g1_12p") := 112/2187 ; op("f0_2s2s") := 77/512 ; op("f0_2s2p") := 83/512 ; op("g1_2s2p") := 45/512 ; op("f0_2p2p") := 93/512 ; op("f2_2p2p") := 45/512 ; op("c2H1") := 0 ; op("c2H2") := -1/5 ; op("c2H3") := -3/5 ; op("c2H4") := -3/5 ; op("c2H5") := -4/5 ; op("c2H6") := -6/5
@basis D.BT.1.1, T.BT.1.1
@math The ten hydrogenic Slater shares are F0(1 s,1 s) = 5/8, F0(1 s,2 s) = 17/81, G0(1 s,2 s) = 16/729, F0(1 s,2 p) = 59/243, G1(1 s,2 p) = 112/2187, F0(2 s,2 s) = 77/512, F0(2 s,2 p) = 83/512, G1(2 s,2 p) = 45/512, F0(2 p,2 p) = 93/512 and F2(2 p,2 p) = 45/512. The six Hund exchange coefficients on 2 p^k are 0, -1/5, -3/5, -3/5, -4/5 and -6/5. The inter-shell denominators are powers of three and the same-shell denominators are 512 = 2 C_q^2.
@phys Standard Math (Slater 1929, Phys. Rev. 34, 1293; ref in docs/STANDARD_MATH_REFS.md): these are the standard exact three-dimensional hydrogenic radial Coulomb and exchange integrals on the corpus n = 1, 2 orbitals, evaluated as rational shares. This is the honest readout fence: the ten numbers are analytic radial integrals, not fitted data, and no decimal or transcendental input enters.
@decl Qubiticks.AT6.f0_11
@decl Qubiticks.AT6.f0_12s
@decl Qubiticks.AT6.g0_12s
@decl Qubiticks.AT6.f0_12p
@decl Qubiticks.AT6.g1_12p
@decl Qubiticks.AT6.f0_2s2s
@decl Qubiticks.AT6.f0_2s2p
@decl Qubiticks.AT6.g1_2s2p
@decl Qubiticks.AT6.f0_2p2p
@decl Qubiticks.AT6.f2_2p2p
@decl Qubiticks.AT6.c2H1
@decl Qubiticks.AT6.c2H2
@decl Qubiticks.AT6.c2H3
@decl Qubiticks.AT6.c2H4
@decl Qubiticks.AT6.c2H5
@decl Qubiticks.AT6.c2H6

@block T.AT.6.1 | Slater Table, Aufbau Penetration and Hund Kink | Theorem | Math
@stmt 81 = 3^4 and 243 = 3^5 and 729 = 3^6 and 2187 = 3^7 and 512 = 2 C_q^2 ; op("g1_2s2p") = op("f2_2p2p") ; op("f0_12s") < op("f0_12p") ; 2 op("f0_12s") - op("g0_12s") = 290/729 ; 2 op("f0_12p") - (1/3) op("g1_12p") = 3074/6561 ; 290/729 < 3074/6561 ; 3074/6561 - 290/729 = 464/6561 ; op("f0_2s2s") < op("f0_2s2p") ; op("f0_2s2p") < op("f0_2p2p") ; op("c2H1") op("f2_2p2p") = 0 ; op("c2H2") op("f2_2p2p") = -9/512 ; op("c2H3") op("f2_2p2p") = -27/512 ; op("c2H4") op("f2_2p2p") = -27/512 ; op("c2H5") op("f2_2p2p") = -36/512 ; op("c2H6") op("f2_2p2p") = -54/512 ; (op("c2H2") - op("c2H1")) op("f2_2p2p") = -9/512 ; (op("c2H3") - op("c2H2")) op("f2_2p2p") = -18/512 ; (op("c2H4") - op("c2H3")) op("f2_2p2p") = 0 ; (op("c2H5") - op("c2H4")) op("f2_2p2p") = -9/512 ; (op("c2H6") - op("c2H5")) op("f2_2p2p") = -18/512
@basis D.AT.6.1, D.BT.1.1, T.BT.1.1
@math The inter-shell denominators are 81 = 3^4, 243 = 3^5, 729 = 3^6 and 2187 = 3^7, and the same-shell denominator is 512 = 2 C_q^2. The 2 s and 2 p penetration comparison is 290/729 < 3074/6561, with strict gap 464/6561. The same-shell shares obey 77/512 < 83/512 < 93/512. Every Hund exchange share sits on the 512 deck: 0, -9/512, -27/512, -27/512, -36/512 and -54/512, with step gains -9/512, -18/512, 0, -9/512 and -18/512. The zero step is the N to O kink, where the fourth 2 p electron adds no exchange gain.
@phys The 2 s orbital penetrates the 1 s core more than 2 p, so the full 1 s^2-2 s repulsion is strictly smaller than the full 1 s^2-2 p repulsion. The half-filled 2 p^3 shell maximizes Hund exchange; adding the fourth 2 p electron carries zero exchange gain, which is the exact N to O ionization kink. As in the definition card, Standard Math (Slater 1929, Phys. Rev. 34, 1293; ref in docs/STANDARD_MATH_REFS.md): the Slater shares are the standard analytic three-dimensional hydrogenic radial integrals specialised to exact rational corpus shares, with no fitted or decimal input.
@proof 81 = 3^4 and 243 = 3^5 and 729 = 3^6 and 2187 = 3^7 and 512 = 2 C_q^2 | [D.AT.6.1, T.BT.1.1, D.BT.1.1]
@proof op("g1_2s2p") = op("f2_2p2p") ; op("f0_12s") < op("f0_12p") ; 2 op("f0_12s") - op("g0_12s") = 290/729 ; 2 op("f0_12p") - (1/3) op("g1_12p") = 3074/6561 ; 290/729 < 3074/6561 ; 3074/6561 - 290/729 = 464/6561 | [D.AT.6.1, D.BT.1.1]
@proof op("f0_2s2s") < op("f0_2s2p") ; op("f0_2s2p") < op("f0_2p2p") ; op("c2H1") op("f2_2p2p") = 0 ; op("c2H2") op("f2_2p2p") = -9/512 ; op("c2H3") op("f2_2p2p") = -27/512 ; op("c2H4") op("f2_2p2p") = -27/512 ; op("c2H5") op("f2_2p2p") = -36/512 ; op("c2H6") op("f2_2p2p") = -54/512 | [D.AT.6.1, D.BT.1.1]
@proof (op("c2H2") - op("c2H1")) op("f2_2p2p") = -9/512 ; (op("c2H3") - op("c2H2")) op("f2_2p2p") = -18/512 ; (op("c2H4") - op("c2H3")) op("f2_2p2p") = 0 ; (op("c2H5") - op("c2H4")) op("f2_2p2p") = -9/512 ; (op("c2H6") - op("c2H5")) op("f2_2p2p") = -18/512 | [D.AT.6.1, D.BT.1.1]
@decl Qubiticks.AT6.AT6_slater_table_aufbau_and_hund_kink

@block D.AT.6.2 | Madelung Periods and the Subshell Capacity Wall | Definition | Math
@type op("subCap") : NN -> NN ; op("periodLen") : NN -> NN ; op("periodPrefix") : NN -> NN
@semantics op("subCap")(l) := 2 (2 l + 1) ; op("periodLen")(P) := 2 ((P + 2)/2)^2 ; op("periodPrefix")(0) := 0 ; op("periodPrefix")(P + 1) := op("periodPrefix")(P) + op("periodLen")(P + 1)
@basis D.BT.1.1, T.BT.1.1
@math The subshell capacity is 2 (2 l + 1) and the Madelung period length is 2 ((P + 2)/2)^2. The cumulative noble closure through period P is the prefix sum periodPrefix P. These are the three natural-number carriers of the Madelung ladder and the capacity wall.
@phys The single capacity C_q = 16 admits precisely the angular momenta l = 0, 1, 2, 3, so the periodic table stops at s, p, d and f for the corpus capacity; the pentad 5 g with sink capacity 18 is the first forbidden subshell, tying 18 to subCap 4. Standard Math (Slater 1929, Phys. Rev. 34, 1293; ref in docs/STANDARD_MATH_REFS.md): the Madelung (n + l) period-length formula is a standard atomic shell-filling model evaluated alongside the A.2 capacity cap 2(2l+1) <= 16. The AT.7 module (T.AT.7.3) now proves the combinatorial Madelung diagonal capacity diagCap K = 2 ((K + 1)/2)^2 with the exact K = 19 (4s < 3d via core penetration) crossing.
@decl Qubiticks.AT6.subCap
@decl Qubiticks.AT6.periodLen
@decl Qubiticks.AT6.periodPrefix

@block T.AT.6.2 | Madelung Ladder and the Capacity Wall | Theorem | Math
@stmt forall l : NN ; op("subCap")(l) <= op("C_q") <=> l <= 3 ; op("subCap")(0) + op("subCap")(1) + op("subCap")(2) + op("subCap")(3) = 32 ; op("periodLen")(1) = 2 and op("periodLen")(2) = 8 and op("periodLen")(3) = 8 and op("periodLen")(4) = 18 and op("periodLen")(5) = 18 and op("periodLen")(6) = 32 and op("periodLen")(7) = 32 and op("periodLen")(8) = 50 ; op("periodPrefix")(1) = 2 and op("periodPrefix")(2) = 10 and op("periodPrefix")(3) = 18 and op("periodPrefix")(4) = 36 and op("periodPrefix")(5) = 54 and op("periodPrefix")(6) = 86 and op("periodPrefix")(7) = 118 ; op("periodPrefix")(7) + 2 = 120 and 120 + 18 = 138 ; op("subCap")(4) = 18 and 120 + op("subCap")(4) = 138
@basis D.AT.6.2, D.BT.1.1, T.BT.1.1
@math The universal capacity wall is subCap l <= C_q if and only if l <= 3. The allowed subshells s, p, d and f sum to 2 + 6 + 10 + 14 = 32 = 2 C_q. The Madelung period lengths for P = 1 through 8 are 2, 8, 8, 18, 18, 32, 32 and 50, and the cumulative noble closures through P = 1 through 7 are 2, 10, 18, 36, 54, 86 and 118. Period 8 closes 8 s^2 at Z = 120, and the 5 g^18 shell ends at Z = 138, with the 18 tied formally to subCap 4 = 18 and 120 + subCap 4 = 138.
@phys The wall is a consequence of the capacity C_q = 16: 2(2l+1) <= 16 holds precisely for l <= 3. Thus the corpus periodic table has only s, p, d and f subshells, and the first overflow is 5 g. The Madelung ladder closes all four allowed types at Og, Z = 118, after which the first period-eight subshell fills at Z = 120 and the forbidden 5 g block would reach Z = 138.
@proof forall l : NN ; op("subCap")(l) <= op("C_q") <=> l <= 3 | [D.AT.6.2, T.BT.1.1, D.BT.1.1]
@proof op("subCap")(0) + op("subCap")(1) + op("subCap")(2) + op("subCap")(3) = 32 ; op("periodLen")(1) = 2 and op("periodLen")(2) = 8 and op("periodLen")(3) = 8 and op("periodLen")(4) = 18 and op("periodLen")(5) = 18 and op("periodLen")(6) = 32 and op("periodLen")(7) = 32 and op("periodLen")(8) = 50 | [D.AT.6.2, D.BT.1.1]
@proof op("periodPrefix")(1) = 2 and op("periodPrefix")(2) = 10 and op("periodPrefix")(3) = 18 and op("periodPrefix")(4) = 36 and op("periodPrefix")(5) = 54 and op("periodPrefix")(6) = 86 and op("periodPrefix")(7) = 118 ; op("periodPrefix")(7) + 2 = 120 and 120 + 18 = 138 ; op("subCap")(4) = 18 and 120 + op("subCap")(4) = 138 | [D.AT.6.2, D.BT.1.1]
@decl Qubiticks.AT6.AT6_madelung_ladder_and_capacity_wall

@block D.AT.6.3 | AR-Dirac Circular Bridge and Supraliminal Wall | Definition | Math
@type op("arDiracLHS"), op("arDiracRHS") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("arDiracLHS")(m, B, Z_a, n, eps) := n^2 ((m - B)^2 - m^2 (1 - 4 eps)) - (n^2 (m - B)^2 - m^2 (n^2 - Z_a^2)) ; op("arDiracRHS")(m, B, Z_a, n, eps) := m^2 (4 n^2 eps - Z_a^2)
@basis D.BT.1.1, D.QB.14.2, T.QB.5.2
@math The cleared bridge compares n^2 ((m - B)^2 - m^2 (1 - 4 eps)) - (n^2 (m - B)^2 - m^2 (n^2 - Za^2)) with m^2 (4 n^2 eps - Za^2). The left carrier records the lapse and core binding terms, the right carrier the squared coupling defect.
@phys This is the all-orders circular AR-Dirac bridge. At the shell condition 4 n^2 eps = Za^2, which is the squared lapse balance at fixed angular momentum, the bridge turns n^2 (m - B)^2 - m^2 (n^2 - Za^2) = 0 into the circular Dirac-Coulomb binding relation. The inverse-alpha endpoints ar1 and ar2 are the committed QB.14 rational bracket of 1/alpha_AR, and the arithmetic landmarks below are the already-committed QB.5 electronic 1 s shares. Standard Math (Slater 1929, Phys. Rev. 34, 1293; ref in docs/STANDARD_MATH_REFS.md): the relativistic Dirac-Coulomb circular energy formula and the 1s lapse identification are physical identifications evaluated on the QB.14 ar1/ar2 bracket. The AT.7 module (T.AT.7.2) now derives the cleared circular atomic lapse 4 n^2 eps_q = (Z alpha)^2 = (2 n b)^2 from the virial-plus-quantization certificate and the BO.15 floor-axis twist, so the Stratum-5 atomic lapse derivation is closed.
@decl Qubiticks.AT6.arDiracLHS
@decl Qubiticks.AT6.arDiracRHS

@block T.AT.6.3 | AR-Dirac Law, Landmarks and Supraliminal Flip | Theorem | Math
@stmt forall m, B, Z_a, n, eps : bb(Q)[i] ; op("arDiracLHS")(m, B, Z_a, n, eps) = op("arDiracRHS")(m, B, Z_a, n, eps) ; 2 96^2 < op("ar1")^2 and op("ar2")^2 < 2 97^2 ; 3 111^2 < 2 op("ar1")^2 and 2 op("ar2")^2 < 3 112^2 ; 9 129^2 < 8 op("ar1")^2 and 8 op("ar2")^2 < 9 130^2 ; 137 < op("ar1") and op("ar2") < 138 and 137^2 < op("ar1")^2 and op("ar2")^2 < 138^2
@basis D.AT.6.3, D.QB.14.2, T.QB.5.2, D.BT.1.1
@math The all-orders AR-Dirac circular bridge is the polynomial identity arDiracLHS = arDiracRHS over every symbolic choice of m, B, Za, n and eps. With ar1 < 1/alpha_AR < ar2 from QB.14, the eight landmark inequalities are 2 96^2 < ar1^2 and ar2^2 < 2 97^2, 3 111^2 < 2 ar1^2 and 2 ar2^2 < 3 112^2, 9 129^2 < 8 ar1^2 and 8 ar2^2 < 9 130^2, and 137 < ar1, ar2 < 138, 137^2 < ar1^2 and ar2^2 < 138^2. The last pair is the strict flip of the 1 s horizon at Z = 137 against Z = 138.
@phys The identity is the cleared all-orders circular law at fixed angular momentum, with no square root and no division. The four pairs locate the electronic Janus, photon-sphere, Buchdahl and horizon landmarks of the already-committed QB.5 ladder. Because 1/alpha_AR is bracketed between ar1 and ar2, the 1 s squared lapse is strictly positive at Z = 137 and strictly negative at Z = 138, so the 5g subshell's last electron in Period 8 crosses the supraliminal horizon. Standard Math (Slater 1929, Phys. Rev. 34, 1293; ref in docs/STANDARD_MATH_REFS.md): the relativistic Dirac-Coulomb circular energy formula and the 1s lapse identification are physical identifications evaluated on the QB.14 ar1/ar2 bracket. The AT.7 module (T.AT.7.2) now derives the cleared circular atomic lapse 4 n^2 eps_q = (Z alpha)^2 = (2 n b)^2 from the virial-plus-quantization certificate and the BO.15 floor-axis twist, so the Stratum-5 atomic lapse derivation is closed.
@proof forall m, B, Z_a, n, eps : bb(Q)[i] ; op("arDiracLHS")(m, B, Z_a, n, eps) = op("arDiracRHS")(m, B, Z_a, n, eps) | [D.AT.6.3, D.BT.1.1]
@proof 2 96^2 < op("ar1")^2 and op("ar2")^2 < 2 97^2 ; 3 111^2 < 2 op("ar1")^2 and 2 op("ar2")^2 < 3 112^2 ; 9 129^2 < 8 op("ar1")^2 and 8 op("ar2")^2 < 9 130^2 | [D.AT.6.3, D.QB.14.2, T.QB.5.2, D.BT.1.1]
@proof 137 < op("ar1") and op("ar2") < 138 and 137^2 < op("ar1")^2 and op("ar2")^2 < 138^2 | [D.AT.6.3, D.QB.14.2, D.BT.1.1]
@decl Qubiticks.AT6.AT6_ar_dirac_circular_law_and_supraliminal_wall

-/

end AT6

end Qubiticks
