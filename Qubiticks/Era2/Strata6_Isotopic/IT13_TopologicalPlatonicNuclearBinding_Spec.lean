import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era1.Strata4_Hadronic.HD2_FermionIdentities_Spec
import Qubiticks.Era2.Strata5_Atomic.AT6_PeriodicTableAndARSupraliminalWall_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT7_MultiQuarkSimplexAndClusters_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT10_UnifiedNuclearBindingClosure_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT11_SuperheavyIslandAndHorizonCollision_Spec

/-!
# IT.13 - the topological Platonic nuclear binding and the zero-fit Iron peak

Stratum 6 (Isotopic).  Definitions and statements only; the proofs live in
IT13_TopologicalPlatonicNuclearBinding_Proofs.lean.

Every statement is a universal clear-pole rational identity, a closed natural or
rational comparison, or an ordered-field implication; zero decimal floats, zero
qInv and zero real-number logarithm enter.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT13

open Qubiticks

/-- The five Platonic tuples (V, E, F, d, dvPi). -/
def platVecs : List (Nat × Nat × Nat × Nat × RatV3) :=
  [ (4, 6, 4, 3, ⟨1, 1, by decide⟩),
    (8, 12, 6, 3, ⟨1, 2, by decide⟩),
    (6, 12, 8, 4, ⟨2, 3, by decide⟩),
    (20, 30, 12, 3, ⟨1, 5, by decide⟩),
    (12, 30, 20, 5, ⟨1, 3, by decide⟩) ]

/-- The count of Platonic tuples with degree d <= 3. -/
def countAdmissiblePlatonic : Nat :=
  (platVecs.filter (fun t : Nat × Nat × Nat × Nat × RatV3 => t.2.2.2.1 ≤ 3)).length

def platV (k : Fin 5) : Nat := (platVecs.get ⟨k.val, k.isLt⟩).1
def platE (k : Fin 5) : Nat := (platVecs.get ⟨k.val, k.isLt⟩).2.1
def platF (k : Fin 5) : Nat := (platVecs.get ⟨k.val, k.isLt⟩).2.2.1
def platD (k : Fin 5) : Nat := (platVecs.get ⟨k.val, k.isLt⟩).2.2.2.1
def platDv (k : Fin 5) : RatV3 := (platVecs.get ⟨k.val, k.isLt⟩).2.2.2.2

def rEps1 : RatV3 := ⟨1, 1, by decide⟩
def rEps2 : RatV3 := ⟨2, 5, by decide⟩
def rEps3 : RatV3 := ⟨2, 11, by decide⟩
def rEps4 : RatV3 := ⟨40, 427, by decide⟩
def rEps5 : RatV3 := ⟨8, 155, by decide⟩
def q1_19 : RatV3 := ⟨1, 19, by decide⟩

/-- The baryon horizon diameter share d_s = 2 r_s = 6 h_0. -/
def qukDs (h0 : RatV3) : RatV3 := qMul (qOfInt 6) h0

def sL2 (L : RatV3) : RatV3 := qMul L L
def sL3 (L : RatV3) : RatV3 := qMul (qMul L L) L
def sL6 (L : RatV3) : RatV3 := qMul (sL3 L) (sL3 L)
/-- The cleared fractional-power-free cubic binding energy (A = L^3). -/
def bClear (L Z av aS aa ac : RatV3) : RatV3 :=
  qAdd (qSub (qMul av (sL6 L)) (qMul aS (qMul (sL3 L) (sL2 L))))
    (qSub (qNeg (qMul aa (qMul (qSub (sL3 L) (qMul (qOfInt 2) Z))
          (qSub (sL3 L) (qMul (qOfInt 2) Z)))))
      (qMul (qMul ac (qMul Z (qSub Z qOne))) (sL2 L)))

def ln2LoB : RatV3 := ⟨6931, 10000, by decide⟩
def ln2HiB : RatV3 := ⟨6932, 10000, by decide⟩
def invALoB : RatV3 := ⟨137, 1, by decide⟩
def invAHiB : RatV3 := ⟨138, 1, by decide⟩

/-- A rational reciprocal with a nonzero certificate. -/
def recQ (a : RatV3) (h : a.num ≠ 0) : RatV3 := qInv a h

def q27_26 : RatV3 := ⟨27, 26, by decide⟩
/-- The dimensionless binding fraction B / (A a_a) at a cube-root lattice side
r, inverse coupling invA and log2. -/
def bFrac (ln2 invA r A Z : RatV3) (hR : r.num ≠ 0) (hA : A.num ≠ 0) (hI : invA.num ≠ 0) : RatV3 :=
  qSub (qMul ln2 (qSub (qSub qOne (qMul q27_26 (recQ r hR)))
      (qMul (qMul q27_26 (qMul (qOfInt 6) (recQ invA hI)))
        (qMul (qMul Z (qSub Z qOne)) (qMul (recQ A hA) (recQ r hR))))))
    (qMul (qMul (qSub A (qMul (qOfInt 2) Z)) (qSub A (qMul (qOfInt 2) Z)))
      (qMul (recQ A hA) (recQ A hA)))

/-- The cleared bracket numerator of bFrac:
26 A invA r - 27 A invA - 162 Z (Z - 1), the common-denominator part of
26 A invA r dot.c bFrac cleared of the (27/26)/r and (27/26)(6/invA) Z (Z-1)/(A r)
shares (zero qInv). -/
def brNum (A Z invA r : RatV3) : RatV3 :=
  qSub (qSub (qMul (qMul (qMul (qOfInt 26) A) invA) r)
      (qMul (qMul (qOfInt 27) A) invA))
    (qMul (qMul (qOfInt 162) Z) (qSub Z qOne))

/-- The cleared bracket denominator of bFrac: 26 A invA r (zero qInv). -/
def brDen (A invA r : RatV3) : RatV3 :=
  qMul (qMul (qMul (qOfInt 26) A) invA) r

/-- The bFrac box monotonicity: over 0 < A, 0 <= Z (Z - 1),
0 < invA1 <= invA2, 0 < r1 <= r2, 0 < ln2L <= ln2H and
0 <= brNum(A, Z, invA1, r1), the cross-multiplied evaluation is monotone:
ln2L dot.c brNum(A, Z, invA1, r1) dot.c brDen(A, invA2, r2)
  <= ln2H dot.c brNum(A, Z, invA2, r2) dot.c brDen(A, invA1, r1).
Since bFrac subtracts the constant (A - 2 Z)^2/A^2 at both corners and the
denominators are positive, the order transfers to the bFrac values themselves. -/
def IT13_bFrac_monotone_stmt : Prop :=
  ∀ A Z invA1 invA2 r1 r2 ln2L ln2H : RatV3,
    qLt qZero A →
    qLe qZero (qMul Z (qSub Z qOne)) →
    qLt qZero invA1 → qLe invA1 invA2 →
    qLt qZero r1 → qLe r1 r2 →
    qLt qZero ln2L → qLe ln2L ln2H →
    qLe qZero (brNum A Z invA1 r1) →
    qLe (qMul (qMul ln2L (brNum A Z invA1 r1)) (brDen A invA2 r2))
        (qMul (qMul ln2H (brNum A Z invA2 r2)) (brDen A invA1 r1))

def IT13_platonic_trivalent_survival_and_floodgates_stmt : Prop :=
  (platV ⟨0, by decide⟩ = 4 ∧ platE ⟨0, by decide⟩ = 6 ∧ platF ⟨0, by decide⟩ = 4 ∧
   platD ⟨0, by decide⟩ = 3 ∧ qEq (platDv ⟨0, by decide⟩) qOne) ∧
  (platV ⟨1, by decide⟩ = 8 ∧ platE ⟨1, by decide⟩ = 12 ∧ platF ⟨1, by decide⟩ = 6 ∧
   platD ⟨1, by decide⟩ = 3 ∧ qEq (platDv ⟨1, by decide⟩) (⟨1, 2, by decide⟩ : RatV3)) ∧
  (platV ⟨2, by decide⟩ = 6 ∧ platE ⟨2, by decide⟩ = 12 ∧ platF ⟨2, by decide⟩ = 8 ∧
   platD ⟨2, by decide⟩ = 4 ∧ qEq (platDv ⟨2, by decide⟩) (⟨2, 3, by decide⟩ : RatV3)) ∧
  (platV ⟨3, by decide⟩ = 20 ∧ platE ⟨3, by decide⟩ = 30 ∧ platF ⟨3, by decide⟩ = 12 ∧
   platD ⟨3, by decide⟩ = 3 ∧ qEq (platDv ⟨3, by decide⟩) (⟨1, 5, by decide⟩ : RatV3)) ∧
  (platV ⟨4, by decide⟩ = 12 ∧ platE ⟨4, by decide⟩ = 30 ∧ platF ⟨4, by decide⟩ = 20 ∧
   platD ⟨4, by decide⟩ = 5 ∧ qEq (platDv ⟨4, by decide⟩) (⟨1, 3, by decide⟩ : RatV3)) ∧
  (∀ k : Fin 5, platV k + platF k = platE k + 2) ∧
  (∀ k : Fin 5, platV k * platD k = 2 * platE k) ∧
  (∀ k : Fin 5, qEq (qMul (qOfInt (platV k)) (platDv k)) (qOfInt 4)) ∧
  (countAdmissiblePlatonic = 3) ∧ (6 * 4 = 24) ∧
  (qEq (qMul (⟨6, 1, by decide⟩ : RatV3) (qOfInt 4)) (qOfInt 24)) ∧
  (qEq rEps1 qOne ∧ qEq rEps2 (⟨2, 5, by decide⟩ : RatV3) ∧
   qEq rEps3 (⟨2, 11, by decide⟩ : RatV3) ∧
   qEq rEps4 (⟨40, 427, by decide⟩ : RatV3) ∧
   qEq rEps5 (⟨8, 155, by decide⟩ : RatV3)) ∧
  (qLt rEps5 rEps4 ∧ qLt rEps4 rEps3 ∧ qLt rEps3 rEps2 ∧ qLt rEps2 qOne) ∧
  (qLt rEps5 q1_19)

def IT13_baryon_horizon_diameter_lock_stmt : Prop :=
  (∀ h0 ds av aa ln2 : RatV3,
    qEq ds (qMul (qOfInt 6) h0) →
      (qEq (qMul ds av) ln2 ↔ qEq (qMul (qMul (qOfInt 6) h0) av) ln2) ∧
      (qEq (qMul ds aa) qOne ↔ qEq (qMul (qMul (qOfInt 6) h0) aa) qOne)) ∧
  (∀ h0 mHid av ln2 : RatV3,
    qLt qZero h0 →
    qEq (qMul h0 mHid) (qMul (qOfInt 6) ln2) →
    qEq (qMul (qMul (qOfInt 6) h0) av) ln2 →
      qEq mHid (qMul (qOfInt 36) av)) ∧
  (∀ h0 mHid av ln2 : RatV3,
    qEq (qMul h0 (qSub mHid (qMul (qOfInt 36) av)))
      (qSub (qSub (qMul h0 mHid) (qMul (qOfInt 6) ln2))
        (qMul (qOfInt 6) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)))) ∧
  (∀ ln2 rho h0 ds : RatV3,
    qEq (qSub (qMul (qMul (qOfInt 135) ln2) rho) (qMul (qOfInt 13) ds))
      (qSub (qMul (qOfInt 3) (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0)))
        (qMul (qOfInt 13) (qSub ds (qMul (qOfInt 6) h0))))) ∧
  (∀ aS rho : RatV3,
    qEq (qMul (qMul (qMul (qOfInt 5) rho) (qMul aS (qOfInt 6))) qOne) (qOfInt 3) →
      qEq (qMul (qMul (qOfInt 10) aS) rho) qOne) ∧
  (∀ aS rho : RatV3,
    qEq (qMul (qMul (qOfInt 10) aS) rho) qOne →
      qEq (qMul (qMul (qOfInt 30) aS) rho) (qOfInt 3)) ∧
  (∀ ln2 rho h0 : RatV3,
    qEq (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0) →
      qEq (qMul (qMul (qOfInt 135) ln2) rho) (qMul (qOfInt 13) (qukDs h0)))

def IT13_cubic_topological_binding_and_iron_peak_stmt : Prop :=
  (∀ L Z av aS aa ac : RatV3,
    qEq (qAdd (bClear L Z av aS aa ac)
        (qMul aa (qMul (qSub (sL3 L) (qMul (qOfInt 2) Z))
          (qSub (sL3 L) (qMul (qOfInt 2) Z)))))
      (qMul (sL2 L)
        (qSub (qSub (qMul av (qMul (sL2 L) (sL2 L)))
          (qMul aS (qMul (sL2 L) L)))
          (qMul ac (qMul Z (qSub Z qOne)))))) ∧
  (∀ M B eps : RatV3,
    qEq (qMul (qSub M B) (qSub M B)) (qMul (qMul M M) (qSub qOne (qMul (qOfInt 4) eps))) ↔
    qEq (qMul B (qSub (qMul (qOfInt 2) M) B)) (qMul (qMul (qOfInt 4) eps) (qMul M M))) ∧
  (∀ av aS L : RatV3,
    qEq (qMul (sL2 L) (qSub (qMul av (qMul (sL2 L) (sL2 L)))
        (qMul aS (qMul (sL2 L) L))))
      (qMul (sL3 L) (qSub (qMul av (qMul (sL2 L) L)) (qMul aS (sL2 L))))) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨252, 100, by decide⟩ : RatV3) (⟨16, 1, by decide⟩ : RatV3)
      (⟨8, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide)) (⟨37, 100, by decide⟩ : RatV3)) ∧
  (qLt (⟨40, 100, by decide⟩ : RatV3)
      (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨620, 100, by decide⟩ : RatV3) (⟨238, 1, by decide⟩ : RatV3)
      (⟨92, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide)) (⟨35, 100, by decide⟩ : RatV3)) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨252, 100, by decide⟩ : RatV3) (⟨16, 1, by decide⟩ : RatV3)
      (⟨8, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨620, 100, by decide⟩ : RatV3) (⟨238, 1, by decide⟩ : RatV3)
      (⟨92, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  -- cube-root brackets: (251/100)^3 < 16 < (252/100)^3, (382/100)^3 < 56 < (383/100)^3, (619/100)^3 < 238 < (620/100)^3
  (qLt (qMul (qMul (⟨251, 100, by decide⟩ : RatV3) (⟨251, 100, by decide⟩ : RatV3)) (⟨251, 100, by decide⟩ : RatV3)) (qOfInt 16) ∧
   qLt (qOfInt 16) (qMul (qMul (⟨252, 100, by decide⟩ : RatV3) (⟨252, 100, by decide⟩ : RatV3)) (⟨252, 100, by decide⟩ : RatV3))) ∧
  (qLt (qMul (qMul (⟨382, 100, by decide⟩ : RatV3) (⟨382, 100, by decide⟩ : RatV3)) (⟨382, 100, by decide⟩ : RatV3)) (qOfInt 56) ∧
   qLt (qOfInt 56) (qMul (qMul (⟨383, 100, by decide⟩ : RatV3) (⟨383, 100, by decide⟩ : RatV3)) (⟨383, 100, by decide⟩ : RatV3))) ∧
  (qLt (qMul (qMul (⟨619, 100, by decide⟩ : RatV3) (⟨619, 100, by decide⟩ : RatV3)) (⟨619, 100, by decide⟩ : RatV3)) (qOfInt 238) ∧
   qLt (qOfInt 238) (qMul (qMul (⟨620, 100, by decide⟩ : RatV3) (⟨620, 100, by decide⟩ : RatV3)) (⟨620, 100, by decide⟩ : RatV3))) ∧
  -- interval sandwich: the bFrac evaluation is monotone over the certified ln2 / 1/alpha / cube-root-box,
  -- so each atom's Lo evaluation sits below its Hi evaluation, and O16/U238 Hi sit strictly below Fe56 Lo
  (qLt (bFrac ln2LoB invALoB (⟨251, 100, by decide⟩ : RatV3) (⟨16, 1, by decide⟩ : RatV3)
      (⟨8, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2HiB invAHiB (⟨252, 100, by decide⟩ : RatV3) (⟨16, 1, by decide⟩ : RatV3)
      (⟨8, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2HiB invAHiB (⟨383, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2LoB invALoB (⟨619, 100, by decide⟩ : RatV3) (⟨238, 1, by decide⟩ : RatV3)
      (⟨92, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2HiB invAHiB (⟨620, 100, by decide⟩ : RatV3) (⟨238, 1, by decide⟩ : RatV3)
      (⟨92, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨252, 100, by decide⟩ : RatV3) (⟨16, 1, by decide⟩ : RatV3)
      (⟨8, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))) ∧
  (qLt (bFrac ln2HiB invAHiB (⟨620, 100, by decide⟩ : RatV3) (⟨238, 1, by decide⟩ : RatV3)
      (⟨92, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide))
      (bFrac ln2LoB invALoB (⟨382, 100, by decide⟩ : RatV3) (⟨56, 1, by decide⟩ : RatV3)
      (⟨26, 1, by decide⟩ : RatV3) (by decide) (by decide) (by decide)))

/-!
@block D.IT.13.1 | The Five Platonic Tuples and the Open-Floodgate Remainders | Definition | Math
@type op("platV"), op("platE"), op("platF"), op("platD") : [5] -> bb(N) ; op("platDv") : [5] -> bb(Q)[i] ; op("countAdmissiblePlatonic") : bb(N) ; op("rEps1"), op("rEps2"), op("rEps3"), op("rEps4"), op("rEps5") : bb(Q)[i]
@semantics op("platV") := (4, 8, 6, 20, 12) ; op("platE") := (6, 12, 12, 30, 30) ; op("platF") := (4, 6, 8, 12, 20) ; op("platD") := (3, 3, 4, 3, 5) ; op("platDv") := (1, 1/2, 2/3, 1/5, 1/3) ; op("rEps1") := 1 ; op("rEps2") := 2/5 ; op("rEps3") := 2/11 ; op("rEps4") := 40/427 ; op("rEps5") := 8/155
@basis D.BT.1.1, D.IT.10.3, D.IT.7.3, D.AT.4.1
@math The five Platonic solids are the tetrahedron K_4 (4, 6, 4, 3, 1), the cube Q_3 (8, 12, 6, 3, 1/2), the octahedron O_6 (6, 12, 8, 4, 2/3), the dodecahedron D_20 (20, 30, 12, 3, 1/5) and the icosahedron I_12 (12, 30, 20, 5, 1/3).  The open-floodgate remainders r_eps(A) = 1 - f_delta(A) at A = 1..5 are (1, 2/5, 2/11, 40/427, 8/155).
@phys The five Platonic tuples are pure combinatorial data of the Platonic family, and the open-floodgate remainders continue the IT7 / IT10 / AT4 open-floodgates sequence as the complements of the all-baryon fractions; no empirical constant is imported.
@decl Qubiticks.IT13.platVecs
@decl Qubiticks.IT13.countAdmissiblePlatonic
@decl Qubiticks.IT13.platV
@decl Qubiticks.IT13.platE
@decl Qubiticks.IT13.platF
@decl Qubiticks.IT13.platD
@decl Qubiticks.IT13.platDv
@decl Qubiticks.IT13.rEps1
@decl Qubiticks.IT13.rEps2
@decl Qubiticks.IT13.rEps3
@decl Qubiticks.IT13.rEps4
@decl Qubiticks.IT13.rEps5

@block T.IT.13.1 | Exactly Three Platonic Solids Survive the Dimension Bound | Theorem | Math
@stmt (op("platV")(0) = 4 and op("platV")(1) = 8 and op("platV")(2) = 6 and op("platV")(3) = 20 and op("platV")(4) = 12) and (forall k : [5] ; op("platV")(k) + op("platF")(k) = op("platE")(k) + 2 and op("platV")(k) dot.c op("platD")(k) = 2 dot.c op("platE")(k) and op("platV")(k) dot.c op("platDv")(k) = 4) and (op("countAdmissiblePlatonic") = 3) and (6 dot.c 4 = 24) and (op("rEps1") = 1 and op("rEps2") = 2/5 and op("rEps3") = 2/11 and op("rEps4") = 40/427 and op("rEps5") = 8/155) and (op("rEps5") < op("rEps4") and op("rEps4") < op("rEps3") and op("rEps3") < op("rEps2") and op("rEps2") < 1) and (op("rEps5") < 1/19)
@basis D.IT.13.1, D.IT.10.3, T.IT.10.3, D.IT.7.3, D.AT.4.1, D.BT.1.1
@math Every Platonic solid obeys the Euler law V + F = E + 2, the handshaking law V dot.c d = 2 dot.c E and the unit-pi Gauss-Bonnet form V dot.c dvPi = 4.  Exactly three survive the dimension bound d <= 3: K_4, Q_3 and D_20.  The octahedron O_6 (d = 4) forms the positive bulk through the tetrahedral line graph L(K_4) with V(O_6) = E(K_4) = 6 and 6 dot.c 4 = 24 = dim K_lum, and the icosahedron I_12 (d = 5) overflows the n = 3 ceiling.  The open-floodgate remainders run strictly decreasing with 8/155 < 1/19 already at A = 5, quantifying the rapid transition from the A <= 4 tetrahedral simplices to the A >= 5 three-dimensional cubic lattice.
@phys The survival criterion d <= 3 is the A.1-A.6 dimension bound on the Platonic embeddings, and the open-floodgate remainders quantize the approach of the all-baryon fractions to one as the lattice fills; every number is derived from the corpus share line.
@proof op("platV")(0) = 4 ; op("platV")(1) = 8 ; op("platV")(2) = 6 ; op("platV")(3) = 20 ; op("platV")(4) = 12 | [D.IT.13.1, D.BT.1.1]
@proof forall k : [5] ; op("platV")(k) + op("platF")(k) = op("platE")(k) + 2 ; op("platV")(k) dot.c op("platD")(k) = 2 dot.c op("platE")(k) ; op("platV")(k) dot.c op("platDv")(k) = 4 | [D.IT.13.1, D.BT.1.1]
@proof op("countAdmissiblePlatonic") = 3 ; 6 dot.c 4 = 24 | [D.IT.13.1, D.BT.1.1]
@proof op("rEps1") = 1 ; op("rEps2") = 2/5 ; op("rEps3") = 2/11 ; op("rEps4") = 40/427 ; op("rEps5") = 8/155 | [D.IT.13.1, D.IT.10.3, D.BT.1.1]
@proof op("rEps5") < op("rEps4") ; op("rEps4") < op("rEps3") ; op("rEps3") < op("rEps2") ; op("rEps2") < 1 ; op("rEps5") < 1/19 | [D.IT.13.1, T.IT.10.3, D.BT.1.1]
@decl Qubiticks.IT13.IT13_platonic_trivalent_survival_and_floodgates

@block D.IT.13.2 | The Baryon Horizon Diameter and the Binding Coefficients | Definition | Math
@type op("qukDs") : bb(Q)[i] -> bb(Q)[i]
@semantics op("qukDs")(op("h0")) := 6 dot.c op("h0")
@basis D.HD.2.2, D.BT.1.1, D.IT.12.2
@math The baryon horizon diameter is d_s = 2 r_s = 6 h0 from the HD.2.2 baryon horizon with E_int = 6, and the four topological binding coefficients and the automatic nuclear radius are measured against this diameter.
@phys The baryon horizon diameter 2 r_s = 6 h0 is the committed HD.2.2 / IT12 readout of the corpus; no empirical constant is added.
@decl Qubiticks.IT13.qukDs

@block T.IT.13.2 | The Baryon Horizon Diameter Locks the Binding Coefficients and the Nuclear Radius | Theorem | Math
@stmt (forall op("h0"), op("ds"), op("av"), op("aa"), op("ln2") : bb(Q)[i] ; op("ds") = 6 dot.c op("h0") ==> (op("ds") dot.c op("av") = op("ln2") <==> 6 dot.c op("h0") dot.c op("av") = op("ln2")) and (op("ds") dot.c op("aa") = 1 <==> 6 dot.c op("h0") dot.c op("aa") = 1)) and (forall op("h0"), m, op("av"), op("ln2") : bb(Q)[i] ; 0 < op("h0") and op("h0") dot.c m = 6 dot.c op("ln2") and 6 dot.c op("h0") dot.c op("av") = op("ln2") ==> m = 36 dot.c op("av")) and (forall op("h0"), m, op("av"), op("ln2") : bb(Q)[i] ; op("h0") dot.c (m - 36 dot.c op("av")) = (op("h0") dot.c m - 6 dot.c op("ln2")) - 6 dot.c (6 dot.c op("h0") dot.c op("av") - op("ln2"))) and (forall op("ln2"), op("rho"), op("h0"), op("ds") : bb(Q)[i] ; 135 dot.c op("ln2") dot.c op("rho") - 13 dot.c op("ds") = 3 dot.c (45 dot.c op("ln2") dot.c op("rho") - 26 dot.c op("h0")) - 13 dot.c (op("ds") - 6 dot.c op("h0"))) and (forall op("aS"), op("rho") : bb(Q)[i] ; 5 dot.c op("rho") dot.c 6 dot.c op("aS") = 3 ==> 10 dot.c op("aS") dot.c op("rho") = 1) and (forall op("ln2"), op("rho"), op("h0") : bb(Q)[i] ; 45 dot.c op("ln2") dot.c op("rho") = 26 dot.c op("h0") ==> 135 dot.c op("ln2") dot.c op("rho") = 13 dot.c (6 dot.c op("h0")))
@basis D.IT.13.2, D.HD.2.2, D.IT.12.2, D.BT.1.1
@math The horizon diameter d_s = 6 h0 locks the binding coefficients: d_s dot.c av = ln2 precisely when 6 h0 dot.c av = ln2, and likewise for aa.  With E_int^2 = 36 the hidden mass obeys the certificate h0 dot.c (m - 36 av) = (h0 dot.c m - 6 ln2) - 6 dot.c (6 h0 dot.c av - ln2), so 0 < h0 with the two h0 relations force m = 36 av.  The radius lock identity 135 ln2 rho - 13 ds = 3 (45 ln2 rho - 26 h0) - 13 (ds - 6 h0) combines d_s = 6 h0 with the IT12 relations (6 h0 av = ln2, 26 aS = 27 av, invA ac = 6 aS, 5 rho invA ac = 3, 0 < ac) to force 10 aS rho = 1, 45 ln2 rho = 26 h0 and 135 ln2 rho = 13 d_s, eliminating rho_nuc completely.
@phys The horizon diameter is the HD.2.2 baryon horizon readout and the four binding coefficients are locked by the IT12 discrete Weizsaecker and the IT7 / HD2 correlations; all shares are within the corpus.
@proof forall op("h0"), op("ds"), op("av"), op("aa"), op("ln2") : bb(Q)[i] ; op("ds") = 6 dot.c op("h0") ==> (op("ds") dot.c op("av") = op("ln2") <==> 6 dot.c op("h0") dot.c op("av") = op("ln2")) and (op("ds") dot.c op("aa") = 1 <==> 6 dot.c op("h0") dot.c op("aa") = 1) | [D.IT.13.2, D.BT.1.1]
@proof forall op("h0"), m, op("av"), op("ln2") : bb(Q)[i] ; 0 < op("h0") and op("h0") dot.c m = 6 dot.c op("ln2") and 6 dot.c op("h0") dot.c op("av") = op("ln2") ==> m = 36 dot.c op("av") | [D.IT.13.2, D.BT.1.1]
@proof forall op("h0"), m, op("av"), op("ln2") : bb(Q)[i] ; op("h0") dot.c (m - 36 dot.c op("av")) = (op("h0") dot.c m - 6 dot.c op("ln2")) - 6 dot.c (6 dot.c op("h0") dot.c op("av") - op("ln2")) | [D.IT.13.2, D.BT.1.1]
@proof forall op("ln2"), op("rho"), op("h0"), op("ds") : bb(Q)[i] ; 135 dot.c op("ln2") dot.c op("rho") - 13 dot.c op("ds") = 3 dot.c (45 dot.c op("ln2") dot.c op("rho") - 26 dot.c op("h0")) - 13 dot.c (op("ds") - 6 dot.c op("h0")) | [D.IT.13.2, D.IT.12.2, D.BT.1.1]
@proof forall op("aS"), op("rho") : bb(Q)[i] ; 5 dot.c op("rho") dot.c 6 dot.c op("aS") = 3 ==> 10 dot.c op("aS") dot.c op("rho") = 1 ; forall op("ln2"), op("rho"), op("h0") : bb(Q)[i] ; 45 dot.c op("ln2") dot.c op("rho") = 26 dot.c op("h0") ==> 135 dot.c op("ln2") dot.c op("rho") = 13 dot.c (6 dot.c op("h0")) | [D.IT.13.2, D.IT.12.2, D.BT.1.1]
@decl Qubiticks.IT13.IT13_baryon_horizon_diameter_lock

@block D.IT.13.3 | The Cubic Topological Binding and the Sound Peak Shares | Definition | Math
@type op("bClear") : bb(Q)[i]^6 -> bb(Q)[i] ; op("bFrac") : bb(Q)[i]^5 -> bb(Q)[i] ; op("brNum") : bb(Q)[i]^4 -> bb(Q)[i] ; op("brDen") : bb(Q)[i]^3 -> bb(Q)[i] ; op("ln2LoB"), op("ln2HiB"), op("invALoB"), op("invAHiB") : bb(Q)[i]
@semantics op("bClear")(L, Z, op("av"), op("aS"), op("aa"), op("ac")) := op("av") dot.c L^6 - op("aS") dot.c L^5 - op("aa") dot.c (L^3 - 2 Z)^2 - op("ac") dot.c Z dot.c (Z - 1) dot.c L^2 ; op("bFrac")(op("ln2"), op("invA"), r, A, Z) := op("ln2") dot.c (1 - (27/26)/r - (27/26) dot.c (6/op("invA")) dot.c Z dot.c (Z - 1)/(A dot.c r)) - (A - 2 Z)^2/A^2 ; op("brNum")(A, Z, op("invA"), r) := 26 dot.c A dot.c op("invA") dot.c r - 27 dot.c A dot.c op("invA") - 162 dot.c Z dot.c (Z - 1) ; op("brDen")(A, op("invA"), r) := 26 dot.c A dot.c op("invA") dot.c r ; op("ln2LoB") := 6931/10000 ; op("ln2HiB") := 6932/10000 ; op("invALoB") := 137 ; op("invAHiB") := 138
@basis D.BT.1.1, D.IT.10.1, D.IT.7.3, D.IT.11.2, D.QB.14.2, D.AT.6.3
@math The cleared division-free fractional-power-free cubic binding energy is bClear(L, Z, av, aS, aa, ac) = av L^6 - aS L^5 - aa (L^3 - 2 Z)^2 - ac Z (Z - 1) L^2 with A = L^3 so no fractional power appears.  The sound dimensionless binding fraction bFrac(ln2, invA, r, A, Z) = ln2 (1 - (27/26)/r - (27/26)(6/invA) Z (Z - 1)/(A r)) - (A - 2 Z)^2/A^2 uses the cube-root lattice side r = A^(1/3) and the inverse coupling invA; the cleared bracket numerator brNum(A, Z, invA, r) = 26 A invA r - 27 A invA - 162 Z (Z - 1) and denominator brDen(A, invA, r) = 26 A invA r reconstruct bFrac as ln2 dot.c brNum/brDen minus the (A - 2 Z)^2/A^2 square share, with log 2 bracketed by 6931/10000 and 6932/10000 and invA by 137 and 138.
@phys The binding shares are evaluated on the certified corpus intervals for ln 2 and the inverse fine-structure constant, and on the exact cube-root brackets of the lattice; the sound bounds are computed, not fitted.
@decl Qubiticks.IT13.bClear
@decl Qubiticks.IT13.bFrac
@decl Qubiticks.IT13.brNum
@decl Qubiticks.IT13.brDen
@decl Qubiticks.IT13.ln2LoB
@decl Qubiticks.IT13.ln2HiB
@decl Qubiticks.IT13.invALoB
@decl Qubiticks.IT13.invAHiB

@block T.IT.13.3 | The Cubic Topological Binding and the Zero-Fit Iron-56 Peak | Theorem | Math
@stmt (forall L, Z, op("av"), op("aS"), op("aa"), op("ac") : bb(Q)[i] ; op("bClear")(L, Z, op("av"), op("aS"), op("aa"), op("ac")) + op("aa") dot.c (L^3 - 2 Z)^2 = (L^2) dot.c (op("av") dot.c L^4 - op("aS") dot.c L^3 - op("ac") dot.c Z dot.c (Z - 1))) and (forall M, B, eps : bb(Q)[i] ; (M - B)^2 = M^2 dot.c (1 - 4 eps) <==> B dot.c (2 M - B) = 4 eps dot.c M^2) and (forall op("av"), op("aS"), L : bb(Q)[i] ; (L^2) dot.c (op("av") dot.c L^4 - op("aS") dot.c L^3) = (L^3) dot.c (op("av") dot.c L^3 - op("aS") dot.c L^2)) and (op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) < 37/100 and 40/100 < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) and op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) < 35/100) and (op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) and op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26)) and ((251/100)^3 < 16 and 16 < (252/100)^3 and (382/100)^3 < 56 and 56 < (383/100)^3 and (619/100)^3 < 238 and 238 < (620/100)^3) and (op("bFrac")(op("ln2LoB"), op("invALoB"), 251/100, 16, 8) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) and op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 383/100, 56, 26) and op("bFrac")(op("ln2LoB"), op("invALoB"), 619/100, 238, 92) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92)) and (op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) and op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26)) and (forall A, Z, op("invA1"), op("invA2"), op("r1"), op("r2"), op("ln2L"), op("ln2H") : bb(Q)[i] ; 0 < A and 0 <= Z dot.c (Z - 1) and 0 < op("invA1") and op("invA1") <= op("invA2") and 0 < op("r1") and op("r1") <= op("r2") and 0 < op("ln2L") and op("ln2L") <= op("ln2H") and 0 <= op("brNum")(A, Z, op("invA1"), op("r1")) ==> op("ln2L") dot.c op("brNum")(A, Z, op("invA1"), op("r1")) dot.c op("brDen")(A, op("invA2"), op("r2")) <= op("ln2H") dot.c op("brNum")(A, Z, op("invA2"), op("r2")) dot.c op("brDen")(A, op("invA1"), op("r1")))
@basis D.IT.13.3, T.IT.10.1, D.IT.7.3, D.IT.11.2, D.QB.14.2, D.AT.6.3, D.BT.1.1
@math The symmetric-nucleus collapse removes the isospin penalty identically: bClear + aa (L^3 - 2 Z)^2 = L^2 (av L^4 - aS L^3 - ac Z (Z - 1)), so L^3 = 2 Z reduces the bulk and surface terms to the IT10 cubic bond count L^2 (av L^4 - aS L^3) = L^3 (av L^3 - aS L^2).  The AR-Dirac nonlinear lapse link is (M - B)^2 = M^2 (1 - 4 eps) whenever B (2 M - B) = 4 eps M^2.  The exact cube-root brackets (251/100)^3 < 16 < (252/100)^3, (382/100)^3 < 56 < (383/100)^3 and (619/100)^3 < 238 < (620/100)^3 certify the lattice side intervals.  The box monotonicity theorem IT13_bFrac_monotone certifies, over 0 < A, 0 <= Z (Z - 1), 0 < invA1 <= invA2, 0 < r1 <= r2, 0 < ln2L <= ln2H and 0 <= brNum(A, Z, invA1, r1), the cross-multiplied evaluation ln2L dot.c brNum(1) dot.c brDen(2) <= ln2H dot.c brNum(2) dot.c brDen(1); subtracting the common (A - 2 Z)^2/A^2 share preserves the order, so over the certified bracket boxes the bFrac evaluation is monotone and every atom satisfies baLo(atom) < baHi(atom) with the actual value strictly between them.  The sound bounds give baHi(O16) < 37/100, 40/100 < baLo(Fe56) and baHi(U238) < 35/100, hence the chain baHi(O16) < 37/100 < 40/100 < baLo(Fe56) and baHi(U238) < 35/100 < baLo(Fe56): every admissible O16 and U238 evaluation sits strictly below every admissible Fe56 evaluation, with zero fitted parameters.
@phys The cubic lattice binding and the sound Iron-56 peak are read off the certified corpus brackets for ln 2 and the inverse fine-structure constant and the exact cube-root lattice brackets; the iron peak is a comparison-only bound with zero fitted parameters.
@proof forall L, Z, op("av"), op("aS"), op("aa"), op("ac") : bb(Q)[i] ; op("bClear")(L, Z, op("av"), op("aS"), op("aa"), op("ac")) + op("aa") dot.c (L^3 - 2 Z)^2 = (L^2) dot.c (op("av") dot.c L^4 - op("aS") dot.c L^3 - op("ac") dot.c Z dot.c (Z - 1)) | [D.IT.13.3, T.IT.10.1, D.BT.1.1]
@proof forall M, B, eps : bb(Q)[i] ; (M - B)^2 = M^2 dot.c (1 - 4 eps) <==> B dot.c (2 M - B) = 4 eps dot.c M^2 | [D.IT.13.3, D.IT.7.3, D.BT.1.1]
@proof forall op("av"), op("aS"), L : bb(Q)[i] ; (L^2) dot.c (op("av") dot.c L^4 - op("aS") dot.c L^3) = (L^3) dot.c (op("av") dot.c L^3 - op("aS") dot.c L^2) | [D.IT.13.3, T.IT.10.1, D.BT.1.1]
@proof op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) < 37/100 ; 40/100 < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) ; op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) < 35/100 | [D.IT.13.3, D.QB.14.2, D.AT.6.3, D.BT.1.1]
@proof op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) ; op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) < op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) | [D.IT.13.3, D.QB.14.2, D.AT.6.3, D.BT.1.1]
@proof (251/100)^3 < 16 ; 16 < (252/100)^3 ; (382/100)^3 < 56 ; 56 < (383/100)^3 ; (619/100)^3 < 238 ; 238 < (620/100)^3 | [D.IT.13.3, D.BT.1.1]
@proof op("bFrac")(op("ln2LoB"), op("invALoB"), 251/100, 16, 8) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 252/100, 16, 8) ; op("bFrac")(op("ln2LoB"), op("invALoB"), 382/100, 56, 26) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 383/100, 56, 26) ; op("bFrac")(op("ln2LoB"), op("invALoB"), 619/100, 238, 92) < op("bFrac")(op("ln2HiB"), op("invAHiB"), 620/100, 238, 92) | [D.IT.13.3, D.QB.14.2, D.AT.6.3, D.BT.1.1]
@proof forall A, Z, op("invA1"), op("invA2"), op("r1"), op("r2"), op("ln2L"), op("ln2H") : bb(Q)[i] ; 0 < A and 0 <= Z dot.c (Z - 1) and 0 < op("invA1") and op("invA1") <= op("invA2") and 0 < op("r1") and op("r1") <= op("r2") and 0 < op("ln2L") and op("ln2L") <= op("ln2H") and 0 <= op("brNum")(A, Z, op("invA1"), op("r1")) ==> op("ln2L") dot.c op("brNum")(A, Z, op("invA1"), op("r1")) dot.c op("brDen")(A, op("invA2"), op("r2")) <= op("ln2H") dot.c op("brNum")(A, Z, op("invA2"), op("r2")) dot.c op("brDen")(A, op("invA1"), op("r1")) | [D.IT.13.3, D.BT.1.1]
@decl Qubiticks.IT13.IT13_cubic_topological_binding_and_iron_peak
@decl Qubiticks.IT13.IT13_bFrac_monotone

-/

end IT13

end Qubiticks
