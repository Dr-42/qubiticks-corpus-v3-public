import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 - Strata 7 (Molecular) - MO.3 - molecular orbital and coordination:
SPEC (definitions and statements).

Pure `RatV3`, `Int` and `Nat` algebra: the homonuclear diatomic doubled
bond-order algebra with the H2-Ne2 ladder and the B2/O2 triplet reads, the
cleared octahedral/tetrahedral crystal-field CFSE identities with the exact
4/9 ratio and the d3/d8 site-preference energies, and the four-dimensional
sp3 Hadamard/geometry algebra with the Coulson lone-pair bending law.
Zero floats, zero division, zero square roots.

  MO3_diatomic_bond_order_and_paramagnetism_stmt
        the bonding and antibonding steps, closed-shell invariance and electron
        conservation of twoBO, the ten-molecule ladder from H2 to Ne2, and the
        triplet spin Casimir S(S+1) = 2 at S = 1.
  MO3_crystal_field_octahedral_tetrahedral_cfse_stmt
        the universal octahedral particle-hole antisymmetry and half-shell
        periodicity, the O6/K4 barycentre and gap checks, the 4/9 ratio, the
        low-spin/high-spin d6 values, the strict ordering chain, and the d3/d8
        octahedral site-preference energies.
  MO3_tetrahedral_sp3_hybridization_and_3d_geometry_stmt
        the exact sp3 Hadamard orthogonality, the K4 uniform norms, the six
        pairwise dot products and the dipole cancellation, the universal
        Coulson/Bent bending identity, and the sp/sp2/sp3/p cosine landmarks.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace MO3

open Qubiticks

/-! ## A. the homonuclear diatomic molecular-orbital algebra -/

/-- The cleared doubled bond order `twoBO(nb, na) = nb - na`. -/
def twoBO (nb na : RatV3) : RatV3 := qSub nb na

/-- The spin Casimir `spinCasimir(s) = s (s + 1)`. -/
def spinCasimir (s : RatV3) : RatV3 := qMul s (qAdd s qOne)

/-- The diatomic row check for `(ne, nb, na, bo2, unp)`: electron count,
doubled bond order, bond-order difference and the 0/2 unpaired branching. -/
def diatomicCheck (ne nb na bo2 unp : Nat) : Prop :=
  nb + na = ne ∧
  qEq (twoBO (qOfInt (Int.ofNat nb)) (qOfInt (Int.ofNat na)))
    (qOfInt (Int.ofNat bo2)) ∧
  bo2 = nb - na ∧
  (unp = 0 ∨ unp = 2)

/-- The homonuclear diatomic theorem of MO.3: the bonding step
`twoBO(nb + 2, na) = twoBO(nb, na) + 2`, the antibonding step
`twoBO(nb, na + 2) = twoBO(nb, na) - 2`, closed-shell invariance
`twoBO(nb + 2, na + 2) = twoBO(nb, na)`, electron conservation
`twoBO(nb, na) + 2 na = nb + na`, the H2-Ne2 ladder of ten `diatomicCheck`
rows, and the triplet spin Casimir `1 (1 + 1) = 2`. -/
def MO3_diatomic_bond_order_and_paramagnetism_stmt : Prop :=
  (∀ nb na : RatV3,
    qEq (twoBO (qAdd nb (qOfInt 2)) na)
      (qAdd (twoBO nb na) (qOfInt 2))) ∧
  (∀ nb na : RatV3,
    qEq (twoBO nb (qAdd na (qOfInt 2)))
      (qSub (twoBO nb na) (qOfInt 2))) ∧
  (∀ nb na : RatV3,
    qEq (twoBO (qAdd nb (qOfInt 2)) (qAdd na (qOfInt 2)))
      (twoBO nb na)) ∧
  (∀ nb na : RatV3,
    qEq (qAdd (twoBO nb na) (qMul (qOfInt 2) na))
      (qAdd nb na)) ∧
  (diatomicCheck 2 2 0 2 0 ∧
   diatomicCheck 4 2 2 0 0 ∧
   diatomicCheck 6 4 2 2 0 ∧
   diatomicCheck 8 4 4 0 0 ∧
   diatomicCheck 10 6 4 2 2 ∧
   diatomicCheck 12 8 4 4 0 ∧
   diatomicCheck 14 10 4 6 0 ∧
   diatomicCheck 16 10 6 4 2 ∧
   diatomicCheck 18 10 8 2 0 ∧
   diatomicCheck 20 10 10 0 0 ∧
   qEq (spinCasimir qOne) (qOfInt 2))

/-! ## B. the octahedral and tetrahedral crystal-field shares -/

/-- The five-cleared octahedral CFSE `cfseOh5(a, b) = 3 b - 2 a`, with
`a = n_(t2g)` and `b = n_(eg)`. -/
def cfseOh5 (a b : RatV3) : RatV3 :=
  qSub (qMul (qOfInt 3) b) (qMul (qOfInt 2) a)

/-- The forty-five-cleared tetrahedral CFSE `cfseTd45(p, q) = 4 (2 q - 3 p)`,
with `p = n_e`, `q = n_(t2)` and the tetrahedral gap in `Delta_o` units. -/
def cfseTd45 (p q : RatV3) : RatV3 :=
  qMul (qOfInt 4) (qSub (qMul (qOfInt 2) q) (qMul (qOfInt 3) p))

/-- The share `3/5`. -/
def q3_5 : RatV3 := ⟨3, 5, by decide⟩

/-- The share `-2/5`. -/
def qMinus2_5 : RatV3 := ⟨-2, 5, by decide⟩

/-- The share `4/6`. -/
def q4_6 : RatV3 := ⟨4, 6, by decide⟩

/-- The share `2/3`. -/
def q2_3 : RatV3 := ⟨2, 3, by decide⟩

/-- The share `4/9`. -/
def q4_9 : RatV3 := ⟨4, 9, by decide⟩

/-- The share `8/45`. -/
def q8_45 : RatV3 := ⟨8, 45, by decide⟩

/-- The share `-4/15`. -/
def qMinus4_15 : RatV3 := ⟨-4, 15, by decide⟩

/-- The share `-6/5`. -/
def qMinus6_5 : RatV3 := ⟨-6, 5, by decide⟩

/-- The share `-12/5`. -/
def qMinus12_5 : RatV3 := ⟨-12, 5, by decide⟩

/-- The share `-16/45`. -/
def qMinus16_45 : RatV3 := ⟨-16, 45, by decide⟩

/-- The share `-38/45`. -/
def qMinus38_45 : RatV3 := ⟨-38, 45, by decide⟩

/-- The crystal-field theorem of MO.3: the universal octahedral particle-hole
antisymmetry `cfseOh5(6 - a, 4 - b) + cfseOh5(a, b) = 0`, the half-shell
periodicity `cfseOh5(a + 3, b + 2) = cfseOh5(a, b)`, the O_h and T_d
barycentre and gap checks, the exact K4/O6 ratio `(4/6)(2/3) = 4/9`, the
closed and half-shell zeros, the low-spin and high-spin d6 values with their
two-unit spin-pairing gap, the strict chain `-12/5 < -6/5 < -2/5 < 0`, the
d6 occupancy staircase, and the d3/d8 values
`cfseTd45 = -16`, `OSPE = (-6/5) - (-16/45) = -38/45`. -/
def MO3_crystal_field_octahedral_tetrahedral_cfse_stmt : Prop :=
  (∀ a b : RatV3,
    qEq
      (qAdd (cfseOh5 (qSub (qOfInt 6) a) (qSub (qOfInt 4) b))
        (cfseOh5 a b))
      qZero) ∧
  (∀ a b : RatV3,
    qEq (cfseOh5 (qAdd a (qOfInt 3)) (qAdd b (qOfInt 2)))
      (cfseOh5 a b)) ∧
  (qEq (qAdd (qMul (qOfInt 2) q3_5) (qMul (qOfInt 3) qMinus2_5)) qZero ∧
   qEq (qSub q3_5 qMinus2_5) qOne ∧
   qEq (qMul q4_6 q2_3) q4_9 ∧
   qEq (qAdd (qMul (qOfInt 3) q8_45) (qMul (qOfInt 2) qMinus4_15)) qZero ∧
   qEq (qSub q8_45 qMinus4_15) q4_9 ∧
   qEq (cfseOh5 qZero qZero) qZero ∧
   qEq (cfseOh5 (qOfInt 3) (qOfInt 2)) qZero ∧
   qEq (cfseOh5 (qOfInt 6) (qOfInt 4)) qZero ∧
   qEq (cfseOh5 (qOfInt 6) qZero) (qOfInt (-12)) ∧
   qEq (cfseOh5 (qOfInt 4) (qOfInt 2)) (qOfInt (-2)) ∧
   qEq (qSub qMinus2_5 qMinus12_5) (qOfInt 2) ∧
   qLt qMinus12_5 qMinus6_5 ∧
   qLt qMinus6_5 qMinus2_5 ∧
   qLt qMinus2_5 qZero ∧
   qLt (cfseOh5 (qOfInt 6) qZero) (cfseOh5 (qOfInt 5) qOne) ∧
   qLt (cfseOh5 (qOfInt 5) qOne) (cfseOh5 (qOfInt 4) (qOfInt 2)) ∧
   qLt (cfseOh5 (qOfInt 4) (qOfInt 2)) (cfseOh5 (qOfInt 3) (qOfInt 3)) ∧
   qLt (cfseOh5 (qOfInt 3) (qOfInt 3)) (cfseOh5 (qOfInt 2) (qOfInt 4)) ∧
   qEq (cfseOh5 (qOfInt 3) qZero) (qOfInt (-6)) ∧
   qEq (cfseOh5 (qOfInt 6) (qOfInt 2)) (qOfInt (-6)) ∧
   qEq (cfseTd45 (qOfInt 2) (qOfInt 1)) (qOfInt (-16)) ∧
   qEq (cfseTd45 (qOfInt 4) (qOfInt 4)) (qOfInt (-16)) ∧
   qEq (qSub qMinus6_5 qMinus16_45) qMinus38_45)

/-! ## C. the tetrahedral sp3 geometry and the Coulson law -/

/-- The four-by-four sp3 Hadamard matrix with rows `(1,1,1,1)`,
`(1,1,-1,-1)`, `(1,-1,1,-1)`, `(1,-1,-1,1)`. -/
def sp3H (i j : Fin 4) : Int :=
  if i.val = 0 then 1
  else if j.val = 0 then 1
  else if i.val = j.val then 1 else -1

/-- The four directional K4 bond vectors `(1,1,1)`, `(1,-1,-1)`,
`(-1,1,-1)`, `(-1,-1,1)`. -/
def sp3V (k : Fin 4) (c : Fin 3) : Int :=
  if k.val = 0 then 1
  else if k.val = 1 then (if c.val = 0 then 1 else -1)
  else if k.val = 2 then (if c.val = 1 then 1 else -1)
  else (if c.val = 2 then 1 else -1)

/-- The three-dimensional integer dot product. -/
def dot3 (u v : Fin 3 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The transpose of a four-by-four integer matrix. -/
def mTrans4 (A : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int :=
  fun i j => A j i

/-- The product of two four-by-four integer matrices. -/
def mMul4 (A B : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int :=
  fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- The four-by-four integer identity. -/
def mId4 (i j : Fin 4) : Int :=
  if i = j then 1 else 0

/-- The cleared Coulson orthogonality `coulsonEq(fs, cTh)` reads
`(1 - fs) cTh = -fs`. -/
def coulsonEq (fs cTh : RatV3) : Prop :=
  qEq (qMul (qSub qOne fs) cTh) (qNeg fs)

/-- The sp3/Coulson theorem of MO.3: exact orthogonality of the sp3 Hadamard
matrix on both sides, the four uniform bond norms, the six pairwise dot
products, the exact dipole cancellation, the universal Coulson/Bent identity
`(1 - f1)(1 - f2)(c2 - c1) = f1 - f2`, and the sp, sp2, sp3 and pure-p
landmarks with the strict cosine chain `-1 < -1/2 < -1/3 < 0`. -/
def MO3_tetrahedral_sp3_hybridization_and_3d_geometry_stmt : Prop :=
  ((∀ i j : Fin 4,
      mMul4 (mTrans4 sp3H) sp3H i j = 4 * mId4 i j) ∧
   (∀ i j : Fin 4,
      mMul4 sp3H (mTrans4 sp3H) i j = 4 * mId4 i j) ∧
   (∀ k : Fin 4, dot3 (sp3V k) (sp3V k) = 3) ∧
   (∀ j k : Fin 4, j.val < k.val → dot3 (sp3V j) (sp3V k) = -1) ∧
   (∀ c : Fin 3,
      sp3V 0 c + sp3V 1 c + sp3V 2 c + sp3V 3 c = 0)) ∧
  (∀ f1 f2 c1 c2 : RatV3,
    coulsonEq f1 c1 → coulsonEq f2 c2 →
    qEq
      (qMul (qMul (qSub qOne f1) (qSub qOne f2)) (qSub c2 c1))
      (qSub f1 f2)) ∧
  (coulsonEq qHalf (qNeg qOne) ∧
   coulsonEq qThird (qNeg qHalf) ∧
   coulsonEq qQuarter (qNeg qThird) ∧
   coulsonEq qZero qZero ∧
   qLt (qNeg qOne) (qNeg qHalf) ∧
   qLt (qNeg qHalf) (qNeg qThird) ∧
   qLt (qNeg qThird) qZero)

/-!
## E. the block cards

@block D.MO.3.1 | Doubled Bond Order and the Diatomic Check | Definition | Math
@type op("twoBO") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("spinCasimir") : bb(Q)[i] -> bb(Q)[i] ; op("diatomicCheck") : NN times NN times NN times NN times NN -> bb(P)
@semantics op("twoBO")(n_b, n_a) := n_b - n_a ; op("spinCasimir")(s) := s (s + 1) ; op("diatomicCheck")(n_e, n_b, n_a, b_2, u) <=> (n_b + n_a = n_e and op("twoBO")(n_b, n_a) = b_2 and b_2 = n_b - n_a and (u = 0 or u = 2))
@basis D.BT.1.1, D.BT.3.3
@math The doubled bond order is twoBO(n_b, n_a) = n_b - n_a, so the ordinary bond order is half that difference. The spin Casimir is spinCasimir(S) = S(S + 1). A diatomic row (n_e, n_b, n_a, b_2, u) passes when n_b + n_a = n_e, twoBO(n_b, n_a) = b_2, b_2 = n_b - n_a, and u is 0 or 2, the closed-shell and triplet unpaired counts.
@phys The bonding count n_b and the antibonding count n_a are the two molecular-orbital electron numbers of a homonuclear diatomic. The ten first- and second-row molecules H2, He2, Li2, Be2, B2, C2, N2, O2, F2 and Ne2 fill the bonding and antibonding shells in order; B2 and O2 each have two unpaired electrons, a triplet with S = 1 and S(S + 1) = 2, while the other eight are closed-shell. He2, Be2 and Ne2 have zero bond order at this level. Standard Math (Bent 1961, Chem. Rev. 61, 275; ref in docs/STANDARD_MATH_REFS.md): the textbook diatomic MO filling order H2 through Ne2 is the standard chemical-bonding model evaluated algebraically on the corpus K4/O6 shares.
@decl Qubiticks.MO3.twoBO
@decl Qubiticks.MO3.spinCasimir
@decl Qubiticks.MO3.diatomicCheck

@block T.MO.3.1 | Diatomic Bond Orders and the Triplet Paramagnetism | Theorem | Math
@stmt forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b + 2, n_a) = op("twoBO")(n_b, n_a) + 2 ; forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b, n_a + 2) = op("twoBO")(n_b, n_a) - 2 ; forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b + 2, n_a + 2) = op("twoBO")(n_b, n_a) ; forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b, n_a) + 2 n_a = n_b + n_a ; op("diatomicCheck")(2, 2, 0, 2, 0) ; op("diatomicCheck")(4, 2, 2, 0, 0) ; op("diatomicCheck")(6, 4, 2, 2, 0) ; op("diatomicCheck")(8, 4, 4, 0, 0) ; op("diatomicCheck")(10, 6, 4, 2, 2) ; op("diatomicCheck")(12, 8, 4, 4, 0) ; op("diatomicCheck")(14, 10, 4, 6, 0) ; op("diatomicCheck")(16, 10, 6, 4, 2) ; op("diatomicCheck")(18, 10, 8, 2, 0) ; op("diatomicCheck")(20, 10, 10, 0, 0) ; 1 (1 + 1) = 2
@basis D.MO.3.1, D.BT.1.1, D.BT.3.3
@math Over the shares, adding two bonding electrons gives twoBO(n_b + 2, n_a) = twoBO(n_b, n_a) + 2, adding two antibonding electrons gives twoBO(n_b, n_a + 2) = twoBO(n_b, n_a) - 2, adding one pair of each gives twoBO(n_b + 2, n_a + 2) = twoBO(n_b, n_a), and electron conservation is twoBO(n_b, n_a) + 2 n_a = n_b + n_a. The ten-row ladder is (n_e, n_b, n_a, twoBO, unpaired) = (2, 2, 0, 2, 0), (4, 2, 2, 0, 0), (6, 4, 2, 2, 0), (8, 4, 4, 0, 0), (10, 6, 4, 2, 2), (12, 8, 4, 4, 0), (14, 10, 4, 6, 0), (16, 10, 6, 4, 2), (18, 10, 8, 2, 0) and (20, 10, 10, 0, 0). B2 and O2 carry the triplet value 2 and the spin Casimir reads 1 (1 + 1) = 2.
@phys The bonding-pair step raises the bond order by one, the antibonding-pair step lowers it by one, and adding both is the closed-shell invariance. The ladder confirms N2 as the triple bond with twoBO = 6 and bond order 3, and matches the familiar zero-bond-order instability of He2, Be2 and Ne2. The two unpaired electrons of B2 and O2 give the triplet ground state and the paramagnetic response.
@proof forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b + 2, n_a) = op("twoBO")(n_b, n_a) + 2 ; forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b, n_a + 2) = op("twoBO")(n_b, n_a) - 2 ; forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b + 2, n_a + 2) = op("twoBO")(n_b, n_a) | [D.MO.3.1, D.BT.1.1]
@proof forall n_b, n_a : bb(Q)[i] ; op("twoBO")(n_b, n_a) + 2 n_a = n_b + n_a | [D.MO.3.1, D.BT.1.1]
@proof op("diatomicCheck")(2, 2, 0, 2, 0) ; op("diatomicCheck")(4, 2, 2, 0, 0) ; op("diatomicCheck")(6, 4, 2, 2, 0) ; op("diatomicCheck")(8, 4, 4, 0, 0) ; op("diatomicCheck")(10, 6, 4, 2, 2) | [D.MO.3.1, D.BT.1.1]
@proof op("diatomicCheck")(12, 8, 4, 4, 0) ; op("diatomicCheck")(14, 10, 4, 6, 0) ; op("diatomicCheck")(16, 10, 6, 4, 2) ; op("diatomicCheck")(18, 10, 8, 2, 0) ; op("diatomicCheck")(20, 10, 10, 0, 0) ; 1 (1 + 1) = 2 | [D.MO.3.1, D.BT.1.1]
@decl Qubiticks.MO3.MO3_diatomic_bond_order_and_paramagnetism

@block D.MO.3.2 | Octahedral and Tetrahedral Crystal-Field Shares | Definition | Math
@type op("cfseOh5"), op("cfseTd45") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q3_5"), op("qMinus2_5"), op("q4_6"), op("q2_3"), op("q4_9"), op("q8_45"), op("qMinus4_15"), op("qMinus6_5"), op("qMinus12_5"), op("qMinus16_45"), op("qMinus38_45") : bb(Q)[i]
@semantics op("cfseOh5")(a, b) := 3 b - 2 a ; op("cfseTd45")(p, q) := 4 (2 q - 3 p) ; op("q3_5") := 3/5 ; op("qMinus2_5") := -2/5 ; op("q4_6") := 4/6 ; op("q2_3") := 2/3 ; op("q4_9") := 4/9 ; op("q8_45") := 8/45 ; op("qMinus4_15") := -4/15 ; op("qMinus6_5") := -6/5 ; op("qMinus12_5") := -12/5 ; op("qMinus16_45") := -16/45 ; op("qMinus38_45") := -38/45
@basis D.BT.1.1, D.BT.3.3
@math The octahedral five-orbital crystal-field stabilization, cleared by five and expressed in Delta_o, is cfseOh5(a, b) = 3 b - 2 a, with a the t2g occupancy and b the eg occupancy. The tetrahedral five-orbital stabilization, cleared by 45 in Delta_o units, is cfseTd45(p, q) = 4 (2 q - 3 p), with p the total occupancy and q the t2 occupancy and the tetrahedral gap open by the 4/9 ratio. The named shares are three fifths, minus two fifths, four sixths, two thirds, four ninths, eight forty-fifths, minus four fifteenths, minus six fifths, minus twelve fifths, minus sixteen forty-fifths and minus thirty-eight forty-fifths.
@phys In an octahedral field the three t2g orbitals are stabilized by 2/5 Delta_o and the two eg orbitals are raised by 3/5 Delta_o; in a tetrahedral field the two e orbitals are lowered by 4/15 Delta_o and the three t2 orbitals are raised by 8/45 Delta_o, with Delta_t equal to four ninths of Delta_o. The particle-hole symmetry and the half-shell periodicity are exact because the shell capacities are six and four. Cr3+ (d3) and Ni2+ (d8) each prefer the octahedral site by 38/45 Delta_o. Standard Math (Bent 1961, Chem. Rev. 61, 275; ref in docs/STANDARD_MATH_REFS.md): the ligand-field relation Delta_t = -(4/9) Delta_o (stored in corpus magnitude as 4/9) and the octahedral/tetrahedral barycentre rules are standard chemical-bonding models evaluated algebraically on the corpus K4/O6 shares.
@decl Qubiticks.MO3.cfseOh5
@decl Qubiticks.MO3.cfseTd45
@decl Qubiticks.MO3.q3_5
@decl Qubiticks.MO3.qMinus2_5
@decl Qubiticks.MO3.q4_6
@decl Qubiticks.MO3.q2_3
@decl Qubiticks.MO3.q4_9
@decl Qubiticks.MO3.q8_45
@decl Qubiticks.MO3.qMinus4_15
@decl Qubiticks.MO3.qMinus6_5
@decl Qubiticks.MO3.qMinus12_5
@decl Qubiticks.MO3.qMinus16_45
@decl Qubiticks.MO3.qMinus38_45

@block T.MO.3.2 | Crystal-Field Splitting, d6 Minima and Site Preferences | Theorem | Math
@stmt forall a, b : bb(Q)[i] ; op("cfseOh5")(6 - a, 4 - b) + op("cfseOh5")(a, b) = 0 ; forall a, b : bb(Q)[i] ; op("cfseOh5")(a + 3, b + 2) = op("cfseOh5")(a, b) ; 2 (3/5) + 3 (-2/5) = 0 ; 3/5 - (-2/5) = 1 ; (4/6)(2/3) = 4/9 ; 3 (8/45) + 2 (-4/15) = 0 ; 8/45 - (-4/15) = 4/9 ; op("cfseOh5")(0, 0) = 0 ; op("cfseOh5")(3, 2) = 0 ; op("cfseOh5")(6, 4) = 0 ; op("cfseOh5")(6, 0) = -12 ; op("cfseOh5")(4, 2) = -2 ; -2/5 - (-12/5) = 2 ; -12/5 < -6/5 ; -6/5 < -2/5 ; -2/5 < 0 ; op("cfseOh5")(6, 0) < op("cfseOh5")(5, 1) < op("cfseOh5")(4, 2) < op("cfseOh5")(3, 3) < op("cfseOh5")(2, 4) ; op("cfseOh5")(3, 0) = -6 ; op("cfseOh5")(6, 2) = -6 ; op("cfseTd45")(2, 1) = -16 ; op("cfseTd45")(4, 4) = -16 ; -6/5 - (-16/45) = -38/45
@basis D.MO.3.2, D.BT.1.1, D.BT.3.3
@math The octahedral identities are exact: cfseOh5(6 - a, 4 - b) + cfseOh5(a, b) = 0 is particle-hole antisymmetry, and cfseOh5(a + 3, b + 2) = cfseOh5(a, b) is half-shell periodicity. The O_h barycentre reads 2 (3/5) + 3 (-2/5) = 0 with gap 3/5 - (-2/5) = 1; the K_4/O_6 ratio is (4/6)(2/3) = 4/9; the T_d barycentre reads 3 (8/45) + 2 (-4/15) = 0 with gap 8/45 - (-4/15) = 4/9. The closed and half shells vanish: cfseOh5(0, 0) = cfseOh5(3, 2) = cfseOh5(6, 4) = 0. Low-spin d6 has cfseOh5(6, 0) = -12, high-spin d6 has cfseOh5(4, 2) = -2, and the spin-pairing gap is (-2/5) - (-12/5) = 2. The strict chain -12/5 < -6/5 < -2/5 < 0 holds, and the d6 staircase cfseOh5(6, 0) < cfseOh5(5, 1) < cfseOh5(4, 2) < cfseOh5(3, 3) < cfseOh5(2, 4) places the low-spin state at the minimum. For d3 and d8 both cfseTd45 values equal -16 and the octahedral site preference is (-6/5) - (-16/45) = -38/45.
@phys The barycentre of the octahedral splitting weights the three lower t2g orbitals by 3 and the two upper eg orbitals by 2; the tetrahedral split weights the three upper t2 orbitals by 3 and the two lower e orbitals by 2. The two shell capacities 6 and 4 force the particle-hole antisymmetry and the 3-by-2 half-shell periodicity. Low-spin d6 gains 12/5 Delta_o and high-spin d6 gains 2/5 Delta_o, so Hund pairing costs 2 Delta_o. The d3 Cr3+ and d8 Ni2+ ions both gain the same octahedral preference of 38/45 Delta_o.
@proof forall a, b : bb(Q)[i] ; op("cfseOh5")(6 - a, 4 - b) + op("cfseOh5")(a, b) = 0 ; forall a, b : bb(Q)[i] ; op("cfseOh5")(a + 3, b + 2) = op("cfseOh5")(a, b) | [D.MO.3.2, D.BT.1.1]
@proof 2 (3/5) + 3 (-2/5) = 0 ; 3/5 - (-2/5) = 1 ; (4/6)(2/3) = 4/9 ; 3 (8/45) + 2 (-4/15) = 0 ; 8/45 - (-4/15) = 4/9 | [D.MO.3.2, D.BT.1.1]
@proof op("cfseOh5")(0, 0) = 0 ; op("cfseOh5")(3, 2) = 0 ; op("cfseOh5")(6, 4) = 0 ; op("cfseOh5")(6, 0) = -12 ; op("cfseOh5")(4, 2) = -2 ; -2/5 - (-12/5) = 2 | [D.MO.3.2, D.BT.1.1]
@proof -12/5 < -6/5 ; -6/5 < -2/5 ; -2/5 < 0 ; op("cfseOh5")(6, 0) < op("cfseOh5")(5, 1) < op("cfseOh5")(4, 2) < op("cfseOh5")(3, 3) < op("cfseOh5")(2, 4) ; op("cfseOh5")(3, 0) = -6 ; op("cfseOh5")(6, 2) = -6 ; op("cfseTd45")(2, 1) = -16 ; op("cfseTd45")(4, 4) = -16 ; -6/5 - (-16/45) = -38/45 | [D.MO.3.2, D.BT.1.1]
@decl Qubiticks.MO3.MO3_crystal_field_octahedral_tetrahedral_cfse

@block D.MO.3.3 | sp3 Hadamard Geometry and Coulson Orthogonality | Definition | Math
@type op("sp3H") : [4] -> [4] -> ZZ ; op("sp3V") : [4] -> [3] -> ZZ ; op("dot3") : ([3] -> ZZ) times ([3] -> ZZ) -> ZZ ; op("mTrans4") : ([4] -> [4] -> ZZ) -> ([4] -> [4] -> ZZ) ; op("mMul4") : ([4] -> [4] -> ZZ) times ([4] -> [4] -> ZZ) -> ([4] -> [4] -> ZZ) ; op("mId4") : [4] -> [4] -> ZZ ; op("coulsonEq") : bb(Q)[i] times bb(Q)[i] -> bb(P)
@semantics op("sp3H") := [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]] ; op("sp3V") := [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)] ; op("dot3")(u, v) := u_0 v_0 + u_1 v_1 + u_2 v_2 ; op("mTrans4")(A)_(i j) := A_(j i) ; op("mMul4")(A, B)_(i j) := A_(i 0) B_(0 j) + A_(i 1) B_(1 j) + A_(i 2) B_(2 j) + A_(i 3) B_(3 j) ; op("mId4")(i, j) := 1 (i = j) ; op("mId4")(i, j) := 0 (else) ; op("coulsonEq")(f, c) <=> (1 - f) c = -f
@basis D.BT.1.1, D.BT.3.3
@math The four-by-four integer sp3 Hadamard matrix has rows (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1) and (1, -1, -1, 1). The four directional K_4 bond vectors are (1, 1, 1), (1, -1, -1), (-1, 1, -1) and (-1, -1, 1). The dot product sums the three coordinate products, the transpose swaps indices, matrix multiplication is the four-term row-column sum, the identity has ones on the diagonal, and the cleared Coulson orthogonality reads coulsonEq(f, c) as (1 - f) c = -f.
@phys The sp3 hybrids point to the four vertices of a tetrahedron. The Hadamard rows are the four sign patterns of the bond directions; every row has squared norm 3, any two distinct rows have dot product -1, and the four vectors sum to zero, so the tetrahedral bond angle satisfies cos theta = -1/3 and the bond dipoles cancel. The Coulson relation ties the bond-angle cosine to the s-character f of a hybrid; decreasing f bends the angle toward 90 degrees. Standard Math (Bent 1961, Chem. Rev. 61, 275; ref in docs/STANDARD_MATH_REFS.md): the Coulson-Bent orthogonality relation and the sp3 Hadamard geometry are standard chemical-bonding models evaluated algebraically on the corpus K4 shares.
@decl Qubiticks.MO3.sp3H
@decl Qubiticks.MO3.sp3V
@decl Qubiticks.MO3.dot3
@decl Qubiticks.MO3.mTrans4
@decl Qubiticks.MO3.mMul4
@decl Qubiticks.MO3.mId4
@decl Qubiticks.MO3.coulsonEq

@block T.MO.3.3 | sp3 Orthogonality, the Bent Bending Law and the Cosine Ladder | Theorem | Math
@stmt forall i, j : [4] ; op("mMul4")(op("mTrans4")(op("sp3H")), op("sp3H"))_(i j) = 4 op("mId4")(i, j) ; forall i, j : [4] ; op("mMul4")(op("sp3H"), op("mTrans4")(op("sp3H")))_(i j) = 4 op("mId4")(i, j) ; forall k : [4] ; op("dot3")(op("sp3V")(k), op("sp3V")(k)) = 3 ; forall j, k : [4] ; j < k ==> op("dot3")(op("sp3V")(j), op("sp3V")(k)) = -1 ; forall c : [3] ; op("sp3V")(0, c) + op("sp3V")(1, c) + op("sp3V")(2, c) + op("sp3V")(3, c) = 0 ; forall f_1, f_2, c_1, c_2 : bb(Q)[i] ; op("coulsonEq")(f_1, c_1) ==> op("coulsonEq")(f_2, c_2) ==> (1 - f_1)(1 - f_2)(c_2 - c_1) = f_1 - f_2 ; op("coulsonEq")(1/2, -1) ; op("coulsonEq")(1/3, -1/2) ; op("coulsonEq")(1/4, -1/3) ; op("coulsonEq")(0, 0) ; -1 < -1/2 ; -1/2 < -1/3 ; -1/3 < 0
@basis D.MO.3.3, D.BT.1.1, D.BT.3.3
@math The sp3 matrix is orthogonal on both sides: Hsp3^T Hsp3 = 4 I_4 and Hsp3 Hsp3^T = 4 I_4 entry by entry. Each bond vector has dot square 3, every pair with j < k has dot product -1, and the four vectors sum to (0, 0, 0), so cos theta = -1/3. For symbolic shares, assuming coulsonEq(f_1, c_1) and coulsonEq(f_2, c_2), the cleared Bent identity is (1 - f_1)(1 - f_2)(c_2 - c_1) = f_1 - f_2; lowering the bonding s-character therefore raises the cosine. The concrete hybrids are sp at (1/2, -1), sp2 at (1/3, -1/2), sp3 at (1/4, -1/3) and pure p at (0, 0), with the strict cosine chain -1 < -1/2 < -1/3 < 0.
@phys The four sp3 hybrids are the vertices of K_4 and the Hadamard matrix records that geometry. The bond angle is arccos(-1/3) and the zero vector sum is the absence of a permanent dipole in CH4. The Coulson-Bent relation shows why replacing a bonding hybrid by a lone pair, which carries more s-character, increases the remaining bond angle on going from CH4 to NH3 to H2O and toward 90 degrees.
@proof forall i, j : [4] ; op("mMul4")(op("mTrans4")(op("sp3H")), op("sp3H"))_(i j) = 4 op("mId4")(i, j) ; forall i, j : [4] ; op("mMul4")(op("sp3H"), op("mTrans4")(op("sp3H")))_(i j) = 4 op("mId4")(i, j) | [D.MO.3.3, D.BT.1.1]
@proof forall k : [4] ; op("dot3")(op("sp3V")(k), op("sp3V")(k)) = 3 ; forall j, k : [4] ; j < k ==> op("dot3")(op("sp3V")(j), op("sp3V")(k)) = -1 ; forall c : [3] ; op("sp3V")(0, c) + op("sp3V")(1, c) + op("sp3V")(2, c) + op("sp3V")(3, c) = 0 | [D.MO.3.3, D.BT.1.1]
@proof forall f_1, f_2, c_1, c_2 : bb(Q)[i] ; op("coulsonEq")(f_1, c_1) ==> op("coulsonEq")(f_2, c_2) ==> (1 - f_1)(1 - f_2)(c_2 - c_1) = f_1 - f_2 | [D.MO.3.3, D.BT.1.1]
@proof op("coulsonEq")(1/2, -1) ; op("coulsonEq")(1/3, -1/2) ; op("coulsonEq")(1/4, -1/3) ; op("coulsonEq")(0, 0) ; -1 < -1/2 ; -1/2 < -1/3 ; -1/3 < 0 | [D.MO.3.3, D.BT.1.1]
@decl Qubiticks.MO3.MO3_tetrahedral_sp3_hybridization_and_3d_geometry

-/

end MO3

end Qubiticks
