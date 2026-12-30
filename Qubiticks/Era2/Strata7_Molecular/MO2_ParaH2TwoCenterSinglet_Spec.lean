import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era2.Strata5_Atomic.AT5_HeliumScreeningAndCusp_Spec
import Qubiticks.Era2.Strata7_Molecular.MO1_ParaH2MetricReader_Spec

/-!
Era 2 - Strata 7 (Molecular) - MO.2 - the para-H2 two-center singlet:
SPEC (definitions and statements).

Pure `RatV3` and `Int` algebra: the exact two-by-two Weinbaum covalent-ionic
secular algebra with its pure-MO and pure-Heitler-London variational
dominations, the united-atom and dissociated-atom closures, and the
H2 : HD : D2 Born-Oppenheimer isotopologue lock with the zero-point
dissociation scaling.  Zero floats, zero division, zero square roots.

  MO2_weinbaum_singlet_secular_variational_stmt
        the overlap determinant collapse at S0 = +-1, the orthogonal g/u
        secular identity, the pure-MO domination and strict sign law, the
        Heitler-London certificate and domination.
  MO2_united_atom_and_dissociation_closures_stmt
        the integer-cleared united-atom degree-three numerators and their
        zero-pole, zero-quadratic-slope, 5/8-leading expansions, the
        dissociated secular factorization, and the 5/16 RHF error closure.
  MO2_isotopologue_scaling_and_zpe_dissociation_stmt
        the universal rotational and vibrational isotopologue locks, the
        square-root-free zero-point dissociation law, the 4 : 3 : 2 reduced
        mass lock, the strict ZPE-squared ordering, and the para-H2
        zero-point-squared witness.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace MO2

open Qubiticks

/-! ## A. the Weinbaum covalent-ionic singlet secular algebra -/

/-- The Weinbaum diagonal overlap `S11(S0) = 1 + S0^2`. -/
def S11 (S0 : RatV3) : RatV3 := qAdd qOne (qMul S0 S0)

/-- The Weinbaum off-diagonal overlap `S12(S0) = 2 S0`. -/
def S12 (S0 : RatV3) : RatV3 := qMul (qOfInt 2) S0

/-- The overlap determinant `detS(S0) = S11(S0)^2 - S12(S0)^2`. -/
def detS (S0 : RatV3) : RatV3 :=
  qSub (qMul (S11 S0) (S11 S0)) (qMul (S12 S0) (S12 S0))

/-- The Weinbaum secular polynomial
`secP = (H11 - S11 E)(H22 - S11 E) - (H12 - S12 E)^2`. -/
def secP (S0 H11 H12 H22 E : RatV3) : RatV3 :=
  qSub
    (qMul (qSub H11 (qMul (S11 S0) E)) (qSub H22 (qMul (S11 S0) E)))
    (qMul (qSub H12 (qMul (S12 S0) E)) (qSub H12 (qMul (S12 S0) E)))

/-- The symmetric overlap `Sgg(S0) = 2 (1 + S0)^2`. -/
def Sgg (S0 : RatV3) : RatV3 :=
  qMul (qOfInt 2) (qMul (qAdd qOne S0) (qAdd qOne S0))

/-- The antisymmetric overlap `Suu(S0) = 2 (1 - S0)^2`. -/
def Suu (S0 : RatV3) : RatV3 :=
  qMul (qOfInt 2) (qMul (qSub qOne S0) (qSub qOne S0))

/-- The symmetric Hamiltonian `Hgg = H11 + 2 H12 + H22`. -/
def Hgg (H11 H12 H22 : RatV3) : RatV3 :=
  qAdd (qAdd H11 (qMul (qOfInt 2) H12)) H22

/-- The antisymmetric Hamiltonian `Huu = H11 - 2 H12 + H22`. -/
def Huu (H11 H12 H22 : RatV3) : RatV3 :=
  qAdd (qSub H11 (qMul (qOfInt 2) H12)) H22

/-- The Heitler-London certificate factor
`qHL = S11 E detS - (S12^2 H11 + S11^2 H22 - 2 S11 S12 H12)`. -/
def qHL (S0 H11 H12 H22 E : RatV3) : RatV3 :=
  qSub
    (qMul (qMul (S11 S0) E) (detS S0))
    (qSub
      (qAdd
        (qMul (qMul (S12 S0) (S12 S0)) H11)
        (qMul (qMul (S11 S0) (S11 S0)) H22))
      (qMul (qOfInt 2) (qMul (qMul (S11 S0) (S12 S0)) H12)))

/-- The Weinbaum singlet secular and variational theorem of MO.2: the
overlap determinant collapse at the united-atom singularity `S0 = +-1`, the
orthogonal `g/u` secular identity, the pure-MO domination (with the strict
sign law when `H11 != H22`), and the Heitler-London certificate with its
domination. -/
def MO2_weinbaum_singlet_secular_variational_stmt : Prop :=
  (∀ S0 : RatV3,
    qEq (detS S0)
      (qMul (qSub qOne (qMul S0 S0)) (qSub qOne (qMul S0 S0)))) ∧
  (∀ S0 : RatV3,
    qEq (detS S0)
      (qMul
        (qMul (qSub qOne S0) (qSub qOne S0))
        (qMul (qAdd qOne S0) (qAdd qOne S0)))) ∧
  (∀ S0 H11 H12 H22 E : RatV3,
    qEq (qMul (qOfInt 4) (secP S0 H11 H12 H22 E))
      (qSub
        (qMul
          (qSub (Hgg H11 H12 H22) (qMul (Sgg S0) E))
          (qSub (Huu H11 H12 H22) (qMul (Suu S0) E)))
        (qMul (qSub H11 H22) (qSub H11 H22)))) ∧
  (∀ S0 H11 H12 H22 E : RatV3,
    qEq (qMul (Sgg S0) E) (Hgg H11 H12 H22) →
    qEq (qMul (qOfInt 4) (secP S0 H11 H12 H22 E))
      (qNeg (qMul (qSub H11 H22) (qSub H11 H22)))) ∧
  (∀ S0 H11 H12 H22 E : RatV3,
    qEq (qMul (Sgg S0) E) (Hgg H11 H12 H22) →
    ¬ qEq H11 H22 →
    qLt (qMul (qOfInt 4) (secP S0 H11 H12 H22 E)) qZero) ∧
  (∀ S0 H11 H12 H22 E : RatV3,
    qEq
      (qAdd
        (qMul (qMul (S11 S0) (S11 S0)) (secP S0 H11 H12 H22 E))
        (qMul
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))))
      (qMul (qSub (qMul (S11 S0) E) H11) (qHL S0 H11 H12 H22 E))) ∧
  (∀ S0 H11 H12 H22 E : RatV3,
    qEq (qMul (S11 S0) E) H11 →
    qEq
      (qMul (qMul (S11 S0) (S11 S0)) (secP S0 H11 H12 H22 E))
      (qNeg
        (qMul
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11))
          (qSub (qMul (S11 S0) H12) (qMul (S12 S0) H11)))))

/-! ## B. the united-atom and dissociated-atom closures -/

/-- The share `3/8`, the dissociated ionic root. -/
def q3_8 : RatV3 := ⟨3, 8, by decide⟩

/-- The share `11/16`, the negative of the dissociated RHF error. -/
def q11_16 : RatV3 := ⟨11, 16, by decide⟩

/-- The integer-cleared united-atom degree-three numerator of the hybrid
integral `L`: `(16 rho^2 + 2 rho + 5)(6 - 6 rho + 3 rho^2 - rho^3) -
(2 rho + 5)(6 - 18 rho + 27 rho^2 - 27 rho^3)`. -/
def numL3 (rho : RatV3) : RatV3 :=
  qSub
    (qMul
      (qAdd
        (qAdd (qMul (qOfInt 16) (qMul rho rho)) (qMul (qOfInt 2) rho))
        (qOfInt 5))
      (qSub
        (qAdd
          (qSub (qOfInt 6) (qMul (qOfInt 6) rho))
          (qMul (qOfInt 3) (qMul rho rho)))
        (qMul rho (qMul rho rho))))
    (qMul
      (qAdd (qMul (qOfInt 2) rho) (qOfInt 5))
      (qSub
        (qAdd
          (qSub (qOfInt 6) (qMul (qOfInt 18) rho))
          (qMul (qOfInt 27) (qMul rho rho)))
        (qMul (qOfInt 27) (qMul rho (qMul rho rho)))))

/-- The integer-cleared united-atom degree-three numerator of the direct
Coulomb integral `J_AB`: `72 - (3 - 6 rho + 6 rho^2 - 4 rho^3)
(24 + 33 rho + 18 rho^2 + 4 rho^3)`. -/
def numJ3 (rho : RatV3) : RatV3 :=
  qSub (qOfInt 72)
    (qMul
      (qSub
        (qAdd
          (qSub (qOfInt 3) (qMul (qOfInt 6) rho))
          (qMul (qOfInt 6) (qMul rho rho)))
        (qMul (qOfInt 4) (qMul rho (qMul rho rho))))
      (qAdd
        (qAdd
          (qAdd (qOfInt 24) (qMul (qOfInt 33) rho))
          (qMul (qOfInt 18) (qMul rho rho)))
        (qMul (qOfInt 4) (qMul rho (qMul rho rho)))))

/-- The united-atom and dissociated-atom closure theorem of MO.2: the
united-atom numerator expansions with zero constant and zero quadratic
coefficient and common leading share `5/8`, the dissociated-atom secular
factorization, and the concrete `5/16` RHF error closure against the committed
`AT5` shares. -/
def MO2_united_atom_and_dissociation_closures_stmt : Prop :=
  (∀ rho : RatV3,
    qEq (numL3 rho)
      (qSub
        (qAdd
          (qSub (qMul (qOfInt 60) rho)
            (qMul (qOfInt 14) (qMul rho (qMul rho rho))))
          (qMul (qOfInt 100) (qMul rho (qMul rho (qMul rho rho)))))
        (qMul (qOfInt 16)
          (qMul rho (qMul rho (qMul rho (qMul rho rho))))))) ∧
  (∀ rho : RatV3,
    qEq (numJ3 rho)
      (qAdd
        (qAdd
          (qAdd
            (qSub (qMul (qOfInt 45) rho)
              (qMul (qOfInt 6) (qMul rho (qMul rho rho))))
            (qMul (qOfInt 48) (qMul rho (qMul rho (qMul rho rho)))))
          (qMul (qOfInt 48)
            (qMul rho (qMul rho (qMul rho (qMul rho rho))))))
        (qMul (qOfInt 16)
          (qMul rho (qMul rho (qMul rho (qMul rho (qMul rho rho)))))))) ∧
  (∀ E : RatV3,
    qEq (secP qZero (qNeg qOne) qZero (qNeg q3_8) E)
      (qMul (qSub (qNeg qOne) E) (qSub (qNeg q3_8) E))) ∧
  (60 * 8 = 5 * 96 ∧ 45 * 8 = 5 * 72 ∧
   qEq (qAdd (qNeg qOne) AT5.q5_8) (qNeg q3_8) ∧
   qEq (qMul qHalf (qAdd (qNeg qOne) (qNeg q3_8))) (qNeg q11_16) ∧
   qEq (qSub (qNeg q11_16) (qNeg qOne)) AT5.q5_16 ∧
   qEq (qMul (qOfInt (C_q : Int)) AT5.q5_16) (qOfInt 5))

/-! ## C. the isotopologue scaling and the zero-point dissociation -/

/-- The share `3/4`. -/
def q3_4 : RatV3 := ⟨3, 4, by decide⟩

/-- The share `1/100`. -/
def q1_100 : RatV3 := ⟨1, 100, by decide⟩

/-- The share `101/10000`. -/
def q101_10000 : RatV3 := ⟨101, 10000, by decide⟩

/-- The committed bond length `r_e = 7/5`. -/
def qRe : RatV3 := ⟨7, 5, by decide⟩

/-- The committed vibrational constant `c_vib = 37/100`. -/
def qCv : RatV3 := ⟨37, 100, by decide⟩

/-- The committed electron-proton mass ratio `m_e/m_p = 1/1833`. -/
def qMeOverMp : RatV3 := ⟨1, 1833, by decide⟩

/-- The H2 reduced mass `muH2 = 1/2` (in the proton mass unit). -/
def muH2 : RatV3 := ⟨1, 2, by decide⟩

/-- The HD reduced mass `muHD = 2/3`. -/
def muHD : RatV3 := ⟨2, 3, by decide⟩

/-- The D2 reduced mass `muD2 = 1`. -/
def muD2 : RatV3 := qOne

/-- The H2 squared vibrational energy `wsqH2 = 37/91650`. -/
def wsqH2 : RatV3 := ⟨37, 91650, by decide⟩

/-- The H2 squared zero-point energy `zpeH2Sq = 37/366600`. -/
def zpeH2Sq : RatV3 := ⟨37, 366600, by decide⟩

/-- The H2 rotational constant witness `25/89817 = 25/(1833 * 49)`. -/
def qBeH2 : RatV3 := ⟨25, 89817, by decide⟩

/-- The cleared rotational Born-Oppenheimer isotopologue lock
`2 mu r_e^2 B_e = m_e H_a`. -/
def isoRotEq (mu re Be me Ha : RatV3) : Prop :=
  qEq (qMul (qMul (qMul (qOfInt 2) mu) (qMul re re)) Be) (qMul me Ha)

/-- The cleared vibrational Born-Oppenheimer isotopologue lock
`mu w^2 = c_vib m_e H_a^2`. -/
def isoVibEq (mu wsq cv me Ha : RatV3) : Prop :=
  qEq (qMul mu wsq) (qMul (qMul cv me) (qMul Ha Ha))

/-- The cleared zero-point dissociation lock `4 (D_e - D_0)^2 = w^2`. -/
def zpeEq (De D0 wsq : RatV3) : Prop :=
  qEq (qMul (qOfInt 4) (qMul (qSub De D0) (qSub De D0))) wsq

/-- The isotopologue scaling and zero-point dissociation theorem of MO.2:
the universal rotational and vibrational isotopologue locks, the
square-root-free zero-point dissociation law, the exact `4 : 3 : 2` reduced
mass lock, the strict ZPE-squared ordering, and the para-H2 squared
zero-point witness with its `MO1` locks and its rational bracket. -/
def MO2_isotopologue_scaling_and_zpe_dissociation_stmt : Prop :=
  (∀ mu1 mu2 B1 B2 re me Ha : RatV3,
    isoRotEq mu1 re B1 me Ha → isoRotEq mu2 re B2 me Ha →
    qEq
      (qMul (qMul (qOfInt 2) (qMul re re))
        (qSub (qMul mu1 B1) (qMul mu2 B2))) qZero) ∧
  (∀ mu1 mu2 w1sq w2sq cv me Ha : RatV3,
    isoVibEq mu1 w1sq cv me Ha → isoVibEq mu2 w2sq cv me Ha →
    qEq (qMul mu1 w1sq) (qMul mu2 w2sq)) ∧
  (∀ mu1 mu2 w1sq w2sq De D01 D02 : RatV3,
    qEq (qMul mu1 w1sq) (qMul mu2 w2sq) →
    zpeEq De D01 w1sq → zpeEq De D02 w2sq →
    qEq
      (qMul mu1 (qMul (qOfInt 4) (qMul (qSub De D01) (qSub De D01))))
      (qMul mu2 (qMul (qOfInt 4) (qMul (qSub De D02) (qSub De D02))))) ∧
  (qEq (qMul (qOfInt 4) muH2) (qOfInt 2) ∧
   qEq (qMul (qOfInt 3) muHD) (qOfInt 2) ∧
   qEq (qMul (qOfInt 2) muD2) (qOfInt 2) ∧
   qLt muH2 q3_4 ∧ qLt q3_4 qOne ∧
   qEq (qMul (qOfInt 4) zpeH2Sq) wsqH2 ∧
   qEq (qMul (qOfInt 4) (qOfInt 91650)) (qOfInt 366600) ∧
   MO1.vibScaleEq qOne wsqH2 qCv qMeOverMp qOne ∧
   MO1.rotScaleEq qOne qRe qBeH2 qMeOverMp qOne ∧
   isoVibEq qHalf wsqH2 qCv qMeOverMp qOne ∧
   isoRotEq qHalf qRe qBeH2 qMeOverMp qOne ∧
   qLt (qMul q1_100 q1_100) zpeH2Sq ∧
   qLt zpeH2Sq (qMul q101_10000 q101_10000) ∧
   366600 < 370000 ∧
   3700000000 < 10201 * 366600)

/-!
## E. the block cards

@block D.MO.2.1 | Weinbaum Overlap, Secular and Heitler-London Factor Shares | Definition | Math
@type op("S11"), op("S12"), op("Sgg"), op("Suu"), op("detS") : bb(Q)[i] -> bb(Q)[i] ; op("secP"), op("qHL") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("Hgg"), op("Huu") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("S11")(op("S0")) := 1 + op("S0")^2 ; op("S12")(op("S0")) := 2 op("S0") ; op("detS")(op("S0")) := op("S11")(op("S0"))^2 - op("S12")(op("S0"))^2 ; op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) := (op("H11") - op("S11")(op("S0")) op("E")) (op("H22") - op("S11")(op("S0")) op("E")) - (op("H12") - op("S12")(op("S0")) op("E"))^2 ; op("Sgg")(op("S0")) := 2 (1 + op("S0"))^2 ; op("Suu")(op("S0")) := 2 (1 - op("S0"))^2 ; op("Hgg")(op("H11"), op("H12"), op("H22")) := op("H11") + 2 op("H12") + op("H22") ; op("Huu")(op("H11"), op("H12"), op("H22")) := op("H11") - 2 op("H12") + op("H22") ; op("qHL")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) := op("S11")(op("S0")) op("E") op("detS")(op("S0")) - (op("S12")(op("S0"))^2 op("H11") + op("S11")(op("S0"))^2 op("H22") - 2 op("S11")(op("S0")) op("S12")(op("S0")) op("H12"))
@basis D.BT.1.1
@math The two-by-two Weinbaum basis has diagonal overlap one plus the overlap squared and off-diagonal overlap twice the overlap; its determinant is the diagonal square minus the off-diagonal square. The secular polynomial is the product of the two diagonal residuals minus the off-diagonal residual square. The symmetric and antisymmetric overlaps are twice one plus or one minus the overlap squared, and the symmetric and antisymmetric Hamiltonians are the diagonal sum plus or minus twice the off-diagonal element. The Heitler-London factor is the symmetrized overlap times the energy times the determinant minus the quadratic form of the squared off-diagonal and diagonal elements.
@phys Standard Math (Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the Weinbaum two-center secular equations are the standard variational singlet equations of the hydrogen molecule evaluated algebraically; the Weinbaum basis is the covalent-ionic singlet basis of the hydrogen molecule: the overlap determinant vanishes exactly at the united-atom singularity where the two centres coincide, and the symmetric and antisymmetric combinations carry the gerade and ungerade molecular orbitals.
@decl Qubiticks.MO2.S11
@decl Qubiticks.MO2.S12
@decl Qubiticks.MO2.detS
@decl Qubiticks.MO2.secP
@decl Qubiticks.MO2.Sgg
@decl Qubiticks.MO2.Suu
@decl Qubiticks.MO2.Hgg
@decl Qubiticks.MO2.Huu
@decl Qubiticks.MO2.qHL

@block T.MO.2.1 | Weinbaum Secular Collapse and Variational Domination | Theorem | Math
@stmt forall op("S0") : bb(Q)[i] ; op("detS")(op("S0")) = (1 - op("S0")^2)^2 ; forall op("S0") : bb(Q)[i] ; op("detS")(op("S0")) = (1 - op("S0"))^2 (1 + op("S0"))^2 ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = (op("Hgg")(op("H11"), op("H12"), op("H22")) - op("Sgg")(op("S0")) op("E")) (op("Huu")(op("H11"), op("H12"), op("H22")) - op("Suu")(op("S0")) op("E")) - (op("H11") - op("H22"))^2 ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("Sgg")(op("S0")) op("E") = op("Hgg")(op("H11"), op("H12"), op("H22")) ==> 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = - (op("H11") - op("H22"))^2 ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("Sgg")(op("S0")) op("E") = op("Hgg")(op("H11"), op("H12"), op("H22")) ==> not (op("H11") = op("H22")) ==> 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) < 0 ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("S11")(op("S0"))^2 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) + (op("S11")(op("S0")) op("H12") - op("S12")(op("S0")) op("H11"))^2 = (op("S11")(op("S0")) op("E") - op("H11")) op("qHL")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("S11")(op("S0")) op("E") = op("H11") ==> op("S11")(op("S0"))^2 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = - (op("S11")(op("S0")) op("H12") - op("S12")(op("S0")) op("H11"))^2
@basis D.MO.2.1, D.BT.1.1
@math The overlap determinant collapses universally to one minus the overlap squared, squared, and to the product of one minus the overlap squared and one plus the overlap squared; it vanishes exactly at the united-atom singularity of plus or minus one. The orthogonal transformed secular identity reads four times the Weinbaum secular polynomial equals the symmetric-antisymmetric residual product minus the squared diagonal excess. The pure molecular orbital domination assumes the symmetric overlap times the energy equals the symmetric Hamiltonian and concludes that four times the secular polynomial is minus the squared diagonal excess, strictly negative whenever the diagonal elements differ. The Heitler-London polynomial certificate reads the squared symmetric overlap times the secular polynomial plus the squared covalent determinant equals the symmetric residual times the Heitler-London factor, and under the covalent condition the secular polynomial is the negative squared covalent determinant.
@phys The secular collapse shows that the overlap determinant vanishes at the united atom, where the two-centre basis loses rank. The molecular-orbital domination is the variational upper bound of the symmetric solution, and the Heitler-London domination is the variational upper bound of the covalent solution, both strictly below the exact singlet energy.
@proof forall op("S0") : bb(Q)[i] ; op("detS")(op("S0")) = (1 - op("S0")^2)^2 ; forall op("S0") : bb(Q)[i] ; op("detS")(op("S0")) = (1 - op("S0"))^2 (1 + op("S0"))^2 | [D.MO.2.1, D.BT.1.1]
@proof forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = (op("Hgg")(op("H11"), op("H12"), op("H22")) - op("Sgg")(op("S0")) op("E")) (op("Huu")(op("H11"), op("H12"), op("H22")) - op("Suu")(op("S0")) op("E")) - (op("H11") - op("H22"))^2 | [D.MO.2.1, D.BT.1.1]
@proof forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("Sgg")(op("S0")) op("E") = op("Hgg")(op("H11"), op("H12"), op("H22")) ==> 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = - (op("H11") - op("H22"))^2 ; 4 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) < 0 | [D.MO.2.1, D.BT.1.1]
@proof forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("S11")(op("S0"))^2 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) + (op("S11")(op("S0")) op("H12") - op("S12")(op("S0")) op("H11"))^2 = (op("S11")(op("S0")) op("E") - op("H11")) op("qHL")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) ; forall op("S0"), op("H11"), op("H12"), op("H22"), op("E") : bb(Q)[i] ; op("S11")(op("S0")) op("E") = op("H11") ==> op("S11")(op("S0"))^2 op("secP")(op("S0"), op("H11"), op("H12"), op("H22"), op("E")) = - (op("S11")(op("S0")) op("H12") - op("S12")(op("S0")) op("H11"))^2 | [D.MO.2.1, D.BT.1.1]
@decl Qubiticks.MO2.MO2_weinbaum_singlet_secular_variational

@block D.MO.2.2 | United-Atom Numerators and the Dissociated Roots | Definition | Math
@type op("numL3"), op("numJ3") : bb(Q)[i] -> bb(Q)[i] ; op("q3_8"), op("q11_16") : bb(Q)[i]
@semantics op("q3_8") := 3/8 ; op("q11_16") := 11/16 ; op("numL3")(op("rho")) := (16 op("rho")^2 + 2 op("rho") + 5)(6 - 6 op("rho") + 3 op("rho")^2 - op("rho")^3) - (2 op("rho") + 5)(6 - 18 op("rho") + 27 op("rho")^2 - 27 op("rho")^3) ; op("numJ3")(op("rho")) := 72 - (3 - 6 op("rho") + 6 op("rho")^2 - 4 op("rho")^3)(24 + 33 op("rho") + 18 op("rho")^2 + 4 op("rho")^3)
@basis D.BT.1.1
@math The united-atom degree-three numerator of the hybrid integral is the first cubic factor times the second minus the linear factor times the capped cubic; the direct Coulomb numerator is seventy-two minus the product of the two cubic factors. The ionic root share is three eighths and the negative RHF error share is eleven sixteenths.
@phys The two numerators are the integer-cleared degree-three united-atom limits of the hybrid and Coulomb integrals of the two-centre singlet; their leading coefficients are the united-atom five-eighths share, and they fix the dissociated covalent and ionic roots.
@decl Qubiticks.MO2.q3_8
@decl Qubiticks.MO2.q11_16
@decl Qubiticks.MO2.numL3
@decl Qubiticks.MO2.numJ3

@block T.MO.2.2 | United-Atom Expansions and the Dissociated Closures | Theorem | Math
@stmt forall op("rho") : bb(Q)[i] ; op("numL3")(op("rho")) = 60 op("rho") - 14 op("rho")^3 + 100 op("rho")^4 - 16 op("rho")^5 ; forall op("rho") : bb(Q)[i] ; op("numJ3")(op("rho")) = 45 op("rho") - 6 op("rho")^3 + 48 op("rho")^4 + 48 op("rho")^5 + 16 op("rho")^6 ; forall op("E") : bb(Q)[i] ; op("secP")(0, -1, 0, -3/8, op("E")) = (-1 - op("E")) (-3/8 - op("E")) ; 60 times 8 = 5 times 96 ; 45 times 8 = 5 times 72 ; -1 + op("q5_8") = -3/8 ; (-1 + (-3/8))/2 = -11/16 ; -11/16 - (-1) = op("q5_16") ; 16 op("q5_16") = 5
@basis D.MO.2.2, D.AT.5.1, D.BT.1.1, T.BT.1.1
@math The united-atom hybrid numerator closes with zero constant pole, zero quadratic linear slope, and leading share sixty over ninety-six, which is five eighths; the Coulomb numerator closes with zero constant pole, zero quadratic linear slope, and leading share forty-five over seventy-two, which is five eighths. The dissociated-atom secular polynomial at overlap zero, diagonal minus one, off-diagonal zero and ionic diagonal minus three eighths factors as one minus the energy times three eighths minus the energy. The concrete closures read sixty times eight equals five times ninety-six, forty-five times eight equals five times seventy-two, minus one plus five eighths equals minus three eighths, minus one minus three eighths over two equals minus eleven sixteenths, and minus eleven sixteenths minus minus one equals five sixteenths, which is the shared five times sixteen equals five check against the atomic unit capacity.
@phys The united atom limit gives the helium-like singlet with leading five-eighths share, and the dissociated atoms give the covalent root minus one and the ionic root minus three eighths, so the restricted Hartree-Fock dissociation error is exactly five sixteenths, the committed atomic-unit five over the capacity.
@proof forall op("rho") : bb(Q)[i] ; op("numL3")(op("rho")) = 60 op("rho") - 14 op("rho")^3 + 100 op("rho")^4 - 16 op("rho")^5 ; forall op("rho") : bb(Q)[i] ; op("numJ3")(op("rho")) = 45 op("rho") - 6 op("rho")^3 + 48 op("rho")^4 + 48 op("rho")^5 + 16 op("rho")^6 | [D.MO.2.2, D.BT.1.1]
@proof forall op("E") : bb(Q)[i] ; op("secP")(0, -1, 0, -3/8, op("E")) = (-1 - op("E")) (-3/8 - op("E")) | [D.MO.2.1, D.MO.2.2, D.BT.1.1]
@proof 60 times 8 = 5 times 96 ; 45 times 8 = 5 times 72 ; -1 + op("q5_8") = -3/8 ; (-1 + (-3/8))/2 = -11/16 | [D.MO.2.2, D.AT.5.1, D.BT.1.1]
@proof -11/16 - (-1) = op("q5_16") ; 16 op("q5_16") = 5 | [D.MO.2.2, D.AT.5.1, T.BT.1.1]
@decl Qubiticks.MO2.MO2_united_atom_and_dissociation_closures

@block D.MO.2.3 | Isotopologue Locks and the Zero-Point Witness Shares | Definition | Math
@type op("isoRotEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("isoVibEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("zpeEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(P) ; op("muH2"), op("muHD"), op("muD2"), op("q3_4"), op("q1_100"), op("q101_10000"), op("qRe"), op("qCv"), op("qMeOverMp"), op("wsqH2"), op("zpeH2Sq"), op("qBeH2") : bb(Q)[i]
@semantics op("isoRotEq")(op("mu"), op("re"), op("Be"), op("me"), op("Ha")) <=> (2 op("mu") op("re")^2 op("Be") = op("me") op("Ha")) ; op("isoVibEq")(op("mu"), op("wsq"), op("cv"), op("me"), op("Ha")) <=> (op("mu") op("wsq") = op("cv") op("me") op("Ha")^2) ; op("zpeEq")(op("De"), op("D0"), op("wsq")) <=> (4 (op("De") - op("D0"))^2 = op("wsq")) ; op("muH2") := 1/2 ; op("muHD") := 2/3 ; op("muD2") := 1 ; op("q3_4") := 3/4 ; op("q1_100") := 1/100 ; op("q101_10000") := 101/10000 ; op("qRe") := 7/5 ; op("qCv") := 37/100 ; op("qMeOverMp") := 1/1833 ; op("wsqH2") := 37/91650 ; op("zpeH2Sq") := 37/366600 ; op("qBeH2") := 25/89817
@basis D.BT.1.1
@math The rotational isotopologue lock is twice the reduced mass times the squared bond length times the rotational constant equals the electron mass times the atomic unit. The vibrational isotopologue lock is the reduced mass times the squared vibrational energy equals the vibrational constant times the electron mass times the atomic unit squared. The zero-point dissociation lock is four times the squared dissociation-energy difference equals the squared vibrational energy. The reduced masses are one half, two thirds and one; the bond length seven fifths, the vibrational constant thirty-seven hundredths, the electron-proton mass ratio one over one thousand eight hundred thirty-three, the H2 squared vibrational energy thirty-seven over ninety-one thousand six hundred fifty, the H2 squared zero-point energy thirty-seven over three hundred sixty-six thousand six hundred, and the H2 rotational witness twenty-five over eighty-nine thousand eight hundred seventeen.
@phys The reduced masses carry the rotation and vibrational constants of H2, HD and D2 in the ratio four to three to two; the squared zero-point energy is one quarter of the squared vibrational energy, so the H2 zero-point squared is the ratio thirty-seven over three hundred sixty-six thousand six hundred.
@decl Qubiticks.MO2.isoRotEq
@decl Qubiticks.MO2.isoVibEq
@decl Qubiticks.MO2.zpeEq
@decl Qubiticks.MO2.q3_4
@decl Qubiticks.MO2.q1_100
@decl Qubiticks.MO2.q101_10000
@decl Qubiticks.MO2.qRe
@decl Qubiticks.MO2.qCv
@decl Qubiticks.MO2.qMeOverMp
@decl Qubiticks.MO2.muH2
@decl Qubiticks.MO2.muHD
@decl Qubiticks.MO2.muD2
@decl Qubiticks.MO2.wsqH2
@decl Qubiticks.MO2.zpeH2Sq
@decl Qubiticks.MO2.qBeH2

@block T.MO.2.3 | Isotopologue Lock and Zero-Point Dissociation Scaling | Theorem | Math
@stmt forall op("mu1"), op("mu2"), op("B1"), op("B2"), op("re"), op("me"), op("Ha") : bb(Q)[i] ; (op("isoRotEq")(op("mu1"), op("re"), op("B1"), op("me"), op("Ha")) and op("isoRotEq")(op("mu2"), op("re"), op("B2"), op("me"), op("Ha"))) ==> 2 op("re")^2 (op("mu1") op("B1") - op("mu2") op("B2")) = 0 ; forall op("mu1"), op("mu2"), op("w1sq"), op("w2sq"), op("cv"), op("me"), op("Ha") : bb(Q)[i] ; (op("isoVibEq")(op("mu1"), op("w1sq"), op("cv"), op("me"), op("Ha")) and op("isoVibEq")(op("mu2"), op("w2sq"), op("cv"), op("me"), op("Ha"))) ==> op("mu1") op("w1sq") = op("mu2") op("w2sq") ; forall op("mu1"), op("mu2"), op("w1sq"), op("w2sq"), op("De"), op("D01"), op("D02") : bb(Q)[i] ; (op("mu1") op("w1sq") = op("mu2") op("w2sq") and op("zpeEq")(op("De"), op("D01"), op("w1sq")) and op("zpeEq")(op("De"), op("D02"), op("w2sq"))) ==> op("mu1")(4 (op("De") - op("D01"))^2) = op("mu2")(4 (op("De") - op("D02"))^2) ; 4 op("muH2") = 2 ; 3 op("muHD") = 2 ; 2 op("muD2") = 2 ; op("muH2") < 3/4 < 1 ; 4 op("zpeH2Sq") = op("wsqH2") ; 4 91650 = 366600 ; op("vibScaleEq")(1, op("wsqH2"), op("qCv"), op("qMeOverMp"), 1) ; op("rotScaleEq")(1, op("qRe"), op("qBeH2"), op("qMeOverMp"), 1) ; op("isoVibEq")(1/2, op("wsqH2"), op("qCv"), op("qMeOverMp"), 1) ; op("isoRotEq")(1/2, op("qRe"), op("qBeH2"), op("qMeOverMp"), 1) ; (1/100)^2 < op("zpeH2Sq") < (101/10000)^2 ; 366600 < 370000 ; 3700000000 < 10201 366600
@basis D.MO.2.3, D.MO.1.2, T.MO.1.2, D.BT.1.1
@math The universal rotational isotopologue lock implies twice the squared bond length times the difference of the two reduced-mass-times-rotational products vanishes; the universal vibrational lock equates the two reduced-mass-times-squared-vibrational products; and the zero-point dissociation lock transfers the equality to the squared dissociation differences. The reduced masses close the exact four-to-three-to-two lock with two as the common value, and the squared zero-point ordering is one half below three quarters below one. The H2 squared zero-point witness closes four times thirty-seven over ninety-one thousand six hundred fifty equals thirty-seven over three hundred sixty-six thousand six hundred, and it satisfies the committed MO1 vibrational and rotational locks and their iso forms; the bracket one over ten thousand below the squared zero-point below one hundred one over ten thousand squared is cleared by three hundred sixty-six thousand six hundred below three hundred seventy thousand and by three billion seven hundred million below ten thousand two hundred one times three hundred sixty-six thousand six hundred.
@phys Standard Math (Weinbaum 1933, J. Chem. Phys. 1, 593; ref in docs/STANDARD_MATH_REFS.md): the isotopologue reduced-mass ratios and the zero-point dissociation benchmark are standard spectroscopic readouts evaluated on the corpus ladder; the reduced masses of H2, HD and D2 fix the rotational and vibrational constants in the exact four-to-three-to-two ratio, and the squared zero-point energy is one quarter of the squared vibrational energy. The bracketed H2 witness lies between the squared shares one hundredth and one hundred one ten-thousandths, so the zero-point energy lies between one hundredth and one hundred one ten-thousandths of the atomic unit. The benchmark shares r_e = 7/5 and c_vib = 37/100 used in the concrete isotopologue checks are independent external benchmark shares; the corpus-electron MO4 curves (T.MO.4.1, T.MO.4.3) certify the single-zeta Weinbaum CI minimum radius R* in (57/40, 713/500) = (1425/1000, 1426/1000) a0, about 2 percent above 7/5 and not containing it, and the harmonic force constant in (43/100, 47/100), about 21 percent above 37/100 and not containing it.
@proof forall op("mu1"), op("mu2"), op("B1"), op("B2"), op("re"), op("me"), op("Ha") : bb(Q)[i] ; (op("isoRotEq")(op("mu1"), op("re"), op("B1"), op("me"), op("Ha")) and op("isoRotEq")(op("mu2"), op("re"), op("B2"), op("me"), op("Ha"))) ==> 2 op("re")^2 (op("mu1") op("B1") - op("mu2") op("B2")) = 0 ; forall op("mu1"), op("mu2"), op("w1sq"), op("w2sq"), op("cv"), op("me"), op("Ha") : bb(Q)[i] ; (op("isoVibEq")(op("mu1"), op("w1sq"), op("cv"), op("me"), op("Ha")) and op("isoVibEq")(op("mu2"), op("w2sq"), op("cv"), op("me"), op("Ha"))) ==> op("mu1") op("w1sq") = op("mu2") op("w2sq") | [D.MO.2.3, D.BT.1.1]
@proof forall op("mu1"), op("mu2"), op("w1sq"), op("w2sq"), op("De"), op("D01"), op("D02") : bb(Q)[i] ; (op("mu1") op("w1sq") = op("mu2") op("w2sq") and op("zpeEq")(op("De"), op("D01"), op("w1sq")) and op("zpeEq")(op("De"), op("D02"), op("w2sq"))) ==> op("mu1")(4 (op("De") - op("D01"))^2) = op("mu2")(4 (op("De") - op("D02"))^2) | [D.MO.2.3, D.BT.1.1]
@proof 4 op("muH2") = 2 ; 3 op("muHD") = 2 ; 2 op("muD2") = 2 ; op("muH2") < 3/4 < 1 ; 4 op("zpeH2Sq") = op("wsqH2") ; 4 91650 = 366600 | [D.MO.2.3, D.BT.1.1]
@proof (1/100)^2 < op("zpeH2Sq") < (101/10000)^2 ; 366600 < 370000 ; 3700000000 < 10201 366600 | [D.MO.2.3, D.BT.1.1]
@decl Qubiticks.MO2.MO2_isotopologue_scaling_and_zpe_dissociation

-/

end MO2

end Qubiticks
