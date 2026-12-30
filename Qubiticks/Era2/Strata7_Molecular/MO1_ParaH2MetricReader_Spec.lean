import Qubiticks.Era0.Strata1_Qubitic.QB8_UnifiedRungRotation_Spec

/-!
Era 2 • Strata 7 (Molecular) — MO.1 — SPEC: the para-H₂ metric reader.

Three exact statements over the committed Gaussian pair algebra and the
rational shares: the para-H₂ closure with the zero-spin double-singlet seal
(§1), the Born–Oppenheimer three-tier hierarchy with the even-J quadrupole
ladder (§2), and the cleared stationary Kerr mass-shell with the pure
frame-dragging readout of the J = 2, M_J = ±2 doublet (§3).

Everything is exact rational arithmetic, division-free.  The seal statements
are closed decisions over the committed matrices (QB3 boosts, the swap
projectors, the pair identity); the hierarchy statements are symbolic
identity locks over `RatV3` closed by the reflective normaliser; the Kerr
statements are symbolic ring identities over `RatV3` closed by reflection
with the two hypothesis-bearing steps chained by congruence.  No statement
carries a measured value.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace MO1

open Qubiticks

/-! ## A. the para-H₂ constituent shares (D.MO.1.1) -/

/-- One sixth, the up-quark vector weight `1/6` of the valence closure. -/
def qSixth : RatV3 := ⟨1, 6, by decide⟩

/-- Three quarters, the cleared value of `tr4((Π_V − I_4/4)²)`. -/
def qThreeQuarter : RatV3 := ⟨3, 4, by decide⟩

/-- One twelfth, the cleared value of `tr4((Π_R/3 − I_4/4)²)`. -/
def qOneTwelfth : RatV3 := ⟨1, 12, by decide⟩

/-! ## B. the Born–Oppenheimer hierarchy and the rotational ladder (D.MO.1.2) -/

/-- The even-J rigid-rotor energy `E_rot(B_e, J) = B_e · J · (J + 1)`. -/
def Erot (Be J : RatV3) : RatV3 := qMul Be (qMul J (qAdd J qOne))

/-- The rotational scale lock `m_p · r_e² · B_e = m_e · H_a`. -/
def rotScaleEq (mp re Be me Ha : RatV3) : Prop :=
  qEq (qMul mp (qMul (qMul re re) Be)) (qMul me Ha)

/-- The vibrational scale lock `m_p · ħ²ω_e² = 2 c_vib m_e H_a²`. -/
def vibScaleEq (mp hw2 cv me Ha : RatV3) : Prop :=
  qEq (qMul mp hw2) (qMul (qMul (qOfInt 2) cv) (qMul me (qMul Ha Ha)))

/-- The hierarchy lock conclusion: `m_p ħ²ω_e² = m_p (2 c_vib r_e² B_e H_a)`,
the exact geometric-mean lock of the vibrational scale on the rotational
scale and the electronic scale. -/
def hierarchyLockEq (mp hw2 cv re Be Ha : RatV3) : Prop :=
  qEq (qMul mp hw2)
    (qMul mp (qMul (qMul (qMul (qOfInt 2) cv) (qMul re re)) (qMul Be Ha)))

/-- The quadrupole gap `S(2n) = E_rot(2n + 2) − E_rot(2n) = (8n + 6) B_e`. -/
def ladderGapEq (Be n : RatV3) : Prop :=
  qEq (qSub (Erot Be (qAdd (qMul (qOfInt 2) n) (qOfInt 2)))
            (Erot Be (qMul (qOfInt 2) n)))
    (qMul (qAdd (qMul (qOfInt 8) n) (qOfInt 6)) Be)

/-- The constant second difference of the even-J ladder: `8 B_e`. -/
def ladderSecondEq (Be n : RatV3) : Prop :=
  qEq
    (qSub
      (qSub (Erot Be (qAdd (qMul (qOfInt 2) n) (qOfInt 4)))
            (Erot Be (qAdd (qMul (qOfInt 2) n) (qOfInt 2))))
      (qSub (Erot Be (qAdd (qMul (qOfInt 2) n) (qOfInt 2)))
            (Erot Be (qMul (qOfInt 2) n))))
    (qMul (qOfInt 8) Be)

/-! ## C. the stationary Kerr readout (D.MO.1.3) -/

/-- The opposite-handedness doublet of the stationary energy:
`E_plus = w_D L + E_sym`, `E_minus = −w_D L + E_sym`. -/
def ePlus (wD L Esym : RatV3) : RatV3 := qAdd (qMul wD L) Esym

/-- The opposite-handedness doublet of the stationary energy (minus branch). -/
def eMinus (wD L Esym : RatV3) : RatV3 := qAdd (qNeg (qMul wD L)) Esym

/-- The cleared weak-field two-bracket energy
`E_2I_p(L) = 2 I_p M + I_p (M v² + 2 M Φ_N − M Φ_N²) + (L² + 2 I_p w_D L + I_p² w_D²)`. -/
def E2Ip (Ip M v2 PhiN wD L : RatV3) : RatV3 :=
  qAdd (qMul (qOfInt 2) (qMul Ip M))
    (qAdd (qMul Ip (qAdd (qMul M v2)
        (qAdd (qMul (qOfInt 2) (qMul M PhiN)) (qNeg (qMul M (qMul PhiN PhiN))))))
      (qAdd (qMul L L) (qAdd (qMul (qOfInt 2) (qMul Ip (qMul wD L)))
        (qMul (qMul Ip Ip) (qMul wD wD)))))

/-- The Kerr completion identity:
`(g_pp E + g_tp L_z)² − (g_tp² − g_tt g_pp) L_z² = g_pp (g_pp E² + 2 g_tp E L_z + g_tt L_z²)`. -/
def kerrCompletionEq (E Lz M pr2 gtt gtp gpp D : RatV3) : Prop :=
  qEq
    (qSub
      (qMul (qAdd (qMul gpp E) (qMul gtp Lz))
            (qAdd (qMul gpp E) (qMul gtp Lz)))
      (qMul (qSub (qMul gtp gtp) (qMul gtt gpp)) (qMul Lz Lz)))
    (qMul gpp
      (qAdd (qMul gpp (qMul E E))
        (qAdd (qMul (qOfInt 2) (qMul gtp (qMul E Lz))) (qMul gtt (qMul Lz Lz)))))

/-! ## D. the three statements -/

/-- The para-H₂ closure and the zero-spin double-singlet seal: exact
electric neutrality `2(+1) + 2(−1) = 0`, exact valence g_V neutrality
`4(1/6) + 2(−1/3) = 0` matching LP4, the exchange parity `A + Z = 2 + 2 = 4`
(even, so the composite boson), the annihilation of the vector share by each
boost `W_k Π_V = 0` for `k = 0, 1, 2`, the vanishing spin Casimir
`W_0² + W_1² + W_2² = 2 Π_R` with `(ΣW_k²) Π_V = 0`, and the four closed
trace seals `tr4(Π_V²) = 1`, `tr4(Π_R Π_V) = 0`,
`tr4((Π_V − I_4/4)²) = 3/4`, `tr4((Π_R/3 − I_4/4)²) = 1/12`. -/
def ParaH2_closure_and_double_singlet_seal_stmt : Prop :=
  qEq (qAdd (qMul (qOfInt 2) qOne) (qMul (qOfInt 2) (qNeg qOne))) qZero ∧
  qEq (qAdd (qMul (qOfInt 4) qSixth) (qMul (qOfInt 2) (qNeg qThird))) qZero ∧
  (2 + 2 = 4) ∧
  mEq (mMul (QB3.Wv 0) PiV) (mZero 4) ∧
  mEq (mMul (QB3.Wv 1) PiV) (mZero 4) ∧
  mEq (mMul (QB3.Wv 2) PiV) (mZero 4) ∧
  mEq (mAdd (mAdd (mMul (QB3.Wv 0) (QB3.Wv 0))
        (mMul (QB3.Wv 1) (QB3.Wv 1)))
      (mMul (QB3.Wv 2) (QB3.Wv 2)))
    (mScale (gOfRat qTwo) PiR) ∧
  mEq (mMul (mAdd (mAdd (mMul (QB3.Wv 0) (QB3.Wv 0))
          (mMul (QB3.Wv 1) (QB3.Wv 1)))
        (mMul (QB3.Wv 2) (QB3.Wv 2)))
      PiV) (mZero 4) ∧
  gEq (tr4 (mMul PiV PiV)) (gOfRat qOne) ∧
  gEq (tr4 (mMul PiR PiV)) gZero ∧
  gEq (tr4 (mMul (mSub PiV (mScale (gOfRat qQuarter) I4))
                  (mSub PiV (mScale (gOfRat qQuarter) I4))))
    (gOfRat qThreeQuarter) ∧
  gEq (tr4 (mMul (mSub (mScale (gOfRat qThird) PiR) (mScale (gOfRat qQuarter) I4))
                  (mSub (mScale (gOfRat qThird) PiR) (mScale (gOfRat qQuarter) I4))))
    (gOfRat qOneTwelfth)

/-- The Born–Oppenheimer three-tier hierarchy and the even-J quadrupole
ladder: the scale-lock implication closing the vibrational scale on the
geometric mean of the rotational and electronic scales, the universal
quadrupole gap `(8n + 6) B_e` and its constant second difference `8 B_e`,
the integer ladder `0, 6, 20, 42` at `J = 0, 2, 4, 6` and `2, 12, 30` at
`J = 1, 3, 5` with the exact ratio `3(12 − 2) = 5(6 − 0)`, and the rational
separation bounds `25·3500 < 1833·49` (`B_e/H_a < 1/3500`) and
`37·2400 < 91650` (`(ħω_e/H_a)² < 1/2400`). -/
def ParaH2_three_tier_hierarchy_and_quadrupole_ladder_stmt : Prop :=
  (∀ (mp hw2 cv re Be me Ha : RatV3),
    rotScaleEq mp re Be me Ha → vibScaleEq mp hw2 cv me Ha →
      hierarchyLockEq mp hw2 cv re Be Ha) ∧
  (∀ (Be n : RatV3), ladderGapEq Be n) ∧
  (∀ (Be n : RatV3), ladderSecondEq Be n) ∧
  (0 * 1 = 0 ∧ 2 * 3 = 6 ∧ 4 * 5 = 20 ∧ 6 * 7 = 42) ∧
  (1 * 2 = 2 ∧ 3 * 4 = 12 ∧ 5 * 6 = 30) ∧
  (3 * (12 - 2) = 5 * (6 - 0)) ∧
  (25 * 3500 < 1833 * 49) ∧
  (37 * 2400 < 91650)

/-- The stationary Kerr mass-shell and the drag readout: the universal
completion identity, the cleared mass-shell implication
`(g_pp E + g_tp L_z)² = D (g_pp (M² + p_r²) + L_z²)`, the
opposite-handedness doublet laws with the `L = 2` specialization
`E_plus − E_minus = 4 w_D`, and the two-bracket energy laws
`E_2I_p(L) − E_2I_p(−L) = 4 I_p w_D L` and
`E_2I_p(L) + E_2I_p(−L) − 2 E_2I_p(0) = 2 L²` with their `L = 2` values
`8 I_p w_D` and `8`. -/
def ParaH2_kerr_stationary_mass_shell_and_drag_readout_stmt : Prop :=
  (∀ (E Lz M pr2 gtt gtp gpp D : RatV3), kerrCompletionEq E Lz M pr2 gtt gtp gpp D) ∧
  (∀ (E Lz M pr2 gtt gtp gpp D : RatV3),
    qEq D (qSub (qMul gtp gtp) (qMul gtt gpp)) →
    qEq (qAdd (qMul gpp (qMul E E))
          (qAdd (qMul (qOfInt 2) (qMul gtp (qMul E Lz))) (qMul gtt (qMul Lz Lz))))
        (qMul D (qAdd (qMul M M) pr2)) →
    qEq (qMul (qAdd (qMul gpp E) (qMul gtp Lz))
              (qAdd (qMul gpp E) (qMul gtp Lz)))
      (qMul D (qAdd (qMul gpp (qAdd (qMul M M) pr2)) (qMul Lz Lz)))) ∧
  (∀ (wD L Esym : RatV3),
    qEq (qSub (ePlus wD L Esym) (eMinus wD L Esym)) (qMul (qOfInt 2) (qMul wD L)) ∧
    qEq (qAdd (ePlus wD L Esym) (eMinus wD L Esym)) (qMul (qOfInt 2) Esym) ∧
    qEq (qMul (ePlus wD L Esym) (eMinus wD L Esym))
      (qSub (qMul Esym Esym) (qMul (qMul wD wD) (qMul L L))) ∧
    qEq (qSub (ePlus wD (qOfInt 2) Esym) (eMinus wD (qOfInt 2) Esym))
      (qMul (qOfInt 4) wD)) ∧
  (∀ (Ip M v2 PhiN wD L : RatV3),
    qEq (qSub (E2Ip Ip M v2 PhiN wD L) (E2Ip Ip M v2 PhiN wD (qNeg L)))
      (qMul (qOfInt 4) (qMul Ip (qMul wD L))) ∧
    qEq (qSub (qAdd (E2Ip Ip M v2 PhiN wD L) (E2Ip Ip M v2 PhiN wD (qNeg L)))
          (qMul (qOfInt 2) (E2Ip Ip M v2 PhiN wD qZero)))
      (qMul (qOfInt 2) (qMul L L))) ∧
  (∀ (Ip M v2 PhiN wD : RatV3),
    qEq (qSub (E2Ip Ip M v2 PhiN wD (qOfInt 2))
              (E2Ip Ip M v2 PhiN wD (qNeg (qOfInt 2))))
      (qMul (qOfInt 8) (qMul Ip wD)) ∧
    qEq (qSub (qAdd (E2Ip Ip M v2 PhiN wD (qOfInt 2))
                    (E2Ip Ip M v2 PhiN wD (qNeg (qOfInt 2))))
          (qMul (qOfInt 2) (E2Ip Ip M v2 PhiN wD qZero)))
      (qOfInt 8))

/-! ## E. the block cards

@block D.MO.1.1 | Para-H2 Constituent Shares | Definition | Math
@type op("qSixth"), op("qThreeQuarter"), op("qOneTwelfth") : bb(Q)[i]
@semantics op("qSixth") := 1/6 ; op("qThreeQuarter") := 3/4 ; op("qOneTwelfth") := 1/12
@basis D.BT.1.1
@math One sixth, three quarters and one twelfth as exact rational shares: the up-quark vector weight of the valence closure, the cleared value of the vector-minus-quarter trace square, and the cleared value of the projector-thirds-minus-quarter trace square.
@phys The three rational constants the para-H2 seal statements close against: the valence g_V weight, and the two trace-square values of the double-singlet seal.
@decl Qubiticks.MO1.qSixth
@decl Qubiticks.MO1.qThreeQuarter
@decl Qubiticks.MO1.qOneTwelfth

@block T.MO.1.1 | Para-H2 Closure and the Double-Singlet Seal | Theorem | Math
@stmt 2 times 1 + 2 times (-1) = 0 ; 4 times 1/6 + 2 times (-1/3) = 0 ; 2 + 2 = 4 ; op("Wv")(0) op("PiV") = 0 ; op("Wv")(1) op("PiV") = 0 ; op("Wv")(2) op("PiV") = 0 ; op("Wv")(0)^2 + op("Wv")(1)^2 + op("Wv")(2)^2 = 2 op("PiR") ; (op("Wv")(0)^2 + op("Wv")(1)^2 + op("Wv")(2)^2) op("PiV") = 0 ; op("tr4")(op("PiV")^2) = 1 ; op("tr4")(op("PiR") op("PiV")) = 0 ; op("tr4")((op("PiV") - op("I4")/4)^2) = 3/4 ; op("tr4")((op("PiR")/3 - op("I4")/4)^2) = 1/12
@basis D.MO.1.1, D.BT.1.1, D.BT.3.3, D.BT.3.4, D.QB.3.1
@math The para-H2 closure is exact: two protons at plus one and two electrons at minus one give electric neutrality, four up quarks at one sixth and two down quarks at minus one third give valence g_V neutrality matching LP4, and the exchange parity A + Z is two plus two equals four, even, so the composite is a boson. The double-singlet seal on the four-by-four Gaussian pair algebra is exact: every boost W_k annihilates the antisymmetric vector share for k = 0, 1, 2; the spin Casimir W_0 squared plus W_1 squared plus W_2 squared equals twice the symmetric projector, and its product with the antisymmetric projector vanishes; and the four trace seals close exactly: the vector projector square traces to one, the symmetric-times-antisymmetric product traces to zero, the vector projector minus one quarter of the identity squares to three quarters, and one third of the symmetric projector minus one quarter of the identity squares to one twelfth.
@phys The closure is the exact quantum-number census of para-H2, two protons and two electrons; the seal annihilates the total electronic spin and the total nuclear spin, so the molecule carries zero magnetic dipole and zero hyperfine wobble.
@proof 2 times 1 + 2 times (-1) = 0 ; 4 times 1/6 + 2 times (-1/3) = 0 ; 2 + 2 = 4 | [D.MO.1.1, D.BT.1.1]
@proof op("Wv")(0) op("PiV") = 0 and op("Wv")(1) op("PiV") = 0 and op("Wv")(2) op("PiV") = 0 | [D.MO.1.1, D.BT.3.3, D.BT.3.4, D.QB.3.1]
@proof op("Wv")(0)^2 + op("Wv")(1)^2 + op("Wv")(2)^2 = 2 op("PiR") ; (op("Wv")(0)^2 + op("Wv")(1)^2 + op("Wv")(2)^2) op("PiV") = 0 | [D.MO.1.1, D.BT.3.3, D.BT.3.4, D.QB.3.1]
@proof op("tr4")(op("PiV")^2) = 1 ; op("tr4")(op("PiR") op("PiV")) = 0 ; op("tr4")((op("PiV") - op("I4")/4)^2) = 3/4 ; op("tr4")((op("PiR")/3 - op("I4")/4)^2) = 1/12 | [D.MO.1.1, D.BT.1.1, D.BT.3.3, D.BT.3.4]
@decl Qubiticks.MO1.ParaH2_closure_and_double_singlet_seal

@block D.MO.1.2 | Born-Oppenheimer Hierarchy and Rotational Ladder | Definition | Math
@type op("Erot") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("rotScaleEq"), op("vibScaleEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(B) ; op("hierarchyLockEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(B) ; op("ladderGapEq"), op("ladderSecondEq") : bb(Q)[i] times bb(Q)[i] -> bb(B)
@semantics op("Erot")(op("Be"), J) := op("Be") J (J + 1) ; op("rotScaleEq")(op("mp"), op("re"), op("Be"), op("me"), op("Ha")) <=> op("mp") op("re")^2 op("Be") = op("me") op("Ha") ; op("vibScaleEq")(op("mp"), op("hw2"), op("cv"), op("me"), op("Ha")) <=> op("mp") op("hw2") = 2 op("cv") op("me") op("Ha")^2 ; op("hierarchyLockEq")(op("mp"), op("hw2"), op("cv"), op("re"), op("Be"), op("Ha")) <=> op("mp") op("hw2") = op("mp")(2 op("cv") op("re")^2 op("Be") op("Ha")) ; op("ladderGapEq")(op("Be"), op("n")) <=> op("Erot")(op("Be"), 2 op("n") + 2) - op("Erot")(op("Be"), 2 op("n")) = (8 op("n") + 6) op("Be") ; op("ladderSecondEq")(op("Be"), op("n")) <=> (op("Erot")(op("Be"), 2 op("n") + 4) - op("Erot")(op("Be"), 2 op("n") + 2)) - (op("Erot")(op("Be"), 2 op("n") + 2) - op("Erot")(op("Be"), 2 op("n"))) = 8 op("Be")
@basis D.BT.1.1
@math The Born-Oppenheimer hierarchy is carried by three exact scale locks: the rotational scale B_e equals the electron-proton mass ratio times the atomic unit over the squared bond length, the vibrational scale squared equals twice the vibrational constant times the electron-proton mass ratio times the atomic unit squared, and the vibrational energy squared is locked to the geometric mean of the rotational and electronic scales through the very same bond length. The rotational ladder is the even-J rigid rotor E_rot of J equals B_e J(J + 1), whose quadrupole gap between J and J + 2 is (8n + 6) B_e and whose second difference is the constant 8 B_e.
@phys The molecular three-tier hierarchy and the para-H2 even-J quadrupole ladder are standard spectroscopic readouts evaluated on the corpus shares; the three-tier lock is the exact molecular hierarchy, electronic scale, vibrational scale, rotational scale, surviving without any square root; the ladder is the para-H2 even-J rotation spectrum whose pure rotational quadrupole lines are spaced by (8n + 6) B_e.
@decl Qubiticks.MO1.Erot
@decl Qubiticks.MO1.rotScaleEq
@decl Qubiticks.MO1.vibScaleEq
@decl Qubiticks.MO1.hierarchyLockEq
@decl Qubiticks.MO1.ladderGapEq
@decl Qubiticks.MO1.ladderSecondEq

@block T.MO.1.2 | Three-Tier Hierarchy and the Quadrupole Ladder | Theorem | Math
@stmt forall op("me"), op("mp"), op("cv"), op("re"), op("Be"), op("hw2"), op("Ha") : bb(Q)[i] ; (op("rotScaleEq")(op("mp"), op("re"), op("Be"), op("me"), op("Ha")) and op("vibScaleEq")(op("mp"), op("hw2"), op("cv"), op("me"), op("Ha"))) ==> op("hierarchyLockEq")(op("mp"), op("hw2"), op("cv"), op("re"), op("Be"), op("Ha")) ; forall op("Be"), op("n") : bb(Q)[i] ; op("ladderGapEq")(op("Be"), op("n")) ; forall op("Be"), op("n") : bb(Q)[i] ; op("ladderSecondEq")(op("Be"), op("n")) ; (0 times 1 = 0 and 2 times 3 = 6 and 4 times 5 = 20 and 6 times 7 = 42) ; (1 times 2 = 2 and 3 times 4 = 12 and 5 times 6 = 30) ; 3 times (12 - 2) = 5 times (6 - 0) ; 25 times 3500 < 1833 times 49 ; 37 times 2400 < 91650
@basis D.MO.1.2, D.BT.1.1
@math Universally over the seven symbolic shares, the two scale locks imply the hierarchy lock: the vibrational energy squared equals the proton mass times twice the vibrational constant times the squared bond length times the rotational scale times the atomic unit, the exact geometric-mean closure with no division. Universally over B_e and n, the quadrupole gap is (8n + 6) B_e and the second difference is the constant 8 B_e. The integer ladder closes by decision: J(J + 1) at J = 0, 2, 4, 6 is 0, 6, 20, 42, at J = 1, 3, 5 it is 2, 12, 30, and the exact ratio of the first odd gap to the first even gap is 5/3, witnessed by 3(12 - 2) = 5(6 - 0). The rational separation bounds close by decision: 25 times 3500 is below 1833 times 49, so B_e over H_a is below 1/3500, and 37 times 2400 is below 91650, so (ħω_e over H_a) squared is below 1/2400.
@phys The m_p/m_e = 1833, r_e = 7/5 and c_vib = 37/100 H2 benchmark shares and the measured para-H2 spectrum comparison are external benchmark and spectroscopic readouts evaluated on the corpus ladder; the three-tier lock fixes the vibrational scale on the exact geometric mean of the rotational and electronic scales; the ladder is the measured para-H2 quadrupole spectrum, and the two bounds are the rational separation of the rotational and vibrational scales from the atomic unit at the committed molecule. The benchmark shares r_e = 7/5 and c_vib = 37/100 used in the concrete checks are independent external benchmark shares; the corpus-electron MO4 curves (T.MO.4.1, T.MO.4.3) certify the single-zeta Weinbaum CI minimum radius R* in (57/40, 713/500) = (1425/1000, 1426/1000) a0, about 2 percent above 7/5 and not containing it, and the harmonic force constant in (43/100, 47/100), about 21 percent above 37/100 and not containing it.
@proof forall op("me"), op("mp"), op("cv"), op("re"), op("Be"), op("hw2"), op("Ha") : bb(Q)[i] ; op("rotScaleEq")(op("mp"), op("re"), op("Be"), op("me"), op("Ha")) and op("vibScaleEq")(op("mp"), op("hw2"), op("cv"), op("me"), op("Ha")) ==> op("hierarchyLockEq")(op("mp"), op("hw2"), op("cv"), op("re"), op("Be"), op("Ha")) | [D.MO.1.2, D.BT.1.1]
@proof forall op("Be"), op("n") : bb(Q)[i] ; op("ladderGapEq")(op("Be"), op("n")) | [D.MO.1.2]
@proof forall op("Be"), op("n") : bb(Q)[i] ; op("ladderSecondEq")(op("Be"), op("n")) | [D.MO.1.2]
@proof 0 times 1 = 0 ; 2 times 3 = 6 ; 4 times 5 = 20 ; 6 times 7 = 42 ; 1 times 2 = 2 ; 3 times 4 = 12 ; 5 times 6 = 30 ; 3 times (12 - 2) = 5 times (6 - 0) | [D.MO.1.2, D.BT.1.1]
@proof 25 times 3500 < 1833 times 49 ; 37 times 2400 < 91650 | [D.MO.1.2, D.BT.1.1]
@decl Qubiticks.MO1.ParaH2_three_tier_hierarchy_and_quadrupole_ladder

@block D.MO.1.3 | Stationary Kerr Mass-Shell and Drag Readout | Definition | Math
@type op("ePlus"), op("eMinus") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("E2Ip") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("kerrCompletionEq") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(B)
@semantics op("ePlus")(op("wD"), L, op("Esym")) := op("wD") L + op("Esym") ; op("eMinus")(op("wD"), L, op("Esym")) := -op("wD") L + op("Esym") ; op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L) := 2 op("Ip") M + op("Ip")(M op("v2") + 2 M op("PhiN") - M op("PhiN")^2) + (L^2 + 2 op("Ip") op("wD") L + op("Ip")^2 op("wD")^2) ; op("kerrCompletionEq")(E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D) <=> (op("gpp") E + op("gtp") op("Lz"))^2 - (op("gtp")^2 - op("gtt") op("gpp")) op("Lz")^2 = op("gpp")(op("gpp") E^2 + 2 op("gtp") E op("Lz") + op("gtt") op("Lz")^2)
@basis D.BT.1.1
@math The stationary Kerr readout is carried by four exact objects. The opposite-handedness doublet E_plus equals w_D L plus the symmetric energy and E_minus equals minus w_D L plus the symmetric energy. The cleared weak-field two-bracket energy E_2I_p of L is the rest-mass bracket, the radial-stretch-redshift bracket and the rotational-drag bracket: 2 I_p M plus I_p times M v squared plus 2 M Phi_N minus M Phi_N squared, plus L squared plus 2 I_p w_D L plus I_p squared w_D squared. The completion identity rewrites the squared covariant momentum minus the squared cross term into g_pp times the three-term stationary shell.
@phys The doublet is the J = 2, M_J = plus-minus 2 pair of the para-H2 rotor; the two-bracket energy splits the weak-field Hamiltonian into the invariant rest and stretch parts and the pure rotational and drag parts.
@decl Qubiticks.MO1.ePlus
@decl Qubiticks.MO1.eMinus
@decl Qubiticks.MO1.E2Ip
@decl Qubiticks.MO1.kerrCompletionEq

@block T.MO.1.3 | Stationary Kerr Mass-Shell and Drag Readout | Theorem | Math
@stmt forall E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D : bb(Q)[i] ; op("kerrCompletionEq")(E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D) ; forall E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D : bb(Q)[i] ; ((D = op("gtp")^2 - op("gtt") op("gpp")) and (op("gpp") E^2 + 2 op("gtp") E op("Lz") + op("gtt") op("Lz")^2 = D(M^2 + op("pr2")))) ==> (op("gpp") E + op("gtp") op("Lz"))^2 = D(op("gpp")(M^2 + op("pr2")) + op("Lz")^2) ; forall op("wD"), L, op("Esym") : bb(Q)[i] ; (op("ePlus")(op("wD"), L, op("Esym")) - op("eMinus")(op("wD"), L, op("Esym")) = 2 op("wD") L and op("ePlus")(op("wD"), L, op("Esym")) + op("eMinus")(op("wD"), L, op("Esym")) = 2 op("Esym") and op("ePlus")(op("wD"), L, op("Esym")) op("eMinus")(op("wD"), L, op("Esym")) = op("Esym")^2 - op("wD")^2 L^2 and op("ePlus")(op("wD"), 2, op("Esym")) - op("eMinus")(op("wD"), 2, op("Esym")) = 4 op("wD")) ; forall op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L : bb(Q)[i] ; (op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L) - op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -L) = 4 op("Ip") op("wD") L and op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L) + op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -L) - 2 op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 0) = 2 L^2) ; forall op("Ip"), M, op("v2"), op("PhiN"), op("wD") : bb(Q)[i] ; (op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 2) - op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -2) = 8 op("Ip") op("wD") and op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 2) + op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -2) - 2 op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 0) = 8)
@basis D.MO.1.3, D.BT.1.1
@math The completion identity holds universally over the eight shares. With D equal to g_tp squared minus g_tt g_pp and the cleared stationary mass-shell, the squared covariant momentum collapses to D times g_pp times M squared plus p_r squared plus L_z squared, the exact stationary shell in cleared form. The doublet laws hold universally: E_plus minus E_minus is 2 w_D L, E_plus plus E_minus is 2 E_sym, E_plus times E_minus is E_sym squared minus w_D squared L squared, and at L = 2 the splitting is 4 w_D. The two-bracket energy laws hold universally: E_2I_p of L minus E_2I_p of minus L is 4 I_p w_D L, canceling the rest mass, radial stretch, redshift and centrifugal terms identically and isolating the pure Kerr drag, and E_2I_p of L plus E_2I_p of minus L minus twice E_2I_p of zero is 2 L squared, isolating the pure rotational inertia. At L = 2 the drag value is 8 I_p w_D and the inertia value is 8.
@phys The mass-shell is the stationary Kerr dispersion in cleared form; the doublet and two-bracket laws extract the frame-dragging coefficient and the rotational inertia of the J = 2 para-H2 rotor with every other contribution canceled identically.
@proof forall E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D : bb(Q)[i] ; op("kerrCompletionEq")(E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D) | [D.MO.1.3, D.BT.1.1]
@proof forall E, op("Lz"), M, op("pr2"), op("gtt"), op("gtp"), op("gpp"), D : bb(Q)[i] ; (D = op("gtp")^2 - op("gtt") op("gpp")) and (op("gpp") E^2 + 2 op("gtp") E op("Lz") + op("gtt") op("Lz")^2 = D(M^2 + op("pr2"))) ==> (op("gpp") E + op("gtp") op("Lz"))^2 = D(op("gpp")(M^2 + op("pr2")) + op("Lz")^2) | [D.MO.1.3, D.BT.1.1]
@proof forall op("wD"), L, op("Esym") : bb(Q)[i] ; op("ePlus")(op("wD"), L, op("Esym")) - op("eMinus")(op("wD"), L, op("Esym")) = 2 op("wD") L ; op("ePlus")(op("wD"), L, op("Esym")) + op("eMinus")(op("wD"), L, op("Esym")) = 2 op("Esym") ; op("ePlus")(op("wD"), L, op("Esym")) op("eMinus")(op("wD"), L, op("Esym")) = op("Esym")^2 - op("wD")^2 L^2 ; op("ePlus")(op("wD"), 2, op("Esym")) - op("eMinus")(op("wD"), 2, op("Esym")) = 4 op("wD") | [D.MO.1.3, D.BT.1.1]
@proof forall op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L : bb(Q)[i] ; op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L) - op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -L) = 4 op("Ip") op("wD") L ; op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), L) + op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -L) - 2 op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 0) = 2 L^2 | [D.MO.1.3, D.BT.1.1]
@proof op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 2) - op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -2) = 8 op("Ip") op("wD") ; op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 2) + op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), -2) - 2 op("E2Ip")(op("Ip"), M, op("v2"), op("PhiN"), op("wD"), 0) = 8 | [D.MO.1.3, D.BT.1.1]
@decl Qubiticks.MO1.ParaH2_kerr_stationary_mass_shell_and_drag_readout
-/

end MO1

end Qubiticks