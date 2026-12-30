import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 4 (Hadronic) — HD.4 — SPEC: the quark floor and the
Goldstone identities.

The bottom capacity and the unified cleared LP3+LP5 rung shifts; the
chiral leakage, the Goldstone mass identities and the generation-indexed
GMO sum rule; the constituent spin averages of the heavy-light system,
the one-loop QCD beta function and the hadronic pole counts.

Everything is exact integer, rational or natural-number arithmetic.
The symbolic identities are stated division-free over the exact
rational shares; no measured value, no real, no float and no choice
principle enters.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace HD4

open Qubiticks

/-! ## A. the bottom capacity and the unified cleared shifts -/

/-- The unified rung-shift denominator `2 N_c (k+1)`. -/
def shiftDen (nc kp1 : Nat) : Int := 2 * (nc : Int) * (kp1 : Int)

/-- The cleared unified shift at coupling share `gV`: the denominator
times the negated coupling, `-g_V` cleared by `2 N_c (k+1)`. -/
def unifiedShiftCleared (gV : RatV3) (nc kp1 : Nat) : RatV3 :=
  qMul (qOfInt (shiftDen nc kp1)) (qNeg gV)

/-- The bottom capacity `24² = 36 · 16`, the two `6/7` weightings
`(6/7)(1/96) = 1/112` and `(6/7)(4/3) = 8/7` with their cleared forms,
and the four cleared unified shifts `−1/2`, `0`, `1/3`, `−1/6`. -/
def HD4_bottom_capacity_and_unified_shifts_stmt : Prop :=
  (24 * 24 = 36 * 16) ∧
  qEq (qMul (⟨6, 7, by decide⟩ : RatV3) (⟨1, 96, by decide⟩ : RatV3))
      (⟨1, 112, by decide⟩ : RatV3) ∧
  (6 * 112 = 7 * 96) ∧
  qEq (qMul (⟨6, 7, by decide⟩ : RatV3) (⟨4, 3, by decide⟩ : RatV3))
      (⟨8, 7, by decide⟩ : RatV3) ∧
  qEq (unifiedShiftCleared (⟨1, 16, by decide⟩ : RatV3) 1 4)
      (qNeg (⟨1, 2, by decide⟩ : RatV3)) ∧
  qEq (unifiedShiftCleared qZero 2 6) qZero ∧
  qEq (unifiedShiftCleared (qNeg (⟨1, 108, by decide⟩ : RatV3)) 3 6)
      (⟨1, 3, by decide⟩ : RatV3) ∧
  qEq (unifiedShiftCleared (⟨1, 252, by decide⟩ : RatV3) 3 7)
      (qNeg (⟨1, 6, by decide⟩ : RatV3))

/-! ## B. the chiral leakage, the Goldstone masses and the GMO rule -/

/-- The bare pion mass square `4(e_u + e_d)M²`. -/
def mPi (eu ed M : RatV3) : RatV3 :=
  qMul (qOfInt 4) (qMul (qAdd eu ed) (qMul M M))

/-- The bare charged-kaon mass square `4(e_u + e_s)M²`. -/
def mKp (eu es M : RatV3) : RatV3 :=
  qMul (qOfInt 4) (qMul (qAdd eu es) (qMul M M))

/-- The bare neutral-kaon mass square `4(e_d + e_s)M²`. -/
def mK0 (ed es M : RatV3) : RatV3 :=
  qMul (qOfInt 4) (qMul (qAdd ed es) (qMul M M))

/-- The thrice-squared eta mass `4(e_u + e_d + 4e_s)M²`. -/
def mEta (eu ed es M : RatV3) : RatV3 :=
  qMul (qOfInt 4) (qMul (qAdd (qAdd eu ed) (qMul (qOfInt 4) es)) (qMul M M))

/-- The bare GMO sum rule, the kaon splitting, the vanishing of the pion
mass at vanishing up- and down-leakage, and the generation-indexed GMO
sum rule under the substitutions `e_u ↦ e_u w_2`, `e_d ↦ e_d w_2`,
`e_s ↦ e_s w_1`. -/
def HD4_chiral_leakage_goldstone_and_gmo_stmt : Prop :=
  (∀ eu ed es M : RatV3,
    qEq (qSub (qMul (qOfInt 2) (qAdd (mKp eu es M) (mK0 ed es M)))
          (mPi eu ed M))
        (mEta eu ed es M)) ∧
  (∀ eu ed es M : RatV3,
    qEq (qSub (mK0 ed es M) (mKp eu es M))
        (qMul (qOfInt 4) (qMul (qSub ed eu) (qMul M M)))) ∧
  (∀ eu ed es M : RatV3,
    qEq eu qZero → qEq ed qZero → qEq (mPi eu ed M) qZero) ∧
  (∀ eu ed es M w1 w2 : RatV3,
    qEq (qSub (qMul (qOfInt 2)
          (qAdd (mKp (qMul eu w2) (qMul es w1) M)
            (mK0 (qMul ed w2) (qMul es w1) M)))
          (mPi (qMul eu w2) (qMul ed w2) M))
        (mEta (qMul eu w2) (qMul ed w2) (qMul es w1) M))

/-! ## C. the constituent spin averages, the HQET beta and the poles -/

/-- The spin-average coupling `a_B = m_{qB}/8`. -/
def aB (mqB : RatV3) : RatV3 := qMul mqB (⟨1, 8, by decide⟩ : RatV3)

/-- The nucleon constituent mass `m_N = 3 m_{qB} − 4 a_B`. -/
def mN (mqB : RatV3) : RatV3 :=
  qSub (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB))

/-- The delta constituent mass `m_Δ = 3 m_{qB} + 4 a_B`. -/
def mDel (mqB : RatV3) : RatV3 :=
  qAdd (qMul (qOfInt 3) mqB) (qMul (qOfInt 4) (aB mqB))

/-- The one-loop QCD beta coefficient `beta_0(n_f) = (33 − 2 n_f)/3`. -/
def beta0 (n : Nat) : RatV3 := ⟨(33 : Int) - 2 * (n : Int), 3, by decide⟩

/-- The universal constituent spin averages, the one-loop beta values at
`n_f = 3, 4, 5, 6`, the `25 · (−6/25) = −6` clearing, and the three
hadronic pole counts. -/
def HD4_constituent_spin_averages_and_hqet_beta_stmt : Prop :=
  (∀ mqB mqM aM : RatV3,
    qEq (qMul (qOfInt 5) (mDel mqB)) (qMul (qOfInt 7) (mN mqB)) ∧
    qEq (qSub (mDel mqB) (mN mqB)) mqB ∧
    qEq (qAdd (mDel mqB) (mN mqB)) (qMul (qOfInt 6) mqB) ∧
    qEq (qAdd (qMul (qOfInt 3) (qAdd (qMul (qOfInt 2) mqM) aM))
          (qSub (qMul (qOfInt 2) mqM) (qMul (qOfInt 3) aM)))
        (qMul (qOfInt 8) mqM)) ∧
  (qEq (beta0 3) (qOfInt 9) ∧
   qEq (beta0 4) (⟨25, 3, by decide⟩ : RatV3) ∧
   qEq (beta0 5) (⟨23, 3, by decide⟩ : RatV3) ∧
   qEq (beta0 6) (qOfInt 7) ∧
   qEq (qMul (qOfInt 25) (qNeg (⟨6, 25, by decide⟩ : RatV3)))
       (qNeg (qOfInt 6))) ∧
  (1280 = 5 * 16 * 16 ∧ 960 = 15 * 64 ∧ 1280 * 3 = 960 * 4)

/-! ## D. the block cards

@block D.HD.4.1 | Bottom Capacity and the Unified Cleared Shifts | Definition | Math
@type op("shiftDen") : bb(N) times bb(N) -> bb(Z) ; op("unifiedShiftCleared") : bb(Q)[i] times bb(N) times bb(N) -> bb(Q)[i]
@semantics op("shiftDen")(n_c, k + 1) := 2 n_c (k + 1) ; op("unifiedShiftCleared")(g_V, n_c, k + 1) := op("shiftDen")(n_c, k + 1) (-g_V)
@basis D.HD.0.1, D.LP.3.1, D.LP.5.1, D.BT.1.1
@math The unified rung shift is the coupling share negated and cleared by the denominator two times the colour number times the rung index plus one. The bottom capacity is the square of twenty-four, and the two six-sevenths weightings are the exact rational shares of the leptonic ladder.
@phys The cleared shifts are the exact hadronic counterparts of the leptonic rung shifts, with no division and no measured value; the bottom capacity anchors the rung-three quark sector.
@decl Qubiticks.HD4.shiftDen
@decl Qubiticks.HD4.unifiedShiftCleared

@block T.HD.4.1 | Bottom Capacity and Unified Shifts | Theorem | Math
@stmt 24^2 = 36 times 16 ; 6/7 times 1/96 = 1/112 ; 6 times 112 = 7 times 96 ; 6/7 times 4/3 = 8/7 ; op("unifiedShiftCleared")(1/16, 1, 4) = -1/2 ; op("unifiedShiftCleared")(0, 2, 6) = 0 ; op("unifiedShiftCleared")(-1/108, 3, 6) = 1/3 ; op("unifiedShiftCleared")(1/252, 3, 7) = -1/6
@basis D.HD.4.1, D.LP.5.1, D.BT.1.1
@math The bottom capacity closes as the square of twenty-four equal to thirty-six times sixteen. The two six-sevenths weightings are one one hundred twelfth and eight sevenths, the first with its cleared form six times one hundred twelve equal to seven times ninety-six. The four cleared unified shifts are minus one half, zero, one third and minus one sixth.
@phys The unified shifts carry the leptonic rung structure into the hadronic sector exactly, and the bottom capacity is the integer anchor of the rung-three quark floor.
@proof 24^2 = 36 times 16 ; 6 times 112 = 7 times 96 | [D.HD.4.1]
@proof 6/7 times 1/96 = 1/112 ; 6/7 times 4/3 = 8/7 | [D.HD.4.1, D.BT.1.1]
@proof op("unifiedShiftCleared")(1/16, 1, 4) = -1/2 ; op("unifiedShiftCleared")(0, 2, 6) = 0 | [D.HD.4.1, D.LP.5.1]
@proof op("unifiedShiftCleared")(-1/108, 3, 6) = 1/3 ; op("unifiedShiftCleared")(1/252, 3, 7) = -1/6 | [D.HD.4.1, D.LP.3.1]
@decl Qubiticks.HD4.HD4_bottom_capacity_and_unified_shifts

@block D.HD.4.2 | Chiral Leakage, Goldstone Masses and the GMO Identity | Definition | Math
@type op("mPi"), op("mKp"), op("mK0") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("mEta") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("mPi")(e_u, e_d, M) := 4 (e_u + e_d) M^2 ; op("mKp")(e_u, e_s, M) := 4 (e_u + e_s) M^2 ; op("mK0")(e_d, e_s, M) := 4 (e_d + e_s) M^2 ; op("mEta")(e_u, e_d, e_s, M) := 4 (e_u + e_d + 4 e_s) M^2
@basis D.HD.0.1, D.HD.3.1, D.BT.1.1
@math The four Goldstone mass squares are the exact quadratic forms of the three chiral leakage shares against the common constituent mass. The pion mass is the up-down pair, the two kaons are the up-strange and down-strange pairs, and the eta is the up-down pair with four times the strange share.
@phys Standard Math (standard chiral Goldstone and GMO mass relations; ref in docs/STANDARD_MATH_REFS.md): the chiral Goldstone mass-squared template is a standard chiral-symmetry readout evaluated algebraically on the corpus shares; the chiral leakage shares weight the Goldstone masses; the GMO identity is the exact sum rule of the pseudoscalar octet, and the generation-indexed form carries the family weights.
@decl Qubiticks.HD4.mPi
@decl Qubiticks.HD4.mKp
@decl Qubiticks.HD4.mK0
@decl Qubiticks.HD4.mEta

@block T.HD.4.2 | Chiral Leakage and the GMO Sum Rule | Theorem | Math
@stmt forall e_u, e_d, e_s, M : bb(Q)[i] ; 2 (op("mKp")(e_u, e_s, M) + op("mK0")(e_d, e_s, M)) - op("mPi")(e_u, e_d, M) = op("mEta")(e_u, e_d, e_s, M) ; forall e_u, e_d, e_s, M : bb(Q)[i] ; op("mK0")(e_d, e_s, M) - op("mKp")(e_u, e_s, M) = 4 (e_d - e_u) M^2 ; forall e_u, e_d, e_s, M : bb(Q)[i] ; (e_u = 0 and e_d = 0) ==> (op("mPi")(e_u, e_d, M) = 0) ; forall e_u, e_d, e_s, M, w_1, w_2 : bb(Q)[i] ; 2 (op("mKp")(e_u w_2, e_s w_1, M) + op("mK0")(e_d w_2, e_s w_1, M)) - op("mPi")(e_u w_2, e_d w_2, M) = op("mEta")(e_u w_2, e_d w_2, e_s w_1, M)
@basis D.HD.4.2, D.HD.3.1, D.BT.1.1
@math Twice the kaon pair minus the pion mass is the thrice-squared eta mass, for every leakage share; the kaon splitting is four times the up-down difference against the squared constituent mass; the pion mass vanishes at vanishing up- and down-leakage; and the same sum rule survives the generation-indexed substitution of the family weights.
@phys Standard Math (standard chiral Goldstone and GMO mass relations; ref in docs/STANDARD_MATH_REFS.md): the chiral Goldstone mass-squared template and the GMO sum rule are standard chiral-symmetry readouts evaluated algebraically on the corpus shares; the GMO identity is the exact mass relation of the pseudoscalar octet; the kaon splitting is the chiral leakage difference, and the generation-indexed form shows the rule is weight-independent.
@proof forall e_u, e_d, e_s, M : bb(Q)[i] ; 2 (op("mKp")(e_u, e_s, M) + op("mK0")(e_d, e_s, M)) - op("mPi")(e_u, e_d, M) = op("mEta")(e_u, e_d, e_s, M) | [D.HD.4.2]
@proof forall e_u, e_d, e_s, M : bb(Q)[i] ; op("mK0")(e_d, e_s, M) - op("mKp")(e_u, e_s, M) = 4 (e_d - e_u) M^2 | [D.HD.4.2, D.HD.3.1]
@proof forall e_u, e_d, e_s, M : bb(Q)[i] ; (e_u = 0 and e_d = 0) ==> (op("mPi")(e_u, e_d, M) = 0) | [D.HD.4.2, D.HD.0.1]
@proof forall e_u, e_d, e_s, M, w_1, w_2 : bb(Q)[i] ; 2 (op("mKp")(e_u w_2, e_s w_1, M) + op("mK0")(e_d w_2, e_s w_1, M)) - op("mPi")(e_u w_2, e_d w_2, M) = op("mEta")(e_u w_2, e_d w_2, e_s w_1, M) | [D.HD.4.2, D.HD.3.1]
@decl Qubiticks.HD4.HD4_chiral_leakage_goldstone_and_gmo

@block D.HD.4.3 | Constituent Spin Averages, HQET Beta and Hadronic Poles | Definition | Math
@type op("aB"), op("mN"), op("mDel") : bb(Q)[i] -> bb(Q)[i] ; op("beta_0") : bb(N) -> bb(Q)[i]
@semantics op("aB")(m_B) := m_B/8 ; op("mN")(m_B) := 3 m_B - 4 op("aB")(m_B) ; op("mDel")(m_B) := 3 m_B + 4 op("aB")(m_B) ; op("beta_0")(n_f) := (33 - 2 n_f)/3
@basis D.HD.0.1, D.HD.3.1, D.BT.1.1
@math The spin-average coupling is the heavy-quark mass in eighths; the nucleon and delta constituent masses are the three-fold mass minus and plus four times the coupling; and the one-loop beta coefficient is thirty-three minus twice the flavour number, in thirds.
@phys Standard Math (standard chiral Goldstone and GMO mass relations; ref in docs/STANDARD_MATH_REFS.md): the constituent quark hyperfine splitting (N/Delta) and the continuum one-loop QCD beta function beta_0 = (33 - 2 n_f)/3 are standard hadronic and QCD readouts evaluated on the corpus shares; the constituent spin averages split the nucleon from the delta exactly; the beta coefficient drives the hadronic running, and the pole counts are the integer channel budgets of the hadronic sector.
@decl Qubiticks.HD4.aB
@decl Qubiticks.HD4.mN
@decl Qubiticks.HD4.mDel
@decl Qubiticks.HD4.beta0

@block T.HD.4.3 | Constituent Spin Averages, Beta Values and Pole Counts | Theorem | Math
@stmt forall m_B, m_M, a_M : bb(Q)[i] ; (5 op("mDel")(m_B) = 7 op("mN")(m_B) and op("mDel")(m_B) - op("mN")(m_B) = m_B and op("mDel")(m_B) + op("mN")(m_B) = 6 m_B and 3 (2 m_M + a_M) + (2 m_M - 3 a_M) = 8 m_M)) ; op("beta_0")(3) = 9 ; op("beta_0")(4) = 25/3 ; op("beta_0")(5) = 23/3 ; op("beta_0")(6) = 7 ; 25 times (-6/25) = -6 ; 1280 = 5 times 16^2 ; 960 = 15 times 64 ; 1280 times 3 = 960 times 4
@basis D.HD.4.3, D.HD.0.1, D.BT.1.1
@math Five times the delta mass is seven times the nucleon mass, their difference is the heavy-quark mass and their sum is six times it; the mixed light-quark identity closes to eight times the light mass. The beta coefficient is nine, twenty-five thirds, twenty-three thirds and seven at the four flavour numbers, and twenty-five times minus six twenty-fifths is minus six. The pole counts are twelve hundred eighty as five times the square of sixteen, nine hundred sixty as fifteen times sixty-four, and their three-to-four balance.
@phys Standard Math (standard chiral Goldstone and GMO mass relations; ref in docs/STANDARD_MATH_REFS.md): the constituent quark hyperfine splitting (N/Delta) and the continuum one-loop QCD beta function beta_0 = (33 - 2 n_f)/3 are standard hadronic and QCD readouts evaluated on the corpus shares; the constituent spin averages are the exact heavy-quark symmetry relations; the beta values are the one-loop hadronic running anchors, and the pole counts are the integer channel budgets.
@proof forall m_B, m_M, a_M : bb(Q)[i] ; 5 op("mDel")(m_B) = 7 op("mN")(m_B) ; op("mDel")(m_B) - op("mN")(m_B) = m_B | [D.HD.4.3]
@proof forall m_B, m_M, a_M : bb(Q)[i] ; op("mDel")(m_B) + op("mN")(m_B) = 6 m_B ; 3 (2 m_M + a_M) + (2 m_M - 3 a_M) = 8 m_M | [D.HD.4.3, D.HD.0.1]
@proof op("beta_0")(3) = 9 ; op("beta_0")(4) = 25/3 ; op("beta_0")(5) = 23/3 ; op("beta_0")(6) = 7 | [D.HD.4.3, D.BT.1.1]
@proof 25 times (-6/25) = -6 ; 1280 = 5 times 16^2 ; 960 = 15 times 64 ; 1280 times 3 = 960 times 4 | [D.HD.4.3]
@decl Qubiticks.HD4.HD4_constituent_spin_averages_and_hqet_beta
-/

end HD4

end Qubiticks