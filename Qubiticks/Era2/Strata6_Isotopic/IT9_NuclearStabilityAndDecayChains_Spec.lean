import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec

/-!
Era 2 - Strata 6 (Isotopic) - IT.9 - nuclear stability and decay chains:
SPEC (definitions and statements).

Pure `RatV3` and `Nat` algebra: the Bohr-Wheeler fissility cancellation with
the alpha-critical share `137/3`, the iron, uranium and oganesson periodic-table
anchors, the exact quadratic completion of the isobaric beta-stability valley
with the iron-56 and nickel-62 structural reads, and the universal fusion/fission,
alpha-chain and beta-asymmetry Q-law identities with the uranium-238 to lead-206
decay chain. Zero floats, zero division, zero square roots.

  IT9_bohr_wheeler_fissility_and_iron_anchor_stmt
        the surface-tension cancellation `a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1)`,
        its `3 alpha x_crit = 1` consequence, the alpha-critical rational checks
        `3 (1/137) (137/3) = 1` with `45 < 137/3 < 46`, and the cleared fissility
        comparisons for iron-56, uranium-238 and oganesson-294.
  IT9_beta_stability_valley_and_iron_peak_stmt
        the universal square completion for `isoPen(A, Z, aa, cA)`, the optimal
        charge minimum, the zero-Coulomb light-nucleus limit, and the iron-56 and
        nickel-62 structural counts against `magicSO 2 = 28`.
  IT9_fusion_fission_and_decay_chain_q_laws_stmt
        the exact fusion-fission duality, the two-step alpha-chain telescoping,
        the beta-minus versus beta-plus asymmetry identities, and the
        `238 -> 206`, `92 -> 82 = magicSO 4` uranium-to-lead chain.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT9

open Qubiticks

/-! ## A. the Bohr-Wheeler fissility anchor -/

/-- The alpha share `1/137`. -/
def q1_137 : RatV3 := ⟨1, 137, by decide⟩

/-- The critical charge share `137/3`. -/
def q137_3 : RatV3 := ⟨137, 3, by decide⟩

/-- The cleared fissility numerator `fisNum(Z) = 3 Z^2`. -/
def fisNum (Z : RatV3) : RatV3 := qMul qThree (qMul Z Z)

/-- The cleared fissility denominator `fisDen(A) = 137 A`. -/
def fisDen (A : RatV3) : RatV3 := qMul (qOfInt 137) A

/-- The Bohr-Wheeler fissility theorem of IT.9: over symbolic `a_s, a_c,
alpha, x_crit`, the surface-tension cancellation
`a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1)` under `a_c = 6 alpha a_s`,
its consequence `a_c x_crit = 2 a_s` under `3 alpha x_crit = 1`, the exact
alpha-critical checks `3 (1/137) (137/3) = 1` and the strict bracket
`45 < 137/3 < 46` (cleared `135 < 137 < 138`), and the periodic-table
fissility comparisons `3 26^2 = 2028 < 7672 = 137 56`,
`3 92^2 = 25392 < 32606 = 137 238` and
`3 118^2 = 41772 > 40278 = 137 294`. -/
def IT9_bohr_wheeler_fissility_and_iron_anchor_stmt : Prop :=
  (∀ a_s a_c alpha x_crit : RatV3,
    qEq a_c (qMul (qOfInt 6) (qMul alpha a_s)) →
    qEq (qSub (qMul a_c x_crit) (qMul (qOfInt 2) a_s))
      (qMul (qMul (qOfInt 2) a_s)
        (qSub (qMul (qOfInt 3) (qMul alpha x_crit)) qOne))) ∧
  (∀ a_s a_c alpha x_crit : RatV3,
    qEq a_c (qMul (qOfInt 6) (qMul alpha a_s)) →
    qEq (qMul (qOfInt 3) (qMul alpha x_crit)) qOne →
    qEq (qMul a_c x_crit) (qMul (qOfInt 2) a_s)) ∧
  (qEq (qMul qThree (qMul q1_137 q137_3)) qOne ∧
   qLt (qOfInt 45) q137_3 ∧ qLt q137_3 (qOfInt 46) ∧
   135 < 137 ∧ 137 < 138) ∧
  (qLt (fisNum (qOfInt 26)) (fisDen (qOfInt 56)) ∧
   qLt (fisNum (qOfInt 92)) (fisDen (qOfInt 238)) ∧
   qLt (fisDen (qOfInt 294)) (fisNum (qOfInt 118)) ∧
   3 * 26 ^ 2 = 2028 ∧ 7672 = 137 * 56 ∧ 2028 < 7672 ∧
   3 * 92 ^ 2 = 25392 ∧ 32606 = 137 * 238 ∧ 25392 < 32606 ∧
   3 * 118 ^ 2 = 41772 ∧ 40278 = 137 * 294 ∧ 40278 < 41772)

/-! ## B. the beta-stability valley -/

/-- The isobaric penalty `isoPen(A, Z, aa, cA) = aa (A - 2 Z)^2 + cA Z^2`. -/
def isoPen (A Z aa cA : RatV3) : RatV3 :=
  qAdd
    (qMul aa (qMul (qSub A (qMul (qOfInt 2) Z))
      (qSub A (qMul (qOfInt 2) Z))))
    (qMul cA (qMul Z Z))

/-- The beta-stability valley theorem of IT.9: the universal square completion
`(4 aa + cA) isoPen(A, Z, aa, cA) = ((4 aa + cA) Z - 2 aa A)^2 + aa cA A^2`,
the optimal charge minimum under `(4 aa + cA) Z = 2 aa A`, the zero-Coulomb
light-nucleus limit `(4 aa + 0) Z - 2 aa A = 2 aa (2 Z - A)`, and the
iron-56 (`26 + 30 = 56`, `30 - 26 = 4`) and nickel-62
(`28 = magicSO 2`, `28 + 34 = 62`, `34 - 28 = 6`) structural reads. -/
def IT9_beta_stability_valley_and_iron_peak_stmt : Prop :=
  (∀ A Z aa cA : RatV3,
    qEq
      (qMul (qAdd (qMul (qOfInt 4) aa) cA) (isoPen A Z aa cA))
      (qAdd
        (qMul
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A))
          (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A)))
        (qMul (qMul aa cA) (qMul A A)))) ∧
  (∀ A Z aa cA : RatV3,
    qEq (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
        (qMul (qMul (qOfInt 2) aa) A) →
    qEq (qMul (qAdd (qMul (qOfInt 4) aa) cA) (isoPen A Z aa cA))
        (qMul (qMul aa cA) (qMul A A))) ∧
  (∀ A Z aa : RatV3,
    qEq
      (qSub (qMul (qAdd (qMul (qOfInt 4) aa) qZero) Z)
        (qMul (qMul (qOfInt 2) aa) A))
      (qMul (qMul (qOfInt 2) aa) (qSub (qMul (qOfInt 2) Z) A))) ∧
  (26 + 30 = 56 ∧ 30 - 26 = 4 ∧
   28 = Qubiticks.QB7.magicSO 2 ∧
   28 + 34 = 62 ∧ 34 - 28 = 6)

/-! ## C. the decay-chain Q-laws -/

/-- The fusion Q-share `qFus(B1, B2, Bf) = Bf - (B1 + B2)`. -/
def qFus (B1 B2 Bf : RatV3) : RatV3 := qSub Bf (qAdd B1 B2)

/-- The fission Q-share `qFis(Bp, B1, B2) = (B1 + B2) - Bp`. -/
def qFis (Bp B1 B2 : RatV3) : RatV3 := qSub (qAdd B1 B2) Bp

/-- The alpha-decay Q-share `qAlpha(Bp, Bd, Ba) = (Bd + Ba) - Bp`. -/
def qAlpha (Bp Bd Ba : RatV3) : RatV3 := qSub (qAdd Bd Ba) Bp

/-- The beta-minus Q-share `qBetaM(Bp, Bd, dMnp, me) = (Bd - Bp) + (dMnp - me)`. -/
def qBetaM (Bp Bd dMnp me : RatV3) : RatV3 :=
  qAdd (qSub Bd Bp) (qSub dMnp me)

/-- The beta-plus Q-share `qBetaP(Bp, Bd, dMnp, me) = (Bd - Bp) - (dMnp + me)`. -/
def qBetaP (Bp Bd dMnp me : RatV3) : RatV3 :=
  qSub (qSub Bd Bp) (qAdd dMnp me)

/-- The decay-chain Q-law theorem of IT.9: the exact fusion-fission duality
`qFus(B1, B2, Bf) + qFis(Bf, B1, B2) = 0`, the two-step alpha telescoping
`qAlpha(B0, B1, Ba) + qAlpha(B1, B2, Ba) = (B2 + 2 Ba) - B0`, the beta-minus
versus beta-plus asymmetry `qBetaM - qBetaP = 2 dMnp` and
`qBetaM + qBetaP = 2 (Bd - Bp - me)`, and the uranium-238 to lead-206 chain
`238 - 8 * 4 = 206`, `92 - 8 * 2 + 6 = 82 = magicSO 4`. -/
def IT9_fusion_fission_and_decay_chain_q_laws_stmt : Prop :=
  (∀ B1 B2 Bf : RatV3,
    qEq (qAdd (qFus B1 B2 Bf) (qFis Bf B1 B2)) qZero) ∧
  (∀ B0 B1 B2 Ba : RatV3,
    qEq (qAdd (qAlpha B0 B1 Ba) (qAlpha B1 B2 Ba))
      (qSub (qAdd B2 (qMul (qOfInt 2) Ba)) B0)) ∧
  (∀ Bp Bd dMnp me : RatV3,
    qEq (qSub (qBetaM Bp Bd dMnp me) (qBetaP Bp Bd dMnp me))
      (qMul (qOfInt 2) dMnp)) ∧
  (∀ Bp Bd dMnp me : RatV3,
    qEq (qAdd (qBetaM Bp Bd dMnp me) (qBetaP Bp Bd dMnp me))
      (qMul (qOfInt 2) (qSub (qSub Bd Bp) me))) ∧
  (238 - 8 * 4 = 206 ∧ 92 - 8 * 2 + 6 = 82 ∧
   82 = Qubiticks.QB7.magicSO 4)

/-!
## E. the block cards

@block D.IT.9.1 | Fissility Shares and the Alpha-Critical Charge | Definition | Math
@type op("fisNum"), op("fisDen") : bb(Q)[i] -> bb(Q)[i] ; op("q1_137"), op("q137_3") : bb(Q)[i]
@semantics op("q1_137") := 1/137 ; op("q137_3") := 137/3 ; op("fisNum")(Z) := 3 Z^2 ; op("fisDen")(A) := 137 A
@basis D.BT.1.1, D.BT.3.3
@math The alpha-critical share is 1/137 and the critical charge share is 137/3. The cleared fissility numerator is fisNum(Z) = 3 Z^2 and the denominator is fisDen(A) = 137 A, so the critical comparison 3 (1/137) (137/3) = 1 and the strict bracket 45 < 137/3 < 46 are exact integer arithmetic.
@phys The liquid-drop fissility parameter is the charge-squared share Z^2/A. Clearing the Coulomb coefficient leaves the comparison 3 Z^2 against 137 A; alpha is 1/137, so the critical charge share 1/(3 alpha) is 137/3. Iron-56 sits deeply below the fission threshold, uranium-238 is sub-critical and barrier-protected, and oganesson-294 is above the threshold, where spontaneous fission opens. Standard Math (Bohr & Wheeler 1939, Phys. Rev. 56, 426; ref in docs/STANDARD_MATH_REFS.md): the Bohr-Wheeler fissility functional and the liquid-drop binding functional are standard macroscopic nuclear readouts evaluated on the corpus AT4, QB7 and QB14 shares.
@decl Qubiticks.IT9.q1_137
@decl Qubiticks.IT9.q137_3
@decl Qubiticks.IT9.fisNum
@decl Qubiticks.IT9.fisDen

@block T.IT.9.1 | Bohr-Wheeler Fissility and the Iron Anchor | Theorem | Math
@stmt forall a_s, a_c, alpha, x_crit : bb(Q)[i] ; a_c = 6 alpha a_s ==> a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1) ; forall a_s, a_c, alpha, x_crit : bb(Q)[i] ; a_c = 6 alpha a_s ==> 3 alpha x_crit = 1 ==> a_c x_crit = 2 a_s ; 3 (1/137) (137/3) = 1 ; 45 < 137/3 ; 137/3 < 46 ; 135 < 137 ; 137 < 138 ; op("fisNum")(26) < op("fisDen")(56) ; op("fisNum")(92) < op("fisDen")(238) ; op("fisDen")(294) < op("fisNum")(118) ; 3 26^2 = 2028 ; 7672 = 137 56 ; 2028 < 7672 ; 3 92^2 = 25392 ; 32606 = 137 238 ; 25392 < 32606 ; 3 118^2 = 41772 ; 40278 = 137 294 ; 40278 < 41772
@basis D.IT.9.1, D.BT.1.1, D.BT.3.3
@math Over the shares, assuming a_c = 6 alpha a_s, the surface-tension cancellation is a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1), so 3 alpha x_crit = 1 forces a_c x_crit = 2 a_s. At alpha = 1/137 the critical share is x_crit = 137/3, with 3 (1/137) (137/3) = 1 and 45 < 137/3 < 46, cleared as 135 < 137 < 138. The periodic-table comparison is fisNum(Z) < fisDen(A) for iron-56 and uranium-238, with 3 26^2 = 2028 < 7672 = 137 56 and 3 92^2 = 25392 < 32606 = 137 238; for oganesson-294 the inequality reverses, 3 118^2 = 41772 > 40278 = 137 294.
@phys The Bohr-Wheeler spontaneous-fission threshold is the critical fissility 2 a_s/a_c = 1/(3 alpha). The surface-tension coefficient a_s cancels identically once a_c = 6 alpha a_s, and 3 alpha x_crit = 1 pins the critical charge share at 137/3. Iron-56 is deeply fission-stable, uranium-238 is sub-critical and protected by its barrier, and oganesson-294 is super-critical, so spontaneous fission is allowed.
@proof forall a_s, a_c, alpha, x_crit : bb(Q)[i] ; a_c = 6 alpha a_s ==> a_c x_crit - 2 a_s = 2 a_s (3 alpha x_crit - 1) | [D.IT.9.1, D.BT.1.1]
@proof forall a_s, a_c, alpha, x_crit : bb(Q)[i] ; a_c = 6 alpha a_s ==> 3 alpha x_crit = 1 ==> a_c x_crit = 2 a_s | [D.IT.9.1, D.BT.1.1]
@proof 3 (1/137) (137/3) = 1 ; 45 < 137/3 ; 137/3 < 46 ; 135 < 137 ; 137 < 138 | [D.IT.9.1, D.BT.1.1, D.BT.3.3]
@proof op("fisNum")(26) < op("fisDen")(56) ; op("fisNum")(92) < op("fisDen")(238) ; op("fisDen")(294) < op("fisNum")(118) ; 3 26^2 = 2028 ; 7672 = 137 56 ; 2028 < 7672 ; 3 92^2 = 25392 ; 32606 = 137 238 ; 25392 < 32606 ; 3 118^2 = 41772 ; 40278 = 137 294 ; 40278 < 41772 | [D.IT.9.1, D.BT.1.1, D.BT.3.3]
@decl Qubiticks.IT9.IT9_bohr_wheeler_fissility_and_iron_anchor

@block D.IT.9.2 | Isobaric Penalty and the Iron-Nickel Valleys | Definition | Math
@type op("isoPen") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("isoPen")(A, Z, u, v) := u (A - 2 Z)^2 + v Z^2
@basis D.BT.1.1, D.BT.3.3
@math The isobaric penalty is isoPen(A, Z, u, v) = u (A - 2 Z)^2 + v Z^2, where A is the mass share, Z the charge share, u the asymmetry coefficient and v the Coulomb coefficient.
@phys The isobaric mass formula separates the neutron-proton asymmetry share (A - 2 Z)^2 and the Coulomb repulsion share Z^2. Completing the square in Z then locates the beta-stability valley for a fixed mass share A.
@decl Qubiticks.IT9.isoPen

@block T.IT.9.2 | Beta-Stability Valley and the Iron-Nickel Peak | Theorem | Math
@stmt forall A, Z, u, v : bb(Q)[i] ; (4 u + v) op("isoPen")(A, Z, u, v) = ((4 u + v) Z - 2 u A)^2 + u v A^2 ; forall A, Z, u, v : bb(Q)[i] ; (4 u + v) Z = 2 u A ==> (4 u + v) op("isoPen")(A, Z, u, v) = u v A^2 ; forall A, Z, u : bb(Q)[i] ; (4 u + 0) Z - 2 u A = 2 u (2 Z - A) ; 26 + 30 = 56 ; 30 - 26 = 4 ; 28 = op("magicSO")(2) ; 28 + 34 = 62 ; 34 - 28 = 6
@basis D.IT.9.2, D.BT.1.1, D.BT.3.3, D.QB.7.3
@math The isobaric penalty is isoPen(A, Z, u, v) = u (A - 2 Z)^2 + v Z^2. Clearing the quadratic coefficient gives the exact square completion (4 u + v) isoPen(A, Z, u, v) = ((4 u + v) Z - 2 u A)^2 + u v A^2. Assuming (4 u + v) Z = 2 u A the square term vanishes, so (4 u + v) isoPen(A, Z, u, v) = u v A^2. At v = 0 the linear factor reduces to (4 u + 0) Z - 2 u A = 2 u (2 Z - A), the zero-Coulomb N = Z light-nucleus limit. Iron-56 has 26 + 30 = 56 and 30 - 26 = 4; nickel-62 has 28 = magicSO 2, 28 + 34 = 62 and 34 - 28 = 6.
@phys The square completion proves that the beta-stability valley is an exact parabola in the charge share Z with its minimum at (4 u + v) Z = 2 u A; the residual minimum is the asymmetry-Coulomb product u v A^2. The zero-Coulomb limit is the light-nucleus line N = Z. Iron-56 (Z = 26, N = 30) and nickel-62 (Z = 28 = magicSO 2, N = 34) are the two deep valley-floor anchors of the iron-nickel abundance peak, the microphysical seed of the Era-3 iron stars.
@proof forall A, Z, u, v : bb(Q)[i] ; (4 u + v) op("isoPen")(A, Z, u, v) = ((4 u + v) Z - 2 u A)^2 + u v A^2 | [D.IT.9.2, D.BT.1.1]
@proof forall A, Z, u, v : bb(Q)[i] ; (4 u + v) Z = 2 u A ==> (4 u + v) op("isoPen")(A, Z, u, v) = u v A^2 | [D.IT.9.2, D.BT.1.1]
@proof forall A, Z, u : bb(Q)[i] ; (4 u + 0) Z - 2 u A = 2 u (2 Z - A) | [D.IT.9.2, D.BT.1.1]
@proof 26 + 30 = 56 ; 30 - 26 = 4 ; 28 = op("magicSO")(2) ; 28 + 34 = 62 ; 34 - 28 = 6 | [D.IT.9.2, D.QB.7.3]
@decl Qubiticks.IT9.IT9_beta_stability_valley_and_iron_peak

@block D.IT.9.3 | Fusion, Fission and Decay Q-Shares | Definition | Math
@type op("qFus"), op("qFis"), op("qAlpha") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("qBetaM"), op("qBetaP") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("qFus")(B_1, B_2, B_f) := B_f - (B_1 + B_2) ; op("qFis")(B_p, B_1, B_2) := (B_1 + B_2) - B_p ; op("qAlpha")(B_p, B_d, B_a) := (B_d + B_a) - B_p ; op("qBetaM")(B_p, B_d, d, m) := (B_d - B_p) + (d - m) ; op("qBetaP")(B_p, B_d, d, m) := (B_d - B_p) - (d + m)
@basis D.BT.1.1, D.BT.3.3
@math The fusion Q-share is qFus(B_1, B_2, B_f) = B_f - (B_1 + B_2) and the fission Q-share is qFis(B_p, B_1, B_2) = (B_1 + B_2) - B_p. The alpha-decay Q-share is qAlpha(B_p, B_d, B_a) = (B_d + B_a) - B_p. The beta-minus Q-share is qBetaM(B_p, B_d, d, m) = (B_d - B_p) + (d - m) and the beta-plus Q-share is qBetaP(B_p, B_d, d, m) = (B_d - B_p) - (d + m), where d is the neutron-minus-proton mass share and m the electron share.
@phys The Q-value is the rest-mass share released by a nuclear reaction. Fusion and fission are the same energy balance read in opposite directions. The alpha Q-share adds the helium-4 share to the daughter; the beta-minus Q-share adds the neutron-proton mass excess minus the electron, while the beta-plus Q-share subtracts both, because the positron and the neutrino carry the difference.
@decl Qubiticks.IT9.qFus
@decl Qubiticks.IT9.qFis
@decl Qubiticks.IT9.qAlpha
@decl Qubiticks.IT9.qBetaM
@decl Qubiticks.IT9.qBetaP

@block T.IT.9.3 | Fusion-Fission Duality and Decay-Chain Q-Laws | Theorem | Math
@stmt forall B_1, B_2, B_f : bb(Q)[i] ; op("qFus")(B_1, B_2, B_f) + op("qFis")(B_f, B_1, B_2) = 0 ; forall B_0, B_1, B_2, B_a : bb(Q)[i] ; op("qAlpha")(B_0, B_1, B_a) + op("qAlpha")(B_1, B_2, B_a) = (B_2 + 2 B_a) - B_0 ; forall B_p, B_d, d, m : bb(Q)[i] ; op("qBetaM")(B_p, B_d, d, m) - op("qBetaP")(B_p, B_d, d, m) = 2 d ; forall B_p, B_d, d, m : bb(Q)[i] ; op("qBetaM")(B_p, B_d, d, m) + op("qBetaP")(B_p, B_d, d, m) = 2 (B_d - B_p - m) ; 238 - 8 times 4 = 206 ; 92 - 8 times 2 + 6 = 82 ; 82 = op("magicSO")(4)
@basis D.IT.9.3, D.BT.1.1, D.BT.3.3, D.QB.7.3
@math Fusion and fission are exact duals: qFus(B_1, B_2, B_f) + qFis(B_f, B_1, B_2) = 0. Two alpha steps telescope: qAlpha(B_0, B_1, B_a) + qAlpha(B_1, B_2, B_a) = (B_2 + 2 B_a) - B_0. The beta asymmetries are qBetaM - qBetaP = 2 d and qBetaM + qBetaP = 2 (B_d - B_p - m). The uranium-238 to lead-206 chain closes: 238 - 8 times 4 = 206, 92 - 8 times 2 + 6 = 82, and 82 = magicSO 4, the doubly-magic lead proton shell.
@phys The fusion-fission duality is the reversibility of the liquid-drop Q-balance. Two alpha decays add two helium shares, and the beta-minus minus beta-plus difference is twice the neutron-proton mass excess. The uranium-238 chain emits eight alpha particles and six beta-minus electrons, landing on lead-206 with Z = 82 = magicSO 4 and A = 206, the doubly-magic end of the natural decay chain.
@proof forall B_1, B_2, B_f : bb(Q)[i] ; op("qFus")(B_1, B_2, B_f) + op("qFis")(B_f, B_1, B_2) = 0 | [D.IT.9.3, D.BT.1.1]
@proof forall B_0, B_1, B_2, B_a : bb(Q)[i] ; op("qAlpha")(B_0, B_1, B_a) + op("qAlpha")(B_1, B_2, B_a) = (B_2 + 2 B_a) - B_0 | [D.IT.9.3, D.BT.1.1]
@proof forall B_p, B_d, d, m : bb(Q)[i] ; op("qBetaM")(B_p, B_d, d, m) - op("qBetaP")(B_p, B_d, d, m) = 2 d ; forall B_p, B_d, d, m : bb(Q)[i] ; op("qBetaM")(B_p, B_d, d, m) + op("qBetaP")(B_p, B_d, d, m) = 2 (B_d - B_p - m) | [D.IT.9.3, D.BT.1.1]
@proof 238 - 8 times 4 = 206 ; 92 - 8 times 2 + 6 = 82 ; 82 = op("magicSO")(4) | [D.IT.9.3, D.QB.7.3]
@decl Qubiticks.IT9.IT9_fusion_fission_and_decay_chain_q_laws

-/

end IT9

end Qubiticks
