import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era2.Strata5_Atomic.AT6_PeriodicTableAndARSupraliminalWall_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT9_NuclearStabilityAndDecayChains_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT10_UnifiedNuclearBindingClosure_Spec

/-!
Era 2 - Strata 6 (Isotopic) - IT.11 - the superheavy island and the horizon
collision:
SPEC (definitions and statements).

Everything is exact rational and natural arithmetic.  The fissility
predicates use the committed QB.14 inverse-alpha bracket, the beta valley
uses the same bracket and a four-digit outward bracket of ln 2, and the
capacity and path-integral identities use only closed Nat and RatV3
operations.  Zero floats, zero division, zero square roots.

  IT11_zero_fit_fissility_landscape_stmt
        the corpus-derived liquid-drop functional from IT12/IT13: Bohr-Wheeler fissility predicates and the island and
        superheavy landscape at the QB.14 inverse-alpha bracket.
  IT11_beta_valley_and_horizon_collision_stmt
        the cleared beta-stability valley windows at N = 184 and N = 258,
        and the N = 258 horizon collision with the AT.6 Z = 138 wall.
  IT11_lyapunov_telescoping_and_graph_ket_interference_stmt
        the 2^64 = C_q to the power C_q capacity lock, four-step multiplicative and
        additive Lyapunov telescoping, and the exact two-slit interference
        laws on the graph ket.

Every def ... _stmt : Prop below is proved by the theorem of the same name
without the _stmt suffix in IT11_SuperheavyIslandAndHorizonCollision_Proofs.lean.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false

namespace Qubiticks

namespace IT11

open Qubiticks

/-! ## A. the corpus-derived liquid-drop functional from IT12/IT13: fissility -/

/-- The strictly sub-critical fissility predicate 3 Z^2 < A (1/alpha_AR) at
the lower QB.14 endpoint. -/
def isSubCrit (Z A : Nat) : Prop :=
  qLt (qOfInt (3 * Z * Z)) (qMul (qOfInt A) QB14.ar1)

/-- The strictly super-critical fissility predicate A (1/alpha_AR) < 3 Z^2 at
the upper QB.14 endpoint. -/
def isSupCrit (Z A : Nat) : Prop :=
  qLt (qMul (qOfInt A) QB14.ar2) (qOfInt (3 * Z * Z))

/-- The corpus-derived liquid-drop functional from IT12/IT13 fissility landscape at the
QB.14 inverse-alpha bracket: the QB.7 magic closures, the sub-critical island
and pocket nuclei, and the super-critical nuclei. -/
def IT11_zero_fit_fissility_landscape_stmt : Prop :=
  (QB7.magicSO 4 = 82 ∧ QB7.magicSO 5 = 126 ∧
   QB7.magicSO 6 = 184 ∧ QB7.magicSO 7 = 258) ∧
  (isSubCrit 82 208 ∧ isSubCrit 92 238 ∧ isSubCrit 108 292 ∧
   isSubCrit 110 294 ∧ isSubCrit 114 298 ∧ isSubCrit 126 384) ∧
  (isSupCrit 118 294 ∧ isSupCrit 120 304 ∧ isSupCrit 126 310 ∧
   isSupCrit 140 398 ∧ isSupCrit 164 422)

/-! ## B. the beta valley and the horizon collision -/

/-- The outward four-digit lower bracket of ln 2. -/
def ln2Lo4 : RatV3 := ⟨6931, 10000, by decide⟩

/-- The outward four-digit upper bracket of ln 2. -/
def ln2Hi4 : RatV3 := ⟨6932, 10000, by decide⟩

/-- The exact rational cube bracket rLo^3 < A^2 < rHi^3. -/
def cubeBracket (A : Nat) (rLo rHi : RatV3) : Prop :=
  qLt (qMul rLo (qMul rLo rLo)) (qOfInt (A * A)) ∧
  qLt (qOfInt (A * A)) (qMul rHi (qMul rHi rHi))

/-- The cleared lower bound on the beta-valley charge, zero division. -/
def valleyGt (Zlo A : Nat) (rHi : RatV3) : Prop :=
  qLt
    (qMul (qOfInt Zlo)
      (qAdd (qMul (qOfInt 52) QB14.ar1)
            (qMul (qMul (qOfInt 81) ln2Hi4) rHi)))
    (qMul (qOfInt A) (qMul (qOfInt 26) QB14.ar1))

/-- The cleared upper bound on the beta-valley charge, zero division. -/
def valleyLt (Zhi A : Nat) (rLo : RatV3) : Prop :=
  qLt
    (qMul (qOfInt A) (qMul (qOfInt 26) QB14.ar2))
    (qMul (qOfInt Zhi)
      (qAdd (qMul (qOfInt 52) QB14.ar2)
            (qMul (qMul (qOfInt 81) ln2Lo4) rLo)))

/-- A complete cleared beta-valley window: a cube bracket and both sides of the
valley equation. -/
def valleyWindow (A Zlo Zhi : Nat) (rLo rHi : RatV3) : Prop :=
  cubeBracket A rLo rHi ∧ valleyGt Zlo A rHi ∧ valleyLt Zhi A rLo

/-- The left side of the valley-reduction bridge: the cleared liquid-drop
valley residual evaluated on the symbolic shares. -/
def valleyRedL (av aa aS ac ln2 invA r cA Z A : RatV3) : RatV3 :=
  qSub
    (qMul (qMul (qOfInt 26) invA)
      (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z)
            (qMul (qMul (qOfInt 2) aa) A)))
    (qMul (qMul (qOfInt 2) aa)
      (qSub
        (qMul (qAdd (qMul (qOfInt 52) invA) (qMul (qMul (qOfInt 81) ln2) r)) Z)
        (qMul (qMul (qOfInt 26) invA) A)))

/-- The right side of the valley-reduction bridge: the residual differences of
the declared liquid-drop ratios. -/
def valleyRedR (av aa aS ac ln2 invA r cA Z A : RatV3) : RatV3 :=
  qAdd
    (qAdd
      (qMul (qMul (qMul (qOfInt 26) invA) Z) (qSub cA (qMul ac r)))
      (qMul (qMul (qMul (qOfInt 26) r) Z)
        (qSub (qMul ac invA) (qMul (qOfInt 6) aS))))
    (qAdd
      (qMul (qMul (qMul (qOfInt 6) r) Z)
        (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))
      (qMul (qMul (qMul (qOfInt 162) r) Z) (qSub av (qMul aa ln2))))

/-- The left side of the radius-to-Coulomb certificate. -/
def radiusCertL (h0 ac invA aS av ln2 rho : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 130) h0) (qSub (qMul ac invA) (qMul (qOfInt 6) aS))

/-- The right side of the radius-to-Coulomb certificate: the residual
differences of the declared corpus ratios. -/
def radiusCertR (h0 ac invA aS av ln2 rho : RatV3) : RatV3 :=
  qAdd
    (qAdd
      (qNeg (qMul (qMul (qMul (qOfInt 5) ac) invA)
        (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0))))
      (qMul (qMul (qOfInt 45) ln2)
        (qSub (qMul (qMul (qMul (qOfInt 5) rho) invA) ac) (qOfInt 3))))
    (qNeg
      (qAdd
        (qMul (qOfInt 135) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2))
        (qMul (qMul (qOfInt 30) h0)
          (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))))

/-- The corpus-derived liquid-drop functional from IT12/IT13 beta-stability valley at
N = 184 and N = 258, the outward ln 2 bracket, the horizon collision with the
AT.6 Z = 138 wall, and the two exact liquid-drop polynomial bridges. -/
def IT11_beta_valley_and_horizon_collision_stmt : Prop :=
  (qLt ln2Lo4 QB14.ln2LoT ∧ qLt QB14.ln2HiT ln2Hi4) ∧
  (valleyWindow 292 108 109 (qOfInt 44) ⟨441, 10, by decide⟩ ∧
   valleyWindow 310 113 115 ⟨457, 10, by decide⟩ ⟨459, 10, by decide⟩ ∧
   valleyWindow 384 135 137 ⟨264, 5, by decide⟩ ⟨529, 10, by decide⟩ ∧
   valleyWindow 398 139 141 (qOfInt 54) ⟨271, 5, by decide⟩) ∧
  (isSupCrit 140 398 ∧
   qLt QB14.ar2 (qOfInt 138) ∧ qLt (qOfInt 138) (qOfInt 139) ∧
   qLt (qOfInt 115) (qOfInt 126) ∧ qLt (qOfInt 126) (qOfInt 135) ∧
   qLt (qOfInt 139) (qOfInt 140) ∧ qLt (qOfInt 140) (qOfInt 141)) ∧
  (∀ av aa aS ac ln2 invA r cA Z A : RatV3,
    qEq (valleyRedL av aa aS ac ln2 invA r cA Z A)
        (valleyRedR av aa aS ac ln2 invA r cA Z A)) ∧
  (∀ h0 ac invA aS av ln2 rho : RatV3,
    qEq (radiusCertL h0 ac invA aS av ln2 rho)
        (radiusCertR h0 ac invA aS av ln2 rho))

/-! ## C. capacity, Lyapunov telescoping and two-slit interference -/

/-- One multiplicative Lyapunov step y = r x. -/
def lyapStep (r x y : RatV3) : Prop := qEq y (qMul r x)

/-- One additive Lyapunov step l' = l + d. -/
def lyapAddStep (d l l' : RatV3) : Prop := qEq l' (qAdd l d)

/-- The fourth Lyapunov multiplier r^4 = (r^2)^2. -/
def lyapR4 (r : RatV3) : RatV3 := qMul (qMul r r) (qMul r r)

/-- The two-slit graph-ket probability share (c1 + c2)^2 + (s1 + s2)^2. -/
def prob4 (c1 s1 c2 s2 : RatV3) : RatV3 :=
  qAdd (qMul (qAdd c1 c2) (qAdd c1 c2))
       (qMul (qAdd s1 s2) (qAdd s1 s2))

/-- The capacity lock, four-step Lyapunov telescoping and the exact two-slit
graph-ket interference identities. -/
def IT11_lyapunov_telescoping_and_graph_ket_interference_stmt : Prop :=
  (64 = 4 * C_q ∧ 2 ^ 64 = C_q ^ C_q) ∧
  (∀ r x0 x1 x2 x3 x4 : RatV3,
    lyapStep r x0 x1 → lyapStep r x1 x2 → lyapStep r x2 x3 →
    lyapStep r x3 x4 → qEq x4 (qMul (lyapR4 r) x0)) ∧
  (∀ l0 l1 l2 l3 l4 d : RatV3,
    lyapAddStep d l0 l1 → lyapAddStep d l1 l2 → lyapAddStep d l2 l3 →
    lyapAddStep d l3 l4 → qEq (qSub l4 l0) (qMul (qOfInt 4) d)) ∧
  (∀ c1 s1 c2 s2 : RatV3,
    qEq (prob4 c1 s1 c2 s2)
      (qAdd
        (qAdd (qMul c1 c1) (qMul s1 s1))
        (qAdd
          (qAdd (qMul c2 c2) (qMul s2 s2))
          (qMul (qOfInt 2)
            (qAdd (qMul c1 c2) (qMul s1 s2)))))) ∧
  (∀ c1 s1 : RatV3,
    qEq (prob4 c1 s1 c1 s1)
      (qMul (qOfInt 4) (qAdd (qMul c1 c1) (qMul s1 s1)))) ∧
  (∀ c1 s1 : RatV3, qEq (prob4 c1 s1 (qNeg c1) (qNeg s1)) qZero) ∧
  (∀ c1 s1 : RatV3,
    qEq (prob4 c1 s1 (qNeg s1) c1)
      (qMul (qOfInt 2) (qAdd (qMul c1 c1) (qMul s1 s1))))

/-!
## D. the block cards

@block D.IT.11.1 | Declared Corpus-Ratio Liquid-Drop Readout Fissility Predicates | Definition | Math
@type op("isSubCrit"), op("isSupCrit") : NN times NN -> op("Prop")
@semantics op("isSubCrit")(Z, A) <=> 3 Z Z < A op("ar1") ; op("isSupCrit")(Z, A) <=> A op("ar2") < 3 Z Z
@basis D.BT.1.1, D.QB.14.2, D.QB.7.3, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2
@math The sub-critical predicate is 3 Z^2 < A ar1 and the super-critical predicate is A ar2 < 3 Z^2, where ar1 and ar2 are the committed lower and upper rational endpoints of 1/alpha_AR. Both predicates use only strict-order and multiplication on exact rational shares, so the fissility test is cleared and division-free.
@phys The Bohr-Wheeler criticality test is x_fis = Z^2/(A alpha_AR/3), so x_fis < 1 is 3 Z^2 < A/alpha_AR. The two predicates bracket the unknown 1/alpha_AR from below and above, which makes the verdicts uniform over the whole QB.14 inverse-alpha interval. The corpus-derived liquid-drop functional (a_v = ln2/(6 h_0), a_a = 1/(6 h_0), a_s = (27/26) a_v, rho_nuc = (26/45)(h_0/ln2), a_c = 3 alpha/(5 rho_nuc), from the IT12 discrete Weizsaecker and IT13 T.IT.13.1-T.IT.13.3) is cleared against the QB.14 inverse-alpha bracket; the empirical nuclide identifiers 208Pb, 238U, 292Hs, 294Ds, 298Fl, 294Og, 304Ubn, 310Ubh, 384Ubh, 398Unq and 422Uqh name the tested isotopes strictly for comparison.
@decl Qubiticks.IT11.isSubCrit
@decl Qubiticks.IT11.isSupCrit

@block T.IT.11.1 | Declared Corpus-Ratio Liquid-Drop Readout Fissility and the Superheavy Landscape | Theorem | Math
@stmt op("magicSO")(4) = 82 and op("magicSO")(5) = 126 and op("magicSO")(6) = 184 and op("magicSO")(7) = 258 ; op("isSubCrit")(82, 208) and op("isSubCrit")(92, 238) and op("isSubCrit")(108, 292) and op("isSubCrit")(110, 294) and op("isSubCrit")(114, 298) and op("isSubCrit")(126, 384) ; op("isSupCrit")(118, 294) and op("isSupCrit")(120, 304) and op("isSupCrit")(126, 310) and op("isSupCrit")(140, 398) and op("isSupCrit")(164, 422)
@basis D.IT.11.1, T.QB.7.3, D.QB.7.3, D.QB.14.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2
@math The QB.7 magic closures are 82, 126, 184 and 258. At the QB.14 inverse-alpha bracket the strictly sub-critical nuclei are Pb-208, U-238, Hs-292, Ds-294, Fl-298 and the doubly-magic (126, 258) pocket Ubh-384. The strictly super-critical nuclei are Og-294, Ubn-304, Ubh-310 at (126, 184), the N = 258 valley nucleus Unq-398 and the proposed second-island candidate Uqh-422. Every assertion is a closed rational or natural comparison and is decided by the kernel.
@phys The QB.7 doubly-magic N = 184 island (Z = 108 to 114) lies strictly below the Bohr-Wheeler threshold. The doubly-magic N = 258 pocket at Z = 126 is also fissility-stable as a bare fissility statement, so a second island is not excluded by fission alone; the beta valley in the next theorem supplies the obstruction. The companion labels 310Ubh and 398Unq show where the fissility and horizon arguments separate. The corpus-derived liquid-drop functional (a_v = ln2/(6 h_0), a_a = 1/(6 h_0), a_s = (27/26) a_v, rho_nuc = (26/45)(h_0/ln2), a_c = 3 alpha/(5 rho_nuc), from the IT12 discrete Weizsaecker and IT13 T.IT.13.1-T.IT.13.3) is cleared against the QB.14 inverse-alpha bracket; the empirical nuclide identifiers 208Pb, 238U, 292Hs, 294Ds, 298Fl, 294Og, 304Ubn, 310Ubh, 384Ubh, 398Unq and 422Uqh name the tested isotopes strictly for comparison.
@proof op("magicSO")(4) = 82 and op("magicSO")(5) = 126 and op("magicSO")(6) = 184 and op("magicSO")(7) = 258 | [D.IT.11.1, T.QB.7.3, D.QB.7.3, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2]
@proof op("isSubCrit")(82, 208) and op("isSubCrit")(92, 238) and op("isSubCrit")(108, 292) and op("isSubCrit")(110, 294) and op("isSubCrit")(114, 298) and op("isSubCrit")(126, 384) | [D.IT.11.1, D.QB.14.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2]
@proof op("isSupCrit")(118, 294) and op("isSupCrit")(120, 304) and op("isSupCrit")(126, 310) and op("isSupCrit")(140, 398) and op("isSupCrit")(164, 422) | [D.IT.11.1, D.QB.14.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2]
@decl Qubiticks.IT11.IT11_zero_fit_fissility_landscape

@block D.IT.11.2 | Cleared Beta-Valley Windows | Definition | Math
@type op("ln2Lo4"), op("ln2Hi4") : bb(Q) ; op("cubeBracket") : NN times bb(Q) times bb(Q) -> op("Prop") ; op("valleyGt"), op("valleyLt") : NN times NN times bb(Q) -> op("Prop") ; op("valleyWindow") : NN times NN times NN times bb(Q) times bb(Q) -> op("Prop") ; op("valleyRedL"), op("valleyRedR") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("radiusCertL"), op("radiusCertR") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("ln2Lo4") := 6931/10000 ; op("ln2Hi4") := 6932/10000 ; op("cubeBracket")(A, r_l, r_h) <=> r_l^3 < A^2 and A^2 < r_h^3 ; op("valleyGt")(Z_l, A, r_h) <=> Z_l (52 op("ar1") + 81 op("ln2Hi4") r_h) < A 26 op("ar1") ; op("valleyLt")(Z_h, A, r_l) <=> A 26 op("ar2") < Z_h (52 op("ar2") + 81 op("ln2Lo4") r_l) ; op("valleyWindow")(A, Z_l, Z_h, r_l, r_h) <=> op("cubeBracket")(A, r_l, r_h) and op("valleyGt")(Z_l, A, r_h) and op("valleyLt")(Z_h, A, r_l) ; op("valleyRedL")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) := 26 op("invA") ((4 op("aa") + op("cA")) op("Z") - 2 op("aa") op("A")) - 2 op("aa") ((52 op("invA") + 81 op("ln2") op("r")) op("Z") - 26 op("invA") op("A")) ; op("valleyRedR")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) := 26 op("invA") op("Z") (op("cA") - op("ac") op("r")) + 26 op("r") op("Z") (op("ac") op("invA") - 6 op("aS")) + 6 op("r") op("Z") (26 op("aS") - 27 op("av")) + 162 op("r") op("Z") (op("av") - op("aa") op("ln2")) ; op("radiusCertL")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho")) := 130 op("h0") (op("ac") op("invA") - 6 op("aS")) ; op("radiusCertR")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho")) := -5 op("ac") op("invA") (45 op("ln2") op("rho") - 26 op("h0")) + 45 op("ln2") (5 op("rho") op("invA") op("ac") - 3) - 135 (6 op("h0") op("av") - op("ln2")) - 30 op("h0") (26 op("aS") - 27 op("av"))
@basis D.BT.1.1, D.QB.14.2, T.QB.14.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2
@math The outward four-digit enclosures are 6931/10000 < 2 < 6932/10000 and this bracket is used only at its two endpoints. The cube predicate compares r_l^3 < A^2 < r_h^3. The cleared lower valley bound is Z_l (52 ar1 + 81 ln2Hi4 r_h) < 26 A ar1, and the cleared upper bound is 26 A ar2 < Z_h (52 ar2 + 81 ln2Lo4 r_l). The window predicate combines the cube bracket with both bounds.
@phys The beta valley is written for c = 81 ln 2/(26 invA_AR) and (2 + c A^(2/3)) Z_val = A, cleared against 1/alpha_AR and ln 2. The four-digit ln 2 bracket is deliberately outward, so every window certified here holds on the entire QB.14 inverse-alpha interval. The cube endpoint r_h supplies the rigorous upper bound on A^(2/3), not a decimal evaluation. The beta-valley windows evaluate the corpus-derived liquid-drop functional (a_v = ln2/(6 h_0), a_a = 1/(6 h_0), a_s = (27/26) a_v, rho_nuc = (26/45)(h_0/ln2), a_c = 3 alpha/(5 rho_nuc), from the IT12 discrete Weizsaecker and the IT13 Platonic d<=3 partition) on the corpus AT4/QB7/QB14 shares, and the empirical nuclide identifiers 208Pb, 238U, 292Hs, 294Ds, 298Fl, 294Og, 304Ubn, 310Ubh, 384Ubh, 398Unq and 422Uqh are plain natural-number pairs evaluated against the corpus inequality and named after empirical nuclides strictly for comparison; the coefficients (a_v, a_a, a_s, rho_nuc, a_c derive from the IT12 discrete Weizsaecker and the IT13 Platonic d<=3 partition).
@decl Qubiticks.IT11.ln2Lo4
@decl Qubiticks.IT11.ln2Hi4
@decl Qubiticks.IT11.cubeBracket
@decl Qubiticks.IT11.valleyGt
@decl Qubiticks.IT11.valleyLt
@decl Qubiticks.IT11.valleyWindow
@decl Qubiticks.IT11.valleyRedL
@decl Qubiticks.IT11.valleyRedR
@decl Qubiticks.IT11.radiusCertL
@decl Qubiticks.IT11.radiusCertR

@block T.IT.11.2 | Beta Valley, N = 184 and the N = 258 Horizon Collision | Theorem | Math
@stmt op("ln2Lo4") < op("ln2LoT") and op("ln2HiT") < op("ln2Hi4") ; op("valleyWindow")(292, 108, 109, 44, 441/10) and op("valleyWindow")(310, 113, 115, 457/10, 459/10) ; op("valleyWindow")(384, 135, 137, 264/5, 529/10) and op("valleyWindow")(398, 139, 141, 54, 271/5) ; op("isSupCrit")(140, 398) and op("ar2") < 138 and 138 < 139 and 115 < 126 and 126 < 135 and 139 < 140 and 140 < 141 ; forall op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A") : bb(Q)[i] ; op("valleyRedL")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) = op("valleyRedR")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) ; forall op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho") : bb(Q)[i] ; op("radiusCertL")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho")) = op("radiusCertR")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho"))
@basis D.IT.11.2, D.IT.11.1, D.QB.14.2, D.QB.14.1, T.QB.14.1, T.AT.6.3, T.IT.9.2, T.IT.10.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1
@math The four outward ln 2 enclosures are 6931/10000 < ln2LoT < ln2HiT < 6932/10000. The certified cube brackets and valley windows are: 44^3 < 292^2 < (441/10)^3 with 108 < Z_val(292) < 109; (457/10)^3 < 310^2 < (459/10)^3 with 113 < Z_val(310) < 115; (264/5)^3 < 384^2 < (529/10)^3 with 135 < Z_val(384) < 137; and 54^3 < 398^2 < (271/5)^3 with 139 < Z_val(398) < 141. The actual charges 126 of Ubh-310 and Ubh-384 sit respectively above 115 and below 135, while 140 lies in (139, 141). Hence the N = 258 valley is fission-supercritical and, because ar2 < 138 < 139 < Z_val(398), lies above the AT.6 horizon. The two exact liquid-drop bridges close universally over the symbolic shares: the valley-reduction certificate 26 invA ((4 aa + cA) Z - 2 aa A) - 2 aa ((52 invA + 81 ln2 r) Z - 26 invA A) = 26 invA Z (cA - ac r) + 26 r Z (ac invA - 6 aS) + 6 r Z (26 aS - 27 av) + 162 r Z (av - aa ln2), and the radius-to-Coulomb certificate 130 h0 (ac invA - 6 aS) = -5 ac invA (45 ln2 rho - 26 h0) + 45 ln2 (5 rho invA ac - 3) - 135 (6 h0 av - ln2) - 30 h0 (26 aS - 27 av). Under the declared liquid-drop ratios (av = aa ln2, 26 aS = 27 av, ac invA = 6 aS, cA = ac r) the first collapses the valley equation and the second pins the Coulomb coefficient from 6 h0 av = ln2, 45 ln2 rho = 26 h0, 5 rho invA ac = 3 and 26 aS = 27 av.
@phys At N = 184 the corpus-derived liquid-drop functional from IT12/IT13 valley charge lies inside (108, 109): this is the real island, sub-critical and below the radiative horizon. Ubh-310 (Z = 126, N = 184) is more than eleven protons above its valley and therefore beta-stable only by strong-interaction barriers, not by the valley. For N = 258 the valley charge rises above 139 while the AT.6 electronic horizon sits at 138, so the proton-rich valley is both fission-supercritical and electronically supraliminal; the second island fails. The beta-valley windows evaluate the corpus-derived liquid-drop functional (a_v = ln2/(6 h_0), a_a = 1/(6 h_0), a_s = (27/26) a_v, rho_nuc = (26/45)(h_0/ln2), a_c = 3 alpha/(5 rho_nuc), from the IT12 discrete Weizsaecker and the IT13 Platonic d<=3 partition) on the corpus AT4/QB7/QB14 shares, and the empirical nuclide identifiers 208Pb, 238U, 292Hs, 294Ds, 298Fl, 294Og, 304Ubn, 310Ubh, 384Ubh, 398Unq and 422Uqh are plain natural-number pairs evaluated against the corpus inequality and named after empirical nuclides strictly for comparison; the coefficients (a_v, a_a, a_s, rho_nuc, a_c derive from the IT12 discrete Weizsaecker and the IT13 Platonic d<=3 partition).
@proof op("ln2Lo4") < op("ln2LoT") and op("ln2HiT") < op("ln2Hi4") | [D.IT.11.2, D.QB.14.1, D.BT.1.1]
@proof op("valleyWindow")(292, 108, 109, 44, 441/10) and op("valleyWindow")(310, 113, 115, 457/10, 459/10) | [D.IT.11.2, D.QB.14.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2]
@proof op("valleyWindow")(384, 135, 137, 264/5, 529/10) and op("valleyWindow")(398, 139, 141, 54, 271/5) | [D.IT.11.2, D.QB.14.2, D.BT.1.1, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2]
@proof op("isSupCrit")(140, 398) and op("ar2") < 138 and 138 < 139 and 115 < 126 and 126 < 135 and 139 < 140 and 140 < 141 | [D.IT.11.1, D.IT.11.2, T.AT.6.3, T.IT.9.2, T.IT.10.2, D.QB.14.2, D.BT.1.1]
@proof forall op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A") : bb(Q)[i] ; op("valleyRedL")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) = op("valleyRedR")(op("av"), op("aa"), op("aS"), op("ac"), op("ln2"), op("invA"), op("r"), op("cA"), op("Z"), op("A")) | [D.IT.11.2, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2, D.BT.1.1]
@proof forall op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho") : bb(Q)[i] ; op("radiusCertL")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho")) = op("radiusCertR")(op("h0"), op("ac"), op("invA"), op("aS"), op("av"), op("ln2"), op("rho")) | [D.IT.11.2, D.AT.4.1, T.AT.4.4, D.IT.9.1, T.IT.9.2, D.BT.1.1]
@decl Qubiticks.IT11.IT11_beta_valley_and_horizon_collision

@block D.IT.11.3 | Lyapunov Steps and Two-Slit Probability | Definition | Math
@type op("lyapStep"), op("lyapAddStep") : bb(Q) times bb(Q) times bb(Q) -> op("Prop") ; op("lyapR4") : bb(Q) -> bb(Q) ; op("prob4") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q)
@semantics op("lyapStep")(r, x, y) <=> y = r x ; op("lyapAddStep")(d, l, l') <=> l' = l + d ; op("lyapR4")(r) := (r^2)^2 ; op("prob4")(c_1, s_1, c_2, s_2) := (c_1 + c_2)^2 + (s_1 + s_2)^2
@basis D.BT.1.1, T.BT.1.1
@math The multiplicative step predicate is y = r x and the additive step predicate is l' = l + d. The fourth Lyapunov multiplier is r^4 = (r^2)^2. The two-slit share is prob4 = (c_1 + c_2)^2 + (s_1 + s_2)^2, the squared modulus of the coherent sum of the two slits.
@phys The four-step telescoping is the exact repeated-step law for a constant multiplicative or additive Lyapunov share. The graph-ket interference uses the coherent sum of the two slit amplitudes; the persistence, vacuum and choice specialisations are the three extremal path-ket cases.
@decl Qubiticks.IT11.lyapStep
@decl Qubiticks.IT11.lyapAddStep
@decl Qubiticks.IT11.lyapR4
@decl Qubiticks.IT11.prob4

@block T.IT.11.3 | Capacity Lock, Lyapunov Telescope and Graph-Ket Interference | Theorem | Math
@stmt 64 = 4 C_q and 2^64 = C_q^C_q ; forall r, x_0, x_1, x_2, x_3, x_4 : bb(Q) ; op("lyapStep")(r, x_0, x_1) ==> op("lyapStep")(r, x_1, x_2) ==> op("lyapStep")(r, x_2, x_3) ==> op("lyapStep")(r, x_3, x_4) ==> x_4 = op("lyapR4")(r) x_0 ; forall l_0, l_1, l_2, l_3, l_4, d : bb(Q) ; op("lyapAddStep")(d, l_0, l_1) ==> op("lyapAddStep")(d, l_1, l_2) ==> op("lyapAddStep")(d, l_2, l_3) ==> op("lyapAddStep")(d, l_3, l_4) ==> l_4 - l_0 = 4 d ; forall c_1, s_1, c_2, s_2 : bb(Q) ; op("prob4")(c_1, s_1, c_2, s_2) = (c_1^2 + s_1^2) + ((c_2^2 + s_2^2) + 2 (c_1 c_2 + s_1 s_2)) ; forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, c_1, s_1) = 4 (c_1^2 + s_1^2) ; forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, -c_1, -s_1) = 0 ; forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, -s_1, c_1) = 2 (c_1^2 + s_1^2)
@basis D.IT.11.3, T.BT.1.1, D.BT.1.1, T.IT.10.2
@math The capacity lock is 64 = 4 C_q and 2^64 = C_q to the power C_q. Four multiplicative Lyapunov steps with common r give x_4 = r^4 x_0, and four additive steps with common d give l_4 - l_0 = 4 d. The interference identity is prob4(c_1, s_1, c_2, s_2) = (c_1^2 + s_1^2) + (c_2^2 + s_2^2) + 2 (c_1 c_2 + s_1 s_2). The three specialisations are 4 (c_1^2 + s_1^2) for persistence (c_2 = c_1, s_2 = s_1), 0 for the vacuum (c_2 = -c_1, s_2 = -s_1), and 2 (c_1^2 + s_1^2) for the choice or virtual pole (c_2 = -s_1, s_2 = c_1). On the circle these are 4, 0 and 2, hence squared amplitudes 1, 0 and 1/2.
@phys The capacity lock records 2^64 = C_q to the power C_q, the full graph-ket path count. The Lyapunov telescope is exact over every rational share. The three interference readings are the persistence, vacuum and choice cases of the two-slit graph ket: constructive diagonal persistence doubles both amplitudes, the vacuum path cancels, and the virtual choice path is orthogonal to the diagonal one.
@proof 64 = 4 C_q and 2^64 = C_q^C_q | [T.BT.1.1, D.BT.1.1]
@proof forall r, x_0, x_1, x_2, x_3, x_4 : bb(Q) ; op("lyapStep")(r, x_0, x_1) ==> op("lyapStep")(r, x_1, x_2) ==> op("lyapStep")(r, x_2, x_3) ==> op("lyapStep")(r, x_3, x_4) ==> x_4 = op("lyapR4")(r) x_0 | [D.IT.11.3, D.BT.1.1]
@proof forall l_0, l_1, l_2, l_3, l_4, d : bb(Q) ; op("lyapAddStep")(d, l_0, l_1) ==> op("lyapAddStep")(d, l_1, l_2) ==> op("lyapAddStep")(d, l_2, l_3) ==> op("lyapAddStep")(d, l_3, l_4) ==> l_4 - l_0 = 4 d | [D.IT.11.3, D.BT.1.1]
@proof forall c_1, s_1, c_2, s_2 : bb(Q) ; op("prob4")(c_1, s_1, c_2, s_2) = (c_1^2 + s_1^2) + ((c_2^2 + s_2^2) + 2 (c_1 c_2 + s_1 s_2)) | [D.IT.11.3, D.BT.1.1]
@proof forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, c_1, s_1) = 4 (c_1^2 + s_1^2) ; forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, -c_1, -s_1) = 0 ; forall c_1, s_1 : bb(Q) ; op("prob4")(c_1, s_1, -s_1, c_1) = 2 (c_1^2 + s_1^2) | [D.IT.11.3, D.BT.1.1]
@decl Qubiticks.IT11.IT11_lyapunov_telescoping_and_graph_ket_interference

-/

end IT11

end Qubiticks
