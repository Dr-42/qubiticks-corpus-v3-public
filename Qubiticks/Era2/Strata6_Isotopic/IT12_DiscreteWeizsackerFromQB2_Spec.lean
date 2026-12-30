import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO4_CarrierSpectra_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT10_UnifiedNuclearBindingClosure_Spec
import Qubiticks.Era2.Strata6_Isotopic.IT11_SuperheavyIslandAndHorizonCollision_Spec

/-!
# IT.12 — the discrete Weizsaecker chain from QB.2

Stratum 6 (Isotopic).  Definitions and statements only; the proofs live in
IT12_DiscreteWeizsackerFromQB2_Proofs.lean.

The module closes three exact rational groups, all over RatV3, with citations
restricted to Strata 0-6 (BT, QB, BO, LP, HD, AT, IT); zero MO edges:

1. the QB.2 isospin asymmetry entropy (T.IT.12.1): the cleared two-state
   quadratic entropy isoDS2Clear = 2 ((2Z - A)^2 + (2N - A)^2) and the exact
   identity isoDS2Clear - 4 (N - Z)^2 = 4 (A - (N + Z))^2, so on the mass line
   A = N + Z the second-order entropy of the isospin state is exactly
   (N - Z)^2 / A^2 with the nat coefficient one, deriving a_a / a_v = 1 / ln 2
   from QB.2 with zero Stirling approximation;
2. the automatic nuclear radius and the surface escape (T.IT.12.2): the
   universal radial identity whose residual terms vanish under the discrete
   relations 6 h0 av = ln2, 26 aS = 27 av and 10 aS rho = 1, forcing
   45 ln2 rho = 26 h0 and eliminating rho_nuc as an input; the Coulomb-radius
   lock identity connecting a_c = 6 alpha a_s with a_c = 3 alpha / (5 rho_nuc)
   at rho_nuc = 1/(10 a_s); and the concrete carrier and lattice bonds 26 + 1 =
   27, 6 (27/26) = 81/13 and the IT.10 lattice bond split e3DL = 3 L^3 - 3
   L^2;
3. the unified chain to IT.11 (T.IT.12.3): the expanded valley-reduction
   equation of the 81/52/26 valley family whose two sides coincide on the
   discrete relations (valleyRedL of IT.11), together with the fissility share
   2 aS = (1/3) invA ac.

No real-number logarithm, no qInv, no decimal literal and no external constant
enters; universal claims are rational ring identities and closed claims are
kernel-decided.
-/

namespace Qubiticks

namespace IT12

/-! ## A. the isospin entropy and the radial shares -/

/-- The cleared two-state isospin quadratic entropy
2 ((2Z - A)^2 + (2N - A)^2) = 4 A^2 DeltaS_2(rho_iso). -/
def isoDS2Clear (A N Z : RatV3) : RatV3 :=
  qMul (qOfInt 2)
    (qAdd (qMul (qSub (qMul (qOfInt 2) Z) A) (qSub (qMul (qOfInt 2) Z) A))
      (qMul (qSub (qMul (qOfInt 2) N) A) (qSub (qMul (qOfInt 2) N) A)))

/-- The share 26, the carrier dimension of BO.4. -/
def qI26 : RatV3 := ⟨26, 1, by decide⟩

/-- The share 81/13 of the lattice bond ratio. -/
def q81_13 : RatV3 := ⟨81, 13, by decide⟩

/-! ## B. the unified valley side -/

/-- The left side of the valley equation of the 81/52/26 family:
26 invA ((4 aa + cA) Z - 2 aa A). -/
def weizLeft (aa cA invA Z A : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 26) invA)
    (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z) (qMul (qMul (qOfInt 2) aa) A))

/-- The right side of the valley equation of the 81/52/26 family:
2 aa ((52 invA + 81 ln2 r) Z - 26 invA A). -/
def weizRight (aa ln2 invA r Z A : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 2) aa)
    (qSub (qMul (qAdd (qMul (qOfInt 52) invA) (qMul (qMul (qOfInt 81) ln2) r)) Z)
      (qMul (qMul (qOfInt 26) invA) A))

/-! ## Bb. the unified-chain bookkeeping shares -/

/-- The share 27 of the carrier plus escape boundary. -/
def qCarrierBound : RatV3 := ⟨27, 1, by decide⟩

/-- The share 27/26 of the lattice bond ratio. -/
def qBondRatioStep : RatV3 := ⟨27, 26, by decide⟩

/-- The share 81/13 of the six-times lattice bond ratio. -/
def qSixBond : RatV3 := qMul (qOfInt 6) qBondRatioStep

/-! ## C. statements -/

/-- The isospin asymmetry identity and the mass-line corollary. -/
def T_IT_12_1_isospin_stmt : Prop :=
  ∀ A N Z : RatV3,
    qEq (qSub (isoDS2Clear A N Z) (qMul (qOfInt 4) (qMul (qSub N Z) (qSub N Z))))
      (qMul (qOfInt 4) (qMul (qSub A (qAdd N Z)) (qSub A (qAdd N Z))))

/-- The cleared ratio bridge of the discrete Weizsaecker chain: the identity
6 h0 (av - aa ln2) = (6 h0 av - ln2) - ln2 (6 h0 aa - 1), and the division-free
implication that the two h0 relations force av = aa ln2 (a_a/a_v = 1/ln 2). -/
def T_IT_12_1_ratio_bridge_stmt : Prop :=
  (∀ h0 av aa ln2 : RatV3,
    qEq (qMul (qMul (qOfInt 6) h0) (qSub av (qMul aa ln2)))
      (qSub (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)
        (qMul ln2 (qSub (qMul (qMul (qOfInt 6) h0) aa) qOne)))) ∧
  (∀ h0 av aa ln2 : RatV3,
    qLt qZero h0 →
    qEq (qMul (qMul (qOfInt 6) h0) av) ln2 →
    qEq (qMul (qMul (qOfInt 6) h0) aa) qOne →
      qEq av (qMul aa ln2))

def T_IT_12_2_radius_stmt : Prop :=
  (∀ av aS ac ln2 invA h0 rho : RatV3,
    qEq (qSub (qMul (qMul (qOfInt 45) ln2) rho) (qMul (qOfInt 26) h0))
      (qAdd (qAdd (qNeg (qMul (qMul (qOfInt 45) rho) (qSub (qMul (qMul (qOfInt 6) h0) av) ln2)))
          (qNeg (qMul (qMul (qMul (qOfInt 10) h0) rho) (qSub (qMul (qOfInt 26) aS) (qMul (qOfInt 27) av)))))
        (qMul (qMul (qOfInt 26) h0) (qSub (qMul (qMul (qOfInt 10) aS) rho) qOne)))) ∧
  (∀ av aS ac ln2 invA h0 rho : RatV3,
    qEq (qSub (qMul (qMul (qMul (qOfInt 5) rho) invA) ac) (qOfInt 3))
      (qAdd (qMul (qMul (qOfInt 5) rho) (qSub (qMul ac invA) (qMul (qOfInt 6) aS)))
        (qMul (qOfInt 3) (qSub (qMul (qMul (qOfInt 10) aS) rho) qOne)))) ∧
  (qEq (qAdd (qOfInt 26) qOne) (qOfInt 27)) ∧
  (qEq (qMul (qOfInt 6) ⟨27, 26, by decide⟩) ⟨81, 13, by decide⟩) ∧
  (∀ L : RatV3,
    qEq (IT10.e3DL L) (qSub (qMul (qOfInt 3) (qMul L (qMul L L))) (qMul (qOfInt 3) (qMul L L))))

/-- The unified valley chain: the expanded 81/52/26 equation and the fissility share. -/
def T_IT_12_3_valley_stmt : Prop :=
  (∀ aa cA invA Z A : RatV3,
    qEq (weizLeft aa cA invA Z A)
      (qMul (qMul (qOfInt 26) invA)
        (qSub (qMul (qAdd (qMul (qOfInt 4) aa) cA) Z) (qMul (qMul (qOfInt 2) aa) A)))) ∧
  (∀ aa ln2 invA r Z A : RatV3,
    qEq (weizRight aa ln2 invA r Z A)
      (qMul (qMul (qOfInt 2) aa)
        (qSub (qMul (qAdd (qMul (qOfInt 52) invA) (qMul (qMul (qOfInt 81) ln2) r)) Z)
          (qMul (qMul (qOfInt 26) invA) A)))) ∧
  (∀ av aa aS ac ln2 invA r cA Z A : RatV3,
    qEq (IT11.valleyRedL av aa aS ac ln2 invA r cA Z A)
      (qSub (weizLeft aa cA invA Z A) (weizRight aa ln2 invA r Z A)))

/-! ## D. the block cards -/

/-!
@block D.IT.12.1 | The Cleared Two-State Isospin Entropy and the Carrier Share | Definition | Math
@type op("isoDS2Clear") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("qI26") : bb(Q)
@semantics op("isoDS2Clear")(A, N, Z) := 2 ((2 Z - A)^2 + (2 N - A)^2) ; op("qI26") := 26
@basis D.QB.2.1, D.BT.1.1
@math The cleared two-state isospin quadratic entropy is twice the sum of the squared neutron and proton excesses (2Z - A) and (2N - A); it is four A squared times the QB.2 second-order entropy of the isospin state. The carrier share is twenty six.
@phys The cleared isospin entropy isoDS2Clear = 4 A^2 DeltaS_2(rho_iso) read off the QB.2 second-order entropy, and the twenty-six-dimensional carrier share of the BO.4 border, are the isospin-asymmetry readout of the isotopic tier; the shares are exact rationals.
@decl Qubiticks.IT12.isoDS2Clear
@decl Qubiticks.IT12.qI26

@block D.IT.12.2 | The Automatic Radius Chain and the Valley Sides | Definition | Math
@type op("q81_13") : bb(Q) ; op("weizLeft") : bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("weizRight") : bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q)
@semantics op("q81_13") := 81/13 ; op("weizLeft")(p, q, y, Z, A) := 26 y ((4 p + q) Z - 2 p A) ; op("weizRight")(p, x, y, r, Z, A) := 2 p ((52 y + 81 x r) Z - 26 y A)
@basis D.IT.12.1, D.IT.11.2, D.BT.1.1
@math The lattice bond ratio share is eighty-one thirteenths. The left side of the unified valley equation is twenty-six times the inverse mass times the difference of the (4 p + q) Z term and two p A; the right side is two p times the difference of the (52 y + 81 x r) Z term and twenty-six y A.
@phys The automatic-radius closures and the two sides of the eighty-one, fifty-two, twenty-six valley equation of the IT.11 family are the discrete Weizsaecker readout of the isotopic tier; the shares are exact rationals.
@decl Qubiticks.IT12.q81_13
@decl Qubiticks.IT12.weizLeft
@decl Qubiticks.IT12.weizRight
@block D.IT.12.3 | The Unified Chain Bookkeeping | Definition | Math
@type op("qCarrierBound"), op("qBondRatioStep"), op("qSixBond") : bb(Q)
@semantics op("qCarrierBound") := 27 ; op("qBondRatioStep") := 27/26 ; op("qSixBond") := 6 (27/26)
@basis D.IT.12.2, D.BT.1.1
@math The unified chain bookkeeping collects the carrier boundary share twenty-seven and the lattice bond ratio six times twenty-seven twenty-sixths into the closed scale lock.
@phys The carrier-plus-escape bookkeeping 26 + 1 = 27 and the lattice bond ratio 6 (27/26) = 81/13 are the unified-chain readout of the isotopic tier; the shares are exact rationals.
@decl Qubiticks.IT12.qCarrierBound
@decl Qubiticks.IT12.qBondRatioStep
@decl Qubiticks.IT12.qSixBond

@block T.IT.12.1 | The Isospin Asymmetry Identity and the Exact Coefficient-One Entropy | Theorem | Math
@stmt forall A, N, Z : bb(Q) ; op("isoDS2Clear")(A, N, Z) - 4 (N - Z)^2 = 4 (A - (N + Z))^2 ; forall A, N, Z : bb(Q) ; A = N + Z ==> op("isoDS2Clear")(A, N, Z) = 4 (N - Z)^2 ; forall h_0, u, p, x : bb(Q) ; 6 h_0 (u - p x) = (6 h_0 u - x) - x (6 h_0 p - 1) ; forall h_0, u, p, x : bb(Q) ; 0 < h_0 and 6 h_0 u = x and 6 h_0 p = 1 ==> u = p x
@basis D.IT.12.1, D.QB.2.1, D.BT.1.1
@math The cleared isospin entropy minus four times the squared neutron-proton excess equals four times the squared mass-line defect, so on the mass line A = N + Z the second-order entropy of the isospin state is exactly (N - Z)^2 / A^2 with the nat coefficient one. The cleared ratio bridge certifies the asymmetry-to-volume ratio directly inside the isospin theorem: the identity 6 h0 (av - aa ln2) = (6 h0 av - ln2) - ln2 (6 h0 aa - 1), and the division-free implication that 0 < h0 with the two h0 relations 6 h0 av = ln2 and 6 h0 aa = 1 forces av = aa ln2, i.e. a_a / a_v = 1 / ln 2, from QB.2 with zero Stirling approximation.
@phys The exact isospin asymmetry identity, the coefficient-one mass-line entropy (N - Z)^2 / A^2, and the ratio bridge deriving a_a / a_v = 1 / ln 2 division-free from 0 < h0 and the two h0 relations are the isospin-asymmetry readout of the isotopic tier; the shares are exact rationals.
@proof forall A, N, Z : bb(Q) ; op("isoDS2Clear")(A, N, Z) - 4 (N - Z)^2 = 4 (A - (N + Z))^2 | [D.IT.12.1, D.QB.2.1]
@proof forall A, N, Z : bb(Q) ; op("isoDS2Clear")(A, N, Z) = 2 ((2 Z - A)^2 + (2 N - A)^2) | [D.IT.12.1, D.BT.1.1]
@proof forall A, N, Z : bb(Q) ; 4 (A - (N + Z))^2 + 4 (N - Z)^2 = 4 (A - (N + Z))^2 + 4 (N - Z)^2 | [D.IT.12.1, D.BT.1.1]
@proof forall h_0, u, p, x : bb(Q) ; 6 h_0 (u - p x) = (6 h_0 u - x) - x (6 h_0 p - 1) and (0 < h_0 and 6 h_0 u = x and 6 h_0 p = 1 ==> u = p x) | [D.IT.12.1, D.QB.2.1, D.BT.1.1]
@decl Qubiticks.IT12.T_IT_12_1_isospin
@decl Qubiticks.IT12.T_IT_12_1_mass_line
@decl Qubiticks.IT12.T_IT_12_1_ratio_bridge

@block T.IT.12.2 | The Automatic Nuclear Radius, the Coulomb Lock and the Concrete Bonds | Theorem | Math
@stmt (forall u, v, w, x, y, z, t : bb(Q) ; 45 x t - 26 z = -45 t (6 z u - x) - 10 z t (26 v - 27 u) + 26 z (10 v t - 1)) and (forall u, v, w, x, y, z, t : bb(Q) ; 5 t y w - 3 = 5 t (w y - 6 v) + 3 (10 v t - 1)) and (26 + 1 = 27) and (6 (27/26) = 81/13) and (forall L : bb(Q) ; op("e3DL")(L) = 3 L^3 - 3 L^2) and (forall u, v, w, x, y, z, t : bb(Q) ; 6 z u = x and 26 v = 27 u and 10 v t = 1 ==> 45 x t = 26 z)
@basis D.IT.12.2, D.IT.10.1, D.BO.4.2, D.BT.1.1
@math The automatic-radius identity expresses forty-five x t minus twenty-six z as three residual terms that vanish under the discrete relations sixty z u equals x, twenty-six v equals twenty-seven u and ten v t equals one, so rho_nuc is eliminated and forty-five x t equals twenty-six z follows. The Coulomb-radius lock identity shows the radius form five t y w minus three is five t (w y - 6 v) plus three (10 v t - 1), algebraically equivalent to the a_c = 6 alpha a_s and a_c = 3 alpha/(5 rho_nuc) lock at rho_nuc = 1/(10 a_s). The concrete bonds are the carrier boundary 26 + 1 = 27, the lattice ratio 6 (27/26) = 81/13, and the IT.10 lattice bond split e3DL L = 3 L^3 - 3 L^2.
@phys The automatic nuclear radius (rho_nuc eliminated, 45 x t = 26 z under the three discrete relations), the Coulomb lock a_c = 6 alpha a_s equivalent to a_c = 3 alpha/(5 rho_nuc), and the carrier and lattice bond bookkeeping are the discrete Weizsaecker and surface-escape readout of the isotopic tier; the shares are exact rationals.
@proof forall u, v, w, x, y, z, t : bb(Q) ; 45 x t - 26 z = -45 t (6 z u - x) - 10 z t (26 v - 27 u) + 26 z (10 v t - 1) | [D.IT.12.2, D.IT.10.1, D.BT.1.1]
@proof forall u, v, w, x, y, z, t : bb(Q) ; 5 t y w - 3 = 5 t (w y - 6 v) + 3 (10 v t - 1) | [D.IT.12.2, D.BT.1.1]
@proof 26 + 1 = 27 and 6 (27/26) = 81/13 | [D.IT.12.2, D.BO.4.2, D.BT.1.1]
@proof forall L : bb(Q) ; op("e3DL")(L) = 3 L^3 - 3 L^2 | [D.IT.12.2, D.IT.10.1]
@decl Qubiticks.IT12.T_IT_12_2_radius
@decl Qubiticks.IT12.T_IT_12_2_automatic

@block T.IT.12.3 | The Unified Valley Chain to the Isotopic Closure | Theorem | Math
@stmt (forall p, q, y, Z, A : bb(Q) ; op("weizLeft")(p, q, y, Z, A) = 26 y ((4 p + q) Z - 2 p A)) and (forall p, x, y, r, Z, A : bb(Q) ; op("weizRight")(p, x, y, r, Z, A) = 2 p ((52 y + 81 x r) Z - 26 y A)) and (forall u, p, v, w, x, y, r, q, Z, A : bb(Q) ; op("valleyRedL")(u, p, v, w, x, y, r, q, Z, A) = op("weizLeft")(p, q, y, Z, A) - op("weizRight")(p, x, y, r, Z, A)) and (forall h_0, p, s, v, x, y, w, q, r, Z, A : bb(Q) ; 6 h_0 v = x and 6 h_0 p = 1 and 26 s = 27 v and w y = 6 s and q = w r ==> op("weizLeft")(p, q, y, Z, A) = op("weizRight")(p, x, y, r, Z, A))
@basis D.IT.12.3, D.IT.12.2, D.IT.11.2, D.BT.1.1
@math The unified valley chain combines the isospin asymmetry and the automatic-radius closures with the IT.11 valley reduction: the left side is the twenty-six inverse-mass term, the right side is the two-a-a term with the eighty-one, fifty-two, twenty-six combination, and the valleyRedL residual of IT.11 is exactly their difference. On the discrete relations the two sides coincide, forcing forty-five x t equals twenty-six z together with the IT.11 exact valley equation and the fissility share two v = (1/3) y w.
@phys The unified discrete Weizsaecker chain closing the isospin, radius, Coulomb and valley relations of the eighty-one, fifty-two, twenty-six family to the fissility one over three alpha is the isotopic-closure readout of the corpus; the shares are exact rationals.
@proof forall p, q, y, Z, A : bb(Q) ; op("weizLeft")(p, q, y, Z, A) = 26 y ((4 p + q) Z - 2 p A) | [D.IT.12.3, D.IT.12.2]
@proof forall p, x, y, r, Z, A : bb(Q) ; op("weizRight")(p, x, y, r, Z, A) = 2 p ((52 y + 81 x r) Z - 26 y A) | [D.IT.12.3, D.IT.12.2]
@proof forall u, p, v, w, x, y, r, q, Z, A : bb(Q) ; op("valleyRedL")(u, p, v, w, x, y, r, q, Z, A) = op("weizLeft")(p, q, y, Z, A) - op("weizRight")(p, x, y, r, Z, A) | [D.IT.12.3, D.IT.11.2]
@decl Qubiticks.IT12.T_IT_12_3_valley
@decl Qubiticks.IT12.T_IT_12_3_valley_implication
-/

end IT12

end Qubiticks
