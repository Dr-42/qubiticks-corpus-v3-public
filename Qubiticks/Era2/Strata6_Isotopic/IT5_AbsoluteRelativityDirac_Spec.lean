import Qubiticks.Era2.Strata6_Isotopic.IT3_AbsoluteRelativity_Spec
import Qubiticks.Era2.Strata5_Atomic.AT1_BivectorDirac_Spec

/-!
Era 2 • Strata 6 (Isotopic) — IT.5 — SPEC: the absolute-relativity Dirac operator
on `(C^2)_spin ⊗ (C^2)_omega ⊗ (C^2)_iso`.

The tier builds the literal `8 x 8` Gaussian matrices of the co-rotating
Kerr/ADM ⊗ isospin Dirac operator and proves three things exactly.

  * **The Clifford algebra.**  The three `A_a = s_a ⊗ s_2 ⊗ I_2` satisfy
    `A_a^2 = I_8` and pairwise anticommute; `B_T = I_2 ⊗ s_1 ⊗ I_2` and
    `G_5 = I_2 ⊗ s_3 ⊗ I_2` are involutions anticommuting with every `A_a` and
    with each other.  The spin generators `2 S_k = s_k ⊗ I_2 ⊗ I_2` close the
    exact `su(2)` rotation algebra with the doubled convention
    `[2S_1, 2S_2] = 2i (2S_3)`, commute with `B_T` and `G_5`, and satisfy the
    Mashhoon spin-orbit invariance `[2S_3, A_3] = 0` together with
    `[2S_3, A_1] = 2i A_2` and `[2S_3, A_2] = -2i A_1`.

  * **The chiral weak sector.**  `P_L = (I_8 + G_5)/2` and `P_R = (I_8 - G_5)/2`
    are complementary orthogonal projectors; the chiral ladders
    `V_± = P_L (I_4 ⊗ τ_±)` are strictly nilpotent (`V_±^2 = 0`), decouple from
    the right-handed projector (`V_± P_R = 0`), are spin independent
    (`[2S_k, V_±] = 0`), and close the chiral `su(2)_L` algebra
    `[V_+, V_-] = 2 P_L T_3` with `P_R [V_+, V_-] = 0`.  Electric charge
    `Q = T_3 + Y` and the vector coupling `g_V = T_3 - Q/2` are exact on the
    lepton, quark and nucleon doublets.

  * **The mass shell.**  With the isospin-weighted mass matrices
    `B_up = I_2 ⊗ s_1 ⊗ E_00` and `B_dn = I_2 ⊗ s_1 ⊗ E_11` (whose squares are
    the two isospin projectors `P_up`, `P_dn`), the co-rotating operator
    `H_0 = N · (p_1 A_1 + p_2 A_2 + p_3 A_3 + m_up B_up + m_dn B_dn)` satisfies
    the **universal** symbolic identity
    `H_0 · H_0 = N^2 · ((p_1^2 + p_2^2 + p_3^2) · I_8 + m_up^2 · P_up + m_dn^2 · P_dn)`
    for arbitrary `RatV3` parameters, and the `IT3` observation-defect
    mass-shell split `m_obs^2 + m_leak^2 = m^2` with
    `3 m_obs^2 m_leak^2 = 12 ε (1 - 4 ε) m^4`.

The mass-shell identity is proved **structurally**, never by a `64`-entry
normal-form table: the five pieces are square-summed in two groups
(`P_mom` and `M_iso`), the six cross-anticommutators vanish from the closed
constant identities, and one final square-sum collapses the pair.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace IT5

open Qubiticks

/-! ## A. the eight-dimensional carrier and the Clifford generators -/

/-- The `2 x 2` identity, named locally so the tensor products read in order. -/
def i2 : Mat2 := sigma 0

/-- The first Pauli direction. -/
def p1m : Mat2 := sigma 1

/-- The second Pauli direction. -/
def p2m : Mat2 := sigma 2

/-- The third Pauli direction. -/
def p3m : Mat2 := sigma 3

/-- The `8 x 8` identity on the triple tensor carrier. -/
def I8m : GMat 8 := mOne 8

/-- The spin factor `A_a = s_a ⊗ s_2 ⊗ I_2` of the Dirac operator. -/
def Am (a : Fin 3) : GMat 8 :=
  AT1.kron42 (kron (sigma (QB0.succ3 a)) p2m) i2

/-- The weak isospin direction `B_T = I_2 ⊗ s_1 ⊗ I_2`. -/
def BTm : GMat 8 := AT1.kron42 (kron i2 p1m) i2

/-- The chirality direction `G_5 = I_2 ⊗ s_3 ⊗ I_2`. -/
def G5m : GMat 8 := AT1.kron42 (kron i2 p3m) i2

/-- The doubled spin generator `2 S_k = s_k ⊗ I_2 ⊗ I_2`, kept integral so that
no division enters the rotation algebra. -/
def S2m (k : Fin 3) : GMat 8 :=
  AT1.kron42 (kron (sigma (QB0.succ3 k)) i2) i2

/-- The upper isospin projector on the last factor. -/
def E00 : Mat2 := fun i j => if i.val = 0 ∧ j.val = 0 then gOne else gZero

/-- The lower isospin projector on the last factor. -/
def E11 : Mat2 := fun i j => if i.val = 1 ∧ j.val = 1 then gOne else gZero

/-- The upper isospin mass insertion `B_up = I_2 ⊗ s_1 ⊗ E_00`. -/
def BUp : GMat 8 := AT1.kron42 (kron i2 p1m) E00

/-- The lower isospin mass insertion `B_dn = I_2 ⊗ s_1 ⊗ E_11`. -/
def BDn : GMat 8 := AT1.kron42 (kron i2 p1m) E11

/-- The upper isospin projector `P_up = I_4 ⊗ E_00` on the eight-dimensional
carrier. -/
def PUp : GMat 8 := AT1.kron42 (kron i2 i2) E00

/-- The lower isospin projector `P_dn = I_4 ⊗ E_11`. -/
def PDn : GMat 8 := AT1.kron42 (kron i2 i2) E11

/-- The doubled anticommutator `{X, Y} = X Y + Y X`. -/
def acm8 (X Y : GMat 8) : GMat 8 := mAdd (mMul X Y) (mMul Y X)

/-- The doubled commutator `[X, Y] = X Y - Y X`. -/
def cmm8 (X Y : GMat 8) : GMat 8 := mSub (mMul X Y) (mMul Y X)

/-- The imaginary unit doubled, as the exact Gaussian share `2 i`. -/
def g2i : GaussianRat := gMul (gOfRat qTwo) gI

/-- The Clifford algebra of the eight-dimensional carrier together with the
exact spin rotation algebra.  The three direction matrices `A_a` square to the
identity and anticommute pairwise; `B_T` and `G_5` are involutions that
anticommute with every `A_a` and with one another; the doubled spin generators
`2 S_k` close `su(2)` with the structure constant `2i`, commute with `B_T` and
`G_5`, and satisfy the Mashhoon spin-orbit invariance condition. -/
def IT5_ar_dirac_clifford_and_spin_commutators_stmt : Prop :=
  mEq (mMul (Am 0) (Am 0)) I8m ∧
  mEq (mMul (Am 1) (Am 1)) I8m ∧
  mEq (mMul (Am 2) (Am 2)) I8m ∧
  mEq (mMul BTm BTm) I8m ∧
  mEq (mMul G5m G5m) I8m ∧
  mEq (acm8 (Am 0) (Am 1)) (mZero 8) ∧
  mEq (acm8 (Am 0) (Am 2)) (mZero 8) ∧
  mEq (acm8 (Am 1) (Am 2)) (mZero 8) ∧
  mEq (acm8 (Am 0) BTm) (mZero 8) ∧
  mEq (acm8 (Am 1) BTm) (mZero 8) ∧
  mEq (acm8 (Am 2) BTm) (mZero 8) ∧
  mEq (acm8 (Am 0) G5m) (mZero 8) ∧
  mEq (acm8 (Am 1) G5m) (mZero 8) ∧
  mEq (acm8 (Am 2) G5m) (mZero 8) ∧
  mEq (acm8 BTm G5m) (mZero 8) ∧
  mEq (cmm8 (S2m 0) (S2m 1)) (mScale g2i (S2m 2)) ∧
  mEq (cmm8 (S2m 1) (S2m 2)) (mScale g2i (S2m 0)) ∧
  mEq (cmm8 (S2m 2) (S2m 0)) (mScale g2i (S2m 1)) ∧
  mEq (cmm8 (S2m 0) BTm) (mZero 8) ∧
  mEq (cmm8 (S2m 1) BTm) (mZero 8) ∧
  mEq (cmm8 (S2m 2) BTm) (mZero 8) ∧
  mEq (cmm8 (S2m 0) G5m) (mZero 8) ∧
  mEq (cmm8 (S2m 1) G5m) (mZero 8) ∧
  mEq (cmm8 (S2m 2) G5m) (mZero 8) ∧
  mEq (cmm8 (S2m 2) (Am 0)) (mScale g2i (Am 1)) ∧
  mEq (cmm8 (S2m 2) (Am 1)) (mScale (gNeg g2i) (Am 0)) ∧
  mEq (cmm8 (S2m 2) (Am 2)) (mZero 8) ∧
  mEq (acm8 BUp BDn) (mZero 8) ∧
  mEq (mMul BUp BUp) PUp ∧
  mEq (mMul BDn BDn) PDn ∧
  mEq (acm8 (Am 0) BUp) (mZero 8) ∧
  mEq (acm8 (Am 1) BUp) (mZero 8) ∧
  mEq (acm8 (Am 2) BUp) (mZero 8) ∧
  mEq (acm8 (Am 0) BDn) (mZero 8) ∧
  mEq (acm8 (Am 1) BDn) (mZero 8) ∧
  mEq (acm8 (Am 2) BDn) (mZero 8) ∧
  mEq (mAdd PUp PDn) I8m

/-! ## B. the chiral weak sector and the doublet charges -/

/-- The left-handed projector `P_L = (I_8 + G_5)/2`. -/
def PLm : GMat 8 := mScale gHalf (mAdd I8m G5m)

/-- The right-handed projector `P_R = (I_8 - G_5)/2`. -/
def PRm : GMat 8 := mScale gHalf (mSub I8m G5m)

/-- The isospin raising matrix `τ_+` on the last factor. -/
def tauUp : Mat2 := fun i j => if i.val = 0 ∧ j.val = 1 then gOne else gZero

/-- The isospin lowering matrix `τ_-` on the last factor. -/
def tauDn : Mat2 := fun i j => if i.val = 1 ∧ j.val = 0 then gOne else gZero

/-- The chiral weak ladder `V_+ = P_L (I_4 ⊗ τ_+)`. -/
def Vp : GMat 8 := mMul PLm (AT1.kron42 (kron i2 i2) tauUp)

/-- The chiral weak ladder `V_- = P_L (I_4 ⊗ τ_-)`. -/
def Vm : GMat 8 := mMul PLm (AT1.kron42 (kron i2 i2) tauDn)

/-- The doubled isospin generator `2 T_3 = I_4 ⊗ s_3`. -/
def T3d : GMat 8 := AT1.kron42 (kron i2 i2) p3m

/-- A doublet's hypercharge, given as an exact share. -/
def hyperY (Y : RatV3) : RatV3 := Y

/-- The electric charge of an isospin component: `Q = T_3 + Y`, with `T_3` the
exact share `±1/2`. -/
def chargeQ (upl : Bool) (Y : RatV3) : RatV3 :=
  qAdd (if upl then qHalf else qNeg qHalf) (hyperY Y)

/-- The vector coupling `g_V = T_3 - Q/2`. -/
def coupGV (upl : Bool) (Y : RatV3) : RatV3 :=
  qSub (if upl then qHalf else qNeg qHalf) (qMul qHalf (chargeQ upl Y))

/-- The chiral weak sector.  The two chiral projectors are complementary and
orthogonal; the chiral ladders are strictly nilpotent, decouple from the
right-handed side, are spin independent, and close the chiral `su(2)_L` algebra
against `2 P_L T_3` with a vanishing right-handed image. -/
def IT5_ar_dirac_chiral_weak_and_doublets_stmt : Prop :=
  mEq (mMul PLm PLm) PLm ∧
  mEq (mMul PRm PRm) PRm ∧
  mEq (mMul PLm PRm) (mZero 8) ∧
  mEq (mAdd PLm PRm) I8m ∧
  mEq (mMul Vp Vp) (mZero 8) ∧
  mEq (mMul Vm Vm) (mZero 8) ∧
  mEq (mMul Vp PRm) (mZero 8) ∧
  mEq (mMul Vm PRm) (mZero 8) ∧
  mEq (cmm8 (S2m 0) Vp) (mZero 8) ∧
  mEq (cmm8 (S2m 1) Vp) (mZero 8) ∧
  mEq (cmm8 (S2m 2) Vp) (mZero 8) ∧
  mEq (cmm8 Vp Vm) (mMul PLm T3d) ∧
  mEq (mMul PRm (cmm8 Vp Vm)) (mZero 8) ∧
  qEq (chargeQ true (⟨-1, 2, by decide⟩ : RatV3)) qZero ∧
  qEq (chargeQ false (⟨-1, 2, by decide⟩ : RatV3)) (qNeg qOne) ∧
  qEq (coupGV true (⟨-1, 2, by decide⟩ : RatV3)) qHalf ∧
  qEq (coupGV false (⟨-1, 2, by decide⟩ : RatV3)) qZero ∧
  qEq (chargeQ true (⟨1, 6, by decide⟩ : RatV3))
      (⟨2, 3, by decide⟩ : RatV3) ∧
  qEq (chargeQ false (⟨1, 6, by decide⟩ : RatV3))
      (⟨-1, 3, by decide⟩ : RatV3) ∧
  qEq (coupGV true (⟨1, 6, by decide⟩ : RatV3))
      (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (coupGV false (⟨1, 6, by decide⟩ : RatV3))
      (⟨-1, 3, by decide⟩ : RatV3) ∧
  qEq (chargeQ true (⟨1, 2, by decide⟩ : RatV3)) qOne ∧
  qEq (chargeQ false (⟨1, 2, by decide⟩ : RatV3)) qZero ∧
  qEq (coupGV true (⟨1, 2, by decide⟩ : RatV3)) qZero ∧
  qEq (coupGV false (⟨1, 2, by decide⟩ : RatV3)) (qNeg qHalf)

/-! ## C. the mass shell and the `IT3` defect split -/

/-- The three-momentum block `P_mom = p_1 A_1 + p_2 A_2 + p_3 A_3`. -/
def Pmom (q1 q2 q3 : RatV3) : GMat 8 :=
  mAdd (mAdd (mScale (gOfRat q1) (Am 0)) (mScale (gOfRat q2) (Am 1)))
       (mScale (gOfRat q3) (Am 2))

/-- The isospin mass block `M_iso = m_up B_up + m_dn B_dn`. -/
def Miso (mu md : RatV3) : GMat 8 :=
  mAdd (mScale (gOfRat mu) BUp) (mScale (gOfRat md) BDn)

/-- The co-rotating Kerr/ADM ⊗ isospin Dirac operator
`H_0 = N · (P_mom + M_iso)`. -/
def H0 (N q1 q2 q3 mu md : RatV3) : GMat 8 :=
  mScale (gOfRat N) (mAdd (Pmom q1 q2 q3) (Miso mu md))

/-- The squared three-momentum share `p_1^2 + p_2^2 + p_3^2`. -/
def pSq (q1 q2 q3 : RatV3) : RatV3 :=
  qAdd (qAdd (qMul q1 q1) (qMul q2 q2)) (qMul q3 q3)

/-- The right-hand side of the mass-shell identity. -/
def H0sq (N q1 q2 q3 mu md : RatV3) : GMat 8 :=
  mScale (gOfRat (qMul N N))
    (mAdd (mAdd (mScale (gOfRat (pSq q1 q2 q3)) I8m)
                (mScale (gOfRat (qMul mu mu)) PUp))
          (mScale (gOfRat (qMul md md)) PDn))

/-- The observation-mass square `m_obs^2 = (1 - 4 eps) m^2`. -/
def mObsSq (m eps : RatV3) : RatV3 :=
  qMul (qSub qOne (qMul qFour eps)) (qMul m m)

/-- The leakage-mass square `m_leak^2 = 4 eps m^2`. -/
def mLeakSq (m eps : RatV3) : RatV3 := qMul (qMul qFour eps) (qMul m m)

/-- The `IT3` observation defect `12 eps (1 - 4 eps)`. -/
def it3Defect (eps : RatV3) : RatV3 :=
  qMul (qMul (qOfInt 12) eps) (qSub qOne (qMul qFour eps))

/-- The universal mass shell.  For arbitrary exact shares the co-rotating Dirac
operator squares to the lapse square times the sum of the momentum square on the
identity, the up-mass square on the upper isospin projector and the down-mass
square on the lower one; and the `IT3` observation defect splits the mass square
into an observed part and a leaking part whose product is the defect. -/
def IT5_ar_dirac_kerr_mass_shell_and_it3_defect_stmt : Prop :=
  (∀ N q1 q2 q3 mu md : RatV3,
      mEq (mMul (H0 N q1 q2 q3 mu md) (H0 N q1 q2 q3 mu md))
          (H0sq N q1 q2 q3 mu md)) ∧
  (∀ m eps : RatV3,
      qEq (qAdd (mObsSq m eps) (mLeakSq m eps)) (qMul m m)) ∧
  (∀ m eps : RatV3,
      qEq (qMul qThree (qMul (mObsSq m eps) (mLeakSq m eps)))
          (qMul (it3Defect eps) (qMul (qMul m m) (qMul m m))))

/-! ## D. the block cards

@block D.IT.5.1 | Absolute-Relativity Dirac Carrier and Clifford Generators | Definition | Math
@type op("Am") : [3] -> op("Mat")(8) ; op("BT"), op("G5"), op("S2"), op("BUp"), op("BDn"), op("PUp"), op("PDn") : [3] -> op("Mat")(8) ; op("PL"), op("PR"), op("Vp"), op("Vm"), op("T3d") : op("Mat")(8) ; op("Pmom") : bb(Q)[i]^3 -> op("Mat")(8) ; op("Miso") : bb(Q)[i]^2 -> op("Mat")(8) ; op("H0") : bb(Q)[i]^6 -> op("Mat")(8) ; op("H0sq") : bb(Q)[i]^6 -> op("Mat")(8) ; op("pSq") : bb(Q)[i]^3 -> bb(Q)[i] ; op("mObsSq"), op("mLeakSq") : bb(Q)[i]^2 -> bb(Q)[i] ; op("it3Defect") : bb(Q)[i] -> bb(Q)[i]
@semantics op("Am")(a) := op("kron")(op("kron")(sigma_a, sigma_2), I_2) ; op("BT") := op("kron")(op("kron")(I_2, sigma_1), I_2) ; op("G5") := op("kron")(op("kron")(I_2, sigma_3), I_2) ; op("S2")(k) := op("kron")(op("kron")(sigma_k, I_2), I_2) ; op("BUp") := op("kron")(op("kron")(I_2, sigma_1), E_(0 0)) ; op("BDn") := op("kron")(op("kron")(I_2, sigma_1), E_(1 1)) ; op("PUp") := op("kron")(I_4, E_(0 0)) ; op("PDn") := op("kron")(I_4, E_(1 1)) ; op("PL") := (1/2)(I_8 + op("G5")) ; op("PR") := (1/2)(I_8 - op("G5")) ; op("Vp") := op("PL")(op("kron")(I_4, tau_+)) ; op("Vm") := op("PL")(op("kron")(I_4, tau_-)) ; op("T3d") := op("kron")(I_4, sigma_3) ; op("Pmom")(q) := q_1 op("Am")(1) + q_2 op("Am")(2) + q_3 op("Am")(3) ; op("Miso")(m) := m_(u) op("BUp") + m_(d) op("BDn") ; op("H0")(N, q, m) := N (op("Pmom")(q) + op("Miso")(m)) ; op("pSq")(q) := q_1^2 + q_2^2 + q_3^2 ; op("H0sq")(N, q, m) := N^2 (op("pSq")(q) I_8 + m_(u)^2 op("PUp") + m_(d)^2 op("PDn")) ; op("mObsSq")(m, e) := (1 - 4 e) m^2 ; op("mLeakSq")(m, e) := 4 e m^2 ; op("it3Defect")(e) := 12 e (1 - 4 e)
@basis D.BT.3.3, D.BT.1.1, D.QB.0.2
@math The carrier is a triple tensor product of the spin, weak-isospin and isotopic two-level factors, so every generator is a literal eight-by-eight Gaussian matrix. The three direction matrices carry the weak isospin factor and the second Pauli direction; the chirality and weak directions are the third and first Pauli directions on the middle factor; and the two mass insertions are the first Pauli direction on the middle factor cut against the two isospin projectors on the last. The co-rotating operator is the lapse times the sum of the momentum and mass blocks.
@phys The eight-dimensional carrier is the absolute-relativity internal space: spin, weak isospin and the isotopic doublet, and the co-rotating operator is the Dirac operator read in the frame that turns with the horizon.
@decl Qubiticks.IT5.i2
@decl Qubiticks.IT5.p1m
@decl Qubiticks.IT5.p2m
@decl Qubiticks.IT5.p3m
@decl Qubiticks.IT5.I8m
@decl Qubiticks.IT5.Am
@decl Qubiticks.IT5.BTm
@decl Qubiticks.IT5.G5m
@decl Qubiticks.IT5.S2m
@decl Qubiticks.IT5.E00
@decl Qubiticks.IT5.E11
@decl Qubiticks.IT5.BUp
@decl Qubiticks.IT5.BDn
@decl Qubiticks.IT5.PUp
@decl Qubiticks.IT5.PDn
@decl Qubiticks.IT5.acm8
@decl Qubiticks.IT5.cmm8
@decl Qubiticks.IT5.g2i
@decl Qubiticks.IT5.PLm
@decl Qubiticks.IT5.PRm
@decl Qubiticks.IT5.tauUp
@decl Qubiticks.IT5.tauDn
@decl Qubiticks.IT5.Vp
@decl Qubiticks.IT5.Vm
@decl Qubiticks.IT5.T3d
@decl Qubiticks.IT5.hyperY
@decl Qubiticks.IT5.chargeQ
@decl Qubiticks.IT5.coupGV
@decl Qubiticks.IT5.Pmom
@decl Qubiticks.IT5.Miso
@decl Qubiticks.IT5.H0
@decl Qubiticks.IT5.pSq
@decl Qubiticks.IT5.H0sq
@decl Qubiticks.IT5.mObsSq
@decl Qubiticks.IT5.mLeakSq
@decl Qubiticks.IT5.it3Defect

@block T.IT.5.1 | Clifford Algebra and Exact Spin Commutators | Theorem | Math
@stmt op("Am")(a)^2 = I_8 ; op("BT")^2 = I_8 ; op("G5")^2 = I_8 ; { op("Am")(a), op("Am")(b) } = 0 (a != b) ; { op("Am")(a), op("BT") } = 0 ; { op("Am")(a), op("G5") } = 0 ; { op("BT"), op("G5") } = 0 ; [2 op("S2")(1), 2 op("S2")(2)] = 2 i (2 op("S2")(3)) ; [2 op("S2")(3), op("Am")(1)] = 2 i op("Am")(2) ; [2 op("S2")(3), op("Am")(3)] = 0
@basis D.IT.5.1, D.BT.3.3
@math The three direction matrices square to the identity and pairwise anticommute, and the weak and chirality directions are involutions anticommuting with all of them and with each other, so the five matrices generate a Clifford algebra. The doubled spin generators close the rotation algebra with structure constant two i, commute with the weak and chirality directions, and satisfy the spin-orbit invariance that leaves the third direction unturned.
@phys The Clifford algebra is what makes the square of the Dirac operator a mass shell rather than an operator with cross terms, and the spin algebra commuting with the chirality is what keeps the weak sector chiral.
@proof op("Am")(a)^2 = I_8 ; op("BT")^2 = I_8 ; op("G5")^2 = I_8 | [D.IT.5.1]
@proof { op("Am")(a), op("Am")(b) } = 0 (a != b) ; { op("Am")(a), op("BT") } = 0 ; { op("BT"), op("G5") } = 0 | [D.IT.5.1, D.BT.3.3]
@proof [2 op("S2")(1), 2 op("S2")(2)] = 2 i (2 op("S2")(3)) ; [2 op("S2")(3), op("Am")(1)] = 2 i op("Am")(2) | [D.IT.5.1]
@decl Qubiticks.IT5.IT5_ar_dirac_clifford_and_spin_commutators

@block T.IT.5.2 | Chiral Weak Sector and Doublet Charges | Theorem | Math
@stmt op("PL")^2 = op("PL") ; op("PR")^2 = op("PR") ; op("PL") op("PR") = 0 ; op("PL") + op("PR") = I_8 ; op("Vp")^2 = 0 ; op("Vm")^2 = 0 ; op("Vp") op("PR") = 0 ; [op("Vp"), op("Vm")] = op("PL") op("T3d") ; op("Q") = op("T3d")/2 + op("Y") ; op("gV") = op("T3d")/2 - op("Q")/2
@basis D.IT.5.1, D.BT.1.1
@math The two chiral projectors are complementary and orthogonal, the chiral ladders are strictly nilpotent and decouple from the right-handed side, the ladders are blind to spin, and their commutator closes onto twice the left-handed third generator with a vanishing right-handed image. Electric charge is the third generator plus the hypercharge and the vector coupling is the third generator minus half the charge, evaluated exactly on the lepton, quark and nucleon doublets.
@phys Only the left-handed ladder couples, which is the chiral content of the weak interaction, and the three doublets carry the three exact charge patterns of the leptons, the quarks and the nucleon.
@proof op("PL")^2 = op("PL") ; op("PR")^2 = op("PR") ; op("PL") op("PR") = 0 ; op("PL") + op("PR") = I_8 | [D.IT.5.1]
@proof op("Vp")^2 = 0 ; op("Vm")^2 = 0 ; op("Vp") op("PR") = 0 ; op("Vm") op("PR") = 0 | [D.IT.5.1]
@proof [op("Vp"), op("Vm")] = op("PL") op("T3d") ; op("PR") [op("Vp"), op("Vm")] = 0 | [D.IT.5.1, D.BT.1.1]
@decl Qubiticks.IT5.IT5_ar_dirac_chiral_weak_and_doublets

@block T.IT.5.3 | Universal Mass Shell and Observation-Defect Split | Theorem | Math
@stmt forall N, p_1, p_2, p_3, m_(u), m_(d) : bb(Q)[i] ; op("H0") op("H0") = N^2 (op("pSq") I_8 + m_(u)^2 op("PUp") + m_(d)^2 op("PDn")) ; forall m, e : bb(Q)[i] ; op("mObsSq") + op("mLeakSq") = m^2 ; 3 op("mObsSq") op("mLeakSq") = op("it3Defect") m^4
@basis D.IT.5.1, D.BT.1.1
@math The co-rotating Dirac operator squares, for every set of exact symbolic shares, to the lapse square times the sum of the squared momentum on the identity and the two squared masses on the two isospin projectors. The observation defect then splits the mass square into an observed share and a leaking share whose product is exactly the defect times the fourth power of the mass.
@phys The square of the co-rotating operator is the mass shell, so the dispersion relation is exact rather than approximated, and the splitting into observed and leaking shares is where the observation defect of the previous tier enters the mass itself.
@proof forall N, p_1, p_2, p_3, m_(u), m_(d) : bb(Q)[i] ; op("H0") op("H0") = N^2 (op("pSq") I_8 + m_(u)^2 op("PUp") + m_(d)^2 op("PDn")) | [D.IT.5.1]
@proof forall m, e : bb(Q)[i] ; op("mObsSq") + op("mLeakSq") = m^2 | [D.IT.5.1, D.BT.1.1]
@proof 3 op("mObsSq") op("mLeakSq") = op("it3Defect") m^4 | [D.IT.5.1]
@decl Qubiticks.IT5.IT5_ar_dirac_kerr_mass_shell_and_it3_defect
-/

end IT5

end Qubiticks
