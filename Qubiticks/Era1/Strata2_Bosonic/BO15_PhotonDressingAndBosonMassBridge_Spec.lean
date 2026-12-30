import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB11_ARFlybyAndRelativeNegentropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO13_PhotonKineticSchurAndARCarrier_Spec

/-!
# BO.15 — Photon dressing and the boson mass bridge

Stratum 2 (Bosonic).  Definitions and statements only; the proofs live in
BO15_PhotonDressingAndBosonMassBridge_Proofs.lean.

The module reads the 25D/26D EM resolvents of BO.13 (p25, d25, p26, d26) off
their already-cleared rational forms and closes, in exact rational arithmetic:

- the rank-1 Lippmann-Schwinger difference G_26(g) - G_25(g) with the exact
  cancellation of the lambda = 16 zero mode (T.BO.15.1),
- the floor-axis Gaussian chiral denominator dChiral(b) = (ib)(1+ib)(25+ib)(26+ib)
  with its cleared real/imaginary parts, squared norm and the projection-free
  chiral certificate that evaluates to QB14.numG(b^2)/QB14.denG(b^2) (T.BO.15.1),
- the one-qubit linear dressing 1 + DeltaG_AR read from the QB.14 epsilon
  bracket, giving the kernel-certified M_Z windows of sin^2 theta_W and g_2
  (T.BO.15.2),
- the Rung-1 electroweak mass-square ladder 16 : 25 : 36 : 49 with the scale-free
  H/W and H/Z ratios, the latter re-certified on the AR-dressed Weinberg angle
  (T.BO.15.3).

Every statement is a conjunction of closed rational claims and universal
clear-pole identities; no real-number logarithm, no qInv and no external
constant enters.
-/

namespace Qubiticks

namespace BO15

/-! ## A. the floor-axis Gaussian chiral denominator -/

/-- The floor-axis Gaussian chiral denominator dChiral(b) = (ib)(1+ib)(25+ib)(26+ib)
on the imaginary floor axis g = ib. -/
def dChiral (b : RatV3) : GaussianRat :=
  gMul (gMul (qZero, b) (gAdd gOne (qZero, b)))
    (gMul (gAdd (gOfRat (qOfInt 25)) (qZero, b)) (gAdd (gOfRat (qOfInt 26)) (qZero, b)))

/-- The squared norm of the floor-axis denominator: (Re dChiral)^2 + (Im dChiral)^2. -/
def dNorm2 (b : RatV3) : RatV3 :=
  qAdd (qMul (dChiral b).1 (dChiral b).1) (qMul (dChiral b).2 (dChiral b).2)

/-- T.BO.15.1: the exact cleared rank-1 Lippmann-Schwinger difference of the 26D
and 25D EM resolvents, the floor-axis Gaussian chiral identities and the exact
3-mode decomposition of the dressed carrier. -/
def BO15_rank1_lippmann_schwinger_and_floor_axis_chiral_stmt : Prop :=
  (∀ g : RatV3,
    qEq (qSub (qMul (BO13.p26 g) (BO13.d25 g)) (qMul (BO13.p25 g) (BO13.d26 g)))
      (qNeg (qMul (qMul (qMul g (qAdd g (qOfInt 16))) (qAdd g (qOfInt 16)))
        (qAdd g (qOfInt 25))))) ∧
  (∀ g : RatV3,
    qEq (qMul (qSub (qMul (BO13.p26 g) (BO13.d25 g)) (qMul (BO13.p25 g) (BO13.d26 g)))
        (qMul (qMul (qMul g (qAdd g qOne)) (qAdd g (qOfInt 25))) (qAdd g (qOfInt 26))))
      (qNeg (qMul (BO13.d25 g) (BO13.d26 g)))) ∧
  (∀ b : RatV3,
    qEq (dChiral b).1 (qNeg (qMul (qMul b b) (qSub (qOfInt 701) (qMul b b))))) ∧
  (∀ b : RatV3,
    qEq (dChiral b).2 (qMul b (qSub (qOfInt 650) (qMul (qOfInt 52) (qMul b b))))) ∧
  (∀ b : RatV3,
    qEq (dNorm2 b)
      (qMul (qMul b b)
        (qMul (qAdd qOne (qMul b b))
          (qMul (qAdd (qOfInt 625) (qMul b b)) (qAdd (qOfInt 676) (qMul b b)))))) ∧
  (∀ b : RatV3,
    qEq (qMul (qMul (qMul (qAdd qOne (qMul b b)) (qAdd (qOfInt 625) (qMul b b)))
          (qAdd (qOfInt 676) (qMul b b))) (qNeg (dChiral b).1))
      (qMul (qSub (qOfInt 701) (qMul b b)) (dNorm2 b))) ∧
  (∀ b : RatV3, qEq (gConj (qZero, b)).1 qZero) ∧
  (∀ e : RatV3,
    qEq (qAdd
        (qSub (qMul (qAdd e (qOfInt 625)) (qAdd e (qOfInt 676)))
          (qMul (qMul (qOfInt 25) (qAdd e qOne)) (qAdd e (qOfInt 676))))
        (qMul (qMul (qOfInt 24) (qAdd e qOne)) (qAdd e (qOfInt 625))))
      (qMul (qOfInt 600) (QB14.numG e)))

/-! ## B. the one-qubit dressing window certificates -/

/-- The AR-dressed Weinberg-angle window lower certificate at e:
23114 dot.c 13 dot.c denG(e) < 3 dot.c 100000 dot.c oneG(e). -/
def s2wWin23114 (e : RatV3) : Prop :=
  qLt (qMul (qMul (qOfInt 23114) (qOfInt 13)) (QB14.denG e))
      (qMul (qMul (qOfInt 3) (qOfInt 100000)) (QB14.oneG e))

/-- The AR-dressed Weinberg-angle window upper certificate at e:
3 dot.c 100000 dot.c oneG(e) < 23115 dot.c 13 dot.c denG(e). -/
def s2wWin23115 (e : RatV3) : Prop :=
  qLt (qMul (qMul (qOfInt 3) (qOfInt 100000)) (QB14.oneG e))
      (qMul (qMul (qOfInt 23115) (qOfInt 13)) (QB14.denG e))

/-- The AR-dressed g2 window lower certificate at e:
65199 dot.c 49 dot.c oneG(e) < 32 dot.c 100000 dot.c denG(e). -/
def g2Win65199 (e : RatV3) : Prop :=
  qLt (qMul (qMul (qOfInt 65199) (qOfInt 49)) (QB14.oneG e))
      (qMul (qMul (qOfInt 32) (qOfInt 100000)) (QB14.denG e))

/-- The AR-dressed g2 window upper certificate at e:
32 dot.c 100000 dot.c denG(e) < 65200 dot.c 49 dot.c oneG(e). -/
def g2Win65200 (e : RatV3) : Prop :=
  qLt (qMul (qMul (qOfInt 32) (qOfInt 100000)) (QB14.denG e))
      (qMul (qMul (qOfInt 65200) (qOfInt 49)) (QB14.oneG e))

/-- T.BO.15.2: the anti-double-resummation separation of the linear dressing and
the kernel-certified M_Z windows of sin^2 theta_W and g_2 on the QB.14 bracket. -/
def BO15_one_qubit_photon_dressing_and_mz_couplings_stmt : Prop :=
  (∀ d : RatV3,
    qEq (qSub qOne (qMul (qAdd qOne d) (qSub qOne d))) (qMul d d)) ∧
  s2wWin23114 QB14.eps10Hi ∧
  s2wWin23115 QB14.eps10Lo ∧
  g2Win65199 QB14.eps10Lo ∧
  g2Win65200 QB14.eps10Hi

/-! ## C. the rung-1 boson mass-square ladder shares -/

/-- The W boson linear mass fraction mWFrac = m_W/v = (16/28)^2 = 16/49 = (4/7)^2, matching m_W = g_2 v / 2 with g_2 = 32/49. -/
def mWFrac : RatV3 := ⟨16, 49, by decide⟩

/-- The H boson mass fraction mHFrac = m_H/v = (20/28)^2 = 25/49 = (5/7)^2. -/
def mHFrac : RatV3 := ⟨25, 49, by decide⟩

/-- The t mass fraction mtFrac = m_t/v = (24/28)^2 = 36/49 = (6/7)^2. -/
def mtFrac : RatV3 := ⟨36, 49, by decide⟩

/-- The vacuum mass fraction vFrac = (v/v)^2 = (28/28)^2 = 49/49 = 1. -/
def vFrac : RatV3 := ⟨49, 49, by decide⟩

/-- The Higgs quartic share lamH = 625/4802 = (1/2)(5/7)^4 = (1/2)(20/28)^4. -/
def lamH : RatV3 := ⟨625, 4802, by decide⟩

/-- The top Yukawa square share yt0Sq = 2592/2401 = 2 mtFrac^2, the QB.7 share. -/
def yt0Sq : RatV3 := ⟨2592, 2401, by decide⟩

/-- The scale-free H/W ratio rHW = 25/16. -/
def rHW : RatV3 := ⟨25, 16, by decide⟩

/-- The scale-free H/Z-squared floor rHZ2Floor = 3125/1664 = (25/16)^2 (1 - s2wFloor). -/
def rHZ2Floor : RatV3 := ⟨3125, 1664, by decide⟩

/-- T.BO.15.3: the exact rung-1 electroweak mass-square ladder and the
scale-free boson ratios, re-certified on the AR-dressed Weinberg angle. -/
def BO15_rung1_boson_mass_square_ladder_stmt : Prop :=
  (qEq mWFrac (qMul qHalf QB11.g2Floor)) ∧
  (qEq mWFrac (qMul (⟨4, 7, by decide⟩ : RatV3) (⟨4, 7, by decide⟩ : RatV3))) ∧
  (qEq mHFrac (qMul (⟨5, 7, by decide⟩ : RatV3) (⟨5, 7, by decide⟩ : RatV3))) ∧
  (qEq mtFrac (qMul (⟨6, 7, by decide⟩ : RatV3) (⟨6, 7, by decide⟩ : RatV3))) ∧
  (qEq vFrac (qMul (⟨7, 7, by decide⟩ : RatV3) (⟨7, 7, by decide⟩ : RatV3))) ∧
  (qEq (qMul (qOfInt 2) lamH) (qMul mHFrac mHFrac)) ∧
  (qEq lamH (qMul qHalf (qMul (qMul (⟨20, 28, by decide⟩ : RatV3) (⟨20, 28, by decide⟩ : RatV3))
    (qMul (⟨20, 28, by decide⟩ : RatV3) (⟨20, 28, by decide⟩ : RatV3))))) ∧
  (qEq yt0Sq (qMul (qOfInt 2) (qMul mtFrac mtFrac))) ∧
  (qEq yt0Sq QB7.yt0Sq) ∧
  (25 - 16 = 9 ∧ 36 - 25 = 11 ∧ 49 - 36 = 13 ∧ 11 - 9 = 2 ∧ 13 - 11 = 2) ∧
  (qEq (qMul (qOfInt 16) mHFrac) (qMul (qOfInt 25) mWFrac)) ∧
  (qEq rHZ2Floor (qMul (qMul (⟨25, 16, by decide⟩ : RatV3) (⟨25, 16, by decide⟩ : RatV3))
    (qSub qOne QB11.s2wFloor))) ∧
  (qEq rHW (⟨25, 16, by decide⟩ : RatV3)) ∧
  (qLt (⟨1877, 1000, by decide⟩ : RatV3)
    (qMul (qMul (⟨25, 16, by decide⟩ : RatV3) (⟨25, 16, by decide⟩ : RatV3))
      (qSub qOne (⟨23115, 100000, by decide⟩ : RatV3)))) ∧
  (qLt (qMul (qMul (⟨25, 16, by decide⟩ : RatV3) (⟨25, 16, by decide⟩ : RatV3))
      (qSub qOne (⟨23114, 100000, by decide⟩ : RatV3)))
    (⟨1878, 1000, by decide⟩ : RatV3)) ∧
  (qEq (qSub qOne (⟨23115, 100000, by decide⟩ : RatV3)) (⟨76885, 100000, by decide⟩ : RatV3)) ∧
  (qEq (qSub qOne (⟨23114, 100000, by decide⟩ : RatV3)) (⟨76886, 100000, by decide⟩ : RatV3))

/-! ## D. the block cards -/

/-!
@block D.BO.15.1 | Floor-Axis Gaussian Chiral Denominator | Definition | Math
@type op("dChiral") : bb(Q)[i] -> bb(Q)[i] ; op("dNorm2") : bb(Q)[i] -> bb(Q)
@semantics op("dChiral")(b) := (i b)(1 + i b)(25 + i b)(26 + i b) ; op("dNorm2")(b) := op("Re")(op("dChiral")(b))^2 + op("Im")(op("dChiral")(b))^2
@basis D.BT.3.3, D.BT.1.1
@math The floor-axis Gaussian denominator is dChiral(b) = (ib)(1 + ib)(25 + ib)(26 + ib) on the imaginary floor axis g = ib, with real part -b^2(701 - b^2) and imaginary part b(650 - 52 b^2). The squared norm is dNorm2(b) = (Re dChiral)^2 + (Im dChiral)^2 = b^2(1 + b^2)(625 + b^2)(676 + b^2), and the Cleared chiral certificate holds without any P_(nz) projection:
@phys The four factors sit on the floor axis: (0 + ib) annihilates the zero mode, while 1 + ib, 25 + ib and 26 + ib are the dressed L = 1 soft, L = 25 recoil and L = 26 breathing lines. The floor-axis naming (g = i b) and the projection-free chiral identity are physical identifications evaluated on the BO13 EM resolvent shares and the QB14 dressing shares; no subtraction of a leftover projector is needed.
@decl Qubiticks.BO15.dChiral
@decl Qubiticks.BO15.dNorm2

@block T.BO.15.1 | Rank-1 Lippmann-Schwinger and the Floor Axis | Theorem | Math
@stmt forall g : bb(Q)[i] ; op("p26")(g) dot.c op("d25")(g) - op("p25")(g) dot.c op("d26")(g) = -(g dot.c (g + 16)^2 dot.c (g + 25)) ; forall g : bb(Q)[i] ; (op("p26")(g) dot.c op("d25")(g) - op("p25")(g) dot.c op("d26")(g)) dot.c (g dot.c (g + 1) dot.c (g + 25) dot.c (g + 26)) = -(op("d25")(g) dot.c op("d26")(g)) ; forall b : bb(Q)[i] ; op("Re")(op("dChiral")(b)) = -(b^2 dot.c (701 - b^2)) ; forall b : bb(Q)[i] ; op("Im")(op("dChiral")(b)) = b dot.c (650 - 52 dot.c b^2) ; forall b : bb(Q)[i] ; op("dNorm2")(b) = b^2 dot.c (1 + b^2) dot.c (625 + b^2) dot.c (676 + b^2) ; forall b : bb(Q)[i] ; (1 + b^2) dot.c (625 + b^2) dot.c (676 + b^2) dot.c (-op("Re")(op("dChiral")(b))) = (701 - b^2) dot.c op("dNorm2")(b) ; forall b : bb(Q)[i] ; op("Re")(op("conj")(i dot.c b)) = 0 ; forall e : bb(Q)[i] ; (e + 625) dot.c (e + 676) - 25 dot.c (e + 1) dot.c (e + 676) + 24 dot.c (e + 1) dot.c (e + 625) = 600 dot.c op("numG")(e)
@basis D.BO.15.1, D.BO.13.1, T.BO.13.1, T.BO.13.3, T.BO.14.2, D.QB.14.2, D.BT.3.3, D.BT.1.1
@math Universally over g, the exact cleared rank-1 Lippmann-Schwinger difference is p26(g) d25(g) - p25(g) d26(g) = -g(g + 16)^2(g + 25), whose product with g(g + 1)(g + 25)(g + 26) is exactly -d25(g) d26(g): the lambda = 16 zero mode cancels, so G_26(g) - G_25(g) = 1/(g(g+1)(g+25)(g+26)) with the EM projection baked in. Universally over b, the floor-axis Gaussian shares are Re dChiral(b) = -b^2(701 - b^2), Im dChiral(b) = b(650 - 52 b^2), dNorm2(b) = b^2(1 + b^2)(625 + b^2)(676 + b^2), the Cleared chiral certificate (1 + b^2)(625 + b^2)(676 + b^2)(-Re dChiral(b)) = (701 - b^2) dNorm2(b) evaluates Re of the line difference on the floor axis to QB14.numG(b^2)/QB14.denG(b^2), and Re(conj(ib)) = 0 annihilates the 1/(ib) zero mode automatically. The exact 3-mode decomposition of the dressed carrier is (e + 625)(e + 676) - 25(e + 1)(e + 676) + 24(e + 1)(e + 625) = 600 numG(e) with L = 1 soft D+ <-> D-, L = 25 recoil and L = 26 breathing.
@phys The 26D EM resolvent G_26(g) minus the 25D resolvent G_25(g) evaluated on the shared p/d rational resolvents of BO13 is the rank-1 Lippmann-Schwinger readout of the channel-D+ / channel-D- bridge, with the lambda = 16 zero mode cancelled exactly; the floor-axis identification g = i b is a physical naming for the imaginary-mass continuation, and the 3-mode decomposition is the L = 1, 25, 26 spectral readout of the 26D carrier.
@proof forall g : bb(Q)[i] ; op("p26")(g) dot.c op("d25")(g) - op("p25")(g) dot.c op("d26")(g) = -(g dot.c (g + 16)^2 dot.c (g + 25)) | [D.BO.15.1, D.BO.13.1, T.BO.13.1, D.BT.1.1]
@proof forall g : bb(Q)[i] ; (op("p26")(g) dot.c op("d25")(g) - op("p25")(g) dot.c op("d26")(g)) dot.c (g dot.c (g + 1) dot.c (g + 25) dot.c (g + 26)) = -(op("d25")(g) dot.c op("d26")(g)) | [D.BO.15.1, D.BO.13.1, T.BO.13.1, D.BT.1.1]
@proof forall b : bb(Q)[i] ; op("Re")(op("dChiral")(b)) = -(b^2 dot.c (701 - b^2)) ; forall b : bb(Q)[i] ; op("Im")(op("dChiral")(b)) = b dot.c (650 - 52 dot.c b^2) | [D.BO.15.1, D.BT.3.3, D.BT.1.1]
@proof forall b : bb(Q)[i] ; op("dNorm2")(b) = b^2 dot.c (1 + b^2) dot.c (625 + b^2) dot.c (676 + b^2) | [D.BO.15.1, D.BT.3.3, D.BT.1.1]
@proof forall b : bb(Q)[i] ; (1 + b^2) dot.c (625 + b^2) dot.c (676 + b^2) dot.c (-op("Re")(op("dChiral")(b))) = (701 - b^2) dot.c op("dNorm2")(b) | [D.BO.15.1, D.BT.3.3, D.BT.1.1]
@proof forall b : bb(Q)[i] ; op("Re")(op("conj")(i dot.c b)) = 0 | [D.BO.15.1, D.BT.3.3, D.BT.1.1]
@proof forall e : bb(Q)[i] ; (e + 625) dot.c (e + 676) - 25 dot.c (e + 1) dot.c (e + 676) + 24 dot.c (e + 1) dot.c (e + 625) = 600 dot.c op("numG")(e) | [D.BO.15.1, T.BO.13.3, T.BO.14.2, D.QB.14.2, D.BT.1.1]
@decl Qubiticks.BO15.BO15_rank1_lippmann_schwinger_and_floor_axis_chiral

@block D.BO.15.2 | One-Qubit Dressing Windows | Definition | Math
@type op("s2wWin23114"), op("s2wWin23115"), op("g2Win65199"), op("g2Win65200") : bb(Q)[i] -> op("Prop")
@semantics op("s2wWin23114")(e) <=> 23114 dot.c 13 dot.c op("denG")(e) < 3 dot.c 100000 dot.c op("oneG")(e) ; op("s2wWin23115")(e) <=> 3 dot.c 100000 dot.c op("oneG")(e) < 23115 dot.c 13 dot.c op("denG")(e) ; op("g2Win65199")(e) <=> 65199 dot.c 49 dot.c op("oneG")(e) < 32 dot.c 100000 dot.c op("denG")(e) ; op("g2Win65200")(e) <=> 32 dot.c 100000 dot.c op("denG")(e) < 65200 dot.c 49 dot.c op("oneG")(e)
@basis D.QB.11.3, D.QB.14.2, D.BT.1.1
@math The four certificates clear the AR-dressed M_Z couplings onto the QB.14 dressing denominator denG(e) = (e + 1)(e + 625)(e + 676) and its cleared companion oneG(e) = denG(e) + numG(e): the Weinberg window is 23114/100000 < s2w_AR < 23115/100000 and the g2 window is 65199/100000 < g2_AR < 65200/100000, with the product g2_AR s2w_AR equal to the QB.11 floor product ewProd exactly.
@phys Equating the physical dressed coupling ratio alpha_AR/alpha_0 to the unit-capacity 1-qubit photon expectation 1 + Re[G_26(i sqrt(eps_e)) - G_25(i sqrt(eps_e))] is the rank-one chiral resolvent of the 26D carrier (T.BO.17.1), evaluated on the QB.14 epsilon bracket eps10Lo/eps10Hi; the M_Z naming of the scale is a physical identification.
@decl Qubiticks.BO15.s2wWin23114
@decl Qubiticks.BO15.s2wWin23115
@decl Qubiticks.BO15.g2Win65199
@decl Qubiticks.BO15.g2Win65200

@block T.BO.15.2 | One-Qubit Photon Dressing and MZ Couplings | Theorem | Math
@stmt forall d : bb(Q)[i] ; 1 - (1 + d) dot.c (1 - d) = d^2 ; op("s2wWin23114")(op("eps10Hi")) ; op("s2wWin23115")(op("eps10Lo")) ; op("g2Win65199")(op("eps10Lo")) ; op("g2Win65200")(op("eps10Hi"))
@basis D.BO.15.2, T.QB.14.2, D.QB.14.2, D.QB.11.3, T.QB.11.3, D.BT.1.1
@math The anti-double-resummation separation states universally that 1 - (1 + d)(1 - d) = d^2, so the linear dressing 1 + DeltaG_AR never double-counts the T_(D-) line. On the QB.14 bracket the four cleared certificates give 23114/100000 < s2w_AR < 23115/100000 and 65199/100000 < g2_AR < 65200/100000, with the lower (upper) Weinberg certificate read at eps10Hi (eps10Lo) and the lower (upper) g2 certificate read at eps10Lo (eps10Hi), matching the monotonic direction of oneG/denG.
@phys Equating the physical dressed coupling ratio alpha_AR/alpha_0 to the unit-capacity 1-qubit photon expectation 1 + Re[G_26(i sqrt(eps_e)) - G_25(i sqrt(eps_e))] is the rank-one chiral resolvent of the 26D carrier (T.BO.17.1), evaluated on the QB.14 epsilon bracket; the M_Z, W/Z/H/t naming of the electroweak scale is a physical identification, and the W and Z lines resolve to the standard gauge relations of the corpus.
@proof forall d : bb(Q)[i] ; 1 - (1 + d) dot.c (1 - d) = d^2 | [D.BO.15.2, D.BT.1.1]
@proof op("s2wWin23114")(op("eps10Hi")) ; op("s2wWin23115")(op("eps10Lo")) | [D.BO.15.2, T.QB.14.2, D.QB.14.2, D.BT.1.1]
@proof op("g2Win65199")(op("eps10Lo")) ; op("g2Win65200")(op("eps10Hi")) | [D.BO.15.2, T.QB.14.2, D.QB.14.2, D.BT.1.1]
@decl Qubiticks.BO15.BO15_one_qubit_photon_dressing_and_mz_couplings

@block D.BO.15.3 | Rung-1 Boson Mass-Square Ladder Shares | Definition | Math
@type op("mWFrac"), op("mHFrac"), op("mtFrac"), op("vFrac"), op("lamH"), op("yt0Sq"), op("rHW"), op("rHZ2Floor") : bb(Q)
@semantics op("mWFrac") := 16/49 ; op("mHFrac") := 25/49 ; op("mtFrac") := 36/49 ; op("vFrac") := 49/49 ; op("lamH") := 625/4802 ; op("yt0Sq") := 2592/2401 ; op("rHW") := 25/16 ; op("rHZ2Floor") := 3125/1664
@basis D.QB.11.3, D.QB.7.2, T.BO.9.4, D.BT.1.1
@math The mass fractions m_i/v = (N_i/28)^2 sit on the C_2 times C_2 square axis N_i/28 = (16, 20, 24, 28)/28 = (4, 5, 6, 7)/7: mWFrac = (16/28)^2 = 16/49 = (4/7)^2, mHFrac = (20/28)^2 = 25/49 = (5/7)^2, mtFrac = (24/28)^2 = 36/49 = (6/7)^2 and vFrac = (28/28)^2 = 49/49 = 1. The Higgs quartic share satisfies 2 lamH = mHFrac^2 with lamH = (1/2)(20/28)^4, the top Yukawa square is yt0Sq = 2 mtFrac^2 = 2592/2401, and the scale-free ratios are rHW = 25/16 and rHZ2Floor = 3125/1664.
@phys The W, Z, H, t electroweak mass identifications (m_W = g_2 v / 2, m_Z = m_W / cos theta_W, m_H = sqrt(2 lambda_H) v, m_t = y_t v / sqrt(2)) are standard tree-level EWSB relations evaluated on the QB7 / BO9 / QB11 collective ladder shares, with the exact mass fractions mWFrac = (4/7)^2, mHFrac = (5/7)^2, mtFrac = (6/7)^2 and vFrac = 1.
@decl Qubiticks.BO15.mWFrac
@decl Qubiticks.BO15.mHFrac
@decl Qubiticks.BO15.mtFrac
@decl Qubiticks.BO15.vFrac
@decl Qubiticks.BO15.lamH
@decl Qubiticks.BO15.yt0Sq
@decl Qubiticks.BO15.rHW
@decl Qubiticks.BO15.rHZ2Floor

@block T.BO.15.3 | Rung-1 Boson Mass Square Ladder and Scale-Free Ratios | Theorem | Math
@stmt op("mWFrac") = (1/2) dot.c op("g2Floor") ; op("mWFrac") = (4/7)^2 ; op("mHFrac") = (5/7)^2 ; op("mtFrac") = (6/7)^2 ; op("vFrac") = (7/7)^2 ; 2 dot.c op("lamH") = op("mHFrac")^2 ; op("lamH") = (1/2) dot.c (20/28)^4 ; op("yt0Sq") = 2 dot.c op("mtFrac")^2 ; op("yt0Sq") = 2592/2401 ; 25 - 16 = 9 and 36 - 25 = 11 and 49 - 36 = 13 and 11 - 9 = 2 and 13 - 11 = 2 ; 16 dot.c op("mHFrac") = 25 dot.c op("mWFrac") ; op("rHZ2Floor") = (25/16)^2 dot.c (1 - op("s2wFloor")) ; op("rHW") = 25/16 ; 1877/1000 < (25/16)^2 dot.c (1 - 23115/100000) and (25/16)^2 dot.c (1 - 23114/100000) < 1878/1000 ; 1 - 23115/100000 = 76885/100000 and 1 - 23114/100000 = 76886/100000
@basis D.BO.15.3, T.QB.7.2, D.QB.7.2, T.BO.9.4, T.BO.9.4, T.QB.11.3, D.QB.11.3, T.BO.14.2, D.QB.14.2, D.BT.1.1
@math The mass ladder m_W : m_H : m_t : v = 16 : 25 : 36 : 49 holds as mass fractions m_i/v = (N_i/28)^2 of C_2 times C_2 = 49: mWFrac = 16/49 = (1/2) g2Floor = (16/28)^2 = (4/7)^2, mHFrac = (20/28)^2 = (5/7)^2, mtFrac = (24/28)^2 = (6/7)^2 and vFrac = (28/28)^2 = (7/7)^2 = 1. The quartic locks are 2 lamH = mHFrac^2 with lamH = (1/2)(20/28)^4 (the BO.9 quartic readout) and yt0Sq = 2 mtFrac^2 = 2592/2401 (the QB.7 top Yukawa square). The first differences (25 - 16, 36 - 25, 49 - 36) = (9, 11, 13) close with constant second difference 2. The scale-free ratios hold with zero VEV input: 16 mHFrac = 25 mWFrac (m_H/m_W = 25/16), rHZ2Floor = (25/16)^2 (1 - s2wFloor) = 3125/1664, and on the AR-dressed Weinberg angle the H/Z-squared ratio sits in (1877/1000, 1878/1000) while the W/Z-squared ratio sits in (76885/100000, 76886/100000).
@phys The W, Z, H, t electroweak mass identifications (m_W = g_2 v / 2, m_Z = m_W / cos theta_W, m_H = sqrt(2 lambda_H) v, m_t = y_t v / sqrt(2)) are standard tree-level EWSB relations evaluated on the QB7 / BO9 / QB11 collective ladder shares with the exact mass fractions mWFrac = (4/7)^2, mHFrac = (5/7)^2, mtFrac = (6/7)^2 and vFrac = 1; the H/Z and W/Z windows re-certify the ratios on the AR-dressed Weinberg angle with zero VEV input and no external constant.
@proof op("mWFrac") = (1/2) dot.c op("g2Floor") ; op("mWFrac") = (4/7)^2 ; op("mHFrac") = (5/7)^2 ; op("mtFrac") = (6/7)^2 ; op("vFrac") = (7/7)^2 | [D.BO.15.3, D.QB.11.3, D.QB.7.2, D.BT.1.1]
@proof 2 dot.c op("lamH") = op("mHFrac")^2 ; op("lamH") = (1/2) dot.c (20/28)^4 | [D.BO.15.3, T.BO.9.4, T.BO.9.4, D.BT.1.1]
@proof op("yt0Sq") = 2 dot.c op("mtFrac")^2 ; op("yt0Sq") = 2592/2401 | [D.BO.15.3, T.QB.7.2, D.QB.7.2, D.BT.1.1]
@proof 25 - 16 = 9 and 36 - 25 = 11 and 49 - 36 = 13 and 11 - 9 = 2 and 13 - 11 = 2 | [D.BO.15.3, D.BT.1.1]
@proof 16 dot.c op("mHFrac") = 25 dot.c op("mWFrac") ; op("rHZ2Floor") = (25/16)^2 dot.c (1 - op("s2wFloor")) ; op("rHW") = 25/16 | [D.BO.15.3, T.QB.11.3, D.QB.11.3, D.BT.1.1]
@proof 1877/1000 < (25/16)^2 dot.c (1 - 23115/100000) and (25/16)^2 dot.c (1 - 23114/100000) < 1878/1000 ; 1 - 23115/100000 = 76885/100000 and 1 - 23114/100000 = 76886/100000 | [D.BO.15.3, T.BO.14.2, D.QB.14.2, T.QB.11.3, D.BT.1.1]
@decl Qubiticks.BO15.BO15_rung1_boson_mass_square_ladder
-/

end BO15

end Qubiticks
