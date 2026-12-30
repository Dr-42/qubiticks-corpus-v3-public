import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP4_StoneReadoutClosure_Spec

/-!
Era 1 - Strata 3 (Leptonic) - LP.6 - flavor seesaw and Orientation A:
SPEC (definitions and statements).

Pure `RatV3`, `GaussianRat` and `Nat` algebra on the committed `QB2`
(`D.QB.2.4` `deltaQ`/`deltaL`), `QB7` (`D.QB.7.1` `cosThetaB`, `D.QB.7.2`
`sin2Delta`) and `LP4` (`D.LP.4.1` `deltaM`, `T.LP.4.1`, `T.LP.4.2`) modules: the
exact 2x2 Hermitian weak-basis Cabibbo seesaw with its characteristic
expansion, level-repulsion and mixing-law certificates and the up-quark
witness (the `z1w`/`z2w` benchmark shares are external), the two-phase
Orientation A/B rotation at the 3*pi/2 horizon with the electron vacuum bounds,
and the CKM unitarity triangle Heron area law with the Jarlskog bracket and the
`54` scale lock.  The Wolfenstein parameterisation and the `z1w`/`z2w`
witness are evaluated on the committed shares; the s12/s23/s13 ladder is derived from
the LP11 one-tick Markov recursion on the computed Fin 4^3 partition (54 = 9 + 18 + 27).
Zero floats, zero division, zero square roots.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace LP6

open Qubiticks

/-! ## A. the Cabibbo seesaw and the up-quark witness -/

/-- The 2x2 Hermitian characteristic polynomial `charZ(z1,z2,h,x) = (z1-x)(z2-x) - h^2`. -/
def charZ (z1 z2 h x : RatV3) : RatV3 :=
  qSub (qMul (qSub z1 x) (qSub z2 x)) (qMul h h)

/-- The up-quark diagonal witness share `2137/100000`. -/
def z1w : RatV3 := ⟨2137, 100000, by decide⟩

/-- The second diagonal witness share `24339/100000`. -/
def z2w : RatV3 := ⟨24339, 100000, by decide⟩

/-- The off-diagonal witness share `hw = (2/9) z2w = 8113/150000`, where the
`2/9` factor is the committed `QB2.deltaL` (D.QB.2.4). -/
def hw : RatV3 := qMul QB2.deltaL z2w

/-- The lower test share `88/10000`. -/
def x88 : RatV3 := ⟨88, 10000, by decide⟩

/-- The upper test share `90/10000`. -/
def x90 : RatV3 := ⟨90, 10000, by decide⟩

/-- The share `224/1000`. -/
def q224 : RatV3 := ⟨224, 1000, by decide⟩

/-- The share `226/1000`. -/
def q226 : RatV3 := ⟨226, 1000, by decide⟩

/-- The numerator `s2Num = 4 hw^2`. -/
def s2Num : RatV3 := qMul (qOfInt 4) (qMul hw hw)

/-- The denominator `s2Den = (z2w - z1w)^2 + 4 hw^2`. -/
def s2Den : RatV3 :=
  qAdd (qMul (qSub z2w z1w) (qSub z2w z1w))
    (qMul (qOfInt 4) (qMul hw hw))

/-- The lower Cabibbo edge `f224 = 4 (224/1000)^2 (1 - (224/1000)^2)`. -/
def f224 : RatV3 :=
  qMul (qMul (qOfInt 4) (qMul q224 q224))
    (qSub qOne (qMul q224 q224))

/-- The upper Cabibbo edge `f226 = 4 (226/1000)^2 (1 - (226/1000)^2)`. -/
def f226 : RatV3 :=
  qMul (qMul (qOfInt 4) (qMul q226 q226))
    (qSub qOne (qMul q226 q226))

/-- The Cabibbo seesaw theorem of LP.6: the characteristic expansion, the
level-repulsion certificate with its Vieta consequence, the cleared eigenvector
mixing law with its implication, and the up-quark witness bracket. -/
def LP6_cabibbo_seesaw_and_up_quark_flip_stmt : Prop :=
  (∀ z1 z2 h x : RatV3,
    qEq (charZ z1 z2 h x)
      (qAdd (qSub (qMul x x) (qMul (qAdd z1 z2) x))
        (qSub (qMul z1 z2) (qMul h h)))) ∧
  (∀ z1 z2 h lm lp : RatV3,
    qEq
      (qSub (qMul (qSub lp lm) (qSub lp lm))
        (qAdd (qMul (qSub z2 z1) (qSub z2 z1))
          (qMul (qOfInt 4) (qMul h h))))
      (qSub
        (qSub (qMul (qAdd lp lm) (qAdd lp lm))
          (qMul (qAdd z1 z2) (qAdd z1 z2)))
        (qMul (qOfInt 4)
          (qSub (qMul lm lp) (qSub (qMul z1 z2) (qMul h h)))))) ∧
  (∀ z1 z2 h lm lp : RatV3,
    qEq (qAdd lm lp) (qAdd z1 z2) →
    qEq (qMul lm lp) (qSub (qMul z1 z2) (qMul h h)) →
      qEq (qMul (qSub lp lm) (qSub lp lm))
        (qAdd (qMul (qSub z2 z1) (qSub z2 z1))
          (qMul (qOfInt 4) (qMul h h)))) ∧
  (∀ z1 z2 h c s lm : RatV3,
    qEq
      (qSub (qMul h (qSub (qMul c c) (qMul s s)))
        (qMul (qMul (qSub z2 z1) c) s))
      (qAdd
        (qMul c (qSub (qMul h c) (qMul (qSub z2 lm) s)))
        (qMul s (qSub (qMul (qSub z1 lm) c) (qMul h s))))) ∧
  (∀ z1 z2 h c s lm : RatV3,
    qEq (qMul (qSub z1 lm) c) (qMul h s) →
    qEq (qMul h c) (qMul (qSub z2 lm) s) →
      qEq (qMul h (qSub (qMul c c) (qMul s s)))
        (qMul (qMul (qSub z2 z1) c) s)) ∧
  (qLt qZero (charZ z1w z2w hw x88) ∧
   qLt (charZ z1w z2w hw x90) qZero ∧
   qLt x90 z1w ∧
   qLt (qMul (qOfInt 5) (qMul x90 x90)) (qMul z1w z1w) ∧
   qLt (qMul f224 s2Den) s2Num ∧
   qLt s2Num (qMul f226 s2Den))

/-! ## B. the two-phase orientation A selection -/

/-- The Orientation A lapse share `epsA(s) = (1 + s)/4`. -/
def epsA (s : RatV3) : RatV3 := qMul (qAdd qOne s) qQuarter

/-- The Orientation B lapse share `epsB(s) = (1 - s)/4`. -/
def epsB (s : RatV3) : RatV3 := qMul (qSub qOne s) qQuarter

/-- The two-phase chiral rotation `rot3pi2(z) = (-i) z`. -/
def rot3pi2 (z : GaussianRat) : GaussianRat := gMul (gNeg gI) z

/-- The share `1/6`. -/
def q1_6 : RatV3 := ⟨1, 6, by decide⟩

/-- The share `4/3`. -/
def q4_3 : RatV3 := ⟨4, 3, by decide⟩

/-- The share `3/2`. -/
def q3_2 : RatV3 := ⟨3, 2, by decide⟩

/-- The share `157/300`. -/
def q157_300 : RatV3 := ⟨157, 300, by decide⟩

/-- The share `21/40`. -/
def q21_40 : RatV3 := ⟨21, 40, by decide⟩

/-- The share `2/9`, referenced from the committed `QB2.deltaL` (D.QB.2.4). -/
def q2_9 : RatV3 := QB2.deltaL

/-- The share `109/360`. -/
def q109_360 : RatV3 := ⟨109, 360, by decide⟩

/-- The share `671/900`. -/
def q671_900 : RatV3 := ⟨671, 900, by decide⟩

/-- The share `12/1000`. -/
def q12_1000 : RatV3 := ⟨12, 1000, by decide⟩

/-- The share `65/1000`. -/
def q65_1000 : RatV3 := ⟨65, 1000, by decide⟩

/-- The share `1/24`. -/
def q1_24 : RatV3 := ⟨1, 24, by decide⟩

/-- The share `1/8`. -/
def q1_8 : RatV3 := ⟨1, 8, by decide⟩

/-- The Orientation A upper angle `hiA = 21/40 - 2/9`. -/
def hiA : RatV3 := qSub q21_40 q2_9

/-- The Orientation B lower angle `loB = 157/300 + 2/9`. -/
def loB : RatV3 := qAdd q157_300 q2_9

/-- The Orientation A electron upper share `epsAHi = hiA^2/8`. -/
def epsAHi : RatV3 := qMul (qMul hiA hiA) q1_8

/-- The Orientation B electron lower share `epsBLo = (loB^2/2 - loB^4/24)/4`. -/
def epsBLo : RatV3 :=
  qMul
    (qSub (qMul (qMul loB loB) qHalf)
      (qMul (qMul (qMul loB loB) (qMul loB loB)) q1_24))
    qQuarter

/-- The two-phase orientation A selection theorem of LP.6: the exact 3*pi/2
sign flips, the complementary lapse split, the 0 < s inequalities and the
concrete lepton-slot brackets. -/
def LP6_two_phase_orientation_a_selection_stmt : Prop :=
  (∀ c s : RatV3, gEq (rot3pi2 (c, qNeg s)) (qNeg s, qNeg c)) ∧
  (∀ c s : RatV3, gEq (rot3pi2 (c, s)) (s, qNeg c)) ∧
  (∀ s : RatV3, qEq (qAdd (epsA s) (epsB s)) qHalf) ∧
  (∀ s : RatV3, qEq (qSub (epsA s) (epsB s)) (qMul s qHalf)) ∧
  (∀ s : RatV3, qLt qZero s →
    qLt (epsB s) qQuarter ∧ qLt qQuarter (epsA s)) ∧
  (qEq (qAdd q1_6 q4_3) q3_2 ∧
   qEq hiA q109_360 ∧
   qEq loB q671_900 ∧
   qLt epsAHi q12_1000 ∧
   qLt q65_1000 epsBLo ∧
   qLt (qMul (qOfInt 5) epsAHi) epsBLo)

/-! ## C. the CKM unitarity triangle and the Jarlskog bracket -/

/-- The CKM triangle base square `rb2(rho,eta) = rho^2 + eta^2`. -/
def rb2 (rho eta : RatV3) : RatV3 :=
  qAdd (qMul rho rho) (qMul eta eta)

/-- The CKM triangle other-side square `rt2(rho,eta) = (1-rho)^2 + eta^2`. -/
def rt2 (rho eta : RatV3) : RatV3 :=
  qAdd (qMul (qSub qOne rho) (qSub qOne rho)) (qMul eta eta)

/-- The share `5/6`, referenced from the committed `QB7.sin2Delta` (D.QB.7.2). -/
def q5_6 : RatV3 := QB7.sin2Delta

/-- The share `2/5 = 1 - 3/5`, referenced from the committed `QB7.cosThetaB = 3/5` (D.QB.7.1). -/
def q2_5 : RatV3 := qSub qOne QB7.cosThetaB

/-- The Wolfenstein `s12 = 2/9`. -/
def s12 : RatV3 := q2_9

/-- The Wolfenstein `s23 = (5/6) s12^2`. -/
def s23 : RatV3 := qMul q5_6 (qMul s12 s12)

/-- The Wolfenstein `s13 = (5/6)(2/5) s12^3`. -/
def s13 : RatV3 :=
  qMul (qMul q5_6 q2_5) (qMul (qMul s12 s12) s12)

/-- The share `10/243`. -/
def q10_243 : RatV3 := ⟨10, 243, by decide⟩

/-- The share `8/2187`. -/
def q8_2187 : RatV3 := ⟨8, 2187, by decide⟩

/-- The share `29/1000000`. -/
def q29M : RatV3 := ⟨29, 1000000, by decide⟩

/-- The share `30/1000000`. -/
def q30M : RatV3 := ⟨30, 1000000, by decide⟩

/-- The share `2/27`, referenced from the committed `QB2.deltaQ` (D.QB.2.4). -/
def q2_27 : RatV3 := QB2.deltaQ

/-- The exact rational Jarlskog squared share. -/
def j2CKM : RatV3 :=
  qMul
    (qMul
      (qMul
        (qMul (qMul s12 s12) (qSub qOne (qMul s12 s12)))
        (qMul (qMul s23 s23) (qSub qOne (qMul s23 s23))))
      (qMul (qMul s13 s13)
        (qMul (qSub qOne (qMul s13 s13)) (qSub qOne (qMul s13 s13)))))
    q5_6

/-- The CKM unitarity triangle and Jarlskog theorem of LP.6: the universal
base/other-side and Heron identities, the exact Wolfenstein shares, the strict
Jarlskog bracket and the 54 scale lock. -/
def LP6_ckm_unitarity_jarlskog_and_scale_lock_stmt : Prop :=
  (∀ rho eta : RatV3,
    qEq (qSub (rt2 rho eta) (rb2 rho eta))
      (qSub qOne (qMul (qOfInt 2) rho))) ∧
  (∀ rho eta : RatV3,
    qEq
      (qSub (qMul (qOfInt 4) (rb2 rho eta))
        (qMul
          (qSub (qAdd qOne (rb2 rho eta)) (rt2 rho eta))
          (qSub (qAdd qOne (rb2 rho eta)) (rt2 rho eta))))
      (qMul (qOfInt 4) (qMul eta eta))) ∧
  qEq s12 q2_9 ∧
  qEq s23 q10_243 ∧
  qEq s13 q8_2187 ∧
  (qLt (qMul q29M q29M) j2CKM ∧
   qLt j2CKM (qMul q30M q30M)) ∧
  (54 = 3 * 18 ∧ qEq (qMul (qOfInt 54) q2_27) qFour)

/-!
## E. the block cards

@block D.LP.6.1 | Cabibbo Seesaw Shares and the Up-Quark Witness | Definition | Math
@type op("charZ") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("z1w"), op("z2w"), op("hw"), op("x88"), op("x90"), op("q224"), op("q226"), op("s2Num"), op("s2Den"), op("f224"), op("f226") : bb(Q)[i]
@semantics op("charZ")(z_1, z_2, h, x) := (z_1 - x)(z_2 - x) - h^2 ; op("z1w") := 2137/100000 ; op("z2w") := 24339/100000 ; op("hw") := 8113/150000 ; op("x88") := 88/10000 ; op("x90") := 90/10000 ; op("q224") := 224/1000 ; op("q226") := 226/1000 ; op("s2Num") := 4 op("hw")^2 ; op("s2Den") := (op("z2w") - op("z1w"))^2 + 4 op("hw")^2 ; op("f224") := 4 op("q224")^2 (1 - op("q224")^2) ; op("f226") := 4 op("q226")^2 (1 - op("q226")^2)
@basis D.BT.1.1, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.LP.4.1, T.QB.14.3
@math The 2x2 Hermitian characteristic polynomial is charZ(z_1, z_2, h, x) = (z_1 - x)(z_2 - x) - h^2. The up-quark witness is z1w = 2137/100000, z2w = 24339/100000 and hw = (2/9) z2w = 8113/150000. The Cabibbo numerator is s2Num = 4 hw^2 and the denominator is s2Den = (z2w - z1w)^2 + 4 hw^2, with edges f224 = 4 (224/1000)^2 (1 - (224/1000)^2) and f226 = 4 (226/1000)^2 (1 - (226/1000)^2).
@phys The weak-basis 2x2 Hermitian block is the Cabibbo rotation; its characteristic polynomial carries the diagonal shares z_1, z_2 and the off-diagonal share h. The shares 2/9 and 2/27 are referenced from the committed QB2.deltaL and QB2.deltaQ (D.QB.2.4), and 5/6 and 2/5 = 1 - 3/5 from QB7.sin2Delta / QB7.cosThetaB (D.QB.7.2, D.QB.7.1). The up-quark witness places the lower eigenvalue between 88/10000 and 90/10000 and keeps the down share z1w more than five times the square of 90/10000. The mixing angle is bracketed by 224/1000 < sin theta_u < 226/1000 through the cleared ratios f224 s2Den < s2Num < f226 s2Den. External witness labeling: z1w = 2137/100000 and z2w = 24339/100000 are 5-digit rational benchmark shares approximating the HD4-shifted up/charm tripod roots; they are kernel-certified to ±10⁻⁵ from π, cosRatCut, and √3 in QB14 (T.QB.14.3).
@decl Qubiticks.LP6.charZ
@decl Qubiticks.LP6.z1w
@decl Qubiticks.LP6.z2w
@decl Qubiticks.LP6.hw
@decl Qubiticks.LP6.x88
@decl Qubiticks.LP6.x90
@decl Qubiticks.LP6.q224
@decl Qubiticks.LP6.q226
@decl Qubiticks.LP6.s2Num
@decl Qubiticks.LP6.s2Den
@decl Qubiticks.LP6.f224
@decl Qubiticks.LP6.f226

@block T.LP.6.1 | Cabibbo Seesaw, Level Repulsion and the Up-Quark Flip | Theorem | Math
@stmt forall z_1, z_2, h, x : bb(Q)[i] ; op("charZ")(z_1, z_2, h, x) = x^2 - (z_1 + z_2) x + (z_1 z_2 - h^2) ; forall z_1, z_2, h, l_m, l_p : bb(Q)[i] ; (l_p - l_m)^2 - ((z_2 - z_1)^2 + 4 h^2) = ((l_p + l_m)^2 - (z_1 + z_2)^2) - 4 (l_m l_p - (z_1 z_2 - h^2)) ; forall z_1, z_2, h, l_m, l_p : bb(Q)[i] ; l_m + l_p = z_1 + z_2 ==> l_m l_p = z_1 z_2 - h^2 ==> (l_p - l_m)^2 = (z_2 - z_1)^2 + 4 h^2 ; forall z_1, z_2, h, c, s, l_m : bb(Q)[i] ; h (c^2 - s^2) - (z_2 - z_1) c s = c (h c - (z_2 - l_m) s) + s ((z_1 - l_m) c - h s) ; forall z_1, z_2, h, c, s, l_m : bb(Q)[i] ; (z_1 - l_m) c = h s ==> h c = (z_2 - l_m) s ==> h (c^2 - s^2) = (z_2 - z_1) c s ; 0 < op("charZ")(op("z1w"), op("z2w"), op("hw"), op("x88")) ; op("charZ")(op("z1w"), op("z2w"), op("hw"), op("x90")) < 0 ; op("x90") < op("z1w") ; 5 (op("x90")^2) < op("z1w")^2 ; op("f224") op("s2Den") < op("s2Num") ; op("s2Num") < op("f226") op("s2Den")
@basis D.LP.6.1, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.LP.4.1, D.BT.1.1, T.QB.14.3
@math Universally over the shares, charZ(z_1, z_2, h, x) = x^2 - (z_1 + z_2) x + (z_1 z_2 - h^2). The level-repulsion identity is (l_p - l_m)^2 - ((z_2 - z_1)^2 + 4 h^2) = ((l_p + l_m)^2 - (z_1 + z_2)^2) - 4 (l_m l_p - (z_1 z_2 - h^2)), so the Vieta relations l_m + l_p = z_1 + z_2 and l_m l_p = z_1 z_2 - h^2 imply (l_p - l_m)^2 = (z_2 - z_1)^2 + 4 h^2. The cleared mixing law is h (c^2 - s^2) - (z_2 - z_1) c s = c (h c - (z_2 - l_m) s) + s ((z_1 - l_m) c - h s), so (z_1 - l_m) c = h s and h c = (z_2 - l_m) s imply h (c^2 - s^2) = (z_2 - z_1) c s. In the up-quark witness, 0 < charZ(z1w, z2w, hw, 88/10000), charZ(z1w, z2w, hw, 90/10000) < 0, 90/10000 < z1w, 5 (90/10000)^2 < z1w^2, and f224 s2Den < s2Num < f226 s2Den.
@phys The characteristic polynomial expansion and the level-repulsion certificate are the exact weak-basis 2x2 Hermitian algebra behind the Cabibbo rotation: the eigenvalue gap grows as the square of the off-diagonal share, and the Vieta pair fixes the eigenvalues. The cleared mixing law is the eigenvector orthogonality relation expressed without division. The concrete up-quark witness brackets the lower eigenvalue in (88/10000, 90/10000), keeps it five-fold below the diagonal share, and traps the Cabibbo mixing angle between 224/1000 and 226/1000. External witness labeling: z1w = 2137/100000 and z2w = 24339/100000 are 5-digit rational benchmark shares approximating the HD4-shifted up/charm tripod roots; they are kernel-certified to ±10⁻⁵ from π, cosRatCut, and √3 in QB14 (T.QB.14.3).
@proof forall z_1, z_2, h, x : bb(Q)[i] ; op("charZ")(z_1, z_2, h, x) = x^2 - (z_1 + z_2) x + (z_1 z_2 - h^2) | [D.LP.6.1, D.BT.1.1]
@proof forall z_1, z_2, h, l_m, l_p : bb(Q)[i] ; (l_p - l_m)^2 - ((z_2 - z_1)^2 + 4 h^2) = ((l_p + l_m)^2 - (z_1 + z_2)^2) - 4 (l_m l_p - (z_1 z_2 - h^2)) | [D.LP.6.1, D.BT.1.1]
@proof forall z_1, z_2, h, l_m, l_p : bb(Q)[i] ; l_m + l_p = z_1 + z_2 ==> l_m l_p = z_1 z_2 - h^2 ==> (l_p - l_m)^2 = (z_2 - z_1)^2 + 4 h^2 | [D.LP.6.1, D.BT.1.1]
@proof forall z_1, z_2, h, c, s, l_m : bb(Q)[i] ; h (c^2 - s^2) - (z_2 - z_1) c s = c (h c - (z_2 - l_m) s) + s ((z_1 - l_m) c - h s) | [D.LP.6.1, D.BT.1.1]
@proof forall z_1, z_2, h, c, s, l_m : bb(Q)[i] ; (z_1 - l_m) c = h s ==> h c = (z_2 - l_m) s ==> h (c^2 - s^2) = (z_2 - z_1) c s | [D.LP.6.1, D.BT.1.1]
@proof 0 < op("charZ")(op("z1w"), op("z2w"), op("hw"), op("x88")) ; op("charZ")(op("z1w"), op("z2w"), op("hw"), op("x90")) < 0 ; op("x90") < op("z1w") ; 5 (op("x90")^2) < op("z1w")^2 ; op("f224") op("s2Den") < op("s2Num") ; op("s2Num") < op("f226") op("s2Den") | [D.LP.6.1, T.QB.14.3, D.BT.1.1]
@decl Qubiticks.LP6.LP6_cabibbo_seesaw_and_up_quark_flip

@block D.LP.6.2 | Two-Phase Orientation Shares and the Electron Bounds | Definition | Math
@type op("epsA"), op("epsB") : bb(Q)[i] -> bb(Q)[i] ; op("rot3pi2") : bb(Q)[i] -> bb(Q)[i] ; op("q1_6"), op("q4_3"), op("q3_2"), op("q157_300"), op("q21_40"), op("q2_9"), op("q109_360"), op("q671_900"), op("q12_1000"), op("q65_1000"), op("q1_24"), op("q1_8"), op("hiA"), op("loB"), op("epsAHi"), op("epsBLo") : bb(Q)[i]
@semantics op("epsA")(s) := (1 + s)/4 ; op("epsB")(s) := (1 - s)/4 ; op("rot3pi2")(z) := (-i) z ; op("q1_6") := 1/6 ; op("q4_3") := 4/3 ; op("q3_2") := 3/2 ; op("q157_300") := 157/300 ; op("q21_40") := 21/40 ; op("q2_9") := 2/9 ; op("q109_360") := 109/360 ; op("q671_900") := 671/900 ; op("q12_1000") := 12/1000 ; op("q65_1000") := 65/1000 ; op("q1_24") := 1/24 ; op("q1_8") := 1/8 ; op("hiA") := 21/40 - 2/9 ; op("loB") := 157/300 + 2/9 ; op("epsAHi") := op("hiA")^2/8 ; op("epsBLo") := (op("loB")^2/2 - op("loB")^4/24)/4
@basis D.BT.3.3, D.QB.2.4, D.LP.4.1, D.BT.1.1
@math The Orientation A and B lapse shares are epsA(s) = (1 + s)/4 and epsB(s) = (1 - s)/4, and the two-phase chiral rotation is rot3pi2(z) = (-i) z on the Gaussian share pair. The 2/9 share entering hiA and loB is referenced from the committed QB2.deltaL (D.QB.2.4) / LP4.deltaM stride (D.LP.4.1, T.LP.4.2). The concrete lepton-slot values are 1/6, 4/3, 3/2, 157/300, 21/40, 2/9, 109/360, 671/900, 12/1000, 65/1000, 1/24 and 1/8; hiA = 21/40 - 2/9, loB = 157/300 + 2/9, epsAHi = hiA^2/8 and epsBLo = (loB^2/2 - loB^4/24)/4.
@phys At the 3*pi/2 horizon, the chiral rotation (-i) sends Orientation A's real pole to -s < 0 and Orientation B's real pole to +s > 0. The complementary lapse split epsA(s) + epsB(s) = 1/2 and epsA(s) - epsB(s) = s/2 places epsB < 1/4 < epsA for 0 < s. The lepton-slot alignment 1/6 + 4/3 = 3/2 and the angle brackets give epsAHi < 12/1000 < 65/1000 < epsBLo, with epsBLo more than five times epsAHi. The Orientation A / 3pi/2 horizon naming is a physical identification for the two-phase lapse split, evaluated on the corpus shares. The LP.8 module (T.LP.8.2, T.LP.8.3) now derives the u(8)[64] = 10 + 54 tr_3 quark-soup ratios underlying the s_12, s_23, s_13 ladder and proves the algebraic Orientation A uniqueness trichotomy across all four fermion channels.
@decl Qubiticks.LP6.epsA
@decl Qubiticks.LP6.epsB
@decl Qubiticks.LP6.rot3pi2
@decl Qubiticks.LP6.q1_6
@decl Qubiticks.LP6.q4_3
@decl Qubiticks.LP6.q3_2
@decl Qubiticks.LP6.q157_300
@decl Qubiticks.LP6.q21_40
@decl Qubiticks.LP6.q2_9
@decl Qubiticks.LP6.q109_360
@decl Qubiticks.LP6.q671_900
@decl Qubiticks.LP6.q12_1000
@decl Qubiticks.LP6.q65_1000
@decl Qubiticks.LP6.q1_24
@decl Qubiticks.LP6.q1_8
@decl Qubiticks.LP6.hiA
@decl Qubiticks.LP6.loB
@decl Qubiticks.LP6.epsAHi
@decl Qubiticks.LP6.epsBLo

@block T.LP.6.2 | Orientation A Selection at the 3pi/2 Horizon | Theorem | Math
@stmt forall c, s : bb(Q)[i] ; op("rot3pi2")(c - i s) = (-s) - i c ; forall c, s : bb(Q)[i] ; op("rot3pi2")(c + i s) = s - i c ; forall s : bb(Q)[i] ; op("epsA")(s) + op("epsB")(s) = 1/2 ; forall s : bb(Q)[i] ; op("epsA")(s) - op("epsB")(s) = s/2 ; forall s : bb(Q)[i] ; 0 < s ==> op("epsB")(s) < 1/4 and 1/4 < op("epsA")(s) ; 1/6 + 4/3 = 3/2 ; op("hiA") = op("q109_360") ; op("loB") = op("q671_900") ; op("epsAHi") < 12/1000 ; 65/1000 < op("epsBLo") ; 5 op("epsAHi") < op("epsBLo")
@basis D.LP.6.2, D.QB.2.4, D.LP.4.1, D.BT.3.3, D.BT.1.1
@math Universally over the shares, rot3pi2(c - i s) = (-s) - i c and rot3pi2(c + i s) = s - i c. The lapse shares satisfy epsA(s) + epsB(s) = 1/2 and epsA(s) - epsB(s) = s/2; assuming 0 < s, epsB(s) < 1/4 and 1/4 < epsA(s). The concrete lepton-slot values satisfy 1/6 + 4/3 = 3/2, hiA = 109/360, loB = 671/900, epsAHi < 12/1000, 65/1000 < epsBLo and 5 epsAHi < epsBLo.
@phys The two-phase rotation at 3*pi/2 distinguishes the orientations: Orientation A maps the real pole to -s < 0 and crosses the pi/2 horizon, so the curvature share is negative, while Orientation B maps it to +s > 0 and remains blocked. The complementary lapse split is exact, and the electron vacuum phase is tightly bracketed: Orientation A stays below 12/1000, Orientation B stays above 65/1000, and the separation is greater than a factor of five. The Orientation A / 3pi/2 horizon naming is a physical identification for the two-phase lapse split, evaluated on the corpus shares. The LP.8 module (T.LP.8.2, T.LP.8.3) now derives the u(8)[64] = 10 + 54 tr_3 quark-soup ratios underlying the s_12, s_23, s_13 ladder and proves the algebraic Orientation A uniqueness trichotomy across all four fermion channels.
@proof forall c, s : bb(Q)[i] ; op("rot3pi2")(c - i s) = (-s) - i c | [D.LP.6.2, D.BT.3.3]
@proof forall c, s : bb(Q)[i] ; op("rot3pi2")(c + i s) = s - i c | [D.LP.6.2, D.BT.3.3]
@proof forall s : bb(Q)[i] ; op("epsA")(s) + op("epsB")(s) = 1/2 ; op("epsA")(s) - op("epsB")(s) = s/2 | [D.LP.6.2, D.BT.1.1]
@proof forall s : bb(Q)[i] ; 0 < s ==> op("epsB")(s) < 1/4 and 1/4 < op("epsA")(s) | [D.LP.6.2, D.BT.1.1]
@proof 1/6 + 4/3 = 3/2 ; op("hiA") = op("q109_360") ; op("loB") = op("q671_900") ; op("epsAHi") < 12/1000 ; 65/1000 < op("epsBLo") ; 5 op("epsAHi") < op("epsBLo") | [D.LP.6.2, D.QB.2.4, D.LP.4.1, D.BT.1.1]
@decl Qubiticks.LP6.LP6_two_phase_orientation_a_selection

@block D.LP.6.3 | CKM Unitarity Shares and the Jarlskog Lock | Definition | Math
@type op("rb2"), op("rt2") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q5_6"), op("q2_5"), op("s12"), op("s23"), op("s13"), op("q10_243"), op("q8_2187"), op("q29M"), op("q30M"), op("q2_27"), op("j2CKM") : bb(Q)[i]
@semantics op("rb2")(rho, eta) := rho^2 + eta^2 ; op("rt2")(rho, eta) := (1 - rho)^2 + eta^2 ; op("q5_6") := 5/6 ; op("q2_5") := 2/5 ; op("s12") := 2/9 ; op("s23") := (5/6) op("s12")^2 ; op("s13") := (5/6)(2/5) op("s12")^3 ; op("q10_243") := 10/243 ; op("q8_2187") := 8/2187 ; op("q29M") := 29/1000000 ; op("q30M") := 30/1000000 ; op("q2_27") := 2/27 ; op("j2CKM") := op("s12")^2 (1 - op("s12")^2) op("s23")^2 (1 - op("s23")^2) op("s13")^2 (1 - op("s13")^2)^2 (5/6)
@basis D.LP.6.2, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.LP.4.1, T.LP.4.1, T.LP.4.2, D.BT.1.1
@math The unitarity-triangle base and other-side squares are rb2(rho, eta) = rho^2 + eta^2 and rt2(rho, eta) = (1 - rho)^2 + eta^2. The Wolfenstein shares are s12 = 2/9, s23 = (5/6) s12^2 = 10/243 and s13 = (5/6)(2/5) s12^3 = 8/2187, with 2/9 and 2/27 referenced from QB2.deltaL / QB2.deltaQ (D.QB.2.4), 5/6 from QB7.sin2Delta (D.QB.7.2), and 2/5 = 1 - 3/5 from QB7.cosThetaB (D.QB.7.1); the 54 = 3 times 18 scale lock follows from T.LP.4.1. The exact Jarlskog squared share is j2CKM = s12^2 (1 - s12^2) s23^2 (1 - s23^2) s13^2 (1 - s13^2)^2 (5/6), with q29M = 29/1000000, q30M = 30/1000000 and q2_27 = 2/27.
@phys The CKM unitarity triangle has Heron area proportional to eta; the exact identity 4 rb2 - (1 + rb2 - rt2)^2 = 4 eta^2 proves the area law without square roots. The rational Wolfenstein shares give the Jarlskog squared share in the interval ((29/1000000)^2, (30/1000000)^2). The up/down scale-ratio lock is 54 = 3*18 and 54*(2/27) = 4.
@decl Qubiticks.LP6.rb2
@decl Qubiticks.LP6.rt2
@decl Qubiticks.LP6.q5_6
@decl Qubiticks.LP6.q2_5
@decl Qubiticks.LP6.s12
@decl Qubiticks.LP6.s23
@decl Qubiticks.LP6.s13
@decl Qubiticks.LP6.q10_243
@decl Qubiticks.LP6.q8_2187
@decl Qubiticks.LP6.q29M
@decl Qubiticks.LP6.q30M
@decl Qubiticks.LP6.q2_27
@decl Qubiticks.LP6.j2CKM

@block T.LP.6.3 | CKM Unitarity Triangle, Jarlskog Bracket and Scale Lock | Theorem | Math
@stmt forall rho, eta : bb(Q)[i] ; op("rt2")(rho, eta) - op("rb2")(rho, eta) = 1 - 2 rho ; forall rho, eta : bb(Q)[i] ; 4 op("rb2")(rho, eta) - (1 + op("rb2")(rho, eta) - op("rt2")(rho, eta))^2 = 4 eta^2 ; op("s12") = op("q2_9") ; op("s23") = op("q10_243") ; op("s13") = op("q8_2187") ; op("q29M")^2 < op("j2CKM") ; op("j2CKM") < op("q30M")^2 ; 54 = 3 times 18 ; 54 (2/27) = 4
@basis D.LP.6.3, D.LP.6.2, D.QB.2.4, D.QB.7.1, T.QB.7.1, D.QB.7.2, T.QB.7.2, D.LP.4.1, T.LP.4.1, T.LP.4.2, T.LP.7.1, D.BT.1.1
@math Universally over the shares, rt2(rho, eta) - rb2(rho, eta) = 1 - 2 rho and 4 rb2(rho, eta) - (1 + rb2(rho, eta) - rt2(rho, eta))^2 = 4 eta^2. The rational Wolfenstein shares are s12 = 2/9, s23 = 10/243 and s13 = 8/2187, referenced from the committed QB2.deltaL/QB2.deltaQ (D.QB.2.4), QB7.sin2Delta / QB7.cosThetaB (D.QB.7.2, D.QB.7.1); the 54 = 3 times 18 lock follows from T.LP.4.1. The Jarlskog squared share satisfies (29/1000000)^2 < j2CKM < (30/1000000)^2. The scale-ratio lock is 54 = 3 times 18 and 54 (2/27) = 4.
@phys The Wolfenstein CKM parameterisation (|V_cb| = A lambda^2, |V_ub| = A R_b lambda^3, J_CKM) is evaluated on the committed QB2 / QB7 / LP4 shares, and the one-tick Markov recursion of LP11 (T.LP.11.1-T.LP.11.3) now derives the s12, s23, s13 ladder from the computed Fin 4^3 partition 54 = 9 + 18 + 27. The two universal identities are the exact CKM unitarity-triangle geometry: the side-square difference fixes the base coordinate and the Heron area is proportional to the squared height eta^2. The rational Wolfenstein shares place the Jarlskog invariant in a narrow rational window, and the 54 = 3*18 lock with 54*(2/27) = 4 ties the up/down scale ratio to the same rational structure, with 54 = 3 times 18 inherited from T.LP.4.1. The 3×3 GMat 3 SU(3) unitarity and Jarlskog identity are proved natively in LP7 (T.LP.7.1), leaving only the generation-hop angle assignments as a flavor ansatz. The LP.8 module (T.LP.8.2, T.LP.8.3) now derives the u(8)[64] = 10 + 54 tr_3 quark-soup ratios underlying the s_12, s_23, s_13 ladder and proves the algebraic Orientation A uniqueness trichotomy across all four fermion channels.
@proof forall rho, eta : bb(Q)[i] ; op("rt2")(rho, eta) - op("rb2")(rho, eta) = 1 - 2 rho | [D.LP.6.3, D.BT.1.1]
@proof forall rho, eta : bb(Q)[i] ; 4 op("rb2")(rho, eta) - (1 + op("rb2")(rho, eta) - op("rt2")(rho, eta))^2 = 4 eta^2 | [D.LP.6.3, D.BT.1.1]
@proof op("s12") = op("q2_9") ; op("s23") = op("q10_243") ; op("s13") = op("q8_2187") | [D.LP.6.3, D.LP.6.2, D.QB.2.4, D.QB.7.1, D.QB.7.2, D.LP.4.1, T.LP.4.2, T.LP.7.1, D.BT.1.1]
@proof op("q29M")^2 < op("j2CKM") ; op("j2CKM") < op("q30M")^2 | [D.LP.6.3, D.BT.1.1]
@proof 54 = 3 times 18 ; 54 (2/27) = 4 | [D.LP.6.3, D.QB.2.4, T.LP.4.1, D.BT.1.1]
@decl Qubiticks.LP6.LP6_ckm_unitarity_jarlskog_and_scale_lock

-/

end LP6

end Qubiticks
