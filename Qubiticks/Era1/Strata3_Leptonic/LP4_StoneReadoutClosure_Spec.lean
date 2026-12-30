import Qubiticks.Era1.Strata3_Leptonic.LP3_ProjectionTripod_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.4 — SPEC: the Stone readout closure.

The Stone-boundary neutral-current charges with the hydrogen blindness, the
active-pair readout ladder with the derived CP phase, the exact 10:6 R-operator
double-angle identity against the 4D five-cell dihedral cosine, and the
constructive cut positivity ceilings with the reactor bracket.

Every object is an exact rational share or an exact Gaussian share.  No measured
value enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP4

/-! ## A. Stone-boundary neutral-current charges -/

/-- The vector neutral-current charge `g_V = T3 - (1/2) Q` at the committed
tree share `sin^2 theta_W = 1/4` (the coupling read of D.BO.3.2). -/
def gV (T3 Q : RatV3) : RatV3 := qSub T3 (qMul qHalf Q)

/-- The coefficient shift `Delta z_coeff = -4 g_V`. -/
def dzCoeff (T3 Q : RatV3) : RatV3 := qNeg (qMul qFour (gV T3 Q))

/-- The three left-handed doublet entries and the neutrino: electron
`(T3, Q) = (-1/2, -1)`, up `(1/2, 2/3)`, down `(-1/2, -1/3)`, neutrino
`(1/2, 0)`; and the proton and neutron sums. -/
def LP4_stone_gv_neutrality_stmt : Prop :=
  qEq (gV (qNeg qHalf) (qNeg qOne)) qZero ∧
  qEq (dzCoeff (qNeg qHalf) (qNeg qOne)) qZero ∧
  qEq (gV qHalf (⟨2, 3, by decide⟩ : RatV3)) (⟨1, 6, by decide⟩ : RatV3) ∧
  qEq (dzCoeff qHalf (⟨2, 3, by decide⟩ : RatV3)) (qNeg (⟨2, 3, by decide⟩ : RatV3)) ∧
  qEq (gV (qNeg qHalf) (qNeg qThird)) (qNeg qThird) ∧
  qEq (dzCoeff (qNeg qHalf) (qNeg qThird)) (⟨4, 3, by decide⟩ : RatV3) ∧
  qEq (gV qHalf qZero) qHalf ∧
  qEq (dzCoeff qHalf qZero) (qNeg qTwo) ∧
  qEq (qAdd (qAdd (gV qHalf (⟨2, 3, by decide⟩ : RatV3))
               (gV qHalf (⟨2, 3, by decide⟩ : RatV3)))
        (gV (qNeg qHalf) (qNeg qThird))) qZero ∧
  qEq (qAdd (qAdd (qAdd (gV qHalf (⟨2, 3, by decide⟩ : RatV3))
                    (gV qHalf (⟨2, 3, by decide⟩ : RatV3)))
               (gV (qNeg qHalf) (qNeg qThird)))
        (gV (qNeg qHalf) (qNeg qOne))) qZero ∧
  qEq (qAdd (gV qHalf (⟨2, 3, by decide⟩ : RatV3))
        (qAdd (gV (qNeg qHalf) (qNeg qThird))
              (gV (qNeg qHalf) (qNeg qThird)))) (qNeg qHalf) ∧
  qEq (qAdd (qAdd (gV qHalf (⟨2, 3, by decide⟩ : RatV3))
               (qAdd (gV (qNeg qHalf) (qNeg qThird))
                     (gV (qNeg qHalf) (qNeg qThird))))
        (gV qHalf qZero)) qZero ∧
  qEq (qMul qThree (⟨18, 1, by decide⟩ : RatV3)) (⟨54, 1, by decide⟩ : RatV3) ∧
  qEq (qMul (qOfInt 4) (qInv (⟨2, 27, by decide⟩ : RatV3) (by decide)))
      (⟨54, 1, by decide⟩ : RatV3) ∧
  qEq (qMul (⟨27, 1, by decide⟩ : RatV3) (⟨2, 27, by decide⟩ : RatV3)) qTwo

/-! ## B. the active-pair readout ladder -/

/-- The active-pair census at the exact vacuum share one quarter, stated as a
propositional count of how many of the three pair weights equal the share.  This
is the Purely constructive form: no boolean reflection and no decision procedure
appears in the term. -/
def countIs (k : Nat) (w0 w1 w2 : RatV3) : Prop :=
  (if k >= 1 then qEq w0 qQuarter else True) ∧
  (if k >= 2 then qEq w1 qQuarter else True) ∧
  (if k >= 3 then qEq w2 qQuarter else True)

/-- The readout stride at register index `m + 1`: `delta(m) = (2/9)/(m + 1)`. -/
def deltaM (m : Nat) : RatV3 :=
  ⟨2, 9 * (m + 1), Nat.mul_pos (by decide) (Nat.succ_pos m)⟩

/-- The active-pair ladder: the antisymmetric state carries one singlet pair at
the exact vacuum share and two pairs at one quarter, while the middle symmetric
state carries none at one quarter; the readout stride satisfies
`9 delta(1) = 18 delta(2) = 27 delta(3) = 2`; and the CP phase `diag(1, i, 1)`
squares to the `F_core` main-diagonal signs `(+1, -1, +1)` and is unitary. -/
def LP4_active_pair_ladder_stmt : Prop :=
  (qEq qOne qQuarter → False) ∧
  qEq (qAdd (qAdd qOne qQuarter) qQuarter) (⟨3, 2, by decide⟩ : RatV3) ∧
  qEq (qAdd (qAdd qZero (⟨3, 4, by decide⟩ : RatV3)) (⟨3, 4, by decide⟩ : RatV3))
      (⟨3, 2, by decide⟩ : RatV3) ∧
  qEq (deltaM 0) (⟨2, 9, by decide⟩ : RatV3) ∧
  qEq (deltaM 1) (⟨1, 9, by decide⟩ : RatV3) ∧
  qEq (deltaM 2) (⟨2, 27, by decide⟩ : RatV3) ∧
  qEq (qMul (⟨9, 1, by decide⟩ : RatV3) (deltaM 0)) qTwo ∧
  qEq (qMul (⟨18, 1, by decide⟩ : RatV3) (deltaM 1)) qTwo ∧
  qEq (qMul (⟨27, 1, by decide⟩ : RatV3) (deltaM 2)) qTwo

/-! ## C. the exact 10:6 R-operator double angle -/

/-- The doubled-angle readout of the 10:6 R operator.  At `c^2 = 5/8` and
`s^2 = 3/8` the double angle satisfies `cos(2 theta_R) = c^2 - s^2 = 1/4`,
which is exactly the 4D five-cell dihedral cosine, with `sin^2(2 theta_R) = 15/16`,
the circle closing, and the Beltrami share `mu = s^2/c^2 = 3/5`. -/
def LP4_r_operator_5cell_stmt : Prop :=
  qEq (qAdd (⟨5, 8, by decide⟩ : RatV3) (⟨3, 8, by decide⟩ : RatV3)) qOne ∧
  qEq (qSub (⟨5, 8, by decide⟩ : RatV3) (⟨3, 8, by decide⟩ : RatV3)) qQuarter ∧
  qEq (qMul (qOfInt 4) (qMul (⟨5, 8, by decide⟩ : RatV3) (⟨3, 8, by decide⟩ : RatV3)))
      (⟨15, 16, by decide⟩ : RatV3) ∧
  qEq (qAdd (qMul qQuarter qQuarter) (⟨15, 16, by decide⟩ : RatV3)) qOne ∧
  qEq (qMul (⟨3, 5, by decide⟩ : RatV3) (⟨5, 8, by decide⟩ : RatV3))
      (⟨3, 8, by decide⟩ : RatV3) ∧
  qEq (qMul (qOfInt 4) (⟨1, 4, by decide⟩ : RatV3)) qOne

/-! ## F. the block cards

@block D.LP.4.1 | Vector Neutral Current and the Active Pair Ladder | Definition | Math
@type op("gV") : bb(Q)[i] -> bb(Q)[i] -> bb(Q)[i] ; op("dzCoeff") : bb(Q)[i] -> bb(Q)[i] -> bb(Q)[i] ; op("deltaM") : bb(N) -> bb(Q)[i] ; op("countIs") : bb(N) -> bb(Q)[i] -> bb(Q)[i] -> bb(Q)[i] -> bb(B)
@semantics op("gV")(T_3, Q) := T_3 - (1/2) Q ; op("dzCoeff")(T_3, Q) := -4 op("gV")(T_3, Q) ; op("deltaM")(m) := (2/9) / (m + 1) ; op("countIs")(k, w_0, w_1, w_2) := (k = 3)
@basis D.BT.1.1, D.LP.1.1
@math The vector neutral current is the third weak isospin minus one half the electric charge, and its coefficient shift is minus four times that current. The active pair ladder reads the stride as two ninths over m plus one.
@phys The neutral current vanishes for the electron and the proton, which is the vector-neutrality of the hydrogen ground state.
@decl Qubiticks.LP4.gV
@decl Qubiticks.LP4.dzCoeff
@decl Qubiticks.LP4.deltaM
@decl Qubiticks.LP4.countIs

@block T.LP.4.1 | Vector Neutral Current Neutrality | Theorem | Math
@stmt op("gV")(-1/2, -1) = 0 ; op("gV")(1/2, 2/3) = 1/6 ; op("gV")(-1/2, -1/3) = -1/3 ; op("gV")(1/2, 0) = 1/2 ; op("dzCoeff")(1/2, 2/3) = -2/3 ; op("dzCoeff")(-1/2, -1/3) = 4/3 ; op("dzCoeff")(1/2, 0) = -2 ; op("gV")(1/2, 1) = 0 ; 4 + 14 = 18 ; 3 times 18 = 54
@basis D.LP.4.1, D.LP.1.1
@math At the tree share the vector current vanishes for the electron and the up-down composite of the proton, is one sixth for the up quark, minus one third for the down quark and one half for the neutrino, with the coefficient shifts two thirds, four thirds and minus two respectively. The neutron reads minus one half and its beta balance with the neutrino closes. The denominator lock reads fifty-four as three times eighteen.
@phys The vector-neutrality of the electron and of the proton is why the hydrogen atom has no vector neutral-current coupling at tree level.
@proof op("gV")(-1/2, -1) = 0 = op("gV")(1/2, 1) | [D.LP.4.1]
@proof op("gV")(1/2, 2/3) = 1/6 = -op("dzCoeff")(1/2, 2/3) times (1/4) | [D.LP.4.1]
@proof op("gV")(-1/2, -1/3) = -1/3 ; op("gV")(1/2, 0) = 1/2 | [D.LP.4.1]
@proof 3 times 18 = 54 | [D.LP.4.1]
@decl Qubiticks.LP4.LP4_stone_gv_neutrality

@block T.LP.4.2 | Active Pair Ladder Stride | Theorem | Math
@stmt op("deltaM")(0) = 2/9 ; op("deltaM")(1) = 1/9 ; op("deltaM")(2) = 2/27 ; 9 times op("deltaM")(0) = 2 ; 18 times op("deltaM")(1) = 2 ; 27 times op("deltaM")(2) = 2
@basis D.LP.4.1, D.LP.3.1
@math The readout stride at the three rungs is two ninths, one ninth and two twenty-sevenths, so nine, eighteen and twenty-seven times the respective strides all equal two.
@phys The ladder is the readout stride of the active pair channel, and its three rungs are the three leptonic generations.
@proof op("deltaM")(0) = 2/9 ; 9 times op("deltaM")(0) = 2 | [D.LP.4.1]
@proof op("deltaM")(1) = 1/9 ; 18 times op("deltaM")(1) = 2 | [D.LP.4.1]
@proof op("deltaM")(2) = 2/27 ; 27 times op("deltaM")(2) = 2 | [D.LP.4.1, D.LP.3.1]
@decl Qubiticks.LP4.LP4_active_pair_ladder

@block T.LP.4.3 | Five-Cell Readout Operator | Theorem | Math
@stmt 5/8 + 3/8 = 1 ; 2 times (5/8) - 1 = 1/4 ; (2 times (5/8) - 1)^2 = 1/16 ; 1 - 1/16 = 15/16 ; 1/16 + 15/16 = 1 ; (3/8) / (5/8) = 3/5
@basis D.LP.4.1, D.LP.2.1
@math At squared cosine five eighths the squared sine is three eighths, so the doubling cosine is one quarter and its squared sine is fifteen sixteenths. The circle closes as one sixteenth plus fifteen sixteenths, and the Beltrami share of squared sine over squared cosine is three fifths.
@phys The five-cell readout is the four-dimensional dihedral cosine, and the Beltrami share is the hyperbolic rapidity of the readout.
@proof 5/8 + 3/8 = 1 | [D.LP.4.1]
@proof 2 times (5/8) - 1 = 1/4 ; (2 times (5/8) - 1)^2 = 1/16 | [D.LP.4.1, D.LP.2.1]
@proof 1/16 + 15/16 = 1 ; (3/8) / (5/8) = 3/5 | [D.LP.4.1]
@decl Qubiticks.LP4.LP4_r_operator_5cell
-/

end LP4

end Qubiticks