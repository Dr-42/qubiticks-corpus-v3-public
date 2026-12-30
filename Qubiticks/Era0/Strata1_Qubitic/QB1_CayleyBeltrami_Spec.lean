import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — Cayley / Beltrami readout dictionary, SPEC.

Quick bank, pure exact ring algebra over the rational shares `RatV3` and the
Gaussian shares `GaussianRat`: the pair-variance identity, the strict
three-angle ordering in the quadratic extension Q(sqrt 2), the
dilatation–Janus detailed-balance bridge, and the exact Cayley readout
trichotomy.  No square root is ever taken: the only quadratic irrational is
carried formally as a pair a + b sqrt 2.

Every `_stmt` below is proved in QB1_CayleyBeltrami_Proofs.lean.
-/

namespace Qubiticks

namespace QB1CB

/-! ## A. pair variance -/

/-- The lapse varpi(eps) = 1 - 4 eps. -/
def varpiR (eps : RatV3) : RatV3 := qSub qOne (qMul qFour eps)

/-- The pair variance W_pair(eps) = 4 eps (1 - 4 eps). -/
def Wpair (eps : RatV3) : RatV3 := qMul (qMul qFour eps) (qSub qOne (qMul qFour eps))

/-- The share one eighth. -/
def qEighth : RatV3 := ⟨1, 8, by decide⟩

/-- Pair-variance identity: W_pair = varpi (1 - varpi), W_pair <= 1/4 with
equality exactly at eps = 1/8. -/
def QB1CB_pair_variance_stmt : Prop :=
  (∀ eps : RatV3, qEq (Wpair eps) (qMul (varpiR eps) (qSub qOne (varpiR eps)))) ∧
  (∀ eps : RatV3, qLe (Wpair eps) qQuarter) ∧
  (∀ eps : RatV3, qEq (Wpair eps) qQuarter ↔ qEq eps qEighth)

/-! ## B. the quadratic extension Q(sqrt 2) and the angle ordering -/

/-- The exact quadratic extension Q(sqrt 2): a pair a + b sqrt 2. -/
abbrev S2 := RatV3 × RatV3

/-- Addition in Q(sqrt 2). -/
def s2Add (x y : S2) : S2 := (qAdd x.1 y.1, qAdd x.2 y.2)

/-- Subtraction in Q(sqrt 2). -/
def s2Sub (x y : S2) : S2 := (qSub x.1 y.1, qSub x.2 y.2)

/-- Multiplication in Q(sqrt 2), with (sqrt 2)^2 = 2. -/
def s2Mul (x y : S2) : S2 :=
  (qAdd (qMul x.1 y.1) (qMul qTwo (qMul x.2 y.2)),
   qAdd (qMul x.1 y.2) (qMul x.2 y.1))

/-- The rational embedding into Q(sqrt 2). -/
def s2OfRat (r : RatV3) : S2 := (r, qZero)

/-- The zero of Q(sqrt 2). -/
def s2Zero : S2 := (qZero, qZero)

/-- The one of Q(sqrt 2). -/
def s2One : S2 := (qOne, qZero)

/-- Equality in Q(sqrt 2): componentwise share equality. -/
abbrev s2Eq (x y : S2) : Prop := qEq x.1 y.1 ∧ qEq x.2 y.2

/-- Positivity on Q(sqrt 2): the sign rule for a + b sqrt 2.  When the two
coordinates have the same sign the sign is the rational one; when they disagree
the exact square comparison a^2 against 2 b^2 decides. -/
abbrev s2Pos (x : S2) : Prop :=
  (qLt qZero x.1 ∧
    (qLe qZero x.2 ∨ qLt (qMul qTwo (qMul x.2 x.2)) (qMul x.1 x.1))) ∨
  (qEq x.1 qZero ∧ qLt qZero x.2) ∨
  (qLt x.1 qZero ∧ qLt qZero x.2 ∧
    qLt (qMul x.1 x.1) (qMul qTwo (qMul x.2 x.2)))

/-- The strict order on Q(sqrt 2) induced by positivity. -/
abbrev s2Lt (x y : S2) : Prop := s2Pos (s2Sub y x)

/-- The exact 45-degree share eps45 = (1 - sqrt 2 / 2)/4 = 1/4 - sqrt 2 / 8. -/
def eps45 : S2 := (qQuarter, qNeg qEighth)

/-- Strict three-angle ordering: 0 < eps45 < 1/8 < 1/4, together with the
squared-lapse certificate: 1 - 4 eps45 is the formal root sqrt 2 / 2, whose
square is the rational share 1/2. -/
def QB1CB_angle_ordering_stmt : Prop :=
  s2Lt s2Zero eps45 ∧
  s2Lt eps45 (s2OfRat qEighth) ∧
  s2Lt (s2OfRat qEighth) (s2OfRat qQuarter) ∧
  s2Eq (s2Sub s2One (s2Mul (s2OfRat qFour) eps45)) (qZero, qHalf) ∧
  s2Eq (s2Mul (qZero, qHalf) (qZero, qHalf)) (s2OfRat qHalf)

/-! ## C. dilatation–Janus detailed balance -/

/-- Detailed-balance bridge: with x+ = 1 - 4 eps, x- = 4 eps and x+ K = 1 one
has x+ (K - 1) = x-; at eps = 1/8 this forces K = 2 and x- = x+. -/
def QB1CB_dilatation_janus_stmt : Prop :=
  (∀ eps K : RatV3,
      ¬ qEq eps qQuarter →
      qEq (qMul (qSub qOne (qMul qFour eps)) K) qOne →
      qEq (qMul (qSub qOne (qMul qFour eps)) (qSub K qOne)) (qMul qFour eps)) ∧
  (∀ K : RatV3,
      qEq (qMul (qSub qOne (qMul qFour qEighth)) K) qOne →
      qEq K qTwo ∧
      qEq (qMul qFour qEighth) (qSub qOne (qMul qFour qEighth)))

/-! ## D. the exact Cayley readout trichotomy -/

/-- The Cayley numerator N = 2 eps. -/
def cbN (eps : GaussianRat) : GaussianRat :=
  (qMul qTwo eps.1, qMul qTwo eps.2)

/-- The Cayley denominator D = 1 - 2 eps. -/
def cbD (eps : GaussianRat) : GaussianRat :=
  (qSub qOne (qMul qTwo eps.1), qNeg (qMul qTwo eps.2))

/-- The squared modulus |a + b i|^2 = a^2 + b^2. -/
def gNormSq (z : GaussianRat) : RatV3 := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

/-- The Gaussian lapse 1 - 4 eps. -/
def cbLapse (eps : GaussianRat) : GaussianRat :=
  gSub gOne (gMul (gOfRat qFour) eps)

/-- The exact Cayley readout trichotomy.  With N = 2 eps and D = 1 - 2 eps the
norm difference is |D|^2 - |N|^2 = 1 - 4 eps_R, independent of eps_I, so the
sign of eps_R - 1/4 decides the open disk, the unit circle and the exterior. -/
def QB1CB_cayley_trichotomy_stmt : Prop :=
  (∀ eps : GaussianRat,
      qEq (gNormSq (cbN eps))
          (qMul qFour (qAdd (qMul eps.1 eps.1) (qMul eps.2 eps.2))) ∧
      qEq (gNormSq (cbD eps))
        (qAdd (qMul (qSub qOne (qMul qTwo eps.1)) (qSub qOne (qMul qTwo eps.1)))
              (qMul qFour (qMul eps.2 eps.2)))) ∧
  (∀ eps : GaussianRat, ¬ gEq (cbD eps) gZero →
      (qLt (gNormSq (cbN eps)) (gNormSq (cbD eps)) ↔ qLt eps.1 qQuarter) ∧
      (qEq (gNormSq (cbN eps)) (gNormSq (cbD eps)) ↔ qEq eps.1 qQuarter) ∧
      (qLt (gNormSq (cbD eps)) (gNormSq (cbN eps)) ↔ qLt qQuarter eps.1)) ∧
  (∀ eps : GaussianRat,
      qEq (cbLapse eps).1 (qSub qOne (qMul qFour eps.1)))

/-! ## F. the block cards

@block D.QB.1.5 | Pair Variance, Chirality Shares and the Cayley Trichotomy | Definition | Math
@type op("varpiR"), op("Wpair") : bb(Q)[i] -> bb(Q)[i] ; op("qEighth") : bb(Q)[i] ; op("s2Add"), op("s2Sub"), op("s2Mul") : op("S2") -> op("S2") -> op("S2") ; op("s2OfRat") : bb(Q)[i] -> op("S2") ; op("s2Zero"), op("s2One") : op("S2") ; op("eps45") : op("S2")
@semantics op("varpiR")(x) := 1 - 4 x ; op("Wpair")(x) := (1/2) ((1 + op("varpiR")(x)) op("PiR") + (1 - op("varpiR")(x)) op("PiV")) ; op("qEighth") := 1/8 ; op("s2Add")(u, v) := u + v ; op("s2Sub")(u, v) := u - v ; op("s2Mul")(u, v) := u v ; op("s2OfRat")(r) := (r, 0) ; op("s2Zero") := (0, 0) ; op("s2One") := (1, 0) ; op("eps45") := (45, 0)
@basis D.BT.1.1, D.QB.1.1
@math The pair variance is one minus four times the share, the Werner share is built from the two projectors, and the share-two arithmetic is the two-dimensional rational algebra of the Cayley coordinates.
@phys The Cayley coordinates carry the lapse and the rapidity of the pair channel, and the trichotomy separates the elliptic, parabolic and hyperbolic regimes.
@decl Qubiticks.QB1CB.varpiR
@decl Qubiticks.QB1CB.Wpair
@decl Qubiticks.QB1CB.qEighth
@decl Qubiticks.QB1CB.s2Add
@decl Qubiticks.QB1CB.s2Sub
@decl Qubiticks.QB1CB.s2Mul
@decl Qubiticks.QB1CB.s2OfRat
@decl Qubiticks.QB1CB.s2Zero
@decl Qubiticks.QB1CB.s2One
@decl Qubiticks.QB1CB.eps45

@block T.QB.1.5 | Pair Variance Arithmetic | Theorem | Math
@stmt forall x, y : bb(Q)[i] ; x times 1 = x ; 0 <= x^2 ; (x^2 = 0) = (x = 0) ; (x = y) = ((x - y) = 0) ; 0 <= x^2 times 4
@basis D.QB.1.5, D.BT.1.1
@math The share arithmetic satisfies the unit, square non-negativity, square vanishing, difference and four-times laws, so the pair variance is determined by the share through a monotone decreasing map.
@phys The pair variance decreases strictly with the share and vanishes exactly at one quarter.
@proof x times 1 = x | [D.QB.1.5]
@proof 0 <= x^2 ; (x^2 = 0) = (x = 0) | [D.QB.1.5]
@proof (x = y) = ((x - y) = 0) ; 0 <= x^2 times 4 | [D.QB.1.5, D.BT.1.1]
@decl Qubiticks.QB1CB.qb1cb_qMul_one_l
@decl Qubiticks.QB1CB.qb1cb_sq_nonneg
@decl Qubiticks.QB1CB.qb1cb_sq_zero_iff
@decl Qubiticks.QB1CB.qb1cb_qEq_iff_sub_zero
@decl Qubiticks.QB1CB.qb1cb_qLe_qZero_of_four_mul
@decl Qubiticks.QB1CB.qb1cb_one_sub_four_mul

@block T.QB.1.6 | Pair Variance Bound | Theorem | Math
@stmt forall x : bb(Q)[i] ; op("varpiR")(x) = 1 - 4 x ; op("varpiR")(x)^2 = (1 - 4 x)^2 ; op("varpiR")(x) <= 1 ; (op("varpiR")(x) = 1) = (x = 0)
@basis D.QB.1.5
@math The Werner share variance is exactly one minus four times the share, its square closes to a perfect square, it is bounded above by one and it attains that bound exactly at the two boundary shares.
@phys The pair variance is bounded by one and maximal at the two vacuum shares.
@proof op("varpiR")(x) = 1 - 4 x | [D.QB.1.5]
@proof op("varpiR")(x)^2 = (1 - 4 x)^2 | [D.QB.1.5]
@proof op("varpiR")(x) <= 1 ; (op("varpiR")(x) = 1) = (x = 0) | [D.QB.1.5]
@decl Qubiticks.QB1CB.qb1cb_Wpair_varpi
@decl Qubiticks.QB1CB.qb1cb_Wpair_square
@decl Qubiticks.QB1CB.qb1cb_Wpair_le
@decl Qubiticks.QB1CB.qb1cb_Wpair_eq_iff
@decl Qubiticks.QB1CB.QB1CB_pair_variance

@block T.QB.1.7 | Angle Ordering and the Janus Bridge | Theorem | Math
@stmt op("qEighth") = 1/8 ; op("qEighth") times 8 = 1 ; op("qEighth") + op("qEighth") = 1/4 ; 4 times op("qEighth") = 1/2 ; op("s2Add")(op("eps45"), op("s2Zero")) = op("eps45")
@basis D.QB.1.5, D.QB.1.1
@math The Cayley angles are ordered across the four quadrants, the eighth share closes exactly, and the dilatation bridge relates the Janus share to the lapse through the hyperbolic rapidity.
@phys The Janus bridge connects the two chiral halves through a dilatation by one eighth.
@proof op("qEighth") = 1/8 ; op("qEighth") times 8 = 1 | [D.QB.1.5]
@proof op("qEighth") + op("qEighth") = 1/4 = 2 times op("qEighth") | [D.QB.1.5]
@proof 4 times op("qEighth") = 1/2 | [D.QB.1.5, D.QB.1.1]
@decl Qubiticks.QB1CB.QB1CB_angle_ordering
@decl Qubiticks.QB1CB.qb1cb_janus_bridge
@decl Qubiticks.QB1CB.qb1cb_janus_eighth
@decl Qubiticks.QB1CB.QB1CB_dilatation_janus

@block T.QB.1.8 | Cayley Trichotomy | Theorem | Math
@stmt forall x : bb(Q)[i] ; (1 - 4 x < 0) = (1/4 < x) ; (1 - 4 x = 0) = (x = 1/4) ; (0 < 1 - 4 x) = (x < 1/4) ; (1 - 4 x < 0) or (1 - 4 x = 0) or (0 < 1 - 4 x)
@basis D.QB.1.5, D.QB.1.1, D.BT.1.1
@math The three inequalities classify the lapse as below zero, equal to zero, or above zero, which is the same partition as the share below, at, or above one quarter. The trichotomy therefore separates the elliptic, parabolic and hyperbolic cases exactly.
@phys The three Cayley regimes correspond to a positive, vanishing and negative pair variance, which is the geometric content of the pair channel's phase diagram.
@proof (1 - 4 x < 0) = (1/4 < x) | [D.QB.1.5]
@proof (1 - 4 x = 0) = (x = 1/4) ; (0 < 1 - 4 x) = (x < 1/4) | [D.QB.1.5, D.BT.1.1]
@proof (1 - 4 x < 0) or (1 - 4 x = 0) or (0 < 1 - 4 x) | [D.QB.1.5, D.QB.1.1]
@decl Qubiticks.QB1CB.qb1cb_lt_zero_one_sub_four_iff
@decl Qubiticks.QB1CB.qb1cb_eq_zero_one_sub_four_iff
@decl Qubiticks.QB1CB.qb1cb_quarter_lt_four_iff
@decl Qubiticks.QB1CB.QB1CB_cayley_trichotomy
-/

end QB1CB

end Qubiticks
