import Qubiticks.Era0.Strata1_Qubitic.QB1_CutOrder_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs

/-!
Era 1 • Strata 3 (Leptonic) — LP.4b — SPEC: the Dedekind-cut positivity ceilings.

The leptonic tilt ladder needs four exact positivity ceilings.  §18 and §22 recorded
them as open, because bounding a cut argument was believed to need monotonicity of
`cosCut` on the positive quadrant plus a cut-level double-angle identity.  This tier
closes them without either.

The device is that the three tilt arguments are *rational shares*, not cuts.  For a
rational argument `a` the cut `cosRatCut a` is already exact, and the committed
truncation family gives the two-sided rational bracket

  `cosSum 3 a  <=  cos a  <=  cosSum 4 a`

Both endpoints are exact rationals and both are positive, so squaring preserves the
bracket and every ceiling below becomes an integer-cleared inequality between
rationals.  No quadrant shift, no monotonicity and no double-angle identity is used.

The scope is stated plainly: these are ceilings on `ofRat`-argument rational cuts,
not on cut-valued arguments.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP4b

open Qubiticks

/-! ## A. the tilt arguments

The tilt ladder's three positive arguments, each inside the window `(0, 4)` where
the truncation bracket applies, plus the reactor argument. -/

/-- The lepton tilt argument. -/
def xL : RatV3 := ⟨41, 50, by decide⟩

/-- The down tilt argument. -/
def xD : RatV3 := ⟨93, 100, by decide⟩

/-- The up tilt argument. -/
def xU : RatV3 := ⟨969, 1000, by decide⟩

/-- The reactor argument. -/
def xR : RatV3 := ⟨2, 9, by decide⟩

/-! ## B. the bracketing endpoints and the square term -/

/-- The lower truncation endpoint of the cosine at a rational argument. -/
def cosLo (a : RatV3) : RatV3 := cosSum 3 a

/-- The upper truncation endpoint of the cosine at a rational argument. -/
def cosHi (a : RatV3) : RatV3 := cosSum 4 a

/-- The square of the cosine cut at a rational argument. -/
def cosSq (a : RatV3) : Cut := cMul (cosRatCut a) (cosRatCut a)

/-- The half square of the lower sine truncation: the reactor bracket's left side. -/
def sinHalfSqLo : RatV3 := qMul qHalf (qMul (sinSum 1 xR) (sinSum 1 xR))

/-- The half square of the upper sine truncation: the reactor bracket's right side. -/
def sinHalfSqHi : RatV3 := qMul qHalf (qMul (sinSum 2 xR) (sinSum 2 xR))

/-! ## C. the three tilt ceilings and the reactor bracket

Each ceiling is division-free and reciprocal-free.  The pair `4 < 2/cos^2 < 5` is
carried as the rational facts `4 hi^2 < 2` and `2 < 5 lo^2` together with the
transport `ofRat lo^2 <= cos^2 <= ofRat hi^2`. -/

/-- The lepton tilt: `4 < 2 / cos^2(x_l) < 5`, the reciprocal form of
`2/5 < cos^2(x_l) < 1/2`. -/
def LP4b_tilt_l_ceiling_stmt : Prop :=
  cLe (ofRat (qMul (cosLo xL) (cosLo xL))) (cosSq xL) ∧
  cLe (cosSq xL) (ofRat (qMul (cosHi xL) (cosHi xL))) ∧
  qLt (qMul (qOfInt 4) (qMul (cosHi xL) (cosHi xL))) (qOfInt 2) ∧
  qLt (qOfInt 2) (qMul (qOfInt 5) (qMul (cosLo xL) (cosLo xL)))

/-- The down tilt: `5 < 2 / cos^2(x_d) < 6`, the reciprocal form of
`1/3 < cos^2(x_d) < 2/5`. -/
def LP4b_tilt_d_ceiling_stmt : Prop :=
  cLe (ofRat (qMul (cosLo xD) (cosLo xD))) (cosSq xD) ∧
  cLe (cosSq xD) (ofRat (qMul (cosHi xD) (cosHi xD))) ∧
  qLt (qMul (qOfInt 5) (qMul (cosHi xD) (cosHi xD))) (qOfInt 2) ∧
  qLt (qOfInt 2) (qMul (qOfInt 6) (qMul (cosLo xD) (cosLo xD)))

/-- The up tilt: `6 < 2 / cos^2(x_u) < 7`, the reciprocal form of
`2/7 < cos^2(x_u) < 1/3`. -/
def LP4b_tilt_u_ceiling_stmt : Prop :=
  cLe (ofRat (qMul (cosLo xU) (cosLo xU))) (cosSq xU) ∧
  cLe (cosSq xU) (ofRat (qMul (cosHi xU) (cosHi xU))) ∧
  qLt (qMul (qOfInt 6) (qMul (cosHi xU) (cosHi xU))) (qOfInt 3) ∧
  qLt (qOfInt 2) (qMul (qOfInt 7) (qMul (cosLo xU) (cosLo xU)))

/-- The reactor bracket: `24/1000 < sin^2(x_r)/2 < 25/1000`. -/
def LP4b_reactor_bracket_stmt : Prop :=
  qLt (⟨24, 1000, by decide⟩ : RatV3) sinHalfSqLo ∧
  qLt sinHalfSqHi (⟨25, 1000, by decide⟩ : RatV3)

/-! ## D. the block cards

@block D.LP.4b.1 | Tilt Arguments and the Square Cut | Definition | Math
@type op("xL"), op("xD"), op("xU"), op("xR") : bb(Q)[i] ; op("cosLo"), op("cosHi") : bb(Q)[i] -> bb(Q)[i] ; op("cosSq") : bb(Q)[i] -> op("Cut") ; op("sinHalfSqLo"), op("sinHalfSqHi") : bb(Q)[i]
@semantics op("xL") := 41/50 ; op("xD") := 93/100 ; op("xU") := 969/1000 ; op("xR") := 2/9 ; op("cosLo")(a) := op("cosSum")(3, a) ; op("cosHi")(a) := op("cosSum")(4, a) ; op("cosSq")(a) := op("cos")(a)^2 ; op("sinHalfSqLo") := (1/2) op("sinSum")(1, op("xR"))^2 ; op("sinHalfSqHi") := (1/2) op("sinSum")(2, op("xR"))^2
@basis D.BT.1.1, D.BT.3.1, D.QB.1.1
@math The three tilt arguments and the reactor argument are rational shares inside the window in which the truncation bracket applies. The bracketing endpoints are the third odd and fourth even cosine truncations, and the square cut is the product of the cosine cut at the same argument with itself.
@phys The three tilt arguments are the leptonic tilt ladder's positive arguments, and the reactor argument is the raised cosine of the reactor mixing angle.
@decl Qubiticks.LP4b.xL
@decl Qubiticks.LP4b.xD
@decl Qubiticks.LP4b.xU
@decl Qubiticks.LP4b.xR
@decl Qubiticks.LP4b.cosLo
@decl Qubiticks.LP4b.cosHi
@decl Qubiticks.LP4b.cosSq
@decl Qubiticks.LP4b.sinHalfSqLo
@decl Qubiticks.LP4b.sinHalfSqHi

@block T.LP.4b.1 | Lepton Tilt Ceiling | Theorem | Math
@stmt op("cosLo")(op("xL"))^2 <= op("cosSq")(op("xL")) ; op("cosSq")(op("xL")) <= op("cosHi")(op("xL"))^2 ; 4 times op("cosHi")(op("xL"))^2 < 2 ; 2 < 5 times op("cosLo")(op("xL"))^2
@basis D.LP.4b.1, D.BT.3.1, D.QB.1.1
@math At the lepton tilt argument the cosine cut is bracketed by the third odd and fourth even truncations, both positive, so squaring preserves the bracket. The two rational facts express the reciprocal ceiling four below two over the squared cosine below five.
@phys The lepton tilt sits in the fourth positivity band, pinning its charge above two fifths and below one half.
@proof op("cLe")(op("ofRat")(op("cosLo")(op("xL"))^2), op("cosSq")(op("xL"))) | [D.LP.4b.1, D.BT.3.1]
@proof op("cLe")(op("cosSq")(op("xL")), op("ofRat")(op("cosHi")(op("xL"))^2)) | [D.LP.4b.1, D.BT.3.1]
@proof 4 times op("cosHi")(op("xL"))^2 < 2 < 5 times op("cosLo")(op("xL"))^2 | [D.LP.4b.1]
@decl Qubiticks.LP4b.LP4b_tilt_l_ceiling

@block T.LP.4b.2 | Down Tilt Ceiling | Theorem | Math
@stmt op("cosLo")(op("xD"))^2 <= op("cosSq")(op("xD")) ; op("cosSq")(op("xD")) <= op("cosHi")(op("xD"))^2 ; 5 times op("cosHi")(op("xD"))^2 < 2 ; 2 < 6 times op("cosLo")(op("xD"))^2
@basis D.LP.4b.1, D.BT.3.1, D.QB.1.1
@math At the down tilt argument the same truncation bracket squares to bracket the square cut, and the two rational facts express the reciprocal ceiling five below two over the squared cosine below six.
@phys The down tilt sits in the fifth positivity band, pinning its charge above one third and below two fifths.
@proof op("cLe")(op("ofRat")(op("cosLo")(op("xD"))^2), op("cosSq")(op("xD"))) | [D.LP.4b.1, D.BT.3.1]
@proof op("cLe")(op("cosSq")(op("xD")), op("ofRat")(op("cosHi")(op("xD"))^2)) | [D.LP.4b.1, D.BT.3.1]
@proof 5 times op("cosHi")(op("xD"))^2 < 2 < 6 times op("cosLo")(op("xD"))^2 | [D.LP.4b.1]
@decl Qubiticks.LP4b.LP4b_tilt_d_ceiling

@block T.LP.4b.3 | Up Tilt Ceiling | Theorem | Math
@stmt op("cosLo")(op("xU"))^2 <= op("cosSq")(op("xU")) ; op("cosSq")(op("xU")) <= op("cosHi")(op("xU"))^2 ; 6 times op("cosHi")(op("xU"))^2 < 3 ; 2 < 7 times op("cosLo")(op("xU"))^2
@basis D.LP.4b.1, D.BT.3.1, D.QB.1.1
@math At the up tilt argument the squared bracket holds and the two rational facts express the reciprocal ceiling six below two over the squared cosine below seven.
@phys The up tilt sits in the sixth positivity band, pinning its charge above two sevenths and below one third.
@proof op("cLe")(op("ofRat")(op("cosLo")(op("xU"))^2), op("cosSq")(op("xU"))) | [D.LP.4b.1, D.BT.3.1]
@proof op("cLe")(op("cosSq")(op("xU")), op("ofRat")(op("cosHi")(op("xU"))^2)) | [D.LP.4b.1, D.BT.3.1]
@proof 6 times op("cosHi")(op("xU"))^2 < 3 ; 2 < 7 times op("cosLo")(op("xU"))^2 | [D.LP.4b.1]
@decl Qubiticks.LP4b.LP4b_tilt_u_ceiling

@block T.LP.4b.4 | Reactor Bracket | Theorem | Math
@stmt 24/1000 < op("sinHalfSqLo") ; op("sinHalfSqHi") < 25/1000 ; op("sinHalfSqLo") < op("sinHalfSqHi") ; 24/1000 < 25/1000
@basis D.LP.4b.1, D.BT.1.1
@math The two half squares of the sine truncations at the reactor argument are exact rationals, and the strictly increasing family gives twenty-four thousandths below the lower half square and the upper half square below twenty-five thousandths.
@phys The reactor mixing angle's half squared sine sits inside the twenty-four to twenty-five thousandths window, which is the reactor bracket of the leptonic sector.
@proof 24/1000 < op("sinHalfSqLo") | [D.LP.4b.1]
@proof op("sinHalfSqHi") < 25/1000 | [D.LP.4b.1, D.BT.1.1]
@proof op("sinHalfSqLo") < op("sinHalfSqHi") | [D.LP.4b.1]
@decl Qubiticks.LP4b.LP4b_reactor_bracket
-/

end LP4b

end Qubiticks
