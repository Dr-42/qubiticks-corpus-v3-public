import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_PiCut_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Core.CutTrigKit

/-!
Era 0 - Stratum 1 (Qubitic) - QB.13 - constructive trigonometry and the Koide
cut closure: SPEC (definitions and statements).

Pure `RatV3` and committed `BT3a` Dedekind-cut `cosRatCut` algebra.  The
module provides the Stratum-1 algebraic and `cosRatCut` prerequisites available
to higher strata (`LP4b`, `HD2`): the constructive 120-degree cosine/sine
triple and Koide `Q = 2/3` certificates, the `cos(pi/4) = 1/sqrt(2)` /
epsilon(pi/4) sandwich, and the actual `pi/3 - delta` Koide positivity
ceilings across all three channels.  Zero floats, zero division, zero square
roots.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB13

open Qubiticks

/-! ## A. the three cosine-sine slots and the Koide amplitudes -/

/-- The zeroth cosine slot `c0(c) = c`. -/
def c0 (c : RatV3) : RatV3 := c

/-- The first cosine slot `c1 = -(1/2)c - (1/2) r3 s`. -/
def c1 (c s r3 : RatV3) : RatV3 := qMul qHalf (qSub (qNeg c) (qMul r3 s))

/-- The second cosine slot `c2 = -(1/2)c + (1/2) r3 s`. -/
def c2 (c s r3 : RatV3) : RatV3 := qMul qHalf (qAdd (qNeg c) (qMul r3 s))

/-- The zeroth sine slot `s0 = s`. -/
def s0 (s : RatV3) : RatV3 := s

/-- The first sine slot `s1 = -(1/2)s + (1/2) r3 c`. -/
def s1 (c s r3 : RatV3) : RatV3 := qMul qHalf (qAdd (qNeg s) (qMul r3 c))

/-- The second sine slot `s2 = -(1/2)s - (1/2) r3 c`. -/
def s2 (c s r3 : RatV3) : RatV3 := qMul qHalf (qSub (qNeg s) (qMul r3 c))

/-- The Koide amplitude `zk = 1 + r2 c_k`. -/
def zk (ck r2 : RatV3) : RatV3 := qAdd qOne (qMul r2 ck)

/-- The three-square sum helper `a^2 + b^2 + d^2`. -/
def sumSq3 (a b d : RatV3) : RatV3 := qAdd (qAdd (qMul a a) (qMul b b)) (qMul d d)

/-- The share `3/2`. -/
def q3_2 : RatV3 := ⟨3, 2, by decide⟩

/-- The cosine-triple theorem of QB.13: the general addition and double-angle
unit-circle laws, the unconditional 120-degree linear cancellations, the exact
quadratic and double-angle certificates, the Koide Q = 2/3 certificate and its
unconditional consequence. -/
def QB13_trig_addition_and_koide_triple_stmt : Prop :=
  (∀ ca sa cb sb : RatV3,
    qEq
      (qAdd
        (qMul (qSub (qMul ca cb) (qMul sa sb))
          (qSub (qMul ca cb) (qMul sa sb)))
        (qMul (qAdd (qMul sa cb) (qMul ca sb))
          (qAdd (qMul sa cb) (qMul ca sb))))
      (qMul (qAdd (qMul ca ca) (qMul sa sa))
        (qAdd (qMul cb cb) (qMul sb sb)))) ∧
  (∀ ca sa : RatV3,
    qEq
      (qAdd
        (qMul (qSub (qMul ca ca) (qMul sa sa))
          (qSub (qMul ca ca) (qMul sa sa)))
        (qMul (qMul (qOfInt 2) (qMul ca sa))
          (qMul (qOfInt 2) (qMul ca sa))))
      (qMul (qAdd (qMul ca ca) (qMul sa sa))
        (qAdd (qMul ca ca) (qMul sa sa)))) ∧
  (∀ c s r3 : RatV3,
    qEq (qAdd (qAdd (c0 c) (c1 c s r3)) (c2 c s r3)) qZero) ∧
  (∀ c s r3 : RatV3,
    qEq (qAdd (qAdd (s0 s) (s1 c s r3)) (s2 c s r3)) qZero) ∧
  (∀ c s r3 r2 : RatV3,
    qEq
      (qAdd (qAdd (zk (c0 c) r2) (zk (c1 c s r3) r2)) (zk (c2 c s r3) r2))
      (qOfInt 3)) ∧
  (∀ c s r3 : RatV3,
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3))) (qOfInt 3))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))) ∧
  (∀ c s r3 : RatV3,
    qEq
      (qSub (qMul (qOfInt 2) (sumSq3 (s0 s) (s1 c s r3) (s2 c s r3))) (qOfInt 3))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul c c)))) ∧
  (∀ c s r3 : RatV3,
    qEq
      (qAdd
        (qAdd
          (qSub (qMul (qOfInt 2) (qMul (c0 c) (c0 c))) qOne)
          (qSub (qMul (qOfInt 2) (qMul (c1 c s r3) (c1 c s r3))) qOne))
        (qSub (qMul (qOfInt 2) (qMul (c2 c s r3) (c2 c s r3))) qOne))
      (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))) ∧
  (∀ c s r3 r2 : RatV3,
    qEq
      (qSub
        (qMul (qOfInt 2)
          (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2) (zk (c2 c s r3) r2)))
        (qOfInt 12))
      (qAdd (qMul (qOfInt 3) (qSub (qMul r2 r2) (qOfInt 2)))
        (qMul (qMul r2 r2)
          (qAdd (qMul (qOfInt 3) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
            (qMul (qSub (qMul r3 r3) (qOfInt 3)) (qMul s s)))))) ∧
  (∀ c s r3 r2 : RatV3,
    qEq (qAdd (qMul c c) (qMul s s)) qOne →
    qEq (qMul r3 r3) (qOfInt 3) →
    qEq (qMul r2 r2) (qOfInt 2) →
      qEq (sumSq3 (c0 c) (c1 c s r3) (c2 c s r3)) q3_2 ∧
      qEq (sumSq3 (zk (c0 c) r2) (zk (c1 c s r3) r2) (zk (c2 c s r3) r2))
        (qOfInt 6))

/-! ## B. the pi/4 cut sandwich -/

/-- The committed lower share `314/100`. -/
def q314_100 : RatV3 := ⟨314, 100, by decide⟩

/-- The committed upper share `315/100`. -/
def q315_100 : RatV3 := ⟨315, 100, by decide⟩

/-- The share `99/100`. -/
def q99_100 : RatV3 := ⟨99, 100, by decide⟩

/-- The share `101/100`. -/
def q101_100 : RatV3 := ⟨101, 100, by decide⟩

/-- The share `73/1000`. -/
def q73_1000 : RatV3 := ⟨73, 1000, by decide⟩

/-- The share `74/1000`. -/
def q74_1000 : RatV3 := ⟨74, 1000, by decide⟩

/-- The lower pi/4 endpoint `157/200`. -/
def x4Lo : RatV3 := ⟨157, 200, by decide⟩

/-- The upper pi/4 endpoint `63/80`. -/
def x4Hi : RatV3 := ⟨63, 80, by decide⟩

/-- The lower cosine endpoint `cosSum 3 x4Hi`. -/
def c4Lo : RatV3 := cosSum 3 x4Hi

/-- The upper cosine endpoint `cosSum 4 x4Lo`. -/
def c4Hi : RatV3 := cosSum 4 x4Lo

/-- The lower epsilon endpoint `(1 - c4Hi)/4`. -/
def eps4Lo : RatV3 := qMul qQuarter (qSub qOne c4Hi)

/-- The upper epsilon endpoint `(1 - c4Lo)/4`. -/
def eps4Hi : RatV3 := qMul qQuarter (qSub qOne c4Lo)

/-- The pi/4 cut sandwich theorem of QB.13: the exact endpoints, the cosine
square enclosure, the epsilon(pi/4) enclosure and the cut-level lifts. -/
def QB13_pi_quarter_cut_sandwich_stmt : Prop :=
  (cLt (ofRat q314_100) piCut ∧ cLt piCut (ofRat q315_100)) ∧
  qEq (qMul (qOfInt 4) x4Lo) q314_100 ∧
  qEq (qMul (qOfInt 4) x4Hi) q315_100 ∧
  qLt x4Lo x4Hi ∧
  qLt qZero c4Lo ∧
  qLt c4Lo c4Hi ∧
  qLt q99_100 (qMul (qOfInt 2) (qMul c4Lo c4Lo)) ∧
  qLt (qMul (qOfInt 2) (qMul c4Lo c4Lo)) qOne ∧
  qLt qOne (qMul (qOfInt 2) (qMul c4Hi c4Hi)) ∧
  qLt (qMul (qOfInt 2) (qMul c4Hi c4Hi)) q101_100 ∧
  qLt q73_1000 eps4Lo ∧
  qLt eps4Lo eps4Hi ∧
  qLt eps4Hi q74_1000 ∧
  cLe (ofRat c4Lo) (cosRatCut x4Hi) ∧
  cLe (cosRatCut x4Lo) (ofRat c4Hi) ∧
  cEq (cMul (ofRat qTwo) (cMul (cosCut CutTrigKit.piQuarter) (cosCut CutTrigKit.piQuarter)))
    (ofRat qOne)

/-! ## C. the pi/3 - delta Koide ceilings -/

/-- The share `157/150`. -/
def q157_150 : RatV3 := ⟨157, 150, by decide⟩

/-- The share `21/20`. -/
def q21_20 : RatV3 := ⟨21, 20, by decide⟩

/-- The share `2/9`. -/
def q2_9 : RatV3 := QB2.deltaL

/-- The share `1/9`. -/
def q1_9 : RatV3 := qMul qHalf QB2.deltaL

/-- The share `2/27`. -/
def q2_27 : RatV3 := QB2.deltaQ

/-- The lower pi/3 endpoint `157/150`. -/
def pi3Lo : RatV3 := q157_150

/-- The upper pi/3 endpoint `21/20`. -/
def pi3Hi : RatV3 := q21_20

/-- The lepton lower argument `371/450`. -/
def aLLo : RatV3 := ⟨371, 450, by decide⟩

/-- The lepton upper argument `149/180`. -/
def aLHi : RatV3 := ⟨149, 180, by decide⟩

/-- The down lower argument `421/450`. -/
def aDLo : RatV3 := ⟨421, 450, by decide⟩

/-- The down upper argument `169/180`. -/
def aDHi : RatV3 := ⟨169, 180, by decide⟩

/-- The up lower argument `1313/1350`. -/
def aULo : RatV3 := ⟨1313, 1350, by decide⟩

/-- The up upper argument `527/540`. -/
def aUHi : RatV3 := ⟨527, 540, by decide⟩

/-- The pi/3 - delta Koide ceiling theorem of QB.13: the exact arithmetic,
the three strict cleared ceiling bands and all six cut-level lifts. -/
def QB13_pi_third_koide_ceilings_stmt : Prop :=
  (cLt (ofRat q314_100) piCut ∧ cLt piCut (ofRat q315_100)) ∧
  qEq aLLo (qSub pi3Lo q2_9) ∧
  qEq aLHi (qSub pi3Hi q2_9) ∧
  qEq aDLo (qSub pi3Lo q1_9) ∧
  qEq aDHi (qSub pi3Hi q1_9) ∧
  qEq aULo (qSub pi3Lo q2_27) ∧
  qEq aUHi (qSub pi3Hi q2_27) ∧
  qLt qZero (cosSum 3 aLHi) ∧
  qLt (qMul (qOfInt 4) (qMul (cosSum 4 aLLo) (cosSum 4 aLLo))) (qOfInt 2) ∧
  qLt (qOfInt 2) (qMul (qOfInt 5) (qMul (cosSum 3 aLHi) (cosSum 3 aLHi))) ∧
  qLt qZero (cosSum 3 aDHi) ∧
  qLt (qMul (qOfInt 5) (qMul (cosSum 4 aDLo) (cosSum 4 aDLo))) (qOfInt 2) ∧
  qLt (qOfInt 2) (qMul (qOfInt 6) (qMul (cosSum 3 aDHi) (cosSum 3 aDHi))) ∧
  qLt qZero (cosSum 3 aUHi) ∧
  qLt (qMul (qOfInt 6) (qMul (cosSum 4 aULo) (cosSum 4 aULo))) (qOfInt 2) ∧
  qLt (qOfInt 2) (qMul (qOfInt 7) (qMul (cosSum 3 aUHi) (cosSum 3 aUHi))) ∧
  cLe (ofRat (cosSum 3 aLHi)) (cosRatCut aLHi) ∧
  cLe (cosRatCut aLLo) (ofRat (cosSum 4 aLLo)) ∧
  cLe (ofRat (cosSum 3 aDHi)) (cosRatCut aDHi) ∧
  cLe (cosRatCut aDLo) (ofRat (cosSum 4 aDLo)) ∧
  cLe (ofRat (cosSum 3 aUHi)) (cosRatCut aUHi) ∧
  cLe (cosRatCut aULo) (ofRat (cosSum 4 aULo))

/-- The pi/3 - delta Koide ceilings lifted onto the actual Dedekind-cut cosine at the
cut argument (piThird - delta) for the three channels (2/9, 1/9, 2/27).  The upper
bound comes from cosRatCut aHi <= cosCut (piThird - delta) via the cut transfer and the
lower from cosCut (piThird - delta) <= cosRatCut aLo; each ceiling band is then
certified on the whole channel interval. -/
def QB13_pi_third_cut_ceilings_stmt : Prop :=
  (cLe (ofRat (cosSum 3 aLHi)) (cosCut (cSub CutTrigKit.piThird (ofRat q2_9))) ∧
   cLe (cosCut (cSub CutTrigKit.piThird (ofRat q2_9))) (ofRat (cosSum 4 aLLo))) ∧
  (cLe (ofRat (cosSum 3 aDHi)) (cosCut (cSub CutTrigKit.piThird (ofRat q1_9))) ∧
   cLe (cosCut (cSub CutTrigKit.piThird (ofRat q1_9))) (ofRat (cosSum 4 aDLo))) ∧
  (cLe (ofRat (cosSum 3 aUHi)) (cosCut (cSub CutTrigKit.piThird (ofRat q2_27))) ∧
   cLe (cosCut (cSub CutTrigKit.piThird (ofRat q2_27))) (ofRat (cosSum 4 aULo)))

/-!
## E. the block cards

@block D.QB.13.1 | Cosine-Sine Slots, Koide Amplitudes and the Triple Shares | Definition | Math
@type op("c0"), op("s0") : bb(Q)[i] -> bb(Q)[i] ; op("c1"), op("c2"), op("s1"), op("s2") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("zk") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("sumSq3") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("q3_2") : bb(Q)[i]
@semantics op("c0")(c) := c ; op("c1")(c, s, r_3) := -(1/2) c - (1/2) r_3 s ; op("c2")(c, s, r_3) := -(1/2) c + (1/2) r_3 s ; op("s0")(s) := s ; op("s1")(c, s, r_3) := -(1/2) s + (1/2) r_3 c ; op("s2")(c, s, r_3) := -(1/2) s - (1/2) r_3 c ; op("zk")(c_k, r_2) := 1 + r_2 c_k ; op("sumSq3")(a, b, d) := a^2 + b^2 + d^2 ; op("q3_2") := 3/2
@basis D.BT.1.1
@math The three cosine slots are c0 = c, c1 = -(1/2)c - (1/2) r_3 s and c2 = -(1/2)c + (1/2) r_3 s; the three sine slots are s0 = s, s1 = -(1/2)s + (1/2) r_3 c and s2 = -(1/2)s - (1/2) r_3 c. The Koide amplitudes are zk = 1 + r_2 c_k, and sumSq3(a, b, d) = a^2 + b^2 + d^2. The share 3/2 is q3_2.
@phys The three slots are the 120-degree cosine and sine partners of the Koide triple. The radial share r3 = sqrt(3) and the Koide share r2 = sqrt(2) enter linearly, while the catch-all ladder c, s carries the unit-circle constraint. The identities below show that the linear sum, the quadratic sum and the Koide Q = 2/3 are exactly controlled by c^2 + s^2 - 1, r3^2 - 3 and r2^2 - 2. These certificates are the Stratum-1 algebraic prerequisites available to the higher stratum HD2, which does not need to assume C_1 = C_2 = 0.
@decl Qubiticks.QB13.c0
@decl Qubiticks.QB13.c1
@decl Qubiticks.QB13.c2
@decl Qubiticks.QB13.s0
@decl Qubiticks.QB13.s1
@decl Qubiticks.QB13.s2
@decl Qubiticks.QB13.zk
@decl Qubiticks.QB13.sumSq3
@decl Qubiticks.QB13.q3_2

@block T.QB.13.1 | Constructive Addition, Double-Angle and Koide Q = 2/3 | Theorem | Math
@stmt forall c_a, s_a, c_b, s_b : bb(Q)[i] ; (c_a c_b - s_a s_b)^2 + (s_a c_b + c_a s_b)^2 = (c_a^2 + s_a^2) (c_b^2 + s_b^2) ; forall c_a, s_a : bb(Q)[i] ; (c_a^2 - s_a^2)^2 + (2 c_a s_a)^2 = (c_a^2 + s_a^2)^2 ; forall c, s, r_3 : bb(Q)[i] ; op("c0")(c) + op("c1")(c, s, r_3) + op("c2")(c, s, r_3) = 0 ; forall c, s, r_3 : bb(Q)[i] ; op("s0")(s) + op("s1")(c, s, r_3) + op("s2")(c, s, r_3) = 0 ; forall c, s, r_3, r_2 : bb(Q)[i] ; op("zk")(op("c0")(c), r_2) + op("zk")(op("c1")(c, s, r_3), r_2) + op("zk")(op("c2")(c, s, r_3), r_2) = 3 ; forall c, s, r_3 : bb(Q)[i] ; 2 (op("c0")(c)^2 + op("c1")(c, s, r_3)^2 + op("c2")(c, s, r_3)^2) - 3 = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2 ; forall c, s, r_3 : bb(Q)[i] ; 2 (op("s0")(s)^2 + op("s1")(c, s, r_3)^2 + op("s2")(c, s, r_3)^2) - 3 = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) c^2 ; forall c, s, r_3 : bb(Q)[i] ; (2 op("c0")(c)^2 - 1) + (2 op("c1")(c, s, r_3)^2 - 1) + (2 op("c2")(c, s, r_3)^2 - 1) = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2 ; forall c, s, r_3, r_2 : bb(Q)[i] ; 2 (op("zk")(op("c0")(c), r_2)^2 + op("zk")(op("c1")(c, s, r_3), r_2)^2 + op("zk")(op("c2")(c, s, r_3), r_2)^2) - 12 = 3 (r_2^2 - 2) + r_2^2 (3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2) ; forall c, s, r_3, r_2 : bb(Q)[i] ; (c^2 + s^2 = 1) ==> (r_3^2 = 3) ==> (r_2^2 = 2) ==> (op("c0")(c)^2 + op("c1")(c, s, r_3)^2 + op("c2")(c, s, r_3)^2 = 3/2 and op("zk")(op("c0")(c), r_2)^2 + op("zk")(op("c1")(c, s, r_3), r_2)^2 + op("zk")(op("c2")(c, s, r_3), r_2)^2 = 6)
@basis D.QB.13.1, D.BT.1.1
@math Universally over the shares, the angle-addition and double-angle unit-circle identities hold: (c_a c_b - s_a s_b)^2 + (s_a c_b + c_a s_b)^2 = (c_a^2 + s_a^2) (c_b^2 + s_b^2) and (c_a^2 - s_a^2)^2 + (2 c_a s_a)^2 = (c_a^2 + s_a^2)^2. The 120-degree slots satisfy c0 + c1 + c2 = 0, s0 + s1 + s2 = 0 and z0 + z1 + z2 = 3. The exact quadratic certificates are 2(c0^2 + c1^2 + c2^2) - 3 = 3(c^2 + s^2 - 1) + (r_3^2 - 3)s^2 and 2(s0^2 + s1^2 + s2^2) - 3 = 3(c^2 + s^2 - 1) + (r_3^2 - 3)c^2, with the expanded double-angle version (2 c0^2 - 1) + (2 c1^2 - 1) + (2 c2^2 - 1) equal to the same right side. The exact Koide Q = 2/3 certificate is 2(z0^2 + z1^2 + z2^2) - 12 = 3(r_2^2 - 2) + r_2^2 (3(c^2 + s^2 - 1) + (r_3^2 - 3)s^2). Consequently c^2 + s^2 = 1, r_3^2 = 3 and r_2^2 = 2 imply c0^2 + c1^2 + c2^2 = 3/2 and z0^2 + z1^2 + z2^2 = 6.
@phys The 120-degree cosine triple is the Koide phase geometry: c0, c1, c2 are the projections of a unit share pair onto the three rays separated by 120 degrees, and s0, s1, s2 are the corresponding sines. The linear sum vanishes, while each quadratic sum equals 3/2 exactly when the pair lies on the unit circle and r3^2 = 3. The Koide amplitudes zk = 1 + r2 c_k then have square sum 6 exactly when r2^2 = 2, so Q = 2/3 follows without any unproved C_1 = C_2 = 0 assumption.
@proof forall c_a, s_a, c_b, s_b : bb(Q)[i] ; (c_a c_b - s_a s_b)^2 + (s_a c_b + c_a s_b)^2 = (c_a^2 + s_a^2) (c_b^2 + s_b^2) | [D.QB.13.1, D.BT.1.1]
@proof forall c_a, s_a : bb(Q)[i] ; (c_a^2 - s_a^2)^2 + (2 c_a s_a)^2 = (c_a^2 + s_a^2)^2 | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3 : bb(Q)[i] ; op("c0")(c) + op("c1")(c, s, r_3) + op("c2")(c, s, r_3) = 0 ; op("s0")(s) + op("s1")(c, s, r_3) + op("s2")(c, s, r_3) = 0 | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3, r_2 : bb(Q)[i] ; op("zk")(op("c0")(c), r_2) + op("zk")(op("c1")(c, s, r_3), r_2) + op("zk")(op("c2")(c, s, r_3), r_2) = 3 | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3 : bb(Q)[i] ; 2 (op("c0")(c)^2 + op("c1")(c, s, r_3)^2 + op("c2")(c, s, r_3)^2) - 3 = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2 ; 2 (op("s0")(s)^2 + op("s1")(c, s, r_3)^2 + op("s2")(c, s, r_3)^2) - 3 = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) c^2 | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3 : bb(Q)[i] ; (2 op("c0")(c)^2 - 1) + (2 op("c1")(c, s, r_3)^2 - 1) + (2 op("c2")(c, s, r_3)^2 - 1) = 3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2 | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3, r_2 : bb(Q)[i] ; 2 (op("zk")(op("c0")(c), r_2)^2 + op("zk")(op("c1")(c, s, r_3), r_2)^2 + op("zk")(op("c2")(c, s, r_3), r_2)^2) - 12 = 3 (r_2^2 - 2) + r_2^2 (3 (c^2 + s^2 - 1) + (r_3^2 - 3) s^2) | [D.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3, r_2 : bb(Q)[i] ; (c^2 + s^2 = 1) ==> (r_3^2 = 3) ==> (r_2^2 = 2) ==> (op("c0")(c)^2 + op("c1")(c, s, r_3)^2 + op("c2")(c, s, r_3)^2 = 3/2 and op("zk")(op("c0")(c), r_2)^2 + op("zk")(op("c1")(c, s, r_3), r_2)^2 + op("zk")(op("c2")(c, s, r_3), r_2)^2 = 6) | [D.QB.13.1, D.BT.1.1]
@decl Qubiticks.QB13.QB13_trig_addition_and_koide_triple

@block D.QB.13.2 | Pi-Quarter Endpoints, Cosine Square and Epsilon Shares | Definition | Math
@type op("q314_100"), op("q315_100"), op("q99_100"), op("q101_100"), op("q73_1000"), op("q74_1000"), op("x4Lo"), op("x4Hi"), op("c4Lo"), op("c4Hi"), op("eps4Lo"), op("eps4Hi") : bb(Q)[i]
@semantics op("q314_100") := 314/100 ; op("q315_100") := 315/100 ; op("q99_100") := 99/100 ; op("q101_100") := 101/100 ; op("q73_1000") := 73/1000 ; op("q74_1000") := 74/1000 ; op("x4Lo") := 157/200 ; op("x4Hi") := 63/80 ; op("c4Lo") := op("cosSum")(3, op("x4Hi")) ; op("c4Hi") := op("cosSum")(4, op("x4Lo")) ; op("eps4Lo") := (1 - op("c4Hi"))/4 ; op("eps4Hi") := (1 - op("c4Lo"))/4
@basis D.BT.3.2, D.BT.2.2, D.BT.1.1
@math The committed pi interval is 314/100 < pi < 315/100. The exact pi/4 endpoints are x4Lo = 157/200 and x4Hi = 63/80. The lower cosine endpoint is c4Lo = cosSum 3 x4Hi and the upper is c4Hi = cosSum 4 x4Lo. The epsilon endpoints are eps4Lo = (1 - c4Hi)/4 and eps4Hi = (1 - c4Lo)/4. The comparison shares are 99/100, 101/100, 73/1000 and 74/1000.
@phys The pi/4 sandwich is the constructive replacement for cos(pi/4) = 1/sqrt(2): the committed lower and upper Taylor truncations of the cosine, evaluated at the two rational endpoints of the pi/4 interval, enclose 1/2 for the squared cosine at pi/4 and trap epsilon(pi/4) = (1 - the cosine at pi/4)/4 between 73/1000 and 74/1000, matching the HD2 epsilon45 share.
@decl Qubiticks.QB13.q314_100
@decl Qubiticks.QB13.q315_100
@decl Qubiticks.QB13.q99_100
@decl Qubiticks.QB13.q101_100
@decl Qubiticks.QB13.q73_1000
@decl Qubiticks.QB13.q74_1000
@decl Qubiticks.QB13.x4Lo
@decl Qubiticks.QB13.x4Hi
@decl Qubiticks.QB13.c4Lo
@decl Qubiticks.QB13.c4Hi
@decl Qubiticks.QB13.eps4Lo
@decl Qubiticks.QB13.eps4Hi

@block T.QB.13.2 | Constructive Pi-Quarter Cut Sandwich | Theorem | Math
@stmt (314/100 < pi and pi < 315/100) ; 4 op("x4Lo") = 314/100 ; 4 op("x4Hi") = 315/100 ; op("x4Lo") < op("x4Hi") ; 0 < op("c4Lo") ; op("c4Lo") < op("c4Hi") ; 99/100 < 2 (op("c4Lo")^2) ; 2 (op("c4Lo")^2) < 1 ; 1 < 2 (op("c4Hi")^2) ; 2 (op("c4Hi")^2) < 101/100 ; 73/1000 < op("eps4Lo") ; op("eps4Lo") < op("eps4Hi") ; op("eps4Hi") < 74/1000 ; op("c4Lo") <= op("cos")(op("x4Hi")) ; op("cos")(op("x4Lo")) <= op("c4Hi") ; 2 (op("cosCut")(op("piQuarter"))^2) = 1
@basis T.BT.3.2, D.QB.13.2, D.BT.3.2, D.BT.2.2, D.BT.1.1
@math From the committed 314/100 < pi < 315/100, the pi/4 endpoints are x4Lo = 157/200 and x4Hi = 63/80, with 4 x4Lo = 314/100 and 4 x4Hi = 315/100. The truncation endpoints satisfy 0 < c4Lo < c4Hi and the strict cosine-square enclosure 99/100 < 2 c4Lo^2 < 1 < 2 c4Hi^2 < 101/100. The epsilon shares satisfy 73/1000 < eps4Lo < eps4Hi < 74/1000. The cut-level lifts are c4Lo <= cos(x4Hi) and cos(x4Lo) <= c4Hi. The quarter turn now closes its cut square: 2 (cosCut piQuarter)^2 = 1, retiring the Section 10 HD2 gap.
@phys The two endpoint inequalities are the constructive pi/4 identification: the lower odd truncation at the upper endpoint lies below the cosine cut, and the upper even truncation at the lower endpoint lies above it. Squaring preserves the bracket because both endpoints are positive, so the squared cosine at pi/4 is trapped in (99/200, 101/200) and epsilon(pi/4) is trapped in (73/1000, 74/1000), exactly the HD2 epsilon45 window.
@proof op("cLt")(op("ofRat")(314/100), pi) and op("cLt")(pi, op("ofRat")(315/100)) | [T.BT.3.2, D.BT.3.2]
@proof 4 op("x4Lo") = 314/100 ; 4 op("x4Hi") = 315/100 ; op("x4Lo") < op("x4Hi") | [D.QB.13.2, D.BT.1.1]
@proof 0 < op("c4Lo") ; op("c4Lo") < op("c4Hi") ; 99/100 < 2 (op("c4Lo")^2) ; 2 (op("c4Lo")^2) < 1 ; 1 < 2 (op("c4Hi")^2) ; 2 (op("c4Hi")^2) < 101/100 | [D.QB.13.2, D.BT.3.2, D.BT.1.1]
@proof 73/1000 < op("eps4Lo") ; op("eps4Lo") < op("eps4Hi") ; op("eps4Hi") < 74/1000 | [D.QB.13.2, D.BT.1.1]
@proof op("cLe")(op("ofRat")(op("c4Lo")), op("cosRatCut")(op("x4Hi"))) ; op("cLe")(op("cosRatCut")(op("x4Lo")), op("ofRat")(op("c4Hi"))) | [D.QB.13.2, D.BT.3.2, D.BT.2.2]
@proof 2 (op("cosCut")(op("piQuarter"))^2) = 1 | [D.QB.13.2, T.BT.3.2]
@decl Qubiticks.QB13.QB13_pi_quarter_cut_sandwich

@block D.QB.13.3 | Pi-Third Endpoints and the Three Koide Ceiling Arguments | Definition | Math
@type op("q157_150"), op("q21_20"), op("q2_9"), op("q1_9"), op("q2_27"), op("pi3Lo"), op("pi3Hi"), op("aLLo"), op("aLHi"), op("aDLo"), op("aDHi"), op("aULo"), op("aUHi") : bb(Q)[i]
@semantics op("q157_150") := 157/150 ; op("q21_20") := 21/20 ; op("q2_9") := 2/9 ; op("q1_9") := 1/9 ; op("q2_27") := 2/27 ; op("pi3Lo") := 157/150 ; op("pi3Hi") := 21/20 ; op("aLLo") := 371/450 ; op("aLHi") := 149/180 ; op("aDLo") := 421/450 ; op("aDHi") := 169/180 ; op("aULo") := 1313/1350 ; op("aUHi") := 527/540
@basis D.QB.13.2, D.BT.3.2, D.BT.1.1, D.QB.2.4
@math The pi/3 endpoints are pi3Lo = 157/150 and pi3Hi = 21/20. The lepton interval is [371/450, 149/180] = pi3Lo - 2/9 to pi3Hi - 2/9; the down interval is [421/450, 169/180] = pi3Lo - 1/9 to pi3Hi - 1/9; the up interval is [1313/1350, 527/540] = pi3Lo - 2/27 to pi3Hi - 2/27. The shares are 2/9, 1/9 and 2/27.
@phys These are the three actual pi/3 - delta intervals, not the larger pi/3 bounds of the previous wave. The ceiling bands (4, 5), (5, 6) and (6, 7) are tested at both endpoints of each actual interval, so the positivity of the Koide cosine argument is certified on the whole channel interval. Internally, q2_9 and q2_27 are wired to QB2.deltaL and QB2.deltaQ, and q1_9 to (1/2) times QB2.deltaL (D.QB.2.4), so 1/9 carries the exact internal provenance of half of deltaL.
@decl Qubiticks.QB13.q157_150
@decl Qubiticks.QB13.q21_20
@decl Qubiticks.QB13.q2_9
@decl Qubiticks.QB13.q1_9
@decl Qubiticks.QB13.q2_27
@decl Qubiticks.QB13.pi3Lo
@decl Qubiticks.QB13.pi3Hi
@decl Qubiticks.QB13.aLLo
@decl Qubiticks.QB13.aLHi
@decl Qubiticks.QB13.aDLo
@decl Qubiticks.QB13.aDHi
@decl Qubiticks.QB13.aULo
@decl Qubiticks.QB13.aUHi

@block T.QB.13.3 | Actual Pi-Third Koide Positivity Ceilings | Theorem | Math
@stmt (314/100 < pi and pi < 315/100) ; op("aLLo") = op("pi3Lo") - 2/9 ; op("aLHi") = op("pi3Hi") - 2/9 ; op("aDLo") = op("pi3Lo") - 1/9 ; op("aDHi") = op("pi3Hi") - 1/9 ; op("aULo") = op("pi3Lo") - 2/27 ; op("aUHi") = op("pi3Hi") - 2/27 ; 0 < op("cosSum")(3, op("aLHi")) ; 4 (op("cosSum")(4, op("aLLo"))^2) < 2 ; 2 < 5 (op("cosSum")(3, op("aLHi"))^2) ; 0 < op("cosSum")(3, op("aDHi")) ; 5 (op("cosSum")(4, op("aDLo"))^2) < 2 ; 2 < 6 (op("cosSum")(3, op("aDHi"))^2) ; 0 < op("cosSum")(3, op("aUHi")) ; 6 (op("cosSum")(4, op("aULo"))^2) < 2 ; 2 < 7 (op("cosSum")(3, op("aUHi"))^2) ; op("cosSum")(3, op("aLHi")) <= op("cos")(op("aLHi")) ; op("cos")(op("aLLo")) <= op("cosSum")(4, op("aLLo")) ; op("cosSum")(3, op("aDHi")) <= op("cos")(op("aDHi")) ; op("cos")(op("aDLo")) <= op("cosSum")(4, op("aDLo")) ; op("cosSum")(3, op("aUHi")) <= op("cos")(op("aUHi")) ; op("cos")(op("aULo")) <= op("cosSum")(4, op("aULo"))
@basis T.BT.3.2, D.QB.13.3, D.QB.13.2, D.BT.3.2, D.BT.1.1, D.QB.2.4
@math Over the actual pi/3 - delta intervals, the endpoint arithmetic is aLLo = pi3Lo - 2/9, aLHi = pi3Hi - 2/9, aDLo = pi3Lo - 1/9, aDHi = pi3Hi - 1/9, aULo = pi3Lo - 2/27 and aUHi = pi3Hi - 2/27. The strict cleared ceiling bands are 0 < cosSum 3 aLHi, 4 (cosSum 4 aLLo)^2 < 2 < 5 (cosSum 3 aLHi)^2 for the lepton; 0 < cosSum 3 aDHi, 5 (cosSum 4 aDLo)^2 < 2 < 6 (cosSum 3 aDHi)^2 for the down; and 0 < cosSum 3 aUHi, 6 (cosSum 4 aULo)^2 < 2 < 7 (cosSum 3 aUHi)^2 for the up channel. All six endpoint letters lift to the cuts: cosSum(3, aHi) <= cos(aHi) and cos(aLo) <= cosSum(4, aLo).
@phys The three channels are the lepton (4, 5), down (5, 6) and up (6, 7) Koide ceiling bands. Because the bands are tested at both endpoints of the actual pi/3 - delta interval, not merely at a larger enclosing interval, the cosine positivity argument is proved on the whole channel range. The cut-level lifts are the direct transport of the rational truncation endpoints to the Dedekind-cut cosine at the same arguments.
@proof op("cLt")(op("ofRat")(314/100), pi) and op("cLt")(pi, op("ofRat")(315/100)) | [T.BT.3.2, D.BT.3.2]
@proof op("aLLo") = op("pi3Lo") - 2/9 ; op("aLHi") = op("pi3Hi") - 2/9 ; op("aDLo") = op("pi3Lo") - 1/9 ; op("aDHi") = op("pi3Hi") - 1/9 ; op("aULo") = op("pi3Lo") - 2/27 ; op("aUHi") = op("pi3Hi") - 2/27 | [D.QB.13.3, D.BT.1.1]
@proof 0 < op("cosSum")(3, op("aLHi")) ; 4 (op("cosSum")(4, op("aLLo"))^2) < 2 ; 2 < 5 (op("cosSum")(3, op("aLHi"))^2) ; 0 < op("cosSum")(3, op("aDHi")) ; 5 (op("cosSum")(4, op("aDLo"))^2) < 2 ; 2 < 6 (op("cosSum")(3, op("aDHi"))^2) ; 0 < op("cosSum")(3, op("aUHi")) ; 6 (op("cosSum")(4, op("aULo"))^2) < 2 ; 2 < 7 (op("cosSum")(3, op("aUHi"))^2) | [D.QB.13.3, D.QB.13.2, D.BT.3.2, D.BT.1.1]
@proof op("cLe")(op("ofRat")(op("cosSum")(3, op("aLHi"))), op("cosRatCut")(op("aLHi"))) ; op("cLe")(op("cosRatCut")(op("aLLo")), op("ofRat")(op("cosSum")(4, op("aLLo")))) ; op("cLe")(op("ofRat")(op("cosSum")(3, op("aDHi"))), op("cosRatCut")(op("aDHi"))) ; op("cLe")(op("cosRatCut")(op("aDLo")), op("ofRat")(op("cosSum")(4, op("aDLo")))) ; op("cLe")(op("ofRat")(op("cosSum")(3, op("aUHi"))), op("cosRatCut")(op("aUHi"))) ; op("cLe")(op("cosRatCut")(op("aULo")), op("ofRat")(op("cosSum")(4, op("aULo")))) | [D.QB.13.3, D.BT.3.2, D.BT.2.2]
@decl Qubiticks.QB13.QB13_pi_third_koide_ceilings
@proof op("cLe")(op("ofRat")(op("cosSum")(3, op("aLHi"))), op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(2/9)))) ; op("cLe")(op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(2/9))), op("ofRat")(op("cosSum")(4, op("aLLo")))) ; op("cLe")(op("ofRat")(op("cosSum")(3, op("aDHi"))), op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(1/9)))) ; op("cLe")(op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(1/9))), op("ofRat")(op("cosSum")(4, op("aDLo")))) ; op("cLe")(op("ofRat")(op("cosSum")(3, op("aUHi"))), op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(2/27)))) ; op("cLe")(op("cosCut")(op("cSub")(op("piThird"), op("ofRat")(2/27))), op("ofRat")(op("cosSum")(4, op("aULo")))) | [T.BT.3.2, D.QB.13.3, D.BT.3.2, D.BT.2.2]
@decl Qubiticks.QB13.QB13_pi_third_cut_ceilings


-/

end QB13

end Qubiticks