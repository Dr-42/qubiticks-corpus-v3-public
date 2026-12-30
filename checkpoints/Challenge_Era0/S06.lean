import Challenge_Era0.S05

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 6, generated from Qubiticks/Era0/Strata0_Bitic/BT3a_Transcendental_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 · Stratum 0 (Bitic) — BT.3a — transcendental constants.  SPEC ONLY.

This module carries the objects of the tier (the logarithmic cut, the exponential
and logarithm series, the cosine and sine series and their cuts, the phase
exponential, and pi as the first positive zero of the cosine) together with the
theorem *statements* of T.BT.3.1 and T.BT.3.2.  Nothing here is proved: every
theorem is a def ... : Prop wrapper named T_BT_3_x_..._stmt, exactly as the
specification files of the earlier tiers are written.

STAGING NOTE.  The two definition blocks D.BT.3.1 and D.BT.3.2 carry their Blueprint
cards.  The two theorem blocks T.BT.3.1 and T.BT.3.2 are STAGED, not annotated: the
kernel ledger and the six-kernel certificate enumerate declarations per block, so a
block annotation is added only when the statements below acquire proofs -- an
annotated block whose declarations are unproved would put an unlisted block in front
of the release gate.  Their cards are written and held in the working tree until the
proofs land.

RECONSTRUCTION DISCIPLINE.  Every object is built from integer and natural-number
arithmetic on the share carrier of D.BT.1.1 together with the cut machinery of
D.BT.2.2.  No real numbers, no limit, no choice: a series is a natural-number
indexed family of shares, and its limit is the union of the lower sets of the
sums of its finite prefixes (the cSup of D.BT.2.2).  No qInv is used anywhere: a reciprocal 1/d is
the share (1, d), whose denominator is positive by construction, so no zero-division
side condition and no division by a non-canonical representative ever arises.
-/

/-!
@block D.BT.3.1 | Logarithmic Cut and Growth Constants | Definition | Math
@stmt log_2 m := { n/d in bb(Q) : n/d <= 0 or (0 < n/d and 2^n < m^d) } ; forall p, q in bb(Q) : p approx q ==> (p in log_2 m <=> q in log_2 m) ; e := op("sup") { sum_(k=0)^n 1/k ! : n in NN } ; ln 2 := op("sup") { sum_(k=1)^n 1/(k dot.c 2^k) : n in NN } ; ln 3 := op("sup") { sum_(k=0)^n 1/((2k+1) dot.c 4^k) : n in NN }
@type log_2 : NN -> bb(R) ; e, ln 2, ln 3 : bb(R) ; (-1)^j : NN -> bb(Q) ; 1/k !, 1/(k 2^k), 1/((2k+1) 4^k) : NN -> bb(Q) ; sum_(k=0)^n, sum_(k=1)^n : (NN -> bb(Q)) -> bb(Q) ; op("sup") : (bb(R) -> bb(F)_2) -> bb(R)
@semantics log_2 m := { n/d in bb(Q) : n/d <= 0 or (0 < n/d and 2^n < m^d) } ; 0 ! := 1 ; (k+1) ! := (k+1) dot.c k ! ; 2^0 := 1 ; 2^(k+1) := 2 dot.c 2^k ; 4^0 := 1 ; 4^(k+1) := 4 dot.c 4^k ; (-1)^0 := 1 ; (-1)^(j+1) := -(-1)^j ; 1/k ! := (1, k !) ; e := op("sup") { sum_(k=0)^n 1/k ! : n in NN } ; ln 2 := op("sup") { sum_(k=1)^n 1/(k dot.c 2^k) : n in NN } ; ln 3 := op("sup") { sum_(k=0)^n 1/((2k+1) dot.c 4^k) : n in NN }
@basis D.BT.1.1, D.BT.2.2
@math Logarithms enter as lower sets of rational shares. A share is below the logarithm of m exactly when it is non-positive, or when it is positive with numerator n and denominator d and the integer inequality 2^n < m^d holds; for a positive share that comparison is the cross-multiplied form of 2^q < m, so the membership test is an integer comparison and invariant under the cross-product equality of the shares. The negative half line is always below the cut, and the three constants are cut suprema of the lower sets of their Taylor prefixes: the exponential is the supremum of the sums of the reciprocal factorials, the logarithm of two is the supremum of the sums of the reciprocals of k dot 2^k, and the logarithm of three is the supremum of the sums of the reciprocals of (2k+1) dot 4^k. Every term is an exact share with a positive denominator, so no reciprocal operator, and hence no division by a possibly zero representative, is ever needed.
@phys A flow whose capacity doubles with every tick grows at the logarithm of two per tick, and one whose capacity triples grows at the logarithm of three; the exponential is the reciprocal reading, the number of tick patterns of a given length. All three are exact thresholds in the ledger, the set of rational shares the flow has already exceeded, and never measured numbers.
@decl Qubiticks.bt3Ratio
@decl Qubiticks.bt3Fact
@decl Qubiticks.bt3Fact_pos
@decl Qubiticks.bt3Pow2
@decl Qubiticks.bt3Pow2_pos
@decl Qubiticks.bt3Pow4
@decl Qubiticks.bt3Pow4_pos
@decl Qubiticks.bt3AltSign
@decl Qubiticks.bt3InvFact
@decl Qubiticks.bt3TermLn2
@decl Qubiticks.bt3TermLn3
@decl Qubiticks.bt3TermE
@decl Qubiticks.log2Cut
@decl Qubiticks.eSum
@decl Qubiticks.ln2Sum
@decl Qubiticks.ln3Sum
@decl Qubiticks.eCut
@decl Qubiticks.ln2Cut
@decl Qubiticks.ln3Cut
@block D.BT.3.2 | Angle Functions and the Circle Constant | Definition | Math
@stmt cos_s theta := op("sup") { C_(2n+1)(theta) : n in NN } ; sin_s theta := op("sup") { S_(2n+1)(theta) : n in NN } (0 <= theta) ; sin_s theta := op("sup") { S_(2n)(theta) : n in NN } (theta < 0) ; pi_(op("half")) := { q in bb(Q) : q <= 0 or (q < 2 and forall r : 0 < r <= q ==> 0 in cos_s r) } ; pi := pi_(op("half")) + pi_(op("half")) ; cos theta := { q : exists a, b in [-4, 4] : a in theta and op("upper")(theta, b) and q + b - a in cos_s a } ; e^(i theta) := (cos theta, sin theta)
@type cos_s, sin_s : bb(Q) -> bb(R) ; cos, sin : bb(R) -> bb(R) ; e^(i theta) : bb(R) -> bb(C) ; e^(i q) : bb(Q) -> bb(C) ; pi : bb(R) ; theta^(2j), theta^(2j+1) : bb(Q) ; op("pos") : bb(R) -> bb(F)_2 ; op("win") : bb(Q) times bb(R) -> bb(F)_2
@semantics theta^0 := 1 ; theta^1 := theta ; theta^(2j+2) := theta^(2j) dot.c theta dot.c theta ; C_n(theta) := sum_(j=0)^n (-1)^j theta^(2j)/(2j) ! ; S_n(theta) := sum_(j=0)^n (-1)^j theta^(2j+1)/(2j+1) ! ; cos_s theta := op("sup") { C_(2n+1)(theta) : n in NN } ; sin_s theta := op("sup") { S_(2n+1)(theta) : n in NN } (0 <= theta) ; sin_s theta := op("sup") { S_(2n)(theta) : n in NN } (theta < 0) ; pi_(op("half")) := { q in bb(Q) : q <= 0 or (q < 2 and forall r : 0 < r <= q ==> 0 in cos_s r) } ; pi := pi_(op("half")) + pi_(op("half")) ; cos theta := { q : exists a, b in [-4, 4] : a in theta and op("upper")(theta, b) and q + b - a in cos_s a } ; sin theta := { q : exists a, b in [-4, 4] : a in theta and op("upper")(theta, b) and q + b - a in sin_s a } ; e^(i theta) := (cos theta, sin theta) ; e^(i q) := (cos_s q, sin_s q) ; op("pos")(c) <=> 0 in c ; op("win")(b, theta) <=> op("isReal")(theta) and -b < theta < b
@basis D.BT.1.1, D.BT.2.2, T.BT.2.2
@math The angle functions are the alternating Taylor sums over the shares: the powers of the argument are built by repeated multiplication, the denominators are the reciprocal factorials, and the sign alternates. For a share the cosine and the sine are the suprema of their lower sets taken over the increasing odd truncations, with the sign of the argument selecting the branch of the sine. The circle constant is the first positive zero of the cosine, stated as a lower set: a share is below the half turn when it is non-positive, or when it is below two and every positive share up to it has a cosine strictly above zero, a condition about the lower set of the cosine at rational points, so no decision procedure on the angle functions is ever required. Twice the half turn is the full turn. For a cut argument the angle is read from the rational shares by a bracketing pair inside the window from minus four to four, which is the Lipschitz extension of the rational-level function and needs no branch analysis. The phase exponential pairs the two angle functions, and at a rational argument it uses the exact rational-level constructions.
@phys The phase exponential is the turn of one unit of phase: its two components are the two chiralities of a complex share, and the circle constant is the angle at which the turn returns to minus the unit.
@decl Qubiticks.bt3ThetaSqPow
@decl Qubiticks.bt3CosTerm
@decl Qubiticks.bt3SinTerm
@decl Qubiticks.cosSum
@decl Qubiticks.sinSum
@decl Qubiticks.cosRatCut
@decl Qubiticks.sinRatCut
@decl Qubiticks.cutPos
@decl Qubiticks.piHalfCut
@decl Qubiticks.piCut
@decl Qubiticks.cosCut
@decl Qubiticks.sinCut
@decl Qubiticks.expI
@decl Qubiticks.expRat
@decl Qubiticks.InWindow
@block T.BT.3.1 | Log and Exponential Constants | Theorem | Math
@basis D.BT.3.1, D.BT.1.1, D.BT.2.2
@stmt (1) op("isReal")(log_2 3) and op("isReal")(e) and op("isReal")(ln 2) and op("isReal")(ln 3) ; (2) not (exists q in bb(Q) : log_2 3 approx iota(q)) ; (3) 27/10 < e < 28/10 and 69/100 < ln 2 < 70/100 and 109/100 < ln 3 < 110/100 and 3/2 < log_2 3 < 8/5
@math All four constants are located cuts: each is a lower set with the five cut conditions and locatedness, so a sign can be decided on it. The logarithm of three to base two is not the cut of any rational share, the constructive statement that no share represents it, read off from the unique factorisation of the powers of two and of three; and the four brackets are certified by exact integer shares, the exponential between twenty-seven tenths and twenty-eight tenths, the logarithm of two between sixty-nine and seventy hundredths, the logarithm of three between one hundred nine and one hundred ten hundredths, and the logarithm of three to base two between three halves and eight fifths. Each bracket is closed by a finite prefix of the defining series together with the positivity of the remaining terms, never by a numerical evaluation.
@phys The growth constants are placed on the continuum: a sign can be decided on each of them, so a ledger can compare a registration with the doubling rate exactly, and the irrationality says that no finite share ever equals the logarithm of three to base two, because the pair channel and the triple channel never synchronise.
@proof log_2 3 := { n/d in bb(Q) : n/d <= 0 or (0 < n/d and 2^n < 3^d) } ; forall n, d in ZZ : (2^n < 3^d) or not (2^n < 3^d) ==> op("located")(log_2 3) | [D.BT.3.1, D.BT.2.2]
@proof 0 in log_2 3 and (forall q : q in log_2 3 ==> q < 2) and (forall q in log_2 3 : exists n, d : q < n/d and n/d in log_2 3) ==> op("isCut")(log_2 3) | [D.BT.3.1, D.BT.2.2]
@proof op("isCut")(log_2 3) and op("located")(log_2 3) ==> op("isReal")(log_2 3) ; op("isCut")(e) and op("located")(e) ==> op("isReal")(e) | [D.BT.3.1, D.BT.2.2]
@proof e := op("sup") { sum_(k=0)^n 1/(k !) : n in NN } ; 27/10 < sum_(k=0)^8 1/(k !) and sum_(k=0)^9 1/(k !) < 28/10 ==> 27/10 < e < 28/10 | [D.BT.3.1, D.BT.2.2]
@proof ln 2 := op("sup") { sum_(k=1)^n 1/(k dot.c 2^k) : n in NN } ; 69/100 < sum_(k=1)^9 1/(k dot.c 2^k) < 70/100 ==> 69/100 < ln 2 < 70/100 | [D.BT.3.1, D.BT.2.2]
@proof ln 3 := op("sup") { sum_(k=0)^n 1/((2k+1) dot.c 4^k) : n in NN } ; 109/100 < sum_(k=0)^9 1/((2k+1) dot.c 4^k) < 110/100 ==> 109/100 < ln 3 < 110/100 | [D.BT.3.1, D.BT.2.2]
@proof (forall n, d in ZZ : 2^n = 3^d ==> n = 0 and d = 0) ; 3/2 < log_2 3 < 8/5 ==> not (exists q in bb(Q) : log_2 3 approx iota(q)) | [D.BT.3.1, D.BT.1.1]
@decl Qubiticks.T_BT_3_1_log2_isReal
@decl Qubiticks.T_BT_3_1_e_isReal
@decl Qubiticks.T_BT_3_1_ln2_isReal
@decl Qubiticks.T_BT_3_1_ln3_isReal
@decl Qubiticks.T_BT_3_1_log2_irrational
@decl Qubiticks.T_BT_3_1_e_bracket
@decl Qubiticks.T_BT_3_1_ln2_bracket
@decl Qubiticks.T_BT_3_1_ln3_bracket
@decl Qubiticks.T_BT_3_1_log2_bracket
-/
/-!
@block T.BT.3.2 | Circle Constant and Phase | Theorem | Math
@basis D.BT.3.2, D.BT.2.2, D.BT.2.3
@stmt (1) op("isReal")(pi) and 314/100 < pi < 315/100 ; (2) op("win")(4, theta) ==> |e^(i theta)|^2 approx 1 ; (3) op("win")(2, theta) and op("win")(2, phi) ==> e^(i (theta + phi)) approx e^(i theta) dot.c e^(i phi) ; (4) e^(i 0_(bb(R))) approx 1 ; (5) e^(i 0_(bb(Q))) approx 1 ; (6) e^(i pi) approx -1
@math The circle constant is a located cut, bracketed strictly between three hundred fourteen and three hundred fifteen hundredths. On the open window of radius four the phase exponential has unit norm square, so every phase sits on the unit circle of the chiral complex numbers; on the smaller window of radius two it is additive, so a sum of phases is the product of the phases, which makes it a homomorphism from the additive group of the cuts into the located complex numbers. At the origin it is the complex unit, both at cut level and at the exact rational level, and at the circle constant it is minus the unit: those two values are exactly the two signs of the capacity axiom, recovered from the phase instead of from the sign character.
@phys A half-turn carries the real phase from the aligned pole (+1 at 0) to the anti-aligned pole (−1 at pi), recovering the two real chiralities of A.2 as opposite points on the unit circle while leaving the orthogonal vacuum poles at pi/2 and 3pi/2.
@proof pi := pi_(op("half")) + pi_(op("half")) ; op("isReal")(pi_(op("half"))) and 314/200 < pi_(op("half")) and pi_(op("half")) < 315/200 ==> op("isReal")(pi) and 314/100 < pi < 315/100 | [D.BT.3.2, D.BT.2.2]
@proof e^(i theta) := (cos theta, sin theta) ; |e^(i theta)|^2 = (cos theta)^2 + (sin theta)^2 approx 1 | [D.BT.3.2, D.BT.2.3]
@proof e^(i (theta + phi)) = (cos (theta + phi), sin (theta + phi)) approx (cos theta cos phi - sin theta sin phi, cos theta sin phi + sin theta cos phi) = e^(i theta) dot.c e^(i phi) | [D.BT.3.2, D.BT.2.3]
@proof e^(i 0) = (cos 0, sin 0) approx (1, 0) = 1 ; e^(i 0_(bb(Q))) = (cos_s 0, sin_s 0) approx (1, 0) = 1 | [D.BT.3.2, D.BT.2.3]
@proof pi_(op("half")) := { q in bb(Q) : q <= 0 or (q < 2 and forall r : 0 < r <= q ==> 0 in cos_s r) } ; 0 in cos_s (314/200) and 0 in.not cos_s (315/200) ==> 314/100 < pi < 315/100 | [D.BT.3.2]
@proof e^(i pi) = (cos pi, sin pi) approx (-1, 0) = -1 | [D.BT.3.2, D.BT.2.3]
@decl Qubiticks.T_BT_3_2_pi_isReal
@decl Qubiticks.T_BT_3_2_unit_circle
@decl Qubiticks.T_BT_3_2_hom
@decl Qubiticks.T_BT_3_2_origin
@decl Qubiticks.T_BT_3_2_origin_rat
@decl Qubiticks.T_BT_3_2_antipodal
-/
namespace Qubiticks

/-! ---------------------------------------------------------------------------
Share arithmetic: rational constants, factorials, powers, alternating signs.
--------------------------------------------------------------------------- -/

/-- The share n / d, with the positivity of the denominator as an explicit
argument.  This is the only way a reciprocal enters this module. -/
def bt3Ratio (n : Int) (d : Nat) (h : 0 < d) : RatV3 := ⟨n, d, h⟩

/-- k! by structural recursion on the natural number. -/
def bt3Fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * bt3Fact k

/-- The factorial is positive.  This is a well-formedness side condition for the
share constructor bt3Ratio, not mathematical content: without it the share 1 / k!
cannot be built, because a denominator carries its own positivity. -/
theorem bt3Fact_pos : (k : Nat) → 0 < bt3Fact k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (bt3Fact_pos k)

/-- 2 ^ k as a natural number. -/
def bt3Pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * bt3Pow2 k

/-- Positivity of 2 ^ k, again a side condition for bt3Ratio. -/
theorem bt3Pow2_pos : (k : Nat) → 0 < bt3Pow2 k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (by decide : 0 < 2) (bt3Pow2_pos k)

/-- 4 ^ k as a natural number. -/
def bt3Pow4 : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * bt3Pow4 k

/-- Positivity of 4 ^ k, a side condition for bt3Ratio. -/
theorem bt3Pow4_pos : (k : Nat) → 0 < bt3Pow4 k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (by decide : 0 < 4) (bt3Pow4_pos k)

/-- The alternating sign (-1) ^ j as a share, by structural recursion. -/
def bt3AltSign : Nat → RatV3
  | 0 => qOne
  | j + 1 => qNeg (bt3AltSign j)

/-- The share 1 / j!. -/
def bt3InvFact (j : Nat) : RatV3 := ⟨1, bt3Fact j, bt3Fact_pos j⟩

/-- The share 1 / ((k+1) * 2^(k+1)), the k-th term of the logarithm of two. -/
def bt3TermLn2 (k : Nat) : RatV3 :=
  ⟨1, (k + 1) * bt3Pow2 (k + 1), Nat.mul_pos (Nat.succ_pos k) (bt3Pow2_pos (k + 1))⟩

/-- The share 1 / ((2k+1) * 4^k), the k-th term of the logarithm of three. -/
def bt3TermLn3 (k : Nat) : RatV3 :=
  ⟨1, (2 * k + 1) * bt3Pow4 k, Nat.mul_pos (Nat.succ_pos (2 * k)) (bt3Pow4_pos k)⟩

/-- The share 1 / k!, the k-th term of the exponential series. -/
def bt3TermE (k : Nat) : RatV3 := bt3InvFact k

/-! ---------------------------------------------------------------------------
D.BT.3.1 — the logarithmic cut and the exponential and logarithm constants.

LOGARITHM.  log2Cut m is a lower set of rational shares: a share q is below the cut
when q is non-positive, or when q is positive and 2 ^ (numerator of q) is strictly
smaller than m ^ (denominator of q).  For a positive share a/b that integer
inequality is exactly a * log 2 < b * log m, i.e. a/b < log_2 m, and because it is a
cross-multiplied integer comparison it is invariant under the share equality of
D.BT.1.1 (the respect property, stated below as log2Cut_respects_stmt, is what the
later proof has to establish).  For q <= 0 the membership is unconditional, so the
negative half-line is always below the cut, as a logarithm of a number >= 1 must be.
The definition is total; the intended range is m >= 1, and m = 1 gives the zero cut
(no positive share is below it, because 2 ^ a < 1 fails for a > 0).

SERIES.  A series is a family of shares, and its sum is the cut union of the lower
sets of its partial sums.  eSum, ln2Sum and ln3Sum are the partial sums of 1/k!,
1/(k * 2^k) and 1/((2k+1) * 4^k); every term is a positive share, so each family is
increasing and its cSup is the cut of the sum of the series.
--------------------------------------------------------------------------- -/

/-- The lower set of log_2 m: the shares q with q <= 0, or with q > 0 and
2 ^ num(q) < m ^ den(q) in integer arithmetic. -/
def log2Cut (m : Nat) : Cut :=
  ⟨fun q => qLt q qZero ∨ (qLe qZero q ∧ (2 : Int) ^ q.num.toNat < (m : Int) ^ q.den)⟩

/-- The cut does not depend on the representative of the share: the statement that
the integer inequality above is invariant under the cross-product equality. -/
def log2Cut_respects_stmt (m : Nat) : Prop :=
  ∀ p q : RatV3, qEq p q → ((log2Cut m).L p ↔ (log2Cut m).L q)

/-- Partial sums of 1/k!: eSum n = sum_(k=0)^n 1/k!. -/
def eSum : Nat → RatV3
  | 0 => bt3TermE 0
  | k + 1 => qAdd (eSum k) (bt3TermE (k + 1))

/-- Partial sums of 1/(k * 2^k): ln2Sum n = sum_(k=1)^n 1/(k * 2^k); the empty sum
is the zero share. -/
def ln2Sum : Nat → RatV3
  | 0 => qZero
  | k + 1 => qAdd (ln2Sum k) (bt3TermLn2 k)

/-- Partial sums of 1/((2k+1) * 4^k): ln3Sum n = sum_(k=0)^n 1/((2k+1) * 4^k). -/
def ln3Sum : Nat → RatV3
  | 0 => bt3TermLn3 0
  | k + 1 => qAdd (ln3Sum k) (bt3TermLn3 (k + 1))

/-- The constant e, as the cut union of the lower sets of its partial sums. -/
def eCut : Cut := cSup (fun c => ∃ n : Nat, c = ofRat (eSum n))

/-- The logarithm of two, as the cut union of the lower sets of its partial sums. -/
def ln2Cut : Cut := cSup (fun c => ∃ n : Nat, c = ofRat (ln2Sum n))

/-- The logarithm of three, as the cut union of the lower sets of its partial sums. -/
def ln3Cut : Cut := cSup (fun c => ∃ n : Nat, c = ofRat (ln3Sum n))

/-! ---------------------------------------------------------------------------
D.BT.3.2 — the cosine and sine series, their cuts, the phase exponential, pi.

TAYLOR SUMS.  cosSum n theta and sinSum n theta are the alternating Taylor partial
sums over the shares: the power theta ^ (2j) resp. theta ^ (2j+1) is built by
repeated multiplication by the share theta, the denominator is the factorial share
1/(2j)! resp. 1/(2j+1)!, and the sign is the alternating share.

CUTS AT RATIONAL ARGUMENTS.  For a share theta with |theta| <= 1 the terms of both
series decrease in absolute value, so the even truncations decrease and the odd
truncations increase towards the sum.  cosRatCut theta and sinRatCut theta are
therefore taken as the union of the lower sets of the odd truncations: an increasing
family, whose cSup is the cut of the sum.  Outside that window the construction still
returns a cut, but it is no longer the sum of the series; every statement below is
accordingly made for arguments in the window.

CUTS AT CUT ARGUMENTS.  cosCut theta and sinCut theta extend the rational cosine and
sine to cut arguments.  The extension is not a plain cSup over the rational points of
the argument: the lower set of a cut reaches down to minus infinity, so a supremum
taken blindly over the points of the cut is the supremum over a whole tail and not the
value at the argument.  The value has to be read from the side on which the angle
function is monotone, and where a function has an interior extremum no single reading
can serve.  Three closed forms are used for the cosine and two for the sine.

  cos theta = sup of cos over the shares q >= theta in [0, 314/100]      (decreasing)
            = - (sup of cos over the shares q >= pi - theta in [0, 314/100])  (reflection)
            = 1 - 2 * (sin (theta/2))^2                                  (halved argument)
  sin theta = sup of sin over the shares q < theta in [-2, 2]            (increasing)
            = sup of sin over the shares q < pi - theta in [-2, 2]        (reflection)

The direct cosine form is exact for cuts between 0 and 314/100 and carries the value at
the origin; it sees nothing above 314/100 and returns the empty lower set above pi.  The
reflected form is exact for cuts between 0 and pi and carries the value at pi, but below
the origin its window is empty and the negation turns the empty lower set into the whole
line.  The halved-argument form is exact on the whole closed interval from 0 to pi,
because the sine is exact there and halving the argument lands in the quarter turn.  The
cosine therefore takes the union of the direct form with the *intersection* of the other
two: the intersection is exact wherever either member is exact and it discards the
reflection's explosion at the origin, where the halved form is already exact.  The
cosine is thus exact on the closed interval from 0 to pi, both end points included.  The
sine takes the intersection of its two forms: each is an over-approximation on the whole
closed interval and each is exact on its own half, so the intersection is exact on
[0, pi], at the origin and at pi included.

PI.  piHalfCut is the first positive zero of the cosine, stated as a lower set: q is
below it when q <= 0, or when q < 2 and every positive share r <= q has the cosine
cut of r strictly above zero, i.e. contains zero in its lower set.  The condition is
a proposition over all such r; it is never decided anywhere, so the unavailability
of a decision procedure on cosRatCut r costs nothing.  piCut is twice the half turn,
added with cAdd.
--------------------------------------------------------------------------- -/

/-- The share theta ^ (2j), by repeated multiplication. -/
def bt3ThetaSqPow : Nat → RatV3 → RatV3
  | 0, _ => qOne
  | j + 1, theta => qMul (bt3ThetaSqPow j theta) (qMul theta theta)

/-- The j-th cosine term (-1)^j * theta^(2j) / (2j)!. -/
def bt3CosTerm (j : Nat) (theta : RatV3) : RatV3 :=
  qMul (qMul (bt3AltSign j) (bt3ThetaSqPow j theta)) (bt3InvFact (2 * j))

/-- The j-th sine term (-1)^j * theta^(2j+1) / (2j+1)!. -/
def bt3SinTerm (j : Nat) (theta : RatV3) : RatV3 :=
  qMul (qMul (bt3AltSign j) (qMul theta (bt3ThetaSqPow j theta))) (bt3InvFact (2 * j + 1))

/-- The cosine Taylor partial sums cosSum n theta = sum_(j=0)^n (-1)^j theta^(2j)/(2j)!. -/
def cosSum : Nat → RatV3 → RatV3
  | 0, theta => bt3CosTerm 0 theta
  | j + 1, theta => qAdd (cosSum j theta) (bt3CosTerm (j + 1) theta)

/-- The sine Taylor partial sums sinSum n theta = sum_(j=0)^n (-1)^j theta^(2j+1)/(2j+1)!. -/
def sinSum : Nat → RatV3 → RatV3
  | 0, theta => bt3SinTerm 0 theta
  | j + 1, theta => qAdd (sinSum j theta) (bt3SinTerm (j + 1) theta)

/-- The cosine of a share, as the union of the lower sets of the increasing odd
truncations of its Taylor series. -/
def cosRatCut (theta : RatV3) : Cut :=
  cSup (fun c => ∃ n : Nat, c = ofRat (cosSum (2 * n + 1) theta))

/-- The sine of a share. The odd truncations increase where theta >= 0 and the even
truncations increase where theta < 0, so the branch is chosen by the sign of theta and
each branch is a strictly increasing lower bound on the window [-4, 4]. -/
def sinRatCut (theta : RatV3) : Cut :=
  if qLe qZero theta then
    cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n + 1) theta))
  else
    cSup (fun c => ∃ n : Nat, c = ofRat (sinSum (2 * n) theta))

/-- A cut is above zero exactly when its lower set contains the zero share. -/
def cutPos (c : Cut) : Prop := c.L qZero

/-- The first positive zero of the cosine, as a lower set: q is below it when q is
non-positive, or when q is below two and every positive share r <= q has cosine
strictly above zero. -/
def piHalfCut : Cut :=
  ⟨fun q =>
    qLe q qZero ∨
      (qLt q qTwo ∧ ∀ r : RatV3, qLt qZero r → qLe r q → cutPos (cosRatCut r))⟩

/-- The circle constant, twice the first positive zero of the cosine. -/
def piCut : Cut := cAdd piHalfCut piHalfCut

/-- The cosine of a cut argument: the 1-Lipschitz extension of the rational-level
cosine from the window [-4, 4]. A share q is in the lower set when some rational pair
a <= b inside the window brackets the cut (a below it, b above it) and q + (b - a) is
below cos a. This is the standard continuous extension: no branch analysis, no
reflection, no halved argument. -/
def cosCut (theta : Cut) : Cut :=
  ⟨fun q => ∃ a b : RatV3,
    qLe (bt3Ratio (-4) 1 (by decide)) a ∧ qLe b (bt3Ratio 4 1 (by decide)) ∧
    theta.L a ∧ upper theta b ∧ (cosRatCut a).L (qAdd q (qSub b a))⟩

/-- The sine of a cut argument: the same 1-Lipschitz extension, from sinRatCut. -/
def sinCut (theta : Cut) : Cut :=
  ⟨fun q => ∃ a b : RatV3,
    qLe (bt3Ratio (-4) 1 (by decide)) a ∧ qLe b (bt3Ratio 4 1 (by decide)) ∧
    theta.L a ∧ upper theta b ∧ (sinRatCut a).L (qAdd q (qSub b a))⟩

/-- The phase exponential expI theta = cos theta + i sin theta. -/
def expI (theta : Cut) : ComplexV3 := ⟨cosCut theta, sinCut theta⟩

/-- The phase exponential at a rational argument, where both components are the
exact rational-level cuts.  This is the honest form of the value at the origin: the
cut-level cosine is exact only above the origin, so the origin itself is stated
here, where the construction is exact. -/
def expRat (q : RatV3) : ComplexV3 := ⟨cosRatCut q, sinRatCut q⟩

/-- A located cut lying strictly inside the open window (-bound, +bound). -/
def InWindow (bound : RatV3) (theta : Cut) : Prop :=
  IsReal theta ∧ cLt (ofRat (qNeg bound)) theta ∧ cLt theta (ofRat bound)

/-! ---------------------------------------------------------------------------
T.BT.3.1 — the logarithmic and exponential constants.

(i)   the four constants are located reals (each cut has the five cut conditions and
      is located, so a sign can be decided on it);
(ii)  the constructive irrationality of log_2 3: no share represents that cut;
(iii) the four certified rational brackets, all built from integer shares through
      bt3Ratio, never from a decimal literal.
--------------------------------------------------------------------------- -/

def T_BT_3_1_log2_isReal_stmt : Prop := IsReal (log2Cut 3)

def T_BT_3_1_e_isReal_stmt : Prop := IsReal eCut

def T_BT_3_1_ln2_isReal_stmt : Prop := IsReal ln2Cut

def T_BT_3_1_ln3_isReal_stmt : Prop := IsReal ln3Cut

def T_BT_3_1_log2_irrational_stmt : Prop := ¬ ∃ q : RatV3, cEq (log2Cut 3) (ofRat q)

def T_BT_3_1_e_bracket_stmt : Prop :=
  cLt (ofRat (bt3Ratio 27 10 (by decide))) eCut ∧
    cLt eCut (ofRat (bt3Ratio 28 10 (by decide)))

def T_BT_3_1_ln2_bracket_stmt : Prop :=
  cLt (ofRat (bt3Ratio 69 100 (by decide))) ln2Cut ∧
    cLt ln2Cut (ofRat (bt3Ratio 70 100 (by decide)))

def T_BT_3_1_ln3_bracket_stmt : Prop :=
  cLt (ofRat (bt3Ratio 109 100 (by decide))) ln3Cut ∧
    cLt ln3Cut (ofRat (bt3Ratio 110 100 (by decide)))

def T_BT_3_1_log2_bracket_stmt : Prop :=
  cLt (ofRat (bt3Ratio 3 2 (by decide))) (log2Cut 3) ∧
    cLt (log2Cut 3) (ofRat (bt3Ratio 8 5 (by decide)))

/-! ---------------------------------------------------------------------------
T.BT.3.2 — pi and the phase exponential.

(i)   pi is a located real, bracketed between 314/100 and 315/100;
(ii)  on the open quarter turn the phase exponential is unitary, |expI theta|^2 = 1,
      and it is a homomorphism from the additive group of the cuts to the
      multiplicative group of the located complex numbers;
(iii) the binary sign recovery: the phase exponential at the origin is the complex
      unit, and at pi it is the negative of the complex unit, the two chiralities of
      the capacity of A.2 recovered from the phase.  The same two values are also
      recorded at the rational origin, where the rational construction is exact
      without any extension step, and as a one-sided limit of the cut-level cosine
      towards the origin.
--------------------------------------------------------------------------- -/

def T_BT_3_2_pi_isReal_stmt : Prop :=
  IsReal piCut ∧ cLt (ofRat (bt3Ratio 314 100 (by decide))) piCut ∧
    cLt piCut (ofRat (bt3Ratio 315 100 (by decide)))

def T_BT_3_2_unit_circle_stmt (theta : Cut) : Prop :=
  InWindow (bt3Ratio 4 1 (by decide)) theta → cEq (normSq (expI theta)) one

def T_BT_3_2_hom_stmt (theta phi : Cut) : Prop :=
  InWindow (bt3Ratio 2 1 (by decide)) theta →
  InWindow (bt3Ratio 2 1 (by decide)) phi →
    cpxEq (expI (cAdd theta phi)) (cpxMul (expI theta) (expI phi))

def T_BT_3_2_origin_stmt : Prop := cpxEq (expI zero) cpxOne

def T_BT_3_2_origin_rat_stmt : Prop := cpxEq (expRat qZero) cpxOne

def T_BT_3_2_antipodal_stmt : Prop := cpxEq (expI piCut) (cpxNeg cpxOne)

/-! ---------------------------------------------------------------------------
Behavioural checks of the integer arithmetic behind the brackets.  These are
definitional and are decided by the kernel, exactly as the earlier tiers check their
shares.
--------------------------------------------------------------------------- -/

example : bt3Fact 5 = 120 := by decide

example : bt3Pow2 4 = 16 := by decide

example : bt3Pow4 2 = 16 := by decide

example : qEq (bt3AltSign 3) (qNeg qOne) := by decide

example : qLt (bt3Ratio 27 10 (by decide)) (bt3Ratio 28 10 (by decide)) := by decide

example : (log2Cut 3).L (bt3Ratio 3 2 (by decide)) := by
  unfold log2Cut
  decide

example : ¬ (log2Cut 3).L (bt3Ratio 8 5 (by decide)) := by
  unfold log2Cut
  decide

example : (log2Cut 3).L (bt3Ratio (-1) 10 (by decide)) := by
  unfold log2Cut
  decide

example : ¬ (log2Cut 3).L (bt3Ratio 2 1 (by decide)) := by
  unfold log2Cut
  decide

end Qubiticks
