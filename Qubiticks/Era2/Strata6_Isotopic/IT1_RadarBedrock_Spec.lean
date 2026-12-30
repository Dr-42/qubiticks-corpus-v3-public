import Qubiticks.Era1.Strata3_Leptonic.LP0_Radar_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Core.RingKit

/-!
Era 2 • Strata 6 (Isotopic) — IT.1 — Radar Bedrock — SPEC DRAFT.

New extensions over the committed LP.0 radar tier and BO.0 gauge tier:

* an exact general cyclic DFT framework over a setoid ring with a chosen
  cyclotomic root of unity and a cancellation condition for its nontrivial
  powers; the DFT identities are proved from the ring laws and the root
  relations, never assumed;
* exact two-point and three-point cyclic transforms, the latter over the
  Eisenstein ring Q[z]/(z^2+z+1) built as pairs of rational shares;
* receiver relativity: the 3^4 = 81 ternary read maps on a four-slot boundary
  signature, and the indistinguishability of equal signatures under every
  ternary read;
* kinematic pings: position from one ping, velocity from two pings with the
  centred symmetric difference, and acceleration from three pings with the
  symmetric second difference;
* an interior-regrouping star identity with a tuned trivalent centre, which
  extends the BO.0 chain telescope to a boundary triple.

The already committed LP.0 causal order, radar window economy, four-point
transform, region masks and the BO.0 flux telescope are referenced, not
re-proved.  No measured numeral, no float, no choice principle and no
special kernel construct enters.
-/

namespace Qubiticks

namespace IT1

open Qubiticks.RingKit

/-! ## Finite sums over natural indices -/

/-- The sum of the first n values of a sequence in a setoid ring. -/
def sumN {α : Type} (R : SetoidRing α) (f : Nat → α) : Nat → α
  | 0 => R.zero
  | n + 1 => R.add (sumN R f n) (f n)

/-! ## D.IT.1.1 — a general exact cyclic DFT model -/

/-- An abstract exact cyclotomic model: a commutative ring with a root zeta of
order dividing n, a cancellation condition for the differences 1 - zeta^d for
0 < d < n, and a conjugation sending zeta to its inverse power. -/
structure CycloModel (α : Type) where
  ring : SetoidRing α
  n : Nat
  nPos : 0 < n
  zeta : α
  zetaPowN : ring.eq (SetoidRing.powNat ring zeta n) ring.one
  cancelZeta : ∀ d : Nat, 0 < d → d < n →
    ∀ x : α,
      ring.eq (ring.mul (ring.sub ring.one (SetoidRing.powNat ring zeta d)) x)
        ring.zero →
      ring.eq x ring.zero
  conj : α → α
  conjCongr : ∀ {a b : α}, ring.eq a b → ring.eq (conj a) (conj b)
  conjAdd : ∀ a b : α, ring.eq (conj (ring.add a b)) (ring.add (conj a) (conj b))
  conjMul : ∀ a b : α, ring.eq (conj (ring.mul a b)) (ring.mul (conj a) (conj b))
  conjZeta : ring.eq (conj zeta) (SetoidRing.powNat ring zeta (n - 1))

/-- The inverse power of the chosen root. -/
def zetaInv {α : Type} (M : CycloModel α) : α :=
  SetoidRing.powNat M.ring M.zeta (M.n - 1)

/-- The forward cyclotomic power. -/
def ePos {α : Type} (M : CycloModel α) (k : Nat) : α :=
  SetoidRing.powNat M.ring M.zeta k

/-- The inverse cyclotomic power. -/
def eNeg {α : Type} (M : CycloModel α) (k : Nat) : α :=
  SetoidRing.powNat M.ring (zetaInv M) k

/-- A signal on the cyclic window is periodic with the model period. -/
def IsPeriodic {α : Type} (M : CycloModel α) (f : Nat → α) : Prop :=
  ∀ t : Nat, M.ring.eq (f (t + M.n)) (f t)

/-- The forward discrete Fourier transform at frequency j. -/
def dft {α : Type} (M : CycloModel α) (f : Nat → α) (j : Nat) : α :=
  sumN M.ring (fun t => M.ring.mul (f t) (ePos M (j * t))) M.n

/-- The inverse discrete Fourier transform at time s, unnormalised. -/
def invDft {α : Type} (M : CycloModel α) (h : Nat → α) (s : Nat) : α :=
  sumN M.ring (fun j => M.ring.mul (h j) (eNeg M (j * s))) M.n

/-- A time shift by m samples. -/
def shiftSignal {α : Type} (m : Nat) (f : Nat → α) : Nat → α :=
  fun t => f (t + m)

/-- The conjugated energy over one cyclic window. -/
def cycloEnergy {α : Type} (M : CycloModel α) (f : Nat → α) : α :=
  sumN M.ring (fun t => M.ring.mul (f t) (M.conj (f t))) M.n

/-! ## Statements for the general cyclic DFT -/

/-- Orthogonality of the exact cyclic characters: the diagonal sum is n and
an off-diagonal sum vanishes. -/
def T_IT1_cyclo_orthogonality_stmt : Prop :=
  ∀ {α : Type} (M : CycloModel α) (s t : Nat),
    s < M.n → t < M.n →
      M.ring.eq
        (sumN M.ring
          (fun j => M.ring.mul (ePos M (j * t)) (eNeg M (j * s)))
          M.n)
        (if s = t then M.ring.ofInt (Int.ofNat M.n) else M.ring.zero)

/-- Exact inversion of the cyclic transform on every periodic signal. -/
def T_IT1_cyclo_inversion_stmt : Prop :=
  ∀ {α : Type} (M : CycloModel α) (f : Nat → α),
    IsPeriodic M f →
      ∀ s : Nat, s < M.n →
        M.ring.eq
          (M.ring.mul (M.ring.ofInt (Int.ofNat M.n)) (f s))
          (invDft M (dft M f) s)

/-- Shift-to-phase transport: shifting a periodic signal by m multiplies the
frequency-j transform by zeta^{-j m}. -/
def T_IT1_cyclo_shift_stmt : Prop :=
  ∀ {α : Type} (M : CycloModel α) (f : Nat → α),
    IsPeriodic M f →
      ∀ m j : Nat,
        M.ring.eq (dft M (shiftSignal m f) j)
          (M.ring.mul (eNeg M (j * m)) (dft M f j))

/-- Rational Parseval: the transform energy is n times the signal energy. -/
def T_IT1_cyclo_parseval_stmt : Prop :=
  ∀ {α : Type} (M : CycloModel α) (f : Nat → α),
    IsPeriodic M f →
      M.ring.eq (cycloEnergy M (dft M f))
        (M.ring.mul (M.ring.ofInt (Int.ofNat M.n)) (cycloEnergy M f))

/-! ## D.IT.1.2 — exact two-point and three-point transforms -/

/-- A pair of rational Fourier coefficients. -/
structure Dft2Data where
  w0 : RatV3
  w1 : RatV3

/-- Equality of two rational Fourier coefficient pairs. -/
def dft2Eq (x y : Dft2Data) : Prop := qEq x.w0 y.w0 ∧ qEq x.w1 y.w1

/-- The exact unnormalised two-point cyclic transform with zeta = -1. -/
def dft2 (a b : RatV3) : Dft2Data :=
  ⟨qAdd a b, qSub a b⟩

/-- The exact normalised two-point inverse transform. -/
def idft2 (w : Dft2Data) : Dft2Data :=
  ⟨qMul qHalf (qAdd w.w0 w.w1), qMul qHalf (qSub w.w0 w.w1)⟩

/-- The exact two-point transform: inverse recovers the signal and Parseval
holds with the factor two. -/
def T_IT1_dft2_exact_stmt : Prop :=
  ∀ a b : RatV3,
    dft2Eq (idft2 (dft2 a b)) ⟨a, b⟩ ∧
    qEq
      (qAdd (qMul (dft2 a b).w0 (dft2 a b).w0)
        (qMul (dft2 a b).w1 (dft2 a b).w1))
      (qMul qTwo (qAdd (qMul a a) (qMul b b)))

/-- The Eisenstein ring Q[z]/(z^2+z+1) over pairs of rational shares. -/
abbrev EisensteinRat := RatV3 × RatV3

/-- Exact equality in the Eisenstein ring, componentwise on rational shares. -/
def eisEq (x y : EisensteinRat) : Prop := qEq x.1 y.1 ∧ qEq x.2 y.2

/-- Zero of the Eisenstein ring. -/
def eisZero : EisensteinRat := ⟨qZero, qZero⟩

/-- One of the Eisenstein ring. -/
def eisOne : EisensteinRat := ⟨qOne, qZero⟩

/-- Addition in the Eisenstein ring. -/
def eisAdd (x y : EisensteinRat) : EisensteinRat :=
  ⟨qAdd x.1 y.1, qAdd x.2 y.2⟩

/-- Negation in the Eisenstein ring. -/
def eisNeg (x : EisensteinRat) : EisensteinRat :=
  ⟨qNeg x.1, qNeg x.2⟩

/-- Subtraction in the Eisenstein ring. -/
def eisSub (x y : EisensteinRat) : EisensteinRat :=
  ⟨qSub x.1 y.1, qSub x.2 y.2⟩

/-- Multiplication in the Eisenstein ring using z^2 = -1 - z. -/
def eisMul (x y : EisensteinRat) : EisensteinRat :=
  ⟨qSub (qMul x.1 y.1) (qMul x.2 y.2),
    qSub (qAdd (qMul x.1 y.2) (qMul x.2 y.1)) (qMul x.2 y.2)⟩

/-- The rational share three. -/
def qThree : RatV3 := ⟨3, 1, by decide⟩

/-- The rational share one third. -/
def qThird : RatV3 := ⟨1, 3, by decide⟩

/-- Scalar multiplication of an Eisenstein share by a rational share. -/
def eisScale (q : RatV3) (x : EisensteinRat) : EisensteinRat :=
  ⟨qMul q x.1, qMul q x.2⟩

/-- The primitive third root zeta = z. -/
def eisZeta : EisensteinRat := ⟨qZero, qOne⟩

/-- The square of the primitive third root. -/
def eisZeta2 : EisensteinRat := eisMul eisZeta eisZeta

/-- Conjugation a + b z maps to a + b z^2 = (a - b) - b z. -/
def eisConj (x : EisensteinRat) : EisensteinRat :=
  ⟨qSub x.1 x.2, qNeg x.2⟩

/-- A triple of Eisenstein Fourier coefficients. -/
structure EisTriple where
  w0 : EisensteinRat
  w1 : EisensteinRat
  w2 : EisensteinRat

/-- Exact equality of two Eisenstein triples. -/
def eisTripleEq (x y : EisTriple) : Prop :=
  eisEq x.w0 y.w0 ∧ eisEq x.w1 y.w1 ∧ eisEq x.w2 y.w2

/-- The exact unnormalised three-point cyclic transform with zeta = z. -/
def dft3 (a b c : EisensteinRat) : EisTriple :=
  ⟨eisAdd (eisAdd a b) c,
    eisAdd (eisAdd a (eisMul b eisZeta)) (eisMul c eisZeta2),
    eisAdd (eisAdd a (eisMul b eisZeta2)) (eisMul c eisZeta)⟩

/-- The normalised three-point inverse transform (divide by three). -/
def idft3 (w : EisTriple) : EisTriple :=
  ⟨eisScale qThird (eisAdd (eisAdd w.w0 w.w1) w.w2),
    eisScale qThird
      (eisAdd (eisAdd w.w0 (eisMul w.w1 eisZeta2)) (eisMul w.w2 eisZeta)),
    eisScale qThird
      (eisAdd (eisAdd w.w0 (eisMul w.w1 eisZeta)) (eisMul w.w2 eisZeta2))⟩

/-- The conjugated energy of an Eisenstein triple. -/
def eisEnergy (w : EisTriple) : EisensteinRat :=
  eisAdd
    (eisMul w.w0 (eisConj w.w0))
    (eisAdd (eisMul w.w1 (eisConj w.w1)) (eisMul w.w2 (eisConj w.w2)))

/-- The conjugated energy of a three-sample Eisenstein signal. -/
def eisSignalEnergy (a b c : EisensteinRat) : EisensteinRat :=
  eisAdd
    (eisMul a (eisConj a))
    (eisAdd (eisMul b (eisConj b)) (eisMul c (eisConj c)))

/-- The exact three-point transform: inverse recovers the signal and Parseval
holds with the factor three. -/
def T_IT1_dft3_exact_stmt : Prop :=
  ∀ a b c : EisensteinRat,
    eisTripleEq (idft3 (dft3 a b c)) ⟨a, b, c⟩ ∧
    eisEq (eisEnergy (dft3 a b c)) (eisScale qThree (eisSignalEnergy a b c))

/-! ## D.IT.1.3 — receiver relativity: ternary read maps -/

/-- A ternary read map on a four-slot boundary signature. -/
abbrev TernaryRead := Fin 4 → Fin 3

/-- Two boundary signatures are distinguished by a ternary read when the
read outputs differ. -/
def ReadDistinguishes (r : TernaryRead) (p q : Fin 4) : Prop := r p ≠ r q

/-- Base-three encoding of a four-slot ternary read into 0 .. 80. -/
def ternaryReadEnc (r : TernaryRead) : Fin 81 :=
  ⟨(r 0).val * 27 + (r 1).val * 9 + (r 2).val * 3 + (r 3).val,
    by
      have h0 : (r 0).val < 3 := (r 0).isLt
      have h1 : (r 1).val < 3 := (r 1).isLt
      have h2 : (r 2).val < 3 := (r 2).isLt
      have h3 : (r 3).val < 3 := (r 3).isLt
      omega⟩

/-- Decoding a number in 0 .. 80 into its four base-three digits. -/
def ternaryDigit (k : Fin 81) (i : Fin 4) : Fin 3 :=
  ⟨if i.val = 0 then (k.val / 27) % 3
    else if i.val = 1 then (k.val / 9) % 3
    else if i.val = 2 then (k.val / 3) % 3
    else k.val % 3,
   by
     split
     · exact Nat.mod_lt _ (by decide)
     · split
       · exact Nat.mod_lt _ (by decide)
       · split
         · exact Nat.mod_lt _ (by decide)
         · exact Nat.mod_lt _ (by decide)⟩

/-- Decoding a number in 0 .. 80 into a four-slot ternary read. -/
def ternaryReadDec (k : Fin 81) : TernaryRead :=
  fun i => ternaryDigit k i

/-- The exact count of ternary read maps: encoding and decoding are mutually
inverse, so there are exactly 3^4 = 81 maps. -/
def T_IT1_read_count_stmt : Prop :=
  (∀ r : TernaryRead, ternaryReadDec (ternaryReadEnc r) = r) ∧
  (∀ k : Fin 81, ternaryReadEnc (ternaryReadDec k) = k) ∧
  (3 ^ 4 = 81)

/-- Receiver relativity: whenever the two rung-2 boundary signatures agree,
every ternary read map gives the same output, so no read map distinguishes
them.  The equality of the two signatures is an explicit premise because the
committed modules do not expose a named rung-2 signature equality. -/
def T_IT1_read_relativity_stmt : Prop :=
  ∀ (sigPhoton sigGluon : Fin 4),
    sigPhoton = sigGluon →
      ∀ r : TernaryRead,
        r sigPhoton = r sigGluon ∧
        ¬ ReadDistinguishes r sigPhoton sigGluon

/-! ## D.IT.1.4 — kinematic pings -/

/-- A position read uses one ping. -/
structure PosPing where
  x : RatV3

/-- A velocity read uses two pings. -/
structure VelPing where
  xMinus : RatV3
  xPlus : RatV3

/-- An acceleration read uses three pings. -/
structure AccPing where
  xMinus : RatV3
  xMid : RatV3
  xPlus : RatV3

/-- The position read is the single ping sample. -/
def posRead (p : PosPing) : RatV3 := p.x

/-- The shift of a two-ping window. -/
def velShift (p : VelPing) : RatV3 := qSub p.xPlus p.xMinus

/-- The centred velocity read from two pings. -/
def velRead (p : VelPing) : RatV3 := qMul qHalf (velShift p)

/-- The symmetric second difference from three pings. -/
def secondDiff (p : AccPing) : RatV3 :=
  qAdd (qSub p.xPlus p.xMid) (qSub p.xMinus p.xMid)

/-- The acceleration read from three pings is the symmetric second
difference. -/
def accRead (p : AccPing) : RatV3 := secondDiff p

/-- The ping kinematics: the velocity vanishes exactly when the shift does,
the acceleration is the symmetric second difference, and that difference is
symmetric under reversing the two endpoints. -/
def T_IT1_ping_kinematics_stmt : Prop :=
  (∀ p : VelPing, qEq (velRead p) qZero ↔ qEq (velShift p) qZero) ∧
  (∀ p : AccPing,
    qEq (accRead p) (secondDiff p) ∧
    qEq (accRead p)
      (qSub (qAdd p.xPlus p.xMinus) (qMul qTwo p.xMid)) ∧
    qEq (accRead p)
      (secondDiff ⟨p.xPlus, p.xMid, p.xMinus⟩)) ∧
  (∀ p : PosPing, qEq (posRead p) p.x)

/-! ## D.IT.1.5 — interior regrouping on a trivalent boundary star -/

/-- The flux on one arm of a star, using the committed primitive radial
flux qHalf (out - in). -/
def armFlux (boundary interior : RatV3) : RatV3 :=
  BO0.vFlux boundary interior

/-- The sum of the three arm fluxes of a boundary triple. -/
def starFlux (b0 b1 b2 interior : RatV3) : RatV3 :=
  qAdd (armFlux b0 interior)
    (qAdd (armFlux b1 interior) (armFlux b2 interior))

/-- The tuned trivalent interior share: the exact average of the three
boundary shares. -/
def tunedInterior (b0 b1 b2 : RatV3) : RatV3 :=
  qMul qThird (qAdd b0 (qAdd b1 b2))

/-- Subdividing one arm of the star by an interior vertex t. -/
def subdivArm (boundary t interior : RatV3) : RatV3 :=
  qAdd (armFlux boundary t) (armFlux t interior)

/-- The star flux when the first arm is subdivided by an interior vertex. -/
def starFluxSubdiv (b0 b1 b2 interior t : RatV3) : RatV3 :=
  qAdd (subdivArm b0 t interior)
    (qAdd (armFlux b1 interior) (armFlux b2 interior))

/-- Boundary triple tuning and interior regrouping: the tuned star flux
vanishes, and subdividing an arm leaves the star flux unchanged. -/
def T_IT1_graph_tuning_stmt : Prop :=
  (∀ b0 b1 b2 : RatV3,
    qEq (starFlux b0 b1 b2 (tunedInterior b0 b1 b2)) qZero) ∧
  (∀ b0 b1 b2 interior t : RatV3,
    qEq (starFluxSubdiv b0 b1 b2 interior t)
      (starFlux b0 b1 b2 interior)) ∧
  (∀ b0 b1 b2 interior : RatV3,
    qEq (starFlux b0 b1 b2 interior)
      (qAdd (qAdd (armFlux b0 interior) (armFlux b1 interior))
        (armFlux b2 interior)))


/-! ## D. the block cards -/

/-!
@block D.IT.1.1 | The Exact Cyclotomic Model and the Cyclic Fourier Layer | Definition | Math
@type op("sumN") : (NN -> A) -> NN -> A ; op("CycloModel")(A) := { op("n") : NN, 0 < op("n"), op("zeta") : A, op("conj") : A -> A } ; op("zetaInv") : op("CycloModel")(A) -> A ; op("ePos"), op("eNeg") : op("CycloModel")(A) times NN -> A ; op("IsPeriodic") : op("CycloModel")(A) times (NN -> A) -> op("Prop") ; op("dft"), op("invDft") : op("CycloModel")(A) times (NN -> A) times NN -> A ; op("shiftSignal") : NN times (NN -> A) -> (NN -> A) ; op("cycloEnergy") : op("CycloModel")(A) times (NN -> A) -> A
@semantics op("sumN")(f, 0) := 0 ; op("sumN")(f, n + 1) := op("sumN")(f, n) + f(n) ; op("zetaInv")(M) := op("zeta")(M)^(op("n")(M) - 1) ; op("ePos")(M, k) := op("zeta")(M)^k ; op("eNeg")(M, k) := op("zetaInv")(M)^k ; op("IsPeriodic")(M, f) <=> forall t : NN ; f(t + op("n")(M)) = f(t) ; op("dft")(M, f, j) := sum_(t = 0)^(op("n")(M) - 1) f(t) op("ePos")(M, j t) ; op("invDft")(M, h, s) := sum_(j = 0)^(op("n")(M) - 1) h(j) op("eNeg")(M, j s) ; op("shiftSignal")(m, f)(t) := f(t + m) ; op("cycloEnergy")(M, f) := sum_(t = 0)^(op("n")(M) - 1) f(t) op("conj")(M, f(t))
@basis D.BT.1.1, D.BT.3.3, D.LP.0.1, D.BO.0.1
@math A cyclotomic model is a commutative setoid ring with a positive period n, a chosen root zeta of order dividing n, the cancellation law that 1 - zeta^d annihilates only zero for 0 < d < n, and a conjugation preserving equality, addition and multiplication and sending zeta to zeta^(n-1). The finite sum sumN adds a sequence up to n; the inverse power is zeta^(n-1), the forward and inverse characters are the powers of zeta and of its inverse, and a signal is periodic with period n. The forward transform evaluates the character sum over one period, the inverse transform uses the inverse characters, the time shift translates the signal by m samples, and the conjugate energy sums f times its conjugate over the window.
@phys The exact cyclotomic model (setoid ring, order-n root zeta, cancellation law, conjugation), the forward and inverse discrete Fourier transforms, the periodic signal shift and the conjugated energy are the radar-bedrock DFT readouts of the isotopic tier; the arithmetic is exact over the model ring and no measured numeral enters.
@decl Qubiticks.IT1.sumN
@decl Qubiticks.IT1.CycloModel
@decl Qubiticks.IT1.zetaInv
@decl Qubiticks.IT1.ePos
@decl Qubiticks.IT1.eNeg
@decl Qubiticks.IT1.IsPeriodic
@decl Qubiticks.IT1.dft
@decl Qubiticks.IT1.invDft
@decl Qubiticks.IT1.shiftSignal
@decl Qubiticks.IT1.cycloEnergy

@block D.IT.1.2 | The Two-Point Transform and the Eisenstein Three-Point Transform | Definition | Math
@type op("Dft2Data") := { op("w0") : bb(Q), op("w1") : bb(Q) } ; op("dft2Eq") : op("Dft2Data") times op("Dft2Data") -> op("Prop") ; op("dft2"), op("idft2") : bb(Q) times bb(Q) -> op("Dft2Data") ; op("EisensteinRat") := bb(Q) times bb(Q) ; op("eisEq") : op("EisensteinRat") times op("EisensteinRat") -> op("Prop") ; op("eisZero"), op("eisOne"), op("eisZeta") : op("EisensteinRat") ; op("eisAdd"), op("eisSub"), op("eisMul") : op("EisensteinRat") times op("EisensteinRat") -> op("EisensteinRat") ; op("eisNeg") : op("EisensteinRat") -> op("EisensteinRat") ; op("qThree"), op("qThird") : bb(Q) ; op("eisScale") : bb(Q) times op("EisensteinRat") -> op("EisensteinRat") ; op("eisZeta2"), op("eisConj") : op("EisensteinRat") -> op("EisensteinRat") ; op("EisTriple") := { op("w0") : op("EisensteinRat"), op("w1") : op("EisensteinRat"), op("w2") : op("EisensteinRat") } ; op("eisTripleEq") : op("EisTriple") times op("EisTriple") -> op("Prop") ; op("dft3"), op("idft3") : op("EisensteinRat") times op("EisensteinRat") times op("EisensteinRat") -> op("EisTriple") ; op("eisEnergy"), op("eisSignalEnergy") : op("EisTriple") -> op("EisensteinRat")
@semantics op("dft2Eq")(x, y) <=> x_0 = y_0 and x_1 = y_1 ; op("dft2")(a, b) := (a + b, a - b) ; op("idft2")(w) := ((1/2)(w_0 + w_1), (1/2)(w_0 - w_1)) ; op("eisEq")(x, y) <=> x_1 = y_1 and x_2 = y_2 ; op("eisZero") := (0, 0) ; op("eisOne") := (1, 0) ; op("eisAdd")(x, y) := (x_1 + y_1, x_2 + y_2) ; op("eisNeg")(x) := (-x_1, -x_2) ; op("eisSub")(x, y) := (x_1 - y_1, x_2 - y_2) ; op("eisMul")(x, y) := (x_1 y_1 - x_2 y_2, x_1 y_2 + x_2 y_1 - x_2 y_2) ; op("qThree") := 3 ; op("qThird") := 1/3 ; op("eisScale")(q, x) := (q x_1, q x_2) ; op("eisZeta") := (0, 1) ; op("eisZeta2") := op("eisMul")(op("eisZeta"), op("eisZeta")) ; op("eisConj")(x) := (x_1 - x_2, -x_2) ; op("eisTripleEq")(x, y) <=> op("eisEq")(x_0, y_0) and op("eisEq")(x_1, y_1) and op("eisEq")(x_2, y_2) ; op("dft3")(a, b, c) := (a + b + c, a + b op("eisZeta") + c op("eisZeta2"), a + b op("eisZeta2") + c op("eisZeta")) ; op("idft3")(w) := ((1/3)(w_0 + w_1 + w_2), (1/3)(w_0 + w_1 op("eisZeta2") + w_2 op("eisZeta")), (1/3)(w_0 + w_1 op("eisZeta") + w_2 op("eisZeta2"))) ; op("eisEnergy")(w) := w_0 op("eisConj")(w_0) + (w_1 op("eisConj")(w_1) + w_2 op("eisConj")(w_2)) ; op("eisSignalEnergy")(a, b, c) := a op("eisConj")(a) + (b op("eisConj")(b) + c op("eisConj")(c))
@basis D.IT.1.1, D.BT.1.1, D.BT.3.3
@math The two-point transform sends a pair (a, b) to (a + b, a - b) with inverse one half (w0 + w1), one half (w0 - w1). The Eisenstein ring is the pair ring Q[z]/(z^2 + z + 1) with componentwise addition and the multiplication (a, b)(c, d) = (ac - bd, ad + bc - bd) from z^2 = -1 - z; the third root is (0, 1) with square (-1, -1), conjugation is (a, b) maps to (a - b, -b), and the sharing constants are three and one third. The three-point transform evaluates the three characters 1, z, z^2 at the three samples and the inverse transform uses the conjugate characters with the factor one third; the conjugated energies of the coefficient triple and of the signal triple are the sums of the three conj-product terms.
@phys The exact two-point transform at zeta = -1 and the exact three-point transform over the Eisenstein ring (Q[z]/(z^2+z+1)) with their normalised inverses and conjugated energies are the radar two- and three-point DFT readouts of the isotopic tier; the coefficients are exact rational shares.
@decl Qubiticks.IT1.Dft2Data
@decl Qubiticks.IT1.dft2Eq
@decl Qubiticks.IT1.dft2
@decl Qubiticks.IT1.idft2
@decl Qubiticks.IT1.EisensteinRat
@decl Qubiticks.IT1.eisEq
@decl Qubiticks.IT1.eisZero
@decl Qubiticks.IT1.eisOne
@decl Qubiticks.IT1.eisAdd
@decl Qubiticks.IT1.eisNeg
@decl Qubiticks.IT1.eisSub
@decl Qubiticks.IT1.eisMul
@decl Qubiticks.IT1.qThree
@decl Qubiticks.IT1.qThird
@decl Qubiticks.IT1.eisScale
@decl Qubiticks.IT1.eisZeta
@decl Qubiticks.IT1.eisZeta2
@decl Qubiticks.IT1.eisConj
@decl Qubiticks.IT1.EisTriple
@decl Qubiticks.IT1.eisTripleEq
@decl Qubiticks.IT1.dft3
@decl Qubiticks.IT1.idft3
@decl Qubiticks.IT1.eisEnergy
@decl Qubiticks.IT1.eisSignalEnergy

@block D.IT.1.3 | Ternary Read Maps, Kinematic Pings and the Tuned Trivalent Star | Definition | Math
@type op("TernaryRead") := [4] -> [3] ; op("ReadDistinguishes") : op("TernaryRead") times [4] times [4] -> op("Prop") ; op("ternaryReadEnc") : op("TernaryRead") -> [81] ; op("ternaryDigit") : [81] times [4] -> [3] ; op("ternaryReadDec") : [81] -> op("TernaryRead") ; op("PosPing") := { op("x") : bb(Q) } ; op("VelPing") := { op("xMinus") : bb(Q), op("xPlus") : bb(Q) } ; op("AccPing") := { op("xMinus") : bb(Q), op("xMid") : bb(Q), op("xPlus") : bb(Q) } ; op("posRead") : op("PosPing") -> bb(Q) ; op("velShift") : op("VelPing") -> bb(Q) ; op("velRead") : op("VelPing") -> bb(Q) ; op("secondDiff"), op("accRead") : op("AccPing") -> bb(Q) ; op("armFlux") : bb(Q) times bb(Q) -> bb(Q) ; op("starFlux") : bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("tunedInterior") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("subdivArm") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("starFluxSubdiv") : bb(Q) times bb(Q) times bb(Q) times bb(Q) times bb(Q) -> bb(Q)
@semantics op("ReadDistinguishes")(r, p, q) <=> r(p) != r(q) ; op("ternaryReadEnc")(r) := 27 r(0) + 9 r(1) + 3 r(2) + r(3) ; op("ternaryDigit")(k, i) := (k/27) mod 3 (i = 0) ; op("ternaryDigit")(k, i) := (k/9) mod 3 (i = 1) ; op("ternaryDigit")(k, i) := (k/3) mod 3 (i = 2) ; op("ternaryDigit")(k, i) := k mod 3 (else) ; op("ternaryReadDec")(k)(i) := op("ternaryDigit")(k, i) ; op("posRead")(p) := op("x")(p) ; op("velShift")(p) := op("xPlus")(p) - op("xMinus")(p) ; op("velRead")(p) := (1/2) op("velShift")(p) ; op("secondDiff")(p) := (op("xPlus")(p) - op("xMid")(p)) + (op("xMinus")(p) - op("xMid")(p)) ; op("accRead")(p) := op("secondDiff")(p) ; op("armFlux")(b, r) := op("vFlux")(b, r) ; op("starFlux")(b_0, b_1, b_2, r) := op("armFlux")(b_0, r) + (op("armFlux")(b_1, r) + op("armFlux")(b_2, r)) ; op("tunedInterior")(b_0, b_1, b_2) := (1/3)(b_0 + (b_1 + b_2)) ; op("subdivArm")(b, t, r) := op("armFlux")(b, t) + op("armFlux")(t, r) ; op("starFluxSubdiv")(b_0, b_1, b_2, r, t) := op("subdivArm")(b_0, t, r) + (op("armFlux")(b_1, r) + op("armFlux")(b_2, r))
@basis D.IT.1.2, D.IT.1.1, D.LP.0.1, D.BO.0.1
@math A ternary read is a map from four boundary slots into three values, and two boundary slots are distinguished by a read when its outputs differ. The base-three encoding writes the four digits with weights 27, 9, 3 and 1 into the range 0 to 80, the decode reads the four base-three digits, and the two maps are inverse. A position ping is one sample, a velocity ping is a pair of samples, an acceleration ping is a triple. The position read is the single sample, the velocity shift is the difference of the two samples, the velocity read is its half, the symmetric second difference adds the two endpoint-minus-centre differences, and the acceleration read is that second difference. The arm flux is the primitive radial flux vFlux, the star flux adds the three arm fluxes, the tuned interior is the exact third of the boundary triple, and subdividing an arm adds the two sub-arm fluxes.
@phys The 3^4 = 81 ternary read maps on the four-slot boundary signature, the kinematic pings (position from one ping, velocity from two pings with the centred difference, acceleration from three pings with the symmetric second difference), and the tuned trivalent star flux with its interior regrouping are the radar ping and cyclotomic readout of the isotopic tier; all shares are exact rationals.
@decl Qubiticks.IT1.TernaryRead
@decl Qubiticks.IT1.ReadDistinguishes
@decl Qubiticks.IT1.ternaryReadEnc
@decl Qubiticks.IT1.ternaryDigit
@decl Qubiticks.IT1.ternaryReadDec
@decl Qubiticks.IT1.PosPing
@decl Qubiticks.IT1.VelPing
@decl Qubiticks.IT1.AccPing
@decl Qubiticks.IT1.posRead
@decl Qubiticks.IT1.velShift
@decl Qubiticks.IT1.velRead
@decl Qubiticks.IT1.secondDiff
@decl Qubiticks.IT1.accRead
@decl Qubiticks.IT1.armFlux
@decl Qubiticks.IT1.starFlux
@decl Qubiticks.IT1.tunedInterior
@decl Qubiticks.IT1.subdivArm
@decl Qubiticks.IT1.starFluxSubdiv

@block T.IT.1.1 | Cyclotomic Orthogonality, Inversion, Shift Transport and Parseval | Theorem | Math
@stmt forall M : op("CycloModel")(A), s, t : NN ; s < op("n")(M) and t < op("n")(M) ==> sum_(j = 0)^(op("n")(M) - 1) op("ePos")(M, j t) op("eNeg")(M, j s) = op("n")(M) (s = t) ; forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> forall s : NN ; s < op("n")(M) ==> op("n")(M) f(s) = op("invDft")(M, op("dft")(M, f), s) ; forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> forall m, j : NN ; op("dft")(M, op("shiftSignal")(m, f), j) = op("eNeg")(M, j m) op("dft")(M, f, j) ; forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> op("cycloEnergy")(M, op("dft")(M, f)) = op("n")(M) op("cycloEnergy")(M, f)
@basis D.IT.1.1, D.BT.1.1, D.LP.0.1
@math For a cyclotomic model the sum of the forward character at j t times the inverse character at j s over one period equals n when s = t and vanishes otherwise. The inverse transform of the forward transform is n times the periodic signal, a shift by m samples multiplies the frequency-j transform by the inverse character at j m, and the conjugated energy of the transform is n times the conjugated energy of the signal.
@phys The exact cyclotomic orthogonality of the characters, inversion of the cyclic transform on periodic signals, shift-to-phase transport and Parseval energy identity are the radar DFT readouts of the isotopic tier; the model arithmetic is exact and no measured numeral enters.
@proof forall M : op("CycloModel")(A), s, t : NN ; s < op("n")(M) and t < op("n")(M) ==> sum_(j = 0)^(op("n")(M) - 1) op("ePos")(M, j t) op("eNeg")(M, j s) = op("n")(M) (s = t) | [D.IT.1.1]
@proof forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> forall s : NN ; s < op("n")(M) ==> op("n")(M) f(s) = op("invDft")(M, op("dft")(M, f), s) | [D.IT.1.1, D.LP.0.1]
@proof forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> forall m, j : NN ; op("dft")(M, op("shiftSignal")(m, f), j) = op("eNeg")(M, j m) op("dft")(M, f, j) | [D.IT.1.1]
@proof forall M : op("CycloModel")(A), f : NN -> A ; op("IsPeriodic")(M, f) ==> op("cycloEnergy")(M, op("dft")(M, f)) = op("n")(M) op("cycloEnergy")(M, f) | [D.IT.1.1, D.BT.1.1]
@decl Qubiticks.IT1.T_IT1_cyclo_orthogonality
@decl Qubiticks.IT1.T_IT1_cyclo_inversion
@decl Qubiticks.IT1.T_IT1_cyclo_shift
@decl Qubiticks.IT1.T_IT1_cyclo_parseval

@block T.IT.1.2 | Exact Two-Point and Eisenstein Three-Point Transforms | Theorem | Math
@stmt forall a, b : bb(Q) ; op("dft2Eq")(op("idft2")(op("dft2")(a, b)), (a, b)) and ((op("dft2")(a, b))_0)^2 + ((op("dft2")(a, b))_1)^2 = 2 (a^2 + b^2) ; forall a, b, c : bb(Q)[i] ; op("eisTripleEq")(op("idft3")(op("dft3")(a, b, c)), (a, b, c)) and op("eisEq")(op("eisEnergy")(op("dft3")(a, b, c)), op("eisScale")(3, op("eisSignalEnergy")(a, b, c)))
@basis D.IT.1.2, D.IT.1.1, D.BT.1.1, D.BT.3.3
@math The normalised two-point inverse recovers every pair, and the energy of the two-point transform equals twice the signal energy. The normalised three-point inverse over the Eisenstein ring recovers every triple, and the energy of the three-point transform equals three times the signal energy.
@phys The exact two-point and three-point cyclic transform identities (inverse recovery and Parseval energy with factors two and three, the latter in Q[z]/(z^2+z+1)) are the radar transform readouts of the isotopic tier; the values are exact rational shares.
@proof forall a, b : bb(Q) ; op("dft2Eq")(op("idft2")(op("dft2")(a, b)), (a, b)) | [D.IT.1.2, D.BT.1.1]
@proof forall a, b : bb(Q) ; ((op("dft2")(a, b))_0)^2 + ((op("dft2")(a, b))_1)^2 = 2 (a^2 + b^2) | [D.IT.1.2, D.BT.1.1]
@proof forall a, b, c : bb(Q)[i] ; op("eisTripleEq")(op("idft3")(op("dft3")(a, b, c)), (a, b, c)) and op("eisEq")(op("eisEnergy")(op("dft3")(a, b, c)), op("eisScale")(3, op("eisSignalEnergy")(a, b, c))) | [D.IT.1.2, D.BT.3.3]
@decl Qubiticks.IT1.T_IT1_dft2_exact
@decl Qubiticks.IT1.T_IT1_dft3_exact

@block T.IT.1.3 | The 81 Ternary Reads, Receiver Relativity, Ping Kinematics and the Tuned Star | Theorem | Math
@stmt (forall r : op("TernaryRead") ; op("ternaryReadDec")(op("ternaryReadEnc")(r)) = r) and (forall k : [81] ; op("ternaryReadEnc")(op("ternaryReadDec")(k)) = k) and 3^4 = 81 ; forall p_0, p_1 : [4] ; p_0 = p_1 ==> forall r : op("TernaryRead") ; r(p_0) = r(p_1) and not op("ReadDistinguishes")(r, p_0, p_1) ; (forall x_m, x_p : bb(Q) ; op("velRead")((x_m, x_p)) = 0 <=> op("velShift")((x_m, x_p)) = 0) and (forall x_m, x_0, x_p : bb(Q) ; op("accRead")((x_m, x_0, x_p)) = op("secondDiff")((x_m, x_0, x_p)) and op("accRead")((x_m, x_0, x_p)) = (x_p + x_m) - 2 x_0 and op("accRead")((x_m, x_0, x_p)) = op("secondDiff")((x_p, x_0, x_m))) and (forall x : bb(Q) ; op("posRead")(x) = x) ; (forall b_0, b_1, b_2 : bb(Q) ; op("starFlux")(b_0, b_1, b_2, op("tunedInterior")(b_0, b_1, b_2)) = 0) and (forall b_0, b_1, b_2, r, t : bb(Q) ; op("starFluxSubdiv")(b_0, b_1, b_2, r, t) = op("starFlux")(b_0, b_1, b_2, r)) and (forall b_0, b_1, b_2, r : bb(Q) ; op("starFlux")(b_0, b_1, b_2, r) = op("armFlux")(b_0, r) + op("armFlux")(b_1, r) + op("armFlux")(b_2, r))
@basis D.IT.1.3, D.IT.1.2, D.BO.0.1, D.LP.0.1, D.BT.1.1
@math The base-three encoding and decoding of the four-slot ternary reads are mutually inverse and there are exactly 81 reads. Equal boundary signatures give the same output under every read, and no read distinguishes them. The velocity read vanishes exactly when the two-ping shift vanishes; the acceleration read is the symmetric second difference, equals the endpoint sum minus twice the centre, and is invariant under reversing the endpoints; the position read is the single ping. The tuned trivalent star flux vanishes, subdividing an arm leaves the star flux unchanged, and the star flux is the sum of its three arm fluxes.
@phys The 3^4 = 81 ternary read maps on the four-slot boundary signature, receiver relativity (no read distinguishes equal rung-2 signatures), the ping kinematics (velocity from two pings and the symmetric second difference from three) and the tuned trivalent star regrouping are the radar ping readouts of the isotopic tier; the shares are exact rationals and the read counts are finite natural arithmetic.
@proof (forall r : op("TernaryRead") ; op("ternaryReadDec")(op("ternaryReadEnc")(r)) = r) and (forall k : [81] ; op("ternaryReadEnc")(op("ternaryReadDec")(k)) = k) and 3^4 = 81 | [D.IT.1.3]
@proof forall p_0, p_1 : [4] ; p_0 = p_1 ==> forall r : op("TernaryRead") ; r(p_0) = r(p_1) and not op("ReadDistinguishes")(r, p_0, p_1) | [D.IT.1.3]
@proof (forall x_m, x_p : bb(Q) ; op("velRead")((x_m, x_p)) = 0 <=> op("velShift")((x_m, x_p)) = 0) and (forall x_m, x_0, x_p : bb(Q) ; op("accRead")((x_m, x_0, x_p)) = op("secondDiff")((x_m, x_0, x_p)) and op("accRead")((x_m, x_0, x_p)) = (x_p + x_m) - 2 x_0 and op("accRead")((x_m, x_0, x_p)) = op("secondDiff")((x_p, x_0, x_m))) and (forall x : bb(Q) ; op("posRead")(x) = x) | [D.IT.1.3, D.BT.1.1]
@proof (forall b_0, b_1, b_2 : bb(Q) ; op("starFlux")(b_0, b_1, b_2, op("tunedInterior")(b_0, b_1, b_2)) = 0) and (forall b_0, b_1, b_2, r, t : bb(Q) ; op("starFluxSubdiv")(b_0, b_1, b_2, r, t) = op("starFlux")(b_0, b_1, b_2, r)) and (forall b_0, b_1, b_2, r : bb(Q) ; op("starFlux")(b_0, b_1, b_2, r) = op("armFlux")(b_0, r) + op("armFlux")(b_1, r) + op("armFlux")(b_2, r)) | [D.IT.1.3, D.BO.0.1, D.LP.0.1]
@decl Qubiticks.IT1.T_IT1_read_count
@decl Qubiticks.IT1.T_IT1_read_relativity
@decl Qubiticks.IT1.T_IT1_ping_kinematics
@decl Qubiticks.IT1.T_IT1_graph_tuning
-/

end IT1

end Qubiticks
