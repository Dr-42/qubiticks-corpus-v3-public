import Qubiticks.Era1.Strata4_Hadronic.HD0_Quark_Spec

/-!
Era 1 • Strata 4 (Hadronic) — HD.1 — the hadronic shell.

The lattice commutator at the hadronic shell: discrete lattice position, shift
and forward difference with their exact commutation and Leibniz laws; the ADM
lapse-phase unification with the dressed action field and mass shell; the
conformal cone fractions and the pair-weight response with its maximum at the
neutrino defect share; and the C3 colour-octet decomposition with the coupled
twelve-boson gauge Gram matrix.  Every object is constructive over exact
rational and Gaussian shares; no measured value enters.

The five theorem contracts are now proved in `HD1_Shell_Proofs.lean` as
the compiled theorems `hd1_T1` .. `hd1_T5`, each unfolding its `*_stmt`
wrapper so the proved type is the locked statement.  The definition groups
D.HD.1.1 .. D.HD.1.3 and the theorem cards T.HD.1.1 .. T.HD.1.5 below record
their statements and proofs.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace HD1

/-! ## D.HD.1.1 — discrete lattice position, shift and forward-difference commutator -/

/-- The discrete lattice position: the leg index times the field value. -/
def latPos (f : Nat → RatV3) (k : Nat) : RatV3 := qMul (qOfInt k) (f k)

/-- The lattice shift: evaluation one step ahead. -/
def latShift (f : Nat → RatV3) (k : Nat) : RatV3 := f (k + 1)

/-- The forward lattice difference. -/
def latDiff (f : Nat → RatV3) (k : Nat) : RatV3 := qSub (f (k + 1)) (f k)

/-- The commutator of position with the forward difference. -/
def latCommXD (f : Nat → RatV3) (k : Nat) : RatV3 :=
  qSub (latPos (latDiff f) k) (latDiff (latPos f) k)

/-- The commutator of position with the shift. -/
def latCommXT (f : Nat → RatV3) (k : Nat) : RatV3 :=
  qSub (latPos (latShift f) k) (latShift (latPos f) k)

/-- The pointwise product of two lattice fields. -/
def latPointMul (f g : Nat → RatV3) (k : Nat) : RatV3 := qMul (f k) (g k)

/-! ## D.HD.1.2 — ADM lapse-phase unification, dressed action field and mass shell -/

/-- The squared ADM lapse from the Schwarz radius ratio. -/
def admLapseSq (rs rInv : RatV3) : RatV3 := qSub qOne (qMul rs rInv)

/-- The ADM mass-shell right-hand side. -/
def admShellRHS (lapseSq m pSq : RatV3) : RatV3 :=
  qMul lapseSq (qAdd (qMul m m) pSq)

/-- The dressed local action field: the conformal factor times the bare squared field. -/
def localHSq (eps h0Sq : RatV3) : RatV3 := qMul (QB1.omegaSq eps) h0Sq

/-! ## D.HD.1.3 — conformal cone fractions and the pair-weight response -/

/-- The conformal cosine fraction one minus four epsilon. -/
def coneCos (eps : RatV3) : RatV3 := QB1.omegaSq eps

/-- The conformal solid fraction four epsilon. -/
def coneSolidFrac (eps : RatV3) : RatV3 := qMul qFour eps

/-- The pair-weight response four epsilon times one minus four epsilon. -/
def wPair (eps : RatV3) : RatV3 := qMul (coneSolidFrac eps) (coneCos eps)

/-! ## D.HD.1.4 — C3 colour-octet decomposition and the coupled twelve-boson Gram operator -/

/-- The C3-invariant colour direction lambda zero plus lambda five plus lambda three. -/
def sym3Col : BO0.Mat3 := mAdd (BO0.gm8 0) (mAdd (BO0.gm8 5) (BO0.gm8 3))

/-- The C3-skew colour direction lambda one plus lambda six minus lambda four. -/
def skew3Col : BO0.Mat3 := mSub (mAdd (BO0.gm8 1) (BO0.gm8 6)) (BO0.gm8 4)

/-- The exact two-by-two representation matrix of the C3 adjoint action on the
Cartan pair. -/
def cartanC3Mat : Mat2 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then gOfRat (qNeg qHalf)
  else if i.val = 0 ∧ j.val = 1 then gOfRat (qNeg QB0.qThreeHalves)
  else if i.val = 1 ∧ j.val = 0 then gHalf
  else gOfRat (qNeg qHalf)

/-- The coupled five-component vacuum: slots zero and one are the electroweak
doublet, slots two through four are the colour singlet. -/
def ewColVac : Fin 5 → GaussianRat := fun i => if i.val = 1 then gOne else gZero

/-- The five-slot Hermitian pairing. -/
def inner5 (r s : Fin 5 → GaussianRat) : GaussianRat :=
  BO0.gsumL ((List.finRange 5).map (fun i => gMul (gConj (r i)) (s i)))

/-- The action of the twelve gauge generators on the coupled vacuum: slots zero
through three are electroweak, slots four through eleven are the eight gluons. -/
def gauge12Act (g g' : RatV3) (a : Fin 12) (i : Fin 5) : GaussianRat :=
  if h : a.val < 4 then
    (if hi : i.val < 2 then BO0.ewAct g g' ⟨a.val, h⟩ ⟨i.val, hi⟩ else gZero)
  else
    (if hi : 2 ≤ i.val then
      BO0.mat3Vec (BO0.gm8 ⟨a.val - 4, by omega⟩)
        (fun j => ewColVac ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
     else gZero)

/-- The coupled twelve-by-twelve gauge Gram matrix. -/
def gauge12Gram (muSq g g' : RatV3) (a b : Fin 12) : RatV3 :=
  qMul muSq (inner5 (gauge12Act g g' a) (gauge12Act g g' b)).1

/-- The action of a twelve-by-twelve rational matrix on a twelve-vector. -/
def matVec12 (M : Fin 12 → Fin 12 → RatV3) (v : Fin 12 → RatV3) (a : Fin 12) : RatV3 :=
  BO0.qsumL ((List.finRange 12).map (fun b => qMul (M a b) (v b)))

/-- The photon direction padded to twelve slots. -/
def photon12 (g g' : RatV3) (a : Fin 12) : RatV3 :=
  if h : a.val < 4 then BO0.photonVec g g' ⟨a.val, h⟩ else qZero

/-- The neutral vector direction padded to twelve slots. -/
def zBoson12 (g g' : RatV3) (a : Fin 12) : RatV3 :=
  if h : a.val < 4 then BO0.zBosonVec g g' ⟨a.val, h⟩ else qZero

/-- The k-th gluon direction in the twelve-slot basis. -/
def gluon12 (k : Fin 8) (a : Fin 12) : RatV3 :=
  if a.val = k.val + 4 then qOne else qZero

/-! ## T.HD.1.1 — lattice commutator and discrete Leibniz law -/

/-- Position commutes with the forward difference and the shift up to minus the
shifted field, and the forward difference obeys the discrete Leibniz law. -/
def T_HD_1_1_lattice_comm_stmt : Prop :=
  (∀ (f : Nat → RatV3) (k : Nat),
    qEq (latCommXD f k) (qNeg (latShift f k)) ∧
    qEq (latCommXT f k) (qNeg (latShift f k))) ∧
  (∀ (f g : Nat → RatV3) (k : Nat),
    qEq (latDiff (latPointMul f g) k)
      (qAdd (qMul (latDiff f k) (latShift g k))
        (qMul (f k) (latDiff g k))))

/-! ## T.HD.1.2 — ADM lapse-phase unification and dressed mass shell -/

/-- Whenever the Schwarz product equals four epsilon, the ADM lapse square is the
conformal factor, the mass-shell right-hand side is the ADM energy square, the
lapse vanishes exactly at the quarter share and is positive exactly below it;
the dressed action field factors through the local coupling, and the Born
minimum shell is the conformal factor times the Born minimum energy square. -/
def T_HD_1_2_adm_unification_stmt : Prop :=
  (∀ rs rInv eps m pSq : RatV3,
    qEq (qMul rs rInv) (qMul qFour eps) →
      qEq (admLapseSq rs rInv) (QB1.omegaSq eps) ∧
      qEq (admShellRHS (admLapseSq rs rInv) m pSq) (QB2.admEnergySq eps m pSq) ∧
      (qEq (admLapseSq rs rInv) qZero ↔ qEq eps qQuarter) ∧
      (qLt qZero (admLapseSq rs rInv) ↔ qLt eps qQuarter)) ∧
  (∀ eps h0 l2inv : RatV3,
    qEq (qMul (localHSq eps (qMul h0 h0)) (qMul qQuarter l2inv))
      (QB2.gLocal eps h0 l2inv)) ∧
  (∀ eps m : RatV3,
    qEq (admShellRHS (QB1.omegaSq eps) m (QB2.bornMinPSq m))
      (qMul (QB1.omegaSq eps) (QB2.bornMinESq m)))

/-! ## T.HD.1.3 — conformal cone partition and pair-weight maximum -/

/-- The cone fractions sum to one, the pair weight is the quarter share minus a
perfect square, is bounded by the quarter share with equality exactly at the
neutrino defect share, is symmetric around the quarter share, is positive exactly
inside the open unit interval, and takes the values zero, zero and one quarter at
zero, the quarter share and the neutrino defect share. -/
def T_HD_1_3_pair_weight_stmt : Prop :=
  (∀ eps : RatV3,
    qEq (qAdd (coneCos eps) (coneSolidFrac eps)) qOne ∧
    qEq (qSub qQuarter (wPair eps))
      (qMul (qSub (qMul qFour eps) qHalf) (qSub (qMul qFour eps) qHalf)) ∧
    qLe (wPair eps) qQuarter ∧
    (qEq (wPair eps) qQuarter ↔ qEq eps QB2.deltaNu) ∧
    qEq (wPair (qSub qQuarter eps)) (wPair eps) ∧
    (qLt qZero (wPair eps) ↔ (qLt qZero eps ∧ qLt eps qQuarter))) ∧
  qEq (wPair qZero) qZero ∧
  qEq (wPair qQuarter) qZero ∧
  qEq (wPair QB2.deltaNu) qQuarter

/-! ## T.HD.1.4 — C3 colour-octet split and the coupled twelve-boson Gram matrix -/

/-- The C3 adjoint action permutes the three symmetric off-diagonal directions,
the three skew directions up to sign, and mixes the Cartan pair by the exact
two-by-two matrix; the symmetric and skew combinations are the two circulant
directions and are fixed; the Cartan matrix has trace minus one, determinant one
and characteristic polynomial r squared plus r plus one; two plus three plus
three is the colour adjoint dimension. -/
def T_HD_1_4_octet_c3_split_stmt : Prop :=
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 0)) (BO0.gm8 5) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 5)) (BO0.gm8 3) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 3)) (BO0.gm8 0) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 1)) (BO0.gm8 6) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 6)) (mNeg (BO0.gm8 4)) ∧
  mEq (BO0.ad3 LP2.permC3 (mNeg (BO0.gm8 4))) (BO0.gm8 1) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 2))
    (mAdd (mScale (gOfRat (qNeg qHalf)) (BO0.gm8 2))
      (mScale gHalf (BO0.gm8 7))) ∧
  mEq (BO0.ad3 LP2.permC3 (BO0.gm8 7))
    (mSub (mScale (gOfRat (qNeg QB0.qThreeHalves)) (BO0.gm8 2))
      (mScale gHalf (BO0.gm8 7))) ∧
  mEq sym3Col (LP2.circH qZero gOne) ∧
  mEq skew3Col (LP2.circH qZero gI) ∧
  mEq (BO0.ad3 LP2.permC3 sym3Col) sym3Col ∧
  mEq (BO0.ad3 LP2.permC3 skew3Col) skew3Col ∧
  gEq (mTr cartanC3Mat) (gNeg gOne) ∧
  gEq (BO2.det2 cartanC3Mat) gOne ∧
  (∀ r : RatV3,
    gEq (BO2.det2 (mSub (mScale (gOfRat r) I2) cartanC3Mat))
      (gOfRat (LP2.cycloPoly3 r))) ∧
  2 + 3 + 3 = BO0.su3Dim

/-- The twelve-boson Gram matrix restricts to the electroweak Gram matrix on the
first four slots and vanishes on every colour slot; the photon is annihilated,
the neutral vector is an eigenvector with the neutral mass square, every gluon
direction is annihilated; one plus the colour adjoint is nine and nine plus
three is twelve. -/
def T_HD_1_4_gauge12_gram_stmt : Prop :=
  (∀ (muSq g g' : RatV3) (a b : Fin 4),
    qEq (gauge12Gram muSq g g' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
      (BO0.ewGram muSq g g' a b)) ∧
  (∀ (muSq g g' : RatV3) (a b : Fin 12),
    (4 ≤ a.val ∨ 4 ≤ b.val) → qEq (gauge12Gram muSq g g' a b) qZero) ∧
  (∀ (muSq g g' : RatV3) (a : Fin 12),
    qEq (matVec12 (gauge12Gram muSq g g') (photon12 g g') a) qZero ∧
    qEq (matVec12 (gauge12Gram muSq g g') (zBoson12 g g') a)
      (qMul (BO0.mZSq muSq g g') (zBoson12 g g' a))) ∧
  (∀ (muSq g g' : RatV3) (k : Fin 8) (a : Fin 12),
    qEq (matVec12 (gauge12Gram muSq g g') (gluon12 k) a) qZero) ∧
  1 + BO0.su3Dim = 9 ∧ 9 + 3 = 12


/-! ## D. the block cards -/

/-!
@block D.HD.1.1 | Discrete Lattice Position, Shift, Difference and Their Commutators | Definition | Math
@type op("latPos"), op("latShift"), op("latDiff"), op("latCommXD"), op("latCommXT"), op("latPointMul") : (NN -> bb(Q)) times NN -> bb(Q)
@semantics op("latPos")(f, k) := k f(k) ; op("latShift")(f, k) := f(k + 1) ; op("latDiff")(f, k) := f(k + 1) - f(k) ; op("latCommXD")(f, k) := op("latPos")(op("latDiff")(f), k) - op("latDiff")(op("latPos")(f), k) ; op("latCommXT")(f, k) := op("latPos")(op("latShift")(f), k) - op("latShift")(op("latPos")(f), k) ; op("latPointMul")(f, g, k) := f(k) g(k)
@basis D.BT.1.1, D.BT.3.3, D.QB.1.1
@math A lattice field is a sequence of rational shares indexed by the natural numbers. The lattice position at k is k times the field value, the shift evaluates the field one step ahead, and the forward difference is the shifted value minus the present value. The two commutators compare the position with the difference and with the shift; the pointwise product multiplies the fields at the same site.
@phys The lattice position, the shift, the forward difference and the two discrete commutators are the lattice kinematic readouts of the hadronic shell; the fields are symbolic sequences of rational shares and no measured value enters. The proved theorem states that the position commutators both equal minus the shifted field and that the forward difference obeys the discrete Leibniz rule: the difference of a pointwise product is the difference of the first factor times the shifted second factor plus the first factor times the difference of the second.
@decl Qubiticks.HD1.latPos
@decl Qubiticks.HD1.latShift
@decl Qubiticks.HD1.latDiff
@decl Qubiticks.HD1.latCommXD
@decl Qubiticks.HD1.latCommXT
@decl Qubiticks.HD1.latPointMul

@block D.HD.1.2 | ADM Lapse-Phase Unification, the Dressed Action Field and the Cone Fractions | Definition | Math
@type op("admLapseSq"), op("localHSq") : bb(Q) times bb(Q) -> bb(Q) ; op("admShellRHS") : bb(Q) times bb(Q) times bb(Q) -> bb(Q) ; op("coneCos"), op("coneSolidFrac"), op("wPair") : bb(Q) -> bb(Q)
@semantics op("admLapseSq")(r_s, r_i) := 1 - r_s r_i ; op("admShellRHS")(N, m, P) := N (m^2 + P) ; op("localHSq")(eps, h_0) := op("omegaSq")(eps) h_0 ; op("coneCos")(eps) := op("omegaSq")(eps) ; op("coneSolidFrac")(eps) := 4 eps ; op("wPair")(eps) := op("coneSolidFrac")(eps) op("coneCos")(eps)
@basis D.HD.1.1, D.QB.1.1, D.QB.2.3, D.QB.2.4, D.BT.1.1
@math The squared ADM lapse is one minus the product of the Schwarz radius and its reciprocal; the ADM mass-shell right-hand side is the squared lapse times the sum of the squared mass and the squared momentum; the dressed local action field is the conformal factor one minus four eps times the bare squared field. The conformal cone cosine fraction is that same conformal factor, the solid fraction is four eps, and the pair-weight response is their product four eps times one minus four eps.
@phys The squared ADM lapse N squared equals one minus r_s over r, the mass-shell right-hand side N squared times m squared plus p squared, the dressed local action field and the conformal cone fractions are the ADM lapse readouts of the hadronic shell. The proved theorem states that when the Schwarz product equals four eps the lapse square is the conformal factor, the mass-shell right-hand side is the ADM energy square, the lapse vanishes exactly at the quarter share and is positive exactly below it; the dressed action field factors through the local coupling and the Born minimum shell is the conformal factor times the Born minimum energy square.
@decl Qubiticks.HD1.admLapseSq
@decl Qubiticks.HD1.admShellRHS
@decl Qubiticks.HD1.localHSq
@decl Qubiticks.HD1.coneCos
@decl Qubiticks.HD1.coneSolidFrac
@decl Qubiticks.HD1.wPair

@block D.HD.1.3 | The C3 Colour-Octet Split, the Coupled Vacuum and the Twelve-Boson Gram Operator | Definition | Math
@type op("sym3Col"), op("skew3Col") : op("Mat")(3) ; op("cartanC3Mat") : op("Mat")(2) ; op("ewColVac") : [5] -> bb(Q)[i] ; op("inner5") : ([5] -> bb(Q)[i]) times ([5] -> bb(Q)[i]) -> bb(Q)[i] ; op("gauge12Act") : bb(Q) times bb(Q) times [12] times [5] -> bb(Q)[i] ; op("gauge12Gram") : bb(Q) times bb(Q) times bb(Q) times [12] times [12] -> bb(Q) ; op("matVec12") : ([12] -> [12] -> bb(Q)) times ([12] -> bb(Q)) times [12] -> bb(Q) ; op("photon12"), op("zBoson12") : bb(Q) times bb(Q) times [12] -> bb(Q) ; op("gluon12") : [8] times [12] -> bb(Q)
@semantics op("sym3Col") := op("gm8")(0) + op("gm8")(5) + op("gm8")(3) ; op("skew3Col") := op("gm8")(1) + op("gm8")(6) - op("gm8")(4) ; op("cartanC3Mat")(0, 0) := -1/2 ; op("cartanC3Mat")(0, 1) := -3/2 ; op("cartanC3Mat")(1, 0) := 1/2 ; op("cartanC3Mat")(1, 1) := -1/2 ; op("ewColVac")(i) := 1 (i = 1) ; op("ewColVac")(i) := 0 (else) ; op("inner5")(r, s) := sum_(i = 0)^4 op("conj")(r(i)) s(i) ; op("gauge12Act")(g, g', a, i) := op("ewAct")(g, g', a, i) (a < 4 and i < 2) ; op("gauge12Act")(g, g', a, i) := 0 (else) ; op("gauge12Gram")(mu, g, g', a, b) := mu Re(op("inner5")(op("gauge12Act")(g, g', a), op("gauge12Act")(g, g', b))) ; op("matVec12")(M, v, a) := sum_(b = 0)^11 M(a, b) v(b) ; op("photon12")(g, g', a) := op("photonVec")(g, g', a) (a < 4) ; op("photon12")(g, g', a) := 0 (else) ; op("zBoson12")(g, g', a) := op("zBosonVec")(g, g', a) (a < 4) ; op("zBoson12")(g, g', a) := 0 (else) ; op("gluon12")(k, a) := 1 (a = k + 4) ; op("gluon12")(k, a) := 0 (else)
@basis D.HD.1.2, D.BO.0.1, D.BO.0.4, D.BO.2.1, D.LP.2.1, D.BT.3.3, D.BT.1.1
@math The two C3 colour directions are the symmetric combination lambda zero plus lambda five plus lambda three and the skew combination lambda one plus lambda six minus lambda four of the colour octet; the Cartan two-by-two matrix of the C3 adjoint action is minus one half on the diagonal with minus three halves in the first row second column and plus one half in the second row first column. The coupled vacuum has its unit value in the second of the five slots; the inner pairing is the Hermitian five-slot sum, and the twelve gauge generators act as the four electroweak generators on the doublet slots and as the eight gluon generators on the three colour slots, with the colour vacuum vanishing there. The twelve-by-twelve Gram matrix is mu squared times the real inner pairing of the twelve gauge actions, the photon and neutral directions are the padded four electroweak directions, and the eight gluon directions are the unit vectors on the eight colour slots.
@phys The C3 colour-octet split (two Cartan, three symmetric and three skew), the coupled five-slot vacuum with its electroweak doublet and colour singlet, and the twelve-boson Gram matrix that restricts to the four-by-four electroweak Gram matrix on the first four slots and vanishes on the colour slots are the gauge-Gram readouts of the hadronic shell. The proved theorem states the C3 moves of the eight Gell-Mann directions, the two fixed circulant combinations, the Cartan trace minus one, determinant one and characteristic polynomial r squared plus r plus one, the dimension count two plus three plus three, and that the photon is annihilated, the neutral vector is an eigenvector with the neutral mass square, and every gluon direction is annihilated.
@decl Qubiticks.HD1.sym3Col
@decl Qubiticks.HD1.skew3Col
@decl Qubiticks.HD1.cartanC3Mat
@decl Qubiticks.HD1.ewColVac
@decl Qubiticks.HD1.inner5
@decl Qubiticks.HD1.gauge12Act
@decl Qubiticks.HD1.gauge12Gram
@decl Qubiticks.HD1.matVec12
@decl Qubiticks.HD1.photon12
@decl Qubiticks.HD1.zBoson12
@decl Qubiticks.HD1.gluon12
-/

/-!
## T.HD.1.1 - the discrete lattice commutator and Leibniz law

@block T.HD.1.1 | Discrete Lattice Commutator and Leibniz Law | Theorem | Math
@stmt (forall f : NN -> bb(Q), k : NN ; op("latCommXD")(f, k) = -op("latShift")(f, k) and op("latCommXT")(f, k) = -op("latShift")(f, k)) and (forall f, g : NN -> bb(Q), k : NN ; op("latDiff")(op("latPointMul")(f, g), k) = op("latDiff")(f, k) op("latShift")(g, k) + f(k) op("latDiff")(g, k))
@basis D.HD.1.1, D.BT.1.1
@math Both discrete commutators of the lattice position with the forward difference and with the shift equal minus the shifted field, one step ahead, for every lattice field and every site. The forward difference of a pointwise product is the difference of the first factor times the shifted second factor plus the first factor times the difference of the second factor.
@phys The lattice position, the shift and the forward difference are the lattice kinematic readouts of the hadronic shell; the fields are symbolic sequences of rational shares and no measured value enters. The discrete Leibniz law and the two commutator closures hold for every symbolic field.
@proof op("latCommXD")(f, k) = -op("latShift")(f, k) ; op("latCommXT")(f, k) = -op("latShift")(f, k) | [D.HD.1.1]
@proof op("latDiff")(op("latPointMul")(f, g), k) = op("latDiff")(f, k) op("latShift")(g, k) + f(k) op("latDiff")(g, k) | [D.HD.1.1]
@proof op("latCommXD")(f, k) = -op("latShift")(f, k) = -f(k + 1) ; op("latCommXT")(f, k) = -op("latShift")(f, k) = -f(k + 1) | [D.HD.1.1, D.BT.1.1]
@decl Qubiticks.HD1.hd1_T1

## T.HD.1.2 - ADM lapse-phase unification and the dressed mass shell

@block T.HD.1.2 | ADM Lapse-Phase Unification and the Dressed Mass Shell | Theorem | Math
@stmt (forall r_s, r_i, eps, m, P : bb(Q) ; r_s r_i = 4 eps ==> op("admLapseSq")(r_s, r_i) = op("omegaSq")(eps) and op("admShellRHS")(op("admLapseSq")(r_s, r_i), m, P) = op("admEnergySq")(eps, m, P) and (op("admLapseSq")(r_s, r_i) = 0 <=> eps = 1/4) and (0 < op("admLapseSq")(r_s, r_i) <=> eps < 1/4)) and (forall eps, h_0, lam : bb(Q) ; op("localHSq")(eps, h_0^2) (1/4 lam) = op("gLocal")(eps, h_0, lam)) and (forall eps, m : bb(Q) ; op("admShellRHS")(op("omegaSq")(eps), m, op("bornMinPSq")(m)) = op("omegaSq")(eps) op("bornMinESq")(m))
@basis D.HD.1.2, D.QB.1.1, D.QB.2.3, D.QB.2.4, D.BT.1.1
@math Whenever the Schwarz product equals four eps, the squared ADM lapse is the conformal factor one minus four eps, the mass-shell right-hand side is the ADM energy square, the lapse vanishes exactly at the quarter share and is positive exactly below it. The dressed local action field factors through the local coupling, and the Born minimum shell is the conformal factor times the Born minimum energy square.
@phys The squared ADM lapse N squared equals one minus r_s over r, the mass-shell right-hand side N squared times m squared plus p squared, and the dressed local action field are the ADM lapse readouts of the hadronic shell. The zero and positivity laws at the quarter share and the Born minimum shell hold symbolically.
@proof op("admLapseSq")(r_s, r_i) = 1 - r_s r_i = op("omegaSq")(eps) | [D.HD.1.2, D.QB.1.1]
@proof op("admShellRHS")(op("admLapseSq")(r_s, r_i), m, P) = op("admEnergySq")(eps, m, P) | [D.HD.1.2, D.QB.1.1]
@proof op("localHSq")(eps, h_0^2) (1/4 lam) = op("gLocal")(eps, h_0, lam) | [D.QB.2.3]
@proof op("admShellRHS")(op("omegaSq")(eps), m, op("bornMinPSq")(m)) = op("omegaSq")(eps) op("bornMinESq")(m) | [D.HD.1.2, D.QB.1.1]
@decl Qubiticks.HD1.hd1_T2

## T.HD.1.3 - conformal cone partition and the pair-weight maximum

@block T.HD.1.3 | Conformal Cone Partition and the Pair-Weight Maximum | Theorem | Math
@stmt (forall eps : bb(Q) ; op("coneCos")(eps) + op("coneSolidFrac")(eps) = 1 and 1/4 - op("wPair")(eps) = (4 eps - 1/2)^2 and op("wPair")(eps) <= 1/4 and (op("wPair")(eps) = 1/4 <=> eps = op("deltaNu")) and op("wPair")(1/4 - eps) = op("wPair")(eps) and (0 < op("wPair")(eps) <=> (0 < eps and eps < 1/4))) and op("wPair")(0) = 0 and op("wPair")(1/4) = 0 and op("wPair")(op("deltaNu")) = 1/4
@basis D.HD.1.2, D.QB.1.1
@math The two cone fractions sum to one, the quarter share minus the pair weight is the perfect square of four eps minus one half, the pair weight is bounded by the quarter share with equality exactly at the neutrino defect share, is symmetric about the quarter share, and is positive exactly inside the open unit interval. It takes the values zero, zero and one quarter at zero, the quarter share and the neutrino defect share.
@phys The conformal cone cosine and solid fractions and the pair-weight response are the cone readouts of the hadronic shell. The partition to one, the square defect, the unique maximum at the neutrino defect share and the positivity window hold symbolically.
@proof op("coneCos")(eps) + op("coneSolidFrac")(eps) = 1 ; 1/4 - op("wPair")(eps) = (4 eps - 1/2)^2 | [D.HD.1.2]
@proof op("wPair")(eps) <= 1/4 ; (op("wPair")(eps) = 1/4 <=> eps = op("deltaNu")) | [D.HD.1.2, D.QB.1.1]
@proof op("wPair")(1/4 - eps) = op("wPair")(eps) ; 0 < op("wPair")(eps) <=> (0 < eps and eps < 1/4) | [D.HD.1.2]
@decl Qubiticks.HD1.hd1_T3

## T.HD.1.4 - the C3 colour-octet split and the Cartan polynomial

@block T.HD.1.4 | C3 Colour-Octet Split and the Cartan Polynomial | Theorem | Math
@stmt op("ad")(op("permC3"), op("gm8")(0)) = op("gm8")(5) and op("ad")(op("permC3"), op("gm8")(5)) = op("gm8")(3) and op("ad")(op("permC3"), op("gm8")(3)) = op("gm8")(0) ; op("ad")(op("permC3"), op("gm8")(1)) = op("gm8")(6) and op("ad")(op("permC3"), op("gm8")(6)) = -op("gm8")(4) and op("ad")(op("permC3"), -op("gm8")(4)) = op("gm8")(1) ; op("ad")(op("permC3"), op("gm8")(2)) = -(1/2) op("gm8")(2) + (1/2) op("gm8")(7) and op("ad")(op("permC3"), op("gm8")(7)) = -(3/2) op("gm8")(2) - (1/2) op("gm8")(7) ; op("sym3Col") = op("circ")(0, 1) and op("skew3Col") = op("circ")(0, i) and op("ad")(op("permC3"), op("sym3Col")) = op("sym3Col") and op("ad")(op("permC3"), op("skew3Col")) = op("skew3Col") ; tr(op("cartanC3Mat")) = -1 and det(op("cartanC3Mat")) = 1 and (forall r : bb(Q) ; det(r op("I")_2 - op("cartanC3Mat")) = r^2 + r + 1) ; 2 + 3 + 3 = op("su3Dim")
@basis D.HD.1.3, D.LP.2.1, D.BO.0.1, D.BO.0.4, D.BT.3.3
@math The C3 adjoint action cycles the three symmetric off-diagonal colour directions, cycles the three skew directions up to an overall sign, and mixes the Cartan pair by the exact two-by-two matrix with trace minus one and determinant one whose characteristic polynomial is r squared plus r plus one. The symmetric and skew combinations are the two fixed circulant directions, and the dimension count two plus three plus three is the colour adjoint dimension.
@phys The C3 adjoint moves of the eight Gell-Mann directions, the two fixed circulant combinations, and the Cartan two-by-two matrix of the C3 adjoint action are the colour-octet readouts of the hadronic shell. The trace minus one, determinant one and characteristic polynomial r squared plus r plus one hold symbolically.
@proof op("ad")(op("permC3"), op("gm8")(0)) = op("gm8")(5) ; op("ad")(op("permC3"), op("gm8")(5)) = op("gm8")(3) ; op("ad")(op("permC3"), op("gm8")(3)) = op("gm8")(0) | [D.HD.1.3]
@proof op("ad")(op("permC3"), op("gm8")(1)) = op("gm8")(6) ; op("ad")(op("permC3"), op("gm8")(6)) = -op("gm8")(4) | [D.HD.1.3, D.LP.2.1]
@proof op("ad")(op("permC3"), op("gm8")(2)) = -(1/2) op("gm8")(2) + (1/2) op("gm8")(7) ; op("ad")(op("permC3"), op("gm8")(7)) = -(3/2) op("gm8")(2) - (1/2) op("gm8")(7) | [D.HD.1.3, D.LP.2.1]
@proof tr(op("cartanC3Mat")) = -1 ; det(op("cartanC3Mat")) = 1 ; forall r in bb(Q) : det(r I_2 - op("cartanC3Mat")) = r^2 + r + 1 | [D.HD.1.3, D.LP.2.1]
@proof 2 + 3 + 3 = op("su3Dim") | [D.BO.0.1]
@decl Qubiticks.HD1.hd1_T4

## T.HD.1.5 - the coupled twelve-boson gauge Gram operator

@block T.HD.1.5 | Coupled Twelve-Boson Gauge Gram Operator | Theorem | Math
@stmt (forall mu, g, g' : bb(Q), a, b : [4] ; op("gauge12Gram")(mu, g, g', a, b) = op("ewGram")(mu, g, g', a, b)) and (forall mu, g, g' : bb(Q), a, b : [12] ; 4 <= a or 4 <= b ==> op("gauge12Gram")(mu, g, g', a, b) = 0) and (forall mu, g, g' : bb(Q), a : [12] ; op("matVec12")(op("gauge12Gram")(mu, g, g'), op("photon12")(g, g'), a) = 0 and op("matVec12")(op("gauge12Gram")(mu, g, g'), op("zBoson12")(g, g'), a) = op("mZSq")(mu, g, g') op("zBoson12")(g, g', a)) and (forall mu, g, g' : bb(Q), k : [8], a : [12] ; op("matVec12")(op("gauge12Gram")(mu, g, g'), op("gluon12")(k), a) = 0) and 1 + op("su3Dim") = 9 and 9 + 3 = 12
@basis D.HD.1.3, D.BO.0.1, D.BO.0.4, D.BT.3.3
@math The twelve-boson gauge Gram matrix restricts to the four-by-four electroweak Gram matrix on the first four slots and vanishes on every colour slot. The photon is annihilated, the neutral vector is an eigenvector with the neutral mass square, and every one of the eight gluon directions is annihilated; one plus the colour adjoint is nine and nine plus three is twelve.
@phys The coupled five-slot vacuum with its electroweak doublet and colour singlet, and the twelve-boson Gram matrix that restricts to the electroweak Gram matrix and vanishes on the colour slots are the gauge-Gram readouts of the hadronic shell. The massless photon kernel, the eight massless gluon directions and the massive neutral vector spectrum hold symbolically.
@proof forall mu, g, g' in bb(Q), a, b in [4] : op("gauge12Gram")(mu, g, g', a, b) = op("ewGram")(mu, g, g', a, b) | [D.HD.1.3]
@proof forall mu, g, g' in bb(Q), a in [12] : op("matVec12")(op("gauge12Gram")(mu, g, g'), op("photon12")(g, g'), a) = 0 ; op("matVec12")(op("gauge12Gram")(mu, g, g'), op("zBoson12")(g, g'), a) = op("mZSq")(mu, g, g') op("zBoson12")(g, g', a) | [D.BO.0.1]
@proof forall mu, g, g' in bb(Q), k in [8], a in [12] : op("matVec12")(op("gauge12Gram")(mu, g, g'), op("gluon12")(k), a) = 0 | [D.BO.0.4]
@proof 1 + op("su3Dim") = 9 ; 9 + 3 = 12 | [D.BO.0.1]
@decl Qubiticks.HD1.hd1_T5
-/

end HD1

end Qubiticks
