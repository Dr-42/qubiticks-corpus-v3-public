import Qubiticks.Era0.Strata1_Qubitic.QB1_Metric_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.1 — SEALING SPEC.

The full ten-component metric built from the ten swap-symmetric generators of
QB.0, its determinant and Lorentzian signature, the exact polynomial linearized
Einstein operator on polynomial jet data, the translation-rotation off-pole
theorem and the single dimensionless action calibration lock.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks
namespace QB1

/-! ## Full ten-component metric -/

/-- A rational four-by-four matrix. -/
abbrev RMat4 := Fin 4 → Fin 4 → RatV3

/-- A rational three-by-three matrix. -/
abbrev RMat3 := Fin 3 → Fin 3 → RatV3

/-- The symmetric three-by-three index pair encoded as the six components of q:
three diagonal entries first, then the three off-diagonal pairs. -/
def qComp (i j : Fin 3) : Fin 6 :=
  if i = j then ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then ⟨3, by decide⟩
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then ⟨4, by decide⟩
  else ⟨5, by decide⟩

/-- One entry of the spatial block: the scalar background a00 on the diagonal plus
the symmetric three-by-three perturbation q. -/
def spatialEntry (a00 : RatV3) (q : Fin 6 → RatV3) (i j : Fin 3) : RatV3 :=
  qAdd (if i = j then a00 else qZero) (q (qComp i j))

/-- The spatial three-by-three block of the ten-component metric. -/
def spatialBlock (a00 : RatV3) (q : Fin 6 → RatV3) : RMat3 :=
  fun i j => spatialEntry a00 q i j

/-- The full ten-component symmetric rational metric: time-time entry minus a00,
shifts w, and spatial block a00 times the identity plus q. -/
def gBar (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3) : RMat4 :=
  fun i j =>
    if h0 : i.val = 0 then
      if hj : j.val = 0 then qNeg a00
      else w ⟨j.val - 1, by omega⟩
    else
      if hj : j.val = 0 then w ⟨i.val - 1, by omega⟩
      else spatialEntry a00 q ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

/-- The conformal rescaling of a rational matrix by the scalar factor. -/
def rmScale (c : RatV3) (A : RMat4) : RMat4 := fun i j => qMul c (A i j)

/-- The full emergent metric: the conformal factor omegaSq(eps) times gBar. -/
def gMetric (eps a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3) : RMat4 :=
  rmScale (omegaSq eps) (gBar a00 q w)

/-- The trace of the spatial perturbation. -/
def spatialTrace (q : Fin 6 → RatV3) : RatV3 :=
  qAdd (q 0) (qAdd (q 1) (q 2))

/-- The first traceless shear diagonal component. -/
def hhat0 (q : Fin 6 → RatV3) : RatV3 :=
  qSub (q 0) (qMul qThird (spatialTrace q))

/-- The second traceless shear diagonal component. -/
def hhat1 (q : Fin 6 → RatV3) : RatV3 :=
  qSub (q 1) (qMul qThird (spatialTrace q))

/-- The third traceless shear diagonal component. -/
def hhat2 (q : Fin 6 → RatV3) : RatV3 :=
  qSub (q 2) (qMul qThird (spatialTrace q))

/-- The trace of the traceless shear ansatz: it vanishes identically. -/
def hhatTrace (q : Fin 6 → RatV3) : RatV3 :=
  qAdd (hhat0 q) (qAdd (hhat1 q) (hhat2 q))

/-! ## Determinants, adjugates and the positive-definite predicate -/

/-- The determinant of a rational three-by-three matrix. -/
def det3 (A : RMat3) : RatV3 :=
  qAdd (qMul (A 0 0) (qSub (qMul (A 1 1) (A 2 2)) (qMul (A 1 2) (A 2 1))))
    (qAdd (qNeg (qMul (A 0 1) (qSub (qMul (A 1 0) (A 2 2)) (qMul (A 1 2) (A 2 0)))))
      (qMul (A 0 2) (qSub (qMul (A 1 0) (A 2 1)) (qMul (A 1 1) (A 2 0)))))

/-- The adjugate (transposed cofactor matrix) of a rational three-by-three matrix. -/
def adj3 (A : RMat3) : RMat3 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then qSub (qMul (A 1 1) (A 2 2)) (qMul (A 1 2) (A 2 1))
    else if i.val = 0 ∧ j.val = 1 then qNeg (qSub (qMul (A 0 1) (A 2 2)) (qMul (A 0 2) (A 2 1)))
    else if i.val = 0 ∧ j.val = 2 then qSub (qMul (A 0 1) (A 1 2)) (qMul (A 0 2) (A 1 1))
    else if i.val = 1 ∧ j.val = 0 then qNeg (qSub (qMul (A 1 0) (A 2 2)) (qMul (A 1 2) (A 2 0)))
    else if i.val = 1 ∧ j.val = 1 then qSub (qMul (A 0 0) (A 2 2)) (qMul (A 0 2) (A 2 0))
    else if i.val = 1 ∧ j.val = 2 then qNeg (qSub (qMul (A 0 0) (A 1 2)) (qMul (A 0 2) (A 1 0)))
    else if i.val = 2 ∧ j.val = 0 then qSub (qMul (A 1 0) (A 2 1)) (qMul (A 1 1) (A 2 0))
    else if i.val = 2 ∧ j.val = 1 then qNeg (qSub (qMul (A 0 0) (A 2 1)) (qMul (A 0 1) (A 2 0)))
    else qSub (qMul (A 0 0) (A 1 1)) (qMul (A 0 1) (A 1 0))

/-- The copy of a three-by-three minor after deleting the zeroth row and column j. -/
def minor4 (M : RMat4) (j : Fin 4) : RMat3 :=
  fun i k =>
    let row : Fin 4 := ⟨i.val + 1, by omega⟩
    let col : Fin 4 := if h : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
    M row col

/-- The four-by-four Laplace determinant along the first row. -/
def det4 (M : RMat4) : RatV3 :=
  qAdd (qMul (M 0 0) (det3 (minor4 M 0)))
    (qAdd (qNeg (qMul (M 0 1) (det3 (minor4 M 1))))
      (qAdd (qMul (M 0 2) (det3 (minor4 M 2)))
        (qNeg (qMul (M 0 3) (det3 (minor4 M 3))))))

/-- The determinant of the ten-component metric shape. -/
def detBar (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3) : RatV3 :=
  det4 (gBar a00 q w)

/-- The explicit sum over the three spatial indices. -/
def sum3 (f : Fin 3 → RatV3) : RatV3 :=
  qAdd (f 0) (qAdd (f 1) (f 2))

/-- The sum of three products. -/
def dot3 (v x : Fin 3 → RatV3) : RatV3 :=
  sum3 (fun i => qMul (v i) (x i))

/-- Matrix-vector product in three dimensions. -/
def matVec3 (A : RMat3) (v : Fin 3 → RatV3) : Fin 3 → RatV3 :=
  fun i => sum3 (fun j => qMul (A i j) (v j))

/-- The quadratic form of a three-by-three rational matrix. -/
def quad3 (A : RMat3) (v : Fin 3 → RatV3) : RatV3 :=
  dot3 v (matVec3 A v)

/-- The inverse of a three-by-three rational matrix, with the nonzero determinant
supplied explicitly. -/
def inv3 (G : RMat3) (h : (det3 G).num ≠ 0) : RMat3 :=
  fun i j => qMul (qInv (det3 G) h) (adj3 G i j)

/-- The rational positive-definite data used by the signature theorem: positive
determinant and nonnegative adjugate quadratic form. -/
structure PositiveDefinite3 (G : RMat3) : Prop where
  det_pos : qLt qZero (det3 G)
  adj_quad_nonneg : ∀ b : Fin 3 → RatV3, qLe qZero (quad3 (adj3 G) b)

/-! ## Linearized Einstein operator on jet data -/

/-- A four-index second-derivative jet tensor: the derivative of the metric
perturbation in its first two indices and the field indices in its last two. -/
abbrev Tensor4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → RatV3

/-- A fully symmetric third-derivative jet sum over the six permutations of the
three derivative indices. -/
def sym3 (T : Tensor4) (a b c d : Fin 4) : RatV3 :=
  qAdd (T a b c d)
    (qAdd (T a c b d)
      (qAdd (T b a c d)
        (qAdd (T b c a d)
          (qAdd (T c a b d) (T c b a d)))))

/-- The second-derivative shift induced by a linearized diffeomorphism
h_{mu nu} -> h_{mu nu} + d_mu xi_nu + d_nu xi_mu. -/
def gaugeShiftTensor (T : Tensor4) (a b mu nu : Fin 4) : RatV3 :=
  qAdd (sym3 T a b mu nu) (sym3 T a b nu mu)

/-- The full metric with a diffeomorphism gauge shift included. -/
def gaugeShift (h T : Tensor4) : Tensor4 :=
  fun a b mu nu => qAdd (h a b mu nu) (gaugeShiftTensor T a b mu nu)

/-- The explicit sum over the four index values. -/
def sum4 (f : Fin 4 → RatV3) : RatV3 :=
  qAdd (f 0) (qAdd (f 1) (qAdd (f 2) (f 3)))

/-- The diagonal Minkowski metric entry eta_{mu nu}. -/
def etaMat (mu nu : Fin 4) : RatV3 :=
  if mu = nu then etaDiag mu else qZero

/-- The d'Alembertian of the perturbation. -/
def boxH (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  sum4 (fun a => sum4 (fun b => qMul (etaMat a b) (h a b mu nu)))

/-- The mixed second derivative of the trace. -/
def ddTrace (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  sum4 (fun l => qMul (etaDiag l) (h mu nu l l))

/-- The derivative contracted on the first field index. -/
def dmuDivH (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  sum4 (fun l => qMul (etaDiag l) (h mu l nu l))

/-- The derivative contracted on the second field index. -/
def dnuDivH (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  sum4 (fun l => qMul (etaDiag l) (h nu l mu l))

/-- The trace of the jet at fixed derivative indices. -/
def traceField (h : Tensor4) (a b : Fin 4) : RatV3 :=
  sum4 (fun l => qMul (etaDiag l) (h a b l l))

/-- The d'Alembertian of the trace. -/
def boxTrace (h : Tensor4) : RatV3 :=
  sum4 (fun a => sum4 (fun b => qMul (etaMat a b) (traceField h a b)))

/-- The double divergence of the perturbation. -/
def divDivH (h : Tensor4) : RatV3 :=
  sum4 (fun l => sum4 (fun s => qMul (etaDiag l) (qMul (etaDiag s) (h l s l s))))

/-- The integer-coefficient core of the linearized Einstein operator. -/
def linEinsteinCore (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  qAdd (qNeg (boxH h mu nu))
    (qAdd (qNeg (ddTrace h mu nu))
      (qAdd (dmuDivH h mu nu)
        (qAdd (dnuDivH h mu nu)
          (qMul (etaMat mu nu) (qSub (boxTrace h) (divDivH h))))))

/-- The exact polynomial linearized Einstein operator on jet data. -/
def linEinstein (h : Tensor4) (mu nu : Fin 4) : RatV3 :=
  qMul qHalf (linEinsteinCore h mu nu)

/-! ## Statement wrappers -/

/-- The full metric signature: the traceless shear trace vanishes, the block
determinant is the Schur determinant, it is negative on positive-definite spatial
blocks, and the diagonal reduction is the conformal diagonal. -/
def T_QB_1_1_full_signature_stmt : Prop :=
  (∀ q : Fin 6 → RatV3, qEq (hhatTrace q) qZero) ∧
  (∀ (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3),
    qEq (detBar a00 q w)
      (qSub (qMul (qNeg a00) (det3 (spatialBlock a00 q)))
        (quad3 (adj3 (spatialBlock a00 q)) w))) ∧
  (∀ (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3),
    ∀ (h : (det3 (spatialBlock a00 q)).num ≠ 0),
      qEq (detBar a00 q w)
        (qMul (det3 (spatialBlock a00 q))
          (qSub (qNeg a00) (quad3 (inv3 (spatialBlock a00 q) h) w)))) ∧
  (∀ (a00 : RatV3) (q : Fin 6 → RatV3) (w : Fin 3 → RatV3),
    qLt qZero a00 → PositiveDefinite3 (spatialBlock a00 q) →
      qLt (detBar a00 q w) qZero) ∧
  (∀ (eps : RatV3) (mu : Fin 4),
    qEq (gMetric eps qOne (fun _ => qZero) (fun _ => qZero) mu mu) (metricDiag eps mu) ∧
    (∀ nu : Fin 4, nu ≠ mu →
      qEq (gMetric eps qOne (fun _ => qZero) (fun _ => qZero) mu nu) qZero))

/-- The linearized Einstein operator vanishes on every pure diffeomorphism jet. -/
def T_QB_1_1_lin_einstein_gauge_stmt : Prop :=
  ∀ (h T : Tensor4) (mu nu : Fin 4),
    qEq (linEinstein (gaugeShift h T) mu nu) (linEinstein h mu nu)

/-! ## Spin-two polarisations on the traceless spatial shear space -/

/-- The five independent components of a traceless symmetric spatial shear:
(q_00, q_11, q_01, q_02, q_12); the third diagonal is minus their sum. -/
abbrev Shear5 := Fin 5 → RatV3

/-- The embedding of the five shear components into the six symmetric spatial
perturbation components with vanishing spatial trace. -/
def shear5ToQ (s : Shear5) : Fin 6 → RatV3 :=
  fun i =>
    if i.val = 0 then s 0
    else if i.val = 1 then s 1
    else if i.val = 2 then qNeg (qAdd (s 0) (s 1))
    else if i.val = 3 then s 2
    else if i.val = 4 then s 3
    else s 4

/-- Two thirds as an exact rational share. -/
def qSpin2TwoThirds : RatV3 := ⟨2, 3, by decide⟩

/-- The canonical spatial wavevector k = (0, 0, 1). -/
def spin2Wavevector (i : Fin 3) : RatV3 := if i.val = 2 then qOne else qZero

/-- The diagonal part of the linearized spatial diffeomorphism symbol
k_i ξ_i + k_i ξ_i - (2/3) (k · ξ). -/
def spatialGaugeDiag (k ξ : Fin 3 → RatV3) (i : Fin 3) : RatV3 :=
  qSub (qMul qTwo (qMul (k i) (ξ i)))
    (qMul qSpin2TwoThirds
      (qAdd (qMul (k 0) (ξ 0))
        (qAdd (qMul (k 1) (ξ 1)) (qMul (k 2) (ξ 2)))))

/-- The linearized spatial diffeomorphism symbol
ξ ↦ ∂_i ξ_j + ∂_j ξ_i - (2/3) δ_ij ∂_k ξ_k on the six symmetric spatial
perturbation components. -/
def spatialGaugeShear (k ξ : Fin 3 → RatV3) : Fin 6 → RatV3 :=
  fun i =>
    if i.val = 0 then spatialGaugeDiag k ξ 0
    else if i.val = 1 then spatialGaugeDiag k ξ 1
    else if i.val = 2 then spatialGaugeDiag k ξ 2
    else if i.val = 3 then qAdd (qMul (k 0) (ξ 1)) (qMul (k 1) (ξ 0))
    else if i.val = 4 then qAdd (qMul (k 0) (ξ 2)) (qMul (k 2) (ξ 0))
    else qAdd (qMul (k 1) (ξ 2)) (qMul (k 2) (ξ 1))

/-- The five-by-three matrix of the spatial diffeomorphism symbol at k =
(0, 0, 1), in the traceless shear basis. -/
def spin2GaugeMatrix (r : Fin 5) (c : Fin 3) : RatV3 :=
  if c.val = 0 then (if r.val = 3 then qOne else qZero)
  else if c.val = 1 then (if r.val = 4 then qOne else qZero)
  else (if (r.val = 0 ∨ r.val = 1) then qNeg qSpin2TwoThirds else qZero)

/-- The gauge map in the five-dimensional shear coordinates. -/
def spin2Gauge5 (ξ : Fin 3 → RatV3) : Shear5 :=
  fun r => sum3 (fun c => qMul (spin2GaugeMatrix r c) (ξ c))

/-- The row selection of the three-by-three minor of the gauge matrix on rows
0, 3, 4 and columns 0, 1, 2. -/
def spin2MinorRow (i : Fin 3) : Fin 5 :=
  if i.val = 0 then 0 else if i.val = 1 then 3 else 4

/-- The three-by-three minor certifying rank three. -/
def spin2Minor : RMat3 := fun i j => spin2GaugeMatrix (spin2MinorRow i) j

/-- The plus transverse-traceless polarisation in the shear basis. -/
def ttPlus5 : Shear5 :=
  fun i => if i.val = 0 then qOne else if i.val = 1 then qNeg qOne else qZero

/-- The cross transverse-traceless polarisation in the shear basis. -/
def ttCross5 : Shear5 :=
  fun i => if i.val = 2 then qOne else qZero

/-- The transverse-traceless conditions at k = (0, 0, 1): q_00 + q_11 = 0 and
the two transverse conditions q_02 = q_12 = 0. -/
def spin2TT (s : Shear5) : Prop :=
  qEq (qAdd (s 0) (s 1)) qZero ∧ qEq (s 3) qZero ∧ qEq (s 4) qZero

/-- The massless spin-two polarisation count, done on the perturbation space:
the linearized spatial diffeomorphism symbol maps the three-component shift
space injectively into the five-dimensional traceless shear space (a nonzero
three-by-three minor certifies rank three), every traceless shear decomposes
into a gauge image plus a transverse-traceless part, and the transverse-traceless
part is exactly the two-dimensional span of the plus and cross polarisations. -/
def T_QB_1_1_spin2_polarization_stmt : Prop :=
  (∀ s : Shear5, qEq (spatialTrace (shear5ToQ s)) qZero) ∧
  (∀ ξ : Fin 3 → RatV3,
    qEq (spatialTrace (spatialGaugeShear spin2Wavevector ξ)) qZero) ∧
  (∀ ξ : Fin 3 → RatV3, ∀ i : Fin 6,
    qEq (shear5ToQ (spin2Gauge5 ξ) i)
      (spatialGaugeShear spin2Wavevector ξ i)) ∧
  (¬ qEq (det3 spin2Minor) qZero) ∧
  (∀ ξ : Fin 3 → RatV3,
    (∀ r : Fin 5, qEq (spin2Gauge5 ξ r) qZero) →
      ∀ i : Fin 3, qEq (ξ i) qZero) ∧
  (∀ s : Shear5,
    ∃ (ξ : Fin 3 → RatV3) (t : Shear5),
      (∀ r : Fin 5, qEq (s r) (qAdd (spin2Gauge5 ξ r) (t r))) ∧ spin2TT t) ∧
  (∀ t : Shear5,
    spin2TT t ↔
      ∃ (a b : RatV3), ∀ r : Fin 5,
        qEq (t r) (qAdd (qMul a (ttPlus5 r)) (qMul b (ttCross5 r))))

/-- The translation-rotation off-pole theorem: the signature direction fails to
commute with the rotation and twist ladder, the summed bracket is twice the
signature direction, and the two exact incommensurability statements of the
Bitic and Qubitic calibration tiers hold. -/
def T_QB_1_1_offpole_stmt : Prop :=
  (∀ i : Fin 3,
    ¬ mEq (QB0.u4Bracket QB0.Sigma_op (QB0.J i)) (mZero 4) ∧
    ¬ mEq (QB0.u4Bracket QB0.Sigma_op (QB0.K i)) (mZero 4) ∧
    mEq (QB0.u4Bracket QB0.Sigma_op (QB0.J i))
      (mScale (gOfRat qFour) (QB0.K i)) ∧
    mEq (QB0.u4Bracket QB0.Sigma_op (QB0.K i))
      (mScale (gOfRat (qNeg qFour)) (QB0.J i))) ∧
  mEq (mAdd (QB0.u4Bracket (QB0.J 0) (QB0.K 0))
      (mAdd (QB0.u4Bracket (QB0.J 1) (QB0.K 1))
        (QB0.u4Bracket (QB0.J 2) (QB0.K 2))))
    (mScale (gOfRat qTwo) QB0.Sigma_op) ∧
  ¬ mEq (mScale (gOfRat qTwo) QB0.Sigma_op) (mZero 4) ∧
  T_BT_3_1_log2_irrational_stmt ∧
  T_QB_1_1_bracket_stmt

/-- The single dimensionless translation-to-rotation calibration lock: the action
constant is twice the logarithm of three, its ratio to four pi is measured by the
minimum-uncertainty equivalence, and the angle lies between seventeen and
eighteen hundredths of twice pi. -/
structure TranslationRotationLock : Prop where
  h_act_eq : cEq hActionCut (cAdd ln3Cut ln3Cut)
  minunc_equiv : ∀ u : Cut, IsReal u →
    (minUncRel u ↔ cEq (cMul twoPiCut u) ln3Cut)
  angle_low : cLt (cMul (ofRat q17c) twoPiCut) ln3Cut
  angle_high : cLt ln3Cut (cMul (ofRat q18c) twoPiCut)

/-- The statement wrapper of the calibration lock. -/
def T_QB_1_1_action_lock_stmt : Prop := TranslationRotationLock

end QB1
end Qubiticks
