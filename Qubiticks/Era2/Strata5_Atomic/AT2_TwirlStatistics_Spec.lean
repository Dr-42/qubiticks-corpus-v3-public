import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP1_Chirality_Spec

/-!
Era 2 - Strata 5 (Atomic) - AT.2 - SPEC (definitions and statements).

Binary tetrahedral 2T twirl on C4, the bit-volume conjugate, the n-site
spin Casimir and the spin-statistics / Pauli-exclusion layer.

All arithmetic is exact over RatV3 and GaussianRat.  Every statement ending in
_stmt is proved in AT2_TwirlStatistics_Proofs (possibly through the auxiliary
AT2_TwirlStatistics_* modules).
-/

set_option maxHeartbeats 8000000

namespace Qubiticks

namespace AT2

/-! ### Exact rational constants -/

def qTwentyFourth : RatV3 := ⟨1, 24, by decide⟩
def qThreeQuarters : RatV3 := ⟨3, 4, by decide⟩
def qNineHalves : RatV3 := ⟨9, 2, by decide⟩
def qThreeHalves : RatV3 := ⟨3, 2, by decide⟩

def gTwentyFourth : GaussianRat := (qTwentyFourth, qZero)
def gThreeQuarters : GaussianRat := (qThreeQuarters, qZero)
def gNineHalves : GaussianRat := (qNineHalves, qZero)
def gThreeHalves : GaussianRat := (qThreeHalves, qZero)

/-! ### The 24 elements of the binary tetrahedral group 2T -/

/-- The first quaternion unit i sigma1. -/
def quatI : Mat2 := mScale gI sigma1

/-- The second quaternion unit i sigma2. -/
def quatJ : Mat2 := mScale gI sigma2

/-- The third quaternion unit i sigma3. -/
def quatK : Mat2 := mScale gI sigma3

/-- A sign as a Gaussian rational: one or minus one. -/
def signG (s : Int) : GaussianRat := if s = 1 then gOne else gNeg gOne

/-- The half-integral quaternion (±1 ± i ± j ± k)/2 from four signs. -/
def halfElemSigns (s0 s1 s2 s3 : Int) : Mat2 :=
  mScale gHalf
    (mAdd (mScale (signG s0) I2)
      (mAdd (mScale (signG s1) quatI)
        (mAdd (mScale (signG s2) quatJ) (mScale (signG s3) quatK))))

/-- One of the eight integral units: ±1, ±i sigma1, ±i sigma2, ±i sigma3. -/
def unitElem (u : Nat) : Mat2 :=
  if u = 0 then I2
  else if u = 1 then mNeg I2
  else if u = 2 then quatI
  else if u = 3 then mNeg quatI
  else if u = 4 then quatJ
  else if u = 5 then mNeg quatJ
  else if u = 6 then quatK
  else mNeg quatK

/-- The sign of bit j of the natural m. -/
def bitSign (m j : Nat) : Int :=
  if (m / (2 ^ j)) % 2 = 0 then (1 : Int) else (-1 : Int)

/-- One of the sixteen half-integral Hurwitz units, read from four bits. -/
def halfElem (m : Nat) : Mat2 :=
  halfElemSigns (bitSign m 0) (bitSign m 1) (bitSign m 2) (bitSign m 3)

/-- The 24 elements of 2T subset SU(2), indexed by Fin 24. -/
def twoTVal (k : Fin 24) : Mat2 :=
  if k.val < 8 then unitElem k.val else halfElem (k.val - 8)

/-- The same 24 elements as a list. -/
def twoTList : List Mat2 := (List.finRange 24).map twoTVal

/-- The tensor square U ⊗ U of a 2x2 matrix as a 4x4 matrix. -/
def tensorSq (U : Mat2) : Mat4 := kron U U

/-- The conjugation of a 4x4 matrix by U ⊗ U. -/
def ad2T (U : Mat2) (rho : Mat4) : Mat4 :=
  mMul (mMul (tensorSq U) rho) (dagger (tensorSq U))

/-- The exact finite 2T twirl: the average over the 24 elements of 2T. -/
def twirl2T (rho : Mat4) : Mat4 :=
  mScale gTwentyFourth (mSum 4 (twoTList.map (fun U => ad2T U rho)))

/-- The Bool test: is the product of elements i and j equal to element k? -/
def isProdIdx (i j k : Fin 24) : Bool :=
  QB0.mEqB (mMul (twoTVal i) (twoTVal j)) (twoTVal k)

/-- Search downwards for a witness index of a product. -/
def findIdxFrom (i j : Fin 24) : Nat -> Option (Fin 24)
  | 0 => none
  | n + 1 =>
      if h : n < 24 then
        if isProdIdx i j ⟨n, h⟩ then some ⟨n, h⟩ else findIdxFrom i j n
      else findIdxFrom i j n

/-- The index of the product of two 2T elements (defaulting to zero when absent). -/
def mulIdx (i j : Fin 24) : Fin 24 :=
  match findIdxFrom i j 24 with
  | some k => k
  | none => 0

/-! ### Projectors, commutant and bit volume -/

/-- The symmetric projector P_R = (I4 + S_mat)/2. -/
abbrev PR : Mat4 := PiR

/-- The antisymmetric projector P_V = (I4 - S_mat)/2. -/
abbrev PV : Mat4 := PiV

/-- The commutant condition: X commutes with every U ⊗ U for U in 2T. -/
def commutes2T (X : Mat4) : Prop :=
  ∀ k : Fin 24,
    mEq (mMul (tensorSq (twoTVal k)) X) (mMul X (tensorSq (twoTVal k)))

/-- The span of the two projectors P_R and P_V over GaussianRat. -/
def spanPV (X : Mat4) : Prop :=
  ∃ a b : GaussianRat, mEq X (mAdd (mScale a PR) (mScale b PV))

/-- The bit-volume conjugate b(rho) = Tr(P_R rho). -/
def bVolume (rho : Mat4) : GaussianRat := tr4 (mMul PR rho)

/-! ### n-site Casimir data, n = 2 and n = 3 -/

/-- The total spin operator on two qubits, a = 0,1,2. -/
def spinTot2 (a : Fin 3) : Mat4 :=
  mScale gHalf (mAdd (P (QB0.succ3 a) 0) (P 0 (QB0.succ3 a)))

/-- The total spin squared on two qubits. -/
def spinSq2 : Mat4 :=
  mAdd (mMul (spinTot2 0) (spinTot2 0))
    (mAdd (mMul (spinTot2 1) (spinTot2 1)) (mMul (spinTot2 2) (spinTot2 2)))

/-- Eight-dimensional matrices over GaussianRat. -/
abbrev Mat8 := GMat 8

/-- The identity of the three-qubit algebra. -/
def I8 : Mat8 := mOne 8

/-- The bit p of an eight-dimensional index (p = 0 is the highest bit). -/
def bit8 (i : Fin 8) (p : Fin 3) : Fin 2 :=
  ⟨(i.val / (2 ^ (2 - p.val))) % 2, Nat.mod_lt _ (by decide)⟩

/-- Equality of bit q of two indices, as a Bool. -/
def bitEq (i j : Fin 8) (q : Fin 3) : Bool := decide (bit8 i q = bit8 j q)

/-- Equality of the two bits different from p. -/
def otherBitsEq (i j : Fin 8) (p : Fin 3) : Bool :=
  if p.val = 0 then bitEq i j 1 && bitEq i j 2
  else if p.val = 1 then bitEq i j 0 && bitEq i j 2
  else bitEq i j 0 && bitEq i j 1

/-- A single-qubit operator A placed at site p of three qubits. -/
def siteMat8 (p : Fin 3) (A : Mat2) : Mat8 :=
  fun i j => if otherBitsEq i j p then A (bit8 i p) (bit8 j p) else gZero

/-- The total spin operator on three qubits. -/
def spinTot3 (a : Fin 3) : Mat8 :=
  mScale gHalf
    (mSum 8
      [siteMat8 0 (sigma (QB0.succ3 a)),
       siteMat8 1 (sigma (QB0.succ3 a)),
       siteMat8 2 (sigma (QB0.succ3 a))])

/-- The total spin squared on three qubits. -/
def spinSq3 : Mat8 :=
  mAdd (mMul (spinTot3 0) (spinTot3 0))
    (mAdd (mMul (spinTot3 1) (spinTot3 1)) (mMul (spinTot3 2) (spinTot3 2)))

/-- The pair dot product sigma_i dot sigma_j for two sites. -/
def pairDot3 (p q : Fin 3) : Mat8 :=
  mSum 8
    [mMul (siteMat8 p (sigma 1)) (siteMat8 q (sigma 1)),
     mMul (siteMat8 p (sigma 2)) (siteMat8 q (sigma 2)),
     mMul (siteMat8 p (sigma 3)) (siteMat8 q (sigma 3))]

/-- The sum over all three pairs of the pair dot products. -/
def sigmaSum3 : Mat8 :=
  mSum 8 [pairDot3 0 1, pairDot3 0 2, pairDot3 1 2]

/-- Binomial coefficient by Pascal recursion. -/
def chooseNat : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- The n-th Catalan count, closed formula. -/
def catalan (n : Nat) : Nat := chooseNat (2 * n) n / (n + 1)

/-! ### Spin-statistics, exterior algebra and shells -/

/-- The exchange sign (-1)^k as an integer. -/
def epsNat : Nat -> Int
  | 0 => 1
  | k + 1 => -(epsNat k)

/-- The parity test k % 2 = 1 as a Bool. -/
def oddBool (k : Nat) : Bool := k % 2 == 1

/-- The number of odd windings among three. -/
def oddWindCount (k1 k2 k3 : Nat) : Nat :=
  (if oddBool k1 then 1 else 0) + (if oddBool k2 then 1 else 0) +
    (if oddBool k3 then 1 else 0)

/-- The meson exchange sign eps_M = (-1)^{d_P}. -/
def epsMeson (dP : Nat) : Int := epsNat dP

/-- The baryon exchange sign eps_B = (-1)^{k1+k2+k3}. -/
def epsBaryon (k1 k2 k3 : Nat) : Int := epsNat (k1 + k2 + k3)

/-- The spin read j = k/2 of a winding k. -/
def spinOfWinding (k : Nat) : RatV3 := ⟨(k : Int), 2, by decide⟩

/-- The dimension of the k-th exterior power of a d-dimensional carrier. -/
def wedgeDim (d k : Nat) : Nat := chooseNat d k

/-- Shell capacity cap(n) = 2 n^2. -/
def cap (n : Nat) : Nat := 2 * n * n

/-- The sum of the first n odd numbers, the shell degeneracy. -/
def sumOdd : Nat -> Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

/-! ### Drag phase and statistics flip -/

/-- The exact powers of i as Gaussian rationals. -/
def iPow (k : Nat) : GaussianRat :=
  if k % 4 = 0 then gOne
  else if k % 4 = 1 then gI
  else if k % 4 = 2 then gNeg gOne
  else gNeg gI

/-- A 2x2 diagonal matrix with entries a and b. -/
def diag2 (a b : GaussianRat) : Mat2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then a
    else if i.val = 1 ∧ j.val = 1 then b
    else gZero

/-- The drag operator D_drag(Theta) = diag(i^{+Theta}, i^{-Theta}). -/
def D_drag (Theta : Nat) : Mat2 := diag2 (iPow Theta) (gConj (iPow Theta))

/-- The exact inverse of D_drag(Theta). -/
def D_dragInv (Theta : Nat) : Mat2 := diag2 (gConj (iPow Theta)) (iPow Theta)

/-- The two chiral drag phases i^{+Theta} and i^{-Theta}. -/
def epsPlus (Theta : Nat) : GaussianRat := iPow Theta
def epsMinus (Theta : Nat) : GaussianRat := gConj (iPow Theta)

/-! ### Statements -/

/-- The index set has 24 elements and the 24 matrices are pairwise distinct. -/
def twoT_card_stmt : Prop :=
  twoTList.length = 24 ∧
    (∀ i j : Fin 24, mEq (twoTVal i) (twoTVal j) → i = j)

/-- Every element of 2T is unitary. -/
def twoT_unitary_stmt : Prop :=
  ∀ k : Fin 24, mEq (mMul (dagger (twoTVal k)) (twoTVal k)) I2

/-- 2T is closed under multiplication. -/
def twoT_closed_stmt : Prop :=
  ∀ i j : Fin 24, ∃ k : Fin 24, mEq (mMul (twoTVal i) (twoTVal j)) (twoTVal k)

/-- Every tensor square U ⊗ U is unitary. -/
def tensorSq_unitary_stmt : Prop :=
  ∀ k : Fin 24,
    mEq (mMul (dagger (tensorSq (twoTVal k))) (tensorSq (twoTVal k))) I4

/-- P_R and P_V are complementary orthogonal projectors of traces three and one. -/
def projectors_stmt : Prop :=
  mEq (mMul PR PR) PR ∧
  mEq (mMul PV PV) PV ∧
  mEq (mMul PR PV) (mZero 4) ∧
  mEq (mMul PV PR) (mZero 4) ∧
  mEq (mAdd PR PV) I4 ∧
  gEq (tr4 PR) (gOfRat qThree) ∧
  gEq (tr4 PV) (gOfRat qOne)

/-- The trace-orthogonality of the two projectors. -/
def projector_trace_orth_stmt : Prop :=
  gEq (tr4 (mMul PR PR)) (gOfRat qThree) ∧
  gEq (tr4 (mMul PV PV)) (gOfRat qOne) ∧
  gEq (tr4 (mMul PR PV)) gZero

/-- P_R expressed through the volume mode QB0.Sigma_op. -/
def PR_Sigma_stmt : Prop :=
  mEq PR (mAdd (mScale gThreeQuarters I4) (mScale gQuarter QB0.Sigma_op))

/-- The exact finite 2T twirl formula for every symbolic matrix rho. -/
def twirl2T_formula_stmt : Prop :=
  ∀ rho : Mat4,
    mEq (twirl2T rho)
      (mAdd
        (mScale (gMul gThird (tr4 (mMul PR rho))) PR)
        (mScale (tr4 (mMul PV rho)) PV))

/-- The 2T twirl is an idempotent superoperator. -/
def twirl2T_idempotent_stmt : Prop :=
  ∀ rho : Mat4, mEq (twirl2T (twirl2T rho)) (twirl2T rho)

/-- Every matrix in span{P_R, P_V} commutes with 2T. -/
def spanPV_commutes_stmt : Prop :=
  ∀ X : Mat4, spanPV X → commutes2T X

/-- Every matrix commuting with 2T lies in span{P_R, P_V}. -/
def commutes2T_span_stmt : Prop :=
  ∀ X : Mat4, commutes2T X → spanPV X

/-- The commutant of 2T is exactly the span of the two projectors. -/
def commutant_stmt : Prop :=
  ∀ X : Mat4, commutes2T X ↔ spanPV X

/-- The bit-volume conjugate through the volume mode. -/
def bitVolume_stmt : Prop :=
  ∀ rho : Mat4,
    gEq (bVolume rho)
      (gAdd (gMul gThreeQuarters (tr4 rho))
        (gMul gQuarter (tr4 (mMul QB0.Sigma_op rho))))

/-- The bit volume is invariant under the 2T twirl. -/
def bitVolume_invariant_stmt : Prop :=
  ∀ rho : Mat4, gEq (bVolume (twirl2T rho)) (bVolume rho)

/-- The two-site Casimir identity sum_{i<j} Sigma_(ij) = 2 S_tot^2 - 3 I4. -/
def casimir2_stmt : Prop :=
  mEq QB0.Sigma_op
    (mSub (mScale (gOfRat qTwo) spinSq2) (mScale (gOfRat qThree) I4))

/-- The three-site Casimir identity sum_{i<j} Sigma_(ij) = 2 S_tot^2 - (9/2) I8. -/
def casimir3_stmt : Prop :=
  mEq sigmaSum3
    (mSub (mScale (gOfRat qTwo) spinSq3) (mScale gNineHalves I8))

/-- The first six Catalan numbers C_1 through C_6. -/
def catalan_values_stmt : Prop :=
  catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧
    catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132

/-- The exchange sign is multiplicative across composites. -/
def eps_mul_stmt : Prop :=
  ∀ m n : Nat, epsNat (m + n) = epsNat m * epsNat n

/-- The meson sign depends only on d_P, and even d_P is bosonic. -/
def eps_meson_stmt : Prop :=
  ∀ k dP : Nat,
    epsMeson dP = epsNat dP ∧
    epsNat (2 * k + dP) = epsMeson dP ∧
    (dP = 0 → epsMeson dP = 1)

/-- The baryon sign is minus one iff an odd number of the three windings is odd. -/
def eps_baryon_stmt : Prop :=
  ∀ k1 k2 k3 : Nat,
    epsBaryon k1 k2 k3 = -1 ↔
      (oddWindCount k1 k2 k3 = 1 ∨ oddWindCount k1 k2 k3 = 3)

/-- The floor (1,1,1) has j = 3/2 and eps_B = -1. -/
def eps_baryon_floor_stmt : Prop :=
  epsBaryon 1 1 1 = -1 ∧ qEq (spinOfWinding (1 + 1 + 1)) qThreeHalves

/-- Exterior-algebra Pauli exclusion: exterior powers of dimensions 1 and 2 vanish. -/
def wedge_exclusion_stmt : Prop :=
  wedgeDim 1 2 = 0 ∧ wedgeDim 2 3 = 0 ∧ wedgeDim 3 3 = 1

/-- The shell capacity is cap(n) = 2 n^2. -/
def shell_capacity_stmt : Prop :=
  ∀ n : Nat, cap n = 2 * n * n

/-- The first n odd numbers sum to n^2. -/
def shell_sum_stmt : Prop :=
  ∀ n : Nat, sumOdd n = n * n

/-- D_drag is unitary and D_dragInv is its exact inverse. -/
def drag_inverse_stmt : Prop :=
  ∀ Theta : Nat,
    mEq (mMul (D_drag Theta) (D_dragInv Theta)) I2 ∧
    mEq (mMul (D_dragInv Theta) (D_drag Theta)) I2

/-- Chirality and omega conjugation both invert the drag operator. -/
def drag_flip_stmt : Prop :=
  ∀ Theta : Nat,
    mEq (mMul (mMul LP1.hatChi (D_drag Theta)) LP1.hatChi) (D_dragInv Theta) ∧
    mEq (mMul (mMul LP1.hatOmega (D_drag Theta)) LP1.hatOmega) (D_dragInv Theta)

/-- The statistics flip: eps_+ and eps_- differ iff Theta is odd. -/
def drag_statistics_flip_stmt : Prop :=
  ∀ Theta : Nat,
    (¬ gEq (epsPlus Theta) (epsMinus Theta)) ↔ Theta % 2 = 1


/-! ## D. the block cards -/

/-!
@block D.AT.2.1 | The Twenty-Four Elements of 2T, the Tensor Square and the Exact Twirl | Definition | Math
@type op("qTwentyFourth"), op("qThreeQuarters"), op("qNineHalves"), op("qThreeHalves") : bb(Q) ; op("gTwentyFourth"), op("gThreeQuarters"), op("gNineHalves"), op("gThreeHalves") : bb(Q)[i] ; op("quatI"), op("quatJ"), op("quatK") : op("Mat")(2) ; op("signG") : ZZ -> bb(Q)[i] ; op("halfElemSigns") : ZZ times ZZ times ZZ times ZZ -> op("Mat")(2) ; op("unitElem") : NN -> op("Mat")(2) ; op("bitSign") : NN times NN -> ZZ ; op("halfElem") : NN -> op("Mat")(2) ; op("twoTVal") : [24] -> op("Mat")(2) ; op("twoTList") : [op("Mat")(2)] ; op("tensorSq") : op("Mat")(2) -> op("Mat")(4) ; op("ad2T") : op("Mat")(2) times op("Mat")(4) -> op("Mat")(4) ; op("twirl2T") : op("Mat")(4) -> op("Mat")(4) ; op("isProdIdx") : [24] times [24] times [24] -> bb(B) ; op("findIdxFrom") : [24] times [24] times NN -> op("Option")([24]) ; op("mulIdx") : [24] times [24] -> [24]
@semantics op("qTwentyFourth") := 1/24 ; op("qThreeQuarters") := 3/4 ; op("qNineHalves") := 9/2 ; op("qThreeHalves") := 3/2 ; op("gTwentyFourth") := 1/24 ; op("gThreeQuarters") := 3/4 ; op("gNineHalves") := 9/2 ; op("gThreeHalves") := 3/2 ; op("quatI") := i sigma_1 ; op("quatJ") := i sigma_2 ; op("quatK") := i sigma_3 ; op("signG")(s) := 1 (s = 1) ; op("signG")(s) := -1 (else) ; op("halfElemSigns")(s_0, s_1, s_2, s_3) := (1/2)(op("signG")(s_0) 1 + op("signG")(s_1) op("quatI") + op("signG")(s_2) op("quatJ") + op("signG")(s_3) op("quatK")) ; op("unitElem")(0) := 1 ; op("unitElem")(1) := -1 ; op("unitElem")(2) := op("quatI") ; op("unitElem")(3) := -op("quatI") ; op("unitElem")(4) := op("quatJ") ; op("unitElem")(5) := -op("quatJ") ; op("unitElem")(6) := op("quatK") ; op("unitElem")(7) := -op("quatK") ; op("unitElem")(u) := 0 (else) ; op("bitSign")(m, j) := 1 (((m / 2^j) mod 2) = 0) ; op("bitSign")(m, j) := -1 (else) ; op("halfElem")(m) := op("halfElemSigns")(op("bitSign")(m, 0), op("bitSign")(m, 1), op("bitSign")(m, 2), op("bitSign")(m, 3)) ; op("twoTVal")(k) := op("unitElem")(k) (k < 8) ; op("twoTVal")(k) := op("halfElem")(k - 8) (else) ; op("twoTList") := [ op("twoTVal")(k) : k in [24] ] ; op("tensorSq")(U) := op("kron")(U, U) ; op("ad2T")(U, rho) := op("tensorSq")(U) rho op("tensorSq")(U)^dagger ; op("twirl2T")(rho) := (1/24) sum_(k = 0)^23 op("ad2T")(op("twoTVal")(k), rho) ; op("isProdIdx")(i, j, k) := 1 (op("twoTVal")(i) op("twoTVal")(j) = op("twoTVal")(k)) ; op("isProdIdx")(i, j, k) := 0 (else) ; op("findIdxFrom")(i, j, 0) := op("none") ; op("findIdxFrom")(i, j, n + 1) := op("some")(n) (op("isProdIdx")(i, j, n) = 1) ; op("findIdxFrom")(i, j, n + 1) := op("findIdxFrom")(i, j, n) (else) ; op("mulIdx")(i, j) := k (op("isProdIdx")(i, j, k) = 1)
@basis D.BT.3.4, D.BT.3.3, D.LP.1.1, D.BT.1.1
@math The exact constants are the shares one twenty fourth, three quarters, nine halves and three halves, with their Gaussian lifts. The three quaternion units are i sigma_1, i sigma_2, i sigma_3; the sign map sends one to one and every other integer to minus one; the half-integral element from four signs is one half of the signed sum of the identity and the three quaternion units; the eight integral units are plus or minus the identity and the three quaternion units; the bit sign of m at j is one when the j-th bit is zero and minus one otherwise. The twenty-four elements twoTVal read the eight integral units on the first eight indices and the sixteen half-integral Hurwitz units on the rest; twoTList is the list over the twenty-four indices. The tensor square is the Kronecker square, the adjoint action is conjugation by the tensor square, and the exact finite 2T twirl is the average of the twenty-four adjoint actions. The product search and the product index run over the twenty-four elements.
@phys The twenty-four elements of the binary tetrahedral group 2T inside SU(2) (the eight integral units plus the sixteen half-integral Hurwitz units), their tensor squares U tensor U and the exact finite 2T twirl averaging over the twenty-four elements are the binary-tetrahedral spin-statistics readouts of the atomic tier; the entries are exact Gaussian shares.
@decl Qubiticks.AT2.qTwentyFourth
@decl Qubiticks.AT2.qThreeQuarters
@decl Qubiticks.AT2.qNineHalves
@decl Qubiticks.AT2.qThreeHalves
@decl Qubiticks.AT2.gTwentyFourth
@decl Qubiticks.AT2.gThreeQuarters
@decl Qubiticks.AT2.gNineHalves
@decl Qubiticks.AT2.gThreeHalves
@decl Qubiticks.AT2.quatI
@decl Qubiticks.AT2.quatJ
@decl Qubiticks.AT2.quatK
@decl Qubiticks.AT2.signG
@decl Qubiticks.AT2.halfElemSigns
@decl Qubiticks.AT2.unitElem
@decl Qubiticks.AT2.bitSign
@decl Qubiticks.AT2.halfElem
@decl Qubiticks.AT2.twoTVal
@decl Qubiticks.AT2.twoTList
@decl Qubiticks.AT2.tensorSq
@decl Qubiticks.AT2.ad2T
@decl Qubiticks.AT2.twirl2T
@decl Qubiticks.AT2.isProdIdx
@decl Qubiticks.AT2.findIdxFrom
@decl Qubiticks.AT2.mulIdx

@block D.AT.2.2 | Projectors, Commutant, Bit Volume and the n-Site Spin Casimirs | Definition | Math
@type op("PR"), op("PV") : op("Mat")(4) ; op("commutes2T"), op("spanPV") : op("Mat")(4) -> op("Prop") ; op("bVolume") : op("Mat")(4) -> bb(Q)[i] ; op("spinTot2") : [3] -> op("Mat")(4) ; op("spinSq2") : op("Mat")(4) ; op("Mat8") := op("Mat")(8) ; op("I8") : op("Mat")(8) ; op("bit8") : [8] times [3] -> bb(B) ; op("bitEq"), op("otherBitsEq") : [8] times [8] times [3] -> bb(B) ; op("siteMat8") : [3] times op("Mat")(2) -> op("Mat")(8) ; op("spinTot3") : [3] -> op("Mat")(8) ; op("spinSq3") : op("Mat")(8) ; op("pairDot3") : [3] times [3] -> op("Mat")(8) ; op("sigmaSum3") : op("Mat")(8) ; op("chooseNat") : NN times NN -> NN ; op("catalan") : NN -> NN
@semantics op("PR") := Pi_R ; op("PV") := Pi_V ; op("commutes2T")(X) <=> forall k : [24] ; op("tensorSq")(op("twoTVal")(k)) X = X op("tensorSq")(op("twoTVal")(k)) ; op("spanPV")(X) <=> exists a, b : bb(Q)[i] ; X = a op("PR") + b op("PV") ; op("bVolume")(rho) := op("Tr")(op("PR") rho) ; op("spinTot2")(a) := (1/2)(P_(a + 1, 0) + P_(0, a + 1)) ; op("spinSq2") := sum_(a = 0)^2 op("spinTot2")(a) op("spinTot2")(a) ; op("I8") := 1 ; op("bit8")(i, p) := (i / 2^(2 - p)) mod 2 ; op("bitEq")(i, j, q) := 1 (op("bit8")(i, q) = op("bit8")(j, q)) ; op("bitEq")(i, j, q) := 0 (else) ; op("otherBitsEq")(i, j, p) := op("bitEq")(i, j, 1) op("bitEq")(i, j, 2) (p = 0) ; op("otherBitsEq")(i, j, p) := op("bitEq")(i, j, 0) op("bitEq")(i, j, 2) (p = 1) ; op("otherBitsEq")(i, j, p) := op("bitEq")(i, j, 0) op("bitEq")(i, j, 1) (else) ; op("siteMat8")(p, A)(i, j) := A(op("bit8")(i, p), op("bit8")(j, p)) (op("otherBitsEq")(i, j, p) = 1) ; op("siteMat8")(p, A)(i, j) := 0 (else) ; op("spinTot3")(a) := (1/2)(op("siteMat8")(0, sigma_(a + 1)) + op("siteMat8")(1, sigma_(a + 1)) + op("siteMat8")(2, sigma_(a + 1))) ; op("spinSq3") := sum_(a = 0)^2 op("spinTot3")(a) op("spinTot3")(a) ; op("pairDot3")(p, q) := sum_(a = 0)^2 op("siteMat8")(p, sigma_(a + 1)) op("siteMat8")(q, sigma_(a + 1)) ; op("sigmaSum3") := op("pairDot3")(0, 1) + op("pairDot3")(0, 2) + op("pairDot3")(1, 2) ; op("chooseNat")(n, 0) := 1 ; op("chooseNat")(0, k + 1) := 0 ; op("chooseNat")(n + 1, k + 1) := op("chooseNat")(n, k) + op("chooseNat")(n, k + 1) ; op("catalan")(n) := op("chooseNat")(2 n, n)/(n + 1)
@basis D.AT.2.1, D.BT.3.4, D.BT.3.3, D.QB.0.1, D.BT.1.1
@math The symmetric projector P_R and antisymmetric projector P_V are the fundamental swap projectors of the pair realm. A matrix commutes with 2T when it commutes with every tensor square U tensor U, and the span of P_R and P_V is the two-dimensional linear family a P_R + b P_V. The bit-volume conjugate is the trace of P_R rho. The two-site total spin directions are one half of the symmetric pair sums, the two-site square is the sum of their squares, and the two-site antisymmetric projector is the configuration Sigma. On three qubits the bit decomposition of an eight-index, the single-site embedding of a 2-by-2 operator, the three terms of the total spin directions, the three pair dot products and their sum over the three pairs are the n-site Casimir data. The binomial and Catalan maps are the Pascal recursion and its closed quotient.
@phys The complementary projectors P_R and P_V with traces three and one, the 2T commutant span{P_R, P_V}, the bit-volume conjugate Tr(P_R rho), and the two- and three-site spin Casimir data (2 S_tot^2 - 3 and 2 S_tot^2 - 9/2) with the Catalan ladder are the spin-statistics readouts of the atomic tier; the values are exact rational and Gaussian shares.
@decl Qubiticks.AT2.PR
@decl Qubiticks.AT2.PV
@decl Qubiticks.AT2.commutes2T
@decl Qubiticks.AT2.spanPV
@decl Qubiticks.AT2.bVolume
@decl Qubiticks.AT2.spinTot2
@decl Qubiticks.AT2.spinSq2
@decl Qubiticks.AT2.Mat8
@decl Qubiticks.AT2.I8
@decl Qubiticks.AT2.bit8
@decl Qubiticks.AT2.bitEq
@decl Qubiticks.AT2.otherBitsEq
@decl Qubiticks.AT2.siteMat8
@decl Qubiticks.AT2.spinTot3
@decl Qubiticks.AT2.spinSq3
@decl Qubiticks.AT2.pairDot3
@decl Qubiticks.AT2.sigmaSum3
@decl Qubiticks.AT2.chooseNat
@decl Qubiticks.AT2.catalan

@block D.AT.2.3 | Exchange Signs, Exterior Exclusion, Shell Capacity and the Drag Statistics Flip | Definition | Math
@type op("epsNat") : NN -> ZZ ; op("oddBool") : NN -> bb(B) ; op("oddWindCount") : NN times NN times NN -> NN ; op("epsMeson") : NN -> ZZ ; op("epsBaryon") : NN times NN times NN -> ZZ ; op("spinOfWinding") : NN -> bb(Q) ; op("wedgeDim") : NN times NN -> NN ; op("cap") : NN -> NN ; op("sumOdd") : NN -> NN ; op("iPow") : NN -> bb(Q)[i] ; op("diag2") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(2) ; op("D_drag"), op("D_dragInv") : NN -> op("Mat")(2) ; op("epsPlus"), op("epsMinus") : NN -> bb(Q)[i]
@semantics op("epsNat")(0) := 1 ; op("epsNat")(k + 1) := -op("epsNat")(k) ; op("oddBool")(k) := 1 (k mod 2 = 1) ; op("oddBool")(k) := 0 (else) ; op("oddWindCount")(k_1, k_2, k_3) := op("oddBool")(k_1) + op("oddBool")(k_2) + op("oddBool")(k_3) ; op("epsMeson")(d) := op("epsNat")(d) ; op("epsBaryon")(k_1, k_2, k_3) := op("epsNat")(k_1 + k_2 + k_3) ; op("spinOfWinding")(k) := k/2 ; op("wedgeDim")(d, k) := op("chooseNat")(d, k) ; op("cap")(n) := 2 n^2 ; op("sumOdd")(0) := 0 ; op("sumOdd")(n + 1) := op("sumOdd")(n) + (2 n + 1) ; op("iPow")(k) := 1 (k mod 4 = 0) ; op("iPow")(k) := i (k mod 4 = 1) ; op("iPow")(k) := -1 (k mod 4 = 2) ; op("iPow")(k) := -i (else) ; op("diag2")(a, b)(i, j) := a (i = 0 and j = 0) ; op("diag2")(a, b)(i, j) := b (i = 1 and j = 1) ; op("diag2")(a, b)(i, j) := 0 (else) ; op("D_drag")(Theta) := op("diag2")(op("iPow")(Theta), op("conj")(op("iPow")(Theta))) ; op("D_dragInv")(Theta) := op("diag2")(op("conj")(op("iPow")(Theta)), op("iPow")(Theta)) ; op("epsPlus")(Theta) := op("iPow")(Theta) ; op("epsMinus")(Theta) := op("conj")(op("iPow")(Theta))
@basis D.AT.2.2, D.AT.2.1, D.BT.1.1, D.LP.1.1
@math The exchange sign sends zero to one and alternates on successors; the odd test is one on odd windings; the meson sign is the exchange sign of the winding and the baryon sign is the exchange sign of the sum of three windings. The spin read of a winding is half its value; the k-th exterior power of a d-dimensional carrier is the binomial coefficient; the shell capacity is twice n squared and the sum of the first n odd numbers is the shell degeneracy. The powers of i are read modulo four, the diagonal matrix carries its two entries, the drag operator is diag(i to the Theta, i to the minus Theta), the inverse drag swaps them, and the two chiral drag phases are i to the Theta and its conjugate.
@phys The exchange signs eps_k = (-1)^k, the meson sign eps_M = (-1)^(d_P), the baryon sign eps_B = (-1)^(k1+k2+k3) with the j = k/2 spin read, the exterior-power exclusion, the shell capacity 2 n^2, the sum of first odd numbers and the drag operator diag(i^Theta, i^-Theta) with its inverse and statistics flip are the spin-statistics readouts of the atomic tier.
@decl Qubiticks.AT2.epsNat
@decl Qubiticks.AT2.oddBool
@decl Qubiticks.AT2.oddWindCount
@decl Qubiticks.AT2.epsMeson
@decl Qubiticks.AT2.epsBaryon
@decl Qubiticks.AT2.spinOfWinding
@decl Qubiticks.AT2.wedgeDim
@decl Qubiticks.AT2.cap
@decl Qubiticks.AT2.sumOdd
@decl Qubiticks.AT2.iPow
@decl Qubiticks.AT2.diag2
@decl Qubiticks.AT2.D_drag
@decl Qubiticks.AT2.D_dragInv
@decl Qubiticks.AT2.epsPlus
@decl Qubiticks.AT2.epsMinus

@block T.AT.2.1 | The 2T Census, Unitarity, Closure and the Tensor-Square Unit | Theorem | Math
@stmt op("len")(op("twoTList")) = 24 and forall i, j : [24] ; op("twoTVal")(i) = op("twoTVal")(j) ==> i = j ; forall k : [24] ; op("twoTVal")(k)^dagger op("twoTVal")(k) = 1 ; forall i, j : [24] ; exists k : [24] ; op("twoTVal")(i) op("twoTVal")(j) = op("twoTVal")(k) ; forall k : [24] ; op("tensorSq")(op("twoTVal")(k))^dagger op("tensorSq")(op("twoTVal")(k)) = 1
@basis D.AT.2.1, D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The list of twenty-four 2T elements has length twenty-four and its entries are pairwise distinct. Every element of 2T is unitary, the set of twenty-four elements is closed under multiplication, and every tensor square U tensor U is unitary as a 4-by-4 matrix.
@phys The census of the binary tetrahedral group 2T inside SU(2) (twenty-four distinct unitary elements closed under multiplication) and the unitarity of every tensor square U tensor U are the 2T spin-statistics readouts of the atomic tier; the entries are exact Gaussian shares.
@proof op("len")(op("twoTList")) = 24 and forall i, j : [24] ; op("twoTVal")(i) = op("twoTVal")(j) ==> i = j | [D.AT.2.1]
@proof forall k : [24] ; op("twoTVal")(k)^dagger op("twoTVal")(k) = 1 | [D.AT.2.1, D.BT.3.3]
@proof forall i, j : [24] ; exists k : [24] ; op("twoTVal")(i) op("twoTVal")(j) = op("twoTVal")(k) | [D.AT.2.1, D.BT.3.3]
@proof forall k : [24] ; op("tensorSq")(op("twoTVal")(k))^dagger op("tensorSq")(op("twoTVal")(k)) = 1 | [D.AT.2.1, D.BT.3.4]
@decl Qubiticks.AT2.twoT_card
@decl Qubiticks.AT2.twoT_unitary
@decl Qubiticks.AT2.twoT_closed
@decl Qubiticks.AT2.tensorSq_unitary

@block T.AT.2.2 | Projectors, the 2T Twirl Formula, the Commutant and the Bit Volume | Theorem | Math
@stmt op("PR")^2 = op("PR") and op("PV")^2 = op("PV") and op("PR") op("PV") = 0 and op("PV") op("PR") = 0 and op("PR") + op("PV") = 1 and op("Tr")(op("PR")) = 3 and op("Tr")(op("PV")) = 1 ; op("Tr")(op("PR")^2) = 3 and op("Tr")(op("PV")^2) = 1 and op("Tr")(op("PR") op("PV")) = 0 ; op("PR") = (3/4) 1 + (1/4) Sigma ; forall rho : op("Mat")(4) ; op("twirl2T")(rho) = (1/3) op("Tr")(op("PR") rho) op("PR") + op("Tr")(op("PV") rho) op("PV") ; forall rho : op("Mat")(4) ; op("twirl2T")(op("twirl2T")(rho)) = op("twirl2T")(rho) ; forall X : op("Mat")(4) ; op("spanPV")(X) ==> op("commutes2T")(X) ; forall X : op("Mat")(4) ; op("commutes2T")(X) ==> op("spanPV")(X) ; forall X : op("Mat")(4) ; op("commutes2T")(X) <=> op("spanPV")(X) ; forall rho : op("Mat")(4) ; op("bVolume")(rho) = (3/4) op("Tr")(rho) + (1/4) op("Tr")(Sigma rho) ; forall rho : op("Mat")(4) ; op("bVolume")(op("twirl2T")(rho)) = op("bVolume")(rho)
@basis D.AT.2.2, D.AT.2.1, D.BT.3.4, D.QB.0.1, D.BT.1.1
@math The projectors P_R and P_V are idempotent and orthogonal, sum to the identity, and have traces three and one; their trace-squares are three and one and their mixed trace vanishes. P_R is three quarters of the identity plus one quarter of the configuration operator Sigma. The 2T twirl of every matrix rho is one third of Tr(P_R rho) times P_R plus Tr(P_V rho) times P_V, and the twirl is idempotent. The 2T commutant is exactly the span of P_R and P_V. The bit-volume conjugate is three quarters of Tr(rho) plus one quarter of Tr(Sigma rho), and it is invariant under the twirl.
@phys The complementary projectors P_R and P_V (traces three and one), the exact 2T twirl formula on the symmetric and antisymmetric modes, the commutant span{P_R, P_V}, and the bit-volume trace Tr(P_R rho) with its twirl invariance are the binary-tetrahedral twirl readouts of the atomic tier.
@proof op("PR")^2 = op("PR") and op("PV")^2 = op("PV") and op("PR") op("PV") = 0 and op("PV") op("PR") = 0 and op("PR") + op("PV") = 1 and op("Tr")(op("PR")) = 3 and op("Tr")(op("PV")) = 1 | [D.AT.2.2, D.BT.3.4]
@proof op("Tr")(op("PR")^2) = 3 and op("Tr")(op("PV")^2) = 1 and op("Tr")(op("PR") op("PV")) = 0 and op("PR") = (3/4) 1 + (1/4) Sigma | [D.AT.2.2, D.QB.0.1]
@proof forall rho : op("Mat")(4) ; op("twirl2T")(rho) = (1/3) op("Tr")(op("PR") rho) op("PR") + op("Tr")(op("PV") rho) op("PV") and op("twirl2T")(op("twirl2T")(rho)) = op("twirl2T")(rho) | [D.AT.2.2, D.AT.2.1]
@proof forall X : op("Mat")(4) ; op("commutes2T")(X) <=> op("spanPV")(X) | [D.AT.2.2, D.AT.2.1]
@proof forall rho : op("Mat")(4) ; op("bVolume")(rho) = (3/4) op("Tr")(rho) + (1/4) op("Tr")(Sigma rho) and op("bVolume")(op("twirl2T")(rho)) = op("bVolume")(rho) | [D.AT.2.2, D.QB.0.1]
@decl Qubiticks.AT2.projectors
@decl Qubiticks.AT2.projector_trace_orth
@decl Qubiticks.AT2.PR_Sigma
@decl Qubiticks.AT2.twirl2T_formula
@decl Qubiticks.AT2.twirl2T_idempotent
@decl Qubiticks.AT2.spanPV_commutes
@decl Qubiticks.AT2.commutes2T_span
@decl Qubiticks.AT2.commutant
@decl Qubiticks.AT2.bitVolume
@decl Qubiticks.AT2.bitVolume_invariant

@block T.AT.2.3 | The Two- and Three-Site Spin Casimirs and the Catalan Ladder | Theorem | Math
@stmt Sigma = 2 op("spinSq2") - 3 ; op("sigmaSum3") = 2 op("spinSq3") - (9/2) ; op("catalan")(1) = 1 and op("catalan")(2) = 2 and op("catalan")(3) = 5 and op("catalan")(4) = 14 and op("catalan")(5) = 42 and op("catalan")(6) = 132
@basis D.AT.2.2, D.QB.0.1, D.BT.1.1
@math The two-site antisymmetric sum of the three pair operators is twice the total spin square minus three times the four-dimensional identity. The three-site sum of the three pair dot products is twice the three-site total spin square minus nine halves times the eight-dimensional identity. The first six Catalan numbers are one, two, five, fourteen, forty-two and one hundred thirty-two.
@phys The two-site Casimir identity sum Sigma_ij = 2 S_tot^2 - 3 and the three-site Casimir identity sum Sigma_ij = 2 S_tot^2 - 9/2, together with the first six Catalan counts of the three-qubit spin-statistics layer, are the n-site spin-statistics readouts of the atomic tier.
@proof Sigma = 2 op("spinSq2") - 3 | [D.AT.2.2, D.QB.0.1]
@proof op("sigmaSum3") = 2 op("spinSq3") - (9/2) | [D.AT.2.2]
@proof op("catalan")(1) = 1 and op("catalan")(2) = 2 and op("catalan")(3) = 5 and op("catalan")(4) = 14 and op("catalan")(5) = 42 and op("catalan")(6) = 132 | [D.AT.2.2, D.BT.1.1]
@decl Qubiticks.AT2.casimir2
@decl Qubiticks.AT2.casimir3
@decl Qubiticks.AT2.catalan_values

@block T.AT.2.4 | Exchange Signs, Exterior Exclusion, Shell Capacity and the Drag Flip | Theorem | Math
@stmt forall m, n : NN ; op("epsNat")(m + n) = op("epsNat")(m) op("epsNat")(n) ; forall k, d : NN ; op("epsMeson")(d) = op("epsNat")(d) and op("epsNat")(2 k + d) = op("epsMeson")(d) and (d = 0 ==> op("epsMeson")(d) = 1) ; forall k_1, k_2, k_3 : NN ; (op("epsBaryon")(k_1, k_2, k_3) = -1 <=> (op("oddWindCount")(k_1, k_2, k_3) = 1 or op("oddWindCount")(k_1, k_2, k_3) = 3)) ; op("epsBaryon")(1, 1, 1) = -1 and op("spinOfWinding")(3) = 3/2 ; op("wedgeDim")(1, 2) = 0 and op("wedgeDim")(2, 3) = 0 and op("wedgeDim")(3, 3) = 1 ; forall n : NN ; op("cap")(n) = 2 n^2 ; forall n : NN ; op("sumOdd")(n) = n^2 ; forall Theta : NN ; op("D_drag")(Theta) op("D_dragInv")(Theta) = 1 and op("D_dragInv")(Theta) op("D_drag")(Theta) = 1 ; forall Theta : NN ; op("hatChi") op("D_drag")(Theta) op("hatChi") = op("D_dragInv")(Theta) and op("hatOmega") op("D_drag")(Theta) op("hatOmega") = op("D_dragInv")(Theta) ; forall Theta : NN ; (not (op("epsPlus")(Theta) = op("epsMinus")(Theta)) <=> Theta mod 2 = 1)
@basis D.AT.2.3, D.AT.2.2, D.LP.1.1, D.BT.1.1
@math The exchange sign is multiplicative across composites, the meson sign is the exchange sign of the winding and is unchanged by an even shift, and even winding is bosonic. The baryon sign is minus one exactly when the number of odd windings is one or three. The floor (1, 1, 1) has baryon sign minus one and spin read three halves. The exterior powers of dimensions one and two vanish and the third exterior power of the three-dimensional carrier is one-dimensional; the shell capacity is two n squared and the first n odd numbers sum to n squared. The drag operator is unitary with inverse D_dragInv, chirality and omega conjugation both invert it, and the two chiral drag phases differ exactly when the winding is odd.
@phys The exchange signs eps_k = (-1)^k, the meson and baryon parity laws, the exterior-algebra exclusion, the shell capacity 2 n^2 and odd-sum n^2, the drag operator diag(i^Theta, i^-Theta) with its inverse, the chirality/omega inversion and the statistics flip at odd winding are the spin-statistics readouts of the atomic tier.
@proof forall m, n : NN ; op("epsNat")(m + n) = op("epsNat")(m) op("epsNat")(n) | [D.AT.2.3]
@proof forall k, d : NN ; op("epsMeson")(d) = op("epsNat")(d) and op("epsNat")(2 k + d) = op("epsMeson")(d) and (d = 0 ==> op("epsMeson")(d) = 1) | [D.AT.2.3]
@proof forall k_1, k_2, k_3 : NN ; (op("epsBaryon")(k_1, k_2, k_3) = -1 <=> (op("oddWindCount")(k_1, k_2, k_3) = 1 or op("oddWindCount")(k_1, k_2, k_3) = 3)) and op("epsBaryon")(1, 1, 1) = -1 and op("spinOfWinding")(3) = 3/2 | [D.AT.2.3, D.BT.1.1]
@proof op("wedgeDim")(1, 2) = 0 and op("wedgeDim")(2, 3) = 0 and op("wedgeDim")(3, 3) = 1 and forall n : NN ; op("cap")(n) = 2 n^2 | [D.AT.2.3, D.AT.2.2]
@proof forall n : NN ; op("sumOdd")(n) = n^2 | [D.AT.2.3]
@proof forall Theta : NN ; op("D_drag")(Theta) op("D_dragInv")(Theta) = 1 and op("D_dragInv")(Theta) op("D_drag")(Theta) = 1 and op("hatChi") op("D_drag")(Theta) op("hatChi") = op("D_dragInv")(Theta) and op("hatOmega") op("D_drag")(Theta) op("hatOmega") = op("D_dragInv")(Theta) | [D.AT.2.3, D.LP.1.1]
@proof forall Theta : NN ; (not (op("epsPlus")(Theta) = op("epsMinus")(Theta)) <=> Theta mod 2 = 1) | [D.AT.2.3, D.LP.1.1, D.BT.1.1]
@decl Qubiticks.AT2.eps_mul
@decl Qubiticks.AT2.eps_meson
@decl Qubiticks.AT2.eps_baryon
@decl Qubiticks.AT2.eps_baryon_floor
@decl Qubiticks.AT2.wedge_exclusion
@decl Qubiticks.AT2.shell_capacity
@decl Qubiticks.AT2.shell_sum
@decl Qubiticks.AT2.drag_inverse
@decl Qubiticks.AT2.drag_flip
@decl Qubiticks.AT2.drag_statistics_flip
-/

end AT2

end Qubiticks
