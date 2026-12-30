import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 0 - Stratum 1 (Qubitic) - QB.15 - unified metric, Kerr ADM and core duality:
SPEC.

Pure GMat 4 / GaussianRat / RatV3 algebra on the BT3b pair operators P mu nu.
The Cleared Magic Basis M2 turns Swap into the Lorentzian metric etaM and Twist
into matrix transpose; it certifies the exact 10:6 metric vs bivector split,
the exact so(4) and so(3,1) closures, the universal ADM/Kerr metric gADM with
its cleared inverse and AR-Dirac mass shell, the unitary Janus twist into the
Kerr ergosphere metric, and the Hermitian core pump H_F = D_diag + O_sym + i O_anti
with its discriminant-5 spectrum and massless zero mode.

Stratum 0-1 imports and citations only (BT, QB).  Zero floats, zero division,
zero square roots.  Six cards: D.QB.15.1, D.QB.15.2, D.QB.15.3, T.QB.15.1, T.QB.15.2 and T.QB.15.3.
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 128000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB15

open Qubiticks

/-! ## A. the Cleared Magic Basis -/

/-- The rows of the Cleared Magic Basis: (1, i, 0, 0), (0, 0, i, 1), (0, 0, i, -1), (1, -i, 0, 0). -/
def M2 : Mat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then gOne else if j.val = 1 then gI else gZero)
  else if i.val = 1 then (if j.val = 2 then gI else if j.val = 3 then gOne else gZero)
  else if i.val = 2 then (if j.val = 2 then gI else if j.val = 3 then gNeg gOne else gZero)
  else (if j.val = 0 then gOne else if j.val = 1 then gNeg gI else gZero)

/-- The Lorentzian metric etaM = diag(1, 1, 1, -1) in the magic basis. -/
def etaM : Mat4 := fun i j =>
  if i = j then (if i.val = 3 then gNeg gOne else gOne) else gZero

/-- The elementwise conjugate of a Gaussian matrix. -/
def mConjE (A : Mat4) : Mat4 := fun i j => gConj (A i j)

/-- The magic-basis image map toMagic(X) = (1/2) M2^dagger X M2. -/
def toMagic (X : Mat4) : Mat4 := mScale gHalf (mMul (mMul (dagger M2) X) M2)

/-- The successor of a space index. -/
def spaceSucc (a : Fin 3) : Fin 4 := ⟨a.val + 1, by omega⟩

/-- The three boosts W_a = (P 0 (a+1) + P (a+1) 0)/2. -/
def W (a : Fin 3) : Mat4 := mScale gHalf (mAdd (P 0 (spaceSucc a)) (P (spaceSucc a) 0))

/-- The three twist directions K_a = (P 0 (a+1) - P (a+1) 0)/2. -/
def K (a : Fin 3) : Mat4 := mScale gHalf (mSub (P 0 (spaceSucc a)) (P (spaceSucc a) 0))

/-- The three rotations J_0 = (P 2 3 - P 3 2)/2, J_1 = (P 3 1 - P 1 3)/2, J_2 = (P 1 2 - P 2 1)/2. -/
def J (a : Fin 3) : Mat4 :=
  if a.val = 0 then mScale gHalf (mSub (P 2 3) (P 3 2))
  else if a.val = 1 then mScale gHalf (mSub (P 3 1) (P 1 3))
  else mScale gHalf (mSub (P 1 2) (P 2 1))

/-- The three symmetric space-space combinations. -/
def Esym (a : Fin 3) : Mat4 :=
  if a.val = 0 then mScale gHalf (mAdd (P 2 3) (P 3 2))
  else if a.val = 1 then mScale gHalf (mAdd (P 3 1) (P 1 3))
  else mScale gHalf (mAdd (P 1 2) (P 2 1))

/-- The magic images of the six bivector directions. -/
def WM (a : Fin 3) : Mat4 := toMagic (W a)

/-- The magic images of the six bivector directions. -/
def KM (a : Fin 3) : Mat4 := toMagic (K a)

/-- The magic images of the six metric directions. -/
def JM (a : Fin 3) : Mat4 := toMagic (J a)

/-- The magic images of the six metric directions. -/
def EM (a : Fin 3) : Mat4 := toMagic (Esym a)

/-- The four diagonal metric directions in the magic basis. -/
def E0 : Mat4 := toMagic (P 0 0)

/-- The four diagonal metric directions in the magic basis. -/
def P11 : Mat4 := toMagic (P 1 1)

/-- The four diagonal metric directions in the magic basis. -/
def P22 : Mat4 := toMagic (P 2 2)

/-- The four diagonal metric directions in the magic basis. -/
def P33 : Mat4 := toMagic (P 3 3)

/-- The real skew multiple of the bivector image (a). -/
def RW (a : Fin 3) : Mat4 := mScale (gNeg gI) (WM a)

/-- The real skew multiple of the bivector image (a). -/
def RK (a : Fin 3) : Mat4 := mScale (gNeg gI) (KM a)

/-- Every entry has zero imaginary part. -/
def IsRealMat (A : Mat4) : Prop := ∀ i j, qEq (gIm (A i j)) qZero

/-- Every entry has zero real part. -/
def IsImagMat (A : Mat4) : Prop := ∀ i j, qEq (gRe (A i j)) qZero

/-- Symmetry of a 4x4 Gaussian matrix. -/
def IsSymmMat (A : Mat4) : Prop := mEq (mTranspose A) A

/-- Skew-symmetry of a 4x4 Gaussian matrix. -/
def IsSkewMat (A : Mat4) : Prop := mEq (mTranspose A) (mNeg A)

/-- Lorentz invariance with respect to etaM. -/
def IsLorentzMat (A : Mat4) : Prop :=
  mEq (mAdd (mMul (mTranspose A) etaM) (mMul etaM A)) (mZero 4)

/-- The magic-basis metric and Lorentz split: orthogonality, swap diagonalization,
the universal twist-to-transpose bridge, the 10:6 metric/bivector split, the
so(4) and so(3,1) closures, and the computational-basis swap duality. -/
def QB15_magic_basis_metric_and_lorentz_split_stmt : Prop :=
  mEq (mMul (dagger M2) M2) (mScale (gOfRat qTwo) I4) ∧
  mEq (mMul M2 (dagger M2)) (mScale (gOfRat qTwo) I4) ∧
  mEq (mMul (mMul (dagger M2) S_mat) M2) (mScale (gOfRat qTwo) etaM) ∧
  mEq (mMul (mMul (mTranspose M2) qTwist4) M2) (mScale (gNeg (gOfRat qTwo)) I4) ∧
  mEq (mMul (mTranspose M2) qTwist4) (mNeg (dagger M2)) ∧
  mEq (mMul qTwist4 M2) (mNeg (mConjE M2)) ∧
  (∀ X : Mat4,
    mEq (mMul (mMul (dagger M2) (T_op X)) M2)
        (mTranspose (mMul (mMul (dagger M2) X) M2))) ∧
  (IsRealMat E0 ∧ IsSymmMat E0) ∧
  (IsRealMat P11 ∧ IsSymmMat P11) ∧
  (IsRealMat P22 ∧ IsSymmMat P22) ∧
  (IsRealMat P33 ∧ IsSymmMat P33) ∧
  (∀ a : Fin 3, IsRealMat (EM a) ∧ IsSymmMat (EM a)) ∧
  (∀ a : Fin 3, IsRealMat (JM a) ∧ IsSymmMat (JM a)) ∧
  (∀ a : Fin 3, IsImagMat (WM a) ∧ IsSkewMat (WM a)) ∧
  (∀ a : Fin 3, IsImagMat (KM a) ∧ IsSkewMat (KM a)) ∧
  (∀ a : Fin 3, IsRealMat (RW a) ∧ IsSkewMat (RW a)) ∧
  (∀ a : Fin 3, IsRealMat (RK a) ∧ IsSkewMat (RK a)) ∧
  (∀ a : Fin 3, IsLorentzMat (RW a)) ∧
  (∀ a : Fin 3, IsLorentzMat (JM a)) ∧
  mEq (mComm (RW 0) (RW 1)) (RW 2) ∧
  mEq (mComm (JM 0) (JM 1)) (mNeg (RW 2)) ∧
  mEq (mComm (RW 0) (JM 1)) (JM 2) ∧
  (∀ a : Fin 3, mEq (mMul S_mat (J a)) (mNeg (mMul (J a) S_mat))) ∧
  (∀ a : Fin 3, mEq (mMul S_mat (J a)) (mScale gI (K a))) ∧
  (∀ a : Fin 3, mEq (mMul S_mat (K a)) (mNeg (mMul (K a) S_mat))) ∧
  (∀ a : Fin 3, mEq (mMul S_mat (K a)) (mScale (gNeg gI) (J a)))

/-! ## B. the universal ADM/Kerr metric and the Janus twist -/

/-- A diagonal Gaussian matrix. -/
def diag4 (a b c d : GaussianRat) : Mat4 := fun i j =>
  if i = j then (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d)
  else gZero

/-- Determinant of a 3x3 Gaussian matrix from its nine entries. -/
def det3c (a b c d e f g h i : GaussianRat) : GaussianRat :=
  gAdd
    (gSub (gMul a (gSub (gMul e i) (gMul f h))) (gMul b (gSub (gMul d i) (gMul f g))))
    (gMul c (gSub (gMul d h) (gMul e g)))

/-- Determinant of a 4x4 Gaussian matrix, Laplace expansion along the first row. -/
def det4 (M : Mat4) : GaussianRat :=
  gAdd
    (gSub (gMul (M 0 0) (det3c (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)))
          (gMul (M 0 1) (det3c (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3))))
    (gSub (gMul (M 0 2) (det3c (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)))
          (gMul (M 0 3) (det3c (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2))))

/-- The squared lapse factor N2 = Om2 + sx^2 + sy^2 + sz^2. -/
def N2 (Om2 sx sy sz : RatV3) : RatV3 :=
  qAdd (qAdd (qAdd Om2 (qMul sx sx)) (qMul sy sy)) (qMul sz sz)

/-- The universal ADM/Kerr metric with rows (1, 0, 0, sx), (0, 1, 0, sy), (0, 0, 1, sz), (sx, sy, sz, -Om2). -/
def gADM (Om2 sx sy sz : RatV3) : Mat4 := fun i j =>
  if i.val = 0 then (if j.val = 0 then gOne else if j.val = 3 then gOfRat sx else gZero)
  else if i.val = 1 then (if j.val = 1 then gOne else if j.val = 3 then gOfRat sy else gZero)
  else if i.val = 2 then (if j.val = 2 then gOne else if j.val = 3 then gOfRat sz else gZero)
  else (if j.val = 0 then gOfRat sx else if j.val = 1 then gOfRat sy else if j.val = 2 then gOfRat sz else gNeg (gOfRat Om2))

/-- The cleared inverse of gADM, multiplied by N2. -/
def gInvN2 (Om2 sx sy sz : RatV3) : Mat4 := fun i j =>
  if i.val = 0 then
    (if j.val = 0 then gOfRat (qSub (N2 Om2 sx sy sz) (qMul sx sx))
     else if j.val = 1 then gNeg (gOfRat (qMul sx sy))
     else if j.val = 2 then gNeg (gOfRat (qMul sx sz))
     else gOfRat sx)
  else if i.val = 1 then
    (if j.val = 0 then gNeg (gOfRat (qMul sx sy))
     else if j.val = 1 then gOfRat (qSub (N2 Om2 sx sy sz) (qMul sy sy))
     else if j.val = 2 then gNeg (gOfRat (qMul sy sz))
     else gOfRat sy)
  else if i.val = 2 then
    (if j.val = 0 then gNeg (gOfRat (qMul sx sz))
     else if j.val = 1 then gNeg (gOfRat (qMul sy sz))
     else if j.val = 2 then gOfRat (qSub (N2 Om2 sx sy sz) (qMul sz sz))
     else gOfRat sz)
  else
    (if j.val = 0 then gOfRat sx else if j.val = 1 then gOfRat sy else if j.val = 2 then gOfRat sz else gNeg gOne)

/-- The unitary Kerr twist UK0(C, S) = I4 - i S KM 0 + (C - 1) (KM 0)^2. -/
def UK0 (C S : RatV3) : Mat4 :=
  mAdd (mSub I4 (mScale (gMul gI (gOfRat S)) (KM 0)))
       (mScale (gOfRat (qSub C qOne)) (mMul (KM 0) (KM 0)))

/-- The unitary Janus twist UJ0(C, S) = I4 - i S JM 0 + (C - 1) (JM 0)^2. -/
def UJ0 (C S : RatV3) : Mat4 :=
  mAdd (mSub I4 (mScale (gMul gI (gOfRat S)) (JM 0)))
       (mScale (gOfRat (qSub C qOne)) (mMul (JM 0) (JM 0)))

/-- The difference of squares C^2 - S^2. -/
def c2mS2 (C S : RatV3) : RatV3 := qSub (qMul C C) (qMul S S)

/-- The product 2 C S. -/
def twoCS (C S : RatV3) : RatV3 := qMul (qOfInt 2) (qMul C S)

/-- The covariant four-momentum vector (p1, p2, p3, -E). -/
def pCov (p1 p2 p3 E : RatV3) : Fin 4 -> RatV3 := fun i =>
  if i.val = 0 then p1 else if i.val = 1 then p2 else if i.val = 2 then p3 else qNeg E

/-- The list-sum of Gaussian shares. -/
def gsumL (l : List GaussianRat) : GaussianRat := l.foldr (fun x acc => gAdd x acc) gZero

/-- The contraction of the covariant four-momentum with the cleared inverse. -/
def contractADM (Om2 sx sy sz p1 p2 p3 E : RatV3) : GaussianRat :=
  gsumL ((List.finRange 4).map (fun i =>
    gsumL ((List.finRange 4).map (fun j =>
      gMul (gOfRat (pCov p1 p2 p3 E i))
           (gMul (gInvN2 Om2 sx sy sz i j) (gOfRat (pCov p1 p2 p3 E j)))))))

/-- The ADM/Kerr metric, cleared inverse, AR-Dirac mass shell and unitary Janus twist. -/
def QB15_kerr_adm_metric_shell_and_janus_twist_stmt : Prop :=
  (∀ Om2 sx sy sz : RatV3,
    mEq (gADM Om2 sx sy sz)
      (mAdd (mSub (toMagic PiR) (mScale (gOfRat Om2) (toMagic PiV)))
        (mAdd (mAdd (mScale (gOfRat sy) (JM 0)) (mScale (gOfRat sx) (JM 1)))
          (mScale (gNeg (gOfRat sz)) (JM 2))))) ∧
  (∀ Om2 sx sy sz : RatV3,
    mEq (mMul (gADM Om2 sx sy sz) (gInvN2 Om2 sx sy sz))
        (mScale (gOfRat (N2 Om2 sx sy sz)) I4)) ∧
  (∀ Om2 sx sy sz : RatV3,
    mEq (mMul (gInvN2 Om2 sx sy sz) (gADM Om2 sx sy sz))
        (mScale (gOfRat (N2 Om2 sx sy sz)) I4)) ∧
  (∀ Om2 sx sy sz : RatV3,
    gEq (det4 (gADM Om2 sx sy sz)) (gNeg (gOfRat (N2 Om2 sx sy sz)))) ∧
  (∀ Om2 sx sy sz p1 p2 p3 E : RatV3,
    gEq (contractADM Om2 sx sy sz p1 p2 p3 E)
        (gOfRat (qSub (qMul (N2 Om2 sx sy sz) (qAdd (qAdd (qMul p1 p1) (qMul p2 p2)) (qMul p3 p3)))
                      (qMul (qAdd E (qAdd (qAdd (qMul sx p1) (qMul sy p2)) (qMul sz p3)))
                            (qAdd E (qAdd (qAdd (qMul sx p1) (qMul sy p2)) (qMul sz p3))))))) ∧
  (∀ C S : RatV3,
    mEq (mMul (mMul (UK0 C S) etaM) (dagger (UK0 C S)))
        (mAdd (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) (JM 0)))) ∧
  (∀ C S : RatV3,
    mEq (mMul (mMul (UJ0 C S) etaM) (dagger (UJ0 C S)))
        (mSub (diag4 gOne (gOfRat (c2mS2 C S)) gOne (gNeg (gOfRat (c2mS2 C S))))
              (mScale (gOfRat (twoCS C S)) (KM 0))))

/-! ## C. the Hermitian core pump -/

/-- The diagonal part D_diag = diag(1, -1, 1, 1). -/
def Ddiag : Mat4 := diag4 gOne (gNeg gOne) gOne gOne

/-- The symmetric metric shear O_sym. -/
def Osym : Mat4 := fun i j =>
  if i.val = 0 then (if j.val = 1 then gOne else if j.val = 2 then gOne else gZero)
  else if i.val = 1 then (if j.val = 0 then gOne else if j.val = 2 then gNeg gOne else gZero)
  else if i.val = 2 then (if j.val = 0 then gOne else if j.val = 1 then gNeg gOne else gZero)
  else gZero

/-- The democratic Janus wind O_anti. -/
def Oanti : Mat4 := fun i j =>
  if i.val = 3 then
    (if j.val = 0 then gNeg gOne else if j.val = 1 then gNeg gOne
     else if j.val = 2 then gNeg gOne else gZero)
  else (if j.val = 3 then gOne else gZero)

/-- The pure Hermitian pump H_F^pure = O_sym + i O_anti. -/
def HFpure : Mat4 := mAdd Osym (mScale gI Oanti)

/-- The full Hermitian core pump H_F = D_diag + O_sym + i O_anti. -/
def HFfull : Mat4 := mAdd Ddiag HFpure

/-- The zero-mode vector vZero = (-i, 0, 0, 1)^T. -/
def vZero : Fin 4 -> GaussianRat := fun i =>
  if i.val = 0 then gNeg gI else if i.val = 3 then gOne else gZero

/-- The matrix-vector action on a Gaussian vector. -/
def mv (A : Mat4) (v : Fin 4 -> GaussianRat) : Fin 4 -> GaussianRat := fun i =>
  gsumL ((List.finRange 4).map (fun j => gMul (A i j) (v j)))

/-- The powers of a matrix by repeated right multiplication. -/
def mpow (A : Mat4) : Nat -> Mat4
  | 0 => I4
  | k + 1 => mMul (mpow A k) A

/-- The Hermitian core shear and wind, the discriminant-5 spectrum and the massless zero mode. -/
def QB15_hermitian_core_shear_wind_and_zero_mode_stmt : Prop :=
  mEq Osym (mSub (mSub (EM 0) (EM 1)) (EM 2)) ∧
  mEq (mScale gI Oanti) (mAdd (mAdd (mNeg (KM 0)) (mNeg (KM 1))) (KM 2)) ∧
  mEq (mComm Osym (mScale gI Oanti)) (mScale (gMul (gOfRat qTwo) gI) (JM 1)) ∧
  mEq (mAdd (mAdd (mpow HFpure 4) (mScale (gNeg (gOfRat (qOfInt 6))) (mpow HFpure 2)))
             (mScale (gOfRat (qOfInt 5)) I4)) (mZero 4) ∧
  gEq (mTr HFpure) gZero ∧
  gEq (mTr (mpow HFpure 2)) (gOfRat (qOfInt 12)) ∧
  gEq (mTr (mpow HFpure 4)) (gOfRat (qOfInt 52)) ∧
  gEq (det4 HFpure) (gOfRat (qOfInt 5)) ∧
  (∀ i : Fin 4, gEq (mv HFfull vZero i) gZero) ∧
  gEq (mTr HFfull) (gOfRat (qOfInt 2)) ∧
  gEq (mTr (mpow HFfull 2)) (gOfRat (qOfInt 16)) ∧
  gEq (det4 HFfull) gZero ∧
  mEq (mAdd (mAdd (mAdd (mpow HFfull 4) (mScale (gNeg (gOfRat (qOfInt 2))) (mpow HFfull 3)))
                   (mScale (gNeg (gOfRat (qOfInt 6))) (mpow HFfull 2)))
             (mScale (gOfRat (qOfInt 8)) HFfull)) (mZero 4)


/-!
## E. the block cards

@block D.QB.15.1 | Cleared Magic Basis and Metric | Definition | Math
@type op("M2"), op("etaM") : op("Mat")(4) ; op("mConjE"), op("toMagic") : op("Mat")(4) -> op("Mat")(4) ; op("spaceSucc") : [3] -> [4] ; op("W"), op("K"), op("J"), op("Esym"), op("WM"), op("KM"), op("JM"), op("EM"), op("RW"), op("RK") : [3] -> op("Mat")(4) ; op("E0"), op("P11"), op("P22"), op("P33") : op("Mat")(4)
@semantics op("M2")(0, 0) := op("gOne") ; op("M2")(0, 1) := op("gI") ; op("M2")(1, 2) := op("gI") ; op("M2")(1, 3) := op("gOne") ; op("M2")(2, 2) := op("gI") ; op("M2")(2, 3) := - op("gOne") ; op("M2")(3, 0) := op("gOne") ; op("M2")(3, 1) := - op("gI") ; op("M2")(i, j) := op("gZero") (else) ; op("etaM")(0, 0) := op("gOne") ; op("etaM")(1, 1) := op("gOne") ; op("etaM")(2, 2) := op("gOne") ; op("etaM")(3, 3) := - op("gOne") ; op("etaM")(i, j) := op("gZero") (else) ; op("mConjE")(A)(i, j) := op("gConj")(A(i, j)) ; op("toMagic")(X) := op("gHalf") op("dagger")(op("M2")) X op("M2") ; op("spaceSucc")(a) := a + 1 ; op("W")(a) := (1/2)(op("P")(0, op("spaceSucc")(a)) + op("P")(op("spaceSucc")(a), 0)) ; op("K")(a) := (1/2)(op("P")(0, op("spaceSucc")(a)) - op("P")(op("spaceSucc")(a), 0)) ; op("J")(0) := (1/2)(op("P")(2, 3) - op("P")(3, 2)) ; op("J")(1) := (1/2)(op("P")(3, 1) - op("P")(1, 3)) ; op("J")(2) := (1/2)(op("P")(1, 2) - op("P")(2, 1)) ; op("Esym")(0) := (1/2)(op("P")(2, 3) + op("P")(3, 2)) ; op("Esym")(1) := (1/2)(op("P")(3, 1) + op("P")(1, 3)) ; op("Esym")(2) := (1/2)(op("P")(1, 2) + op("P")(2, 1)) ; op("WM")(a) := op("toMagic")(op("W")(a)) ; op("KM")(a) := op("toMagic")(op("K")(a)) ; op("JM")(a) := op("toMagic")(op("J")(a)) ; op("EM")(a) := op("toMagic")(op("Esym")(a)) ; op("E0") := op("toMagic")(op("P")(0, 0)) ; op("P11") := op("toMagic")(op("P")(1, 1)) ; op("P22") := op("toMagic")(op("P")(2, 2)) ; op("P33") := op("toMagic")(op("P")(3, 3)) ; op("RW")(a) := - op("gI") op("WM")(a) ; op("RK")(a) := - op("gI") op("KM")(a) ; op("IsRealMat")(A) <=> (forall i, j : [4] ; op("gIm")(A(i, j)) = 0) ; op("IsImagMat")(A) <=> (forall i, j : [4] ; op("gRe")(A(i, j)) = 0) ; op("IsSymmMat")(A) <=> op("mTranspose")(A) = A ; op("IsSkewMat")(A) <=> op("mTranspose")(A) = - A ; op("IsLorentzMat")(A) <=> op("mTranspose")(A) op("etaM") + op("etaM") A = op("mZero")(4)
@basis D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The cleared magic basis M2 has rows (1, i, 0, 0), (0, 0, i, 1), (0, 0, i, -1), (1, -i, 0, 0). The magic-basis metric etaM is diag(1, 1, 1, -1) and the magic image is toMagic(X) = (1/2) M2^dagger X M2. The three boosts W_a, twists K_a and rotations J_a are the half-sum and half-difference projections P(0, a+1) and P(a+1, 0) and the oriented triples (1,3) times (3,2) times (2,1); Esym_a is the symmetric counterpart. WM, KM, JM and EM are their magic images, E0, P11, P22 and P33 are the magic images of the four diagonal projections, and RW_a and RK_a are the real skew multiples -i WM_a and -i KM_a. IsRealMat, IsImagMat, IsSymmMat, IsSkewMat and IsLorentzMat are the pure-real, pure-imaginary, symmetric, skew-symmetric and etaM-Lorentz predicates.
@phys The magic basis diagonalizes the swap and turns the twist into matrix transpose. etaM is the Lorentzian metric of the magic frame; the ten metric directions split from the six bivector directions, and the real skew fields close the so(4) and so(3,1) algebras. The computation-basis swap duality is the diagonal action S_X = X S.
@decl Qubiticks.QB15.M2
@decl Qubiticks.QB15.etaM
@decl Qubiticks.QB15.mConjE
@decl Qubiticks.QB15.toMagic
@decl Qubiticks.QB15.spaceSucc
@decl Qubiticks.QB15.W
@decl Qubiticks.QB15.K
@decl Qubiticks.QB15.J
@decl Qubiticks.QB15.Esym
@decl Qubiticks.QB15.WM
@decl Qubiticks.QB15.KM
@decl Qubiticks.QB15.JM
@decl Qubiticks.QB15.EM
@decl Qubiticks.QB15.E0
@decl Qubiticks.QB15.P11
@decl Qubiticks.QB15.P22
@decl Qubiticks.QB15.P33
@decl Qubiticks.QB15.RW
@decl Qubiticks.QB15.RK
@decl Qubiticks.QB15.IsRealMat
@decl Qubiticks.QB15.IsImagMat
@decl Qubiticks.QB15.IsSymmMat
@decl Qubiticks.QB15.IsSkewMat
@decl Qubiticks.QB15.IsLorentzMat

@block T.QB.15.1 | Magic Basis Metric and Lorentz Split | Theorem | Math
@stmt op("dagger")(op("M2")) op("M2") = 2 op("I4") ; op("M2") op("dagger")(op("M2")) = 2 op("I4") ; op("dagger")(op("M2")) op("S_mat") op("M2") = 2 op("etaM") ; op("mTranspose")(op("M2")) op("qTwist4") op("M2") = - 2 op("I4") ; op("mTranspose")(op("M2")) op("qTwist4") = - op("dagger")(op("M2")) ; op("qTwist4") op("M2") = - op("mConjE")(op("M2")) ; forall X : op("Mat")(4) ; op("dagger")(op("M2")) op("T_op")(X) op("M2") = op("mTranspose")(op("dagger")(op("M2")) X op("M2")) ; (op("IsRealMat")(op("E0")) and op("IsSymmMat")(op("E0"))) ; (op("IsRealMat")(op("P11")) and op("IsSymmMat")(op("P11"))) ; (op("IsRealMat")(op("P22")) and op("IsSymmMat")(op("P22"))) ; (op("IsRealMat")(op("P33")) and op("IsSymmMat")(op("P33"))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("EM")(a)) and op("IsSymmMat")(op("EM")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("JM")(a)) and op("IsSymmMat")(op("JM")(a))) ; forall a in op("Fin")(3) : (op("IsImagMat")(op("WM")(a)) and op("IsSkewMat")(op("WM")(a))) ; forall a in op("Fin")(3) : (op("IsImagMat")(op("KM")(a)) and op("IsSkewMat")(op("KM")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("RW")(a)) and op("IsSkewMat")(op("RW")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("RK")(a)) and op("IsSkewMat")(op("RK")(a))) ; forall a in op("Fin")(3) : op("IsLorentzMat")(op("RW")(a)) ; forall a in op("Fin")(3) : op("IsLorentzMat")(op("JM")(a)) ; op("mComm")(op("RW")(0), op("RW")(1)) = op("RW")(2) ; op("mComm")(op("JM")(0), op("JM")(1)) = - op("RW")(2) ; op("mComm")(op("RW")(0), op("JM")(1)) = op("JM")(2) ; forall a in op("Fin")(3) : op("S_mat") op("J")(a) = - op("J")(a) op("S_mat") ; forall a in op("Fin")(3) : op("S_mat") op("J")(a) = op("gI") op("K")(a) ; forall a in op("Fin")(3) : op("S_mat") op("K")(a) = - op("K")(a) op("S_mat") ; forall a in op("Fin")(3) : op("S_mat") op("K")(a) = - op("gI") op("J")(a)
@basis D.QB.15.1, D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The cleared magic basis is orthonormal up to the factor two, conjugates the swap into the Lorentzian metric etaM, turns the twist into the transpose and certifies the universal bridge M2^dagger (T_op X) M2 = (M2^dagger X M2)^T. The four diagonal directions E0, P11, P22 and P33 and the six bivector directions EM, JM are real and symmetric; the six metric directions WM, KM are pure imaginary and skew; the real skew multiples RW and RK are real skew, and the Lorentzian combinations complete so(3,1) with the commutators RW0 RW1 = RW2, JM0 JM1 = -RW2 and RW0 JM1 = JM2. The swap is diagonalized by the magic basis and the ten metric directions split from the six bivector directions.
@phys etaM is the Lorentzian metric of the magic frame; its ten metric directions are the real symmetric diagonal and bivector generators, and its six bivector directions are the pure imaginary skew generators. The magic basis identifies the swap with the metric and the twist with the transpose, giving the exact 10:6 split and the so(4) and so(3,1) closure of the pair algebra.
@proof op("dagger")(op("M2")) op("M2") = op("qTwo") op("I4") ; op("M2") op("dagger")(op("M2")) = op("qTwo") op("I4") ; op("dagger")(op("M2")) op("S_mat") op("M2") = op("qTwo") op("etaM") ; op("mTranspose")(op("M2")) op("qTwist4") op("M2") = - op("qTwo") op("I4") ; op("mTranspose")(op("M2")) op("qTwist4") = - op("dagger")(op("M2")) ; op("qTwist4") op("M2") = - op("mConjE")(op("M2")) | [D.QB.15.1, D.BT.3.4, D.BT.3.3]
@proof forall X : op("Mat")(4) ; op("dagger")(op("M2")) op("T_op")(X) op("M2") = op("mTranspose")(op("dagger")(op("M2")) X op("M2")) | [D.QB.15.1, D.BT.3.4]
@proof (op("IsRealMat")(op("E0")) and op("IsSymmMat")(op("E0"))) ; (op("IsRealMat")(op("P11")) and op("IsSymmMat")(op("P11"))) ; (op("IsRealMat")(op("P22")) and op("IsSymmMat")(op("P22"))) ; (op("IsRealMat")(op("P33")) and op("IsSymmMat")(op("P33"))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("EM")(a)) and op("IsSymmMat")(op("EM")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("JM")(a)) and op("IsSymmMat")(op("JM")(a))) ; forall a in op("Fin")(3) : (op("IsImagMat")(op("WM")(a)) and op("IsSkewMat")(op("WM")(a))) ; forall a in op("Fin")(3) : (op("IsImagMat")(op("KM")(a)) and op("IsSkewMat")(op("KM")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("RW")(a)) and op("IsSkewMat")(op("RW")(a))) ; forall a in op("Fin")(3) : (op("IsRealMat")(op("RK")(a)) and op("IsSkewMat")(op("RK")(a))) | [D.QB.15.1, D.BT.3.3]
@proof forall a in op("Fin")(3) : op("IsLorentzMat")(op("RW")(a)) ; forall a in op("Fin")(3) : op("IsLorentzMat")(op("JM")(a)) ; op("mComm")(op("RW")(0), op("RW")(1)) = op("RW")(2) ; op("mComm")(op("JM")(0), op("JM")(1)) = - op("RW")(2) ; op("mComm")(op("RW")(0), op("JM")(1)) = op("JM")(2) | [D.QB.15.1, D.BT.3.3]
@proof forall a in op("Fin")(3) : op("S_mat") op("J")(a) = - op("J")(a) op("S_mat") ; forall a in op("Fin")(3) : op("S_mat") op("J")(a) = op("gI") op("K")(a) ; forall a in op("Fin")(3) : op("S_mat") op("K")(a) = - op("K")(a) op("S_mat") ; forall a in op("Fin")(3) : op("S_mat") op("K")(a) = - op("gI") op("J")(a) | [D.QB.15.1, D.BT.3.4]
@decl Qubiticks.QB15.QB15_magic_basis_metric_and_lorentz_split

@block D.QB.15.2 | Universal ADM Kerr Metric | Definition | Math
@type op("diag4") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("det4") : op("Mat")(4) -> bb(Q)[i] ; op("N2") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("gADM"), op("gInvN2") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("UK0"), op("UJ0") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("c2mS2"), op("twoCS") : bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("contractADM") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("diag4")(a, b, c, d)(0, 0) := a ; op("diag4")(a, b, c, d)(1, 1) := b ; op("diag4")(a, b, c, d)(2, 2) := c ; op("diag4")(a, b, c, d)(3, 3) := d ; op("diag4")(a, b, c, d)(i, j) := op("gZero") (else) ; op("det3c")(a, b, c, d, e, f, g, h, i) := a e i - f h - b d i - f g + c d h - e g ; op("det4")(M) := M(0, 0) op("det3c")(M(1, 1), M(1, 2), M(1, 3), M(2, 1), M(2, 2), M(2, 3), M(3, 1), M(3, 2), M(3, 3)) - M(0, 1) op("det3c")(M(1, 0), M(1, 2), M(1, 3), M(2, 0), M(2, 2), M(2, 3), M(3, 0), M(3, 2), M(3, 3)) + M(0, 2) op("det3c")(M(1, 0), M(1, 1), M(1, 3), M(2, 0), M(2, 1), M(2, 3), M(3, 0), M(3, 1), M(3, 3)) - M(0, 3) op("det3c")(M(1, 0), M(1, 1), M(1, 2), M(2, 0), M(2, 1), M(2, 2), M(3, 0), M(3, 1), M(3, 2)) ; op("N2")(Om2, sx, sy, sz) := Om2 + sx sx + sy sy + sz sz ; op("gADM")(Om2, sx, sy, sz)(0, 0) := op("gOne") ; op("gADM")(Om2, sx, sy, sz)(0, 3) := sx ; op("gADM")(Om2, sx, sy, sz)(1, 1) := op("gOne") ; op("gADM")(Om2, sx, sy, sz)(1, 3) := sy ; op("gADM")(Om2, sx, sy, sz)(2, 2) := op("gOne") ; op("gADM")(Om2, sx, sy, sz)(2, 3) := sz ; op("gADM")(Om2, sx, sy, sz)(3, 0) := sx ; op("gADM")(Om2, sx, sy, sz)(3, 1) := sy ; op("gADM")(Om2, sx, sy, sz)(3, 2) := sz ; op("gADM")(Om2, sx, sy, sz)(3, 3) := - Om2 ; op("gADM")(Om2, sx, sy, sz)(i, j) := op("gZero") (else) ; op("gInvN2")(Om2, sx, sy, sz)(0, 0) := op("N2")(Om2, sx, sy, sz) - sx sx ; op("gInvN2")(Om2, sx, sy, sz)(0, 1) := - sx sy ; op("gInvN2")(Om2, sx, sy, sz)(0, 2) := - sx sz ; op("gInvN2")(Om2, sx, sy, sz)(0, 3) := sx ; op("gInvN2")(Om2, sx, sy, sz)(1, 0) := - sx sy ; op("gInvN2")(Om2, sx, sy, sz)(1, 1) := op("N2")(Om2, sx, sy, sz) - sy sy ; op("gInvN2")(Om2, sx, sy, sz)(1, 2) := - sy sz ; op("gInvN2")(Om2, sx, sy, sz)(1, 3) := sy ; op("gInvN2")(Om2, sx, sy, sz)(2, 0) := - sx sz ; op("gInvN2")(Om2, sx, sy, sz)(2, 1) := - sy sz ; op("gInvN2")(Om2, sx, sy, sz)(2, 2) := op("N2")(Om2, sx, sy, sz) - sz sz ; op("gInvN2")(Om2, sx, sy, sz)(2, 3) := sz ; op("gInvN2")(Om2, sx, sy, sz)(3, 0) := sx ; op("gInvN2")(Om2, sx, sy, sz)(3, 1) := sy ; op("gInvN2")(Om2, sx, sy, sz)(3, 2) := sz ; op("gInvN2")(Om2, sx, sy, sz)(3, 3) := - op("gOne") ; op("gInvN2")(Om2, sx, sy, sz)(i, j) := op("gZero") (else) ; op("UK0")(C, S) := op("I4") - op("gI") S op("KM")(0) + (C - 1) op("KM")(0) op("KM")(0) ; op("UJ0")(C, S) := op("I4") - op("gI") S op("JM")(0) + (C - 1) op("JM")(0) op("JM")(0) ; op("c2mS2")(C, S) := C C - S S ; op("twoCS")(C, S) := 2 C S ; op("pCov")(p1, p2, p3, E)(0) := p1 ; op("pCov")(p1, p2, p3, E)(1) := p2 ; op("pCov")(p1, p2, p3, E)(2) := p3 ; op("pCov")(p1, p2, p3, E)(3) := - E ; op("pCov")(p1, p2, p3, E)(i) := 0 (else) ; op("contractADM")(Om2, sx, sy, sz, p1, p2, p3, E) := sum_(i = 0)^3 sum_(j = 0)^3 op("pCov")(p1, p2, p3, E)(i) op("gInvN2")(Om2, sx, sy, sz)(i, j) op("pCov")(p1, p2, p3, E)(j)
@basis D.QB.15.1, D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The universal ADM/Kerr metric has rows (1, 0, 0, sx), (0, 1, 0, sy), (0, 0, 1, sz), (sx, sy, sz, -Om2). The diagonal matrix diag4(a, b, c, d) is the diagonal with those four entries, det3c and det4 are the three- and four-dimensional Laplace determinants, and N2 = Om2 + sx^2 + sy^2 + sz^2 is the squared lapse. The cleared inverse gInvN2 is the adjugate of gADM with the lapse multiplied through; it has the explicit entries listed above with the last row (sx, sy, sz, -1). The two unitary twists UK0 and UJ0 are I4 - i S times the first twist generator plus (C - 1) times its square, with the Kerr K(0) and Janus J(0) directions. c2mS2 is C^2 - S^2, twoCS is 2 C S, pCov is the covariant four-momentum (p1, p2, p3, -E), gsumL is the right-nested Gaussian list sum and contractADM is the double sum pCov_i gInvN2_ij pCov_j.
@phys The metric is the universal ADM/Kerr metric; the lapse N2 and the shift vector (sx, sy, sz) are the metric data, and the cleared inverse is the exact adjugate without a single division. The two twists UK0 and UJ0 rotate the metric into the Kerr ergosphere and the Janus frame; the covariant contraction is the AR-Dirac mass-shell quadratic, and the twists are the unitary rotations whose conjugated etaM gives the shear and wind of the core. The ADM/Kerr metric, the Janus twist and the AR-Dirac mass-shell identification are physical readout identifications evaluated on the corpus pair algebra.
@decl Qubiticks.QB15.diag4
@decl Qubiticks.QB15.det3c
@decl Qubiticks.QB15.det4
@decl Qubiticks.QB15.N2
@decl Qubiticks.QB15.gADM
@decl Qubiticks.QB15.gInvN2
@decl Qubiticks.QB15.UK0
@decl Qubiticks.QB15.UJ0
@decl Qubiticks.QB15.c2mS2
@decl Qubiticks.QB15.twoCS
@decl Qubiticks.QB15.pCov
@decl Qubiticks.QB15.gsumL
@decl Qubiticks.QB15.contractADM

@block T.QB.15.2 | Kerr ADM Metric Shell and Janus Twist | Theorem | Math
@stmt forall Om2, sx, sy, sz : bb(Q)[i] ; op("gADM")(Om2, sx, sy, sz) = op("toMagic")(op("PiR")) - Om2 op("toMagic")(op("PiV")) + sy op("JM")(0) + sx op("JM")(1) + - sz op("JM")(2) ; forall Om2, sx, sy, sz : bb(Q)[i] ; op("gADM")(Om2, sx, sy, sz) op("gInvN2")(Om2, sx, sy, sz) = op("N2")(Om2, sx, sy, sz) op("I4") ; forall Om2, sx, sy, sz : bb(Q)[i] ; op("gInvN2")(Om2, sx, sy, sz) op("gADM")(Om2, sx, sy, sz) = op("N2")(Om2, sx, sy, sz) op("I4") ; forall Om2, sx, sy, sz : bb(Q)[i] ; op("det4")(op("gADM")(Om2, sx, sy, sz)) = - op("N2")(Om2, sx, sy, sz) ; forall Om2, sx, sy, sz, p1, p2, p3, E : bb(Q)[i] ; op("contractADM")(Om2, sx, sy, sz, p1, p2, p3, E) = op("N2")(Om2, sx, sy, sz) p1 p1 + p2 p2 + p3 p3 - E + sx p1 + sy p2 + sz p3 E + sx p1 + sy p2 + sz p3 ; forall C, S : bb(Q)[i] ; op("UK0")(C, S) op("etaM") op("dagger")(op("UK0")(C, S)) = op("diag4")(op("gOne"), op("c2mS2")(C, S), op("gOne"), - op("c2mS2")(C, S)) + op("twoCS")(C, S) op("JM")(0) ; forall C, S : bb(Q)[i] ; op("UJ0")(C, S) op("etaM") op("dagger")(op("UJ0")(C, S)) = op("diag4")(op("gOne"), op("c2mS2")(C, S), op("gOne"), - op("c2mS2")(C, S)) - op("twoCS")(C, S) op("KM")(0)
@basis D.QB.15.2, D.QB.15.1, D.BT.3.4, D.BT.3.3, D.BT.1.1
@math The universal ADM/Kerr metric is reconstructed in the magic basis from the two diagonal projectors toMagic PiR and toMagic PiV and the three Janus directions JM0, JM1 and JM2. The cleared inverse gInvN2 is the exact adjugate: its left and right products with gADM equal N2 times the identity. The determinant is -N2 and the covariant contraction equals N2 times p1^2 + p2^2 + p3^2 minus (E + s times p)^2. The unitary twists UK0 and UJ0 conjugate etaM into the diag(1, C^2 - S^2, 1, -(C^2 - S^2)) metric plus 2 C S times JM0 or minus 2 C S times KM0.
@phys The ADM/Kerr metric is the universal metric on the pair space; N2 is the squared lapse and (sx, sy, sz) is the shift. The cleared inverse is the exact inverse without a division, so the AR-Dirac mass shell is the quadratic N2 p^2 - (E + s p)^2. The Kerr twist UK0 and the Janus twist UJ0 are the unitary rotations that map etaM to the ergosphere metric and its Janus mirror.
@proof forall Om2, sx, sy, sz : bb(Q)[i] ; op("gADM")(Om2, sx, sy, sz) = op("toMagic")(op("PiR")) - Om2 op("toMagic")(op("PiV")) + sy op("JM")(0) + sx op("JM")(1) + - sz op("JM")(2) | [D.QB.15.2, D.QB.15.1, D.BT.3.4, D.BT.3.3]
@proof forall Om2, sx, sy, sz : bb(Q)[i] ; op("gADM")(Om2, sx, sy, sz) op("gInvN2")(Om2, sx, sy, sz) = op("N2")(Om2, sx, sy, sz) op("I4") ; forall Om2, sx, sy, sz : bb(Q)[i] ; op("gInvN2")(Om2, sx, sy, sz) op("gADM")(Om2, sx, sy, sz) = op("N2")(Om2, sx, sy, sz) op("I4") | [D.QB.15.2, D.BT.3.3, D.BT.1.1]
@proof forall Om2, sx, sy, sz : bb(Q)[i] ; op("det4")(op("gADM")(Om2, sx, sy, sz)) = - op("N2")(Om2, sx, sy, sz) ; forall Om2, sx, sy, sz, p1, p2, p3, E : bb(Q)[i] ; op("contractADM")(Om2, sx, sy, sz, p1, p2, p3, E) = op("N2")(Om2, sx, sy, sz) p1 p1 + p2 p2 + p3 p3 - E + sx p1 + sy p2 + sz p3 E + sx p1 + sy p2 + sz p3 | [D.QB.15.2, D.BT.3.3, D.BT.1.1]
@proof forall C, S : bb(Q)[i] ; op("UK0")(C, S) op("etaM") op("dagger")(op("UK0")(C, S)) = op("diag4")(op("gOne"), op("c2mS2")(C, S), op("gOne"), - op("c2mS2")(C, S)) + op("twoCS")(C, S) op("JM")(0) ; forall C, S : bb(Q)[i] ; op("UJ0")(C, S) op("etaM") op("dagger")(op("UJ0")(C, S)) = op("diag4")(op("gOne"), op("c2mS2")(C, S), op("gOne"), - op("c2mS2")(C, S)) - op("twoCS")(C, S) op("KM")(0) | [D.QB.15.2, D.BT.3.4, D.BT.3.3]
@decl Qubiticks.QB15.QB15_kerr_adm_metric_shell_and_janus_twist

@block D.QB.15.3 | Hermitian Core Pump | Definition | Math
@type op("Ddiag"), op("Osym"), op("Oanti"), op("HFpure"), op("HFfull") : op("Mat")(4) ; op("vZero") : [4] -> bb(Q)[i] ; op("mv") : op("Mat")(4) -> ([4] -> bb(Q)[i]) -> [4] -> bb(Q)[i] ; op("mpow") : op("Mat")(4) -> NN -> op("Mat")(4)
@semantics op("Ddiag") := op("diag4")(op("gOne"), - op("gOne"), op("gOne"), op("gOne")) ; op("Osym")(0, 1) := op("gOne") ; op("Osym")(0, 2) := op("gOne") ; op("Osym")(1, 0) := op("gOne") ; op("Osym")(1, 2) := - op("gOne") ; op("Osym")(2, 0) := op("gOne") ; op("Osym")(2, 1) := - op("gOne") ; op("Osym")(i, j) := op("gZero") (else) ; op("Oanti")(0, 3) := op("gOne") ; op("Oanti")(1, 3) := op("gOne") ; op("Oanti")(2, 3) := op("gOne") ; op("Oanti")(3, 0) := - op("gOne") ; op("Oanti")(3, 1) := - op("gOne") ; op("Oanti")(3, 2) := - op("gOne") ; op("Oanti")(i, j) := op("gZero") (else) ; op("HFpure") := op("Osym") + op("gI") op("Oanti") ; op("HFfull") := op("Ddiag") + op("HFpure") ; op("vZero")(0) := - op("gI") ; op("vZero")(3) := op("gOne") ; op("vZero")(i) := op("gZero") (else) ; op("mv")(A, v)(i) := sum_(j = 0)^3 A(i, j) v(j) ; op("mpow")(A, 0) := op("I4") ; op("mpow")(A, k + 1) := op("mpow")(A, k) A
@basis D.QB.15.2, D.QB.15.1, D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The Hermitian core pump is H_F = D_diag + O_sym + i O_anti. The diagonal part is diag(1, -1, 1, 1), O_sym is the symmetric metric shear with the three space-space off-diagonal pairs (0,1), (0,2) and (1,2) of opposite signs, and O_anti is the democratic Janus wind coupling the fourth direction to the first three with i. The pure pump HFpure = O_sym + i O_anti and the full pump HFfull = D_diag + HFpure. The zero-mode vector is vZero = (-i, 0, 0, 1), mv is the matrix-vector action and mpow is the right-multiplication power.
@phys The symmetric shear is the metric response of the core, the antisymmetric wind is the democratic Janus current, and the Hermitian combination is the pump whose discriminant-5 spectrum has the massless zero mode. The full pump D_diag + O_sym + i O_anti is the core duality operator whose characteristic polynomial and trace moments are the pump invariants.
@decl Qubiticks.QB15.Ddiag
@decl Qubiticks.QB15.Osym
@decl Qubiticks.QB15.Oanti
@decl Qubiticks.QB15.HFpure
@decl Qubiticks.QB15.HFfull
@decl Qubiticks.QB15.vZero
@decl Qubiticks.QB15.mv
@decl Qubiticks.QB15.mpow

@block T.QB.15.3 | Hermitian Core Shear Wind and Zero Mode | Theorem | Math
@stmt op("Osym") = op("EM")(0) - op("EM")(1) - op("EM")(2) ; op("gI") op("Oanti") = - op("KM")(0) + - op("KM")(1) + op("KM")(2) ; op("mComm")(op("Osym"), op("gI") op("Oanti")) = 2 op("gI") op("JM")(1) ; op("mpow")(op("HFpure"), 4) + - 6 op("mpow")(op("HFpure"), 2) + 5 op("I4") = op("mZero")(4) ; op("mTr")(op("HFpure")) = op("gZero") ; op("mTr")(op("mpow")(op("HFpure"), 2)) = 12 ; op("mTr")(op("mpow")(op("HFpure"), 4)) = 52 ; op("det4")(op("HFpure")) = 5 ; forall i in op("Fin")(4) : op("mv")(op("HFfull"), op("vZero"))(i) = op("gZero") ; op("mTr")(op("HFfull")) = 2 ; op("mTr")(op("mpow")(op("HFfull"), 2)) = 16 ; op("det4")(op("HFfull")) = op("gZero") ; op("mpow")(op("HFfull"), 4) + - 2 op("mpow")(op("HFfull"), 3) + - 6 op("mpow")(op("HFfull"), 2) + 8 op("HFfull") = op("mZero")(4)
@basis D.QB.15.3, D.QB.15.2, D.QB.15.1, D.BT.3.3, D.BT.3.4, D.BT.1.1
@math The Hermitian core shear Osym is EM0 minus EM1 minus EM2 and the wind i Oanti is -KM0 - KM1 + KM2; their commutator is 2 i JM1. The pure pump HFpure = Osym + i Oanti obeys HFpure^4 - 6 HFpure^2 + 5 I4 = 0, so its spectrum is the discriminant-5 pair ±1, ±sqrt5; its traces are 0, 12 and 52 and its determinant is 5. The full pump HFfull = D_diag + HFpure has the massless zero mode vZero = (-i, 0, 0, 1), trace 2, trace-square 16, determinant 0, and characteristic polynomial HFfull^4 - 2 HFfull^3 - 6 HFfull^2 + 8 HFfull = 0.
@phys The symmetric shear and democratic wind are the metric and current parts of the core pump. The pure pump has the discriminant-5 spectrum with the massless zero mode at the boundary; the full pump D_diag + O_sym + i O_anti carries the massless zero mode and the fourth-order characteristic polynomial. The zero mode is the intersection of the shear and wind kernels, the massless boundary of the core duality.
@proof op("Osym") = op("EM")(0) - op("EM")(1) - op("EM")(2) ; op("gI") op("Oanti") = - op("KM")(0) + - op("KM")(1) + op("KM")(2) ; op("mComm")(op("Osym"), op("gI") op("Oanti")) = 2 op("gI") op("JM")(1) | [D.QB.15.3, D.QB.15.1, D.BT.3.3]
@proof op("mpow")(op("HFpure"), 4) + - 6 op("mpow")(op("HFpure"), 2) + 5 op("I4") = op("mZero")(4) ; op("mTr")(op("HFpure")) = op("gZero") ; op("mTr")(op("mpow")(op("HFpure"), 2)) = 12 ; op("mTr")(op("mpow")(op("HFpure"), 4)) = 52 ; op("det4")(op("HFpure")) = 5 | [D.QB.15.3, D.BT.3.3, D.BT.3.4]
@proof forall i in op("Fin")(4) : op("mv")(op("HFfull"), op("vZero"))(i) = op("gZero") | [D.QB.15.3, D.BT.3.3]
@proof op("mTr")(op("HFfull")) = 2 ; op("mTr")(op("mpow")(op("HFfull"), 2)) = 16 ; op("det4")(op("HFfull")) = op("gZero") ; op("mpow")(op("HFfull"), 4) + - 2 op("mpow")(op("HFfull"), 3) + - 6 op("mpow")(op("HFfull"), 2) + 8 op("HFfull") = op("mZero")(4) | [D.QB.15.3, D.QB.15.2, D.BT.3.3]
@decl Qubiticks.QB15.QB15_hermitian_core_shear_wind_and_zero_mode

-/

end QB15

end Qubiticks
