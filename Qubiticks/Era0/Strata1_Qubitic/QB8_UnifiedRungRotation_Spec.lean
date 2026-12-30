import Qubiticks.Era0.Strata1_Qubitic.QB3_CartanClosureAndVacuumDrop_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.8 — SPEC: the unified rung rotation.

The six antisymmetric 10:6 generators of the pair space, the rung-1
future-bit lift ι_fut(ρ_1) = ρ_1 ⊗ I_2/2, the unified Janus rotations
U_J1 and U_K3, and the three cleared share families: the
antisymmetry-tripotency-rung-1 horizon lift, the unified Janus horizon
rotation with its unit-circle collapse, and the Werner-family conformal
collapse with its four corner corollaries.

Everything is exact rational arithmetic on the pair-space Gaussian shares.
The symbolic trace identities are stated division-free over the exact
rational shares in fully cleared integer form and carry no measured
value; the concrete matrix checks anchor the cleared shares to the
literal 4 x 4 matrices at the anchors.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace Qubiticks

namespace QB8

open Qubiticks

/-! ## A. the rung-1 future-bit lift -/

/-- The rung-1 future-bit lift: ι_fut(ρ_1) = ρ_1 ⊗ I_2/2 for
ρ_1(r_x, r_y, r_z) = (I_2 + r_x σ_1 + r_y σ_2 + r_z σ_3)/2, as an
explicit 4 x 4 matrix over the exact rational shares: diagonal
((1+r_z)/4, (1+r_z)/4, (1−r_z)/4, (1−r_z)/4), upper off-diagonal
(0,2) = (1,3) = (r_x − i r_y)/4, lower off-diagonal
(2,0) = (3,1) = (r_x + i r_y)/4, all other entries zero. -/
def rung1 (rx ry rz : RatV3) : Mat4 :=
  fun i j =>
    if i = j then
      (if i.val = 0 ∨ i.val = 1 then
         gOfRat (qMul qQuarter (qAdd qOne rz))
       else
         gOfRat (qMul qQuarter (qSub qOne rz)))
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then
      gSub (gOfRat (qMul qQuarter rx)) (gMul (gOfRat (qMul qQuarter ry)) gI)
    else if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 1) then
      gAdd (gOfRat (qMul qQuarter rx)) (gMul (gOfRat (qMul qQuarter ry)) gI)
    else
      gZero

/-- Four times the trace of the rung-1 lift, cleared:
4·tr(ι_fut) = (1+r_z) + (1+r_z) + (1−r_z) + (1−r_z). -/
def rung1Tr4 (rx ry rz : RatV3) : RatV3 :=
  (qAdd (qAdd (qAdd qOne rz) (qAdd qOne rz))
    (qAdd (qSub qOne rz) (qSub qOne rz)))

/-- Eight times the vector share of the rung-1 lift, cleared:
8·tr(Π_V · ι_fut) = (1+r_z) + (1−r_z). -/
def rung1TrV8 (rx ry rz : RatV3) : RatV3 :=
  (qAdd (qAdd qOne rz) (qSub qOne rz))

/-- Eight times the reflection share of the rung-1 lift, cleared:
8·tr(Π_R · ι_fut) = 2(1+r_z) + (1+r_z) + (1−r_z) + 2(1−r_z). -/
def rung1TrR8 (rx ry rz : RatV3) : RatV3 :=
  (qAdd (qAdd (qMul (qOfInt 2) (qAdd qOne rz)) (qAdd qOne rz))
    (qAdd (qSub qOne rz) (qMul (qOfInt 2) (qSub qOne rz))))

/-- Eight times the purity of the rung-1 lift, cleared:
8·tr(ι_fut²) = (1+r_z)² + (1−r_z)² + 2(r_x² + r_y²). -/
def rung1Sq8 (rx ry rz : RatV3) : RatV3 :=
  (qAdd (qAdd (qMul (qAdd qOne rz) (qAdd qOne rz))
              (qMul (qSub qOne rz) (qSub qOne rz)))
    (qMul (qOfInt 2) (qAdd (qMul rx rx) (qMul ry ry))))

/-! ## B. the unified Janus rotations -/

/-- The unified Janus rotation about the first antisymmetric pair:
U_J1(C, S) = I_4 − i S J_1 + (C − 1) J_1² with J_1 = QB3.Jv 0 =
(P₂₃ − P₃₂)/2.  Since J_1 is purely imaginary, −i S J_1 is purely
real, so U_J1 has real entries. -/
def U_J1 (C S : RatV3) : Mat4 :=
  mAdd (mOne 4)
    (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Jv 0))
      (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Jv 0) (QB3.Jv 0))))

/-- The ×32-cleared Janus vector share: thirty-two times the vector
share tr(Π_V · U_J1 · ι_fut · U_J1†), expanded over the support of the
lift into the two cleared row brackets and the cross bracket, all with
integer coefficients. -/
def janusTrace8 (rx ry rz C S : RatV3) : RatV3 :=
  let dpl := qAdd qOne rz
  let dml := qSub qOne rz
  let a0 := qNeg S
  let a1 := qAdd C qOne
  let a2 := qSub qOne C
  let a3 := S
  let b0 := S
  let b1 := qSub qOne C
  let b2 := qAdd C qOne
  let b3 := qNeg S
  let qa :=
    qMul dpl
      (qSub (qAdd (qAdd (qMul a0 a0) (qMul a1 a1))
               (qAdd (qMul b0 b0) (qMul b1 b1)))
        (qMul (qOfInt 2) (qAdd (qMul b0 a0) (qMul b1 a1))))
  let qb :=
    qMul dml
      (qSub (qAdd (qAdd (qMul a2 a2) (qMul a3 a3))
               (qAdd (qMul b2 b2) (qMul b3 b3)))
        (qMul (qOfInt 2) (qAdd (qMul b2 a2) (qMul b3 a3))))
  let xbr :=
    qSub (qAdd (qAdd (qMul a0 a2) (qMul a1 a3))
           (qAdd (qMul b0 b2) (qMul b1 b3)))
      (qAdd (qAdd (qMul a0 b2) (qMul a1 b3))
        (qAdd (qMul a2 b0) (qMul a3 b1)))
  qAdd (qAdd qa qb) (qMul rx (qMul (qOfInt 2) xbr))

/-! ## C. the Werner-family conformal rotation -/

/-- The unified Janus rotation about the third pair direction:
U_K3(C, S) = I_4 − i S K_3 + (C − 1) K_3² with K_3 = QB3.Kv 2 =
(P₀₃ − P₃₀)/2 = diag(0, −1, 1, 0), which collapses to
diag(1, C + i S, C − i S, 1). -/
def U_K3 (C S : RatV3) : Mat4 :=
  mAdd (mOne 4)
    (mAdd (mScale (gNeg (gMul gI (gOfRat S))) (QB3.Kv 2))
      (mScale (gOfRat (qSub C qOne)) (mMul (QB3.Kv 2) (QB3.Kv 2))))

/-- The ×6-cleared Werner collapse: six times the vector share
tr(Π_V · U_K3 · ρ_W(p) · U_K3†) for the 2T-twirled Werner state
ρ_W(p) = ((1−p)/3) Π_R + p Π_V. -/
def wernerSix (p C S : RatV3) : RatV3 :=
  (qSub (qMul (qAdd (qMul C C) (qMul S S)) (qAdd qOne (qMul (qOfInt 2) p)))
    (qMul (qSub (qMul C C) (qMul S S)) (qSub qOne (qMul (qOfInt 4) p))))

/-- The unit-circle reduction of the cleared Werner collapse: under
C² + S² = 1 the ×6 share collapses to 6p + 2S² − 8pS². -/
def wernerUnitRed (p S : RatV3) : RatV3 :=
  (qAdd (qAdd (qMul (qOfInt 6) p) (qMul (qOfInt 2) (qMul S S)))
    (qNeg (qMul (qOfInt 8) (qMul p (qMul S S)))))

/-! ## D. the three statements -/

/-- The six-generator antisymmetry-tripotency block and the rung-1
horizon lift: every one of the six antisymmetric 10:6 generators
J_1, J_2, J_3, K_1, K_2, K_3 is Hermitian, tripotent and has squared
trace two; the cleared rung-1 shares read 4, 2, 6 and the cleared
purity; and the three concrete matrix anchors close exactly. -/
def QB8_antisym_tripotency_and_rung1_horizon_lift_stmt : Prop :=
  (mHerm (QB3.Jv 0) ∧
   mEq (mMul (QB3.Jv 0) (mMul (QB3.Jv 0) (QB3.Jv 0))) (QB3.Jv 0) ∧
   gEq (tr4 (mMul (QB3.Jv 0) (QB3.Jv 0))) (gOfRat qTwo)) ∧
  (mHerm (QB3.Jv 1) ∧
   mEq (mMul (QB3.Jv 1) (mMul (QB3.Jv 1) (QB3.Jv 1))) (QB3.Jv 1) ∧
   gEq (tr4 (mMul (QB3.Jv 1) (QB3.Jv 1))) (gOfRat qTwo)) ∧
  (mHerm (QB3.Jv 2) ∧
   mEq (mMul (QB3.Jv 2) (mMul (QB3.Jv 2) (QB3.Jv 2))) (QB3.Jv 2) ∧
   gEq (tr4 (mMul (QB3.Jv 2) (QB3.Jv 2))) (gOfRat qTwo)) ∧
  (mHerm (QB3.Kv 0) ∧
   mEq (mMul (QB3.Kv 0) (mMul (QB3.Kv 0) (QB3.Kv 0))) (QB3.Kv 0) ∧
   gEq (tr4 (mMul (QB3.Kv 0) (QB3.Kv 0))) (gOfRat qTwo)) ∧
  (mHerm (QB3.Kv 1) ∧
   mEq (mMul (QB3.Kv 1) (mMul (QB3.Kv 1) (QB3.Kv 1))) (QB3.Kv 1) ∧
   gEq (tr4 (mMul (QB3.Kv 1) (QB3.Kv 1))) (gOfRat qTwo)) ∧
  (mHerm (QB3.Kv 2) ∧
   mEq (mMul (QB3.Kv 2) (mMul (QB3.Kv 2) (QB3.Kv 2))) (QB3.Kv 2) ∧
   gEq (tr4 (mMul (QB3.Kv 2) (QB3.Kv 2))) (gOfRat qTwo)) ∧
  (∀ rx ry rz : RatV3, qEq (rung1Tr4 rx ry rz) (qOfInt 4)) ∧
  (∀ rx ry rz : RatV3, qEq (rung1TrV8 rx ry rz) (qOfInt 2)) ∧
  (∀ rx ry rz : RatV3, qEq (rung1TrR8 rx ry rz) (qOfInt 6)) ∧
  (∀ rx ry rz : RatV3,
    qEq (rung1Sq8 rx ry rz)
      (qAdd (qOfInt 2)
        (qMul (qOfInt 2) (qAdd (qMul rx rx) (qAdd (qMul ry ry) (qMul rz rz)))))) ∧
  (mEq (rung1 qZero qZero qZero) (mScale gQuarter (mOne 4))) ∧
  (mEq (rung1 qOne qZero qZero) (mScale gQuarter (mAdd (mOne 4) (P 1 0)))) ∧
  (gEq (tr4 (mMul (rung1 qOne qZero qZero) (rung1 qOne qZero qZero)))
    (gOfRat (⟨1, 2, by decide⟩ : RatV3)))

/-- The unified Janus horizon rotation: the ×32-cleared vector share of
the Janus-rotated rung-1 lift is 8(C² + S²) + 16 r_x C S for every
share, so on the unit circle the cleared vector share is 8 + 16 r_x C S
and the cleared gap identity 8 − janus = −16 r_x C S closes; the three
concrete witnesses at r_x = 1 read 1/4, 49/100 and 1/100. -/
def QB8_unified_janus_horizon_rotation_stmt : Prop :=
  (∀ rx ry rz C S : RatV3,
    qEq (janusTrace8 rx ry rz C S)
      (qAdd (qMul (qOfInt 8) (qAdd (qMul C C) (qMul S S)))
        (qMul (qOfInt 16) (qMul rx (qMul C S))))) ∧
  (∀ rx ry rz C S : RatV3,
    qEq (qAdd (qMul C C) (qMul S S)) qOne →
    qEq (janusTrace8 rx ry rz C S)
      (qAdd (qOfInt 8) (qMul (qOfInt 16) (qMul rx (qMul C S)))) ∧
    qEq (qSub (qOfInt 8) (janusTrace8 rx ry rz C S))
      (qNeg (qMul (qOfInt 16) (qMul rx (qMul C S))))) ∧
  (gEq
    (tr4 (mMul PiV
      (mMul (U_J1 qOne qZero)
        (mMul (rung1 qOne qZero qZero) (dagger (U_J1 qOne qZero))))))
    (gOfRat qQuarter)) ∧
  (gEq
    (tr4 (mMul PiV
      (mMul (U_J1 (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3))
        (mMul (rung1 qOne qZero qZero)
          (dagger (U_J1 (⟨3, 5, by decide⟩ : RatV3) (⟨4, 5, by decide⟩ : RatV3)))))))
    (gOfRat (⟨49, 100, by decide⟩ : RatV3))) ∧
  (gEq
    (tr4 (mMul PiV
      (mMul (U_J1 (⟨3, 5, by decide⟩ : RatV3) (qNeg (⟨4, 5, by decide⟩ : RatV3)))
        (mMul (rung1 qOne qZero qZero)
          (dagger (U_J1 (⟨3, 5, by decide⟩ : RatV3) (qNeg (⟨4, 5, by decide⟩ : RatV3))))))))
    (gOfRat (⟨1, 100, by decide⟩ : RatV3)))

/-- The Werner-family conformal collapse: the ×6-cleared vector share
of the conformally rotated Werner state is 6p(C² + S²) + (1 − 4p)S²
for every share; on the unit circle the gap identity
3(1 − 4 p_V') = (1 − 4p)(3 − 4S²) closes, the two corner collapses
(4S² = 3 and 4p = 1) both force the circular share 1/4, the matter
floor reads 3 p_V' = S², the pole reads p_V' = C², and the full
rotation reads 3(1 − 4 p_V') = −(1 − 4p). -/
def QB8_werner_family_conformal_collapse_stmt : Prop :=
  (∀ p C S : RatV3,
    qEq (wernerSix p C S)
      (qAdd (qMul (qOfInt 6) (qMul p (qAdd (qMul C C) (qMul S S))))
        (qMul (qOfInt 2) (qMul (qSub qOne (qMul (qOfInt 4) p)) (qMul S S))))) ∧
  (∀ p C S : RatV3,
    qEq (qAdd (qMul C C) (qMul S S)) qOne →
    qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qMul (qSub qOne (qMul (qOfInt 4) p))
        (qSub (qOfInt 3) (qMul (qOfInt 4) (qMul S S))))) ∧
  (∀ p C S : RatV3,
    qEq (qAdd (qMul C C) (qMul S S)) qOne →
    qEq (qMul (qOfInt 4) (qMul S S)) (qOfInt 3) →
    qEq (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3)) ∧
  (∀ p C S : RatV3,
    qEq (qAdd (qMul C C) (qMul S S)) qOne →
    qEq (qMul (qOfInt 4) p) qOne →
    qEq (qMul (qOfInt 2) (wernerSix p C S)) (qOfInt 3)) ∧
  (∀ C S : RatV3, qEq (wernerSix qZero C S) (qMul (qOfInt 2) (qMul S S))) ∧
  (∀ C S : RatV3, qEq (wernerSix (qOfInt 1) C S) (qMul (qOfInt 6) (qMul C C))) ∧
  (∀ p C S : RatV3,
    qEq (qAdd (qMul C C) (qMul S S)) qOne →
    qEq (qMul S S) qOne →
    qEq (qSub (qOfInt 3) (qMul (qOfInt 2) (wernerSix p C S)))
      (qNeg (qSub qOne (qMul (qOfInt 4) p))))

/-! ## E. the block cards

@block D.QB.8.1 | Rung-1 Future-Bit Lift and the Antisymmetric Generators | Definition | Math
@type op("rung1") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("rung1Tr4"), op("rung1TrV8"), op("rung1TrR8"), op("rung1Sq8") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("Jv"), op("Kv") : bb(N) -> op("Mat")(4)
@semantics op("rung1")(r_x, r_y, r_z) := op("rho_1")(r_x, r_y, r_z) op("kron")(op("I_2"), 1/2) ; op("rung1")(r_x, r_y, r_z)(0, 0) := (1 + r_z)/4 ; op("rung1")(r_x, r_y, r_z)(1, 1) := (1 + r_z)/4 ; op("rung1")(r_x, r_y, r_z)(2, 2) := (1 - r_z)/4 ; op("rung1")(r_x, r_y, r_z)(3, 3) := (1 - r_z)/4 ; op("rung1")(r_x, r_y, r_z)(0, 2) := (r_x - i r_y)/4 ; op("rung1")(r_x, r_y, r_z)(1, 3) := (r_x - i r_y)/4 ; op("rung1")(r_x, r_y, r_z)(2, 0) := (r_x + i r_y)/4 ; op("rung1")(r_x, r_y, r_z)(3, 1) := (r_x + i r_y)/4 ; op("rung1")(r_x, r_y, r_z)(i, j) := 0 (i != j and not (i = 0 and j = 2) and not (i = 1 and j = 3) and not (i = 2 and j = 0) and not (i = 3 and j = 1) and not (i = j)) ; op("rung1Tr4")(r_x, r_y, r_z) := 4 op("tr4")(op("rung1")(r_x, r_y, r_z)) ; op("rung1TrV8")(r_x, r_y, r_z) := 8 op("tr4")(op("PiV") op("rung1")(r_x, r_y, r_z)) ; op("rung1TrR8")(r_x, r_y, r_z) := 8 op("tr4")(op("PiR") op("rung1")(r_x, r_y, r_z)) ; op("rung1Sq8")(r_x, r_y, r_z) := 8 op("tr4")(op("rung1")(r_x, r_y, r_z) op("rung1")(r_x, r_y, r_z)) ; op("Jv")(i) := op("Jv")(i) ; op("Kv")(i) := op("Kv")(i)
@basis D.QB.3.1, D.BT.3.3, D.QB.1.1
@math The rung-1 future-bit lift is the Kronecker product of the one-qubit density matrix with the maximally mixed second qubit, an explicit four-by-four matrix over the exact rational shares. The four cleared share families are the trace, the vector share, the reflection share and the purity, each cleared to integer coefficients; the six antisymmetric generators are the three single spatial rotation pairs and the three weak pairs of the Cartan closure.
@phys The lift carries the first rung of the Janus ladder into the future bit; its cleared shares are the exact pair-space reads of the lifted state, and the six generators are the antisymmetric directions whose tripotency drives the rung rotation.
@decl Qubiticks.QB8.rung1
@decl Qubiticks.QB8.rung1Tr4
@decl Qubiticks.QB8.rung1TrV8
@decl Qubiticks.QB8.rung1TrR8
@decl Qubiticks.QB8.rung1Sq8

@block T.QB.8.1 | Antisymmetry, Tripotency and the Rung-1 Horizon Lift | Theorem | Math
@stmt op("mHerm")(op("Jv")(0)) ; op("Jv")(0) op("Jv")(0) op("Jv")(0) = op("Jv")(0) ; op("tr4")(op("Jv")(0) op("Jv")(0)) = 2 ; op("mHerm")(op("Jv")(1)) ; op("mHerm")(op("Jv")(2)) ; op("mHerm")(op("Kv")(0)) ; op("mHerm")(op("Kv")(1)) ; op("mHerm")(op("Kv")(2)) ; op("Kv")(2) op("Kv")(2) op("Kv")(2) = op("Kv")(2) ; op("tr4")(op("Kv")(2) op("Kv")(2)) = 2 ; forall r_x, r_y, r_z : bb(Q)[i] ; op("rung1Tr4")(r_x, r_y, r_z) = 4 ; op("rung1TrV8")(r_x, r_y, r_z) = 2 ; op("rung1TrR8")(r_x, r_y, r_z) = 6 ; op("rung1Sq8")(r_x, r_y, r_z) = 2 + 2 (r_x^2 + r_y^2 + r_z^2) ; op("rung1")(0, 0, 0) = op("gQuarter") op("mOne")(4) ; op("rung1")(1, 0, 0) = op("gQuarter") op("mOne")(4) + op("P")(1, 0) ; op("tr4")(op("rung1")(1, 0, 0) op("rung1")(1, 0, 0)) = 1/2
@basis D.QB.8.1, D.QB.3.1, D.BT.3.4
@math All six antisymmetric generators are Hermitian, tripotent and have squared trace two, the three imaginary ones having purely real squares. The cleared rung-1 shares read four, two, six, and eight times the purity is two plus twice the squared Bloch norm. The circular lift is the maximally mixed matrix, the pure lift is one quarter of the identity plus the first pair flip, and its purity is one half.
@phys The six generators are the exact antisymmetry directions of the pair space; the rung-1 lift preserves the trace and splits it one quarter to the vector channel, and the horizon lift at the pure Bloch anchor reads one half purity.
@proof op("mHerm")(op("Jv")(0)) ; op("mHerm")(op("Jv")(1)) ; op("mHerm")(op("Jv")(2)) ; op("mHerm")(op("Kv")(0)) ; op("mHerm")(op("Kv")(1)) ; op("mHerm")(op("Kv")(2)) | [D.QB.8.1, D.QB.3.1]
@proof op("Jv")(0) op("Jv")(0) op("Jv")(0) = op("Jv")(0) ; op("Kv")(2) op("Kv")(2) op("Kv")(2) = op("Kv")(2) | [D.QB.8.1, D.QB.3.1]
@proof op("tr4")(op("Jv")(0) op("Jv")(0)) = 2 ; op("tr4")(op("Kv")(2) op("Kv")(2)) = 2 | [D.QB.8.1]
@proof forall r_x, r_y, r_z : bb(Q)[i] ; op("rung1Tr4")(r_x, r_y, r_z) = 4 ; op("rung1TrV8")(r_x, r_y, r_z) = 2 | [D.QB.8.1, D.BT.3.4]
@proof forall r_x, r_y, r_z : bb(Q)[i] ; op("rung1TrR8")(r_x, r_y, r_z) = 6 ; op("rung1Sq8")(r_x, r_y, r_z) = 2 + 2 (r_x^2 + r_y^2 + r_z^2) | [D.QB.8.1]
@proof op("rung1")(0, 0, 0) = op("gQuarter") op("mOne")(4) ; op("tr4")(op("rung1")(1, 0, 0) op("rung1")(1, 0, 0)) = 1/2 | [D.QB.8.1, D.BT.3.3]
@decl Qubiticks.QB8.QB8_antisym_tripotency_and_rung1_horizon_lift

@block D.QB.8.2 | Unified Janus Rotation and the Cleared Vector Share | Definition | Math
@type op("U_J1") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("janusTrace8") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("U_J1")(C, S) := I - i S op("Jv")(0) + (C - 1) op("Jv")(0)^2 ; op("janusTrace8")(r_x, r_y, r_z, C, S) := 32 op("tr4")(op("PiV") op("U_J1")(C, S) op("rung1")(r_x, r_y, r_z) op("U_J1")(C, S)^dagger)
@basis D.QB.8.1, D.QB.3.1, D.BT.3.4
@math The unified Janus rotation is the exact quadratic rotation about the first antisymmetric pair, real-entry by the pure imaginarity of the generator. The cleared share is thirty-two times the vector share of the rotated rung-1 lift, expanded over the support of the lift into the two cleared row brackets and the cross bracket, all with integer coefficients.
@phys The rotation moves the rung-1 state between the vector and reflection channels; the cleared share is the exact pair-space read of that move, with no division and no measured value.
@decl Qubiticks.QB8.U_J1
@decl Qubiticks.QB8.janusTrace8

@block T.QB.8.2 | Unified Janus Horizon Rotation | Theorem | Math
@stmt forall r_x, r_y, r_z, C, S : bb(Q)[i] ; op("janusTrace8")(r_x, r_y, r_z, C, S) = 8 (C^2 + S^2) + 16 r_x C S ; forall r_x, r_y, r_z, C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (op("janusTrace8")(r_x, r_y, r_z, C, S) = 8 + 16 r_x C S and 8 - op("janusTrace8")(r_x, r_y, r_z, C, S) = -16 r_x C S) ; op("tr4")(op("PiV") op("U_J1")(1, 0) op("rung1")(1, 0, 0) op("U_J1")(1, 0)^dagger) = 1/4 ; op("tr4")(op("PiV") op("U_J1")(3/5, 4/5) op("rung1")(1, 0, 0) op("U_J1")(3/5, 4/5)^dagger) = 49/100 ; op("tr4")(op("PiV") op("U_J1")(3/5, -4/5) op("rung1")(1, 0, 0) op("U_J1")(3/5, -4/5)^dagger) = 1/100
@basis D.QB.8.2, D.QB.8.1, D.BT.3.4
@math The cleared vector share of the Janus-rotated rung-1 lift is thirty-two times the vector share, equal to eight times the sum of squares plus sixteen times the Janus cross term, for every share. On the unit circle the cleared share is eight plus sixteen times the cross term, and the cleared gap is minus sixteen times the cross term. The three witnesses at the pure Bloch anchor read one quarter, forty-nine hundredths and one hundredth.
@phys The unified Janus rotation carries the rung-1 state across the horizon; the cleared share is the exact channel read, and the three witnesses are the identity and the two Pythagorean rotations of the Janus balance.
@proof forall r_x, r_y, r_z, C, S : bb(Q)[i] ; op("janusTrace8")(r_x, r_y, r_z, C, S) = 8 (C^2 + S^2) + 16 r_x C S | [D.QB.8.2, D.QB.8.1]
@proof forall r_x, r_y, r_z, C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (op("janusTrace8")(r_x, r_y, r_z, C, S) = 8 + 16 r_x C S) | [D.QB.8.2, D.BT.3.4]
@proof forall r_x, r_y, r_z, C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (8 - op("janusTrace8")(r_x, r_y, r_z, C, S) = -16 r_x C S) | [D.QB.8.2]
@proof op("tr4")(op("PiV") op("U_J1")(1, 0) op("rung1")(1, 0, 0) op("U_J1")(1, 0)^dagger) = 1/4 ; op("tr4")(op("PiV") op("U_J1")(3/5, 4/5) op("rung1")(1, 0, 0) op("U_J1")(3/5, 4/5)^dagger) = 49/100 ; op("tr4")(op("PiV") op("U_J1")(3/5, -4/5) op("rung1")(1, 0, 0) op("U_J1")(3/5, -4/5)^dagger) = 1/100 | [D.QB.8.2, D.BT.3.3]
@decl Qubiticks.QB8.QB8_unified_janus_horizon_rotation

@block D.QB.8.3 | Werner Conformal Rotation and the Cleared Collapse | Definition | Math
@type op("U_K3") : bb(Q)[i] times bb(Q)[i] -> op("Mat")(4) ; op("wernerSix"), op("wernerUnitRed") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("U_K3")(C, S) := I - i S op("Kv")(2) + (C - 1) op("Kv")(2)^2 = op("diag")(1, C + i S, C - i S, 1) ; op("wernerSix")(p, C, S) := 6 op("tr4")(op("PiV") op("U_K3")(C, S) op("werner")(p) op("U_K3")(C, S)^dagger) ; op("wernerUnitRed")(p, S) := 6 p + 2 S^2 - 8 p S^2
@basis D.QB.8.2, D.QB.3.1, D.BT.3.4
@math The conformal rotation about the third pair direction collapses to the exact diagonal with the two unimodular shares. The cleared collapse is six times the vector share of the conformally rotated twirled Werner state; on the unit circle it reduces to the quadratic in p and S.
@phys The Werner family rotates conformally into itself; the cleared collapse is the exact channel read of the rotated family, and the unit-circle reduction is the collapse of the two-circle constraint.
@decl Qubiticks.QB8.U_K3
@decl Qubiticks.QB8.wernerSix
@decl Qubiticks.QB8.wernerUnitRed

@block T.QB.8.3 | Werner-Family Conformal Collapse | Theorem | Math
@stmt forall p, C, S : bb(Q)[i] ; op("wernerSix")(p, C, S) = 6 p (C^2 + S^2) + 2 (1 - 4 p) S^2 ; forall p, C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (3 - 2 op("wernerSix")(p, C, S) = (1 - 4 p) (3 - 4 S^2)) ; forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (4 S^2 = 3)) ==> (2 op("wernerSix")(p, C, S) = 3) ; forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (4 p = 1)) ==> (2 op("wernerSix")(p, C, S) = 3) ; forall C, S : bb(Q)[i] ; op("wernerSix")(0, C, S) = 2 S^2 ; forall C, S : bb(Q)[i] ; op("wernerSix")(1, C, S) = 6 C^2 ; forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (S^2 = 1)) ==> (3 - 2 op("wernerSix")(p, C, S) = -(1 - 4 p))
@basis D.QB.8.3, D.QB.8.2, D.BT.3.4
@math The cleared collapse of the conformally rotated Werner family is the sum of the polar term and the gap-weighted sine square. On the unit circle the gap identity closes, both corner collapses force the circular share, the matter floor reads the sine square in threeths, the pole reads the cosine square, and the full rotation negates the gap.
@phys The Werner family collapses conformally under the pair rotation; the circular share is the fixed point of the two corner collapses, and the floor and pole reads are the matter and antimatter anchors of the same collapse.
@proof forall p, C, S : bb(Q)[i] ; op("wernerSix")(p, C, S) = 6 p (C^2 + S^2) + 2 (1 - 4 p) S^2 | [D.QB.8.3, D.QB.8.2]
@proof forall p, C, S : bb(Q)[i] ; (C^2 + S^2 = 1) ==> (3 - 2 op("wernerSix")(p, C, S) = (1 - 4 p) (3 - 4 S^2)) | [D.QB.8.3, D.BT.3.4]
@proof forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (4 S^2 = 3)) ==> (2 op("wernerSix")(p, C, S) = 3) ; forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (4 p = 1)) ==> (2 op("wernerSix")(p, C, S) = 3) | [D.QB.8.3]
@proof forall C, S : bb(Q)[i] ; op("wernerSix")(0, C, S) = 2 S^2 ; forall C, S : bb(Q)[i] ; op("wernerSix")(1, C, S) = 6 C^2 ; forall p, C, S : bb(Q)[i] ; ((C^2 + S^2 = 1) and (S^2 = 1)) ==> (3 - 2 op("wernerSix")(p, C, S) = -(1 - 4 p)) | [D.QB.8.3, D.QB.8.2]
@decl Qubiticks.QB8.QB8_werner_family_conformal_collapse
-/

end QB8

end Qubiticks