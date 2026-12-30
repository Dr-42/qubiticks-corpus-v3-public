import Qubiticks.Era1.Strata2_Bosonic.BO7b_BraggAndSymbolicFaraday_Spec
import Qubiticks.Core.RingKit

/-!
Era 1 • Strata 2 (Bosonic) — BO.8 — SPEC: the universal symbolic Faraday bivector.

BO.7b closed the Gaussian Bragg selection.  BO.6 closed the relativistic Faraday
bivector on four named field configurations.  Neither says anything about an
arbitrary field.  This tier does: the Faraday bivector is written directly in its
explicit 4x4 Gaussian-rational entries, and the three structural identities that
the numeric tier only sampled — the Pauli-sum match, the chirality commutant and
the square invariant — are stated for all six symbolic components at once.

Every entry is an exact Gaussian share.  No trigonometric function, no square
root, no measured value and no choice principle enters.
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace BO8

open Qubiticks

/-! ## A. the Faraday bivector, written out -/

/-- The imaginary share of a rational: the Gaussian share i r. -/
def gIm (r : RatV3) : GaussianRat := gMul gI (gOfRat r)

/-- The universal Lorentzian Faraday bivector, in explicit 4x4 Gaussian-rational
entries.  Row 0 is (B3 + iE3, 0, (B1 + E2) + i(E1 - B2), 0), row 1 is
(0, B3 - iE3, 0, (B1 - E2) - i(E1 + B2)), row 2 is
((B1 - E2) + i(E1 + B2), 0, -(B3 + iE3), 0) and row 3 is
(0, (B1 + E2) - i(E1 - B2), 0, -(B3 - iE3)). -/
def F_L (E1 E2 E3 B1 B2 B3 : RatV3) : Mat4 :=
  fun i j =>
    if i = 0 ∧ j = 0 then gAdd (gOfRat B3) (gIm E3)
    else if i = 0 ∧ j = 2 then gAdd (gOfRat (qAdd B1 E2)) (gIm (qSub E1 B2))
    else if i = 1 ∧ j = 1 then gSub (gOfRat B3) (gIm E3)
    else if i = 1 ∧ j = 3 then gSub (gOfRat (qSub B1 E2)) (gIm (qAdd E1 B2))
    else if i = 2 ∧ j = 0 then gAdd (gOfRat (qSub B1 E2)) (gIm (qAdd E1 B2))
    else if i = 2 ∧ j = 2 then gNeg (gAdd (gOfRat B3) (gIm E3))
    else if i = 3 ∧ j = 1 then gSub (gOfRat (qAdd B1 E2)) (gIm (qSub E1 B2))
    else if i = 3 ∧ j = 3 then gNeg (gSub (gOfRat B3) (gIm E3))
    else gZero

/-- The same bivector in the Pauli-sum form the numeric tier used:
B1 P10 + B2 P20 + B3 P30 + i (E1 P13 + E2 P23 + E3 P33). -/
def F_sum (E1 E2 E3 B1 B2 B3 : RatV3) : Mat4 :=
  mAdd (mAdd (mScale (gOfRat B1) (P 1 0)) (mScale (gOfRat B2) (P 2 0)))
    (mAdd (mScale (gOfRat B3) (P 3 0))
      (mAdd (mScale (gIm E1) (P 1 3))
        (mAdd (mScale (gIm E2) (P 2 3)) (mScale (gIm E3) (P 3 3)))))

/-- The squared magnetic invariant B^2 = B1^2 + B2^2 + B3^2. -/
def sqB (B1 B2 B3 : RatV3) : RatV3 := qAdd (qMul B1 B1) (qAdd (qMul B2 B2) (qMul B3 B3))

/-- The squared electric invariant E^2 = E1^2 + E2^2 + E3^2. -/
def sqE (E1 E2 E3 : RatV3) : RatV3 := qAdd (qMul E1 E1) (qAdd (qMul E2 E2) (qMul E3 E3))

/-- The Faraday pairing E . B = E1 B1 + E2 B2 + E3 B3. -/
def dotEB (E1 E2 E3 B1 B2 B3 : RatV3) : RatV3 :=
  qAdd (qMul E1 B1) (qAdd (qMul E2 B2) (qMul E3 B3))

/-! ## B. the three universal identities -/

/-- The explicit bivector is the Pauli sum, entrywise, for every field. -/
def BO8_faraday_matches_pauli_sum_stmt : Prop :=
  ∀ E1 E2 E3 B1 B2 B3 : RatV3,
    mEq (F_L E1 E2 E3 B1 B2 B3) (F_sum E1 E2 E3 B1 B2 B3)

/-- The bivector commutes with the chirality direction P 0 3 for every field. -/
def BO8_faraday_chiral_comm_stmt : Prop :=
  ∀ E1 E2 E3 B1 B2 B3 : RatV3,
    mEq (mMul (F_L E1 E2 E3 B1 B2 B3) (P 0 3))
        (mMul (P 0 3) (F_L E1 E2 E3 B1 B2 B3))

/-- The square of the bivector is the Maxwell invariant combination
(B^2 - E^2) I_4 + 2 i (E . B) P03, for every field. -/
def BO8_faraday_square_invariants_stmt : Prop :=
  ∀ E1 E2 E3 B1 B2 B3 : RatV3,
    mEq (mMul (F_L E1 E2 E3 B1 B2 B3) (F_L E1 E2 E3 B1 B2 B3))
        (mAdd (mScale (gOfRat (qSub (sqB B1 B2 B3) (sqE E1 E2 E3))) (mOne 4))
              (mScale (gMul (gOfRat qTwo) (gIm (dotEB E1 E2 E3 B1 B2 B3))) (P 0 3)))

/-! ## E. the block cards

The tier's public content is registered as one definition block and three theorem
blocks, numbered contiguously inside Stratum 2.

@block D.BO.8.1 | Universal Faraday Bivector and Maxwell Invariants | Definition | Math
@type op("gIm") : bb(Q)[i] -> bb(Q)[i] ; op("F_L"), op("F_sum") : (bb(Q)[i])^6 -> op("Mat")(4) ; op("sqB"), op("sqE") : (bb(Q)[i])^3 -> bb(Q)[i] ; op("dotEB") : (bb(Q)[i])^6 -> bb(Q)[i]
@semantics op("gIm")(r) := op("gI") r ; op("F_L")(E, B)_(0 0) := B_3 + op("gIm")(E_3) ; op("F_L")(E, B)_(0 2) := B_1 + E_2 + op("gIm")(E_1 - B_2) ; op("F_L")(E, B)_(1 1) := B_3 - op("gIm")(E_3) ; op("F_L")(E, B)_(1 3) := B_1 - E_2 - op("gIm")(E_1 + B_2) ; op("F_L")(E, B)_(2 0) := B_1 - E_2 + op("gIm")(E_1 + B_2) ; op("F_L")(E, B)_(2 2) := - B_3 + op("gIm")(E_3) ; op("F_L")(E, B)_(3 1) := B_1 + E_2 - op("gIm")(E_1 - B_2) ; op("F_L")(E, B)_(3 3) := - B_3 - op("gIm")(E_3) ; op("F_L")(E, B)_(i j) := 0 ; op("F_sum")(E, B) := B_1 P_(1 0) + B_2 P_(2 0) + B_3 P_(3 0) + i (E_1 P_(1 3) + E_2 P_(2 3) + E_3 P_(3 3)) ; op("sqB")(B) := B_1^2 + B_2^2 + B_3^2 ; op("sqE")(E) := E_1^2 + E_2^2 + E_3^2 ; op("dotEB")(E, B) := E_1 B_1 + E_2 B_2 + E_3 B_3
@basis D.BT.1.1, D.BT.3.3
@math The Faraday bivector is written twice: once in its explicit four-by-four Gaussian entries and once as the Pauli sum over the three magnetic and the three electric directions. The three invariants are the squared magnetic share, the squared electric share and the Faraday pairing.
@phys The explicit entries carry the Riemann-Silberstein doubling of the electromagnetic field, and the Pauli sum is that same bivector read in the chirality basis.
@decl Qubiticks.BO8.gIm
@decl Qubiticks.BO8.F_L
@decl Qubiticks.BO8.F_sum
@decl Qubiticks.BO8.sqB
@decl Qubiticks.BO8.sqE
@decl Qubiticks.BO8.dotEB

@block T.BO.8.1 | Explicit Bivector Equals the Pauli Sum | Theorem | Math
@stmt forall E_1, E_2, E_3, B_1, B_2, B_3 : bb(Q)[i] ; forall i, j : [4] ; op("F_L")(E, B)_(i j) = op("F_sum")(E, B)_(i j)
@basis D.BO.8.1, D.BT.3.3
@math The explicit bivector and the Pauli sum agree in all sixteen slots for every field: the four diagonal slots carry the three magnetic components with both chirality signs, and the four off-diagonal slots carry the electric and magnetic mixing.
@phys The two presentations of the bivector are interchangeable, so the explicit Riemann-Silberstein form may be used wherever the Pauli expansion is wanted and conversely.
@proof op("F_L")(E, B)_(0 0) = B_3 + op("gIm")(E_3) = op("F_sum")(E, B)_(0 0) | [D.BO.8.1]
@proof op("F_L")(E, B)_(0 2) = B_1 + E_2 + op("gIm")(E_1 - B_2) = op("F_sum")(E, B)_(0 2) | [D.BO.8.1]
@proof op("F_L")(E, B)_(1 1) = B_3 - op("gIm")(E_3) = op("F_sum")(E, B)_(1 1) | [D.BO.8.1]
@proof op("F_L")(E, B)_(i j) = 0 = op("F_sum")(E, B)_(i j) | [D.BO.8.1, D.BT.3.3]
@decl Qubiticks.BO8.BO8_faraday_matches_pauli_sum

@block T.BO.8.2 | Chiral Commutant of the Universal Bivector | Theorem | Math
@stmt forall E_1, E_2, E_3, B_1, B_2, B_3 : bb(Q)[i] ; forall i, j : [4] ; op("F_L")(E, B) P_(0 3)_(i j) = P_(0 3) op("F_L")(E, B)_(i j)
@basis D.BO.8.1, D.BT.3.3
@math The universal bivector commutes with the chirality direction in all sixteen slots. The chirality direction is diagonal with signature one, minus one, one, minus one, so the product is the entrywise scaling of the bivector and the two orders coincide.
@phys The bivector is block diagonal in the Riemann-Silberstein basis for every field, not merely for the sampled configurations of the previous tier.
@proof P_(0 3) = op("diag")(1, -1, 1, -1) | [D.BT.3.3]
@proof op("F_L")(E, B) P_(0 3)_(i j) = P_(0 3)_(j j) op("F_L")(E, B)_(i j) | [D.BT.3.3]
@proof P_(0 3) op("F_L")(E, B)_(i j) = P_(0 3)_(i i) op("F_L")(E, B)_(i j) | [D.BT.3.3]
@proof P_(0 3)_(i i) op("F_L")(E, B)_(i j) = P_(0 3)_(j j) op("F_L")(E, B)_(i j) | [D.BO.8.1]
@decl Qubiticks.BO8.BO8_faraday_chiral_comm

@block T.BO.8.3 | Universal Square Invariant of the Bivector | Theorem | Math
@stmt forall E_1, E_2, E_3, B_1, B_2, B_3 : bb(Q)[i] ; forall i, j : [4] ; op("F_L")(E, B) op("F_L")(E, B)_(i j) = op("sqB")(B) - op("sqE")(E) op("mOne")(4) + 2 op("gIm")(op("dotEB")(E, B)) P_(0 3)_(i j)
@basis D.BO.8.1, D.BT.3.3, D.BT.1.1
@math The square of the bivector is the Maxwell invariant combination in all sixteen slots: the squared magnetic share minus the squared electric share on the identity, plus twice i times the Faraday pairing on the chirality direction.
@phys The two classical electromagnetic invariants completely determine the square of the field bivector, which is the algebraic statement behind the two invariant degenerations of the electromagnetic field.
@proof op("F_L")(E, B) op("F_L")(E, B)_(i i) = op("sqB")(B) - op("sqE")(E) | [D.BO.8.1]
@proof op("sqB")(B) - op("sqE")(E) = op("sqB")(B) - op("sqE")(E) op("mOne")(4)_(i i) | [D.BT.1.1]
@proof op("F_L")(E, B) op("F_L")(E, B)_(0 2) = op("qTwo") op("gIm")(op("dotEB")(E, B)) | [D.BO.8.1]
@proof op("qTwo") op("gIm")(op("dotEB")(E, B)) = op("qTwo") op("gIm")(op("dotEB")(E, B)) P_(0 3)_(0 2) | [D.BT.1.1]
@decl Qubiticks.BO8.BO8_faraday_square_invariants
-/

end BO8

end Qubiticks