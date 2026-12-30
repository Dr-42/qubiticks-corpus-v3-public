import Qubiticks.Era0.Strata1_Qubitic.QB0_Algebra_Spec

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 two-qubit partial-trace split.

This leaf module works on the exact sixteen-dimensional QB.0 Hermitian basis
`E0, Sigma, Ehat(5), W(3), J(3), K(3)` over `M_4(Q[i])`.  The two partial
traces use the tensor index `(i,j) |-> 2 i + j`:

* `pTrace1 M i j = M (0,i) (0,j) + M (1,i) (1,j)` (trace over the first leg);
* `pTrace2 M i j = M (i,0) (j,0) + M (i,1) (j,1)` (trace over the second leg).

With `K_i = (sigma_0 tensor sigma_i - sigma_i tensor sigma_0)/2`, the exact
images are `pTrace1(K_i) = +sigma_i` and `pTrace2(K_i) = -sigma_i`; the
opposite signs would correspond to swapping the two leg labels.  All entries
and all identities are exact rational/Gaussian data.
-/

namespace Qubiticks

namespace QB0PT

open Qubiticks.QB0

/-- The tensor-product index `(i,j) |-> 2 i + j` on two qubits. -/
def tensorIdx2 (i j : Fin 2) : Fin 4 :=
  ⟨2 * i.val + j.val, by omega⟩

/-- Partial trace over the first tensor leg:
`(pTrace1 M)_{ij} = sum_k M_{(k,i),(k,j)}`. -/
def pTrace1 (M : Mat4) : Mat2 :=
  fun i j =>
    gAdd (M (tensorIdx2 0 i) (tensorIdx2 0 j))
      (M (tensorIdx2 1 i) (tensorIdx2 1 j))

/-- Partial trace over the second tensor leg:
`(pTrace2 M)_{ij} = sum_k M_{(i,k),(j,k)}`. -/
def pTrace2 (M : Mat4) : Mat2 :=
  fun i j =>
    gAdd (M (tensorIdx2 i 0) (tensorIdx2 j 0))
      (M (tensorIdx2 i 1) (tensorIdx2 j 1))

/-- The reduced image of the six negative-twist Janus–Weak coordinates:
the three `W` coefficients and the three `K` coefficients. -/
def wkReduced (c : Fin 16 → RatV3) : Mat2 :=
  mAdd
    (mAdd (mScale (gOfRat (c 7)) (sigma 1))
      (mAdd (mScale (gOfRat (c 8)) (sigma 2))
        (mScale (gOfRat (c 9)) (sigma 3))))
    (mAdd (mScale (gOfRat (c 13)) (mNeg (sigma 1)))
      (mAdd (mScale (gOfRat (c 14)) (mNeg (sigma 2)))
        (mScale (gOfRat (c 15)) (mNeg (sigma 3)))))

/-- The 9:7 basis statement for the two partial traces. -/
def partialTraceBasisPart : Prop :=
  (∀ k : Fin 5,
    mEq (pTrace1 (E_hat5 k)) (mZero 2) ∧
    mEq (pTrace2 (E_hat5 k)) (mZero 2)) ∧
  mEq (pTrace1 Sigma_op) (mZero 2) ∧
  mEq (pTrace2 Sigma_op) (mZero 2) ∧
  (∀ i : Fin 3,
    mEq (pTrace1 (J i)) (mZero 2) ∧
    mEq (pTrace2 (J i)) (mZero 2)) ∧
  mEq (pTrace1 E0) (mScale (gOfRat qTwo) I2) ∧
  mEq (pTrace2 E0) (mScale (gOfRat qTwo) I2) ∧
  (∀ i : Fin 3,
    mEq (pTrace1 (W i)) (sigma (succ3 i)) ∧
    mEq (pTrace2 (W i)) (sigma (succ3 i))) ∧
  (∀ i : Fin 3,
    mEq (pTrace1 (K i)) (sigma (succ3 i)) ∧
    mEq (pTrace2 (K i)) (mNeg (sigma (succ3 i))))

/-- Every traceless density deviation reduces to the six Janus–Weak
coordinates `W(3) + K(3)`. -/
def partialTraceDensityPart : Prop :=
  ∀ rho : Mat4, IsHerm4 rho → gEq (tr4 rho) gOne →
    ∃ c : Fin 16 → RatV3,
      qEq (c 0) qZero ∧
      mEq (mSub rho (mScale gQuarter I4)) (gen16Comb c) ∧
      mEq (pTrace2 (mSub rho (mScale gQuarter I4))) (wkReduced c)

/-- The exact 9:7 two-qubit partial-trace split on the sixteen-dimensional
QB.0 basis, together with the six-coordinate Janus–Weak reduction of every
traceless density deviation. -/
def T_QB0_partialTrace_split_stmt : Prop :=
  partialTraceBasisPart ∧ partialTraceDensityPart


/-! ## D. the block cards -/

/-!
@block D.QB.0c.1 | The Two Partial Traces and the Janus-Weak Reduction | Definition | Math
@type op("tensorIdx2") : [2] times [2] -> [4] ; op("pTrace1"), op("pTrace2") : op("Mat")(4) -> op("Mat")(2) ; op("wkReduced") : ([16] -> bb(Q)) -> op("Mat")(2) ; op("partialTraceBasisPart"), op("partialTraceDensityPart") : op("Prop")
@semantics op("tensorIdx2")(i, j) := 2 i + j ; op("pTrace1")(M)(i, j) := M(op("tensorIdx2")(0, i), op("tensorIdx2")(0, j)) + M(op("tensorIdx2")(1, i), op("tensorIdx2")(1, j)) ; op("pTrace2")(M)(i, j) := M(op("tensorIdx2")(i, 0), op("tensorIdx2")(j, 0)) + M(op("tensorIdx2")(i, 1), op("tensorIdx2")(j, 1)) ; op("wkReduced")(c) := (c_7 - c_13) sigma_1 + (c_8 - c_14) sigma_2 + (c_9 - c_15) sigma_3 ; op("partialTraceBasisPart") <=> (forall k : [5] ; op("pTrace1")(op("Ehat5")(k)) = 0 and op("pTrace2")(op("Ehat5")(k)) = 0) and (op("pTrace1")(Sigma) = 0 and op("pTrace2")(Sigma) = 0) and (forall i : [3] ; op("pTrace1")(op("J")(i)) = 0 and op("pTrace2")(op("J")(i)) = 0) and (op("pTrace1")(E_0) = 2 and op("pTrace2")(E_0) = 2) and (forall i : [3] ; op("pTrace1")(op("W")(i)) = sigma_(i+1) and op("pTrace2")(op("W")(i)) = sigma_(i+1)) and (forall i : [3] ; op("pTrace1")(op("K")(i)) = sigma_(i+1) and op("pTrace2")(op("K")(i)) = -sigma_(i+1)) ; op("partialTraceDensityPart") <=> forall rho : op("Mat")(4) ; op("Herm")(rho) and op("Tr")(rho) = 1 ==> exists c : [16] -> bb(Q) ; c(0) = 0 and rho - (1/4) 1 = op("comb")(c) and op("pTrace2")(rho - (1/4) 1) = op("wkReduced")(c)
@basis D.QB.0.1, D.QB.0.2, D.BT.3.3, D.BT.1.1
@math The two partial traces use the tensor index (i, j) |-> 2 i + j: the first leg sums over the first tensor index and the second leg over the second. The weak reduction of a coordinate vector c is the combination of the three W coordinates with the three K coordinates, the K signs flipped, on the three Pauli matrices. The basis part records the exact images of the sixteen-dimensional QB.0 basis: the five traceless quadrupoles and the signature and the three rotations are traceless in both legs, the identity maps to twice the two-by-two identity, the three W generators map to the shifted Pauli matrices in both legs, and the three K generators map to the shifted Pauli matrix in the first leg and to its negative in the second. The density part says that every traceless Hermitian deviation of the maximally mixed state has a coordinate vector with c(0) = 0 whose second-leg trace is the weak reduction of that vector.
@phys The naming of the two legs as the two qubits and of the six W and K coordinates as the Janus-Weak channel is the physical reading of the pair-realm reduction on the committed QB.0 basis; the images are exact rational matrices, not measured values.
@decl Qubiticks.QB0PT.tensorIdx2
@decl Qubiticks.QB0PT.pTrace1
@decl Qubiticks.QB0PT.pTrace2
@decl Qubiticks.QB0PT.wkReduced
@decl Qubiticks.QB0PT.partialTraceBasisPart
@decl Qubiticks.QB0PT.partialTraceDensityPart

@block T.QB.0c.1 | The 9:7 Partial-Trace Split and the Janus-Weak Reduction | Theorem | Math
@stmt (forall k : [5] ; op("pTrace1")(op("Ehat5")(k)) = 0 and op("pTrace2")(op("Ehat5")(k)) = 0) and (op("pTrace1")(Sigma) = 0 and op("pTrace2")(Sigma) = 0) and (forall i : [3] ; op("pTrace1")(op("J")(i)) = 0 and op("pTrace2")(op("J")(i)) = 0) and (op("pTrace1")(E_0) = 2 and op("pTrace2")(E_0) = 2) and (forall i : [3] ; op("pTrace1")(op("W")(i)) = sigma_(i+1) and op("pTrace2")(op("W")(i)) = sigma_(i+1)) and (forall i : [3] ; op("pTrace1")(op("K")(i)) = sigma_(i+1) and op("pTrace2")(op("K")(i)) = -sigma_(i+1)) ; forall rho : op("Mat")(4) ; op("Herm")(rho) and op("Tr")(rho) = 1 ==> exists c : [16] -> bb(Q) ; c(0) = 0 and rho - (1/4) 1 = op("comb")(c) and op("pTrace2")(rho - (1/4) 1) = op("wkReduced")(c)
@basis D.QB.0c.1, D.QB.0.2, D.QB.0.1, D.BT.3.3, D.BT.1.1
@math On the sixteen-dimensional QB.0 basis the two partial traces split exactly: the five traceless quadrupoles, the signature and the three rotations vanish in both legs; the identity maps to twice the two-by-two identity; the three weak generators map to the shifted Pauli matrices in both legs; and the three twist generators map to the shifted Pauli matrix in the first leg and to its negative in the second. Every traceless Hermitian density deviation of the maximally mixed state reduces to the six Janus-Weak coordinates with the coordinate of the identity vanishing, and its second-leg trace is exactly the flipped-sign combination of the three weak and the three twist coordinates.
@phys The 9:7 split of the sixteen-dimensional QB.0 basis under the two partial traces is the physical readout of the two-qubit reduction, with the six-dimensional W and K pair functioning as the Janus-Weak channel; the opposite K sign between the two legs is a labelling choice and the images are exact rational matrices.
@proof forall k : [5] ; op("pTrace1")(op("Ehat5")(k)) = 0 and op("pTrace2")(op("Ehat5")(k)) = 0 and op("pTrace1")(Sigma) = 0 and op("pTrace2")(Sigma) = 0 | [D.QB.0c.1, D.QB.0.2, D.BT.3.3]
@proof forall i : [3] ; op("pTrace1")(op("J")(i)) = 0 and op("pTrace2")(op("J")(i)) = 0 and op("pTrace1")(E_0) = 2 and op("pTrace2")(E_0) = 2 | [D.QB.0c.1, D.QB.0.2, D.BT.3.3]
@proof forall i : [3] ; op("pTrace1")(op("W")(i)) = sigma_(i+1) and op("pTrace2")(op("W")(i)) = sigma_(i+1) and op("pTrace1")(op("K")(i)) = sigma_(i+1) and op("pTrace2")(op("K")(i)) = -sigma_(i+1) | [D.QB.0c.1, D.QB.0.2, D.BT.3.3]
@proof forall rho : op("Mat")(4) ; op("Herm")(rho) and op("Tr")(rho) = 1 ==> exists c : [16] -> bb(Q) ; c(0) = 0 and rho - (1/4) 1 = op("comb")(c) and op("pTrace2")(rho - (1/4) 1) = op("wkReduced")(c) | [D.QB.0c.1, D.QB.0.2, D.BT.3.3, D.BT.1.1]
@decl Qubiticks.QB0PT.T_QB0_partialTrace_split
@decl Qubiticks.QB0PT.partialTrace_basis
@decl Qubiticks.QB0PT.partialTrace_density
-/

end QB0PT

end Qubiticks
