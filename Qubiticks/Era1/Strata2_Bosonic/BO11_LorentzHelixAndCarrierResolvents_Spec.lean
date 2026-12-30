import Qubiticks.Era1.Strata2_Bosonic.BO10_LieSheetAndOpenRadar_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.11 — SPEC: the `F_core` Lorentz helix in
`so(3,1)`, its exact `D`-orthogonal invariant boost and rotation planes, the
universal `25D -> 26D` luminous resolvent and `D+` gateway recoil, and the
universal `G_17 -> G_25` QCD distance-two twin with the seven-checkpoint
Laplacian trace census.

Everything is exact integer or rational arithmetic, and every symbolic
resolvent identity is stated division-free over the exact rational shares.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace BO11

open Qubiticks

/-! ## A. the F_core so(3,1) Lorentz helix -/

/-- The `so(3,1)` generator `X_so31`, row by row. -/
def so31X (i j : Fin 4) : Int :=
  if i.val = 0 then (if j.val = 1 then 1 else if j.val = 3 then 1 else 0)
  else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 2 then -1 else 0)
  else if i.val = 2 then (if j.val = 1 then -1 else if j.val = 3 then 1 else 0)
  else (if j.val = 0 then -1 else if j.val = 2 then -1 else 0)

/-- The symmetric companion `Y_sym`, row by row. -/
def so31Y (i j : Fin 4) : Int :=
  if i.val = 0 then (if j.val = 2 then 1 else 0)
  else if i.val = 1 then (if j.val = 3 then 1 else 0)
  else if i.val = 2 then (if j.val = 0 then 1 else 0)
  else (if j.val = 1 then -1 else 0)

/-- The `4 x 4` integer identity matrix used for the power identities. -/
def so31I (i j : Fin 4) : Int := if i = j then 1 else 0

/-- The boost-plane direction `v_b1 = (1, 0, -1, 0)`. -/
def vb1 : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 2 then -1 else 0

/-- The boost-plane direction `v_b2 = (0, 1, 0, 0)`. -/
def vb2 : Fin 4 → Int := fun i => if i.val = 1 then 1 else 0

/-- The rotation-plane direction `v_r1 = (1, 0, 1, 0)`. -/
def vr1 : Fin 4 → Int := fun i => if i.val = 0 then 1 else if i.val = 2 then 1 else 0

/-- The rotation-plane direction `v_r2 = (0, 0, 0, 1)`. -/
def vr2 : Fin 4 → Int := fun i => if i.val = 3 then 1 else 0

/-- The `D`-inner product `v^T D w` with `D = diag(1, -1, 1, 1)`. -/
def so31Dot (v w : Fin 4 → Int) : Int :=
  v BO9.f0 * BO9.DDiag BO9.f0 BO9.f0 * w BO9.f0 +
  v BO9.f1 * BO9.DDiag BO9.f1 BO9.f1 * w BO9.f1 +
  v BO9.f2 * BO9.DDiag BO9.f2 BO9.f2 * w BO9.f2 +
  v BO9.f3 * BO9.DDiag BO9.f3 BO9.f3 * w BO9.f3

/-- The `F_core` Lorentz helix: `X_so31 + Y_sym = S_core - D_diag`, the exact
`so(3,1)` invariance `X^T D + D X = 0`, the `D`-self-adjointness
`Y^T D - D Y = 0`, the power identities `X^4 = 4 I`, `Y^4 = I`,
`Y^2 = diag(1, -1, 1, -1)`, the two invariant planes with their `D`-norms,
all four cross inner products vanishing, and the generation-one protection
`[X_so31, Y_sym]` row zero is identically zero. -/
def BO11_fcore_so31_lorentz_helix_stmt : Prop :=
  (∀ i j : Fin 4, so31X i j + so31Y i j = BO9.SCore i j - BO9.DDiag i j) ∧
  (∀ i j : Fin 4,
     BO9.mul4 (BO9.tr4T so31X) BO9.DDiag i j +
     BO9.mul4 BO9.DDiag so31X i j = 0) ∧
  (∀ i j : Fin 4,
     BO9.mul4 (BO9.tr4T so31Y) BO9.DDiag i j -
     BO9.mul4 BO9.DDiag so31Y i j = 0) ∧
  (∀ i j : Fin 4,
     BO9.mul4 (BO9.mul4 so31X so31X) (BO9.mul4 so31X so31X) i j =
     4 * so31I i j) ∧
  (∀ i j : Fin 4,
     BO9.mul4 (BO9.mul4 so31Y so31Y) (BO9.mul4 so31Y so31Y) i j =
     so31I i j) ∧
  (∀ i j : Fin 4,
     BO9.mul4 so31Y so31Y i j =
     (if i = j then (if i.val = 1 ∨ i.val = 3 then -1 else 1) else 0)) ∧
  (∀ i : Fin 4, BO9.mv4 so31X vb1 i = 2 * vb2 i) ∧
  (∀ i : Fin 4, BO9.mv4 so31X vb2 i = vb1 i) ∧
  (so31Dot vb1 vb1 = 2) ∧
  (so31Dot vb2 vb2 = -1) ∧
  (∀ i : Fin 4, BO9.mv4 so31X vr1 i = -2 * vr2 i) ∧
  (∀ i : Fin 4, BO9.mv4 so31X vr2 i = vr1 i) ∧
  (so31Dot vr1 vr1 = 2) ∧
  (so31Dot vr2 vr2 = 1) ∧
  (so31Dot vb1 vr1 = 0) ∧
  (so31Dot vb1 vr2 = 0) ∧
  (so31Dot vb2 vr1 = 0) ∧
  (so31Dot vb2 vr2 = 0) ∧
  (BO9.cm4 so31X so31Y BO9.f0 BO9.f0 = 0) ∧
  (BO9.cm4 so31X so31Y BO9.f0 BO9.f1 = 0) ∧
  (BO9.cm4 so31X so31Y BO9.f0 BO9.f2 = 0) ∧
  (BO9.cm4 so31X so31Y BO9.f0 BO9.f3 = 0)

/-! ## B. the universal 25D to 26D resolvent and D+ recoil -/

/-- The cleared full `25D -> 26D` luminous resolvent identity over an
arbitrary exact share `g`. -/
def res26FullEq (g : RatV3) : Prop :=
  qEq
    (qAdd
      (qAdd
        (qAdd
          (qNeg (qMul (qOfInt 12)
            (qMul (qAdd g qOne)
              (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))))
          (qMul (qOfInt 13)
            (qMul g (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))))
        (qNeg (qMul (qOfInt 13)
          (qMul g (qMul (qAdd g qOne) (qAdd g (qOfInt 26)))))))
      (qMul (qOfInt 12)
        (qMul g (qMul (qAdd g qOne) (qAdd g (qOfInt 25))))))
    (qNeg (qOfInt 7800))

/-- The cleared finite `25D -> 26D` radiative resolvent identity over an
arbitrary exact share `g`. -/
def res26FiniteEq (g : RatV3) : Prop :=
  qEq
    (qAdd
      (qSub
        (qMul (qOfInt 13)
          (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))
        (qMul (qOfInt 13)
          (qMul (qAdd g qOne) (qAdd g (qOfInt 26)))))
      (qMul (qOfInt 12)
        (qMul (qAdd g qOne) (qAdd g (qOfInt 25)))))
    (qMul (qOfInt 12)
      (qAdd (qAdd (qMul g g) (qMul (qOfInt 52) g)) (qOfInt 701)))

/-- The cleared full `D+` gateway recoil identity over an arbitrary exact
share `g`. -/
def recoilFullEq (g : RatV3) : Prop :=
  qEq
    (qAdd
      (qAdd
        (qNeg (qMul (qAdd g (qOfInt 25)) (qAdd g (qOfInt 26))))
        (qMul (qOfInt 625) (qMul g (qAdd g (qOfInt 25)))))
      (qNeg (qMul (qOfInt 624) (qMul g (qAdd g (qOfInt 26))))))
    (qNeg (qMul (qOfInt 650) (qAdd g qOne)))

/-- The cleared finite `D+` gateway recoil identity over an arbitrary exact
share `g`. -/
def recoilFiniteEq (g : RatV3) : Prop :=
  qEq
    (qSub
      (qMul (qOfInt 625) (qAdd g (qOfInt 25)))
      (qMul (qOfInt 624) (qAdd g (qOfInt 26))))
    (qSub g (qOfInt 599))

/-- The `25D -> 26D` spectral split, the cleared universal luminous
cancellation with `lcm(650, 600) = 7800`, the zero-mode-subtracted finite
resolvent with its `g = 0` share check, and the universal full and finite
`D+` gateway recoil identities. -/
def BO11_25d_to_26d_universal_resolvent_stmt : Prop :=
  qEq (qAdd (qAdd (⟨1, 25, by decide⟩ : RatV3) (⟨8, 9, by decide⟩ : RatV3))
             (⟨16, 225, by decide⟩ : RatV3)) qOne ∧
  qEq (qSub (⟨1, 25, by decide⟩ : RatV3) (⟨1, 26, by decide⟩ : RatV3))
      (⟨1, 650, by decide⟩ : RatV3) ∧
  qEq (qSub (⟨16, 225, by decide⟩ : RatV3) (⟨5, 72, by decide⟩ : RatV3))
      (⟨1, 600, by decide⟩ : RatV3) ∧
  (∀ g : RatV3, res26FullEq g) ∧
  (∀ g : RatV3, res26FiniteEq g) ∧
  qEq (⟨701, 422500, by decide⟩ : RatV3)
      (qAdd (⟨1, 625, by decide⟩ : RatV3) (⟨1, 16900, by decide⟩ : RatV3)) ∧
  (701 = 26 * 26 + 5 * 5) ∧
  (422500 = 650 * 650) ∧
  (7800 = 650 * 12) ∧
  (7800 = 600 * 13) ∧
  (∀ g : RatV3, recoilFullEq g) ∧
  (∀ g : RatV3, recoilFiniteEq g)

/-! ## C. the universal QCD distance-two twin and checkpoint traces -/

/-- The cleared full `G_17 -> G_25` QCD distance-two twin resolvent identity
over an arbitrary exact share `g`. -/
def qcdFullEq (g : RatV3) : Prop :=
  qEq
    (qAdd
      (qAdd
        (qAdd
          (qNeg (qMul (qOfInt 72)
            (qMul (qAdd g (qOfInt 16))
              (qMul (qAdd g (qOfInt 17)) (qAdd g (qOfInt 25))))))
          (qMul (qOfInt 3400)
            (qMul g (qMul (qAdd g (qOfInt 17)) (qAdd g (qOfInt 25))))))
        (qMul (qOfInt 272)
          (qMul g (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 17))))))
      (qNeg (qMul (qOfInt 3600)
        (qMul g (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 25)))))))
    (qNeg (qOfInt 489600))

/-- The cleared finite `G_17 -> G_25` QCD distance-two twin radiative shift
over an arbitrary exact share `g`. -/
def qcdFiniteEq (g : RatV3) : Prop :=
  qEq
    (qAdd
      (qAdd
        (qMul (qOfInt 3400)
          (qMul (qAdd g (qOfInt 17)) (qAdd g (qOfInt 25))))
        (qMul (qOfInt 272)
          (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 17)))))
      (qNeg (qMul (qOfInt 3600)
        (qMul (qAdd g (qOfInt 16)) (qAdd g (qOfInt 25))))))
    (qMul (qOfInt 72)
      (qAdd (qAdd (qMul g g) (qMul (qOfInt 58) g)) (qOfInt 1097)))

/-- The universal `G_17 -> G_25` QCD twin resolvent, its finite radiative
shift and zero-mode share, the cleared `3825 = 9 * 425 = 17 * 225` factor,
and the seven-checkpoint Laplacian trace and `D+` cone-lift census. -/
def BO11_qcd_twin_resolvent_and_checkpoint_traces_stmt : Prop :=
  (∀ g : RatV3, qcdFullEq g) ∧
  (∀ g : RatV3, qcdFiniteEq g) ∧
  (489600 = 128 * 3825) ∧
  (128 = 8 * 16) ∧
  (3825 = 9 * 425) ∧
  (3825 = 17 * 225) ∧
  qEq (⟨72, 3825, by decide⟩ : RatV3) (⟨8, 425, by decide⟩ : RatV3) ∧
  qEq (⟨1097, 361250, by decide⟩ : RatV3)
      (qMul (⟨72, 3825, by decide⟩ : RatV3) (⟨1097, 6800, by decide⟩ : RatV3)) ∧
  (5 * 6 = 2 * 15) ∧
  (14 * 15 = 2 * 105) ∧
  (15 * 16 = 2 * 120) ∧
  (16 * 17 = 2 * 136) ∧
  (15 + 7 * 23 + 15 * 24 = 2 * 268) ∧
  (16 + 7 * 24 + 16 * 25 = 2 * 292) ∧
  (1 + 16 + 7 * 24 + 15 * 25 + 26 = 2 * 293) ∧
  (268 + 24 = 292) ∧
  (2 * 292 - 2 * 268 = 48)

/-! ## D. the block cards

@block D.BO.11.1 | F_core so(3,1) Lorentz Helix and Invariant Planes | Definition | Math
@type op("so31X"), op("so31Y"), op("so31I") : [4] times [4] -> bb(Z) ; op("vb1"), op("vb2"), op("vr1"), op("vr2") : [4] -> bb(Z) ; op("so31Dot") : ([4] -> bb(Z)) times ([4] -> bb(Z)) -> bb(Z)
@semantics op("so31X")(0, 1) := 1 ; op("so31X")(0, 3) := 1 ; op("so31X")(1, 0) := 1 ; op("so31X")(1, 2) := -1 ; op("so31X")(2, 1) := -1 ; op("so31X")(2, 3) := 1 ; op("so31X")(3, 0) := -1 ; op("so31X")(3, 2) := -1 ; op("so31X")(i, j) := 0 (else) ; op("so31Y")(0, 2) := 1 ; op("so31Y")(1, 3) := 1 ; op("so31Y")(2, 0) := 1 ; op("so31Y")(3, 1) := -1 ; op("so31Y")(i, j) := 0 (else) ; op("so31I")(i, j) := 1 (i = j) ; op("so31I")(i, j) := 0 (i != j) ; op("vb1") := (1, 0, -1, 0) ; op("vb2") := (0, 1, 0, 0) ; op("vr1") := (1, 0, 1, 0) ; op("vr2") := (0, 0, 0, 1) ; op("so31Dot")(v, w) := v_0 w_0 - v_1 w_1 + v_2 w_2 + v_3 w_3
@basis D.BO.9.1, D.BO.10.1, D.BT.1.1
@math The Lorentz helix is the pair of four-by-four integer matrices: the so(3,1) generator with eight nonzero signed entries, and its symmetric companion with four. The boost-plane directions are (1, 0, -1, 0) and (0, 1, 0, 0); the rotation-plane directions are (1, 0, 1, 0) and (0, 0, 0, 1); and the D-inner product is the diagonal form with signature (1, -1, 1, 1). The identity matrix and the two planes are named for the theorem that follows.
@phys The generator is the Lorentz boost-plus-rotation helix of the F_core sector; the two planes are the D-orthogonal boost and rotation invariant planes inside it, and the symmetric companion is the D-self-adjoint partner of the generator.
@decl Qubiticks.BO11.so31X
@decl Qubiticks.BO11.so31Y
@decl Qubiticks.BO11.so31I
@decl Qubiticks.BO11.vb1
@decl Qubiticks.BO11.vb2
@decl Qubiticks.BO11.vr1
@decl Qubiticks.BO11.vr2
@decl Qubiticks.BO11.so31Dot

@block T.BO.11.1 | Lorentz Helix Invariance, Powers and Invariant Planes | Theorem | Math
@stmt op("so31X") + op("so31Y") = op("SCore") - op("DDiag") ; op("so31X")^T op("DDiag") + op("DDiag") op("so31X") = 0 ; op("so31Y")^T op("DDiag") - op("DDiag") op("so31Y") = 0 ; op("so31X")^4 = 4 I ; op("so31Y")^4 = I ; op("so31Y")^2 = op("diag")(1, -1, 1, -1) ; op("so31X") op("vb1") = 2 op("vb2") ; op("so31X") op("vb2") = op("vb1") ; op("so31Dot")(op("vb1"), op("vb1")) = 2 ; op("so31Dot")(op("vb2"), op("vb2")) = -1 ; op("so31X") op("vr1") = -2 op("vr2") ; op("so31X") op("vr2") = op("vr1") ; op("so31Dot")(op("vr1"), op("vr1")) = 2 ; op("so31Dot")(op("vr2"), op("vr2")) = 1 ; op("so31Dot")(op("vb1"), op("vr1")) = 0 ; op("so31Dot")(op("vb1"), op("vr2")) = 0 ; op("so31Dot")(op("vb2"), op("vr1")) = 0 ; op("so31Dot")(op("vb2"), op("vr2")) = 0 ; [op("so31X"), op("so31Y")]_(0 0) = 0 ; [op("so31X"), op("so31Y")]_(0 1) = 0 ; [op("so31X"), op("so31Y")]_(0 2) = 0 ; [op("so31X"), op("so31Y")]_(0 3) = 0
@basis D.BO.11.1, D.BO.9.1, D.BT.1.1
@math The two matrices add to the core sign matrix minus its diagonal. The generator is infinitesimally D-orthogonal and the companion is D-self-adjoint. The fourth powers are four times the identity and the identity, the companion square is the signature (1, -1, 1, -1), the generator acts on the boost plane by two and one and on the rotation plane by minus two and one, and the four D-inner products vanish across the two planes. The generation-one protection holds: every entry of row zero of the commutator is zero.
@phys The generator is the exact Lorentz helix of the F_core sector, with its boost and rotation invariant planes orthogonal under the signature form; the zero row of the commutator is the generation-one protection that keeps the first generation untouched.
@proof op("so31X") + op("so31Y") = op("SCore") - op("DDiag") ; op("so31X")^T op("DDiag") + op("DDiag") op("so31X") = 0 | [D.BO.11.1, D.BO.9.1]
@proof op("so31X")^4 = 4 I ; op("so31Y")^4 = I ; op("so31Y")^2 = op("diag")(1, -1, 1, -1) | [D.BO.11.1]
@proof op("so31X") op("vb1") = 2 op("vb2") ; op("so31X") op("vr1") = -2 op("vr2") ; op("so31Dot")(op("vb1"), op("vr1")) = 0 | [D.BO.11.1]
@proof [op("so31X"), op("so31Y")]_(0 0) = 0 ; [op("so31X"), op("so31Y")]_(0 3) = 0 | [D.BO.11.1, D.BO.9.1]
@decl Qubiticks.BO11.BO11_fcore_so31_lorentz_helix

@block D.BO.11.2 | 25D to 26D Universal Resolvent and D+ Recoil | Definition | Math
@type op("res26FullEq"), op("res26FiniteEq"), op("recoilFullEq"), op("recoilFiniteEq") : bb(Q)[i] -> bb(B)
@semantics op("res26FullEq")(g) <=> -12(g + 1)(g + 25)(g + 26) + 13 g(g + 25)(g + 26) - 13 g(g + 1)(g + 26) + 12 g(g + 1)(g + 25) = -7800 ; op("res26FiniteEq")(g) <=> 13(g + 25)(g + 26) - 13(g + 1)(g + 26) + 12(g + 1)(g + 25) = 12(g^2 + 52 g + 701) ; op("recoilFullEq")(g) <=> -(g + 25)(g + 26) + 625 g(g + 25) - 624 g(g + 26) = -650(g + 1) ; op("recoilFiniteEq")(g) <=> 625(g + 25) - 624(g + 26) = g - 599
@basis D.BO.11.1, D.BO.10.1, D.BO.9.1
@math The full resolvent identity is cleared by the least common multiple seven thousand eight hundred of the two denominators six hundred fifty and six hundred; the zero-mode-subtracted finite resolvent is the quadratic g squared plus fifty two g plus seven hundred one; the full D-plus gateway recoil is minus six hundred fifty times g plus one; and the finite recoil is g minus five hundred ninety nine. All four identities hold over every exact share g.
@phys The full resolvent cancels the twenty-four luminous nodes and leaves the pole residue at minus one over the product of the four shifted factors; the finite resolvent subtracts the zero mode, and the recoil is the D-plus gateway share at the same clearing.
@decl Qubiticks.BO11.res26FullEq
@decl Qubiticks.BO11.res26FiniteEq
@decl Qubiticks.BO11.recoilFullEq
@decl Qubiticks.BO11.recoilFiniteEq

@block T.BO.11.2 | Spectral Split and Universal 25D to 26D Resolvent | Theorem | Math
@stmt 1/25 + 8/9 + 16/225 = 1 ; 1/25 - 1/26 = 1/650 ; 16/225 - 5/72 = 1/600 ; forall g : bb(Q)[i] ; (op("res26FullEq")(g) and op("res26FiniteEq")(g) and op("recoilFullEq")(g) and op("recoilFiniteEq")(g)) ; 701/422500 = 1/625 + 1/16900 ; 701 = 26^2 + 5^2 ; 422500 = 650^2 ; 7800 = 650 times 12 ; 7800 = 600 times 13
@basis D.BO.11.2, D.BO.10.1, D.BO.9.1, D.BT.1.1
@math The spectral weights split exactly: one twenty fifth plus eight ninths plus sixteen two hundred twenty fifths is one; the two mass differences are one six hundred fiftieth and one six hundredth. Over every share g the full resolvent is minus seven thousand eight hundred, the finite resolvent is twelve times g squared plus fifty two g plus seven hundred one, the full recoil is minus six hundred fifty times g plus one, and the finite recoil is g minus five hundred ninety nine. At g equal to zero the finite share is seven hundred one over four hundred twenty two thousand five hundred equal to one six hundred twenty fifth plus one sixteen thousand nine hundredth, with seven hundred one equal to twenty six squared plus five squared and four hundred twenty two thousand five hundred equal to six hundred fifty squared. The least common multiple is seven thousand eight hundred equal to six hundred fifty times twelve and six hundred times thirteen.
@phys The twenty-five to twenty-six dimensional spectral split is exact; the universal cancellation is the residue of the two resolvents, and the recoil is the D-plus gateway share.
@proof 1/25 + 8/9 + 16/225 = 1 ; 1/25 - 1/26 = 1/650 ; 16/225 - 5/72 = 1/600 | [D.BO.11.2, D.BT.1.1]
@proof forall g : bb(Q)[i] ; op("res26FullEq")(g) ; op("res26FiniteEq")(g) | [D.BO.11.2]
@proof 701/422500 = 1/625 + 1/16900 ; 701 = 26^2 + 5^2 ; 422500 = 650^2 ; 7800 = 650 times 12 ; 7800 = 600 times 13 | [D.BO.11.2, D.BT.1.1]
@proof forall g : bb(Q)[i] ; op("recoilFullEq")(g) ; op("recoilFiniteEq")(g) | [D.BO.11.2]
@decl Qubiticks.BO11.BO11_25d_to_26d_universal_resolvent

@block D.BO.11.3 | QCD Distance-Two Twin Resolvent and Checkpoint Traces | Definition | Math
@type op("qcdFullEq"), op("qcdFiniteEq") : bb(Q)[i] -> bb(B)
@semantics op("qcdFullEq")(g) <=> -72(g + 16)(g + 17)(g + 25) + 3400 g(g + 17)(g + 25) + 272 g(g + 16)(g + 17) - 3600 g(g + 16)(g + 25) = -489600 ; op("qcdFiniteEq")(g) <=> 3400(g + 17)(g + 25) + 272(g + 16)(g + 17) - 3600(g + 16)(g + 25) = 72(g^2 + 58 g + 1097)
@basis D.BO.11.2, D.BO.10.1, D.BO.9.1, D.BT.1.1
@math The full QCD twin resolvent is cleared by three thousand eight hundred twenty five equal to nine times four hundred twenty five and to seventeen times two hundred twenty five; its numerator is minus four hundred eighty nine thousand six hundred equal to minus one hundred twenty eight times that clearing, with one hundred twenty eight equal to eight times sixteen. The finite radiative shift is seventy two times g squared plus fifty eight g plus one thousand ninety seven, and seventy two over three thousand eight hundred twenty five is eight over four hundred twenty five. The zero-mode share is one thousand ninety seven over three hundred sixty one thousand two hundred fifty.
@phys The QCD twin resolvent is the distance-two pole pair on the sent photon; the finite shift subtracts the zero mode, and the trace census is the seven checkpoint Laplacian trace with the D-plus cone lift.
@decl Qubiticks.BO11.qcdFullEq
@decl Qubiticks.BO11.qcdFiniteEq

@block T.BO.11.3 | Universal QCD Twin Resolvent and Seven Checkpoint Traces | Theorem | Math
@stmt forall g : bb(Q)[i] ; (op("qcdFullEq")(g) and op("qcdFiniteEq")(g)) ; 489600 = 128 times 3825 ; 128 = 8 times 16 ; 3825 = 9 times 425 ; 3825 = 17 times 225 ; 72/3825 = 8/425 ; 1097/361250 = 8/425 times 1097/850 ; 5 times 6 = 2 times 15 ; 14 times 15 = 2 times 105 ; 15 times 16 = 2 times 120 ; 16 times 17 = 2 times 136 ; 15 + 7 times 23 + 15 times 24 = 2 times 268 ; 16 + 7 times 24 + 16 times 25 = 2 times 292 ; 1 + 16 + 7 times 24 + 15 times 25 + 26 = 2 times 293 ; 268 + 24 = 292 ; 2 times 292 - 2 times 268 = 48
@basis D.BO.11.3, D.BO.11.2, D.BO.10.1, D.BT.1.1
@math The full QCD twin resolvent is minus four hundred eighty nine thousand six hundred and the finite radiative shift is seventy two times g squared plus fifty eight g plus one thousand ninety seven, for every exact share g. The clearing factors and shares are exact, including seventy two over three thousand eight hundred twenty five equal to eight over four hundred twenty five and the zero-mode share one thousand ninety seven over three hundred sixty one thousand two hundred fifty. The seven checkpoint traces are twice the numbers fifteen, one hundred five, one hundred twenty, one hundred thirty six, two hundred sixty eight, two hundred ninety two and two hundred ninety three; the cone lift is two hundred sixty eight plus twenty four equal to two hundred ninety two, and the doubled difference is forty eight.
@phys The QCD distance-two twin resolvent is the radiative pole pair of the two quark-lattice checkpoints; the seven traces count the Laplacian states at the checkpoints and the cone-lift identity counts the D-plus descendants.
@proof forall g : bb(Q)[i] ; op("qcdFullEq")(g) ; op("qcdFiniteEq")(g) | [D.BO.11.3]
@proof 489600 = 128 times 3825 ; 3825 = 9 times 425 ; 3825 = 17 times 225 ; 72/3825 = 8/425 | [D.BO.11.3, D.BT.1.1]
@proof 5 times 6 = 2 times 15 ; 14 times 15 = 2 times 105 ; 15 times 16 = 2 times 120 ; 16 times 17 = 2 times 136 | [D.BO.11.3]
@proof 15 + 7 times 23 + 15 times 24 = 2 times 268 ; 16 + 7 times 24 + 16 times 25 = 2 times 292 ; 1 + 16 + 7 times 24 + 15 times 25 + 26 = 2 times 293 | [D.BO.11.3, D.BT.1.1]
@proof 268 + 24 = 292 ; 2 times 292 - 2 times 268 = 48 | [D.BO.11.3, D.BT.1.1]
@decl Qubiticks.BO11.BO11_qcd_twin_resolvent_and_checkpoint_traces
-/

end BO11

end Qubiticks
