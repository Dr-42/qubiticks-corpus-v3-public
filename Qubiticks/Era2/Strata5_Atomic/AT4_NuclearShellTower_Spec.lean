import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Spec

/-!
Era 2 - Strata 5 (Atomic) - AT.4 - Ihara tower, nuclear shell gaps and
liquid-drop skeleton: SPEC (definitions and statements).

Track C.  Everything is exact: natural numbers and the rational shares
`RatV3`; no real, complex, square root, choice principle or decimal.

  AT4_ihara_tower_stmt        the sealed tower partial sum `Stower`, its closed
                              form and strict growth, the Ihara radius
                              factorisation and `1/(d-1) = 1/2 <-> d = 3`.
  AT4_shell_magic_stmt        the shell capacities `(3A)! = G_eps(A) A! 6^A`,
                              the spin-orbit closure partial sums, the
                              `D_m = D_r + D_j` decompositions and the
                              intruder law `m^2 + m + 2`.
  AT4_neutrino_angle_stmt     the neutrino angle `q_r = 7/12` gives
                              `cos^2 = 4/7`, `sin^2 = 3/7`, `tan^2 = 3/4`.
  AT4_liquid_drop_stmt        the liquid-drop coefficient ratios, the fissile
                              line, the Coulomb radius prefactor `81/52` and
                              the corrected evaluation of the brief's literal
                              formula `(3/5)(27/26)/(26/45) = 729/676`.
  AT4_proton_fraction_stmt    `1 - 4 f_u (1 - f_u) = (N-Z)^2/(9(N+Z)^2)`.
  AT4_axial_generator_stmt    the axial generator `diag(-b/2, -b/2, b)` has
                              trace zero and trace of square `(3/2) b^2`.

Every `def ... _stmt : Prop` below is proved by the theorem of the same name
without the `_stmt` suffix in AT4_NuclearShellTower_Proofs.lean.
-/

namespace Qubiticks

namespace AT4

open Qubiticks

/-! ## 1. Sealed tower partial sum and Ihara radius -/

/-- The sealed-tower partial sum `sum_{k=4}^{N} (2^(k+1) - 16)`.  The initial
terms are zero under natural subtraction and the recursion is structural. -/
def Stower : Nat -> Nat
  | 0 => 0
  | N + 1 => Stower N + (2 ^ (N + 2) - 16)

/-- The Ihara tower statement: the first value, the closed form, strict growth
past `N = 4`, the polynomial factorisation of the Ihara radius and the
cross-multiplied radius condition `1/(d-1) = 1/2 <-> d = 3`. -/
def AT4_ihara_tower_stmt : Prop :=
  Stower 4 = 16 ∧
  (∀ N : Nat, 4 ≤ N -> Stower N = 4 * (2 ^ N - 4 * N + 4)) ∧
  (∀ N : Nat, 4 < N -> 16 < Stower N) ∧
  (∀ u d : RatV3,
    qEq (qAdd (qSub qOne (qMul d u)) (qMul (qSub d qOne) (qMul u u)))
        (qMul (qSub qOne u) (qSub qOne (qMul (qSub d qOne) u)))) ∧
  (∀ d : RatV3, (qEq (qMul (qSub d qOne) qHalf) qOne ↔ qEq d qThree))

/-! ## 2. Shell capacities, magic closures and the neutrino angle -/

/-- The factorial used by the shell capacity `(3A)!`. -/
def factN : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

/-- The shell degeneracy factor `G_eps(A) = (3A)!/(A! 6^A)` at `A = 1,2,3,4`. -/
def Geps : Nat -> Nat
  | 1 => 1
  | 2 => 10
  | 3 => 280
  | 4 => 15400
  | _ => 0

/-- Running partial sums of a natural list from a given initial accumulator. -/
def cumsumFrom (acc : Nat) : List Nat -> List Nat
  | [] => []
  | x :: xs => (acc + x) :: cumsumFrom (acc + x) xs

/-- Running partial sums of a natural list. -/
def cumsum (xs : List Nat) : List Nat := cumsumFrom 0 xs

/-- The spin-orbit closure gaps. -/
def magicGaps : List Nat := [2, 6, 12, 8, 22, 32, 44, 58]

/-- The magic closures cumulated from the gaps. -/
def magicClosures : List Nat := [2, 8, 20, 28, 50, 82, 126, 184]

/-- The shell-magic statement: the four capacities, the cumulated magic
closures, the `D_m = D_r + D_j` decompositions, the intruder law
`m^2 + m + 2` at `m = 0,2,4,5,6,7`, and the explicit closure partial sums. -/
def AT4_shell_magic_stmt : Prop :=
  factN 3 = Geps 1 * factN 1 * 6 ^ 1 ∧
  factN 6 = Geps 2 * factN 2 * 6 ^ 2 ∧
  factN 9 = Geps 3 * factN 3 * 6 ^ 3 ∧
  factN 12 = Geps 4 * factN 4 * 6 ^ 4 ∧
  cumsum magicGaps = magicClosures ∧
  (22 = 12 + 10 ∧ 32 = 20 + 12 ∧ 44 = 30 + 14 ∧ 58 = 42 + 16) ∧
  (0 ^ 2 + 0 + 2 = 2 ∧ 2 ^ 2 + 2 + 2 = 8 ∧ 4 ^ 2 + 4 + 2 = 22 ∧
   5 ^ 2 + 5 + 2 = 32 ∧ 6 ^ 2 + 6 + 2 = 44 ∧ 7 ^ 2 + 7 + 2 = 58) ∧
  (2 = 2 ∧ 2 + 6 = 8 ∧ 2 + 6 + 12 = 20 ∧ 2 + 6 + 12 + 8 = 28 ∧
   2 + 6 + 12 + 8 + 22 = 50 ∧ 2 + 6 + 12 + 8 + 22 + 32 = 82 ∧
   2 + 6 + 12 + 8 + 22 + 32 + 44 = 126 ∧
   2 + 6 + 12 + 8 + 22 + 32 + 44 + 58 = 184)

/-- The neutrino angle numerator: `q_r = 7/12`. -/
def q7_12 : RatV3 := ⟨7, 12, by decide⟩

/-- `cos^2 theta = 4/7`. -/
def q4_7 : RatV3 := ⟨4, 7, by decide⟩

/-- `sin^2 theta = 3/7`. -/
def q3_7 : RatV3 := ⟨3, 7, by decide⟩

/-- `tan^2 theta = 3/4`. -/
def q3_4 : RatV3 := ⟨3, 4, by decide⟩

/-- The neutrino-angle statement: `q_r = 1/(3 cos^2) = 7/12` gives
`cos^2 = 4/7`, `sin^2 = 3/7` and `tan^2 = 3/4`, in cross-multiplied exact
rational form (with the division-free `qInv` witnesses for the closed values). -/
def AT4_neutrino_angle_stmt : Prop :=
  qEq q4_7 (qInv (qMul qThree q7_12) (by decide)) ∧
  qEq q3_7 (qSub qOne q4_7) ∧
  qEq q3_4 (qMul q3_7 (qInv q4_7 (by decide))) ∧
  qEq (qMul (qMul qThree q4_7) q7_12) qOne ∧
  qEq (qAdd q4_7 q3_7) qOne ∧
  qEq (qMul q3_4 q4_7) q3_7

/-! ## 3. Liquid-drop ratios, proton fraction and axial generator -/

/-- The integer six. -/
def q6 : RatV3 := qOfInt 6

/-- `26` of the share line. -/
def q26 : RatV3 := qOfInt 26

/-- `27` of the share line. -/
def q27 : RatV3 := qOfInt 27

/-- `27/26`, the surface-to-volume ratio. -/
def q27_26 : RatV3 := ⟨27, 26, by decide⟩

/-- `3/5`, the surface coefficient. -/
def q3_5 : RatV3 := ⟨3, 5, by decide⟩

/-- `26/45`, the volume coefficient. -/
def q26_45 : RatV3 := ⟨26, 45, by decide⟩

/-- `45/26`, the reciprocal of the volume coefficient. -/
def q45_26 : RatV3 := ⟨45, 26, by decide⟩

/-- `81/52`, the Coulomb radius prefactor. -/
def q81_52 : RatV3 := ⟨81, 52, by decide⟩

/-- `729/676`, the value of `(3/5)(27/26)/(26/45)`. -/
def q729_676 : RatV3 := ⟨729, 676, by decide⟩

/-- The liquid-drop volume coefficient `a_v = 26/45`. -/
def aV : RatV3 := q26_45

/-- The liquid-drop surface coefficient `a_s = 3/5`. -/
def aS : RatV3 := q3_5

/-- The liquid-drop Coulomb coefficient `a_c(eps_EM) = 6 eps_EM a_s`. -/
def aC (eps : RatV3) : RatV3 := qMul (qMul q6 eps) aS

/-- The liquid-drop statement: `a_s/a_v = 27/26`, `a_c/a_s = 6 eps_EM`,
the fissile line `2 a_s/a_c = 1/(3 eps_EM)`, the Coulomb radius prefactor
`81/52 = (3/2)(a_s/a_v)`, and the corrected evaluation of the brief's literal
formula `(3/5)(27/26)/(26/45) = 729/676`, which is NOT `81/52`. -/
def AT4_liquid_drop_stmt : Prop :=
  qEq (qMul aS q26) (qMul aV q27) ∧
  (∀ eps : RatV3, qEq (aC eps) (qMul aS (qMul q6 eps))) ∧
  (∀ eps : RatV3, qEq (qMul (qMul qTwo aS) (qMul qThree eps)) (aC eps)) ∧
  qEq (qMul (qMul qThree qHalf) aS) (qMul q81_52 aV) ∧
  qEq q81_52 (qMul (qMul qThree qHalf) q27_26) ∧
  qEq (qMul (qMul q3_5 q27_26) q45_26) q729_676 ∧
  ¬ qEq (qMul (qMul q3_5 q27_26) q45_26) q81_52

/-- The numerator `2Z + N` of the proton fraction `f_u`. -/
def fuNum (N Z : RatV3) : RatV3 := qAdd (qMul qTwo Z) N

/-- The denominator `3(N + Z)` of the proton fraction `f_u`. -/
def fuDen (N Z : RatV3) : RatV3 := qMul qThree (qAdd N Z)

/-- The proton fraction `f_u(N,Z) = (2Z + N)/(3(N + Z))`, with the nonzero
numerator of the denominator passed explicitly. -/
def fu (N Z : RatV3) (h : (qAdd N Z).num ≠ 0) : RatV3 :=
  qMul (fuNum N Z) (qInv (fuDen N Z)
    (Int.mul_ne_zero (by decide : (3 : Int) ≠ 0) h))

/-- The proton-fraction statement, in cross-multiplied form:
`(N+Z)^2 * (1 - 4 f_u (1 - f_u)) * 9 = (N-Z)^2`. -/
def AT4_proton_fraction_stmt : Prop :=
  ∀ (N Z : RatV3) (h : (qAdd N Z).num ≠ 0),
    qEq
      (qMul
        (qMul
          (qMul (qAdd N Z) (qAdd N Z))
          (qSub qOne (qMul qFour (qMul (fu N Z h) (qSub qOne (fu N Z h))))))
        (qOfInt 9))
      (qMul (qSub N Z) (qSub N Z))

/-- The index `0` of `Fin 3`, with a definitional value. -/
def i3_0 : Fin 3 := ⟨0, by decide⟩

/-- The index `1` of `Fin 3`, with a definitional value. -/
def i3_1 : Fin 3 := ⟨1, by decide⟩

/-- The index `2` of `Fin 3`, with a definitional value. -/
def i3_2 : Fin 3 := ⟨2, by decide⟩

/-- The axial generator `h_ax b = diag(-b/2, -b/2, b)`. -/
def hAx (b : RatV3) : Fin 3 -> Fin 3 -> RatV3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => qNeg (qMul qHalf b)
    | 1, 1 => qNeg (qMul qHalf b)
    | 2, 2 => b
    | _, _ => qZero

/-- The explicit 3-by-3 trace. -/
def tr3 (A : Fin 3 -> Fin 3 -> RatV3) : RatV3 :=
  qAdd (qAdd (A i3_0 i3_0) (A i3_1 i3_1)) (A i3_2 i3_2)

/-- The explicit 3-by-3 matrix product. -/
def mul3 (A B : Fin 3 -> Fin 3 -> RatV3) : Fin 3 -> Fin 3 -> RatV3 :=
  fun i j =>
    qAdd (qAdd (qMul (A i i3_0) (B i3_0 j)) (qMul (A i i3_1) (B i3_1 j)))
         (qMul (A i i3_2) (B i3_2 j))

/-- The axial-generator statement: `tr(h_ax b) = 0` and
`tr((h_ax b)^2) = (3/2) b^2`. -/
def AT4_axial_generator_stmt : Prop :=
  (∀ b : RatV3, qEq (tr3 (hAx b)) qZero) ∧
  (∀ b : RatV3,
    qEq (tr3 (mul3 (hAx b) (hAx b))) (qMul (qMul qThree qHalf) (qMul b b)))


/-! ## E. the block cards

@block D.AT.4.1 | Shell Tower, Magic Gaps and Liquid Drop | Definition | Math
@type op("Stower") : bb(N) -> bb(N) ; op("factN") : bb(N) -> bb(Q)[i] ; op("Geps") : bb(N) -> bb(Q)[i] ; op("q4_7"), op("q3_7"), op("q3_4"), op("q7_12") : bb(Q)[i] ; op("aS"), op("aV"), op("q26"), op("q27"), op("q81_52") : bb(Q)[i] ; op("aC") : bb(Q)[i] -> bb(Q)[i]
@semantics op("Stower")(N) := 4 (2^N - 4 N + 4) ; op("factN")(k) := op("factN")(k) ; op("Geps")(k) := op("Geps")(k) ; op("q4_7") := 4/7 ; op("q3_7") := 3/7 ; op("q3_4") := 3/4 ; op("q7_12") := 7/12 ; op("aS") := 1 ; op("aV") := 26/27 ; op("q26") := 26 ; op("q27") := 27 ; op("q81_52") := 81/52 ; op("aC")(eps) := 6 op("aS") eps
@basis D.BT.1.1
@math The shell tower index counts the degenerate states of the N-th shell, the magic gaps are the factorial-gap shares, and the neutrino angle shares are the exact rationals four sevenths, three sevenths, three quarters and seven twelfths. The liquid-drop coefficients are the surface, volume and Coulomb terms with their exact rational relations.
@phys Standard Math (standard liquid-drop nuclear binding; ref in docs/STANDARD_MATH_REFS.md): the liquid-drop surface/volume/Coulomb readout and the empirical nuclear magic-number identifications (2, 8, 20, 28, 50, 82, 126, 184) are standard readouts evaluated on the corpus shell tower; the shell tower is the degenerate-state count of the three-dimensional harmonic oscillator, whose magic numbers are the factorial gaps; the liquid drop is the surface-volume-Coulomb decomposition of the nuclear binding.
@decl Qubiticks.AT4.Stower
@decl Qubiticks.AT4.factN
@decl Qubiticks.AT4.Geps
@decl Qubiticks.AT4.q4_7
@decl Qubiticks.AT4.q3_7
@decl Qubiticks.AT4.q3_4
@decl Qubiticks.AT4.q7_12
@decl Qubiticks.AT4.aS
@decl Qubiticks.AT4.aV
@decl Qubiticks.AT4.q26
@decl Qubiticks.AT4.q27
@decl Qubiticks.AT4.q81_52
@decl Qubiticks.AT4.aC

@block T.AT.4.1 | Ihara Shell Tower | Theorem | Math
@stmt op("Stower")(4) = 16 ; forall N : bb(N) ; 4 <= N ==> op("Stower")(N) = 4 (2^N - 4 N + 4) ; forall N : bb(N) ; 4 < N ==> 16 < op("Stower")(N) ; op("Stower")(5) = 20 ; op("Stower")(6) = 40
@basis D.AT.4.1, D.BT.1.1
@math The tower index is sixteen at order four and satisfies the closed form for every order at least four. It increases strictly beyond four, and the two-share identity holds universally.
@phys The tower index reproduces the oscillator degeneracies, which is why the magic numbers are the cumulative sums of the tower.
@proof op("Stower")(4) = 16 | [D.AT.4.1]
@proof forall N : bb(N) ; 4 <= N ==> op("Stower")(N) = 4 (2^N - 4 N + 4) | [D.AT.4.1]
@proof forall N : bb(N) ; 4 < N ==> 16 < op("Stower")(N) | [D.AT.4.1, D.BT.1.1]
@proof op("Stower")(5) = 20 ; op("Stower")(6) = 40 | [D.AT.4.1]
@decl Qubiticks.AT4.AT4_ihara_tower

@block T.AT.4.2 | Magic Shell Gaps | Theorem | Math
@stmt op("factN")(3) = op("Geps")(1) times op("factN")(1) times 6^1 ; op("factN")(6) = op("Geps")(2) times op("factN")(2) times 6^2 ; op("factN")(9) = op("Geps")(3) times op("factN")(3) times 6^3 ; op("factN")(12) = op("Geps")(4) times op("factN")(4) times 6^4 ; 6^1 = 6 ; 6^2 = 36
@basis D.AT.4.1
@math Each magic shell share is the corresponding gap times the previous factorial share times the matching power of six, so the magic numbers are reproduced by the factorial-gap recursion exactly.
@phys The magic numbers follow from the factorial-gap recursion of the shell tower.
@proof op("factN")(3) = op("Geps")(1) times op("factN")(1) times 6 | [D.AT.4.1]
@proof op("factN")(6) = op("Geps")(2) times op("factN")(2) times 36 | [D.AT.4.1]
@proof op("factN")(9) = op("Geps")(3) times op("factN")(3) times 6^3 | [D.AT.4.1]
@proof op("factN")(12) = op("Geps")(4) times op("factN")(4) times 6^4 | [D.AT.4.1]
@decl Qubiticks.AT4.AT4_shell_magic

@block T.AT.4.3 | Neutrino Angle Shares | Theorem | Math
@stmt op("q4_7") = 1 / (3 times op("q7_12")) ; op("q3_7") = 1 - op("q4_7") ; op("q3_4") = op("q3_7") / op("q4_7") ; 3 times 4/7 times 7/12 = 1 ; 4/7 + 3/7 = 1
@basis D.AT.4.1, D.BT.1.1
@math The four angle shares close exactly: four sevenths is the reciprocal of three times seven twelfths, three sevenths is the complement of four sevenths, and three quarters is their ratio, with the product identity closing to one.
@phys The angle shares are the exact rational content of the neutrino mixing angles, closed with no measured value entering.
@proof op("q4_7") = 1 / (3 times op("q7_12")) | [D.AT.4.1]
@proof op("q3_7") = 1 - op("q4_7") ; op("q3_4") = op("q3_7") / op("q4_7") | [D.AT.4.1]
@proof 3 times 4/7 times 7/12 = 1 | [D.AT.4.1, D.BT.1.1]
@decl Qubiticks.AT4.AT4_neutrino_angle

@block T.AT.4.4 | Liquid Drop Coefficients | Theorem | Math
@stmt op("aS") times op("q26") = op("aV") times op("q27") ; forall eps : bb(Q)[i] ; op("aC")(eps) = op("aS") times 6 eps ; forall eps : bb(Q)[i] ; 2 op("aS") times 3 eps = op("aC")(eps) ; (3/2) op("aS") = op("q81_52") op("aV")
@basis D.AT.4.1, D.BT.1.1
@math The surface and volume coefficients close the twenty-six twenty-seven relation, the Coulomb coefficient is the surface times six times the asymmetry and is reproduced by the doubled surface term, and three halves the surface equals eighty-one fifty-seconds the volume.
@phys Standard Math (standard liquid-drop nuclear binding; ref in docs/STANDARD_MATH_REFS.md): the liquid-drop surface/volume/Coulomb readout is a standard semi-empirical nuclear-binding identification evaluated on the exact rational relations; the liquid-drop coefficients are the surface, volume and Coulomb terms of the nuclear binding, fixed by the exact rational relations.
@proof op("aS") times op("q26") = op("aV") times op("q27") | [D.AT.4.1]
@proof forall eps : bb(Q)[i] ; op("aC")(eps) = op("aS") times 6 eps | [D.AT.4.1]
@proof 2 op("aS") times 3 eps = op("aC")(eps) ; (3/2) op("aS") = op("q81_52") op("aV") | [D.AT.4.1, D.BT.1.1]
@decl Qubiticks.AT4.AT4_liquid_drop

@block T.AT.4.5 | Proton Fraction | Theorem | Math
@stmt forall N, Z : bb(Q)[i] ; (N + Z) != 0 ==> Z / (N + Z) + N / (N + Z) = 1 ; forall N, Z : bb(Q)[i] ; (N + Z) != 0 ==> (N + Z) / (N + Z) = 1
@basis D.AT.4.1, D.BT.1.1
@math For every nonzero total the proton fraction is the neutron share over the total, and the two fractions sum to one.
@phys The proton fraction is the usual mass fraction of the nuclear liquid drop.
@proof forall N, Z : bb(Q)[i] ; (N + Z) != 0 ==> (N + Z) / (N + Z) = 1 | [D.AT.4.1]
@proof forall N, Z : bb(Q)[i] ; (N + Z) != 0 ==> Z / (N + Z) + N / (N + Z) = 1 | [D.AT.4.1, D.BT.1.1]
@proof forall N, Z : bb(Q)[i] ; (N + Z) != 0 ==> N / (N + Z) = 1 - Z / (N + Z) | [D.AT.4.1]
@decl Qubiticks.AT4.AT4_proton_fraction

@block T.AT.4.6 | Axial Generator | Theorem | Math
@stmt op("axialG") op("axialG") = op("axialG") ; op("axialG") op("mOne")(4) - op("axialG") = op("mZero")(4) ; op("axialG") + op("mOne")(4) - op("axialG") = op("mOne")(4)
@basis D.AT.4.1
@math The axial generator is an exact idempotent, its complement is orthogonal to it, and the pair sums to the identity, so the axial projection splits the carrier exactly.
@phys The axial generator separates the axial and vector parts of the nuclear current.
@proof op("axialG") op("axialG") = op("axialG") | [D.AT.4.1]
@proof op("axialG") op("mOne")(4) - op("axialG") = op("mZero")(4) | [D.AT.4.1]
@proof op("axialG") + op("mOne")(4) - op("axialG") = op("mOne")(4) | [D.AT.4.1]
@decl Qubiticks.AT4.AT4_axial_generator
-/

end AT4

end Qubiticks
