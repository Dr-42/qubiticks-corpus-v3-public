import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB7_LorentzRapidityAndMagicTower_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB13_ConstructiveTrigAndKoideCutClosure_Spec
import Qubiticks.Era1.Strata2_Bosonic.BO0_Gauge_Spec
import Qubiticks.Era1.Strata3_Leptonic.LP6_FlavorSeesawAndOrientationA_Spec

/-!
# LP.8 - the quark-soup projection and Orientation A

Stratum 3 (Leptonic).  Definitions and statements only; the proofs live in
LP8_QuarkSoupProjectionAndOrientationA_Proofs.  Imports and citations stay
inside Strata 0-3 (BT, QB, BO, LP): no HD/AT/IT/MO edge enters.

The module reads the 26D/16D carrier structure off the committed shares and
closes, in exact rational and natural arithmetic:

- the tensor-versus-algebraic dimension gap of the collective ladder
  (2^n vs 2n, first divergence 8 : 6 = 4 : 3 at n = 3), the entangled soup
  operator ladder M(n) = 4^n - 3n - 1 with its Kuratowski non-planarity
  witnesses (K_5 and K_3,3), and the F_core spatial geography 4 + 5 + 6 + 1 =
  16 = C_q with the rung-0..4 closures 6 + 10 = 16, 16 + 1 = 17, 17 + 8 = 25,
  25 + 1 = 26 (T.LP.8.1),
- the exact body-weight tr_3 projection census of u(8)[64] onto u(4)[16]
  (54 = 9 image + 45 confined with 45 = 18 two-body + 27 three-body), the
  projected fractions 9/54 = 1/6 and 45/54 = 5/6 (the QB.7 sine-square shares),
  18/45 = 2/5 and 27/45 = 3/5 (the QB.7 cosine-read shares), 12/54 = 2/9 and
  4/54 = 2/27 (the QB.2 doublet and quark deltas), and the complete LP.6
  CKM cascade s12 = 2/9, s23 = 10/243, s13 = 8/2187 with the step ratio
  s13 = (4/45) s23 (T.LP.8.2),
- the universal QB.13 triple-product identity with the c^2 + s^2 = 1 and
  r3^2 = 3 circle lock, the exact algebraic Orientation A/B sign trichotomy,
  and the certified 4 cos^2 theta_A > 3 > 4 cos^2 theta_B witnesses on the
  four fermion channels wired to QB.2.deltaL, QB.2.deltaNu, qHalf
  QB.2.deltaL and QB.2.deltaQ (T.LP.8.3).

Every statement is a closed natural or rational claim, a universal clear-pole
identity, or an ordered-field implication over the share line; no decimal
float, no qInv and no real-number logarithm enters.
-/

namespace Qubiticks

namespace LP8

/-! ## A. the tensor vs algebraic dimension gap -/

/-- The tensor dimension of the n-rung Hilbert tier: 2^n. -/
def tenDim (n : Nat) : Nat := 2 ^ n

/-- The algebraic dimension of the n-rung carrier tier: 2 n. -/
def algDim (n : Nat) : Nat := 2 * n

/-- The free (single-body) operator count of the n-rung tier: 1 + 3 n. -/
def freeOps (n : Nat) : Nat := 1 + 3 * n

/-- The entangled multi-body soup operator count: 4^n - (1 + 3 n). -/
def soupOps (n : Nat) : Nat := 4 ^ n - (1 + 3 * n)

/-- T.LP.8.1: the rung 1-4 tensor/algebraic split, the soup ladder, the
Kuratowski non-planarity bounds and the F_core geography. -/
def LP8_tensor_algebraic_gap_and_fcore_layering_stmt : Prop :=
  (tenDim 1 = algDim 1 ∧ tenDim 2 = algDim 2 ∧ algDim 3 < tenDim 3 ∧
    3 * tenDim 3 = 4 * algDim 3) ∧
  (freeOps 1 = 4 ∧ freeOps 2 = 7 ∧ freeOps 3 = 10 ∧ freeOps 4 = 13 ∧
    soupOps 1 = 0 ∧ soupOps 2 = 9 ∧ soupOps 3 = 54 ∧ soupOps 4 = 243 ∧
    freeOps 1 + soupOps 1 = 4 ∧ freeOps 2 + soupOps 2 = 16 ∧
    freeOps 3 + soupOps 3 = 64 ∧ freeOps 4 + soupOps 4 = 256 ∧
    soupOps 3 = 6 * soupOps 2 ∧ soupOps 2 * soupOps 4 = 2187) ∧
  (3 * 5 - 6 = 9 ∧ 9 < 10 ∧ 2 * 6 - 4 = 8 ∧ 8 < 9 ∧
    10 = freeOps 3 ∧ 9 = soupOps 2 ∧ 8 = BO0.su3Dim ∧ 9 = BO0.u3Dim) ∧
  (4 + 5 + 6 + 1 = 16 ∧ 16 = C_q ∧ 6 + 10 = 16 ∧ 16 + 1 = 17 ∧
    17 + 8 = 25 ∧ 25 + 1 = 26)

/-! ## B. the tr_3 quark-soup census -/

/-- Image weight of body-weight 0 (the singlet floor): 1. -/
def img0 : Nat := 1

/-- Kernel weight of body-weight 0: 0. -/
def ker0 : Nat := 0

/-- Image weight of body-weight 1 (the six one-body lifts): 6. -/
def img1 : Nat := 6

/-- Kernel weight of body-weight 1: 3. -/
def ker1 : Nat := 3

/-- Image weight of body-weight 2 (the nine two-body gates): 9. -/
def img2 : Nat := 9

/-- Kernel weight of body-weight 2 (the confined two-body sector): 18. -/
def ker2 : Nat := 18

/-- Image weight of body-weight 3: 0. -/
def img3 : Nat := 0

/-- Kernel weight of body-weight 3 (the confined three-body sector): 27. -/
def ker3 : Nat := 27

/-- The total quark-soup dimension: 54. -/
def soupTot : Nat := 54

/-- The tr_3 image of the soup: 9. -/
def soupImg : Nat := 9

/-- The tr_3 kernel of the soup: 45. -/
def soupKer : Nat := 45

/-- Body weight of the 3-qubit Pauli triple (i, j, k): the number of non-identity
factors among the three, each ranged over Fin 4 (index 0 = identity). -/
def bodyWeight (i j k : Fin 4) : Nat :=
  (if i.val ≠ 0 then 1 else 0) + (if j.val ≠ 0 then 1 else 0) + (if k.val ≠ 0 then 1 else 0)

/-- Whether the k-th factor of a Pauli triple survives the single trace under tr_3:
Tr(sigma_0) = 2, Tr(sigma_m) = 0 for m in {1, 2, 3}, so survival is exactly k = 0. -/
def tr3Survives (k : Fin 4) : Bool := decide (k.val = 0)

/-- The tr_3 image census at body weight w: the number of the 64 basis triples
(i, j, k) in Fin 4 x Fin 4 x Fin 4 of u(8) whose k-th factor survives the trace. -/
def countTr3Img (w : Nat) : Nat :=
  (List.finRange 4).foldl (fun acc i =>
    (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if k.val = 0 then
          if bodyWeight i j k = w then acc + 1 else acc
        else acc) acc) acc) 0

/-- The tr_3 kernel census at body weight w: the number of the 64 basis triples
(i, j, k) in Fin 4 x Fin 4 x Fin 4 of u(8) whose k-th factor is annihilated by the trace. -/
def countTr3Ker (w : Nat) : Nat :=
  (List.finRange 4).foldl (fun acc i =>
    (List.finRange 4).foldl (fun acc j =>
      (List.finRange 4).foldl (fun acc k =>
        if k.val ≠ 0 then
          if bodyWeight i j k = w then acc + 1 else acc
        else acc) acc) acc) 0

/-- The computed Fin 4^3 census statement closure: the 64 Pauli-triple counts
agree with the body-weight projection census and close the img/ker and soup
totals (16, 48, 28, 36, 54, 45, 64). -/
def LP8_tr3_computed_census_stmt : Prop :=
  countTr3Img 0 = img0 ∧ countTr3Img 1 = img1 ∧ countTr3Img 2 = img2 ∧ countTr3Img 3 = img3 ∧
  countTr3Ker 0 = ker0 ∧ countTr3Ker 1 = ker1 ∧ countTr3Ker 2 = ker2 ∧ countTr3Ker 3 = ker3 ∧
  countTr3Img 0 = 1 ∧ countTr3Img 1 = 6 ∧ countTr3Img 2 = 9 ∧ countTr3Img 3 = 0 ∧
  countTr3Ker 0 = 0 ∧ countTr3Ker 1 = 3 ∧ countTr3Ker 2 = 18 ∧ countTr3Ker 3 = 27 ∧
  img0 + img1 + img2 + img3 = 16 ∧ ker0 + ker1 + ker2 + ker3 = 48 ∧
  img0 + img2 + ker0 + ker2 = 28 ∧ img1 + img3 + ker1 + ker3 = 36 ∧
  soupImg + soupKer = soupTot ∧ soupImg = 9 ∧ soupKer = 45 ∧ soupTot = 54 ∧
  countTr3Img 0 + countTr3Img 1 + countTr3Img 2 + countTr3Img 3 +
    countTr3Ker 0 + countTr3Ker 1 + countTr3Ker 2 + countTr3Ker 3 = 64

/-- T.LP.8.2: the exact tr_3 projection census of u(8)[64] onto u(4)[16] and
the CKM/Koide ratio locks on the QB.2, QB.7 and LP.6 shares. -/
def LP8_u8_tr3_quark_soup_and_ckm_projection_stmt : Prop :=
  (1 + 6 + 9 + 0 = 16 ∧ 0 + 3 + 18 + 27 = 48 ∧ 16 + 48 = 64 ∧
    (1 + 9) + (0 + 18) = 28 ∧ (6 + 0) + (3 + 27) = 36 ∧
    soupImg + soupKer = soupTot ∧ ker2 + ker3 = 45 ∧ soupTot = 54 ∧
    28 + 36 = 64) ∧
  (qEq (⟨9, 54, by decide⟩ : RatV3) (qSub qOne QB7.sin2Delta) ∧
    qEq (⟨45, 54, by decide⟩ : RatV3) QB7.sin2Delta ∧
    qEq (⟨18, 45, by decide⟩ : RatV3) (qSub qOne QB7.cosThetaB) ∧
    qEq (⟨27, 45, by decide⟩ : RatV3) QB7.cosThetaB ∧
    qEq (⟨18, 54, by decide⟩ : RatV3) (⟨1, 3, by decide⟩ : RatV3) ∧
    qEq (⟨12, 54, by decide⟩ : RatV3) QB2.deltaL ∧
    qEq (⟨4, 54, by decide⟩ : RatV3) QB2.deltaQ) ∧
  (qEq LP6.s12 (⟨12, 54, by decide⟩ : RatV3) ∧
    qEq LP6.s12 (⟨2, soupOps 2, by decide⟩ : RatV3) ∧
    qEq (qMul (⟨45, 54, by decide⟩ : RatV3) (qMul LP6.s12 LP6.s12))
      (⟨10, soupOps 4, by decide⟩ : RatV3) ∧
    qEq LP6.s23 (⟨10, soupOps 4, by decide⟩ : RatV3) ∧
    qEq LP6.s13 (qMul (⟨18, 54, by decide⟩ : RatV3)
      (qMul LP6.s12 (qMul LP6.s12 LP6.s12))) ∧
    qEq LP6.s13 (⟨8, 2187, by decide⟩ : RatV3) ∧
    qEq LP6.s13 (qMul (⟨4, 45, by decide⟩ : RatV3) LP6.s23) ∧
    qEq (⟨4, 45, by decide⟩ : RatV3) (⟨4, soupKer, by decide⟩ : RatV3))

/-! ## C. the Orientation A witnesses -/

/-- The pi/6 upper-bound share 21/40 = piHi/6. -/
def thPiHi6 : RatV3 := ⟨21, 40, by decide⟩

/-- The pi/6 lower-bound share 157/300 = piLo/6. -/
def thPiLo6 : RatV3 := ⟨157, 300, by decide⟩

/-- The certified Orientation A cosine witness: cosSum 3 (21/40 - delta), a
lower bound for cos(pi/6 - delta) on the coarse bracket. -/
def cALo (delta : RatV3) : RatV3 := cosSum 3 (qSub thPiHi6 delta)

/-- The certified Orientation B cosine witness: cosSum 4 (157/300 + delta), an
upper bound for cos(pi/6 + delta) on the coarse bracket. -/
def cBHi (delta : RatV3) : RatV3 := cosSum 4 (qAdd thPiLo6 delta)

/-- T.LP.8.3: the universal QB.13 triple-product identity, the circle lock, the
exact Orientation A/B sign trichotomy and the certified four-fermion-channel
witnesses. -/
def LP8_orientation_a_uniqueness_and_sign_trichotomy_stmt : Prop :=
  (∀ c s r3 : RatV3,
    qEq (qSub (qMul (qOfInt 4) (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3))))
      (qNeg (qAdd
        (qMul (qMul (qOfInt 3) c) (qSub (qAdd (qMul c c) (qMul s s)) qOne))
        (qMul (qMul (qMul c s) s) (qSub (qMul r3 r3) (qOfInt 3)))))) ∧
  (∀ c s r3 : RatV3,
    (qEq (qAdd (qMul c c) (qMul s s)) qOne ∧ qEq (qMul r3 r3) (qOfInt 3)) →
      qEq (qMul (qOfInt 4) (qMul (QB13.c0 c) (qMul (QB13.c1 c s r3) (QB13.c2 c s r3))))
        (qMul c (qSub (qMul (qOfInt 4) (qMul c c)) (qOfInt 3)))) ∧
  (∀ c0 c1 c2 : RatV3,
    (qLt qZero c0 ∧ qEq (qAdd c1 c2) (qNeg c0) ∧
        qEq (qMul (qOfInt 4) (qMul c1 c2)) (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) ∧
        qLt (qOfInt 3) (qMul (qOfInt 4) (qMul c0 c0))) →
      qLt c1 qZero ∧ qLt c2 qZero) ∧
  (∀ c0 c1 c2 : RatV3,
    (qLt qZero c0 ∧ qEq (qAdd c1 c2) (qNeg c0) ∧
        qEq (qMul (qOfInt 4) (qMul c1 c2)) (qSub (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) ∧
        qLt (qMul (qOfInt 4) (qMul c0 c0)) (qOfInt 3)) →
      qLt qZero c1 ∨ qLt qZero c2) ∧
  (qEq (⟨2, 9, by decide⟩ : RatV3) QB2.deltaL ∧
    qEq (⟨1, 8, by decide⟩ : RatV3) QB2.deltaNu ∧
    qEq (⟨1, 9, by decide⟩ : RatV3) (qMul qHalf QB2.deltaL) ∧
    qEq (⟨2, 27, by decide⟩ : RatV3) QB2.deltaQ) ∧
  (qLt qZero (cALo (⟨2, 9, by decide⟩ : RatV3)) ∧
    qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cALo (⟨2, 9, by decide⟩ : RatV3))
      (cALo (⟨2, 9, by decide⟩ : RatV3)))) ∧
    qLt qZero (cBHi (⟨2, 9, by decide⟩ : RatV3)) ∧
    qLt (qMul (qOfInt 4) (qMul (cBHi (⟨2, 9, by decide⟩ : RatV3))
      (cBHi (⟨2, 9, by decide⟩ : RatV3)))) (qOfInt 3) ∧
    qLt qZero (cALo (⟨1, 8, by decide⟩ : RatV3)) ∧
    qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cALo (⟨1, 8, by decide⟩ : RatV3))
      (cALo (⟨1, 8, by decide⟩ : RatV3)))) ∧
    qLt qZero (cBHi (⟨1, 8, by decide⟩ : RatV3)) ∧
    qLt (qMul (qOfInt 4) (qMul (cBHi (⟨1, 8, by decide⟩ : RatV3))
      (cBHi (⟨1, 8, by decide⟩ : RatV3)))) (qOfInt 3) ∧
    qLt qZero (cALo (⟨1, 9, by decide⟩ : RatV3)) ∧
    qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cALo (⟨1, 9, by decide⟩ : RatV3))
      (cALo (⟨1, 9, by decide⟩ : RatV3)))) ∧
    qLt qZero (cBHi (⟨1, 9, by decide⟩ : RatV3)) ∧
    qLt (qMul (qOfInt 4) (qMul (cBHi (⟨1, 9, by decide⟩ : RatV3))
      (cBHi (⟨1, 9, by decide⟩ : RatV3)))) (qOfInt 3) ∧
    qLt qZero (cALo (⟨2, 27, by decide⟩ : RatV3)) ∧
    qLt (qOfInt 3) (qMul (qOfInt 4) (qMul (cALo (⟨2, 27, by decide⟩ : RatV3))
      (cALo (⟨2, 27, by decide⟩ : RatV3)))) ∧
    qLt qZero (cBHi (⟨2, 27, by decide⟩ : RatV3)) ∧
    qLt (qMul (qOfInt 4) (qMul (cBHi (⟨2, 27, by decide⟩ : RatV3))
      (cBHi (⟨2, 27, by decide⟩ : RatV3)))) (qOfInt 3))

/-! ## D. the block cards -/

/-!
@block D.LP.8.1 | Tensor-Algebraic Gap and F_core Layering | Definition | Math
@type op("tenDim"), op("algDim"), op("freeOps"), op("soupOps") : NN -> NN
@semantics op("tenDim")(n) := 2^n ; op("algDim")(n) := 2 dot.c n ; op("freeOps")(n) := 1 + 3 dot.c n ; op("soupOps")(n) := 4^n - (1 + 3 dot.c n)
@basis D.BT.1.1, T.BT.1.1, D.BO.0.1, D.BO.2.1
@math The rung ladder splits along the tensor dimension tenDim(n) = 2^n versus the algebraic dimension algDim(n) = 2 n: the first two rungs coincide (2 and 4, the Identical Realm), at n = 3 the gap opens as algDim 3 = 6 < 8 = tenDim 3 with the cleared ratio 8 : 6 = 4 : 3. The entangled multi-body soup operators soupOps(n) = 4^n - (1 + 3 n) count everything the 1 + 3 n free single-body operators do not: (0, 9, 54, 243) at rungs 1-4 with soupOps 3 = 6 soupOps 2 and soupOps 2 soupOps 4 = 2187. The Kuratowski bounds put 9 = 3 dot.c 5 - 6 < 10 = freeOps 3 (the K_5 excess 1) and 8 = 2 dot.c 6 - 4 < 9 = soupOps 2 (the K_3,3 excess 1, with 8 = dim su(3) and 9 = dim u(3)). The F_core geography of the 26D carrier closes as 4 + 5 + 6 + 1 = 16 = C_q (the inner 2 x 2 EW center, the G rim, the J+/J- fog rim and the D+ gateway corner), 6 + 10 = 16, 16 + 1 = 17, 17 + 8 = 25 and 25 + 1 = 26.
@phys The quark-soup naming of the entangled multi-body operators (soupOps = 4^n minus the single-body 1 + 3 n), the meson/baryon reading of the K_5 and K_3,3 planarity obstructions (edge excess 1 in each), and the F_core spatial-geography identification of 4 + 5 + 6 + 1 = 16 with the C_q pair-realm capacity are physical identifications evaluated on the 26D carrier layout and the D.BT.1.1 pair-realm shares.
@decl Qubiticks.LP8.tenDim
@decl Qubiticks.LP8.algDim
@decl Qubiticks.LP8.freeOps
@decl Qubiticks.LP8.soupOps

@block T.LP.8.1 | Tensor-Algebraic Gap and F_core Layering | Theorem | Math
@stmt op("tenDim")(1) = op("algDim")(1) and op("tenDim")(2) = op("algDim")(2) and op("algDim")(3) < op("tenDim")(3) and 3 dot.c op("tenDim")(3) = 4 dot.c op("algDim")(3) ; op("freeOps")(1) = 4 and op("freeOps")(2) = 7 and op("freeOps")(3) = 10 and op("freeOps")(4) = 13 and op("soupOps")(1) = 0 and op("soupOps")(2) = 9 and op("soupOps")(3) = 54 and op("soupOps")(4) = 243 and op("freeOps")(1) + op("soupOps")(1) = 4 and op("freeOps")(2) + op("soupOps")(2) = 16 and op("freeOps")(3) + op("soupOps")(3) = 64 and op("freeOps")(4) + op("soupOps")(4) = 256 and op("soupOps")(3) = 6 dot.c op("soupOps")(2) and op("soupOps")(2) dot.c op("soupOps")(4) = 2187 ; 3 dot.c 5 - 6 = 9 and 9 < 10 and 2 dot.c 6 - 4 = 8 and 8 < 9 and 10 = op("freeOps")(3) and 9 = op("soupOps")(2) and 8 = op("su3Dim") and 9 = op("u3Dim") ; 4 + 5 + 6 + 1 = 16 and C_q = 16 and 6 + 10 = 16 and 16 + 1 = 17 and 17 + 8 = 25 and 25 + 1 = 26
@basis D.LP.8.1, D.BT.1.1, T.BT.1.1, D.BO.0.1, T.BO.0.1, D.BO.2.1, T.BT.0.2
@math The divergences and closures are enumerated exactly: tenDim 1 = algDim 1 = 2, tenDim 2 = algDim 2 = 4 (the Identical Realm), algDim 3 = 6 < 8 = tenDim 3 with 3 tenDim 3 = 4 algDim 3; freeOps(1..4) = (4, 7, 10, 13) and soupOps(1..4) = (0, 9, 54, 243) partition the four two-site functions 4^n for n = 1..4, with the 9 -> 54 proliferation step (soupOps 3 = 6 soupOps 2) and the 9 x 243 = 2187 tower product; the Kuratowski bounds hold with excess exactly 1 in both (9 = 3 dot.c 5 - 6 < 10, 8 = 2 dot.c 6 - 4 < 9); and the F_core geography closes to the C_q pair-realm capacity 16 and then to 26 along the rung tower 16 -> 17 -> 25 -> 26.
@phys The tensor/algebraic split (2^n vs 2 n), the entangled soup ladder, the Kuratowski non-planarity obstructions of the soup graph, and the F_core spatial geography (4 + 5 + 6 + 1 = 16 with the 6 + 10 = 16, 16 + 1 = 17, 17 + 8 = 25, 25 + 1 = 26 rung closures) are quark-soup/meson/baryon readout identifications evaluated on the 26D carrier layout and the pair-realm shares.
@proof op("tenDim")(1) = op("algDim")(1) and op("tenDim")(2) = op("algDim")(2) and op("algDim")(3) < op("tenDim")(3) and 3 dot.c op("tenDim")(3) = 4 dot.c op("algDim")(3) | [D.LP.8.1, D.BT.1.1, T.BT.0.2]
@proof op("freeOps")(1) = 4 and op("freeOps")(2) = 7 and op("freeOps")(3) = 10 and op("freeOps")(4) = 13 and op("soupOps")(1) = 0 and op("soupOps")(2) = 9 and op("soupOps")(3) = 54 and op("soupOps")(4) = 243 and op("freeOps")(1) + op("soupOps")(1) = 4 and op("freeOps")(2) + op("soupOps")(2) = 16 and op("freeOps")(3) + op("soupOps")(3) = 64 and op("freeOps")(4) + op("soupOps")(4) = 256 and op("soupOps")(3) = 6 dot.c op("soupOps")(2) and op("soupOps")(2) dot.c op("soupOps")(4) = 2187 | [D.LP.8.1, D.BT.1.1, T.BT.0.2]
@proof 3 dot.c 5 - 6 = 9 and 9 < 10 and 2 dot.c 6 - 4 = 8 and 8 < 9 and 10 = op("freeOps")(3) and 9 = op("soupOps")(2) and 8 = op("su3Dim") and 9 = op("u3Dim") | [D.LP.8.1, D.BO.0.1, T.BO.0.1, D.BT.1.1]
@proof 4 + 5 + 6 + 1 = 16 and C_q = 16 and 6 + 10 = 16 and 16 + 1 = 17 and 17 + 8 = 25 and 25 + 1 = 26 | [D.LP.8.1, T.BT.1.1, D.BT.1.1, D.BO.2.1, T.BO.2.1]
@decl Qubiticks.LP8.LP8_tensor_algebraic_gap_and_fcore_layering

@block D.LP.8.2 | tr_3 Quark-Soup Projection Census | Definition | Math
@type op("img0"), op("ker0"), op("img1"), op("ker1"), op("img2"), op("ker2"), op("img3"), op("ker3"), op("soupTot"), op("soupImg"), op("soupKer") : NN
@semantics op("img0") := 1 ; op("ker0") := 0 ; op("img1") := 6 ; op("ker1") := 3 ; op("img2") := 9 ; op("ker2") := 18 ; op("img3") := 0 ; op("ker3") := 27 ; op("soupTot") := 54 ; op("soupImg") := 9 ; op("soupKer") := 45
@basis D.QB.2.4, D.QB.7.2, D.LP.6.1, D.BT.1.1
@math The body-weight tuples weigh the exact tr_3 projection of u(8)[64] onto u(4)[16]: image and kernel weights (1, 6, 9, 0) and (0, 3, 18, 27) per body weight 0..3, with total soup dimension 54 = soupImg + soupKer = 9 + 45 and the confined sector 45 = ker2 + ker3 = 18 + 27 (two-body and three-body).
@phys The quark-soup naming of the 54-dimensional tr_3 kernel (9 image + 45 confined, with 45 = 18 two-body + 27 three-body confined operators) is the meson/baryon readout of the u(8)[64] to u(4)[16] projection census evaluated on the QB.2 delta ladder, the QB.7 electroweak shares and the LP.6 Wolfenstein ladder.
@decl Qubiticks.LP8.img0
@decl Qubiticks.LP8.ker0
@decl Qubiticks.LP8.img1
@decl Qubiticks.LP8.ker1
@decl Qubiticks.LP8.img2
@decl Qubiticks.LP8.ker2
@decl Qubiticks.LP8.img3
@decl Qubiticks.LP8.ker3
@decl Qubiticks.LP8.soupTot
@decl Qubiticks.LP8.soupImg
@decl Qubiticks.LP8.soupKer
@decl Qubiticks.LP8.bodyWeight
@decl Qubiticks.LP8.tr3Survives
@decl Qubiticks.LP8.countTr3Img
@decl Qubiticks.LP8.countTr3Ker

@block T.LP.8.2 | u(8) to u(4) tr_3 Projection and the CKM Cascade | Theorem | Math
@stmt op("countTr3Img")(0) = 1 and op("countTr3Img")(1) = 6 and op("countTr3Img")(2) = 9 and op("countTr3Img")(3) = 0 and op("countTr3Ker")(0) = 0 and op("countTr3Ker")(1) = 3 and op("countTr3Ker")(2) = 18 and op("countTr3Ker")(3) = 27 ; 1 + 6 + 9 + 0 = 16 and 0 + 3 + 18 + 27 = 48 and 16 + 48 = 64 and (1 + 9) + (0 + 18) = 28 and (6 + 0) + (3 + 27) = 36 and op("soupImg") + op("soupKer") = 54 and op("ker2") + op("ker3") = 45 and 28 + 36 = 64 ; 9/54 = 1 - op("sin2Delta") and 45/54 = op("sin2Delta") and 18/45 = 1 - op("cosThetaB") and 27/45 = op("cosThetaB") and 18/54 = 1/3 and 12/54 = op("deltaL") and 4/54 = op("deltaQ") ; op("s12") = 12/54 and op("s12") = 2/9 and op("s23") = (45/54) dot.c op("s12")^2 and op("s23") = 10/243 and op("s13") = (18/54) dot.c op("s12")^3 and op("s13") = 8/2187 and op("s13") = (4/45) dot.c op("s23")
@basis D.LP.8.2, D.LP.8.1, D.QB.2.4, T.QB.2.4, D.QB.7.2, T.QB.7.2, D.LP.6.1, T.LP.6.3, D.BT.1.1
@math The body-weight census is computed directly over all 64 Pauli triples (i, j, k) in Fin 4 x Fin 4 x Fin 4 of u(8), never hardcoded: countTr3Img w counts the triples whose third factor survives the single trace (Tr(sigma_0) = 2, Tr(sigma_m) = 0) of body weight w, agreeing with the image weights (1, 6, 9, 0); countTr3Ker w counts the trace-annihilated triples, agreeing with the kernel weights (0, 3, 18, 27). The row and parity sums close: 1 + 6 + 9 + 0 = 16, 0 + 3 + 18 + 27 = 48, 16 + 48 = 64, the T_3-even weight (1 + 9) + (0 + 18) = 28, the T_3-odd weight (6 + 0) + (3 + 27) = 36, soupImg + soupKer = 54 and ker2 + ker3 = 45. The exact projection fractions land on the committed shares: 9/54 = 1 - sin2Delta = 1/6, 45/54 = sin2Delta = 5/6, 18/45 = 1 - cosThetaB = 2/5, 27/45 = cosThetaB = 3/5, 18/54 = 1/3, 12/54 = deltaL = 2/9 and 4/54 = deltaQ = 2/27. The complete CKM hop cascade follows from the census: s12 = 12/54 = 2/soupOps 2 = 2/9, s23 = (45/54) s12^2 = 10/soupOps 4 = 10/243, s13 = (18/54) s12^3 = 8/(soupOps 2 soupOps 4) = 8/2187, and the step ratio locks as s13 = (4/45) s23 with 4 = Str_S(I_16) and 45 = soupKer.
@phys The exact body-weight tr_3 projection census of u(8)[64] onto u(4)[16] (54 = 9 image + 45 confined, with 45 = 18 two-body + 27 three-body) is the quark-soup readout, and the CKM ratio locks (s12, s23, s13 on the QB.7 sine-square and cosine shares and the QB.2 delta ladder, with the step ratio 4/45 = Str_S(I_16)/soupKer) are physical identifications on the LP.6 Wolfenstein ladder; no horizon-decay constant enters.
@proof op("countTr3Img")(0) = 1 ; op("countTr3Img")(1) = 6 ; op("countTr3Img")(2) = 9 ; op("countTr3Img")(3) = 0 ; op("countTr3Ker")(0) = 0 ; op("countTr3Ker")(1) = 3 ; op("countTr3Ker")(2) = 18 ; op("countTr3Ker")(3) = 27 | [D.LP.8.2, D.LP.8.1, D.BT.1.1]
@proof 1 + 6 + 9 + 0 = 16 and 0 + 3 + 18 + 27 = 48 and 16 + 48 = 64 and (1 + 9) + (0 + 18) = 28 and (6 + 0) + (3 + 27) = 36 and op("soupImg") + op("soupKer") = 54 and op("ker2") + op("ker3") = 45 and 28 + 36 = 64 | [D.LP.8.2, D.LP.8.1, D.BT.1.1]
@proof 9/54 = 1 - op("sin2Delta") and 45/54 = op("sin2Delta") and 18/45 = 1 - op("cosThetaB") and 27/45 = op("cosThetaB") and 18/54 = 1/3 and 12/54 = op("deltaL") and 4/54 = op("deltaQ") | [D.LP.8.2, D.QB.7.2, T.QB.7.2, D.QB.2.4, D.BT.1.1]
@proof op("s12") = 12/54 and op("s12") = 2/9 and op("s23") = (45/54) dot.c op("s12")^2 and op("s23") = 10/243 and op("s13") = (18/54) dot.c op("s12")^3 and op("s13") = 8/2187 and op("s13") = (4/45) dot.c op("s23") | [D.LP.8.2, D.LP.8.1, D.LP.6.1, T.LP.6.3, D.QB.2.4, D.BT.1.1]
@proof op("countTr3Img")(0) = op("img0") and op("countTr3Img")(1) = op("img1") and op("countTr3Img")(2) = op("img2") and op("countTr3Img")(3) = op("img3") and op("countTr3Ker")(0) = op("ker0") and op("countTr3Ker")(1) = op("ker1") and op("countTr3Ker")(2) = op("ker2") and op("countTr3Ker")(3) = op("ker3") and op("img0") + op("img1") + op("img2") + op("img3") = 16 and op("ker0") + op("ker1") + op("ker2") + op("ker3") = 48 and op("img0") + op("img2") + op("ker0") + op("ker2") = 28 and op("img1") + op("img3") + op("ker1") + op("ker3") = 36 and op("soupImg") + op("soupKer") = op("soupTot") and op("soupTot") = 54 | [D.LP.8.2, D.LP.8.1, D.BT.1.1]
@decl Qubiticks.LP8.LP8_u8_tr3_quark_soup_and_ckm_projection
@decl Qubiticks.LP8.LP8_tr3_computed_census

@block D.LP.8.3 | Orientation A Witness Shares | Definition | Math
@type op("thPiHi6"), op("thPiLo6") : bb(Q) ; op("cALo"), op("cBHi") : bb(Q) -> bb(Q)
@semantics op("thPiHi6") := 21/40 ; op("thPiLo6") := 157/300 ; op("cALo")(delta) := op("cosSum")(3, 21/40 - delta) ; op("cBHi")(delta) := op("cosSum")(4, 157/300 + delta)
@basis D.BT.3.2, D.QB.13.1, T.QB.13.2, D.QB.2.4, D.BT.1.1
@math On the coarse pi bracket piLo = 314/100, piHi = 315/100 the pi/6 shares are thPiHi6 = 21/40 and thPiLo6 = 157/300. The Orientation A witness cALo(delta) = cosSum 3 (21/40 - delta) is a certified lower bound for cos(pi/6 - delta), and the Orientation B witness cBHi(delta) = cosSum 4 (157/300 + delta) is a certified upper bound for cos(pi/6 + delta).
@phys The certified cosine witnesses of the fermion channels (delta wired to QB.2.deltaL, QB.2.deltaNu, (1/2) QB.2.deltaL and QB.2.deltaQ) are the quark-soup/Koide readout of the QB.13 slots on the coarse pi bracket; the Orientation A/B naming of the positive-lapse and horizon-crossed states is a physical identification.
@decl Qubiticks.LP8.thPiHi6
@decl Qubiticks.LP8.thPiLo6
@decl Qubiticks.LP8.cALo
@decl Qubiticks.LP8.cBHi

@block T.LP.8.3 | Orientation A Uniqueness and the Sign Trichotomy | Theorem | Math
@stmt forall c, s, r_3 : bb(Q)[i] ; 4 dot.c op("c0")(c) dot.c op("c1")(c, s, r_3) dot.c op("c2")(c, s, r_3) - c dot.c (4 dot.c c^2 - 3) = -(3 dot.c c dot.c (c^2 + s^2 - 1) + c dot.c s^2 dot.c (r_3^2 - 3)) ; forall c, s, r_3 : bb(Q)[i] ; (c^2 + s^2 = 1 and r_3^2 = 3) ==> 4 dot.c op("c0")(c) dot.c op("c1")(c, s, r_3) dot.c op("c2")(c, s, r_3) = c dot.c (4 dot.c c^2 - 3) ; forall c_0, c_1, c_2 : bb(Q)[i] ; (0 < c_0 and c_1 + c_2 = -c_0 and 4 dot.c c_1 dot.c c_2 = 4 dot.c c_0^2 - 3 and 3 < 4 dot.c c_0^2) ==> (c_1 < 0 and c_2 < 0) ; forall c_0, c_1, c_2 : bb(Q)[i] ; (0 < c_0 and c_1 + c_2 = -c_0 and 4 dot.c c_1 dot.c c_2 = 4 dot.c c_0^2 - 3 and 4 dot.c c_0^2 < 3) ==> (0 < c_1 or 0 < c_2) ; 2/9 = op("deltaL") and 1/8 = op("deltaNu") and 1/9 = (1/2) dot.c op("deltaL") and 2/27 = op("deltaQ") ; 0 < op("cALo")(2/9) and 3 < 4 dot.c op("cALo")(2/9)^2 and 0 < op("cBHi")(2/9) and 4 dot.c op("cBHi")(2/9)^2 < 3 and 0 < op("cALo")(1/8) and 3 < 4 dot.c op("cALo")(1/8)^2 and 0 < op("cBHi")(1/8) and 4 dot.c op("cBHi")(1/8)^2 < 3 and 0 < op("cALo")(1/9) and 3 < 4 dot.c op("cALo")(1/9)^2 and 0 < op("cBHi")(1/9) and 4 dot.c op("cBHi")(1/9)^2 < 3 and 0 < op("cALo")(2/27) and 3 < 4 dot.c op("cALo")(2/27)^2 and 0 < op("cBHi")(2/27) and 4 dot.c op("cBHi")(2/27)^2 < 3
@basis D.LP.8.3, D.QB.13.1, T.QB.13.1, T.BT.1.3, D.BT.3.2, T.QB.13.2, D.QB.2.4, T.QB.2.4, D.BT.1.1
@math Universally over the share line, the exact QB.13 triple-product certificate is 4 c0 c1 c2 - c(4 c^2 - 3) = -3 c (c^2 + s^2 - 1) - c s^2 (r_3^2 - 3), so the circle lock c^2 + s^2 = 1 with r_3^2 = 3 forces 4 c0 c1 c2 = c (4 c^2 - 3). The Orientation A/B sign trichotomy is pure ordered-field algebra: whenever 0 < c0, c1 + c2 = -c0 and 4 c1 c2 = 4 c0^2 - 3, the Orientation A regime 3 < 4 c0^2 forces c1 < 0 and c2 < 0 (one positive-lapse Generation-1 state, two horizon-crossed decays), while the Orientation B regime 4 c0^2 < 3 forces 0 < c1 or 0 < c2 (two positive-lapse states trapping a heavy generation below the pi/2 horizon). On the coarse pi bracket, all four fermion channels certify 0 < cALo with 3 < 4 cALo^2 and 0 < cBHi with 4 cBHi^2 < 3, lifting onto cosRatCut through the cosSum bracket lemmas.
@phys The Orientation A (one positive-lapse Generation-1 state with two horizon-crossed decaying states) versus Orientation B (two positive-lapse states, heavy generation below the pi/2 horizon) sign trichotomy of the QB.13 triple is the quark-soup/Koide readout, and the four fermion channels are wired to the QB.2 delta shares (deltaL, deltaNu, (1/2) deltaL, deltaQ) as physical identifications; the certificates are numerical, with no real-number branch cut.
@proof forall c, s, r_3 : bb(Q)[i] ; 4 dot.c op("c0")(c) dot.c op("c1")(c, s, r_3) dot.c op("c2")(c, s, r_3) - c dot.c (4 dot.c c^2 - 3) = -(3 dot.c c dot.c (c^2 + s^2 - 1) + c dot.c s^2 dot.c (r_3^2 - 3)) | [D.LP.8.3, D.QB.13.1, T.QB.13.1, D.BT.1.1]
@proof forall c, s, r_3 : bb(Q)[i] ; (c^2 + s^2 = 1 and r_3^2 = 3) ==> 4 dot.c op("c0")(c) dot.c op("c1")(c, s, r_3) dot.c op("c2")(c, s, r_3) = c dot.c (4 dot.c c^2 - 3) | [D.LP.8.3, D.QB.13.1, T.QB.13.1, D.BT.1.1]
@proof forall c_0, c_1, c_2 : bb(Q)[i] ; (0 < c_0 and c_1 + c_2 = -c_0 and 4 dot.c c_1 dot.c c_2 = 4 dot.c c_0^2 - 3 and 3 < 4 dot.c c_0^2) ==> (c_1 < 0 and c_2 < 0) | [D.LP.8.3, T.BT.1.3, D.BT.1.1]
@proof forall c_0, c_1, c_2 : bb(Q)[i] ; (0 < c_0 and c_1 + c_2 = -c_0 and 4 dot.c c_1 dot.c c_2 = 4 dot.c c_0^2 - 3 and 4 dot.c c_0^2 < 3) ==> (0 < c_1 or 0 < c_2) | [D.LP.8.3, T.BT.1.3, D.BT.1.1]
@proof 2/9 = op("deltaL") and 1/8 = op("deltaNu") and 1/9 = (1/2) dot.c op("deltaL") and 2/27 = op("deltaQ") ; 0 < op("cALo")(2/9) and 3 < 4 dot.c op("cALo")(2/9)^2 and 0 < op("cBHi")(2/9) and 4 dot.c op("cBHi")(2/9)^2 < 3 | [D.LP.8.3, D.QB.2.4, D.BT.3.2, T.QB.13.2, D.BT.1.1]
@proof 0 < op("cALo")(1/8) and 3 < 4 dot.c op("cALo")(1/8)^2 and 0 < op("cBHi")(1/8) and 4 dot.c op("cBHi")(1/8)^2 < 3 and 0 < op("cALo")(1/9) and 3 < 4 dot.c op("cALo")(1/9)^2 and 0 < op("cBHi")(1/9) and 4 dot.c op("cBHi")(1/9)^2 < 3 and 0 < op("cALo")(2/27) and 3 < 4 dot.c op("cALo")(2/27)^2 and 0 < op("cBHi")(2/27) and 4 dot.c op("cBHi")(2/27)^2 < 3 | [D.LP.8.3, D.QB.2.4, D.BT.3.2, T.QB.13.2, D.BT.1.1]
@decl Qubiticks.LP8.LP8_orientation_a_uniqueness_and_sign_trichotomy
-/

end LP8

end Qubiticks
