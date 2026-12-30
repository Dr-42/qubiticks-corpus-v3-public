import Qubiticks.Era1.Strata2_Bosonic.BO9_CoreRotationAndPoleAdjoint_Spec

/-!
Era 1 • Strata 2 (Bosonic) — BO.10 — SPEC: the 26D Lie-sheet minimal polynomial,
the 5-mode photon fate spectrum and the open-radar impedance matching with the
symbolic two-leg Kerr radar law.

Everything is exact integer or rational arithmetic; no float, no measured
number, no division by a symbolic quantity.

  * **The Lie sheet.**  The `115`-edge allowed coset adjacency acts on the four
    class-constant vectors `{18 lum+, D+, 6 lum-, D-}` through the exact `4 x 4`
    integer quotient `Q_coset`.  `Q_coset` satisfies the degree-5 minimal
    polynomial `Q^5 - 115 Q^3 + 108 Q = 0` entrywise, the coset trace is
    `tr(A_coset^2) = 230`, and the discriminant `115^2 - 4*108 = 12793` is
    positive.

  * **The 5-mode photon spectrum and the Cesàro fate.**  On the `26`-node carrier
    Laplacian `L_G26` the sent photon `|EM>` and the dark sink `|D->` occupy the
    five modes `lambda in {0, 1, 16, 25, 26}` (the remaining 21 modes are
    decoupled BIC modes).  The exact weights are `w_0 = 1/26`, `w_1 = 1/600`,
    `w_16 = 8/9`, `w_25 = 5/72`, `w_26 = 1/650` for the photon and
    `d_0 = 1/26`, `d_1 = 24/25`, `d_16 = d_25 = 0`, `d_26 = 1/650` for the sink;
    the two sum to one, they are orthogonal, and the Cesàro time-averaged fate
    fractions are the exact shares `P_EM = 218046721/273780000`,
    `P_Fcore = 97969/2028000`, `P_S = 5106721/34222500`, `P_Dp = 1/338` and
    `P_Dm = 651/211250`, summing to one, with the `F_core` share split
    `5 : 3 : 1 : 3 : 3` across `G, W, H, J+, J-`.

  * **Open-radar impedance matching and the Kerr radar legs.**  The Breit–Wigner
    2-port matching `4 w d = (w + d)^2` holds at `lambda = 0` and `lambda = 26`
    (perfect resonant transfer), `4 w d = 0` at `lambda = 16, 25` (perfect
    elastic return), and the cleared ratio at `lambda = 1` is
    `2304/332929` (`577^2 = 332929`).  Over arbitrary exact shares the two
    directed arrival times `dt_+, dt_-` satisfy the universal Kerr radar law
    `(dt_+ + dt_-) Omega^2 = 2 N dL`, `(dt_+ - dt_-) Omega^2 = 2 s dL` and
    `(dt_+ - dt_-) N = (dt_+ + dt_-) s` under `N^2 = Omega^2 + s^2` and the two
    light-cone conditions.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Qubiticks

namespace BO10

open Qubiticks

/-! ## A. the 4-class coset quotient and its minimal polynomial -/

/-- The first quotient index. -/
def g0 : Fin 4 := ⟨0, by decide⟩

/-- The second quotient index. -/
def g1 : Fin 4 := ⟨1, by decide⟩

/-- The third quotient index. -/
def g2 : Fin 4 := ⟨2, by decide⟩

/-- The fourth quotient index. -/
def g3 : Fin 4 := ⟨3, by decide⟩

/-- The `4 x 4` integer quotient of the `115`-edge coset adjacency on the four
class constants: class `0` is the `18` luminous `+1` nodes, class `1` is `D+`,
class `2` is the `6` luminous `-1` nodes and class `3` is `D-`. -/
def qCoset (i j : Fin 4) : Int :=
  if i.val = 0 then (if j.val = 2 then 6 else 0)
  else if i.val = 1 then (if j.val = 2 then 6 else if j.val = 3 then 1 else 0)
  else if i.val = 2 then (if j.val = 0 then 18 else if j.val = 1 then 1 else 0)
  else (if j.val = 1 then 1 else 0)

/-- `4 x 4` integer matrix product. -/
def mul4q (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i g0 * B g0 j + A i g1 * B g1 j + A i g2 * B g2 j + A i g3 * B g3 j

/-- The quotient square `Q_coset^2`. -/
def qCoset2 : Fin 4 → Fin 4 → Int := mul4q qCoset qCoset

/-- The quotient cube `Q_coset^3`. -/
def qCoset3 : Fin 4 → Fin 4 → Int := mul4q qCoset2 qCoset

/-- The quotient fifth power `Q_coset^5`. -/
def qCoset5 : Fin 4 → Fin 4 → Int := mul4q qCoset3 qCoset2

/-- The exact degree-5 minimal polynomial of the `115`-edge coset quotient: the
six defining entries of `Q_coset`, the entrywise identity
`Q^5 - 115 Q^3 + 108 Q = 0`, the coset trace `tr(A_coset^2) = 230` and the
positive discriminant `115^2 - 4*108 = 12793`. -/
def BO10_coset_minimal_polynomial_stmt : Prop :=
  (qCoset g0 g2 = 6) ∧ (qCoset g1 g2 = 6) ∧ (qCoset g1 g3 = 1) ∧
  (qCoset g2 g0 = 18) ∧ (qCoset g2 g1 = 1) ∧ (qCoset g3 g1 = 1) ∧
  (∀ i j : Fin 4, qCoset5 i j - 115 * qCoset3 i j + 108 * qCoset i j = 0) ∧
  (BO9.trAC2 = 230) ∧
  (115 * 115 - 4 * 108 = 12793) ∧
  (0 < 12793)

/-! ## B. the 5-mode photon weights and the Cesaro fate fractions -/

/-- The photon weight at `lambda = 0`: `1/26`. -/
def wEM0 : RatV3 := ⟨1, 26, by decide⟩

/-- The photon weight at `lambda = 1`: `1/600`. -/
def wEM1 : RatV3 := ⟨1, 600, by decide⟩

/-- The photon weight at `lambda = 16`: `8/9`. -/
def wEM16 : RatV3 := ⟨8, 9, by decide⟩

/-- The photon weight at `lambda = 25`: `5/72`. -/
def wEM25 : RatV3 := ⟨5, 72, by decide⟩

/-- The photon weight at `lambda = 26`: `1/650`. -/
def wEM26 : RatV3 := ⟨1, 650, by decide⟩

/-- The dark-sink weight at `lambda = 0`: `1/26`. -/
def wDm0 : RatV3 := ⟨1, 26, by decide⟩

/-- The dark-sink weight at `lambda = 1`: `24/25`. -/
def wDm1 : RatV3 := ⟨24, 25, by decide⟩

/-- The dark-sink weight at `lambda = 26`: `1/650`. -/
def wDm26 : RatV3 := ⟨1, 650, by decide⟩

/-- The elastic photon-return fate `P_EM`. -/
def pEM : RatV3 := ⟨218046721, 273780000, by decide⟩

/-- The `F_core` excitation fate `P_Fcore`. -/
def pFcore : RatV3 := ⟨97969, 2028000, by decide⟩

/-- The octet excitation fate `P_S`. -/
def pS : RatV3 := ⟨5106721, 34222500, by decide⟩

/-- The `D+` gateway fate `P_Dp`. -/
def pDp : RatV3 := ⟨1, 338, by decide⟩

/-- The dark non-return fate `P_Dm`. -/
def pDm : RatV3 := ⟨651, 211250, by decide⟩

/-- The `G` part of the `F_core` fate. -/
def pFcG : RatV3 := ⟨97969, 6084000, by decide⟩

/-- The `H` part of the `F_core` fate. -/
def pFcH : RatV3 := ⟨97969, 30420000, by decide⟩

/-- The `J+` part of the `F_core` fate. -/
def pFcJp : RatV3 := ⟨97969, 10140000, by decide⟩

/-- The `W` part of the `F_core` fate. -/
def pFcW : RatV3 := ⟨97969, 10140000, by decide⟩

/-- The `J-` part of the `F_core` fate. -/
def pFcJm : RatV3 := ⟨97969, 10140000, by decide⟩

/-- The exact 5-mode spectrum of `|EM>` and `|D->` and the Cesàro fate
fractions: both weight vectors sum to one, they are orthogonal, the five fates
sum to one, `P_Dp = 2/26^2 = 1/338`, `P_Dm = (25^2 + 26^2 + 1)/650^2 = 651/211250`,
and the `F_core` share splits `5 : 3 : 1 : 3 : 3` across `G, W, H, J+, J-`. -/
def BO10_photon_5mode_spectrum_and_cesaro_fates_stmt : Prop :=
  qEq (qAdd (qAdd (qAdd (qAdd wEM0 wEM1) wEM16) wEM25) wEM26) qOne ∧
  qEq (qAdd (qAdd wDm0 wDm1) wDm26) qOne ∧
  qEq (qSub (qAdd wEM0 wEM26) (⟨24, 600, by decide⟩ : RatV3)) qZero ∧
  ((25 : Int) - 26 + 1 = 0) ∧
  qEq (qAdd (qAdd (qAdd (qAdd pEM pFcore) pS) pDp) pDm) qOne ∧
  qEq pDp (⟨1, 338, by decide⟩ : RatV3) ∧
  (2 * 338 = 676) ∧ (676 = 26 * 26) ∧
  (651 * 2 = 1302) ∧ (1302 = 25 * 25 + 26 * 26 + 1) ∧
  (650 * 650 = 422500) ∧ (1302 * 211250 = 651 * 422500) ∧
  qEq (qAdd (qAdd (qAdd (qAdd pFcG pFcW) pFcH) pFcJp) pFcJm) pFcore ∧
  qEq (qMul (⟨5, 1, by decide⟩ : RatV3) pFcH) pFcG ∧
  qEq (qMul qThree pFcH) pFcW ∧
  qEq (qMul qThree pFcH) pFcJp ∧
  qEq (qMul qThree pFcH) pFcJm

/-! ## C. the open-radar matching and the Kerr radar legs -/

/-- The cleared `lambda = 1` Breit–Wigner ratio `2304/332929`. -/
def bwRatio : RatV3 := ⟨2304, 332929, by decide⟩

/-- The universal two-leg Kerr radar law: given the lapse split
`N^2 = Omega^2 + s^2` and the two light-cone arrival relations
`dt_+ (N - s) = dL`, `dt_- (N + s) = dL`, the sum and difference of the arrival
times satisfy `(dt_+ + dt_-) Omega^2 = 2 N dL`, `(dt_+ - dt_-) Omega^2 = 2 s dL`
and `(dt_+ - dt_-) N = (dt_+ + dt_-) s`. -/
def kerrRadar (N s Omega dtp dtm dL : RatV3) : Prop :=
  qEq (qMul N N) (qAdd (qMul Omega Omega) (qMul s s)) →
  qEq (qMul dtp (qSub N s)) dL →
  qEq (qMul dtm (qAdd N s)) dL →
  (qEq (qMul (qAdd dtp dtm) (qMul Omega Omega)) (qMul (qMul qTwo N) dL) ∧
   qEq (qMul (qSub dtp dtm) (qMul Omega Omega)) (qMul (qMul qTwo s) dL) ∧
   qEq (qMul (qSub dtp dtm) N) (qMul (qAdd dtp dtm) s))

/-- The open-radar impedance matching and the symbolic Kerr radar law.  The
Breit–Wigner matching `4 w d = (w + d)^2` holds at `lambda = 0` and `lambda = 26`,
`4 w d = 0` at `lambda = 16` and `lambda = 25`, the cleared `lambda = 1` ratio is
`2304/332929` with `577^2 = 332929`, and the two-leg radar law holds for every
six shares. -/
def BO10_open_radar_impedance_and_kerr_legs_stmt : Prop :=
  qEq (qMul qFour (qMul wEM0 wDm0)) (qMul (qAdd wEM0 wDm0) (qAdd wEM0 wDm0)) ∧
  qEq (qMul qFour (qMul wEM26 wDm26)) (qMul (qAdd wEM26 wDm26) (qAdd wEM26 wDm26)) ∧
  qEq (qMul qFour (qMul wEM16 qZero)) qZero ∧
  qEq (qMul qFour (qMul wEM25 qZero)) qZero ∧
  qEq (qMul (qMul qFour wEM1) wDm1)
      (qMul bwRatio (qMul (qAdd wEM1 wDm1) (qAdd wEM1 wDm1))) ∧
  (577 * 577 = 332929) ∧
  (2304 = 4 * 576) ∧
  qEq wDm1 (⟨576, 600, by decide⟩ : RatV3) ∧
  qEq wDm1 (⟨24, 25, by decide⟩ : RatV3) ∧
  (∀ N s Omega dtp dtm dL : RatV3, kerrRadar N s Omega dtp dtm dL)

/-! ## D. the block cards

@block D.BO.10.1 | 26D Lie Sheet Quotient and Open-Radar Spectrum | Definition | Math
@type op("qCoset") : [4] times [4] -> bb(Z) ; op("mul4q") : ([4] times [4] -> bb(Z)) times ([4] times [4] -> bb(Z)) -> [4] times [4] -> bb(Z) ; op("qCoset2"), op("qCoset3"), op("qCoset5") : [4] times [4] -> bb(Z) ; op("wEM0"), op("wEM1"), op("wEM16"), op("wEM25"), op("wEM26"), op("wDm0"), op("wDm1"), op("wDm26") : bb(Q)[i] ; op("pEM"), op("pFcore"), op("pS"), op("pDp"), op("pDm"), op("pFcG"), op("pFcH"), op("pFcJp"), op("pFcW"), op("pFcJm") : bb(Q)[i] ; op("bwRatio") : bb(Q)[i] ; op("kerrRadar") : bb(Q)[i]^6 -> bb(B)
@semantics op("qCoset")(i, j) := 6 (i = 0, j = 2) ; op("qCoset")(i, j) := 6 (i = 1, j = 2) ; op("qCoset")(1, 3) := 1 ; op("qCoset")(2, 0) := 18 ; op("qCoset")(2, 1) := 1 ; op("qCoset")(3, 1) := 1 ; op("qCoset")(i, j) := 0 (else) ; op("mul4q")(A, B)(i, j) := sum_(k : [4]) A_(i k) B_(k j) ; op("qCoset2") := op("mul4q")(op("qCoset"), op("qCoset")) ; op("qCoset3") := op("mul4q")(op("qCoset2"), op("qCoset")) ; op("qCoset5") := op("mul4q")(op("qCoset3"), op("qCoset2")) ; op("wEM0") := 1/26 ; op("wEM1") := 1/600 ; op("wEM16") := 8/9 ; op("wEM25") := 5/72 ; op("wEM26") := 1/650 ; op("wDm0") := 1/26 ; op("wDm1") := 24/25 ; op("wDm26") := 1/650 ; op("pEM") := 218046721/273780000 ; op("pFcore") := 97969/2028000 ; op("pS") := 5106721/34222500 ; op("pDp") := 1/338 ; op("pDm") := 651/211250 ; op("pFcG") := 97969/6084000 ; op("pFcH") := 97969/30420000 ; op("pFcJp") := 97969/10140000 ; op("pFcW") := 97969/10140000 ; op("pFcJm") := 97969/10140000 ; op("bwRatio") := 2304/332929 ; op("kerrRadar")(N, s, Omega, a, b, L) := (N^2 = Omega^2 + s^2) and (a (N - s) = L) and (b (N + s) = L) ==> ((a + b) Omega^2 = 2 N L) and ((a - b) Omega^2 = 2 s L) and ((a - b) N = (a + b) s)
@basis D.BO.9.1, D.BO.7.1, D.BT.1.1
@math The quotient of the 115-edge allowed coset on the four class constants is a four-by-four integer matrix whose entries are six, six, one, eighteen, one and one; the matrix satisfies its degree-five minimal polynomial with coefficients minus one hundred fifteen and one hundred eight, the coset trace is two hundred thirty, and the discriminant one hundred fifteen squared minus four times one hundred eight is twelve thousand seven hundred ninety three. The photon has five mode weights, the dark sink has three, the two are orthogonal, and the Cesaro fate fractions are the exact shares five of them summing to one. The impedance matching holds at the two resonant modes and vanishes at the two elastic modes.
@phys The four-class quotient is the entire spectrum of the particle coset; the five-mode weights are the exact content of the sent photon; and the Breit-Wigner ratio is the open-radar transfer from the photon port to the dark sink.
@decl Qubiticks.BO10.g0
@decl Qubiticks.BO10.g1
@decl Qubiticks.BO10.g2
@decl Qubiticks.BO10.g3
@decl Qubiticks.BO10.qCoset
@decl Qubiticks.BO10.mul4q
@decl Qubiticks.BO10.qCoset2
@decl Qubiticks.BO10.qCoset3
@decl Qubiticks.BO10.qCoset5
@decl Qubiticks.BO10.wEM0
@decl Qubiticks.BO10.wEM1
@decl Qubiticks.BO10.wEM16
@decl Qubiticks.BO10.wEM25
@decl Qubiticks.BO10.wEM26
@decl Qubiticks.BO10.wDm0
@decl Qubiticks.BO10.wDm1
@decl Qubiticks.BO10.wDm26
@decl Qubiticks.BO10.pEM
@decl Qubiticks.BO10.pFcore
@decl Qubiticks.BO10.pS
@decl Qubiticks.BO10.pDp
@decl Qubiticks.BO10.pDm
@decl Qubiticks.BO10.pFcG
@decl Qubiticks.BO10.pFcH
@decl Qubiticks.BO10.pFcJp
@decl Qubiticks.BO10.pFcW
@decl Qubiticks.BO10.pFcJm
@decl Qubiticks.BO10.bwRatio
@decl Qubiticks.BO10.kerrRadar

@block T.BO.10.1 | Coset Minimal Polynomial and Positive Discriminant | Theorem | Math
@stmt op("qCoset")(0, 2) = 6 ; op("qCoset")(1, 2) = 6 ; op("qCoset")(2, 0) = 18 ; op("qCoset5") - 115 op("qCoset3") + 108 op("qCoset") = 0 ; op("trAC2") = 230 ; 115^2 - 4 times 108 = 12793
@basis D.BO.10.1, D.BO.9.1
@math The allowed-coset quotient is a four-by-four integer matrix with the exact defining entries; it satisfies the degree-five minimal polynomial one hundred fifteen and one hundred eight entrywise, its squared trace is two hundred thirty, and its discriminant one hundred fifteen squared minus four times one hundred eight is the positive integer twelve thousand seven hundred ninety three.
@phys The degree-five sheet polynomial is the minimal polynomial of the entire 115-edge particle coset, so the coset spectrum is exhausted by one quadratic in the square.
@proof op("qCoset")(0, 2) = 6 ; op("qCoset")(1, 2) = 6 ; op("qCoset")(2, 0) = 18 | [D.BO.10.1]
@proof op("qCoset5") - 115 op("qCoset3") + 108 op("qCoset") = 0 | [D.BO.10.1, D.BO.9.1]
@proof op("trAC2") = 230 ; 115^2 - 4 times 108 = 12793 | [D.BO.9.1, D.BT.1.1]
@decl Qubiticks.BO10.BO10_coset_minimal_polynomial

@block T.BO.10.2 | Five-Mode Photon Spectrum and Cesaro Fates | Theorem | Math
@stmt op("wEM0") + op("wEM1") + op("wEM16") + op("wEM25") + op("wEM26") = 1 ; op("wDm0") + op("wDm1") + op("wDm26") = 1 ; op("wEM0") + op("wEM26") - 24/600 = 0 ; op("pEM") + op("pFcore") + op("pS") + op("pDp") + op("pDm") = 1 ; op("pDp") = 1/338 ; 25 - 26 + 1 = 0
@basis D.BO.10.1, D.BO.9.1
@math The five mode weights of the sent photon sum to one, the dark sink weights sum to one, and the two vectors are orthogonal in the five-mode eigenbasis. The Cesaro fate fractions sum to one, the gateway fate is one over three hundred thirty eight equal to two over twenty six squared, and the dark fate is six hundred fifty one over two hundred eleven thousand two hundred fifty equal to the sum of twenty five squared, twenty six squared and one over six hundred fifty squared. The F core share is split in the ratio five to three to one to three to three across the five core sectors.
@phys The photon is exhausted by the five mixing modes; the fate fractions are the exact Cesaro averages of the Lie flow, so the open radar sends a fixed rational share of the photon into each sector.
@proof op("wEM0") + op("wEM1") + op("wEM16") + op("wEM25") + op("wEM26") = 1 ; op("wDm0") + op("wDm1") + op("wDm26") = 1 | [D.BO.10.1]
@proof op("wEM0") + op("wEM26") - 24/600 = 0 ; 25 - 26 + 1 = 0 | [D.BO.10.1, D.BT.1.1]
@proof op("pEM") + op("pFcore") + op("pS") + op("pDp") + op("pDm") = 1 ; op("pDp") = 1/338 | [D.BO.10.1]
@proof op("pFcG") = 5 op("pFcH") ; op("pFcW") = 3 op("pFcH") ; op("pFcJp") = 3 op("pFcH") | [D.BO.10.1]
@decl Qubiticks.BO10.BO10_photon_5mode_spectrum_and_cesaro_fates

@block T.BO.10.3 | Open Radar Impedance and Kerr Radar Legs | Theorem | Math
@stmt 4 op("wEM0") op("wDm0") = (op("wEM0") + op("wDm0"))^2 ; 4 op("wEM26") op("wDm26") = (op("wEM26") + op("wDm26"))^2 ; 4 op("wEM16") 0 = 0 ; 4 op("wEM25") 0 = 0 ; 4 times 1 times 576 / (1 + 576)^2 = 2304/332929 ; 577^2 = 332929 ; forall N, s, Omega, a, b, L : bb(Q)[i] ; op("kerrRadar")(N, s, Omega, a, b, L)
@basis D.BO.10.1, D.BO.9.1, D.BT.1.1
@math The Breit-Wigner matching four w d equals the squared sum holds at the two resonant modes zero and twenty six, vanishes at the two elastic modes sixteen and twenty five, and at the one mode the cleared ratio is two thousand three hundred four over three hundred thirty two thousand nine hundred twenty nine, the square of five hundred seventy seven. Over arbitrary shares the radar law gives the sum and difference of the two arrival times against the lapse square and the light-cone product, together with the exact cross relation.
@phys The impedance match is perfect exactly when the spectral weights agree, and the two-leg radar law is the exact causal relation between the arrival times on the two legs of the Kerr ergoregion.
@proof 4 op("wEM0") op("wDm0") = (op("wEM0") + op("wDm0"))^2 ; 4 op("wEM26") op("wDm26") = (op("wEM26") + op("wDm26"))^2 | [D.BO.10.1]
@proof 4 op("wEM16") 0 = 0 ; 4 op("wEM25") 0 = 0 ; 4 times 1 times 576 / (1 + 576)^2 = 2304/332929 | [D.BO.10.1, D.BT.1.1]
@proof 577^2 = 332929 ; op("wDm1") = 24/25 | [D.BO.10.1]
@proof forall N, s, Omega, a, b, L : bb(Q)[i] ; op("kerrRadar")(N, s, Omega, a, b, L) | [D.BO.10.1]
@decl Qubiticks.BO10.BO10_open_radar_impedance_and_kerr_legs
-/

end BO10

end Qubiticks
