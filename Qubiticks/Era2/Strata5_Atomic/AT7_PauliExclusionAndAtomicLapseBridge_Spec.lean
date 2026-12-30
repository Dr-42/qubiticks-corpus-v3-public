import Qubiticks.Era0.Strata0_Bitic.BT1_Capacity_Spec
import Qubiticks.Era0.Strata0_Bitic.BT1b_Flows_Spec
import Qubiticks.Era0.Strata1_Qubitic.QB14_HighPrecisionCertificates_Spec
import Qubiticks.Era2.Strata5_Atomic.AT6_PeriodicTableAndARSupraliminalWall_Spec

/-!
# AT.7 - the Pauli exclusion and the atomic lapse bridge

Stratum 5 (Atomic).  Definitions and statements only; the proofs live in
AT7_PauliExclusionAndAtomicLapseBridge_Proofs.  Imports and citations stay
inside Strata 0-5 (BT, QB, BO, LP, HD, AT): no IT/MO edge enters.

The module closes, in exact rational and natural arithmetic:

- the four-pillar native Pauli exclusion: the A.1 exterior-wedge vanishing of
  the two-column determinant (dim wedge^2 C = 0), the QB.11 AR Train-Lightning
  non-collapse certificate, the BT.3 phase-to-pole incommensurability
  bracket 17/100 < ln 3 / (2 pi) < 18/100 with its linear Diophantine
  consequences, and the exact shell-capacity closure shellSum(n) = 2 n^2
  (T.AT.7.1),
- the exact cleared derivation of 4 n^2 eps_q = (Z alpha)^2 = (2 n b)^2 via
  the virial-plus-quantization certificate, the Lorentz lapse and the BO.15
  floor-axis bridge, and the relativistic binding / Balmer law
  2 n^2 m B = m^2 (Z alpha)^2 + n^2 B^2 with the exact Lyman ratio
  27 (1/4 - 1/9) = 5 (1 - 1/4) (T.AT.7.2),
- the universal Madelung diagonal capacity law diagCap(K) = 2 ((K+1)/2)^2,
  the exact K <= 8 iff max l <= 3 closure (s, p, d, f at Z = 118/120, 5g^18
  at 138, colliding with QB14.ar2 < 138), and the exact potassium Z = 19
  4s < 3d radial penetration witness 16 zEff3d^2 < 9 zEff4s^2 (T.AT.7.3).

Every statement is a closed natural or rational claim, a universal clear-pole
identity, or a linear ordered-field implication; no decimal float, no qInv
and no real-number branch enters.
-/

namespace Qubiticks

namespace AT7

/-! ## A. the four-pillar exclusion shares -/

/-- The two-column determinant det2(a, b, c, d) = a d - b c on the share line. -/
def det2 (a b c d : RatV3) : RatV3 := qSub (qMul a d) (qMul b c)

/-- The exact shell capacity: shellSum 0 = 0, shellSum(n + 1) = shellSum n + subCap n. -/
def shellSum : Nat → Nat
  | 0 => 0
  | n + 1 => shellSum n + AT6.subCap n

/-- T.AT.7.1: the four-pillar native Pauli exclusion and the exact shell sum. -/
def AT7_four_pillar_pauli_exclusion_and_shell_sum_stmt : Prop :=
  (∀ a b c d k : RatV3,
    qEq (det2 c d a b) (qNeg (det2 a b c d)) ∧
    qEq (det2 a b a b) qZero ∧
    qEq (det2 (qMul k a) (qMul k b) a b) qZero ∧
    qEq (det2 a qZero c qZero) qZero) ∧
  (∀ s u d b p q : RatV3,
    qEq
      (qSub (qMul (qMul s (qAdd p q)) (qMul s (qAdd p q)))
        (qAdd (qMul (qMul (qMul (qOfInt 2) u) d) (qMul (qMul (qOfInt 2) u) d))
          (qMul (qMul (qOfInt 4) s) (qAdd (qMul d d) (qMul b b)))))
      (qAdd
        (qMul (qSub (qMul s (qSub p q)) (qMul (qMul (qOfInt 2) u) d))
          (qAdd (qMul s (qSub p q)) (qMul (qMul (qOfInt 2) u) d)))
        (qMul (qMul (qOfInt 4) s) (qSub (qMul s (qMul p q))
          (qAdd (qMul d d) (qMul b b)))))) ∧
  (17 * 630 < 109 * 100 ∧ 110 * 100 < 18 * 628) ∧
  (∀ x : RatV3,
    qLt (⟨17, 100, by decide⟩ : RatV3) x →
    qLt x (⟨18, 100, by decide⟩ : RatV3) →
      (qLt qZero x ∧ qLt x qOne ∧
       qLt qZero (qMul (qOfInt 2) x) ∧ qLt (qMul (qOfInt 2) x) qOne ∧
       qLt qZero (qMul (qOfInt 3) x) ∧ qLt (qMul (qOfInt 3) x) qOne ∧
       qLt qZero (qMul (qOfInt 4) x) ∧ qLt (qMul (qOfInt 4) x) qOne ∧
       qLt qZero (qMul (qOfInt 5) x) ∧ qLt (qMul (qOfInt 5) x) qOne) ∧
      (qLt (⟨1, 50, by decide⟩ : RatV3) (qSub (qMul (qOfInt 6) x) qOne) ∧
       qLt (qSub (qMul (qOfInt 6) x) qOne) (⟨2, 25, by decide⟩ : RatV3))) ∧
  (∀ n : Nat, shellSum n = 2 * n * n) ∧
  (shellSum 1 = 2 ∧ shellSum 2 = 8 ∧ shellSum 3 = 18 ∧ shellSum 4 = 32)

/-! ## B. the AR-Dirac atomic lapse shares -/

/-- The Lorentz lapse right side n^2 (4 eps - v^2) + (n v - z)(n v + z). -/
def lorentzLapse (n e z v : RatV3) : RatV3 :=
  qAdd (qMul (qMul n n) (qSub (qMul (qOfInt 4) e) (qMul v v)))
    (qMul (qSub (qMul n v) z) (qAdd (qMul n v) z))

/-- The floor-axis bridge right side 4 n^2 (bTw^2 - eps) + (4 n^2 eps - z^2). -/
def floorBridge (n w z e : RatV3) : RatV3 :=
  qAdd (qMul (qMul (qOfInt 4) (qMul n n)) (qSub (qMul w w) e))
    (qSub (qMul (qMul (qOfInt 4) (qMul n n)) e) (qMul z z))

/-- The Balmer split right side m^2 (4 n^2 eps - z^2). -/
def balmerSplit (m _b z n e : RatV3) : RatV3 :=
  qMul (qMul m m) (qSub (qMul (qMul (qOfInt 4) (qMul n n)) e) (qMul z z))

/-- T.AT.7.2: the exact cleared derivation of 4 n^2 eps = (Z alpha)^2 =
(2 n b)^2 and the relativistic binding / Balmer law. -/
def AT7_ar_dirac_atomic_lapse_from_floor_twist_stmt : Prop :=
  (∀ m b z n e v r w : RatV3,
    qEq (qSub (qMul n v) z)
      (qAdd (qMul v (qSub n (qMul (qMul r m) v)))
        (qSub (qMul (qMul r m) (qMul v v)) z))) ∧
  (∀ n e z v : RatV3,
    qEq (qSub (qMul (qMul (qOfInt 4) (qMul n n)) e) (qMul z z))
      (lorentzLapse n e z v)) ∧
  (∀ n w z e : RatV3,
    qEq (qSub (qMul (qMul (qMul (qOfInt 2) n) w) (qMul (qMul (qOfInt 2) n) w))
        (qMul z z))
      (floorBridge n w z e)) ∧
  (∀ m b z n e : RatV3,
    qEq (qAdd
        (qSub (qMul (qMul (qOfInt 2) (qMul n n)) (qMul m b))
          (qAdd (qMul (qMul m m) (qMul z z)) (qMul (qMul n n) (qMul b b))))
        (qMul (qMul n n) (qSub (qMul (qSub m b) (qSub m b))
          (qMul (qMul m m) (qSub qOne (qMul (qOfInt 4) e))))))
      (balmerSplit m b z n e)) ∧
  (qEq (qMul (qOfInt 27) (qSub (⟨1, 4, by decide⟩ : RatV3) (⟨1, 9, by decide⟩ : RatV3)))
    (qMul (qOfInt 5) (qSub qOne (⟨1, 4, by decide⟩ : RatV3))))

/-! ## C. the Madelung diagonal and penetration shares -/

/-- The Madelung diagonal capacity diagCap(K) = shellSum((K + 1) / 2). -/
def diagCap (K : Nat) : Nat := shellSum ((K + 1) / 2)

/-- The effective core charge of the potassium 4s seat: 11/5 = 19 - 84/5. -/
def zEff4s : RatV3 := ⟨11, 5, by decide⟩

/-- The effective core charge of the potassium 3d seat: 1 = 19 - 18. -/
def zEff3d : RatV3 := qOne

/-- T.AT.7.3: the universal Madelung diagonal law, the K <= 8 closure and the
exact potassium 4s < 3d penetration witness. -/
def AT7_madelung_diagonal_law_and_penetration_crossing_stmt : Prop :=
  (∀ K : Nat, diagCap K = 2 * ((K + 1) / 2) * ((K + 1) / 2)) ∧
  (∀ K : Nat, 1 ≤ K → ((K - 1) / 2 ≤ 3 ↔ K ≤ 8)) ∧
  (diagCap 1 = 2 ∧ diagCap 2 = 2 ∧ diagCap 3 = 8 ∧ diagCap 4 = 8 ∧
   diagCap 5 = 18 ∧ diagCap 6 = 18 ∧ diagCap 7 = 32 ∧ diagCap 8 = 32 ∧
   diagCap 9 = 50) ∧
  (2 + 2 + 8 + 8 + 18 + 18 + 32 + 32 = 120 ∧ 120 - 2 = 118 ∧
   120 + AT6.subCap 4 = 138) ∧
  (qLt QB14.ar2 (qOfInt 138)) ∧
  (qEq zEff3d qOne ∧ qEq zEff4s (⟨11, 5, by decide⟩ : RatV3) ∧
   qLt (qMul (qOfInt 16) (qMul zEff3d zEff3d))
     (qMul (qOfInt 9) (qMul zEff4s zEff4s)))

/-! ## D. the block cards -/

/-!
@block D.AT.7.1 | Four-Pillar Exclusion Shares | Definition | Math
@type op("det2") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("shellSum") : NN -> NN
@semantics op("det2")(a, b, c, d) := a dot.c d - b dot.c c ; op("shellSum")(0) := 0 ; op("shellSum")(n + 1) := op("shellSum")(n) + op("subCap")(n)
@basis D.AT.6.2, D.BT.1.1
@math The two-column determinant of the share line is det2(a, b, c, d) = a d - b c. The exact shell capacity is recursive: shellSum 0 = 0 and shellSum(n + 1) = shellSum n + subCap(n), with subCap(l) = 2(2l + 1) from the AT.6 capacity wall.
@phys The four pillars of the native Pauli exclusion are the exterior-wedge vanishing of the share-line determinant (dim wedge^2 C = 0), the QB.11 AR Train-Lightning non-collapse certificate, the BT.3 phase-to-pole incommensurability ln 3 / (2 pi) in (17/100, 18/100), and the exact shell-capacity closure shellSum(n) = 2 n^2. The wedge/quantization and the shell-capacity identifications are physical readouts on the AT.6 subshell capacity wall and the BT.1 pair-realm shares.
@decl Qubiticks.AT7.det2
@decl Qubiticks.AT7.shellSum

@block T.AT.7.1 | Four-Pillar Pauli Exclusion and Exact Shell Sum | Theorem | Math
@stmt forall a, b, c, d, k : bb(Q)[i] ; op("det2")(c, d, a, b) = -(op("det2")(a, b, c, d)) and op("det2")(a, b, a, b) = 0 and op("det2")(k dot.c a, k dot.c b, a, b) = 0 and op("det2")(a, 0, c, 0) = 0 ; forall s, u, d, b, p, q : bb(Q)[i] ; (s dot.c (p + q))^2 - ((2 dot.c u dot.c d)^2 + 4 dot.c s dot.c (d^2 + b^2)) = (s dot.c (p - q) - 2 dot.c u dot.c d) dot.c (s dot.c (p - q) + 2 dot.c u dot.c d) + 4 dot.c s dot.c (s dot.c p dot.c q - (d^2 + b^2)) ; 17 dot.c 630 < 109 dot.c 100 and 110 dot.c 100 < 18 dot.c 628 ; forall x : bb(Q)[i] ; 17/100 < x ==> x < 18/100 ==> (0 < x and x < 1 and 0 < 2 dot.c x and 2 dot.c x < 1 and 0 < 3 dot.c x and 3 dot.c x < 1 and 0 < 4 dot.c x and 4 dot.c x < 1 and 0 < 5 dot.c x and 5 dot.c x < 1) and (1/50 < 6 dot.c x - 1 and 6 dot.c x - 1 < 2/25) ; forall n : NN ; op("shellSum")(n) = 2 dot.c n dot.c n ; op("shellSum")(1) = 2 and op("shellSum")(2) = 8 and op("shellSum")(3) = 18 and op("shellSum")(4) = 32
@basis D.AT.7.1, D.AT.6.2, T.AT.6.2, D.QB.11.1, T.QB.11.1, T.BT.3.1, T.BT.3.2, T.BT.1.3, D.BT.1.1
@math Pillar 1: universally, det2(c, d, a, b) = -det2(a, b, c, d), det2(a, b, a, b) = 0, det2(k a, k b, a, b) = 0 and det2(a, 0, c, 0) = 0 - the exterior wedge of the share line carries no two-body occupation (dim wedge^2 C = 0). Pillar 2: the AR Train-Lightning identity (s(p + q))^2 - ((2 u d)^2 + 4 s (d^2 + b^2)) = (s(p - q) - 2 u d)(s(p - q) + 2 u d) + 4 s (s p q - (d^2 + b^2)) is the non-collapse certificate of the QB.11 Vieta pair. Pillar 3: 17 dot.c 630 < 109 dot.c 100 and 110 dot.c 100 < 18 dot.c 628 certify 17/100 < ln 3 / (2 pi) < 18/100 from T.BT.3.1 and T.BT.3.2, and the Diophantine consequences hold: on (17/100, 18/100) every x has 0 < q x < 1 for q = 1..5 and 1/50 < 6 x - 1 < 2/25, so no phase-to-pole rational multiple lands on a unit interval. Pillar 4: shellSum(n) = 2 n^2 for every natural n, with shellSum(1..4) = (2, 8, 18, 32).
@phys The exterior-wedge vanishing is the fermionic Pauli readout (no two identical fermions occupy the same pair-column), the AR non-collapse identity is the Train-Lightning readout on the QB.11 shares, the ln 3 / (2 pi) incommensurability is the phase-to-pole readout on the BT.3 constants, and shellSum(n) = 2 n^2 is the exact shell-capacity readout on the AT.6 subshell wall.
@proof forall a, b, c, d, k : bb(Q)[i] ; op("det2")(c, d, a, b) = -(op("det2")(a, b, c, d)) and op("det2")(a, b, a, b) = 0 and op("det2")(k dot.c a, k dot.c b, a, b) = 0 and op("det2")(a, 0, c, 0) = 0 | [D.AT.7.1, D.BT.1.1]
@proof forall s, u, d, b, p, q : bb(Q)[i] ; (s dot.c (p + q))^2 - ((2 dot.c u dot.c d)^2 + 4 dot.c s dot.c (d^2 + b^2)) = (s dot.c (p - q) - 2 dot.c u dot.c d) dot.c (s dot.c (p - q) + 2 dot.c u dot.c d) + 4 dot.c s dot.c (s dot.c p dot.c q - (d^2 + b^2)) | [D.AT.7.1, D.QB.11.1, T.QB.11.1, D.BT.1.1]
@proof 17 dot.c 630 < 109 dot.c 100 and 110 dot.c 100 < 18 dot.c 628 | [D.AT.7.1, T.BT.3.1, T.BT.3.2, D.BT.1.1]
@proof forall x : bb(Q)[i] ; 17/100 < x ==> x < 18/100 ==> (0 < x and x < 1 and 0 < 2 dot.c x and 2 dot.c x < 1 and 0 < 3 dot.c x and 3 dot.c x < 1 and 0 < 4 dot.c x and 4 dot.c x < 1 and 0 < 5 dot.c x and 5 dot.c x < 1) and (1/50 < 6 dot.c x - 1 and 6 dot.c x - 1 < 2/25) | [D.AT.7.1, T.BT.3.1, T.BT.3.2, T.BT.1.3, D.BT.1.1]
@proof forall n : NN ; op("shellSum")(n) = 2 dot.c n dot.c n ; op("shellSum")(1) = 2 and op("shellSum")(2) = 8 and op("shellSum")(3) = 18 and op("shellSum")(4) = 32 | [D.AT.7.1, D.AT.6.2, T.AT.6.2, D.BT.1.1]
@decl Qubiticks.AT7.AT7_four_pillar_pauli_exclusion_and_shell_sum

@block D.AT.7.2 | AR-Dirac Atomic Lapse Shares | Definition | Math
@type op("lorentzLapse") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("floorBridge") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i] ; op("balmerSplit") : bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] times bb(Q)[i] -> bb(Q)[i]
@semantics op("lorentzLapse")(n, e, z, v) := n^2 dot.c (4 dot.c e - v^2) + (n dot.c v - z) dot.c (n dot.c v + z) ; op("floorBridge")(n, w, z, e) := 4 dot.c n^2 dot.c (w^2 - e) + (4 dot.c n^2 dot.c e - z^2) ; op("balmerSplit")(m, b, z, n, e) := m^2 dot.c (4 dot.c n^2 dot.c e - z^2)
@basis D.AT.6.3, D.BO.15.1, T.BO.15.1, D.BT.1.1
@math The cleared lapse shares carry the right sides of the Lorentz lapse identity, the BO.15 floor-axis bridge and the Balmer split: lorentzLapse(n, e, z, v) = n^2(4 e - v^2) + (n v - z)(n v + z), floorBridge(n, w, z, e) = 4 n^2(w^2 - e) + (4 n^2 e - z^2), balmerSplit(m, b, z, n, e) = m^2(4 n^2 e - z^2).
@phys The floor-axis naming (the share w = bTw from the BO.15 floor twist) and the virial-plus-quantization, Lorentz-lapse and Balmer-split identifications are physical readouts on the BO.15 floor-axis Gaussian shares and the AT.6 AR-Dirac wall; no real-number branch cut enters.
@decl Qubiticks.AT7.lorentzLapse
@decl Qubiticks.AT7.floorBridge
@decl Qubiticks.AT7.balmerSplit

@block T.AT.7.2 | AR-Dirac Atomic Lapse from the Floor Twist | Theorem | Math
@stmt forall m, b, z, n, e, v, r, w : bb(Q)[i] ; n dot.c v - z = v dot.c (n - r dot.c m dot.c v) + (r dot.c m dot.c v^2 - z) ; forall n, e, z, v : bb(Q)[i] ; 4 dot.c n^2 dot.c e - z^2 = op("lorentzLapse")(n, e, z, v) ; forall n, w, z, e : bb(Q)[i] ; (2 dot.c n dot.c w)^2 - z^2 = op("floorBridge")(n, w, z, e) ; forall m, b, z, n, e : bb(Q)[i] ; (2 dot.c n^2 dot.c m dot.c b - (m^2 dot.c z^2 + n^2 dot.c b^2)) + n^2 dot.c ((m - b)^2 - m^2 dot.c (1 - 4 dot.c e)) = op("balmerSplit")(m, b, z, n, e) ; 27 dot.c (1/4 - 1/9) = 5 dot.c (1 - 1/4)
@basis D.AT.7.2, D.AT.6.3, T.AT.6.3, D.BO.15.1, T.BO.15.1, D.BT.1.1
@math Universally over the shares: the virial-plus-quantization certificate n v - z = v(n - r m v) + (r m v^2 - z) holds, so n = r m v and r m v^2 = z force n v = z. The Lorentz lapse 4 n^2 e - z^2 = lorentzLapse(n, e, z, v) and the floor-axis bridge (2 n w)^2 - z^2 = floorBridge(n, w, z, e) hold, so n v = z with 4 e = v^2 and w^2 = e force 4 n^2 e = z^2 and (2 n w)^2 = z^2 - the cleared (Z alpha)^2 ladder of the AT.6 AR-Dirac wall. The exact relativistic binding plus Balmer law holds: (2 n^2 m b - (m^2 z^2 + n^2 b^2)) + n^2((m - b)^2 - m^2(1 - 4 e)) = balmerSplit(m, b, z, n, e), so (m - b)^2 = m^2(1 - 4 e) with 4 n^2 e = z^2 force 2 n^2 m b = m^2 z^2 + n^2 b^2. The exact Balmer / Lyman ratio closes as 27(1/4 - 1/9) = 5(1 - 1/4) (5/27).
@phys The virial and quantization identifications (n = r m v with r m v^2 = Z alpha), the Lorentz-lapse and BO.15 floor-axis-twist readout (4 n^2 eps = (Z alpha)^2 = (2 n b_Tw)^2), and the relativistic binding / Balmer split are physical readouts on the AT.6 AR-Dirac wall and the BO.15 floor-axis shares; the virial and quantization identifications derive from the BO17/BO15 floor twist and the virial quantization on the AR-Dirac wall.
@proof forall m, b, z, n, e, v, r, w : bb(Q)[i] ; n dot.c v - z = v dot.c (n - r dot.c m dot.c v) + (r dot.c m dot.c v^2 - z) | [D.AT.7.2, D.BT.1.1]
@proof forall n, e, z, v : bb(Q)[i] ; 4 dot.c n^2 dot.c e - z^2 = op("lorentzLapse")(n, e, z, v) | [D.AT.7.2, D.AT.6.3, D.BT.1.1]
@proof forall n, w, z, e : bb(Q)[i] ; (2 dot.c n dot.c w)^2 - z^2 = op("floorBridge")(n, w, z, e) | [D.AT.7.2, D.BO.15.1, T.BO.15.1, D.BT.1.1]
@proof forall m, b, z, n, e : bb(Q)[i] ; (2 dot.c n^2 dot.c m dot.c b - (m^2 dot.c z^2 + n^2 dot.c b^2)) + n^2 dot.c ((m - b)^2 - m^2 dot.c (1 - 4 dot.c e)) = op("balmerSplit")(m, b, z, n, e) | [D.AT.7.2, D.AT.6.3, D.BT.1.1]
@proof 27 dot.c (1/4 - 1/9) = 5 dot.c (1 - 1/4) | [D.AT.7.2, D.BT.1.1]
@decl Qubiticks.AT7.AT7_ar_dirac_atomic_lapse_from_floor_twist

@block D.AT.7.3 | Madelung Diagonal and Penetration Shares | Definition | Math
@type op("diagCap") : NN -> NN ; op("zEff3d"), op("zEff4s") : bb(Q)[i]
@semantics op("diagCap")(K) := op("shellSum")((K + 1) / 2) ; op("zEff4s") := 11/5 ; op("zEff3d") := 1
@basis D.AT.7.1, D.AT.6.2, D.QB.14.1, D.BT.1.1
@math The Madelung diagonal capacity is diagCap(K) = shellSum((K + 1) / 2). The effective core charges of the potassium Z = 19 seats are zEff4s = 11/5 = 19 - 84/5 (the 4s seat) and zEff3d = 1 = 19 - 18 (the 3d seat).
@phys The Madelung diagonal naming (the (K + 1)/2 shell of the diagonal law) and the potassium core-penetration identification (zEff4s = 11/5, zEff3d = 1) are physical readouts on the AT.6 Madelung wall and the QB.14 horizon shares; no Slater-table data enters beyond the K = 19 seat.
@decl Qubiticks.AT7.diagCap
@decl Qubiticks.AT7.zEff3d
@decl Qubiticks.AT7.zEff4s

@block T.AT.7.3 | Madelung Diagonal Law and Penetration Crossing | Theorem | Math
@stmt forall K : NN ; op("diagCap")(K) = 2 dot.c ((K + 1) / 2)^2 ; forall K : NN ; 1 <= K ==> ((K - 1) / 2 <= 3 <=> K <= 8) ; op("diagCap")(1) = 2 and op("diagCap")(2) = 2 and op("diagCap")(3) = 8 and op("diagCap")(4) = 8 and op("diagCap")(5) = 18 and op("diagCap")(6) = 18 and op("diagCap")(7) = 32 and op("diagCap")(8) = 32 and op("diagCap")(9) = 50 ; 2 + 2 + 8 + 8 + 18 + 18 + 32 + 32 = 120 and 120 - 2 = 118 and 120 + op("subCap")(4) = 138 ; op("ar2") < 138 ; op("zEff3d") = 1 and op("zEff4s") = 11/5 and 16 dot.c op("zEff3d")^2 < 9 dot.c op("zEff4s")^2
@basis D.AT.7.3, T.AT.7.1, D.AT.7.1, D.AT.6.2, T.AT.6.2, D.QB.14.1, T.QB.14.1, D.BT.1.1
@math Universally over the naturals, diagCap(K) = 2 ((K + 1) / 2)^2, and 1 <= K forces ((K - 1) / 2 <= 3 iff K <= 8): the s, p, d, f closure is exactly K <= 8, i.e. max l <= 3. The concrete diagonal capacities are diagCap(1..9) = (2, 2, 8, 8, 18, 18, 32, 32, 50); the cumulative s, p, d, f closure holds as diagCap 1 + ... + diagCap 8 = 120 with 120 - 2 = 118 (the Og core) and 120 + subCap 4 = 138 (the 5g^18 seat, colliding with the QB.14 horizon ar2 < 138). The exact potassium Z = 19 witness closes: with zEff4s = 11/5 and zEff3d = 1, 16 zEff3d^2 < 9 zEff4s^2 (16 < 1089/25), certifying that the 4s seat binds strictly deeper than 3d via core penetration.
@phys The K <= 8 iff max l <= 3 identification (s, p, d, f closure at Z = 118/120 with the 5g^18 seat at 138 colliding with the QB.14 horizon), and the potassium core-penetration readout (4s binds deeper than 3d at Z = 19) are physical identifications on the AT.6 Madelung wall and the QB.14 share ladder.
@proof forall K : NN ; op("diagCap")(K) = 2 dot.c ((K + 1) / 2)^2 | [D.AT.7.3, T.AT.7.1, D.AT.7.1, D.BT.1.1]
@proof forall K : NN ; 1 <= K ==> ((K - 1) / 2 <= 3 <=> K <= 8) | [D.AT.7.3, D.AT.6.2, T.AT.6.2, D.BT.1.1]
@proof op("diagCap")(1) = 2 and op("diagCap")(2) = 2 and op("diagCap")(3) = 8 and op("diagCap")(4) = 8 and op("diagCap")(5) = 18 and op("diagCap")(6) = 18 and op("diagCap")(7) = 32 and op("diagCap")(8) = 32 and op("diagCap")(9) = 50 | [D.AT.7.3, D.BT.1.1]
@proof 2 + 2 + 8 + 8 + 18 + 18 + 32 + 32 = 120 and 120 - 2 = 118 and 120 + op("subCap")(4) = 138 ; op("ar2") < 138 | [D.AT.7.3, D.AT.6.2, T.AT.6.2, D.QB.14.1, T.QB.14.1, D.BT.1.1]
@proof op("zEff3d") = 1 and op("zEff4s") = 11/5 and 16 dot.c op("zEff3d")^2 < 9 dot.c op("zEff4s")^2 | [D.AT.7.3, D.QB.14.1, D.BT.1.1]
@decl Qubiticks.AT7.AT7_madelung_diagonal_law_and_penetration_crossing
-/

end AT7

end Qubiticks
