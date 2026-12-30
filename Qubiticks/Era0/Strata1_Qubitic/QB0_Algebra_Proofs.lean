import Qubiticks.Era0.Strata1_Qubitic.QB0_Test_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Frames_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Brackets_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_FramesExt_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Arith_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_LinAlg_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Expand_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Linear_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Twist_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_W_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Span_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB0_Sector_Proofs

/-!
Era 0 • Strata 1 (Qubitic) — QB.0 — PROOFS (re-export).

The tier's proofs are split by dependency order: the Bool bridge, the frames, the
bracket table, the extended frames, the share arithmetic, and the linear-algebra
kit.  This module is the single entry point, so the root module imports the tier
in one line.

    part 0  QB0_Test_Proofs        the test-layer bridges and the decided checks
    part 1  QB0_Frames_Proofs     the thirty frames and the sector checks
    part 2  QB0_Brackets_Proofs   the eight bracket entries and the split
    part 3  QB0_FramesExt_Proofs  membership, completeness, F0, the swap
    part 4  QB0_Arith_Proofs      the window, the phase and the ceiling
    part 5  QB0_LinAlg_Proofs     the kit: conjugation, congruence, the identity
    part 6  QB0_Expand_Proofs     the elementary-unit decomposition and the extension lemma
    part 7  QB0_Linear_Proofs     the linear maps of the tier: sums, trace, product
    part 8  QB0_Twist_Proofs      the twist orbit, from sixteen decided rows
    part 9  QB0_W_Proofs          the boost obstruction: no trace-free involution
    part 10 QB0_Span_Proofs       the sixteen coordinates, the span and independence
    part 11 QB0_Sector_Proofs     the four sectors: their spans and their independence
-/