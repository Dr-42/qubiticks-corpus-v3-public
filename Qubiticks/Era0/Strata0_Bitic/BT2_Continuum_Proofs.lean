/-
Qubiticks v3 — Era 0 • Strata 0 (Bitic) — T.BT.2 — the tier's public face.

The proofs of this tier are split into four modules so that editing one group of
theorems recompiles only that group and its dependents:

  BT2_Stone_Proofs    rational toolkit over RatV3 + T.BT.2.1 (compactification)
  BT2_Cut_Proofs      cut-level order/additive structure + T.BT.2.2 (order)
  BT2_CutMul_Proofs   the product of cuts + the multiplication theorems
  BT2_Complex_Proofs  T.BT.2.3 (chirality)

This module re-exports all four, so importing BT2_Continuum_Proofs still exposes
every theorem and helper of the tier under exactly the same names.
-/
import Qubiticks.Era0.Strata0_Bitic.BT2_Stone_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_Cut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_CutMul_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT2_Complex_Proofs
