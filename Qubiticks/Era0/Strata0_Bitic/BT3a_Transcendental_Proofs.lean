import Qubiticks.Era0.Strata0_Bitic.BT3a_Transcendental_Spec
import Qubiticks.Era0.Strata0_Bitic.BT3a_RatLib
import Qubiticks.Era0.Strata0_Bitic.BT3a_Constants_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Series_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Product_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_ProdId_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Origin_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Lift_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Parity_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Circle_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_NormSq_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_CutProd_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Bounds_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_CutIsCut_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_LipReduce_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Hadd_Proofs
import Qubiticks.Era0.Strata0_Bitic.BT3a_Trig_Uncond_Proofs

/-!
Era 0 - Stratum 0 (Bitic) - T.BT.3a PROOFS: the tier umbrella.

This module re-exports the whole BT.3a proof chain: the constants tier (T.BT.3.1), the shared
rational-analysis toolkit, and the T.BT.3.2 trigonometry chain in dependency order —

  Trig_Proofs            the Taylor bricks and the rational origin;
  Trig_Series_Proofs     the interlacing, the tail bounds, the Archimedean count and IsReal;
  Trig_Product_Proofs    the binomial tower for the truncated product;
  Trig_ProdId_Proofs     the rational product identity and its quantitative residues;
  Trig_Origin_Proofs     T_BT_3_2_origin;
  Trig_Parity_Proofs     parity of both cuts and the sharp small-argument bound;
  Trig_Lift_Proofs       the lift of the rational cuts to cut arguments;
  Trig_Circle_Proofs     the cut-level transfer kit and the cosine upper bound;
  Trig_NormSq_Proofs     the one-sided sign law and the rational unit circle;
  Trig_CutProd_Proofs    cut brackets, near forms and the sine magnitude bound;
  Trig_Bounds_Proofs     the exact bounds on both cuts;
  Trig_CutIsCut_Proofs   the cut conditions for cosCut and sinCut;
  Trig_LipReduce_Proofs  the Lipschitz reduction and the refuted pairings.

Nothing here mentions a constant of its own: every theorem of the tier lives in one of these
modules, and this file only fixes the reading order.
-/
