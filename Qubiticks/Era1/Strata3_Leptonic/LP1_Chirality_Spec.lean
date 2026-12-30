import Qubiticks.Era1.Strata3_Leptonic.LP0_Radar_Spec

/-!
Era 1 • Strata 3 (Leptonic) — LP.1 — SPEC DRAFT (definitions and statements only).

The external doublet Pauli triplet and the exact chiral projectors, the
spin-half external carrier with its field and interaction strength, the
nilpotent left-handed vertex with the causal Dyck words and Catalan counts, and
the four-leg electroweak lepton register with reversal invariance.  Every object
is constructive over exact rational and Gaussian shares; no square root and no
measured value enters.

The four definition cards D.LP.1.1 through D.LP.1.4 and the four theorem cards
T.LP.1.1 through T.LP.1.4 carry the block lines, the card fields and the
declaration lists.  Eight theorems, eight proofs.

@block D.LP.1.1 | External Doublet Pauli Triplet and Exact Chiral Projectors | Definition | Math
@type op("hatOmega"), op("hatChi"), op("hatKappa"), op("projL"), op("projR"), op("matSChi") : op("Mat2") ; op("vecL"), op("vecR") : op("Fin")(2) -> bb(Q)[i] ; op("matUChi") : op("Mat4")
@semantics op("hatOmega") := op("sigma1") ; op("hatChi") := (-1) op("sigma2") ; op("hatKappa") := op("sigma3") ; op("projL") := (1/2)(I + op("hatChi")) ; op("projR") := (1/2)(I - op("hatChi")) ; op("vecL") := (1, -i) ; op("vecR") := (1, i) ; op("matSChi") := ((1, 1), (-i, i)) ; op("matUChi") := op("kron")(I, op("matSChi"))
@basis D.BT.3.3, D.BT.1.1
@math The omega direction is the first Pauli matrix, the chi direction is minus the second Pauli matrix and the kappa direction is the third Pauli matrix. The two chiral projectors are half of the identity plus or minus the chi direction, the chiral basis vectors are one and minus i or one and i, the chirality transform is the matrix with one row of ones and one imaginary row, and the four-dimensional transform is its Kronecker product with the identity.
@phys The external doublet carries the three Pauli directions, whose chirality direction is imaginary; its exact chiral projectors split the doublet without a square root. The unnormalized chiral vectors and the unnormalized chirality transform are exact rational Gaussian data.
@decl Qubiticks.LP1.hatOmega
@decl Qubiticks.LP1.hatChi
@decl Qubiticks.LP1.hatKappa
@decl Qubiticks.LP1.projL
@decl Qubiticks.LP1.projR
@decl Qubiticks.LP1.vecL
@decl Qubiticks.LP1.vecR
@decl Qubiticks.LP1.matSChi
@decl Qubiticks.LP1.matUChi

@block D.LP.1.2 | Spin-Half External Carrier, External Field and Interaction Strength | Definition | Math
@type op("projLExt"), op("projRExt"), op("omegaExt"), op("kappaExt") : op("Mat4") ; op("spinExt") : op("Fin")(3) -> op("Mat4") ; op("vacField2") : (op("Fin")(4) -> bb(Q)) -> op("Mat2") ; op("extField") : (op("Fin")(4) -> bb(Q)) -> bb(Q) -> op("Mat4") ; op("extFieldLR") : (op("Fin")(4) -> bb(Q)) -> bb(Q) -> op("Mat4") ; op("extInteractionStrength") : (op("Fin")(4) -> bb(Q)) -> bb(Q) -> bb(Q)[i]
@semantics op("projLExt") := op("kron")(I, op("projL")) ; op("projRExt") := op("kron")(I, op("projR")) ; op("spinExt")(i) := op("kron")((1/2) op("sigma")(i + 1), I) ; op("vacField2")(c) := (1/2) sum_(mu = 0)^3 c(mu) op("sigma")(mu) ; op("extField")(c, q) := (op("kron")(op("vacField2")(c), I) + q op("kron")(I, op("hatKappa"))) ; op("extFieldLR")(c, q) := op("projLExt") op("extField")(c, q) op("projRExt") ; op("extInteractionStrength")(c, q) := op("tr4")(op("extField")(c, q)^2) - op("tr4")(op("extField")(c, 0)^2)
@basis D.LP.1.1, D.BT.3.3, D.BO.2.1
@math The extended chiral projectors are Kronecker products of the identity with the doublet projectors, the spin-half generators are half the Pauli matrices with identity, the vacuum field sums four rational direction coefficients with the identity, the external field adds the charge times the extended kappa direction, the left-right part is its block by the two extended projectors, and the interaction strength is the difference of the traces of the squared field at charge q and at charge zero.
@phys The external carrier is two copies of the spin and doublet algebra; the field has a vacuum vector part and a charge-carrying kappa part. The left-right block isolates the chiral mismatch, and the trace difference measures the pure charge interaction strength.
@decl Qubiticks.LP1.projLExt
@decl Qubiticks.LP1.projRExt
@decl Qubiticks.LP1.spinExt
@decl Qubiticks.LP1.vacField2
@decl Qubiticks.LP1.extField
@decl Qubiticks.LP1.extFieldLR
@decl Qubiticks.LP1.extInteractionStrength

@block D.LP.1.3 | Nilpotent Left-Handed Vertex, Causal Dyck Words and Catalan Counts | Definition | Math
@type op("ladderPlus"), op("ladderMinus") : op("Mat2") ; op("weakVertex"), op("weakVertexR"), op("omegaExt"), op("kappaExt") : op("Mat4") ; op("JStep") := { op("Jp"), op("Jm") } ; op("isAdmFrom") : NN -> op("List")(op("JStep")) -> bb(B) ; op("isAdmissibleWord") : op("List")(op("JStep")) -> bb(B) ; op("isDyckFrom") : NN -> op("List")(op("JStep")) -> bb(B) ; op("isDyckWord") : op("List")(op("JStep")) -> bb(B) ; op("altWord"), op("revAltWord") : NN -> op("List")(op("JStep")) ; op("wordRev"), op("wordFlip"), op("thetaLWord") : op("List")(op("JStep")) -> op("List")(op("JStep")) ; op("catalan"), op("countDyck") : NN -> NN ; op("allJWords") : NN -> op("List")(op("List")(op("JStep")))
@semantics op("ladderPlus")(i, j) := [i = 0 and j = 1] 1 ; op("ladderMinus")(i, j) := [i = 1 and j = 0] 1 ; op("weakVertex") := op("kron")(op("ladderPlus"), op("projL")) ; op("weakVertexR") := op("kron")(op("ladderPlus"), op("projR")) ; op("omegaExt") := op("kron")(I, op("hatOmega")) ; op("kappaExt") := op("kron")(I, op("hatKappa")) ; op("isAdmFrom")(h, []) := 1 ; op("isAdmFrom")(0, op("cons")(op("Jp"), r)) := op("isAdmFrom")(1, r) ; op("isAdmFrom")(1, op("cons")(op("Jm"), r)) := op("isAdmFrom")(0, r) ; op("isAdmFrom")(h, op("cons")(s, r)) := 0 ; op("isAdmissibleWord")(w) := op("isAdmFrom")(0, w) ; op("isDyckFrom")(0, []) := 1 ; op("isDyckFrom")(h + 1, []) := 0 ; op("isDyckFrom")(h, op("cons")(op("Jp"), r)) := op("isDyckFrom")(h + 1, r) ; op("isDyckFrom")(0, op("cons")(op("Jm"), r)) := 0 ; op("isDyckFrom")(h + 1, op("cons")(op("Jm"), r)) := op("isDyckFrom")(h, r) ; op("isDyckWord")(w) := op("isDyckFrom")(0, w) ; op("altWord")(m) := (op("Jp"), op("Jm"))^m ; op("revAltWord")(m) := (op("Jm"), op("Jp"))^m ; op("wordRev")(w) := op("reverse")(w) ; op("wordFlip")(w) := op("map")(w) ; op("thetaLWord")(w) := op("wordFlip")(op("wordRev")(w)) ; op("catalan")(n) := op("choose")(2 n, n)/(n + 1) ; op("allJWords")(k) := op("allWords")(2^k, op("JStep")) ; op("countDyck")(m) := op("card")(op("filter")(op("isDyckWord"), op("allJWords")(2 m)))
@basis D.LP.1.1, D.LP.1.2, D.BT.1.1
@math The raising and lowering ladder matrices are the two elementary off-diagonal units, the weak vertex is the tensor of the raising ladder with the left projector, and the extended omega and kappa directions are their tensor products with identity. A jump word is admissible when its height stays in zero and one and Dyck when its height never goes negative and returns to zero; the alternating word has m raising-lowering pairs, its reversal is the reversed alternating word, theta-L is reversal followed by flip, and Catalan counts exactly the Dyck words of length two n.
@phys The left-handed weak vertex is nilpotent; the causal Dyck word language allows only alternating pairs at heights zero and one, while full Dyck language and Catalan counts count the balanced words. Reversal turns an admissible word into an inadmissible one, and theta-L restores it.
@decl Qubiticks.LP1.ladderPlus
@decl Qubiticks.LP1.ladderMinus
@decl Qubiticks.LP1.weakVertex
@decl Qubiticks.LP1.weakVertexR
@decl Qubiticks.LP1.omegaExt
@decl Qubiticks.LP1.kappaExt
@decl Qubiticks.LP1.JStep
@decl Qubiticks.LP1.isAdmFrom
@decl Qubiticks.LP1.isAdmissibleWord
@decl Qubiticks.LP1.isDyckFrom
@decl Qubiticks.LP1.isDyckWord
@decl Qubiticks.LP1.altWord
@decl Qubiticks.LP1.revAltWord
@decl Qubiticks.LP1.wordRev
@decl Qubiticks.LP1.wordFlip
@decl Qubiticks.LP1.thetaLWord
@decl Qubiticks.LP1.catalan
@decl Qubiticks.LP1.allJWords
@decl Qubiticks.LP1.countDyck

@block D.LP.1.4 | Four-Leg Electroweak Lepton Register and Reversal Invariance | Definition | Math
@type op("LeptonLeg") := { op("nuL"), op("lL"), op("nuBarR"), op("lBarR") } ; op("allLeptonLegs") : op("List")(op("LeptonLeg")) ; op("projNu2"), op("projLep2") : op("Mat2") ; op("legIsLeft") : op("LeptonLeg") -> bb(B) ; op("legT3"), op("legY"), op("legQ") : op("LeptonLeg") -> bb(Q) ; op("revLeg") : op("LeptonLeg") -> op("LeptonLeg") ; op("ObsTriple") := { op("qEM"), op("spin"), op("mHid") } ; op("revObs") : op("ObsTriple") -> op("ObsTriple")
@semantics op("LeptonLeg") := { op("nuL"), op("lL"), op("nuBarR"), op("lBarR") } ; op("allLeptonLegs") := [op("nuL"), op("lL"), op("nuBarR"), op("lBarR")] ; op("projNu2") := (1/2)(I - op("sigma3")) ; op("projLep2") := (1/2)(I + op("sigma3")) ; op("legIsLeft")(op("nuL")) := 1 ; op("legIsLeft")(op("lL")) := 1 ; op("legIsLeft")(op("nuBarR")) := 0 ; op("legIsLeft")(op("lBarR")) := 0 ; op("legT3")(op("nuL")) := -(1/2) ; op("legT3")(op("lL")) := 1/2 ; op("legT3")(op("nuBarR")) := 1/2 ; op("legT3")(op("lBarR")) := -(1/2) ; op("legY")(op("nuL")) := 1/2 ; op("legY")(op("lL")) := 1/2 ; op("legY")(op("nuBarR")) := -(1/2) ; op("legY")(op("lBarR")) := -(1/2) ; op("legQ")(op("nuL")) := 0 ; op("legQ")(op("lL")) := 1 ; op("legQ")(op("nuBarR")) := 0 ; op("legQ")(op("lBarR")) := -1 ; op("revLeg")(op("nuL")) := op("nuBarR") ; op("revLeg")(op("lL")) := op("lBarR") ; op("revLeg")(op("nuBarR")) := op("nuL") ; op("revLeg")(op("lBarR")) := op("lL") ; op("ObsTriple") := { (op("qEM"), op("spin"), op("mHid")) } ; op("revObs")(o) := (-op("qEM")(o), op("spin")(o), op("mHid")(o))
@basis D.LP.1.1, D.LP.1.2, D.BT.1.1
@math The four lepton legs are the left neutrino and charged lepton, the right antineutrino and antilepton. The neutral and charged projectors are half of the identity minus or plus sigma three. The weak isospin, hypercharge and electric charge are exact half-integer and integer shares on the four legs, reversal exchanges the left and right pairs, and the observation triple carries the electric, spin and hidden-mass reads with the electric read negated by reversal.
@phys The electroweak lepton register has four legs with the usual isospin, hypercharge and charge values and a unique right-handed neutral leg. Reversal exchanges a leg with its antiparticle, negates all three charges and flips the left flag, while the spin and hidden-mass observation reads are reversal-even.
@decl Qubiticks.LP1.LeptonLeg
@decl Qubiticks.LP1.allLeptonLegs
@decl Qubiticks.LP1.projNu2
@decl Qubiticks.LP1.projLep2
@decl Qubiticks.LP1.legIsLeft
@decl Qubiticks.LP1.legT3
@decl Qubiticks.LP1.legY
@decl Qubiticks.LP1.legQ
@decl Qubiticks.LP1.revLeg
@decl Qubiticks.LP1.ObsTriple
@decl Qubiticks.LP1.revObs

@block T.LP.1.1 | External Doublet Pauli Triplet and Chiral Projectors | Theorem | Math
@stmt op("mEq")(op("hatOmega")^2, I) and op("mEq")(op("hatChi")^2, I) and op("mEq")(op("hatKappa")^2, I) and op("mEq")(op("hatOmega") op("hatChi") + op("hatChi") op("hatOmega"), 0) and op("mEq")(op("hatChi") op("hatKappa") + op("hatKappa") op("hatChi"), 0) and op("mEq")(op("hatKappa") op("hatOmega") + op("hatOmega") op("hatKappa"), 0) and op("mEq")(op("hatOmega") op("hatChi"), (-i) op("hatKappa")) and op("mEq")(op("hatChi") op("hatKappa"), (-i) op("hatOmega")) and op("mEq")(op("hatKappa") op("hatOmega"), (-i) op("hatChi")) and op("mEq")(op("projL")^2, op("projL")) and op("mEq")(op("projR")^2, op("projR")) and op("mEq")(op("projL") op("projR"), 0) and op("mEq")(op("projL") + op("projR"), I) and op("mTr")(op("projL")) = 1 and op("mTr")(op("projR")) = 1 and op("mEq")(op("hatOmega") op("projL") op("hatOmega"), op("projR")) and op("mEq")(op("hatKappa") op("projL") op("hatKappa"), op("projR")) and (forall i in op("Fin")(2) : op("mat2Vec")(op("projL"), op("vecL"))(i) approx op("vecL")(i) and op("mat2Vec")(op("projR"), op("vecL"))(i) approx 0 and op("mat2Vec")(op("projR"), op("vecR"))(i) approx op("vecR")(i) and op("mat2Vec")(op("hatKappa"), op("vecL"))(i) approx op("vecR")(i)) and op("mEq")((1/2) op("dagger")(op("matSChi")) op("matSChi"), I) and op("mEq")((1/2) op("dagger")(op("matSChi")) op("hatChi") op("matSChi"), op("sigma3")) and op("mEq")((1/2) op("dagger")(op("matSChi")) op("hatKappa") op("matSChi"), op("sigma1"))
@basis D.LP.1.1, D.BT.3.3, D.BT.1.1
@math The three external Pauli directions square to the identity, anticommute pairwise and multiply cyclically to minus i times the next direction. The chiral projectors are idempotent, orthogonal, sum to the identity and have unit trace; the omega and kappa conjugations exchange them. The left projector fixes the left basis vector and kills the right one, the right projector fixes the right vector, kappa sends the left vector to the right one, and the unnormalized basis transform symmetrizes the chi and kappa directions to sigma three and sigma one.
@phys The external doublet realizes the Pauli algebra; its chiral projectors split the doublet into left and right halves with the imaginary chi direction. Conjugation by the chirality transform rotates the chi and kappa directions onto the real Pauli axes.
@proof op("hatOmega")^2 = I ; op("hatChi")^2 = I ; op("hatKappa")^2 = I | [D.LP.1.1, D.BT.3.3]
@proof op("hatOmega") op("hatChi") = (-i) op("hatKappa") ; op("hatChi") op("hatKappa") = (-i) op("hatOmega") | [D.LP.1.1, D.BT.3.3]
@proof op("projL")^2 = op("projL") ; op("projR")^2 = op("projR") ; op("projL") op("projR") = 0 ; op("projL") + op("projR") = I | [D.LP.1.1, D.BT.1.1]
@proof (1/2) op("dagger")(op("matSChi")) op("matSChi") = I ; (1/2) op("dagger")(op("matSChi")) op("hatChi") op("matSChi") = op("sigma3") ; (1/2) op("dagger")(op("matSChi")) op("hatKappa") op("matSChi") = op("sigma1") | [D.LP.1.1, D.BT.3.3]
@decl Qubiticks.LP1.T_LP_1_1_pauli_triplet
@decl Qubiticks.LP1.T_LP_1_1_chiral_proj

@block T.LP.1.2 | Spin-Half External Carrier, External Field and Interaction Strength | Theorem | Math
@stmt (forall i in op("Fin")(3) : op("mEq")(op("comm4")(op("spinExt")(i), op("projLExt")), 0) and op("mEq")(op("comm4")(op("spinExt")(i), op("projRExt")), 0)) and op("mEq")(op("spinExt")(0)^2 + op("spinExt")(1)^2 + op("spinExt")(2)^2, (3/4) op("I4")) and not (op("mEq")((3/4) op("I4"), 2 op("PiR"))) and (forall c in (op("Fin")(4) -> bb(Q)), q in bb(Q) : op("mEq")((1/2) op("dagger")(op("matUChi")) op("extField")(c, q) op("matUChi"), op("kron")(op("vacField2")(c), I) + q op("kron")(I, op("sigma1"))) and (op("mEq")(op("extFieldLR")(c, q), 0) <=> q approx 0) and op("tr4")(op("extField")(c, q)) = 2 c(0) and op("extInteractionStrength")(c, q) = 4 (q^2))
@basis D.LP.1.1, D.LP.1.2, D.BT.3.3, D.BO.2.1
@math The three spin-half generators commute with both extended chiral projectors, their squares sum to three quarters of the identity, and that share is not twice the right-handed block. The external field is conjugated by the chirality transform into the vacuum part plus the charge times sigma one, its left-right block vanishes exactly at zero charge, its trace is twice the time component, and its interaction strength is four times the squared charge.
@phys The spin-half generators are diagonal on the chiral split and exhaust three quarters of the four-dimensional identity. The external field is diagonalized by the chirality transform, its left-right block measures the charge, the trace reads the temporal component, and the interaction strength is four times the squared charge.
@proof op("comm4")(op("spinExt")(i), op("projLExt")) = 0 ; op("comm4")(op("spinExt")(i), op("projRExt")) = 0 | [D.LP.1.2, D.LP.1.1]
@proof op("spinExt")(0)^2 + op("spinExt")(1)^2 + op("spinExt")(2)^2 = (3/4) op("I4") ; (3/4) op("I4") != 2 op("PiR") | [D.LP.1.2, D.BO.2.1]
@proof (1/2) op("dagger")(op("matUChi")) op("extField")(c, q) op("matUChi") = op("mAdd")(op("kron")(op("vacField2")(c), I), op("mScale")(op("gOfRat")(q), op("kron")(I, op("sigma1")))) | [D.LP.1.2, D.LP.1.1]
@proof op("extFieldLR")(c, q) = 0 <=> q approx 0 ; op("tr4")(op("extField")(c, q)) approx 2 c(0) ; op("extInteractionStrength")(c, q) approx 4 (q^2) | [D.LP.1.2, D.BT.1.1]
@decl Qubiticks.LP1.T_LP_1_2_spin_half
@decl Qubiticks.LP1.T_LP_1_2_ext_field

@block T.LP.1.3 | Nilpotent Left-Handed Vertex, Causal Dyck Words and No Right-Handed Neutrino | Theorem | Math
@stmt op("mEq")(op("mComm")(op("ladderPlus"), op("ladderMinus")), op("sigma3")) and op("mEq")(op("mComm")(op("sigma3"), op("ladderPlus")), 2 op("ladderPlus")) and op("mEq")(op("mComm")(op("sigma3"), op("ladderMinus")), (-2) op("ladderMinus")) and op("mEq")(op("weakVertex")^2, 0) and op("mEq")(op("weakVertex") op("projRExt"), 0) and op("mEq")(op("projLExt") op("weakVertex"), op("weakVertex")) and op("mEq")(op("comm4")(op("spinExt")(2), op("weakVertex")), op("weakVertex")) and op("mEq")(op("omegaExt") op("weakVertex") op("omegaExt"), op("weakVertexR")) and op("mEq")(op("kappaExt") op("weakVertex") op("kappaExt"), op("weakVertexR")) and (forall m in NN, w in op("List")(op("JStep")) : op("len")(w) = 2 m ==> (op("isAdmissibleWord")(w) = 1 <=> w = op("altWord")(m))) and (forall m in NN : 1 <= m ==> op("isAdmissibleWord")(op("altWord")(m)) = 1 and op("isDyckWord")(op("altWord")(m)) = 1 and op("wordRev")(op("altWord")(m)) = op("revAltWord")(m) and op("isAdmissibleWord")(op("wordRev")(op("altWord")(m))) = 0 and op("isDyckWord")(op("wordRev")(op("altWord")(m))) = 0 and op("thetaLWord")(op("altWord")(m)) = op("altWord")(m)) and op("catalan")(0) = 1 and op("catalan")(1) = 1 and op("catalan")(2) = 2 and op("catalan")(3) = 5 and op("catalan")(4) = 14 and op("catalan")(5) = 42 and op("countDyck")(0) = 1 and op("countDyck")(1) = 1 and op("countDyck")(2) = 2 and op("countDyck")(3) = 5 and op("countDyck")(4) = 14
@basis D.LP.1.3, D.LP.1.2, D.BT.1.1
@math The ladder commutator is sigma three and its commutators with sigma three scale the raising and lowering ladders by two and minus two. The weak vertex is nilpotent, kills the right projector, fixes the left projector, is fixed by the third spin generator, and the omega and kappa conjugations send it to the right-handed weak vertex. The admissible words of length two m are exactly the alternating word, the alternating word is admissible and Dyck, its reversal is the reversed alternating word and is neither admissible nor Dyck, theta-L fixes it, the first six Catalan numbers are one, one, two, five, fourteen, forty-two, and the Dyck word counts of length zero through eight agree with the first five Catalan numbers.
@phys The left-handed weak vertex is nilpotent and chirality locked; its ladder commutator is sigma three. The causal word language has a unique alternating admissible word of every even length, while full Dyck words are counted by Catalan numbers and reversal flips admissibility.
@proof op("mComm")(op("ladderPlus"), op("ladderMinus")) = op("sigma3") ; op("weakVertex")^2 = 0 | [D.LP.1.3, D.LP.1.1]
@proof op("ladderPlus") op("ladderMinus") = op("sigma3") ; op("weakVertex") op("projRExt") = 0 ; op("projLExt") op("weakVertex") = op("weakVertex") | [D.LP.1.3, D.LP.1.2]
@proof op("isAdmissibleWord")(w) = 1 <=> w = op("altWord")(m) (op("len")(w) = 2 m) ; op("wordRev")(op("altWord")(m)) = op("revAltWord")(m) | [D.LP.1.3, D.BT.1.1]
@proof op("catalan")(0) = 1 ; op("catalan")(1) = 1 ; op("catalan")(2) = 2 ; op("catalan")(3) = 5 ; op("catalan")(4) = 14 ; op("catalan")(5) = 42 | [D.LP.1.3, D.BT.1.1]
@decl Qubiticks.LP1.T_LP_1_3_nilpotent_vertex
@decl Qubiticks.LP1.T_LP_1_3_causal_dyck

@block T.LP.1.4 | Per-Leg Lepton Register, Right-Handed Neutral Uniqueness and Reversal Invariance | Theorem | Math
@stmt op("mTr")(op("projNu2") op("emChargeMat2")) = 0 and op("mTr")(op("projLep2") op("emChargeMat2")) = 1 and (forall l in op("LeptonLeg") : op("legT3")(l) + op("legY")(l) approx op("legQ")(l)) and (forall l in op("LeptonLeg") : op("revLeg")(op("revLeg")(l)) = l and op("legT3")(op("revLeg")(l)) approx -(op("legT3")(l)) and op("legY")(op("revLeg")(l)) approx -(op("legY")(l)) and op("legQ")(op("revLeg")(l)) approx -(op("legQ")(l)) and op("legIsLeft")(op("revLeg")(l)) = not (op("legIsLeft")(l))) and (forall l in op("LeptonLeg") : (op("legIsLeft")(l) = 0 and op("legQ")(l) approx 0) <=> l = op("nuBarR")) and 3 op("len")(op("allLeptonLegs")) = op("nLepton") and (forall o in op("ObsTriple") : op("revObs")(op("revObs")(o)) = o and op("qEM")(op("revObs")(o)) approx -(op("qEM")(o)) and op("spin")(op("revObs")(o)) approx op("spin")(o) and op("mHid")(op("revObs")(o)) approx op("mHid")(o))
@basis D.LP.1.4, D.LP.1.2, D.BO.0.1, D.BT.1.1
@math The neutral projector has zero electromagnetic trace and the charged projector has unit trace. The weak isospin plus hypercharge is the electric charge on all four legs, reversal is an involution that negates all three charges and flips the left flag, the right-handed neutral leg is the unique leg with false left flag and zero charge, three times the leg count is the lepton count, and the observation reversal is an involution that negates the electric read and fixes the spin and hidden-mass reads.
@phys The four-leg lepton register carries the exact electroweak charge rows; the right-handed neutral leg is unique. Reversal exchanges particles and antiparticles, negating charges and flipping handedness but preserving the spin and hidden-mass observation reads.
@proof op("mTr")(op("mMul")(op("projNu2"), op("emChargeMat2"))) approx 0 ; op("mTr")(op("mMul")(op("projLep2"), op("emChargeMat2"))) approx 1 | [D.LP.1.4, D.BO.0.1]
@proof op("legT3")(l) + op("legY")(l) approx op("legQ")(l) ; op("revLeg")(op("revLeg")(l)) = l | [D.LP.1.4, D.BT.1.1]
@proof (op("legIsLeft")(l) = 0 and op("legQ")(l) approx 0) <=> l = op("nuBarR") ; 3 op("len")(op("allLeptonLegs")) = op("nLepton") | [D.LP.1.4, D.LP.1.2]
@proof op("revObs")(op("revObs")(o)) = o ; op("qEM")(op("revObs")(o)) approx -(op("qEM")(o)) ; op("spin")(op("revObs")(o)) approx op("spin")(o) ; op("mHid")(op("revObs")(o)) approx op("mHid")(o) | [D.LP.1.4, D.BT.1.1]
@decl Qubiticks.LP1.T_LP_1_4_leg_register
@decl Qubiticks.LP1.T_LP_1_4_reversal_invariance
-/

set_option maxHeartbeats 2000000

namespace Qubiticks

namespace LP1

/-! ## D.LP.1.1 — external doublet Pauli triplet and exact chiral projectors -/

/-- The omega Pauli direction of the external doublet. -/
def hatOmega : Mat2 := sigma1

/-- The chi Pauli direction of the external doublet: minus sigma two. -/
def hatChi : Mat2 := mNeg sigma2

/-- The kappa Pauli direction of the external doublet. -/
def hatKappa : Mat2 := sigma3

/-- The left chiral projector of the external doublet. -/
def projL : Mat2 := mScale gHalf (mAdd I2 hatChi)

/-- The right chiral projector of the external doublet. -/
def projR : Mat2 := mScale gHalf (mSub I2 hatChi)

/-- The exact unnormalized left chiral basis vector. -/
def vecL : Fin 2 → GaussianRat := fun i =>
  if i.val = 0 then gOne else gNeg gI

/-- The exact unnormalized right chiral basis vector. -/
def vecR : Fin 2 → GaussianRat := fun i =>
  if i.val = 0 then gOne else gI

/-- The unnormalized chirality-basis transform. -/
def matSChi : Mat2 := fun i j =>
  if i.val = 0 then gOne else if j.val = 0 then gNeg gI else gI

/-- The four-dimensional chirality-basis transform. -/
def matUChi : Mat4 := kron I2 matSChi

/-! ## D.LP.1.2 — spin-half external carrier, external field and interaction strength -/

/-- The extended left chiral projector. -/
def projLExt : Mat4 := kron I2 projL

/-- The extended right chiral projector. -/
def projRExt : Mat4 := kron I2 projR

/-- The spin-half generator in the external carrier. -/
def spinExt (i : Fin 3) : Mat4 :=
  kron (mScale gHalf (sigma (QB0.succ3 i))) I2

/-- The vacuum field matrix of a four-direction rational vector. -/
def vacField2 (c : Fin 4 → RatV3) : Mat2 :=
  mScale gHalf (mSum 2 ((List.finRange 4).map
    (fun mu => mScale (gOfRat (c mu)) (sigma mu))))

/-- The external field matrix with its right-handed kappa term. -/
def extField (c : Fin 4 → RatV3) (q : RatV3) : Mat4 :=
  mAdd (kron (vacField2 c) I2) (mScale (gOfRat q) (kron I2 hatKappa))

/-- The left-right block of the external field. -/
def extFieldLR (c : Fin 4 → RatV3) (q : RatV3) : Mat4 :=
  mMul (mMul projLExt (extField c q)) projRExt

/-- The scalar interaction strength of the external field. -/
def extInteractionStrength (c : Fin 4 → RatV3) (q : RatV3) : GaussianRat :=
  gSub (tr4 (mMul (extField c q) (extField c q)))
    (tr4 (mMul (extField c qZero) (extField c qZero)))

/-! ## D.LP.1.3 — nilpotent left-handed vertex, causal Dyck words and Catalan counts -/

/-- The raising ladder matrix. -/
def ladderPlus : Mat2 := fun i j =>
  if i.val = 0 ∧ j.val = 1 then gOne else gZero

/-- The lowering ladder matrix. -/
def ladderMinus : Mat2 := fun i j =>
  if i.val = 1 ∧ j.val = 0 then gOne else gZero

/-- The nilpotent left-handed weak vertex. -/
def weakVertex : Mat4 := kron ladderPlus projL

/-- The nilpotent right-handed weak vertex. -/
def weakVertexR : Mat4 := kron ladderPlus projR

/-- The extended omega direction. -/
def omegaExt : Mat4 := kron I2 hatOmega

/-- The extended kappa direction. -/
def kappaExt : Mat4 := kron I2 hatKappa

/-- The two causal jump steps. -/
inductive JStep
  | Jp
  | Jm
  deriving DecidableEq

/-- Admissibility from a given height on a list of jump steps. -/
def isAdmFrom : Nat → List JStep → Bool
  | _, [] => true
  | 0, .Jp :: r => isAdmFrom 1 r
  | 1, .Jm :: r => isAdmFrom 0 r
  | _, _ :: _ => false

/-- The admissibility predicate of a jump word. -/
def isAdmissibleWord (w : List JStep) : Bool := isAdmFrom 0 w

/-- Dyck admissibility from a given height on a list of jump steps. -/
def isDyckFrom : Nat → List JStep → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | h, .Jp :: r => isDyckFrom (h + 1) r
  | 0, .Jm :: _ => false
  | h + 1, .Jm :: r => isDyckFrom h r

/-- The Dyck predicate of a jump word. -/
def isDyckWord (w : List JStep) : Bool := isDyckFrom 0 w

/-- The alternating admissible word of m pairs. -/
def altWord : Nat → List JStep
  | 0 => []
  | m + 1 => .Jp :: .Jm :: altWord m

/-- The reversed alternating word of m pairs. -/
def revAltWord : Nat → List JStep
  | 0 => []
  | m + 1 => .Jm :: .Jp :: revAltWord m

/-- The word reversal. -/
def wordRev (w : List JStep) : List JStep := w.reverse

/-- The word flip of the two jump steps. -/
def wordFlip (w : List JStep) : List JStep :=
  w.map (fun s => match s with | .Jp => .Jm | .Jm => .Jp)

/-- The theta-L word: reversal followed by flip. -/
def thetaLWord (w : List JStep) : List JStep := wordFlip (wordRev w)

/-- The n-th Catalan count. -/
def catalan (n : Nat) : Nat := BO1.chooseNat (2 * n) n / (n + 1)

/-- All jump words of a given length. -/
def allJWords : Nat → List (List JStep)
  | 0 => [[]]
  | k + 1 =>
      (allJWords k).map (fun w => w ++ [.Jp]) ++
      (allJWords k).map (fun w => w ++ [.Jm])

/-- The count of Dyck words of length two m. -/
def countDyck (m : Nat) : Nat :=
  ((allJWords (2 * m)).filter isDyckWord).length

/-! ## D.LP.1.4 — the four-leg electroweak lepton register and reversal invariance -/

/-- The four lepton legs. -/
inductive LeptonLeg
  | nuL
  | lL
  | nuBarR
  | lBarR
  deriving DecidableEq

/-- The four lepton legs in canonical order. -/
def allLeptonLegs : List LeptonLeg := [.nuL, .lL, .nuBarR, .lBarR]

/-- The neutral weak projector. -/
def projNu2 : Mat2 := mScale gHalf (mSub sigma0 sigma3)

/-- The charged leptonic projector. -/
def projLep2 : Mat2 := mScale gHalf (mAdd sigma0 sigma3)

/-- Whether a leg is left-handed. -/
def legIsLeft : LeptonLeg → Bool
  | .nuL => true
  | .lL => true
  | .nuBarR => false
  | .lBarR => false

/-- The weak isospin of a leg. -/
def legT3 : LeptonLeg → RatV3
  | .nuL => qNeg qHalf
  | .lL => qHalf
  | .nuBarR => qHalf
  | .lBarR => qNeg qHalf

/-- The hypercharge of a leg. -/
def legY : LeptonLeg → RatV3
  | .nuL => qHalf
  | .lL => qHalf
  | .nuBarR => qNeg qHalf
  | .lBarR => qNeg qHalf

/-- The electric charge of a leg. -/
def legQ : LeptonLeg → RatV3
  | .nuL => qZero
  | .lL => qOne
  | .nuBarR => qZero
  | .lBarR => qNeg qOne

/-- The leg reversal involution. -/
def revLeg : LeptonLeg → LeptonLeg
  | .nuL => .nuBarR
  | .lL => .lBarR
  | .nuBarR => .nuL
  | .lBarR => .lL

/-- The three observation reads of a lepton event. -/
structure ObsTriple where
  qEM : RatV3
  spin : RatV3
  mHid : RatV3

/-- The observation reversal: the electric read negates, the other two stay. -/
def revObs (o : ObsTriple) : ObsTriple :=
  ⟨qNeg o.qEM, o.spin, o.mHid⟩

/-! ## T.LP.1.1 — external doublet Pauli triplet and chiral projectors -/

/-- The Pauli triplet squares to one, anticommutes pairwise and cycles under
the cross product. -/
def T_LP_1_1_pauli_triplet_stmt : Prop :=
  mEq (mMul hatOmega hatOmega) I2 ∧
  mEq (mMul hatChi hatChi) I2 ∧
  mEq (mMul hatKappa hatKappa) I2 ∧
  mEq (mAdd (mMul hatOmega hatChi) (mMul hatChi hatOmega)) (mZero 2) ∧
  mEq (mAdd (mMul hatChi hatKappa) (mMul hatKappa hatChi)) (mZero 2) ∧
  mEq (mAdd (mMul hatKappa hatOmega) (mMul hatOmega hatKappa)) (mZero 2) ∧
  mEq (mMul hatOmega hatChi) (mScale (gNeg gI) hatKappa) ∧
  mEq (mMul hatChi hatKappa) (mScale (gNeg gI) hatOmega) ∧
  mEq (mMul hatKappa hatOmega) (mScale (gNeg gI) hatChi)

/-- The chiral projectors are idempotent, orthogonal, complete of unit trace,
conjugated into each other by the omega and kappa directions, act on the chiral
basis vectors, and the unnormalized basis transform symmetrizes them. -/
def T_LP_1_1_chiral_proj_stmt : Prop :=
  mEq (mMul projL projL) projL ∧
  mEq (mMul projR projR) projR ∧
  mEq (mMul projL projR) (mZero 2) ∧
  mEq (mAdd projL projR) I2 ∧
  gEq (mTr projL) gOne ∧
  gEq (mTr projR) gOne ∧
  mEq (mMul (mMul hatOmega projL) hatOmega) projR ∧
  mEq (mMul (mMul hatKappa projL) hatKappa) projR ∧
  (∀ i : Fin 2,
    gEq (BO0.mat2Vec projL vecL i) (vecL i) ∧
    gEq (BO0.mat2Vec projR vecL i) gZero ∧
    gEq (BO0.mat2Vec projR vecR i) (vecR i) ∧
    gEq (BO0.mat2Vec hatKappa vecL i) (vecR i)) ∧
  mEq (mScale gHalf (mMul (dagger matSChi) matSChi)) I2 ∧
  mEq (mScale gHalf (mMul (mMul (dagger matSChi) hatChi) matSChi)) sigma3 ∧
  mEq (mScale gHalf (mMul (mMul (dagger matSChi) hatKappa) matSChi)) sigma1

/-! ## T.LP.1.2 — spin-half external carrier, external field and interaction strength -/

/-- The spin-half generators commute with both chiral projections, their squares
sum to three quarters of the identity, and that share is not the two-share
right-handed block. -/
def T_LP_1_2_spin_half_stmt : Prop :=
  (∀ i : Fin 3,
    mEq (comm4 (spinExt i) projLExt) (mZero 4) ∧
    mEq (comm4 (spinExt i) projRExt) (mZero 4)) ∧
  mEq (mAdd (mMul (spinExt 0) (spinExt 0))
        (mAdd (mMul (spinExt 1) (spinExt 1)) (mMul (spinExt 2) (spinExt 2))))
    (mScale (gOfRat QB2.qThreeQuarters) I4) ∧
  ¬ mEq (mScale (gOfRat QB2.qThreeQuarters) I4) (mScale (gOfRat qTwo) PiR)

/-- The external field is conjugated into the sigma-one form, its left-right
block vanishes exactly at zero charge, its trace is twice the time component,
and its interaction strength is four times the squared charge. -/
def T_LP_1_2_ext_field_stmt : Prop :=
  ∀ (c : Fin 4 → RatV3) (q : RatV3),
    mEq (mScale gHalf (mMul (mMul (dagger matUChi) (extField c q)) matUChi))
      (mAdd (kron (vacField2 c) I2)
        (mScale (gOfRat q) (kron I2 sigma1))) ∧
    (mEq (extFieldLR c q) (mZero 4) ↔ qEq q qZero) ∧
    gEq (tr4 (extField c q)) (gOfRat (qMul qTwo (c 0))) ∧
    gEq (extInteractionStrength c q) (gOfRat (qMul qFour (qMul q q)))

/-! ## T.LP.1.3 — nilpotent left-handed vertex, causal Dyck words and no right-handed neutrino -/

/-- The ladder commutators, the nilpotent weak vertex, its left action and the
conjugations by the omega and kappa directions. -/
def T_LP_1_3_nilpotent_vertex_stmt : Prop :=
  mEq (mComm ladderPlus ladderMinus) sigma3 ∧
  mEq (mComm sigma3 ladderPlus) (mScale (gOfRat qTwo) ladderPlus) ∧
  mEq (mComm sigma3 ladderMinus)
    (mScale (gOfRat (qNeg qTwo)) ladderMinus) ∧
  mEq (mMul weakVertex weakVertex) (mZero 4) ∧
  mEq (mMul weakVertex projRExt) (mZero 4) ∧
  mEq (mMul projLExt weakVertex) weakVertex ∧
  mEq (comm4 (spinExt 2) weakVertex) weakVertex ∧
  mEq (mMul (mMul omegaExt weakVertex) omegaExt) weakVertexR ∧
  mEq (mMul (mMul kappaExt weakVertex) kappaExt) weakVertexR

/-- The admissible words of length two m are exactly the alternating word, the
alternating word is admissible and Dyck, its reversal is the reversed
alternating word and is neither admissible nor Dyck, the theta-L word fixes it,
and the Catalan counts and Dyck word counts agree through degree four. -/
def T_LP_1_3_causal_dyck_stmt : Prop :=
  (∀ (m : Nat) (w : List JStep),
    w.length = 2 * m → (isAdmissibleWord w = true ↔ w = altWord m)) ∧
  (∀ m : Nat, 1 ≤ m →
    isAdmissibleWord (altWord m) = true ∧
    isDyckWord (altWord m) = true ∧
    wordRev (altWord m) = revAltWord m ∧
    isAdmissibleWord (wordRev (altWord m)) = false ∧
    isDyckWord (wordRev (altWord m)) = false ∧
    thetaLWord (altWord m) = altWord m) ∧
  (catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧
    catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42) ∧
  (countDyck 0 = catalan 0 ∧ countDyck 1 = catalan 1 ∧
    countDyck 2 = catalan 2 ∧ countDyck 3 = catalan 3 ∧
    countDyck 4 = catalan 4)

/-! ## T.LP.1.4 — the four-leg lepton register and reversal invariance -/

/-- The neutral and charged projections carry charge zero and one, the weak
isospin plus hypercharge is the electric charge, reversal is an involution that
negates all three charges and flips the left flag, the right-handed neutral leg
is unique, and three times the leg count is the lepton count. -/
def T_LP_1_4_leg_register_stmt : Prop :=
  gEq (mTr (mMul projNu2 BO0.emChargeMat2)) gZero ∧
  gEq (mTr (mMul projLep2 BO0.emChargeMat2)) gOne ∧
  (∀ leg : LeptonLeg, qEq (qAdd (legT3 leg) (legY leg)) (legQ leg)) ∧
  (∀ leg : LeptonLeg,
    revLeg (revLeg leg) = leg ∧
    qEq (legT3 (revLeg leg)) (qNeg (legT3 leg)) ∧
    qEq (legY (revLeg leg)) (qNeg (legY leg)) ∧
    qEq (legQ (revLeg leg)) (qNeg (legQ leg)) ∧
    legIsLeft (revLeg leg) = !(legIsLeft leg)) ∧
  (∀ leg : LeptonLeg,
    (legIsLeft leg = false ∧ qEq (legQ leg) qZero) ↔ leg = .nuBarR) ∧
  3 * allLeptonLegs.length = QB1.nLepton

/-- Reversing an observation triple twice is the identity, the electric read
negates and the spin and hidden-mass reads stay. -/
def T_LP_1_4_reversal_invariance_stmt : Prop :=
  ∀ o : ObsTriple,
    revObs (revObs o) = o ∧
    qEq (revObs o).qEM (qNeg o.qEM) ∧
    qEq (revObs o).spin o.spin ∧
    qEq (revObs o).mHid o.mHid

end LP1

end Qubiticks
