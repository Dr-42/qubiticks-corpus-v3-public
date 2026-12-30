import Challenge_Era0.S04

/-! Era 0 • Strata 0 (Bitic) - CHALLENGE part 5, generated from Qubiticks/Era0/Strata0_Bitic/BT2_Continuum_Spec.lean.

    Definitions and structures copied verbatim (import lines stripped).
    Regenerate with tools/gen_challenge.sh; do not edit by hand. -/


/-!
Era 0 • Strata 0 (Bitic) — T.BT.2 — SPEC (definitions, structures, statements).

The continuum tier of the bitic strata: bounded events and their Stone points
(D.BT.2.1), the Dedekind reals as lower sets of rational shares (D.BT.2.2), and
the chiral complex numbers built on them (D.BT.2.3), together with the statement
blocks T.BT.2.1 (the one-point compactification of the quanta), T.BT.2.2 (order
completeness of the cuts) and T.BT.2.3 (chirality of the conjugation).

Init-only: no Mathlib, no choice principle, no proofs of mathematical content.
Every condition that is a lemma in the usual development is a *named predicate*
(and therefore a theorem statement) rather than a structure field, so no
mathematics enters the definitions and every statement can be audited on its
own.  The carrier Cut carries a single field L; the five cut conditions are
predicates, and cMul is built from positive parts only, so no sign case split on
a cut-level proposition is ever needed to *define* an operation.

BLOCK HEADERS — DEFERRED TO THE PROOF TURN, WITH THE REASON.

The header lines below carry the complete structured block record, written with a
leading "-- ".  Qubiticks/Tools/DumpBlocks.lean parses every line that begins with
"@block", and a block may only go live once every name in its @decl list is a
kernel declaration.  The theorems of this tier cannot be declared yet: in this
toolchain every nontrivial Int lemma (Int.mul_comm, Int.add_comm, Int.mul_add,
Int.lt_trans, Int.mul_pos, Int.eq_of_mul_eq_mul_right) carries propext, and so
does the reduction of any Prop-conditioned "if" or "decide" — a rfl proof of
"if (0 : Fin 6) = 0 then 1 else 0 = 1" already reports [propext].  A proof of
these statements therefore has a non-empty axiom footprint, which the T.* rule of
tools/check_all.sh (empty footprint) rejects, so T.BT.2.1–T.BT.2.3 cannot be proved under
the current policy.  Removing the leading "-- " from these lines promotes the
blocks again once the axiom policy for this tier is settled.

@block D.BT.2.1 | Bounded Events and Stone Points | Definition | Math
@stmt BoundedEvent Ω := ⟨ cofinite : Bit , support : List Ω ⟩ ; mem b x := b.cofinite ⊕ (x ∈ b.support) ; eventEmpty , eventWhole ; evSymmDiff a b := ⟨ a.cofinite ⊕ b.cofinite , supp a Δ supp b ⟩ ; evInter a b := ⟨ a.cofinite ∧ b.cofinite , supp a ∩ supp b ⟩ ; finite b := b.cofinite = 0 ; uAtom e b := mem b e ; uInf b := b.cofinite ; IsStonePoint u := u ∅ = 0 ∧ u K = 1 ∧ ( ∀ a b, u (a Δ b) = u a ⊕ u b ) ∧ ( ∀ a b, u (a ∩ b) = u a · u b )
@type frak(E) := bb(F)_2 times op("List")(Omega) ; op("mem") : frak(E) times Omega -> bb(F)_2 ; emptyset, cal(K) : frak(E) ; Delta, inter : frak(E) times frak(E) -> frak(E) ; op("finite") : frak(E) -> bb(F)_2 ; u_e, u_oo : frak(E) -> bb(F)_2
@semantics b := (op("cofinite")(b), op("supp")(b)) ; op("mem")(b, x) := op("cofinite")(b) bOplus op("ind")(x, op("supp")(b)) ; emptyset := (0, op("nil")) ; cal(K) := (1, op("nil")) ; a Delta b := (op("cofinite")(a) bOplus op("cofinite")(b), op("supp")(a) bDelta op("supp")(b)) ; a inter b := (op("cofinite")(a) and op("cofinite")(b), op("supp")(a) bSect op("supp")(b)) ; op("finite")(b) := op("cofinite")(b) = 0 ; u_e(b) := op("mem")(b, e) ; u_oo(b) := op("cofinite")(b) ; op("Stone")(u) <=> u(emptyset) = 0 and u(cal(K)) = 1 and (forall a b : u(a Delta b) = u(a) bOplus u(b)) and (forall a b : u(a inter b) = u(a) and u(b))
@basis A.1, A.2
@math An event is a bit — is it co-finite — together with a finite list of quanta; its membership function is the bit exclusive-or the listed membership, so the empty event and the whole event are the two extremes and the symmetric difference and the intersection are computed at object level (support concatenated by filter), never by a case analysis on the represented sets. A Stone point is a homomorphism from the Boolean ring of bounded events to the two-element ring: it sends the empty event to zero, the whole event to one, the symmetric difference to exclusive-or and the intersection to the product. The two basic points are the atomic one uAtom e (is the quantum e listed) and the co-finite one uInf (is the event co-finite).
@phys A bounded event is what a registration can touch: a finite list of quanta, or everything except a finite list. A Stone point is a verdict that a single quantum casts on every bounded event — the bitic atom — while the co-finite point is the verdict of the open universe at infinity.
@decl Qubiticks.BoundedEvent
@decl Qubiticks.mem
@decl Qubiticks.eventEmpty
@decl Qubiticks.eventWhole
@decl Qubiticks.listSymmDiff
@decl Qubiticks.listInter
@decl Qubiticks.evSymmDiff
@decl Qubiticks.evInter
@decl Qubiticks.finite
@decl Qubiticks.uAtom
@decl Qubiticks.uInf
@decl Qubiticks.IsStonePoint
@block T.BT.2.1 | One-Point Compactification | Theorem | Math
@stmt op("Stone")(u_oo) and (forall e in Omega : op("Stone")(u_e) and u_oo != u_e and u_oo({e}) != u_e({e})) ; forall u : (op("Stone")(u) and exists a : op("finite")(a) = 1 and u(a) = 1) ==> (exists e in Omega : forall b : u(b) = u_e(b)) and (forall e' in Omega : (forall b : u(b) = u_(e')(b)) ==> e' = e) ; forall u : (op("Stone")(u) and forall a : op("finite")(a) = 1 ==> u(a) = 0) ==> forall b : u(b) = u_oo(b)
@math Every atom is a Stone point and so is the co-finite point; the two are never the same functional, and the difference is exhibited on the singleton finite event { e } (on the whole event the two points agree, both being one), so the inequality needs no extensionality. A Stone point that is positive on some finite event is the atom of exactly one quantum — the events separate points — and a Stone point that vanishes on every finite event is the co-finite point. The Boolean spectrum of the bounded events is therefore the one-point compactification of the quanta: all atoms plus the single point at infinity.
@phys The bit-casts of the registrations recover the individual quantum, except for the verdict of the open universe, which no finite registration can tell apart from a limit. That extra point is what keeps the spectrum compact while the ledger stays open (A.5).
@proof u_e(emptyset) = 0 bOplus 0 = 0 and u_e(cal(K)) = 1 bOplus 0 = 1 and op("mem")(a Delta b, x) = op("mem")(a, x) bOplus op("mem")(b, x) and op("mem")(a inter b, x) = op("mem")(a, x) and op("mem")(b, x) | [A.2, D.BT.2.1]
@proof u_oo(emptyset) = 0 and u_oo(cal(K)) = 1 and u_oo(a Delta b) = op("cofinite")(a) bOplus op("cofinite")(b) = u_oo(a) bOplus u_oo(b) and u_oo(a inter b) = u_oo(a) and u_oo(b) | [A.2, D.BT.2.1]
@proof u_oo({e}) = 0 and u_e({e}) = 0 bOplus 1 = 1 | [D.BT.2.1]
@proof u(a) = u({x_1} bDelta dots.c bDelta {x_n}) = u({x_1}) bOplus dots.c bOplus u({x_n}) = 1 | [D.BT.2.1]
@proof x != y ==> u({x} inter {y}) = u({x}) and u({y}) = u(emptyset) = 0 | [A.2, D.BT.2.1]
@proof u({y}) = 1 ==> op("mem")({y}, e) = 1 ==> y = e | [D.BT.2.1]
@proof u(b) = u((op("cofinite")(b), op("supp")(b))) = op("cofinite")(b) = u_oo(b) | [A.2, D.BT.2.1]
@decl Qubiticks.T_BT_2_1_atom
@decl Qubiticks.T_BT_2_1_whole
@decl Qubiticks.T_BT_2_1_whole_ne_atom
@decl Qubiticks.T_BT_2_1_atom_ne_whole
@decl Qubiticks.T_BT_2_1_recovery
@decl Qubiticks.T_BT_2_1_void
@block D.BT.2.2 | Dedekind Reals | Definition | Math
@stmt Cut := ⟨ L : RatV3 → Prop ⟩ ; respects c := ∀ p q, qEq p q → ( c.L p ↔ c.L q ) ; nonempty c := ∃ q, c.L q ; bounded c := ∃ q, ∀ r, c.L r → r < q ; downward c := ∀ q r, c.L q → r < q → c.L r ; no_max c := ∀ q, c.L q → ∃ r, c.L r ∧ q < r ; IsCut c := respects c ∧ nonempty c ∧ bounded c ∧ downward c ∧ no_max c ; upper c r := ∀ s, c.L s → s < r ; Located c := ∀ p q, p < q → ( c.L p ∨ ¬ c.L q ) ; IsReal c := IsCut c ∧ Located c ; ofRat r := ⟨ fun q => q < r ⟩ ; zero := ofRat 0 ; cEq c d := ∀ q, c.L q ↔ d.L q ; cLe c d := ∀ q, c.L q → d.L q ; cLt c d := ∃ q, d.L q ∧ ¬ c.L q ; cAdd c d := ⟨ fun q => ∃ x y, c.L x ∧ d.L y ∧ q < x + y ⟩ ; cNeg c := ⟨ fun q => ∃ r, upper c r ∧ q < −r ⟩ ; cSub c d := cAdd c ( cNeg d ) ; cPosPart c := ⟨ fun q => ( ∃ x, c.L x ∧ 0 < x ∧ q < x ) ∨ q < 0 ⟩ ; cMulNonneg c d := ⟨ fun q => q < 0 ∨ ∃ x y, c.L x ∧ d.L y ∧ 0 < x ∧ 0 < y ∧ q < x · y ⟩ ; cMul a b := cAdd ( cMulNonneg ( cPosPart a ) ( cPosPart b ) ) ( cAdd ( cNeg ( cMulNonneg ( cPosPart a ) ( cPosPart ( cNeg b ) ) ) ) ( cAdd ( cNeg ( cMulNonneg ( cPosPart ( cNeg a ) ) ( cPosPart b ) ) ) ( cMulNonneg ( cPosPart ( cNeg a ) ) ( cPosPart ( cNeg b ) ) ) ) ) ; cMax c d := ⟨ fun q => c.L q ∨ d.L q ⟩ ; cSup A := ⟨ fun q => ∃ c, A c ∧ c.L q ⟩
@type bb(R) := { L : bb(Q) -> bb(F)_2 } ; iota : bb(Q) -> bb(R) ; 0, 1 : bb(R) ; approx, subset.eq, subset : bb(R) times bb(R) -> bb(F)_2 ; + : bb(R) times bb(R) -> bb(R) ; - : bb(R) -> bb(R) ; dot.c : bb(R) times bb(R) -> bb(R) ; op("pos") : bb(R) -> bb(R) ; op("max") : bb(R) times bb(R) -> bb(R) ; op("sup") : (bb(R) -> bb(F)_2) -> bb(R) ; op("respects"), op("nonempty"), op("bounded"), op("downward"), op("no_max"), op("isCut"), op("located"), op("isReal") : bb(R) -> bb(F)_2
@semantics bb(R) := { L subset.eq bb(Q) : op("respects")(L) and L != emptyset and op("bounded")(L) and op("downward")(L) and op("no_max")(L) } ; op("respects")(L) <=> (forall p q : p approx q ==> (p in L <=> q in L)) ; op("nonempty")(L) <=> L != emptyset ; op("bounded")(L) <=> (exists q : forall r : r in L ==> r < q) ; op("downward")(L) <=> (forall q r : q in L and r < q ==> r in L) ; op("no_max")(L) <=> (forall q : q in L ==> (exists r : r in L and q < r)) ; op("isCut")(L) <=> op("respects")(L) and op("nonempty")(L) and op("bounded")(L) and op("downward")(L) and op("no_max")(L) ; op("located")(L) <=> (forall p q : p < q ==> (p in L or q in.not L)) ; op("isReal")(L) <=> op("isCut")(L) and op("located")(L) ; iota(r) := { q : q < r } ; 0 := iota(0) ; 1 := iota(1) ; a approx b <=> (forall q : (q in a <=> q in b)) ; a subset.eq b <=> (forall q : q in a ==> q in b) ; a subset b <=> (exists q : q in b and q in.not a) ; a + b := { q : exists x in a, exists y in b : q < x + y } ; -a := { q : exists r : (forall s in a : s < r) and q < -r } ; op("pos")(L) := { q : (exists x in L : 0 < x and q < x) or q < 0 } ; L dot.c_0 M := { q : q < 0 or (exists x in L, exists y in M : 0 < x and 0 < y and q < x dot.c y) } ; L dot.c M := op("pos")(L) dot.c_0 op("pos")(M) + (-(op("pos")(L) dot.c_0 op("pos")(-M))) + (-(op("pos")(-L) dot.c_0 op("pos")(M))) + (op("pos")(-L) dot.c_0 op("pos")(-M)) ; op("max")(L, M) := L union M ; op("sup")(A) := union.big_(c in A) c
@basis D.BT.1.1
@math A real is a lower set of rational shares: no proof is stored in the carrier, and the five conditions (respect for the cross-product equality, non-emptiness, an upper bound, downward closure, no greatest element) are named predicates, so every operation is a proof-free definition and every condition is theorem content. Negation takes the negation of the upper bounds and subtraction is addition of the negated cut. Multiplication is the four-quadrant decomposition into positive parts — the only decomposition that keeps the definition free of any decision about the sign of a cut — and in the non-negative quadrant the representatives on both sides are required to be strictly positive, so the product of the two upper bounds bounds the products, while the share below zero is carried explicitly so that the quadrant cut stays a lower set. The supremum of a family is the union of its lower sets. A located cut (the five conditions plus locatedness) is the carrier on which a sign can be decided.
@phys The shares are turned into a continuum by remembering only which rational shares are exceeded: an event is never a completed infinite object, only a rational threshold that the registration has already crossed. Negation and multiplication are then read off the thresholds, which is why the definition never asks which side of zero a registration lies on.
@decl Qubiticks.Cut
@decl Qubiticks.respects
@decl Qubiticks.nonempty
@decl Qubiticks.bounded
@decl Qubiticks.downward
@decl Qubiticks.no_max
@decl Qubiticks.IsCut
@decl Qubiticks.upper
@decl Qubiticks.Located
@decl Qubiticks.IsReal
@decl Qubiticks.ofRat
@decl Qubiticks.zero
@decl Qubiticks.one
@decl Qubiticks.cEq
@decl Qubiticks.cLe
@decl Qubiticks.cLt
@decl Qubiticks.cAdd
@decl Qubiticks.cNeg
@decl Qubiticks.cSub
@decl Qubiticks.cPosPart
@decl Qubiticks.cMulNonneg
@decl Qubiticks.cMul
@decl Qubiticks.cMax
@decl Qubiticks.cSup
@block T.BT.2.2 | Order Completeness | Theorem | Math
@stmt (1) forall r in bb(Q) : op("isCut")(iota(r)) ; (2) forall a b : (op("respects")(a) and op("respects")(b) ==> op("respects")(a + b)) and (op("nonempty")(a) and op("nonempty")(b) ==> op("nonempty")(a + b)) and (op("bounded")(a) and op("bounded")(b) ==> op("bounded")(a + b)) and (op("downward")(a) and op("downward")(b) ==> op("downward")(a + b)) and (op("no_max")(a) and op("no_max")(b) ==> op("no_max")(a + b)) and (op("isCut")(a) and op("isCut")(b) ==> op("isCut")(a + b)) and (op("respects")(a) and op("respects")(b) ==> op("respects")(a dot.c b)) and op("downward")(a dot.c b) and (op("isCut")(a) and op("isCut")(b) ==> op("nonempty")(a dot.c b) and op("bounded")(a dot.c b) and op("no_max")(a dot.c b) and op("isCut")(a dot.c b)) ; (3) forall a : op("respects")(-a) and op("downward")(-a) and op("no_max")(-a) and (op("bounded")(a) ==> op("nonempty")(-a)) and (op("nonempty")(a) ==> op("bounded")(-a)) and (op("isCut")(a) ==> op("isCut")(-a)) ; (4) forall a : a approx a ; forall a b : a approx b ==> b approx a ; forall a b c : a approx b and b approx c ==> a approx c ; forall a : a subset.eq a ; forall a b c : a subset.eq b and b subset.eq c ==> a subset.eq c ; forall a a' b b' : a approx a' and b approx b' ==> (a subset.eq b <=> a' subset.eq b') ; (5) forall a b : a + b approx b + a and a dot.c b approx b dot.c a ; forall a b c : (a + b) + c approx a + (b + c) ; forall a : (op("isCut")(a) ==> a + 0 approx a) and (op("isCut")(a) ==> a dot.c 0 approx 0) ; forall a : a + (-a) subset.eq 0 ; forall a : op("isReal")(a) ==> a + (-a) approx 0 and a dot.c 1 approx a ; forall a b c : op("isReal")(a) and op("isReal")(b) and op("isReal")(c) ==> (a dot.c b) dot.c c approx a dot.c (b dot.c c) ; (6) iota(0) approx 0 and iota(1) approx 1 ; forall p q in bb(Q) : iota(p + q) approx iota(p) + iota(q) and iota(p dot.c q) approx iota(p) dot.c iota(q) ; forall p in bb(Q) : iota(-p) approx -iota(p) ; forall p q in bb(Q) : iota(p - q) approx iota(p) - iota(q) ; forall p q in bb(Q) : p < q ==> iota(p) subset iota(q) ; forall p q in bb(Q) : p <= q ==> iota(p) subset.eq iota(q) ; forall p q in bb(Q) : iota(p) approx iota(q) ==> p approx q ; (7) forall A : (exists c : A(c)) and (forall c : A(c) ==> op("isCut")(c)) and (exists b : op("isCut")(b) and forall c : A(c) ==> c subset.eq b) ==> op("isCut")(op("sup")(A)) and (forall c : A(c) ==> c subset.eq op("sup")(A)) and (forall b : (forall c : A(c) ==> c subset.eq b) ==> op("sup")(A) subset.eq b) and (forall b : op("isCut")(b) and (forall c : A(c) ==> c subset.eq b) and (forall b' : (forall c : A(c) ==> c subset.eq b') ==> b subset.eq b') ==> op("sup")(A) approx b)
@math The rational operations transported to the cuts are again cuts, the order is a preorder, and addition and multiplication obey the ring laws up to cut equality. Two of those laws are where the constructive content sits and they are stated exactly as they are: c + ( −c ) is always contained in zero, and the converse inclusion is proved for located cuts only — the locatedness hypothesis is exactly the decision "is this rational share below the cut or an upper bound of it" that the general carrier does not provide. The strictly larger statement is not made, because it cannot be proved for an arbitrary pair of nested lower sets. Order completeness is unconditional: the union of the lower sets of a non-empty family bounded above is again a cut, and its least upper bound is the family supremum.
@phys Every rational threshold — every registration — embeds into the continuum as an order-preserving ring homomorphism, and every bounded family of thresholds has a least threshold beyond it: the continuum is complete from below, which is what lets the strata speak of limits without ever completing an infinite process.
@proof op("isCut")(iota(r)) and op("isCut")(a) and op("isCut")(b) ==> op("respects")(a + b) and op("nonempty")(a + b) and op("bounded")(a + b) and op("downward")(a + b) and op("no_max")(a + b) | [D.BT.2.2]
@proof a approx a and (a approx b ==> b approx a) and (a approx b and b approx c ==> a approx c) and a subset.eq a and (a subset.eq b and b subset.eq c ==> a subset.eq c) | [D.BT.2.2]
@proof a + b approx b + a and (a + b) + c approx a + (b + c) and a dot.c b approx b dot.c a and (a dot.c b) dot.c c approx a dot.c (b dot.c c) | [D.BT.1.1, D.BT.2.2]
@proof q in a + (-a) ==> (exists x in a, exists r : (forall s in a : s < r) and q < x - r) ==> q < 0 ==> a + (-a) subset.eq 0 | [D.BT.2.2]
@proof q < 0 and op("located")(a) ==> (exists x in a : q < x) and (exists r : (forall s in a : s < r) and q < x - r) ==> q in a + (-a) ==> a + (-a) approx 0 | [D.BT.2.2]
@proof p < q ==> iota(p) subset iota(q) and iota(p + q) approx iota(p) + iota(q) and iota(p dot.c q) approx iota(p) dot.c iota(q) and (iota(p) approx iota(q) ==> p approx q) | [D.BT.1.1, T.BT.1.3, D.BT.2.2]
@proof op("isCut")(op("sup")(A)) and (forall c : A(c) ==> c subset.eq op("sup")(A)) and (forall b : (forall c : A(c) ==> c subset.eq b) ==> op("sup")(A) subset.eq b) | [D.BT.2.2]
@decl Qubiticks.T_BT_2_2_ofRat_respects
@decl Qubiticks.T_BT_2_2_ofRat_nonempty
@decl Qubiticks.T_BT_2_2_ofRat_bounded
@decl Qubiticks.T_BT_2_2_ofRat_downward
@decl Qubiticks.T_BT_2_2_ofRat_no_max
@decl Qubiticks.T_BT_2_2_ofRat_isCut
@decl Qubiticks.T_BT_2_2_cAdd_respects
@decl Qubiticks.T_BT_2_2_cAdd_nonempty
@decl Qubiticks.T_BT_2_2_cAdd_bounded
@decl Qubiticks.T_BT_2_2_cAdd_downward
@decl Qubiticks.T_BT_2_2_cAdd_no_max
@decl Qubiticks.T_BT_2_2_cAdd_isCut
@decl Qubiticks.T_BT_2_2_cNeg_respects
@decl Qubiticks.T_BT_2_2_cNeg_nonempty
@decl Qubiticks.T_BT_2_2_cNeg_bounded
@decl Qubiticks.T_BT_2_2_cNeg_downward
@decl Qubiticks.T_BT_2_2_cNeg_no_max
@decl Qubiticks.T_BT_2_2_cNeg_isCut
@decl Qubiticks.T_BT_2_2_cMul_respects
@decl Qubiticks.T_BT_2_2_cMul_nonempty
@decl Qubiticks.T_BT_2_2_cMul_bounded
@decl Qubiticks.T_BT_2_2_cMul_downward
@decl Qubiticks.T_BT_2_2_cMul_no_max
@decl Qubiticks.T_BT_2_2_cMul_isCut
@decl Qubiticks.T_BT_2_2_cEq_refl
@decl Qubiticks.T_BT_2_2_cEq_symm
@decl Qubiticks.T_BT_2_2_cEq_trans
@decl Qubiticks.T_BT_2_2_cLe_refl
@decl Qubiticks.T_BT_2_2_cLe_trans
@decl Qubiticks.T_BT_2_2_cLe_iff_of_cEq
@decl Qubiticks.T_BT_2_2_cAdd_comm
@decl Qubiticks.T_BT_2_2_cAdd_assoc
@decl Qubiticks.T_BT_2_2_cAdd_zero
@decl Qubiticks.T_BT_2_2_cAdd_neg_le
@decl Qubiticks.T_BT_2_2_cAdd_neg
@decl Qubiticks.T_BT_2_2_cMul_comm
@decl Qubiticks.T_BT_2_2_cMul_assoc
@decl Qubiticks.T_BT_2_2_cMul_one
@decl Qubiticks.T_BT_2_2_cMul_zero
@decl Qubiticks.T_BT_2_2_ofRat_zero
@decl Qubiticks.T_BT_2_2_ofRat_one
@decl Qubiticks.T_BT_2_2_ofRat_add
@decl Qubiticks.T_BT_2_2_ofRat_neg
@decl Qubiticks.T_BT_2_2_ofRat_sub
@decl Qubiticks.T_BT_2_2_ofRat_mul
@decl Qubiticks.T_BT_2_2_ofRat_lt
@decl Qubiticks.T_BT_2_2_ofRat_le
@decl Qubiticks.T_BT_2_2_ofRat_inj
@decl Qubiticks.T_BT_2_2_cSup_isCut
@decl Qubiticks.T_BT_2_2_cSup_upper
@decl Qubiticks.T_BT_2_2_cSup_least
@decl Qubiticks.T_BT_2_2_cSup_unique
@block D.BT.2.3 | Chiral Complex Numbers | Definition | Math
@stmt ComplexV3 := ⟨ re : Cut , im : Cut ⟩ ; cpxEq z w := cEq z.re w.re ∧ cEq z.im w.im ; cpxZero , cpxOne , iUnit , cpxI ; cpxAdd , cpxNeg , cpxSub componentwise ; cpxMul z w := ⟨ z.re · w.re − z.im · w.im , z.re · w.im + z.im · w.re ⟩ ; conj z := ⟨ z.re , − z.im ⟩ ; normSq z := z.re · z.re + z.im · z.im ; ofReal r := ⟨ ofRat r , 0 ⟩ ; IsCpxRingHom φ := additive ∧ multiplicative ∧ φ 1 = 1 ∧ congruent ; FixesReals φ := ∀ r, φ ( ofReal r ) = ofReal r ; IsComplex z := IsReal z.re ∧ IsReal z.im
@type bb(C) := bb(R) times bb(R) ; op("Re"), op("Im") : bb(C) -> bb(R) ; i, 0, 1 : bb(C) ; +, -, dot.c : bb(C) times bb(C) -> bb(C) ; op("neg"), op("conj") : bb(C) -> bb(C) ; |dot|^2 : bb(C) -> bb(R) ; iota : bb(Q) -> bb(C) ; op("Hom"), op("Fixes") : (bb(C) -> bb(C)) -> bb(F)_2 ; bb(C)_"loc" subset.eq bb(C)
@semantics bb(C) := bb(R) times bb(R) ; z := (op("Re")(z), op("Im")(z)) ; 0 := (0, 0) ; 1 := (1, 0) ; i := (0, 1) ; z + w := (op("Re")(z) + op("Re")(w), op("Im")(z) + op("Im")(w)) ; z dot.c w := (op("Re")(z) dot.c op("Re")(w) - op("Im")(z) dot.c op("Im")(w), op("Re")(z) dot.c op("Im")(w) + op("Im")(z) dot.c op("Re")(w)) ; op("conj")(z) := (op("Re")(z), -op("Im")(z)) ; |z|^2 := (op("Re")(z))^2 + (op("Im")(z))^2 ; iota(r) := (r, 0) ; bb(C)_"loc" := { z in bb(C) : op("located")(op("Re")(z)) and op("located")(op("Im")(z)) } ; op("Hom")(phi) <=> (forall z w : phi(z + w) approx phi(z) + phi(w)) and (forall z w : phi(z dot.c w) approx phi(z) dot.c phi(w)) and phi(1) approx 1 and (forall z w : z approx w ==> phi(z) approx phi(w)) ; op("Fixes")(phi) <=> forall r : phi(iota(r)) approx iota(r)
@basis D.BT.1.1, D.BT.2.2
@math The complex numbers of the stratum are pairs of cuts with componentwise addition, the schoolbook multiplication, the conjugation that flips the imaginary part and the norm square. The ring homomorphism condition on a self-map carries, besides additivity, multiplicativity and the unit, the compatibility with cut equality, because the carrier is a setoid and not a quotient type: without it a homomorphism could not even be transported along an equality of cuts.
@phys With two rational shares per registration the ledger is chiral: the imaginary share can be counted in two directions, and the conjugation is the swap of the two chiralities of the same registration.
@decl Qubiticks.ComplexV3
@decl Qubiticks.cpxEq
@decl Qubiticks.cpxZero
@decl Qubiticks.cpxOne
@decl Qubiticks.iUnit
@decl Qubiticks.cpxI
@decl Qubiticks.cpxAdd
@decl Qubiticks.cpxNeg
@decl Qubiticks.cpxSub
@decl Qubiticks.cpxMul
@decl Qubiticks.conj
@decl Qubiticks.normSq
@decl Qubiticks.ofReal
@decl Qubiticks.IsCpxRingHom
@decl Qubiticks.FixesReals
@decl Qubiticks.IsComplex
@block T.BT.2.3 | Chirality | Theorem | Math
@stmt i dot.c i approx -1 and (forall z in bb(C)_"loc" : (z^*)^* approx z and |z^*|^2 approx |z|^2) and (forall phi : op("Hom")(phi) and op("Fixes")(phi) and phi(i) in bb(C)_"loc" ==> phi(i)^2 approx -1 and (phi(i) approx i or phi(i) approx -i)) and (forall b in bb(B) : iota(sigma(b))^* approx iota(sigma(b)) and |iota(sigma(b))|^2 approx 1)
@math The imaginary unit squares to minus the unit, conjugation is an involutive ring homomorphism fixing the real line, and a self-map of the two-dimensional algebra over the cuts that is a ring homomorphism and fixes the real line must send the imaginary unit to one of its two square roots of minus one, namely plus i or minus i. The dichotomy is stated on the located complex numbers: there the sign is decidable and the zero-product step closes, because b² ≥ 1 and locatedness splits the two windows (1/2, 3/4) and (−3/4, −1/2). On arbitrary lower sets the step from u · v = 0 to u = 0 or v = 0 is not constructive, and that unqualified form is deliberately not stated. Finally the sign character of A.2 lands on the real line: both +1 and −1 are fixed by the conjugation and have norm square one, so the two chiralities of the bitic capacity are the two real units.
@phys Chirality is a choice between conjugate registrations: any symmetry of the ledger that fixes the real share and preserves the product must either be the identity on the imaginary share or exchange its two directions. The two signs of A.2 are exactly those two directions, and the conjugation does not move them.
@proof i dot.c i = (0 dot.c 0 - 1 dot.c 1, 0 dot.c 1 + 1 dot.c 0) = (-1, 0) approx -1 | [D.BT.2.3, D.BT.2.2]
@proof (z^*)^* = (op("Re")(z), -(-op("Im")(z))) = (op("Re")(z), op("Im")(z)) = z | [D.BT.2.2, D.BT.2.3]
@proof (z + w)^* = (op("Re")(z) + op("Re")(w), -(op("Im")(z) + op("Im")(w))) approx z^* + w^* and (z dot.c w)^* = (op("Re")(z) dot.c op("Re")(w) - op("Im")(z) dot.c op("Im")(w), -(op("Re")(z) dot.c op("Im")(w) + op("Im")(z) dot.c op("Re")(w))) = z^* dot.c w^* | [D.BT.2.2, D.BT.2.3]
@proof op("Im")(iota(r)) = 0 and -0 approx 0 ==> (iota(r))^* approx iota(r) and |z^*|^2 = (op("Re")(z))^2 + (-op("Im")(z))^2 approx (op("Re")(z))^2 + (op("Im")(z))^2 = |z|^2 and |iota(1)|^2 approx 1 | [D.BT.2.2, T.BT.2.2, D.BT.2.3]
@proof phi(i) = a + b dot.c i ==> phi(i)^2 = (a^2 - b^2) + 2 a b dot.c i and phi(i)^2 approx -1 ==> a^2 - b^2 approx -1 and 2 a b approx 0 | [D.BT.2.3]
@proof a^2 - b^2 approx -1 and 2 a b approx 0 ==> 1 <= b^2 and a approx 0 | [D.BT.2.2, T.BT.2.2]
@proof 1 <= b^2 and (b > 1/2 or b <= -1/2) ==> b^2 approx 1 ==> (b approx 1 or b approx -1) ==> (phi(i) approx i or phi(i) approx -i) | [D.BT.2.2]
@decl Qubiticks.T_BT_2_3_i_sq
@decl Qubiticks.T_BT_2_3_conj_involutive
@decl Qubiticks.T_BT_2_3_conj_add
@decl Qubiticks.T_BT_2_3_conj_mul
@decl Qubiticks.T_BT_2_3_conj_fixes_reals
@decl Qubiticks.T_BT_2_3_chirality
@decl Qubiticks.T_BT_2_3_sign_char
@decl Qubiticks.T_BT_2_3_normsq_conj
-/

namespace Qubiticks

-- ---------------------------------------------------------------------------
-- D.BT.2.1 — bounded events and Stone points
-- ---------------------------------------------------------------------------

/-- A bounded event over the quanta Ω: a co-finiteness bit together with the
finite list of the quanta that are listed.  The bit says whether the membership
is read inside the list (0) or outside it (1). -/
structure BoundedEvent (Ω : Type) where
  cofinite : A2.Bit
  support : List Ω

/-- Membership in a bounded event, as the bit of the represented set. -/
def mem {Ω : Type} [DecidableEq Ω] (b : BoundedEvent Ω) (x : Ω) : A2.Bit :=
  A2.xorBit b.cofinite (decide (x ∈ b.support))

/-- The empty event. -/
def eventEmpty (Ω : Type) : BoundedEvent Ω := ⟨A2.zero, []⟩

/-- The whole event: co-finite with nothing removed. -/
def eventWhole (Ω : Type) : BoundedEvent Ω := ⟨A2.one, []⟩

/-- Symmetric difference of the two support lists, as a list: the quanta listed
on exactly one side.  Membership is the exclusive-or of the two memberships. -/
def listSymmDiff {Ω : Type} [DecidableEq Ω] (S S' : List Ω) : List Ω :=
  S.filter (fun x => !decide (x ∈ S')) ++ S'.filter (fun x => !decide (x ∈ S))

/-- Intersection of the two represented sets, written as a co-finiteness bit and
a support list; the four cases on the two bits are exactly the four cases of
"list ∩ list", "list minus list", "list minus list" and "everything except the
union". -/
def listInter {Ω : Type} [DecidableEq Ω] (cf cf' : A2.Bit) (S S' : List Ω) : List Ω :=
  if cf then
    (if cf' then S ++ S' else S'.filter (fun x => !decide (x ∈ S)))
  else
    (if cf' then S.filter (fun x => !decide (x ∈ S')) else S.filter (fun x => decide (x ∈ S')))

/-- The symmetric difference of two bounded events: the bits are exclusive-or'ed
and the supports are combined, so that membership in the result is exactly
membership in the set-theoretic symmetric difference. -/
def evSymmDiff {Ω : Type} [DecidableEq Ω] (b c : BoundedEvent Ω) : BoundedEvent Ω :=
  ⟨A2.xorBit b.cofinite c.cofinite, listSymmDiff b.support c.support⟩

/-- The intersection of two bounded events: the bits are conjoined and the
supports are combined, so that membership in the result is exactly membership in
the set-theoretic intersection. -/
def evInter {Ω : Type} [DecidableEq Ω] (b c : BoundedEvent Ω) : BoundedEvent Ω :=
  ⟨b.cofinite && c.cofinite, listInter b.cofinite c.cofinite b.support c.support⟩

/-- An event is finite when its co-finiteness bit is off. -/
@[reducible] def finite {Ω : Type} (b : BoundedEvent Ω) : Prop := b.cofinite = A2.zero

/-- The atomic Stone point at a quantum: does the event list the quantum. -/
def uAtom {Ω : Type} [DecidableEq Ω] (e : Ω) : BoundedEvent Ω → A2.Bit := fun b => mem b e

/-- The co-finite Stone point: is the event co-finite. -/
def uInf {Ω : Type} : BoundedEvent Ω → A2.Bit := fun b => b.cofinite

/-- A Stone point is a homomorphism of the Boolean ring of bounded events to the
two-element ring: empty to 0, whole to 1, symmetric difference to exclusive-or,
intersection to product. -/
def IsStonePoint {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) : Prop :=
  u (eventEmpty Ω) = A2.zero ∧ u (eventWhole Ω) = A2.one ∧
    (∀ b c, u (evSymmDiff b c) = A2.xorBit (u b) (u c)) ∧
    (∀ b c, u (evInter b c) = (u b && u c))

-- behavioral checks of the event ring (definitional)

example : (eventEmpty Nat).cofinite = A2.zero := rfl

example : (eventWhole Nat).cofinite = A2.one := rfl

example : mem (eventEmpty Nat) 0 = A2.zero := by decide

example : mem (eventWhole Nat) 0 = A2.one := by decide

example : mem (⟨A2.zero, [0, 1]⟩ : BoundedEvent Nat) 0 = A2.one := by decide

example : mem (⟨A2.one, [0, 1]⟩ : BoundedEvent Nat) 0 = A2.zero := by decide

example : listSymmDiff (Ω := Nat) [0, 1] [1] = [0] := by decide

example : listInter (Ω := Nat) A2.zero A2.zero [0, 1] [1, 2] = [1] := by decide

example : listInter (Ω := Nat) A2.one A2.zero [0] [1] = [1] := by decide

example : uInf (eventWhole Nat) = A2.one := rfl

example : uAtom (Ω := Nat) 0 (⟨A2.zero, [0, 1]⟩ : BoundedEvent Nat) = A2.one := by decide

-- ---------------------------------------------------------------------------
-- T.BT.2.1 — the one-point compactification of the quanta
-- ---------------------------------------------------------------------------

/-- (a) every atom is a Stone point. -/
def T_BT_2_1_atom_stmt {Ω : Type} [DecidableEq Ω] (e : Ω) : Prop :=
  IsStonePoint (uAtom e)

/-- (a) the co-finite point is a Stone point. -/
def T_BT_2_1_whole_stmt {Ω : Type} [DecidableEq Ω] : Prop :=
  IsStonePoint (uInf (Ω := Ω))

/-- (b) no atom is the co-finite point. -/
def T_BT_2_1_whole_ne_atom_stmt {Ω : Type} [DecidableEq Ω] (e : Ω) : Prop :=
  uInf (Ω := Ω) ≠ uAtom e

/-- (b) pointwise form: the two points differ on a concrete event. -/
def T_BT_2_1_atom_ne_whole_stmt {Ω : Type} [DecidableEq Ω] (e : Ω) : Prop :=
  ∃ b, uInf (Ω := Ω) b ≠ uAtom e b

/-- (c) a Stone point that is positive on some finite event is the atom of a
unique quantum. -/
def T_BT_2_1_recovery_stmt {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) : Prop :=
  IsStonePoint u → (∃ a, finite a ∧ u a = A2.one) →
    ExistsUnique (fun e => ∀ b, u b = uAtom e b)

/-- (d) a Stone point that vanishes on every finite event is the co-finite
point. -/
def T_BT_2_1_void_stmt {Ω : Type} [DecidableEq Ω] (u : BoundedEvent Ω → A2.Bit) : Prop :=
  IsStonePoint u → (∀ a, finite a → u a = A2.zero) → ∀ b, u b = uInf b

-- ---------------------------------------------------------------------------
-- D.BT.2.2 — Dedekind reals as lower sets of rational shares
-- ---------------------------------------------------------------------------

/-- A real number is a lower set of rational shares.  The carrier stores no
proof: the five cut conditions are the named predicates below. -/
structure Cut where
  L : RatV3 → Prop

/-- The predicate respects the cross-product equality of the shares. -/
def respects (c : Cut) : Prop := ∀ p q, qEq p q → (c.L p ↔ c.L q)

/-- Some share is below the cut. -/
def nonempty (c : Cut) : Prop := ∃ q, c.L q

/-- The cut has a rational upper bound. -/
def bounded (c : Cut) : Prop := ∃ q, ∀ r, c.L r → qLt r q

/-- Downward closure of the lower set. -/
def downward (c : Cut) : Prop := ∀ q r, c.L q → qLt r q → c.L r

/-- The cut has no greatest element. -/
def no_max (c : Cut) : Prop := ∀ q, c.L q → ∃ r, c.L r ∧ qLt q r

/-- The five cut conditions, all at once. -/
def IsCut (c : Cut) : Prop := respects c ∧ nonempty c ∧ bounded c ∧ downward c ∧ no_max c

/-- r is a rational upper bound of the cut. -/
def upper (c : Cut) (r : RatV3) : Prop := ∀ s, c.L s → qLt s r

/-- Locatedness: for p < q, either p is below the cut or q is above it. -/
def Located (c : Cut) : Prop := ∀ p q, qLt p q → c.L p ∨ ¬ c.L q

/-- A located cut: the five cut conditions together with locatedness.  This is the
carrier on which the constructive order and sign decisions are available, and it is
the carrier of every statement that has to decide a sign. -/
def IsReal (c : Cut) : Prop := IsCut c ∧ Located c

/-- The rational r as a cut. -/
@[reducible] def ofRat (r : RatV3) : Cut := ⟨fun q => qLt q r⟩

/-- The zero cut. -/
@[reducible] def zero : Cut := ofRat qZero

/-- The unit cut. -/
@[reducible] def one : Cut := ofRat qOne

/-- Equality of cuts: the lower sets agree pointwise. -/
def cEq (a b : Cut) : Prop := ∀ q, a.L q ↔ b.L q

/-- Order on cuts: inclusion of the lower sets. -/
def cLe (a b : Cut) : Prop := ∀ q, a.L q → b.L q

/-- Strict order on cuts: b has an element that a does not have. -/
def cLt (a b : Cut) : Prop := ∃ q, b.L q ∧ ¬ a.L q

/-- Sum of cuts: the sums of the shares, as a lower set. -/
def cAdd (a b : Cut) : Cut := ⟨fun q => ∃ x y, a.L x ∧ b.L y ∧ qLt q (qAdd x y)⟩

/-- Negation of a cut: the negated upper bounds, as a lower set. -/
def cNeg (a : Cut) : Cut := ⟨fun q => ∃ r, upper a r ∧ qLt q (qNeg r)⟩

/-- Difference of cuts. -/
def cSub (a b : Cut) : Cut := cAdd a (cNeg b)

/-- The positive part of a cut: its elements above zero, together with all
strictly negative shares. -/
def cPosPart (a : Cut) : Cut :=
  ⟨fun q => (∃ x, a.L x ∧ qLt qZero x ∧ qLt q x) ∨ qLt q qZero⟩

/-- Product of two cuts in the non-negative quadrant: the representative shares are
strictly positive on both sides, so the product is bounded above by the product of
the upper bounds.  The share below zero is carried explicitly, so the cut stays a
lower set even when neither side has a positive element. -/
def cMulNonneg (a b : Cut) : Cut :=
  ⟨fun q => qLt q qZero ∨
    ∃ x y, a.L x ∧ b.L y ∧ qLt qZero x ∧ qLt qZero y ∧ qLt q (qMul x y)⟩

/-- Product of cuts by the four-quadrant positive-part decomposition: no sign of
a cut-level proposition is ever decided. -/
def cMul (a b : Cut) : Cut :=
  cAdd (cMulNonneg (cPosPart a) (cPosPart b))
    (cAdd (cNeg (cMulNonneg (cPosPart a) (cPosPart (cNeg b))))
      (cAdd (cNeg (cMulNonneg (cPosPart (cNeg a)) (cPosPart b)))
        (cMulNonneg (cPosPart (cNeg a)) (cPosPart (cNeg b)))))

/-- The larger of two cuts. -/
def cMax (a b : Cut) : Cut := ⟨fun q => a.L q ∨ b.L q⟩

/-- The supremum of a family of cuts: the union of the lower sets. -/
def cSup (A : Cut → Prop) : Cut := ⟨fun q => ∃ c, A c ∧ c.L q⟩

-- behavioral checks of the cut order (definitional)

example : ¬ (zero.L qZero) := by decide

example : ¬ (zero.L qOne) := by decide

example : (ofRat qOne).L qZero := by decide

example : (ofRat qOne).L (qNeg qOne) := by decide

example : ¬ (ofRat qOne).L qOne := by decide

-- ---------------------------------------------------------------------------
-- T.BT.2.2 — the cut conditions are preserved and the cuts form an ordered ring
-- ---------------------------------------------------------------------------

def T_BT_2_2_ofRat_respects_stmt (r : RatV3) : Prop := respects (ofRat r)

def T_BT_2_2_ofRat_nonempty_stmt (r : RatV3) : Prop := nonempty (ofRat r)

def T_BT_2_2_ofRat_bounded_stmt (r : RatV3) : Prop := bounded (ofRat r)

def T_BT_2_2_ofRat_downward_stmt (r : RatV3) : Prop := downward (ofRat r)

def T_BT_2_2_ofRat_no_max_stmt (r : RatV3) : Prop := no_max (ofRat r)

def T_BT_2_2_ofRat_isCut_stmt (r : RatV3) : Prop := IsCut (ofRat r)

def T_BT_2_2_cAdd_respects_stmt (a b : Cut) : Prop := respects a → respects b → respects (cAdd a b)

def T_BT_2_2_cAdd_nonempty_stmt (a b : Cut) : Prop := nonempty a → nonempty b → nonempty (cAdd a b)

def T_BT_2_2_cAdd_bounded_stmt (a b : Cut) : Prop := bounded a → bounded b → bounded (cAdd a b)

def T_BT_2_2_cAdd_downward_stmt (a b : Cut) : Prop := downward a → downward b → downward (cAdd a b)

def T_BT_2_2_cAdd_no_max_stmt (a b : Cut) : Prop := no_max a → no_max b → no_max (cAdd a b)

def T_BT_2_2_cAdd_isCut_stmt (a b : Cut) : Prop := IsCut a → IsCut b → IsCut (cAdd a b)

def T_BT_2_2_cNeg_respects_stmt (a : Cut) : Prop := respects (cNeg a)

def T_BT_2_2_cNeg_nonempty_stmt (a : Cut) : Prop := bounded a → nonempty (cNeg a)

def T_BT_2_2_cNeg_bounded_stmt (a : Cut) : Prop := nonempty a → bounded (cNeg a)

def T_BT_2_2_cNeg_downward_stmt (a : Cut) : Prop := downward (cNeg a)

def T_BT_2_2_cNeg_no_max_stmt (a : Cut) : Prop := no_max (cNeg a)

def T_BT_2_2_cNeg_isCut_stmt (a : Cut) : Prop := IsCut a → IsCut (cNeg a)

def T_BT_2_2_cMul_respects_stmt (a b : Cut) : Prop := respects a → respects b → respects (cMul a b)

def T_BT_2_2_cMul_nonempty_stmt (a b : Cut) : Prop := IsCut a → IsCut b → nonempty (cMul a b)

def T_BT_2_2_cMul_bounded_stmt (a b : Cut) : Prop := IsCut a → IsCut b → bounded (cMul a b)

def T_BT_2_2_cMul_downward_stmt (a b : Cut) : Prop := downward (cMul a b)

def T_BT_2_2_cMul_no_max_stmt (a b : Cut) : Prop := IsCut a → IsCut b → no_max (cMul a b)

def T_BT_2_2_cMul_isCut_stmt (a b : Cut) : Prop := IsCut a → IsCut b → IsCut (cMul a b)

def T_BT_2_2_cEq_refl_stmt (a : Cut) : Prop := cEq a a

def T_BT_2_2_cEq_symm_stmt (a b : Cut) : Prop := cEq a b → cEq b a

def T_BT_2_2_cEq_trans_stmt (a b c : Cut) : Prop := cEq a b → cEq b c → cEq a c

def T_BT_2_2_cLe_refl_stmt (a : Cut) : Prop := cLe a a

def T_BT_2_2_cLe_trans_stmt (a b c : Cut) : Prop := cLe a b → cLe b c → cLe a c

def T_BT_2_2_cLe_iff_of_cEq_stmt (a a' b b' : Cut) : Prop :=
  cEq a a' → cEq b b' → (cLe a b ↔ cLe a' b')

def T_BT_2_2_cAdd_comm_stmt (a b : Cut) : Prop := cEq (cAdd a b) (cAdd b a)

def T_BT_2_2_cAdd_assoc_stmt (a b c : Cut) : Prop :=
  cEq (cAdd (cAdd a b) c) (cAdd a (cAdd b c))

def T_BT_2_2_cAdd_zero_stmt (a : Cut) : Prop := IsCut a → cEq (cAdd a zero) a

def T_BT_2_2_cAdd_neg_le_stmt (a : Cut) : Prop := cLe (cAdd a (cNeg a)) zero

def T_BT_2_2_cAdd_neg_stmt (a : Cut) : Prop :=
  IsReal a → cEq (cAdd a (cNeg a)) zero

def T_BT_2_2_cMul_comm_stmt (a b : Cut) : Prop := cEq (cMul a b) (cMul b a)

def T_BT_2_2_cMul_assoc_stmt (a b c : Cut) : Prop :=
  IsReal a → IsReal b → IsReal c → cEq (cMul (cMul a b) c) (cMul a (cMul b c))

def T_BT_2_2_cMul_one_stmt (a : Cut) : Prop := IsReal a → cEq (cMul a one) a

def T_BT_2_2_cMul_zero_stmt (a : Cut) : Prop := IsCut a → cEq (cMul a zero) zero

def T_BT_2_2_ofRat_zero_stmt : Prop := cEq (ofRat qZero) zero

def T_BT_2_2_ofRat_one_stmt : Prop := cEq (ofRat qOne) one

def T_BT_2_2_ofRat_add_stmt (p q : RatV3) : Prop :=
  cEq (ofRat (qAdd p q)) (cAdd (ofRat p) (ofRat q))

def T_BT_2_2_ofRat_neg_stmt (p : RatV3) : Prop :=
  cEq (ofRat (qNeg p)) (cNeg (ofRat p))

def T_BT_2_2_ofRat_sub_stmt (p q : RatV3) : Prop :=
  cEq (ofRat (qSub p q)) (cSub (ofRat p) (ofRat q))

def T_BT_2_2_ofRat_mul_stmt (p q : RatV3) : Prop :=
  cEq (ofRat (qMul p q)) (cMul (ofRat p) (ofRat q))

def T_BT_2_2_ofRat_lt_stmt (p q : RatV3) : Prop := qLt p q → cLt (ofRat p) (ofRat q)

def T_BT_2_2_ofRat_le_stmt (p q : RatV3) : Prop := qLe p q → cLe (ofRat p) (ofRat q)

def T_BT_2_2_ofRat_inj_stmt (p q : RatV3) : Prop := cEq (ofRat p) (ofRat q) → qEq p q

def T_BT_2_2_cSup_isCut_stmt (A : Cut → Prop) : Prop :=
  (∃ c, A c) → (∀ c, A c → IsCut c) →
    (∃ b, IsCut b ∧ ∀ c, A c → cLe c b) → IsCut (cSup A)

def T_BT_2_2_cSup_upper_stmt (A : Cut → Prop) : Prop := ∀ c, A c → cLe c (cSup A)

def T_BT_2_2_cSup_least_stmt (A : Cut → Prop) (b : Cut) : Prop :=
  (∀ c, A c → cLe c b) → cLe (cSup A) b

def T_BT_2_2_cSup_unique_stmt (A : Cut → Prop) (b : Cut) : Prop :=
  IsCut b → (∀ c, A c → cLe c b) → (∀ b', (∀ c, A c → cLe c b') → cLe b b') →
    cEq (cSup A) b

-- ---------------------------------------------------------------------------
-- D.BT.2.3 — chiral complex numbers over the cuts
-- ---------------------------------------------------------------------------

/-- A complex number is a pair of cuts. -/
structure ComplexV3 where
  re : Cut
  im : Cut

/-- Equality of complex numbers: componentwise cut equality. -/
def cpxEq (z w : ComplexV3) : Prop := cEq z.re w.re ∧ cEq z.im w.im

/-- The complex zero. -/
def cpxZero : ComplexV3 := ⟨zero, zero⟩

/-- The complex unit. -/
def cpxOne : ComplexV3 := ⟨ofRat qOne, zero⟩

/-- The imaginary unit. -/
def iUnit : ComplexV3 := ⟨zero, ofRat qOne⟩

/-- The imaginary unit, under the name used in the algebra. -/
def cpxI : ComplexV3 := iUnit

/-- Componentwise addition. -/
def cpxAdd (z w : ComplexV3) : ComplexV3 := ⟨cAdd z.re w.re, cAdd z.im w.im⟩

/-- Componentwise negation. -/
def cpxNeg (z : ComplexV3) : ComplexV3 := ⟨cNeg z.re, cNeg z.im⟩

/-- Componentwise subtraction. -/
def cpxSub (z w : ComplexV3) : ComplexV3 := ⟨cSub z.re w.re, cSub z.im w.im⟩

/-- The schoolbook multiplication of the two-dimensional algebra. -/
def cpxMul (z w : ComplexV3) : ComplexV3 :=
  ⟨cSub (cMul z.re w.re) (cMul z.im w.im), cAdd (cMul z.re w.im) (cMul z.im w.re)⟩

/-- The conjugation: the imaginary share changes chirality. -/
def conj (z : ComplexV3) : ComplexV3 := ⟨z.re, cNeg z.im⟩

/-- The norm square: the sum of the squared components. -/
def normSq (z : ComplexV3) : Cut := cAdd (cMul z.re z.re) (cMul z.im z.im)

/-- The real share r as a complex number. -/
def ofReal (r : RatV3) : ComplexV3 := ⟨ofRat r, zero⟩

/-- A self-map is a ring homomorphism of the two-dimensional algebra: additive,
multiplicative, unital and compatible with cut equality. -/
def IsCpxRingHom (φ : ComplexV3 → ComplexV3) : Prop :=
  (∀ z w, cpxEq (φ (cpxAdd z w)) (cpxAdd (φ z) (φ w))) ∧
    (∀ z w, cpxEq (φ (cpxMul z w)) (cpxMul (φ z) (φ w))) ∧
    cpxEq (φ cpxOne) cpxOne ∧
    (∀ z w, cpxEq z w → cpxEq (φ z) (φ w))

/-- The self-map fixes the real line. -/
def FixesReals (φ : ComplexV3 → ComplexV3) : Prop := ∀ r, cpxEq (φ (ofReal r)) (ofReal r)

/-- A complex number whose two components are located reals.  Every statement of
the chirality block is stated on this carrier: it is the constructive complex
number, and it is where a sign can be decided. -/
def IsComplex (z : ComplexV3) : Prop := IsReal z.re ∧ IsReal z.im

-- behavioral checks of the complex arithmetic (definitional)

example : cpxEq cpxZero cpxZero := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

example : (cpxMul iUnit iUnit).re = cSub (cMul zero zero) (cMul (ofRat qOne) (ofRat qOne)) := rfl

example : (conj (ofReal qOne)).re = ofRat qOne := rfl

example : (conj (ofReal qOne)).im = cNeg zero := rfl

-- ---------------------------------------------------------------------------
-- T.BT.2.3 — chirality
-- ---------------------------------------------------------------------------

/-- (i) the imaginary unit squares to minus the unit. -/
def T_BT_2_3_i_sq_stmt : Prop := cpxEq (cpxMul iUnit iUnit) (cpxNeg cpxOne)

/-- (ii) the conjugation is involutive. -/
def T_BT_2_3_conj_involutive_stmt (z : ComplexV3) : Prop :=
  IsComplex z → cpxEq (conj (conj z)) z

/-- (ii) the conjugation is additive. -/
def T_BT_2_3_conj_add_stmt (z w : ComplexV3) : Prop :=
  IsComplex z → IsComplex w → cpxEq (conj (cpxAdd z w)) (cpxAdd (conj z) (conj w))

/-- (ii) the conjugation is multiplicative. -/
def T_BT_2_3_conj_mul_stmt (z w : ComplexV3) : Prop :=
  IsComplex z → IsComplex w → cpxEq (conj (cpxMul z w)) (cpxMul (conj z) (conj w))

/-- (ii) the conjugation fixes the real line. -/
def T_BT_2_3_conj_fixes_reals_stmt (r : RatV3) : Prop :=
  cpxEq (conj (ofReal r)) (ofReal r)

/-- (iii) the chirality dichotomy: a unital ring self-map of the located complex
numbers that fixes the real line sends the imaginary unit to a square root of
minus one, and that root is one of the two chiralities.  Locatedness of the image
is exactly what makes the sign decidable: the real and imaginary equations
a² − b² ≈ −1 and 2ab ≈ 0 give b² ≥ 1, and locatedness splits (1/2, 3/4) and
(−3/4, −1/2), so b > 1/2 or b ≤ −1/2, which forces a ≈ 0 and then b ≈ ±1. -/
def T_BT_2_3_chirality_stmt : Prop :=
  ∀ φ, IsCpxRingHom φ → FixesReals φ → IsComplex (φ iUnit) →
    cpxEq (cpxMul (φ iUnit) (φ iUnit)) (cpxNeg cpxOne) ∧
      (cpxEq (φ iUnit) iUnit ∨ cpxEq (φ iUnit) (cpxNeg iUnit))

/-- (v) the sign character of A.2 lands on conjugation-fixed real units. -/
def T_BT_2_3_sign_char_stmt (b : A2.Bit) : Prop :=
  cpxEq (conj (ofReal (qOfInt (A2.sigma b)))) (ofReal (qOfInt (A2.sigma b))) ∧
    cEq (normSq (ofReal (qOfInt (A2.sigma b)))) (ofRat qOne)

/-- (v, companion) the norm square is blind to the chirality. -/
def T_BT_2_3_normsq_conj_stmt (z : ComplexV3) : Prop :=
  IsComplex z → cEq (normSq (conj z)) (normSq z)

end Qubiticks
