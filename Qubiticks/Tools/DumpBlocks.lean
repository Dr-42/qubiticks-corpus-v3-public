import Lean

/-!
Qubiticks v3 — kernel block extractor with a precedence-aware Expr-to-Typst
math printer (no string mangling, no outer parentheses on propositions).
-/

open Lean

namespace DumpBlocks

/-! ---------- text helpers ---------- -/

def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

def trimWs (s : String) : String :=
  let l := s.toList
  let l := l.dropWhile isWs
  String.ofList (l.reverse.dropWhile isWs).reverse

def nameFromString (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.str n c) Name.anonymous

def shortName (s : String) : String := (s.splitOn ".").getLast!

def collectSourceFiles : IO (Array System.FilePath) := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "find Qubiticks -name '*.lean' | sort"] }
  let lines := (trimWs out.stdout).splitOn "\n" |>.filter (fun s => !s.isEmpty)
  return lines.toArray.map (fun s => System.mkFilePath [s])

structure Block where
  id : String
  title : String
  kind : String
  card : String
  stmt : String
  /-- textbook type line: the signatures the block introduces, e.g. "+, · : ℚ × ℚ → ℚ" -/
  typeLine : String
  /-- the defining equations themselves, e.g. "ℝ := { L ⊂ ℚ : respects(L) ∧ ... }" -/
  sem : String
  /-- the exact block dependencies, e.g. "A.1, A.3, D.BT.1.1" -/
  basis : String
  math : String
  phys : String
  /-- one conceptual proof step per line, each formatted "step | [cite, ...]" -/
  proof : Array String
  decls : Array String

def parseFile (path : System.FilePath) : IO (Array Block) := do
  let content ← IO.FS.readFile path
  let mut blocks : Array Block := #[]
  let mut cur : Option Block := none
  for line0 in content.splitOn "\n" do
    let line := trimWs line0
    if line.startsWith "@block" then
      if let some b := cur then blocks := blocks.push b
      let parts := (trimWs (line.drop 6).toString).splitOn "|"
      let get (i : Nat) := if i < parts.length then trimWs parts[i]! else ""
      cur := some { id := get 0, title := get 1, kind := get 2, card := get 3,
                    stmt := "", typeLine := "", sem := "", basis := "",
                    math := "", phys := "", proof := #[], decls := #[] }
    else if let some b := cur then
      if line.startsWith "@stmt" then cur := some { b with stmt := trimWs (line.drop 5).toString }
      else if line.startsWith "@type" then cur := some { b with typeLine := trimWs (line.drop 5).toString }
      -- "@semantics" is 10 characters wide: dropping 13 silently ate the first
      -- three characters of every semantics card (the v3-11 SEMANTICS clipping:
      -- "(a Delta b)(x)" arrived as "b)(x)").  Keep this in step with the tag.
      else if line.startsWith "@semantics" then cur := some { b with sem := trimWs (line.drop 10).toString }
      else if line.startsWith "@basis" then cur := some { b with basis := trimWs (line.drop 6).toString }
      else if line.startsWith "@math" then cur := some { b with math := trimWs (line.drop 5).toString }
      else if line.startsWith "@phys" then cur := some { b with phys := trimWs (line.drop 5).toString }
      else if line.startsWith "@proof" then cur := some { b with proof := b.proof.push (trimWs (line.drop 6).toString) }
      else if line.startsWith "@decl" then cur := some { b with decls := b.decls.push (trimWs (line.drop 5).toString) }
  if let some b := cur then blocks := blocks.push b
  return blocks

/-! ---------- expression helpers ---------- -/

partial def spine : Expr → Expr × Array Expr
  | .app f a => let (h, args) := spine f; (h, args.push a)
  | e => (e, #[])

partial def headName (e : Expr) : Option Name :=
  match e with
  | .const n _ => some n
  | .app f _ => headName f
  | .mdata _ b => headName b
  | _ => none

partial def collectConsts (e : Expr) (acc : Array Name) : Array Name :=
  match e with
  | .const n _ => acc.push n
  | .app f a => collectConsts a (collectConsts f acc)
  | .lam _ t b _ => collectConsts b (collectConsts t acc)
  | .forallE _ t b _ => collectConsts b (collectConsts t acc)
  | .letE _ t v b _ => collectConsts b (collectConsts v (collectConsts t acc))
  | .mdata _ b => collectConsts b acc
  | .proj _ _ b => collectConsts b acc
  | _ => acc

def dedupStr (xs : Array String) : Array String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

def stripPrefixes (s : String) : String :=
  let s := s.replace "Qubiticks.A2." ""
  let s := s.replace "Qubiticks.Witness." ""
  let s := s.replace "Qubiticks.Tools." ""
  let s := s.replace "Qubiticks." ""
  s.replace "Witness." ""

def knownAtom : String → Option String
  | "Nat" => some "tau"
  | "Int" => some "ZZ"
  | "Bool" => some "BB"
  | "Bit" => some "BB"
  | "Type" => some "bb(U)"
  | "Prop" => some "bb(P)"
  | "Bool.true" => some "1"
  | "Bool.false" => some "0"
  | "true" => some "1"
  | "false" => some "0"
  | "zero" => some "0"
  | "one" => some "1"
  | "List" => some "bb(L)"
  | "C_q" => some "C_q"
  | "allTables" => some "frak(A)"
  | "table" => some "frak(T)"
  | "codeOf" => some "frak(c)"
  | "Universe" => some "frak(U)"
  | "Ledger" => some "frak(L)"
  | "FirstRegistration" => some "frak(F)"
  | "OpenTop" => some "frak(O)"
  | "LedgerModel" => some "frak(M)"
  | "Future" => some "oo_(frak(L))"
  | "TotalLedger" => some "frak(T)_(frak(L))"
  | "FutureTotal" => some "frak(F)_(frak(L))"
  -- T.BT.1b — rational shares and flows
  | "RatV3" => some "bb(Q)"
  | "qZero" => some "0"
  | "qOne" => some "1"
  | "qTwo" => some "2"
  | "qHalf" => some "1/2"
  | "qOfInt" => some "iota"
  | "Flow" => some "frak(F)"
  | "unitW2" => some "w_2"
  | "unitFlowTwo" => some "frak(U)_2"
  | "Flow_two_inhabited" => some "frak(F)_2"
  | "RatV3_two_shares" => some "frak(Q)_2"
  | "RatV3_inv_two" => some "frak(Q)_inv"
  | "topChain" => some "top"
  | "botChain" => some "bot"
  | "chainEdge" => some "\"chain\""
  | "diamondW" => some "frak(D)"
  | "pathW" => some "frak(P)"
  | "natOut" => some "\"out\"_ZZ"
  | "natIn" => some "in_ZZ"
  | "natBalance" => some "beta_ZZ"
  | "NatDiamond" => some "frak(D)_ZZ"
  | "outFlow" => some "\"out\""
  | "inFlow" => some "in"
  | "balance" => some "beta"
  | "flowEquiv" => some "tilde"
  | "disjointSupport" => some "\"disjoint\""
  -- T.BT.2 — bounded events, cuts, chiral complex numbers
  | "BoundedEvent" => some "frak(E)"
  | "eventEmpty" => some "emptyset"
  | "eventWhole" => some "cal(K)"
  | "listSymmDiff" => some "bDelta"
  | "listInter" => some "bSect"
  | "finite" => some "\"finite\""
  | "uAtom" => some "frak(u)"
  | "uInf" => some "frak(u)_oo"
  | "IsStonePoint" => some "cal(S)"
  | "Cut" => some "bb(R)"
  | "respects" => some "cal(R)"
  | "nonempty" => some "cal(N)"
  | "bounded" => some "cal(B)"
  | "downward" => some "cal(D)"
  | "no_max" => some "cal(M)"
  | "IsCut" => some "cal(C)"
  | "upper" => some "cal(U)"
  | "Located" => some "cal(L)"
  | "IsReal" => some "cal(Q)"
  | "ofRat" => some "iota"
  | "cPosPart" => some "plus"
  | "cMulNonneg" => some "dot_0"
  | "cMax" => some "max"
  | "cSup" => some "sup"
  | "ComplexV3" => some "bb(C)"
  | "cpxZero" => some "0"
  | "cpxOne" => some "1"
  | "iUnit" => some "i"
  | "cpxI" => some "i"
  | "conj" => some "^*"
  | "normSq" => some "|.|^2"
  | "ofReal" => some "iota"
  | "IsCpxRingHom" => some "cal(H)"
  | "FixesReals" => some "cal(F)"
  | "IsComplex" => some "cal(X)"
  -- structure fields, as projection constants
  | "RatV3.num" => some "n"
  | "RatV3.den" => some "d"
  | "RatV3.den_pos" => some "0 < d"
  | "Flow.w" => some "w"
  | "Flow.w_nonneg" => some "w+"
  | "Flow.rank" => some "rho"
  | "Flow.acyclic" => some "rho+"
  | "Flow.source" => some "s"
  | "Flow.sink" => some "t"
  | "Flow.src_ne_sink" => some "s != t"
  | "Flow.balanced" => some "beta"
  | "Flow.displace_source" => some "diff_s"
  | "Flow.displace_sink" => some "diff_t"
  | "BoundedEvent.cofinite" => some "c"
  | "BoundedEvent.support" => some "S"
  | "BoundedEvent.mk" => some "(c, S)"
  -- bare occurrences of core names, so that a partially applied operator never
  -- reaches the book as a quoted English identifier
  | "Eq" => some "="
  | "Iff" => some "<=>"
  | "Not" => some "not"
  | "And" => some "and"
  | "Or" => some "or"
  | "Exists" => some "exists"
  | "ExistsUnique" => some "exists!"
  | "Fin" => some "[.]"
  | "Prod" => some "times"
  | "Subtype" => some "{ }"
  | "Membership.mem" => some "in"
  | "List.get" => some "[.]"
  | "GetElem.getElem" => some "[.]"
  | "List.length" => some "|.|"
  | "Nonempty" => some "exists"
  | "Classical.choice" => some "?"
  | "List.nil" => some "[]"
  | "List.cons" => some "::"
  | "Decidable.decide" => some "[dec]"
  | "Nat.cast" | "NatCast.natCast" => some "?"
  | "Int.natAbs" => some "|.|"
  | "List.sum" => some "sum"
  | "List.map" => some "<.>"
  | "List.finRange" => some "[.]"
  | "Witness.LA" | "LA" => some "frak(L)_A"
  | "Witness.LB" | "LB" => some "frak(L)_B"
  | "Cut.L" => some "L"
  | "ComplexV3.re" => some "x"
  | "ComplexV3.im" => some "y"
  | _ => none

def atomOr (nm : String) : String :=
  match knownAtom nm with
  | some a => a
  | none => "\"" ++ nm ++ "\""

/-- Split a name into (stem, trailing digits), e.g. M12 -> (M, 12). -/
def splitTrail (s : String) : String × String :=
  let rec go : List Char → List Char → List Char × List Char
    | [], acc => ([], acc)
    | c :: r, acc => if c.isDigit then go r (c :: acc) else ((c :: r).reverse, acc)
  let (revStem, revDig) := go s.toList.reverse []
  (String.ofList revStem.reverse, String.ofList revDig)

/-- Binder / parameter name: a single glyph stays a symbol (Ω), trailing
digits become a subscript (M1 -> M_1), anything else is set upright. -/
-- The field symbol of a structure projection.  Never the raw Lean field name.
def projAtom (sn : String) (idx : Nat) : String :=
  match sn, idx with
  | "Qubiticks.RatV3", 0 => "n"
  | "Qubiticks.RatV3", 1 => "d"
  | "Qubiticks.RatV3", 2 => "0 < d"
  | "Qubiticks.Flow", 0 => "w"
  | "Qubiticks.Flow", 1 => "w+"
  | "Qubiticks.Flow", 2 => "rho"
  | "Qubiticks.Flow", 3 => "rho+"
  | "Qubiticks.Flow", 4 => "s"
  | "Qubiticks.Flow", 5 => "t"
  | "Qubiticks.Flow", 6 => "s != t"
  | "Qubiticks.Flow", 7 => "beta"
  | "Qubiticks.Flow", 8 => "diff_s"
  | "Qubiticks.Flow", 9 => "diff_t"
  | "Qubiticks.BoundedEvent", 0 => "c"
  | "Qubiticks.BoundedEvent", 1 => "S"
  | "Qubiticks.Cut", 0 => "L"
  | "Qubiticks.ComplexV3", 0 => "x"
  | "Qubiticks.ComplexV3", 1 => "y"
  | _, _ => "\"" ++ shortName sn ++ "\""

def nameAtom (s : String) : String :=
  if s.toList.length == 1 then s
  else
    -- a binder with a multi-letter internal name is displayed as a single glyph:
    -- the first letter of its stem, with a trailing digit as a subscript.  No
    -- English identifier ever reaches a math block.
    let (stem, dig) := splitTrail s
    let sym := match stem.toList with
      | c :: _ => String.ofList [c]
      | [] => "?"
    if dig.isEmpty then sym else sym ++ "_" ++ dig

/-! ---------- precedence-aware printer ---------- -/
-- p: 0 atom, 1 application, 2 unary, 3 power, 4 product, 5 sum, 6 relation,
--    7 and/or, 8 arrow

structure R where
  s : String
  p : Nat
deriving Inhabited

def R.atom (s : String) : R := ⟨s, 0⟩
def R.wrap (ctx : Nat) (r : R) : String := if r.p > ctx then "(" ++ r.s ++ ")" else r.s

def rel (a : R) (sym : String) (b : R) : R := ⟨R.wrap 6 a ++ " " ++ sym ++ " " ++ R.wrap 6 b, 6⟩
def conj (a : R) (sym : String) (b : R) : R := ⟨R.wrap 7 a ++ " " ++ sym ++ " " ++ R.wrap 7 b, 7⟩
-- implication is right-associative, so a same-precedence LEFT operand is
-- parenthesised: (A -> B) -> C must not print as A -> B -> C
def arrow (a : R) (b : R) : R :=
  let l := if a.p >= 8 then "(" ++ a.s ++ ")" else a.s
  ⟨l ++ " -> " ++ b.s, 8⟩
def nul (sym : String) (a : R) : R := ⟨sym ++ R.wrap 2 a, 2⟩
def bin (a : R) (sym : String) (b : R) (p : Nat) : R := ⟨R.wrap p a ++ " " ++ sym ++ " " ++ R.wrap p b, p⟩
-- non-associative infix: an operand of the same precedence is parenthesised
def binNA (a : R) (sym : String) (b : R) (p : Nat) : R :=
  let w (r : R) := if r.p >= p then "(" ++ r.s ++ ")" else r.s
  ⟨w a ++ " " ++ sym ++ " " ++ w b, p⟩
def pow (a : R) (b : R) : R := ⟨R.wrap 3 a ++ "^(" ++ b.s ++ ")", 3⟩
def appl (f : String) (args : Array R) : R :=
  if args.isEmpty then R.atom f
  else ⟨f ++ "(" ++ String.intercalate ", " (args.toList.map (fun a => a.s)) ++ ")", 1⟩

/-- Apply an already-rendered term to further arguments: allTables[i] p. -/
def appR (f : R) (args : Array R) : R :=
  if args.isEmpty then f
  else ⟨f.s ++ "(" ++ String.intercalate ", " (args.toList.map (fun a => a.s)) ++ ")", 1⟩

partial def render (env : Environment) (strip : Bool) (ctx : Array (String × Bool))
    (e : Expr) : R :=
  let r := render env strip ctx
  match e with
  | .bvar i => if i < ctx.size then R.atom ctx[i]!.1 else R.atom "?"
  | .const n _ => R.atom (atomOr (stripPrefixes n.toString))
  | .sort lvl => match lvl with
                 | .zero => R.atom "bb(P)"
                 | _ => R.atom "bb(U)"
  | .lit (.natVal v) => R.atom (toString v)
  | .lit (.strVal _) => R.atom "?"
  | .mdata _ b => r b
  | .proj sn idx _ =>
      match sn.toString, idx with
      | _, _ => R.atom (projAtom sn.toString idx)
  | .forallE n t b bi =>
      -- only a default (explicit) binder reads as an implication: an implicit or
      -- instance binder is a technicality and is dropped from the displayed type
      let isImpl := bi == BinderInfo.default && (n.isAnonymous || !b.hasLooseBVar 0)
      let carrier := match t with | .bvar _ => true | _ => false
      let implicitBinder := bi != BinderInfo.default
      let elide := strip && carrier
      let nm := if n.isAnonymous then "_" else n.toString
      let ctx' := #[(nameAtom nm, elide)] ++ ctx
      if isImpl then arrow (render env strip ctx t) (render env strip ctx' b)
      else if strip then render env strip ctx' b
      else if implicitBinder then render env strip ctx' b
      else
        -- merge a run of explicit dependent binders: forall t, forall x, ... -> forall t x, ...
        let rec chain (ctx : Array (String × Bool)) (names : Array String) (e : Expr) : Array String × R :=
          match e with
          | .forallE n2 t2 b2 bi2 =>
              let car2 := match t2 with | .bvar _ => true | _ => false
              if !n2.isAnonymous && b2.hasLooseBVar 0 && !(bi2 != BinderInfo.default) then
                chain (#[(nameAtom n2.toString, strip && car2)] ++ ctx)
                      (names.push (nameAtom n2.toString)) b2
              else (names, render env strip ctx e)
          | _ => (names, render env strip ctx e)
        let (names, body) := chain ctx' #[nameAtom nm] b
        ⟨"forall" ++ "#h(0.14em)" ++ String.intercalate "#h(0.17em)" names.toList ++ ", " ++ body.s, 9⟩
  | .lam n _ b _ =>
      let nm := if n.isAnonymous then "_" else n.toString
      render env strip (#[(nameAtom nm, false)] ++ ctx) b
  | .letE n _ _ b _ =>
      let nm := if n.isAnonymous then "_" else n.toString
      render env strip (#[(nameAtom nm, false)] ++ ctx) b
  | .app _ _ =>
      let (h, args) := spine e
      let droppedLast (as : Array Expr) : Array Expr :=
        if as.size > 0 then
          match as[as.size - 1]! with
          | .bvar i => if i < ctx.size && ctx[i]!.2 then as.pop else as
          | _ => as
        else as
      let explicitOf (n : Name) (as : Array Expr) : Array Expr :=
        let flags := match env.find? n with
          | some ci =>
              let rec go (t : Expr) (acc : Array Bool) : Array Bool :=
                match t with
                | .forallE _ _ bd bi => go bd (acc.push (bi == BinderInfo.default))
                | _ => acc
              go ci.type #[]
          | none => #[]
        let rec pick (i : Nat) (acc : Array Expr) : Array Expr :=
          if i >= as.size then acc
          else
            let isExpl := if i < flags.size then flags[i]! else true
            pick (i + 1) (if isExpl then acc.push as[i]! else acc)
        droppedLast (pick 0 #[])
      let joinArgs (as : Array Expr) : Array R := as.map (fun a => r a)
      let lamOf (t : Expr) : Option (String × Expr × Expr) :=
        match t with
        | .lam n' ty bd _ => some ((if n'.isAnonymous then "_" else n'.toString), ty, bd)
        | _ => none
      match h with
      | .const n _ =>
          let sm := stripPrefixes n.toString
          let ea := explicitOf n args
          let two (sym : String) : R :=
            if ea.size >= 2 then binNA (r ea[0]!) sym (r ea[1]!) 6 else R.atom (atomOr sm)
          let setop (sym : String) : R :=
            if ea.size >= 2 then binNA (r ea[0]!) sym (r ea[1]!) 5 else R.atom sym
          match sm with
          | "symmDiff" => setop "bDelta"
          | "inter" => setop "bSect"
          | "union" => setop "bUnion"
          | "xorBit" => setop "bOplus"
          | "subset" => if ea.size >= 2 then binNA (r ea[0]!) "bSubset" (r ea[1]!) 6 else R.atom "bSubset"
          | "Eq" | "beq" => two "="
          | "Ne" | "bne" => two "!="
          | "And" | "Bool.and" | "band" => conj (if ea.size >= 2 then r ea[0]! else R.atom "?") "and"
                                              (if ea.size >= 2 then r ea[1]! else R.atom "?")
          | "Or" | "Bool.or" | "bor" => conj (if ea.size >= 2 then r ea[0]! else R.atom "?") "or"
                                             (if ea.size >= 2 then r ea[1]! else R.atom "?")
          | "Iff" => if ea.size >= 2 then bin (r ea[0]!) "<=>" (r ea[1]!) 7 else R.atom "<=>"
          | "Not" | "Bool.not" => if ea.size >= 1 then nul "not " (r ea[0]!) else R.atom "not"
          | "LE.le" => two "<="
          | "LT.lt" => two "<"
          | "GE.ge" => two ">="
          | "GT.gt" => two ">"
          | "HAdd.hAdd" | "Nat.add" => if ea.size >= 2 then bin (r ea[0]!) "+" (r ea[1]!) 5 else R.atom "+"
          | "HMul.hMul" | "Nat.mul" => if ea.size >= 2 then bin (r ea[0]!) "dot" (r ea[1]!) 4 else R.atom "dot"
          | "HSub.hSub" | "Nat.sub" => if ea.size >= 2 then bin (r ea[0]!) "-" (r ea[1]!) 5 else R.atom "-"
          | "HDiv.hDiv" | "Nat.div" => if ea.size >= 2 then bin (r ea[0]!) "/" (r ea[1]!) 4 else R.atom "/"
          | "HMod.hMod" | "Nat.mod" => if ea.size >= 2 then bin (r ea[0]!) "mod" (r ea[1]!) 4 else R.atom "mod"
          | "HPow.hPow" | "Nat.pow" => if ea.size >= 2 then pow (r ea[0]!) (r ea[1]!) else R.atom "^"
          | "Nat.succ" => if ea.size >= 1 then bin (r ea[0]!) "+" (R.atom "1") 5 else R.atom "tau"
          | "OfNat.ofNat" =>
              let rec firstNat (i : Nat) : String :=
                if i >= args.size then "0"
                else match args[i]! with
                     | .lit (.natVal v) => toString v
                     | _ => firstNat (i + 1)
              R.atom (firstNat 0)
          | "Neg.neg" | "Int.neg" => if ea.size >= 1 then nul "-" (r ea[ea.size - 1]!) else R.atom "-"
          | "Int.ofNat" => if ea.size >= 1 then r ea[ea.size - 1]! else R.atom "?"
          | "Int.negSucc" => if ea.size >= 1 then nul "-" (bin (r ea[ea.size - 1]!) "+" (R.atom "1") 5) else R.atom "-"
          | "Prod" => if ea.size >= 2 then bin (r ea[0]!) "times" (r ea[1]!) 4 else R.atom "times"
          | "Prod.mk" =>
              if ea.size >= 2 then ⟨"(" ++ (r ea[0]!).s ++ ", " ++ (r ea[1]!).s ++ ")", 0⟩
              else R.atom "Prod"
          | "LedgerModel.Ω" | "LedgerModel.Omega" => R.atom "Omega"
          | "Ledger.L" | "Ledger.R" | "Universe.K" =>
              let base := match sm with
                | "Ledger.L" => "frak(L)"
                | "Ledger.R" => "cal(R)"
                | _ => "cal(K)"
              let rest := (ea.toList.drop 1).toArray
              appl base (joinArgs rest)
          | "empty" => R.atom "emptyset"
          | "Future" => if ea.isEmpty then R.atom "oo_(frak(L))"
                        else appl "oo_(frak(L))" #[r ea[ea.size - 1]!]
          | "FutureTotal" => if ea.isEmpty then R.atom "oo_(frak(L))"
                             else rel (r ea[ea.size - 1]!) "in" (R.atom "oo_(frak(L))")
          | "TotalLedger" => if ea.isEmpty then R.atom "frak(L)"
                             else rel (r ea[ea.size - 1]!) "in" (R.atom "frak(L)")
          | "Nonempty" => if ea.isEmpty then R.atom "Nonempty"
                          else ⟨"exists" ++ "#h(0.14em)" ++ "M : " ++ (r ea[ea.size - 1]!).s, 9⟩
          | "List.length" => if ea.size >= 1 then R.atom ("|" ++ (r ea[0]!).s ++ "|") else R.atom "|.@|"
          | "Membership.mem" => if ea.size >= 2 then rel (r ea[1]!) "in" (r ea[0]!) else R.atom "in"
          | "GetElem.getElem" =>
              if ea.size >= 2 then
                let base := R.atom ((r ea[0]!).s ++ "[" ++ (r ea[1]!).s ++ "]")
                -- ea[2] is the membership proof, which must never reach the book
                appR base ((ea.toList.drop 3).toArray.map (fun a => r a))
              else R.atom "[]"
          | "List.get" =>
              if ea.size >= 2 then
                let base := R.atom ((r ea[0]!).s ++ "[" ++ (r ea[1]!).s ++ "]")
                appR base ((ea.toList.drop 2).toArray.map (fun a => r a))
              else R.atom "[]"
          | "Fin" => if ea.size >= 1 then R.atom ("[" ++ (r ea[0]!).s ++ "]") else R.atom "bb(N)"
          | "S_Xi" => appl "S_Xi" (joinArgs ea)
          | "D_tau" => appl "D_tau" (joinArgs ea)
          | "O" => appl "O" (joinArgs ea)
          | "C_q" => R.atom "C_q"
          | "sigma" => appl "sigma" (joinArgs ea)
          | "summand" => appl "s" (joinArgs ea)
          | "Exists" | "ExistsUnique" =>
              let label := (if sm == "Exists" then "exists" else "exists!") ++ "#h(0.14em)"
              let target := if ea.isEmpty then none else lamOf ea[ea.size - 1]!
              match target with
              | some (nm', ty, bd) =>
                  ⟨label ++ nameAtom nm' ++ " : " ++ R.wrap 8 (render env strip ctx ty) ++ ", " ++
                     (render env strip (#[(nameAtom nm', false)] ++ ctx) bd).s, 9⟩
              | none => R.atom label
          | "Subtype" =>
              let target := if ea.isEmpty then none else lamOf ea[ea.size - 1]!
              match target with
              | some (nm', ty, bd) =>
                  R.atom ("{ " ++ nameAtom nm' ++ " : " ++ R.wrap 8 (render env strip ctx ty) ++
                          " mid " ++ (render env strip (#[(nameAtom nm', false)] ++ ctx) bd).s ++ " }")
              | none => R.atom "{ }"
          | "qEq" | "cEq" | "cpxEq" => two "approx"
          | "qLt" | "cLt" => two "<"
          | "qLe" | "cLe" => two "<="
          | "qAdd" | "cAdd" | "cpxAdd" => two "+"
          | "qMul" | "cMul" | "cpxMul" => two "dot"
          | "qSub" | "cSub" | "cpxSub" => two "-"
          | "qNeg" | "cNeg" | "cpxNeg" =>
              if ea.size >= 1 then ⟨"-" ++ R.wrap 2 (r ea[ea.size - 1]!), 2⟩ else R.atom "-"
          | "qInv" =>
              if ea.size >= 1 then ⟨R.wrap 3 (r ea[0]!) ++ "^(-1)", 3⟩ else R.atom "^(-1)"
          | "conj" =>
              if ea.size >= 1 then ⟨(r ea[ea.size - 1]!).s ++ "^*", 1⟩ else R.atom "^*"
          | "normSq" =>
              if ea.size >= 1 then ⟨"|" ++ (r ea[ea.size - 1]!).s ++ "|^2", 3⟩ else R.atom "|.|^2"
          | "boundary" => appl "partial" (joinArgs ea)
          -- coercions are implicit in the mathematics
          | "Nat.cast" | "NatCast.natCast" => if ea.size >= 1 then r ea[ea.size - 1]! else R.atom "?"
          -- a conditional value, and the technical projections of a subtype
          | "ite" | "dite" =>
              if ea.size >= 3 then
                ⟨"(" ++ (r ea[ea.size - 3]!).s ++ " ? " ++ (r ea[ea.size - 2]!).s ++ " : " ++
                  (r ea[ea.size - 1]!).s ++ ")", 0⟩
              else R.atom "?"
          | "Subtype.val" => if ea.size >= 1 then r ea[ea.size - 1]! else R.atom "?"
          | "Int.natAbs" => if ea.size >= 1 then ⟨"|" ++ (r ea[ea.size - 1]!).s ++ "|", 1⟩ else R.atom "|.|"
          | "List.sum" => if ea.size >= 1 then ⟨"sum(" ++ (r ea[ea.size - 1]!).s ++ ")", 1⟩ else R.atom "sum"
          | "List.map" =>
              if ea.size >= 2 then ⟨(r ea[ea.size - 2]!).s ++ "⟨" ++ (r ea[ea.size - 1]!).s ++ "⟩", 1⟩
              else R.atom "<.>"
          | "List.finRange" => if ea.size >= 1 then ⟨"[" ++ (r ea[ea.size - 1]!).s ++ "]", 1⟩ else R.atom "[.]"
          | "Witness.LA" | "LA" => R.atom "frak(L)_A"
          | "Witness.LB" | "LB" => R.atom "frak(L)_B"
          | "Prod.fst" => R.atom ".1"
          | "Prod.snd" => R.atom ".2"
          | "Decidable.isTrue" | "Decidable.isFalse" => R.atom "?"
          | "flowJoin" => two "compose"
          | "flowEquiv" => two "tilde"
          | "uAtom" =>
              if ea.size >= 2 then
                ⟨"frak(u)_" ++ (r ea[ea.size - 2]!).s ++ "(" ++ (r ea[ea.size - 1]!).s ++ ")", 1⟩
              else if ea.size == 1 then ⟨"frak(u)_" ++ (r ea[0]!).s, 1⟩
              else R.atom "frak(u)"
          | "uInf" =>
              if ea.isEmpty then R.atom "frak(u)_oo" else appl "frak(u)_oo" (joinArgs ea)
          | "BoundedEvent.mk" =>
              if ea.size >= 2 then ⟨"(" ++ (r ea[ea.size - 2]!).s ++ ", " ++ (r ea[ea.size - 1]!).s ++ ")", 0⟩
              else R.atom "(c, S)"
          | "List.nil" => R.atom "[]"
          | "List.cons" =>
              if ea.size >= 2 then ⟨"[" ++ (r ea[ea.size - 2]!).s ++ "]" ++ (r ea[ea.size - 1]!).s, 1⟩
              else R.atom "[]"
          | "Decidable.decide" =>
              if ea.size >= 1 then ⟨"[" ++ (r ea[ea.size - 1]!).s ++ "]", 0⟩ else R.atom "[dec]"
          | "mem" => if ea.size >= 2 then rel (r ea[ea.size - 1]!) "in" (r ea[0]!) else R.atom "in"
          | "evSymmDiff" | "listSymmDiff" => setop "bDelta"
          | "evInter" | "listInter" => setop "bSect"
          | "edgeCount" => if ea.isEmpty then R.atom "|L|" else appl "|L|" (joinArgs ea)
          | "RatV3.num" | "RatV3.den" | "RatV3.den_pos"
          | "Flow.w" | "Flow.w_nonneg" | "Flow.rank" | "Flow.acyclic" | "Flow.source"
          | "Flow.sink" | "Flow.src_ne_sink" | "Flow.balanced" | "Flow.displace_source"
          | "Flow.displace_sink" | "BoundedEvent.cofinite" | "BoundedEvent.support"
          | "Cut.L" | "ComplexV3.re" | "ComplexV3.im" =>
              let g := match sm with
                | "RatV3.num" => "n"
                | "RatV3.den" => "d"
                | "RatV3.den_pos" => "0 < d"
                | "Flow.w" => "w"
                | "Flow.w_nonneg" => "w+"
                | "Flow.rank" => "rho"
                | "Flow.acyclic" => "rho+"
                | "Flow.source" => "s"
                | "Flow.sink" => "t"
                | "Flow.src_ne_sink" => "s != t"
                | "Flow.balanced" => "beta"
                | "Flow.displace_source" => "\"partial\"_s"
                | "Flow.displace_sink" => "\"partial\"_t"
                | "BoundedEvent.cofinite" => "c"
                | "BoundedEvent.support" => "S"
                | "Cut.L" => "L"
                | "ComplexV3.re" => "x"
                | _ => "y"
              if ea.size >= 1 then
                match ea[ea.size - 1]! with
                | .bvar _ => R.atom g
                | _ => appl g (joinArgs ea)
              else R.atom g
          | _ => if ea.isEmpty then R.atom (atomOr sm) else appl (atomOr sm) (joinArgs ea)
      | .proj sn idx _ =>
          let base := projAtom sn.toString idx
          let as := droppedLast args
          if as.size >= 2 then appl base #[(r as[as.size - 1]!)] else R.atom base
      | .bvar i =>
          let nm := if i < ctx.size then ctx[i]!.1 else "?"
          let as := droppedLast args
          if as.isEmpty then R.atom nm else appl nm (joinArgs as)
      | _ => r h
  | _ => R.atom "?"

/-! ---------- declarations -> JSON ---------- -/

def constValue? : ConstantInfo → Option Expr
  | .defnInfo dv => some dv.value
  | .thmInfo tv => some tv.value
  | .opaqueInfo ov => some ov.value
  | _ => none

def isStmtName (n : Name) : Bool := n.toString.endsWith "_stmt"

partial def expandStmt (env : Environment) (e : Expr) : Expr :=
  match e with
  | .const n ls =>
      if isStmtName n then
        match env.find? n with
        | some ci => (match constValue? ci with
                      | some v => v.instantiateLevelParams ci.levelParams ls
                      | none => e)
        | none => e
      else e
  | .app f a => .app (expandStmt env f) (expandStmt env a)
  | .lam n t b bi => .lam n (expandStmt env t) (expandStmt env b) bi
  | .forallE n t b bi => .forallE n (expandStmt env t) (expandStmt env b) bi
  | .letE n t v b nd => .letE n (expandStmt env t) (expandStmt env v) (expandStmt env b) nd
  | .mdata d b => .mdata d (expandStmt env b)
  | .proj s i b => .proj s i (expandStmt env b)
  | _ => e

partial def betaReduceE (e : Expr) : Expr :=
  match e with
  | .app f a =>
      let f' := betaReduceE f
      let a' := betaReduceE a
      match f' with
      | .lam _ _ b _ => betaReduceE (b.instantiate1 a')
      | _ => .app f' a'
  | .lam n t b bi => .lam n (betaReduceE t) (betaReduceE b) bi
  | .forallE n t b bi => .forallE n (betaReduceE t) (betaReduceE b) bi
  | .letE n t v b nd => .letE n (betaReduceE t) (betaReduceE v) (betaReduceE b) nd
  | .mdata d b => .mdata d (betaReduceE b)
  | .proj s i b => .proj s i (betaReduceE b)
  | _ => e

def looksProp (t : Expr) : Bool :=
  let s := match headName t with
    | some n => stripPrefixes n.toString
    | none => ""
  s == "Eq" || s == "Ne" || s == "And" || s == "Or" || s == "Iff" || s == "Not"
    || s == "Exists" || s == "ExistsUnique" || s == "subset" || s == "LE.le"
    || s == "LT.lt" || s == "FutureTotal" || s == "TotalLedger" || s == "Membership.mem"
    || s == "Nonempty"
    -- the tier's own predicates: a milestone stated through cEq/cLe/cpxEq/qEq/... is a
    -- mathematical step of the tier and must be extracted like an equation
    || s == "cEq" || s == "cLe" || s == "cLt" || s == "cpxEq"
    || s == "qEq" || s == "qLt" || s == "qLe"
    || s == "IsCut" || s == "IsReal" || s == "IsComplex" || s == "Located"
    || s == "respects" || s == "nonempty" || s == "bounded" || s == "downward" || s == "no_max"
    || s == "IsStonePoint" || s == "IsCpxRingHom" || s == "FixesReals" || s == "finite"
    || (match t with | .forallE _ _ b _ => looksProp b | _ => false)

/-- A.1 infrastructure constants that are not listed in a block's @decl lines. -/
def infraOwner : String → Option String
  | "symmDiff" | "inter" | "union" | "empty" | "subset" | "ExistsUnique" => some "A.1"
  | _ => none

def ownerBlock (owner : Array (String × String)) (n : Name) : Option String :=
  let s := n.toString
  match infraOwner (stripPrefixes s) with
  | some b => some b
  | none => (owner.find? (fun p => p.1 == s)).map (fun p => p.2)

def citesOf (owner : Array (String × String)) (selfId : String) (e : Expr) : Array String :=
  let cs := collectConsts e #[]
  dedupStr (cs.foldl (fun acc c =>
    match ownerBlock owner c with
    | some b => if b == selfId then acc else acc.push b
    | none => acc) #[])

partial def milestones (env : Environment) (owner : Array (String × String)) (selfId : String)
    (ctx : Array (String × Bool)) (e : Expr) (acc : Array Json) : Array Json :=
  let r := render env true ctx
  match e with
  | .letE n t v b _ =>
      let tExp := betaReduceE (expandStmt env t)
      let acc := if looksProp tExp then
        let cites := dedupStr (citesOf owner selfId tExp ++ citesOf owner selfId v)
        let cites := if cites.isEmpty then #[if selfId == "" then "def" else "def"] else cites
        acc.push (Json.mkObj [("name", Json.str (n.toString)),
                              ("typst", Json.str (r tExp).s),
                              ("cites", Json.arr (cites.map Json.str))])
      else acc
      let nm := if n.isAnonymous then "_" else n.toString
      let ctx' := #[(nameAtom nm, false)] ++ ctx
      milestones env owner selfId ctx' b (milestones env owner selfId ctx v acc)
  | .app f a => milestones env owner selfId ctx a (milestones env owner selfId ctx f acc)
  | .lam n t b _ =>
      let nm := if n.isAnonymous then "_" else n.toString
      let elide := match t with | .bvar _ => true | _ => false
      milestones env owner selfId (#[(nameAtom nm, elide)] ++ ctx) b (milestones env owner selfId ctx t acc)
  | .forallE n t b _ =>
      let nm := if n.isAnonymous then "_" else n.toString
      let elide := match t with | .bvar _ => true | _ => false
      milestones env owner selfId (#[(nameAtom nm, elide)] ++ ctx) b (milestones env owner selfId ctx t acc)
  | .mdata _ b => milestones env owner selfId ctx b acc
  | .proj _ _ b => milestones env owner selfId ctx b acc
  | _ => acc

-- The axiom footprint of a declaration, computed against a loaded environment.
def collectAxiomsIO (env : Environment) (n : Name) : IO (Array Name) := do
  let act : CoreM (Array Name) := Lean.collectAxioms n
  let (axs, _) ← act.toIO { fileName := "dump_blocks", fileMap := default } { env := env }
  return axs

-- Pretty-print an expression against a dynamically loaded corpus environment.
def ppStr (env : Environment) (e : Expr) (w : Nat) : IO String := do
  let act : CoreM Format := Lean.Meta.MetaM.run' (Lean.PrettyPrinter.ppExpr e)
  let (f, _) ← act.toIO { fileName := "dump_blocks", fileMap := default } { env := env }
  return Std.Format.pretty f w

/-- The symbol a declaration is printed as.  No math block in the book ever
contains an English word: every entity carries a glyph.  A name that reaches no
math block still has to answer, so the fallback keeps its own spelling. -/
def declGlyph (full : String) : String :=
  match stripPrefixes full with
  | "Universe" => "frak(U)"
  | "Universe.K" => "cal(K)"
  | "Universe.K_whole" => "cal(K)_top"
  | "Ledger" => "frak(L)"
  | "Ledger.L" => "frak(L)"
  | "Ledger.R" => "cal(R)"
  | "Ledger.L0" => "frak(L)_0"
  | "Ledger.step" => "frak(d)"
  | "Future" => "oo_(frak(L))"
  | "FirstRegistration" => "frak(F)"
  | "FirstRegistration.unique_first" => "frak(u)"
  | "TotalLedger" => "frak(T)_(frak(L))"
  | "FutureTotal" => "frak(F)_(frak(L))"
  | "OpenTop" => "frak(O)"
  | "OpenTop.open_top" => "frak(o)"
  | "LedgerModel" => "frak(M)"
  | "LedgerModel.Ω" => "Omega"
  | "LedgerModel.world" => "frak(w)"
  | "LedgerModel.ledger" => "frak(L)"
  | "LedgerModel.firstReg" => "frak(r)"
  | "LedgerModel.top" => "frak(t)"
  | "Bit" => "BB"
  | "zero" => "0"
  | "one" => "1"
  | "xorBit" => "bOplus"
  | "sigma" => "sigma_mu"
  | "BridgeCap" => "frak(B)"
  | "summand" => "frak(s)"
  | "S_Xi" => "S_Xi"
  | "C_q" => "C_q"
  | "table" => "frak(T)"
  | "allTables" => "frak(A)"
  | "D_tau" => "D_tau"
  | "O" => "O"
  | "RatV3" => "bb(Q)"
  | "RatV3.num" => "n"
  | "RatV3.den" => "d"
  | "RatV3.den_pos" => "0 < d"
  | "qZero" => "0"
  | "qOne" => "1"
  | "qTwo" => "2"
  | "qHalf" => "1/2"
  | "qOfInt" => "iota"
  | "qEq" => "approx"
  | "qLt" => "<"
  | "qLe" => "<="
  | "qAdd" => "+"
  | "qNeg" => "-"
  | "qSub" => "-"
  | "qMul" => "dot"
  | "qInv" => "\"inv\""
  | "outFlow" => "\"out\""
  | "inFlow" => "in"
  | "balance" => "beta"
  | "boundary" => "partial"
  | "flowEquiv" => "tilde"
  | "edgeCount" => "|L|"
  | "disjointSupport" => "\"disjoint\""
  | "flowJoin" => "compose"
  | "Flow" => "frak(F)"
  | "Flow.w" => "w"
  | "Flow.w_nonneg" => "w+"
  | "Flow.rank" => "rho"
  | "Flow.acyclic" => "rho+"
  | "Flow.source" => "s"
  | "Flow.sink" => "t"
  | "Flow.src_ne_sink" => "s != t"
  | "Flow.balanced" => "beta"
  | "Flow.displace_source" => "\"partial\"_s"
  | "Flow.displace_sink" => "\"partial\"_t"
  | "topChain" => "top"
  | "botChain" => "bot"
  | "chainEdge" => "\"chain\""
  | "diamondW" => "frak(D)"
  | "pathW" => "frak(P)"
  | "natOut" => "\"out\"_ZZ"
  | "natIn" => "in_ZZ"
  | "natBalance" => "beta_ZZ"
  | "NatDiamond" => "frak(D)_ZZ"
  | "unitW2" => "w_2"
  | "unitFlowTwo" => "frak(U)_2"
  | "Flow_two_inhabited" => "frak(F)_2"
  | "RatV3_two_shares" => "frak(Q)_2"
  | "RatV3_inv_two" => "frak(Q)_inv"
  | "BoundedEvent" => "frak(E)"
  | "BoundedEvent.cofinite" => "c"
  | "BoundedEvent.support" => "S"
  | "mem" => "in"
  | "eventEmpty" => "emptyset"
  | "eventWhole" => "cal(K)"
  | "listSymmDiff" => "bDelta"
  | "listInter" => "bSect"
  | "evSymmDiff" => "bDelta"
  | "evInter" => "bSect"
  | "finite" => "\"finite\""
  | "uAtom" => "frak(u)"
  | "uInf" => "frak(u)_oo"
  | "IsStonePoint" => "cal(S)"
  | "Cut" => "bb(R)"
  | "Cut.L" => "L"
  | "respects" => "cal(R)"
  | "nonempty" => "cal(N)"
  | "bounded" => "cal(B)"
  | "downward" => "cal(D)"
  | "no_max" => "cal(M)"
  | "IsCut" => "cal(C)"
  | "upper" => "cal(U)"
  | "Located" => "cal(L)"
  | "IsReal" => "cal(Q)"
  | "ofRat" => "iota"
  | "cEq" => "approx"
  | "cLe" => "<="
  | "cLt" => "<"
  | "cAdd" => "+"
  | "cNeg" => "-"
  | "cSub" => "-"
  | "cPosPart" => "plus"
  | "cMulNonneg" => "dot_0"
  | "cMul" => "dot"
  | "cMax" => "max"
  | "cSup" => "sup"
  | "ComplexV3" => "bb(C)"
  | "ComplexV3.re" => "x"
  | "ComplexV3.im" => "y"
  | "cpxEq" => "approx"
  | "cpxZero" => "0"
  | "cpxOne" => "1"
  | "iUnit" => "i"
  | "cpxI" => "i"
  | "cpxAdd" => "+"
  | "cpxNeg" => "-"
  | "cpxSub" => "-"
  | "cpxMul" => "dot"
  | "conj" => "\"conj\""
  | "normSq" => "|.|^2"
  | "ofReal" => "iota"
  | "IsCpxRingHom" => "cal(H)"
  | "FixesReals" => "cal(F)"
  | "IsComplex" => "cal(X)"
  | "bt3Ratio" => "n/d"
  | "bt3Fact" => "k !"
  | "bt3Fact_pos" => "0 < k !"
  | "bt3Pow2" => "2^k"
  | "bt3Pow2_pos" => "0 < 2^k"
  | "bt3Pow4" => "4^k"
  | "bt3Pow4_pos" => "0 < 4^k"
  | "bt3AltSign" => "(-1)^j"
  | "bt3InvFact" => "1/k !"
  | "bt3TermLn2" => "1/(k dot.c 2^k)"
  | "bt3TermLn3" => "1/((2k+1) dot.c 4^k)"
  | "bt3TermE" => "1/k !"
  | "log2Cut" => "log_2"
  | "eSum" => "sum_(k=0)^n 1/k !"
  | "ln2Sum" => "sum_(k=1)^n 1/(k dot.c 2^k)"
  | "ln3Sum" => "sum_(k=0)^n 1/((2k+1) dot.c 4^k)"
  | "eCut" => "e"
  | "ln2Cut" => "ln 2"
  | "ln3Cut" => "ln 3"
  | "bt3ThetaSqPow" => "theta^(2j)"
  | "bt3CosTerm" => "(-1)^j theta^(2j)/(2j) !"
  | "bt3SinTerm" => "(-1)^j theta^(2j+1)/(2j+1) !"
  | "cosSum" => "C_n(theta)"
  | "sinSum" => "S_n(theta)"
  | "cosRatCut" => "cos_s"
  | "sinRatCut" => "sin_s"
  | "cutPos" => "op(\"pos\")"
  | "piHalfCut" => "pi_(op(\"half\"))"
  | "piCut" => "pi"
  | "cosCut" => "cos"
  | "sinCut" => "sin"
  | "expI" => "e^(i theta)"
  | "expRat" => "e^(i q)"
  | "InWindow" => "op(\"win\")"
  | "GaussianRat" => "bb(Q)[i]"
  | "gRe" => "op(\"Re\")"
  | "gIm" => "op(\"Im\")"
  | "gEq" => "approx"
  | "gZero" => "0"
  | "gOne" => "1"
  | "gI" => "i"
  | "qThree" => "3"
  | "qFour" => "4"
  | "qThird" => "1/3"
  | "qQuarter" => "1/4"
  | "qSixteenth" => "1/16"
  | "gHalf" => "1/2"
  | "gThird" => "1/3"
  | "gQuarter" => "1/4"
  | "gSixteenth" => "1/16"
  | "gOfRat" => "iota"
  | "gAdd" => "+"
  | "gNeg" => "-"
  | "gSub" => "-"
  | "gMul" => "dot.c"
  | "gConj" => "op(\"conj\")"
  | "gEmbed" => "iota"
  | "H_q" => "H_q"
  | "H_pq" => "H_(p q)"
  | "GMat" => "op(\"Mat\")"
  | "Mat4" => "op(\"Mat\")(4)"
  | "Mat2" => "op(\"Mat\")(2)"
  | "mZero" => "0"
  | "mOne" => "1"
  | "I2" => "I_2"
  | "I4" => "I_4"
  | "mAdd" => "+"
  | "mNeg" => "-"
  | "mSub" => "-"
  | "mScale" => "dot.c"
  | "mMul" => "dot.c"
  | "mSum" => "sum"
  | "mTranspose" => "X^T"
  | "dagger" => "op(\"dagger\")"
  | "mTr" => "op(\"Tr\")"
  | "mComm" => "op(\"comm\")"
  | "mEq" => "approx"
  | "mHerm" => "op(\"Herm\")"
  | "tr4" => "op(\"Tr\")"
  | "comm4" => "op(\"comm\")"
  | "IsHerm4" => "op(\"Herm\")"
  | "IsHerm2" => "op(\"Herm\")"
  | "IsDiag4" => "op(\"diag\")"
  | "sigma0" => "sigma_0"
  | "sigma1" => "sigma_1"
  | "sigma2" => "sigma_2"
  | "sigma3" => "sigma_3"
  | "ki4" => "x"
  | "kj4" => "y"
  | "kron" => "op(\"kron\")"
  | "P" => "P_(mu nu)"
  | "qTwist4" => "tau"
  | "dlt" => "delta"
  | "diagIdx" => "d"
  | "pComb" => "op(\"comb\")"
  | "dComb" => "op(\"dcomb\")"
  | "pairDim" => "op(\"dim\")"
  | "diagDim" => "op(\"dim\")(op(\"diag\"))"
  | "S_mat" => "S"
  | "S_op" => "op(\"S\")"
  | "twist2" => "op(\"twist\")"
  | "T_op" => "op(\"T\")"
  | "eta" => "eta"
  | "etaShare" => "eta_(mu nu)"
  | "PiR" => "Pi_R"
  | "PiV" => "Pi_V"
  | "pV" => "p_V"
  | "rho_circ" => "rho_\"circ\""
  | "pauliTerms" => "P_(mu nu) rho P_(mu nu)"
  | "twirl4" => "op(\"twirl\")"
  | "IsBitEntry" => "op(\"bit\")"
  | "IsBitState" => "op(\"bit state\")"
  | "IncommensurableLog2Three" => "2^n != 3^k"
  | _ => "\"" ++ shortName full ++ "\""

/-- Named record header for a structure: 𝔘(Ω), 𝔏(Ω, 𝒦). -/
def structHeader (_env : Environment) (name : Name) (t : Expr) : String :=
  let paramAtom (nm : String) : String :=
    match nm with
    | "K" => "cal(K)"
    | "L" => "frak(L)"
    | "R" => "cal(R)"
    | _ => nameAtom nm
  let rec peel (t : Expr) (acc : Array String) : Array String :=
    match t with
    | .forallE n _ b _ =>
        peel b (acc.push (paramAtom (if n.isAnonymous then "_" else n.toString)))
    | _ => acc
  let ps := peel t #[]
  if ps.isEmpty then declGlyph name.toString
  else declGlyph name.toString ++ "(" ++ String.intercalate ", " ps.toList ++ ")"

partial def renderField (env : Environment) (structName : Name) (ctx : Array (String × Bool))
    (t : Expr) : String :=
  match t with
  | .forallE n ty b bi =>
      let isSelf := match headName ty with
        | some cn => cn.toString == structName.toString
        | none => false
      let implicitParam := bi != BinderInfo.default
      if isSelf || implicitParam then
        let nm := if n.isAnonymous then "_" else n.toString
        renderField env structName (#[(nameAtom nm, false)] ++ ctx) b
      else (render env false ctx t).s
  | _ => (render env false ctx t).s

def declJson (env : Environment) (d : String) (owner : Array (String × String)) (selfId : String) : IO Json := do
  let name := nameFromString d
  let some ci := env.find? name
    | throw (IO.userError s!"DumpBlocks: @decl {d} is declared but not in the kernel environment")
  let axs ← collectAxiomsIO env name
  let mut kind := "def"
  let mut tyExpr := ci.type
  let mut valStr := ""
  let mut header := ""
  let mut fields : Array Json := #[]
  let mut steps : Array Json := #[]
  match ci with
  | .thmInfo _ =>
      kind := "theorem"
      tyExpr := betaReduceE (expandStmt env ci.type)
      match constValue? ci with
      | some v => steps := milestones env owner selfId #[] v #[]
      | none => pure ()
  | .defnInfo di =>
      kind := "def"
      valStr ← ppStr env di.value 260
  | .inductInfo _ =>
      if Lean.isStructure env name then
        kind := "structure"
        header := structHeader env name ci.type
        for f in Lean.getStructureFields env name do
          let full := nameFromString (name.toString ++ "." ++ f.toString)
          match env.find? full with
          | some fc =>
              let ft ← ppStr env fc.type 260
              let bodyTy := renderField env name #[] fc.type
              fields := fields.push (Json.mkObj [
                ("name", Json.str full.toString),
                ("glyph", Json.str (declGlyph full.toString)),
                ("typst", Json.str bodyTy),
                ("type", Json.str ft)])
          | none => pure ()
      else
        kind := "inductive"
  | _ => kind := "other"
  let tyStr ← ppStr env tyExpr 400
  let deps := citesOf owner selfId tyExpr
  let stepCount := steps.size
  return Json.mkObj [
    ("name", Json.str d),
    ("glyph", Json.str (declGlyph d)),
    ("kind", Json.str kind),
    ("header", Json.str header),
    ("typst", Json.str (render env (kind == "theorem") #[] (betaReduceE tyExpr)).s),
    ("type", Json.str tyStr),
    ("value", Json.str valStr),
    ("axioms", Json.arr (axs.map (fun a => Json.str a.toString))),
    ("fields", Json.arr fields),
    ("steps", Json.arr steps),
    ("deps", Json.arr (deps.map Json.str)),
    ("nsteps", Json.num stepCount)
  ]

def blockJson (b : Block) (ds : Array Json) : Json :=
  Json.mkObj [ ("id", Json.str b.id), ("title", Json.str b.title),
               ("kind", Json.str b.kind), ("card", Json.str b.card),
               ("stmt", Json.str b.stmt), ("type_line", Json.str b.typeLine),
               ("semantics", Json.str b.sem), ("basis", Json.str b.basis),
               ("math", Json.str b.math), ("phys", Json.str b.phys),
               ("proof", Json.arr (b.proof.map Json.str)),
               ("declarations", Json.arr ds) ]

-- Regenerate the ledger from the *dynamically loaded* corpus environment.  This
-- runs in IO, not at elaboration time, so editing a proof or a spec no longer
-- re-elaborates or relinks the extractor: `lake build dump_blocks` is a no-op
-- unless this file itself changes.
def regenerate (env : Environment) : IO Unit := do
  let files ← collectSourceFiles
  let mut blocks : Array Block := #[]
  for path in files do
    blocks := blocks ++ (← parseFile path)
  if blocks.isEmpty then throw (IO.userError "DumpBlocks: no @block entries found")
  let mut owner : Array (String × String) := #[]
  for b in blocks do
    for d in b.decls do
      owner := owner.push (d, b.id)
  let mut blocksJson : Array Json := #[]
  let mut declared := 0
  for b in blocks do
    let mut ds : Array Json := #[]
    for d in b.decls do
      if isStmtName (nameFromString d) then
        throw (IO.userError s!"DumpBlocks: {d} is an internal *_stmt wrapper and may not be listed as a block declaration")
      ds := ds.push (← declJson env d owner b.id)
      declared := declared + 1
    blocksJson := blocksJson.push (blockJson b ds)
  let payload := Json.mkObj [ ("generated_by", Json.str "Qubiticks.Tools.DumpBlocks"),
                             ("blocks", Json.arr blocksJson) ]
  IO.FS.createDirAll (System.mkFilePath ["build"])
  IO.FS.writeFile (System.mkFilePath ["build", "verified_blocks.json"]) (Json.pretty payload)
  IO.println s!"DumpBlocks: {blocks.size} blocks, {declared} declarations -> build/verified_blocks.json"

end DumpBlocks

-- The extractor as an executable: report the census of the ledger that the
-- elaboration above has just written, and refuse a missing one.  Freshness is
-- enforced by tools/check_all.sh step 4, which touches this module when any
-- source under Qubiticks/ is newer than the ledger and then rebuilds it (a
-- recursive mtime walk cannot be written here: `partial` is banned in Qubiticks/
-- and a directory recursion is not structurally terminating).

open DumpBlocks in
def main : IO Unit := do
  -- load the compiled corpus at runtime: the .olean search path comes from the
  -- toolchain, then Qubiticks and everything it imports is loaded dynamically.
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Qubiticks }] {}
  DumpBlocks.regenerate env
  let ledger : System.FilePath := "build/verified_blocks.json"
  unless ← ledger.pathExists do
    IO.eprintln "dump_blocks: build/verified_blocks.json is missing; run `lake build Qubiticks.Tools.DumpBlocks`"
    IO.Process.exit 1
  let json ← IO.FS.readFile ledger
  let blocks := (json.splitOn "\"id\":").length - 1
  let decls := (json.splitOn "\"kind\":").length - 1
  let stmts := (json.splitOn "\"stmt\":").length - 1
  if blocks == 0 || decls == 0 then
    IO.eprintln "dump_blocks: the ledger carries no blocks or no declarations"
    IO.Process.exit 1
  IO.println s!"dump_blocks: {blocks} blocks, {decls} declarations, {stmts} statement cards audited from {ledger}"
