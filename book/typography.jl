#!/usr/bin/env julia
# typography.jl — the presentation layer of the monograph.
#
# Two jobs, both purely cosmetic; no statement is altered:
#
#   mname(n)   a Lean short name -> typst math
#              C_q -> C subscript q, K_whole -> K with an upright subscript,
#              L0 -> L_0, single glyphs such as Ω stay symbols.
#
#   prose(s)   an ASCII @math / @phys annotation -> typst markup, with the
#              formulas and identifiers set as math and file/identifier names
#              set as code.
#
# The annotation text is frozen inside the locked specs and is written in plain
# ASCII, so the conversion is a dictionary: PHRASES first (they may contain
# spaces), then WORDS (single tokens).  prose() refuses to run on text that
# contains an identifier or a caret it has no rule for, so a future prose edit
# fails the build loudly instead of printing raw ASCII into the book.

const D = string(Char(36))

mathmt(s) = D * s * D
codespan(s) = "#text(font: \"DejaVu Sans Mono\", size: 0.86em, style: \"normal\", top-edge: \"cap-height\", bottom-edge: \"baseline\")[" * s * "]"
refmark(s) = "#text(style: \"normal\", fill: navy, size: 0.95em)[" * s * "]"

# ---- name -> math ------------------------------------------------------

const GREEK = Dict(
    "alpha" => "alpha", "beta" => "beta", "gamma" => "gamma", "delta" => "delta",
    "Delta" => "Delta", "epsilon" => "epsilon", "zeta" => "zeta", "eta" => "eta",
    "theta" => "theta", "kappa" => "kappa", "lambda" => "lambda", "mu" => "mu",
    "nu" => "nu", "xi" => "xi", "pi" => "pi", "rho" => "rho", "sigma" => "sigma",
    "tau" => "tau", "phi" => "phi", "chi" => "chi", "psi" => "psi", "omega" => "omega",
    "Omega" => "Omega", "Xi" => "Xi", "Sigma" => "Sigma", "Delta2" => "Delta",
)

# upper-case single glyphs with a typst symbol name
const GLYPH = Dict("Ω" => "Omega", "Δ" => "Delta", "Σ" => "Sigma", "τ" => "tau", "σ" => "sigma")

function nametok(p)
    isempty(p) && return p
    length(p) == 1 && return get(GLYPH, p, p)
    haskey(GREEK, p) && return GREEK[p]
    all(isdigit, p) && return p
    return "\"" * p * "\""
end

# A declaration is displayed as its glyph (the extractor owns that table), never
# as its Lean name: no math block in the book contains an English word.
mglyph(g) = mathmt(String(g))

# The single-letter codebook and the English-rejecting nowords() filter were removed:
# the human-facing cards are curated prose and are printed verbatim, while the
# mechanical Lean->typst renderer below still serves the appendices.

# ---- prose -------------------------------------------------------------

# Whole phrases, longest first: these carry their own spaces, so they are
# substituted textually before any token is touched.
const PHRASES = [
    ("S_Xi 1 = 4, S_Xi 2 = 16, S_Xi 3 = 48", mathmt("S_Xi(1) = 4") * ", " * mathmt("S_Xi(2) = 16") * ", " * mathmt("S_Xi(3) = 48")),
    ("the ledger at t with the registration R t intersected", "the ledger at " * mathmt("t") * " with the registration " * mathmt("R(t)") * " intersected"),
    ("D_tau n = 2^(n+1)", mathmt("D_tau(n) = 2^(n + 1)")),
    ("D_tau 4 = 16 + 16", mathmt("D_tau(4) = 16 + 16")),
    ("at tick t and R t is", "at tick " * mathmt("t") * " and " * mathmt("R(t)") * " is"),
    ("at tick t is the pair", "at tick " * mathmt("t") * " is the pair"),
    ("when x lies in K and", "when " * mathmt("x") * " lies in " * mathmt("K") * " and"),
    ("the future is Future t", "the future is " * mathmt("oo_(frak(L))(t)")),
    ("Future t = K Δ L t", mathmt("oo_(frak(L))(t) = K bDelta L(t)")),
    ("FutureTotal K L x", mathmt("frak(F)_(frak(L)) K L x")),
    ("(L t, Future t)", mathmt("(L(t), oo_(frak(L))(t))")),
    ("L t is the cumulative", mathmt("L(t)") * " is the cumulative"),
    ("quantum of K stays", "quantum of " * mathmt("K") * " stays"),
    ("inside K; the Present", "inside " * mathmt("K") * "; the Present"),
    ("cover of K, and", "cover of " * mathmt("K") * ", and"),
    ("K is the atomic", mathmt("K") * " is the atomic"),
    ("spacetime quanta Ω", "spacetime quanta " * mathmt("Omega")),
    ("BridgeCap Ω", mathmt("frak(B)(Omega)")),
    ("C_q = 2^(2^2)", mathmt("C_q = 2^(2^2)")),
    ("16 = C_q", mathmt("16 = C_q")),
    ("(k+1)·2^k", mathmt("(k + 1) dot 2^k")),
    ("n·2^(n+1)", mathmt("n dot 2^(n + 1)")),
    ("sigma 0 = 1", mathmt("sigma(0) = 1")),
    ("sigma 1 = −1", mathmt("sigma(1) = -1")),
    ("Bit → Int", mathmt("BB -> ZZ")),
    ("(Bit, ⊕)", mathmt("(BB, bOplus)")),
    ("(Int, ×)", mathmt("(ZZ, times)")),
    ("t : Nat", mathmt("t : tau")),
    ("at tick t+1", "at tick " * mathmt("t + 1")),
    ("while n ≤ 3,", "while " * mathmt("n <= 3") * ","),
    ("at n = 4 the", "at " * mathmt("n = 4") * " the"),
    ("over Nat in", "over " * mathmt("tau") * " in"),
    ("A.1..A.5", refmark("A.1–A.5")),
    ("{propext, Quot.sound}", codespan("{propext, Quot.sound}")),
]

# Single tokens.  Keys with an underscore, plus the type words of the spec.
const WORDS = Dict(
    "sigma" => mathmt("sigma"),
    "xorBit" => mathmt("bOplus"),
    "BridgeCap" => mathmt("frak(B)"),
    "TotalLedger" => mathmt("frak(T)_(frak(L))"),
    "FutureTotal" => mathmt("frak(F)_(frak(L))"),
    "S_Xi" => mathmt("S_Xi"),
    "D_tau" => mathmt("D_tau"),
    "C_q" => mathmt("C_q"),
    "enum_nodup" => codespan("enum_nodup"),
    "first_registration_of_ledger" => codespan("first_registration_of_ledger"),
    "Axioms_Witness.lean" => codespan("Axioms_Witness.lean"),
    "List.get" => codespan("List.get"),
    "Bit" => mathmt("BB"),
    "Int" => mathmt("ZZ"),
    "Nat" => mathmt("tau"),
    "Fin" => codespan("Fin"),
    "T.BT.0.1" => refmark("T.BT.0.1"),
    "A.3" => refmark("A.3"),
    "A.4" => refmark("A.4"),
    "A.5" => refmark("A.5"),
    "A.6" => refmark("A.6"),
    # T.BT.1b / T.BT.2 symbols appearing in the @math / @phys cards
    "qEq" => mathmt("approx"),
    "qLt" => mathmt("<"),
    "qLe" => mathmt("<="),
    "uAtom" => mathmt("frak(u)"),
    "uInf" => mathmt("frak(u)_oo"),
    "IsReal" => mathmt("cal(Q)"),
    "IsComplex" => mathmt("cal(X)"),
    "IsCut" => mathmt("cal(C)"),
)

iswordchar(c) = isletter(c) || isdigit(c) || c == '_'

# longest match first, so "C_q = 2^(2^2)" wins over "C_q"
const RULES = sort(collect(PHRASES) ∪ collect(WORDS), by = r -> -length(collect(first(r))))

function check_prose(where, s)
    rest = String(s)
    for (k, _) in PHRASES
        rest = replace(rest, k => " ")
    end
    for m in eachmatch(r"[A-Za-z][A-Za-z0-9]*_[A-Za-z0-9_.]+", rest)
        haskey(WORDS, m.match) ||
            error("prose of " * where * ": no typography rule for identifier " * m.match *
                  " (add it to book/typography.jl)")
    end
    occursin("^", rest) && error("prose of " * where * ": unconverted formula (caret)")
    for w in ("Bool", "String", "Prop")
        occursin(Regex("\\b" * w * "\\b"), rest) &&
            error("prose of " * where * ": unconverted type word " * w)
    end
    return s
end

# One left-to-right pass over the characters, longest rule first, with word
# boundaries on both sides: a rule can never fire inside a longer word, and
# text produced by an earlier rule is never rescanned.
function prose(where, s)
    cs = collect(check_prose(where, String(s)))
    n = length(cs)
    out = IOBuffer()
    i = 1
    while i <= n
        hit = nothing
        for (k, v) in RULES
            kc = collect(k)
            L = length(kc)
            i + L - 1 <= n || continue
            ok = all(j -> cs[i + j - 1] == kc[j], 1:L)
            ok || continue
            i > 1 && iswordchar(cs[i - 1]) && (ok = false)
            i + L <= n && iswordchar(cs[i + L]) && (ok = false)
            ok || continue
            hit = (L, v)
            break
        end
        if hit === nothing
            print(out, cs[i]); i += 1
        else
            print(out, hit[2]); i += hit[1]
        end
    end
    return String(take!(out))
end
