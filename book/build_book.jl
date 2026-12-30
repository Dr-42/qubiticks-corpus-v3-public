#!/usr/bin/env julia
# build_book.jl — Qubiticks v3 monograph.
#
# Formal fields (@type / @semantics / @stmt / the left side of a @proof step) are
# emitted as REAL typst display math: the card text is pure typst math syntax and
# the renderer wraps it in $ ... $ and hands it to the template as content, never
# as a string. Only @math / @phys are prose, emitted as content with ^{..}/_{..}
# turned into real superscripts/subscripts.
#
# Gates: G1 kernel (audited, unbanned, inside the tier ceiling, cards complete),
#        G2 prose  (no English word in a formal field outside a quoted op name),
#        G3 lean   (no Lean source in a human card).
#
# No backslashes are needed anywhere below; quote/dollar/backtick come from Char.

using JSON3

# The strict formal-card parser: every @type / @semantics / @stmt / @proof token is
# validated against book/symbols.json and rendered from an explicit AST.  Nothing
# here is sanitised with a regex.
include(joinpath(@__DIR__, "mathparse.jl"))

const Q = string(Char(34))
const D = string(Char(36))
const NL = string(Char(10))
const BS = string(Char(92))
const ZW = string(Char(0x200B))
const BT = string(Char(96))

ROOT = normpath(joinpath(@__DIR__, ".."))
BOOK = joinpath(ROOT, "book")
OUT_TYP = joinpath(BOOK, "corpus.typ")
OUT_PDF = joinpath(ROOT, "build", "qubiticks_v3.pdf")
VERIFIED = joinpath(ROOT, "build", "verified_blocks.json")
CERT = joinpath(ROOT, "checkpoints", "era0_bitic.cert.json")

isfile(VERIFIED) || error("missing verified_blocks.json: run DumpBlocks first")
data = JSON3.read(read(VERIFIED))
blocks = data.blocks
isempty(blocks) && error("verified_blocks.json carries no blocks")


q(s) = Q * s * Q

# ------------------------------------------------------- the corpus taxonomy
# The canonical six-era, sixteen-stratum map.  A block belongs to the stratum its id
# names (D.QB.0.1 and T.QB.0.1 to QB, D.BT.1.1 to BT, and the six axioms to BT), and
# the book opens a chapter whenever the stratum changes.
const STRATA = [
    ("BT", "Bitic",        "Era 0 — Informational",         "Stratum 0"),
    ("QB", "Qubitic",      "Era 0 — Informational",         "Stratum 1"),
    ("BO", "Bosonic",      "Era 1 — Subatomic",             "Stratum 2"),
    ("LP", "Leptonic",     "Era 1 — Subatomic",             "Stratum 3"),
    ("HD", "Hadronic",     "Era 1 — Subatomic",             "Stratum 4"),
    ("AT", "Atomic",       "Era 2 — Chemical",              "Stratum 5"),
    ("IT", "Isotopic",     "Era 2 — Chemical",              "Stratum 6"),
    ("MO", "Molecular",    "Era 2 — Chemical",              "Stratum 7"),
    ("AR", "Anthropic",    "Era 3 — Macroscopic Species",   "Stratum 8"),
    ("ST", "Stellar",      "Era 3 — Macroscopic Species",   "Stratum 9"),
    ("HZ", "Horizmic",     "Era 3 — Macroscopic Species",   "Stratum 10"),
    ("GL", "Galactic",     "Era 4 — Extragalactic",         "Stratum 11"),
    ("SY", "Syngalactic",  "Era 4 — Extragalactic",         "Stratum 12"),
    ("SG", "Supergalactic","Era 4 — Extragalactic",         "Stratum 13"),
    ("CR", "Cosmoretic",   "Era 5 — Cosmological",          "Stratum 14"),
    ("U",  "Universal",    "Era 5 — Cosmological",          "Stratum 15"),
]
const STRATA_BY_KEY = Dict(first(s) => s for s in STRATA)

# the stratum key of a block id: A.* is the axiom layer of BT, D.X.* and T.X.* name X
function stratumkey(id)
    t = String(id)
    startswith(t, "A.") && return "BT"
    parts = split(t, ".")
    length(parts) >= 2 || return "BT"
    (parts[1] == "D" || parts[1] == "T") && return parts[2]
    return "BT"
end

strataname(id) = haskey(STRATA_BY_KEY, stratumkey(id)) ? STRATA_BY_KEY[stratumkey(id)][2] : "Other"

# the cover subtitle: the eras and the strata the build actually carries
function coversub(ids)
    keys = String[]
    for id in ids
        k = stratumkey(id)
        (k in keys) || push!(keys, k)
    end
    names = [STRATA_BY_KEY[k][2] for k in keys if haskey(STRATA_BY_KEY, k)]
    eras = unique([STRATA_BY_KEY[k][3] for k in keys if haskey(STRATA_BY_KEY, k)])
    namestr = length(names) == 1 ? names[1] :
              join([join(names[1:end-1], ", "), names[end]], " & ")
    return join(eras, " · ") * " · " * namestr
end

# ------------------------------------------------------- prose (prose fields)
const ESCAPED = String[BS, "#", D, "*", "@", "~", BT, Q, "[", "]"]
esc1(c::Char) = (string(c) in ESCAPED) ? BS * string(c) : string(c)

# Plain escaped text for typst STRING arguments (never a #sub/#super conversion:
# inside a string those would be printed literally, e.g. "Qubiticks.no#sub[m]ax").
plaintext(s) = join(esc1.(collect(String(s))))

function prose(s)
    t = String(s)
    out = IOBuffer()
    i = firstindex(t); n = lastindex(t)
    while i <= n
        c = t[i]
        if c == Char(95) || c == Char(94)
            fn = c == Char(95) ? "sub" : "super"
            j = i < n ? nextind(t, i) : nothing
            if j !== nothing
                ch = t[j]
                # braced group: X_{...}
                if ch == Char(123)
                    k = findnext(==(Char(125)), t, nextind(t, j))
                    if k !== nothing
                        inner = t[nextind(t, j):prevind(t, k)]
                        print(out, "#", fn, "[", plaintext(inner), "]")
                        i = nextind(t, k)
                        if i <= n && t[i] == Char(40)
                            print(out, BS, "("); i = nextind(t, i)
                        end
                        continue
                    end
                end
                # parenthesised group: X_(abc), 4^(2/3) -- recursed, so nested
                # markup inside the group is converted too
                # After any #fn[...] markup, a directly following "(" would be
                # parsed as a function call (E#sub[Schur](0)); escape it.
                if ch == Char(40)
                    k = findnext(==(Char(41)), t, nextind(t, j))
                    if k !== nothing
                        inner = prose(t[nextind(t, j):prevind(t, k)])
                        print(out, "#", fn, "[", inner, "]")
                        i = nextind(t, k)
                        if i <= n && t[i] == Char(40)
                            print(out, BS, "("); i = nextind(t, i)
                        end
                        continue
                    end
                end
                # alphanumeric run: X_abc -> X#sub[abc] (whole run, not just
                # its first character)
                if isletter(ch) || isdigit(ch)
                    k = j
                    while k <= n && (isletter(t[k]) || isdigit(t[k]))
                        k = nextind(t, k)
                    end
                    run = t[j:prevind(t, k)]
                    # the maximal word around this underscore
                    ws = i; we = k
                    while ws > firstindex(t)
                        p = prevind(t, ws)
                        qc = t[p]
                        (isletter(qc) || isdigit(qc) || qc == Char(95)) || break
                        ws = p
                    end
                    while we <= n &&
                            (isletter(t[we]) || isdigit(t[we]) || t[we] == Char(95))
                        we = nextind(t, we)
                    end
                    word = t[ws:min(we, n)]
                    # Lean code identifiers stay literal: a second underscore
                    # in the word (btsr_cos_low), or a run that starts with a
                    # digit and then mixes in letters (lapse10_6Eq).
                    codeid = count(==(Char(95)), word) >= 2 ||
                             (isdigit(first(run)) && any(isletter, run))
                    if codeid
                        print(out, esc1(c))
                        i = nextind(t, i); continue
                    end
                    print(out, "#", fn, "[", join(esc1.(collect(run))), "]")
                    i = k
                    if i <= n && t[i] == Char(40)
                        print(out, BS, "("); i = nextind(t, i)
                    end
                    continue
                end
            end
        end
        print(out, esc1(c))
        i = nextind(t, i)
    end
    return String(take!(out))
end

# --------------------------------------- split a proof step into math | cites
# The cite list is the TRAILING "| [ ... ]". Splitting on the last '|' is wrong,
# because a proof step may legitimately contain bars (|z|^2 approx |z|^2).
function splitstep(step)
    s = String(step)
    p = findlast("| [", s)
    p === nothing && return (strip(s), "")
    lhs = s[firstindex(s):first(p) - 1]
    rhs = s[first(p) + 1:lastindex(s)]
    return (strip(lhs), strip(rhs))
end

# ------------------------------------------------- G3: no Lean in a card
const LEAKS = ["Qubiticks.", "instHAdd", "Prod.mk", "Bool.true", "Bool.false",
               ":= by", "@[", "by decide", "by rfl", "sorry", "_stmt", "List.get"]

function nolean(where, s)
    t = String(s)
    for b in LEAKS
        occursin(b, t) && error("Lean syntax " * q(b) * " in the formal card of " * where * ": " * t)
    end
    return t
end

# ------------------------------------------------- G2: no English in math
# The prose gate is the GRAMMAR, not a word list: mathparse.jl tokenises the card
# and aborts on any multi-letter alphabetic token that book/symbols.json does not
# register.  A sentence has no symbols, so it cannot reach the page.

# --------------------------------------------------------- G1: kernel gate
const BANNED = ["sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"]
const CEILING = ["propext", "Quot.sound"]

# The six-kernel comparator certified Stratum 0 (the A.* and BT.* tiers).  Stratum 1
# and above (QB.* at present) is deferred to the fresh transitive kernel replay plus
# the axiom sweep and the exact Julia checks, so its declarations are not in the
# certificate's audited list and its badge says "fresh" instead of "6 kernels".
isstrat0(id) = startswith(String(id), "A.") || occursin(".BT.", String(id))

cert = isfile(CERT) ? JSON3.read(read(CERT)) : nothing
cert === nothing && error("missing checkpoints/era0_bitic.cert.json: run checkpoint_paranoid.sh")
audited = Set(String.(cert.audited_declarations))
nkern = length(cert.kernels_accepting_the_solution)
nkern < 6 && error("the Stratum-0 certificate records only " * string(nkern) * " accepting kernels")

for b in blocks
    id = string(b.id)
    isempty(b.declarations) && error("block " * id * " declares nothing")
    for d in b.declarations
        nm = string(d.name)
        (isstrat0(id) && !(nm in audited)) &&
            error("block " * id * ": " * nm * " is not in the six-kernel certificate")
        for a in String.(collect(d.axioms))
            (a in BANNED) && error("block " * id * ": " * nm * " carries banned axiom " * a)
            (a in CEILING) || error("block " * id * ": " * nm * " exceeds its tier ceiling with " * a)
        end
    end
    if startswith(id, "T.")
        st = strip(String(b.stmt))
        isempty(st) && error("theorem block " * id * " has no @stmt card")
        nolean(id * " @stmt", st); cardmath(st, id, "@stmt")
        length(b.proof) >= 3 || error("theorem block " * id * " has " * string(length(b.proof)) * " proof steps, need >= 3")
        for (n, step) in enumerate(b.proof)
            occursin("| [", String(step)) || error("block " * id * " proof step " * string(n) * " has no cite list")
            (lhs, _) = splitstep(step)
            nolean(id * " proof step " * string(n), lhs)
            cardmath(lhs, id, "@proof#" * string(n))
        end
    else
        tl = strip(String(b.type_line)); sm = strip(String(b.semantics))
        isempty(tl) && error("block " * id * " has no @type card")
        isempty(sm) && error("block " * id * " has no @semantics card")
        for (lbl, f) in (("t", tl), ("s", sm))
            nolean(id * " @" * lbl, f); cardmath(f, id, "@" * lbl)
        end
    end
end

# ------------------------------------------- render a formal card field
# The clause split lives in mathparse.jl (it respects every bracket kind); here we
# only turn the parsed clauses into the template's inline-math rows.
function formalrows(id, field, txt)
    clauses = cardmath(txt, id, field)
    rows = Any[]
    for c in clauses
        # TIGHT dollars: inline math takes part in line breaking; display math
        # never wraps and runs off both margins.
        push!(rows, "  ([" * D * c * D * "],)")
    end
    return "#formalrows((" * NL * join(rows, "," * NL) * "," * NL * "))"
end
# ---------------------------------------------------------------- helpers
nblocks = length(blocks)
ndecls = sum(length(b.declarations) for b in blocks)
nax = 0
for b in blocks, d in b.declarations
    global nax += length(collect(d.axioms))
end

function pillcontent(b)
    axs = Set{String}()
    for d in b.declarations, a in d.axioms
        push!(axs, String(a))
    end
    ax = isempty(axs) ? "0 ax" : "propext/Quot"
    sep = "#h(0.30em)" * string(Char(183)) * "#h(0.30em)"
    # honest badges: Stratum 0 carries the six-kernel verdict, Stratum 1 and above
    # carries the fresh kernel replay it was actually verified with
    tail = isstrat0(b.id) ? string(nkern) * " kernels" :
                            "fresh #sym.checkmark (6-kernel deferred)"
    return "[Lean #sym.checkmark" * sep * ax * sep * tail * sep * "Julia #sym.checkmark]"
end

# ------------------------------------------------- the canonical block order
# Blocks are emitted in natural numeric order: stratum index, then tier number
# (with a letter suffix such as 4b sorted right after 4), then block number,
# then D before T inside the same block.  The six A.* axioms lead the BT
# chapter.  Without this, tiers sort lexicographically and QB.0 -> QB.10..15
# -> QB.1..9 leaks into the chapter/TOC order.
const KIND_ORDER = Dict("D" => 0, "M" => 1, "T" => 2)
function blockkey(id)
    t = String(id)
    parts = split(t, ".")
    if startswith(t, "A.") && length(parts) == 2
        # the six axioms lead the BT chapter: block 0 keeps them ahead of the
        # BT.0 tier, and the id string orders A.1 .. A.6 among themselves
        return (1, 0, "", 0, 0, t)
    end
    if length(parts) >= 4 && haskey(KIND_ORDER, parts[1]) && haskey(STRATA_BY_KEY, parts[2])
        str = findfirst(x -> x[1] == parts[2], STRATA)
        tm = match(r"^([0-9]+)([a-z]*)$", parts[3])
        tier = tm === nothing ? -1 : parse(Int, tm.captures[1])
        suffix = tm === nothing ? "" : tm.captures[2]
        bn = tryparse(Int, parts[4])
        return (str === nothing ? 99 : str, tier, suffix,
                bn === nothing ? 0 : bn, KIND_ORDER[parts[1]], t)
    end
    return (99, -1, "", 0, 9, t)
end
blocks = sort!(collect(blocks), by = b -> blockkey(string(b.id)))

# ------------------------------------------------------------------ emit
io = IOBuffer()
println(io, "#import " * q("template.typ") * ": *")
println(io)
println(io, "#show: doc => book(doc)")
println(io)
println(io, "// generated from build/verified_blocks.json - do not edit")
println(io)
println(io, "#cover(")
const BLOCK_IDS = [string(b.id) for b in blocks]
println(io, "  " * q("⟨q(u(b(i(t|t)i)c)k)s⟩") * ",")
println(io, "  " * q(coversub(BLOCK_IDS)) * ",")
println(io, "  " * q("Dr. Spandan Roy") * ",")
println(io, "  (")
println(io, "    " * q(string(nblocks) * " blocks, " * string(ndecls) * " kernel declarations") * ",")
println(io, "    " * q(string(nax) * " axiom occurrences, all propext/Quot.sound") * ",")
println(io, "    " * q(string(nkern) * " kernels certify Stratum 0, the fresh replay the rest") * ",")
println(io, "  ),")
println(io, ")")
println(io)
println(io, "#pagebreak()")
println(io, "#outline(title: [Contents], indent: 1.5em)")
println(io, "#pagebreak()")
println(io)

curstratum = ""
for b in blocks
    id = string(b.id)
    isT = startswith(id, "T.")
    key = stratumkey(id)
    if key != curstratum
        global curstratum = key
        if haskey(STRATA_BY_KEY, key)
            (nm, eraline, strataline) = STRATA_BY_KEY[key][2:4]
            println(io, "#stratumhead(" * q(nm) * ", " * q(eraline) * ", " * q(strataline) * ")")
            println(io)
        end
    end
    println(io, "#blockhead(" * q(id) * ", [" * prose(String(b.title)) * "], " *
                 q(string(b.kind)) * ", " * q(string(b.card)) * ", " * pillcontent(b) * ")")
    m = strip(String(b.math)); p = strip(String(b.phys))
    isempty(m) || println(io, "#cardprose(" * q("Math") * ", [" * prose(m) * "])")
    isempty(p) || println(io, "#cardprose(" * q("Phys") * ", [" * prose(p) * "])")
    if isT
        println(io, "#cardsection(" * q("Statement") * ")")
        println(io, formalrows(id, "@stmt", strip(String(b.stmt))))
        println(io, "#cardsection(" * q("Proof") * ")")
        rows = Any[]
        for (k, step) in enumerate(b.proof)
            (lhs, cites) = splitstep(step)
            # a proof step is one clause: render it through the strict parser
            cls = cardmath(lhs, id, "@proof#" * string(k))
            body = join(cls, " ; ")
            push!(rows, "  ([" * D * body * D * "], " * q(cites) * ")")
        end
        println(io, "#proofchain((" * NL * join(rows, "," * NL) * "," * NL * "))")
        println(io, "#qedmark()")
    else
        println(io, "#cardsection(" * q("Type") * ")")
        println(io, formalrows(id, "@type", strip(String(b.type_line))))
        println(io, "#cardsection(" * q("Semantics") * ")")
        println(io, formalrows(id, "@semantics", strip(String(b.semantics))))
        basis = strip(String(b.basis))
        println(io, "#basisline(" * q(isempty(basis) ? "-" : basis) * ")")
    end
end

# --------------------------------------------------------- Appendix A
println(io)
println(io, "// APPENDIX-START")
println(io, "#pagebreak()")
println(io, "#apphead(" * q("Appendix A - Kernel Verification Ledger") * ")")
println(io, "#appnote(" * q("Every declaration below is read out of the elaborated Lean term by " *
        "DumpBlocks. Stratum 0 is re-checked by " * string(nkern) * " independent kernels; " *
        "Stratum 1 and above is re-checked by the fresh transitive kernel replay and the " *
        "exact Julia checks, with the six-kernel sweep deferred. The axiom column is the " *
        "kernel footprint, not a policy statement.") * ")")
println(io, "#appendixrows((" * NL)
brk(s) = replace(replace(String(s), "." => "." * ZW), "_" => "_" * ZW)
for b in blocks, d in b.declarations
    ax = collect(d.axioms)
    a = isempty(ax) ? "[]" : join(String.(ax), "," * ZW * " ")
    ty = replace(replace(String(d.type), Q => ""), BS => "/")
    println(io, "  (" * q(brk(replace(string(d.name), Q => ""))) * ", " * q(brk(ty)) * ", " * q(a) * "),")
end
println(io, "))")

# --------------------------------------------------------- Appendix B
# Mathematical symbols only: the A.* and D.* blocks, and only their def /
# structure declarations. A theorem is never a symbol.
println(io)
println(io, "#pagebreak()")
println(io, "#apphead(" * q("Appendix B - Symbol Master Table") * ")")
defblocks = String[]
for b in blocks
    id = string(b.id)
    startswith(id, "T.") && continue
    isempty(b.declarations) || push!(defblocks, id)
end
firstdef = isempty(defblocks) ? "-" : defblocks[1]
lastdef = isempty(defblocks) ? "-" : defblocks[end]
println(io, "#appnote(" * q("Every symbol introduced in " * firstdef * " through " * lastdef *
        ", with the block whose declaration introduces it. Derived from the extractor " *
        "glyph table; a declaration with no glyph is listed under its own name rather " *
        "than guessed at.") * ")")
println(io, "#symrows((" * NL)
seen = Set{Tuple{String,String}}()
for b in blocks
    id = string(b.id)
    startswith(id, "T.") && continue
    for d in b.declarations
        string(d.kind) == "theorem" && continue
        gl = strip(String(d.glyph))
        key = isempty(gl) ? string(d.name) : gl
        pair = (key, id)
        pair in seen && continue
        push!(seen, pair)
        println(io, "  (" * D * " " * key * " " * D * ", " * q(plaintext(string(d.name))) * ", " * q(id) * "),")
    end
end
println(io, "))")

mkpath(joinpath(ROOT, "build"))
write(OUT_TYP, String(take!(io)))
println("build_book: emitted corpus.typ (", nblocks, " blocks, ", ndecls, " declarations)")

run(Cmd(["typst", "compile", OUT_TYP, OUT_PDF]))
println("build_book: compiled ", OUT_PDF)

function pdf_pages(src)
    tmp = joinpath(ROOT, "build", "pages")
    mkpath(tmp)
    for f in readdir(tmp; join=true)
        endswith(f, ".png") && rm(f)
    end
    try
        run(Cmd(["typst", "compile", "--format", "png", "--ppi", "24", src, joinpath(tmp, "p-{p}.png")]))
        return length(filter(f -> endswith(f, ".png"), readdir(tmp)))
    catch
        return -1
    end
end
println("build_book: PDF page count = ", pdf_pages(OUT_TYP))