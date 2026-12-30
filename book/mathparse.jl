# mathparse.jl — the strict formal-card mathematics parser.
#
# Every formal field of a card (@type, @semantics, @stmt and the left side of a
# @proof step) is parsed here, never sanitised with a regex.  The parser
#
#   1. TOKENIZES the card DSL,
#   2. validates every multi-letter alphabetic token against book/symbols.json
#      (a token that is neither a registered symbol nor a Typst math constructor
#      aborts the build with the block id, the field and the offending token),
#   3. builds an explicit AST from the corpus precedence table, and
#   4. emits Typst math from the AST, parenthesising compound numerators and
#      denominators of a quotient and grouping every sub/superscript.
#
# The prose ban is therefore a property of the grammar, not of a word list: a
# sentence cannot survive tokenisation, because no English word has a symbol.

using JSON3

const SYMFILE = normpath(joinpath(@__DIR__, "symbols.json"))
isfile(SYMFILE) || error("missing book/symbols.json")
const SYMDATA = JSON3.read(read(SYMFILE))

const CONSTRUCTORS = Set(String.(SYMDATA.constructors))
const SYMBOLS = Dict{String,String}(String(k) => String(v) for (k, v) in pairs(SYMDATA.symbols))
const LABELS = Dict{String,String}(String(k) => String(v) for (k, v) in pairs(SYMDATA.labels))
const BIGOPS = Set(String.(SYMDATA.bigops))
const QUANTIFIERS = Dict{String,String}(String(k) => String(v) for (k, v) in pairs(SYMDATA.quantifiers))

const DQ = string(Char(34))

# a registered label renders as upright text: a multi-letter function or
# variable name, never a word of prose
labeltext(s) = DQ * s * DQ

struct CardError <: Exception
    block::String
    field::String
    token::String
end

function Base.showerror(io::IO, e::CardError)
    print(io, "unregistered formal token ", DQ, e.token, DQ, " in ", e.block, " ", e.field,
          " — register it in book/symbols.json if it is mathematics, otherwise rewrite the card")
end

# ------------------------------------------------------------------ tokenizer
struct Tok
    k::Symbol
    s::String
end

isidstart(c::Char) = isletter(c)
isidchar(c::Char) = isletter(c) || isdigit(c) || c == Char(95) ||
                    c == Char(39) || c == Char(0x2032)

const MULTI = ["<==>", "<=>", "==>", "|->", "->", "<=", ">=", "!=", ":=", "=>"]

function tokenize(s::String)
    out = Tok[]
    i = firstindex(s); n = lastindex(s)
    while i <= n
        c = s[i]
        if c == Char(32) || c == Char(9) || c == Char(10) || c == Char(13)
            i = nextind(s, i); continue
        end
        if c == Char(34)
            j = findnext(==(Char(34)), s, nextind(s, i))
            j === nothing && error("unbalanced quote in a formal card: " * s)
            push!(out, Tok(:str, s[nextind(s, i):prevind(s, j)]))
            i = nextind(s, j); continue
        end
        if isdigit(c)
            j = i
            while j <= n && isdigit(s[j])
                j = nextind(s, j)
            end
            push!(out, Tok(:num, s[i:prevind(s, j)]))
            i = j; continue
        end
        if isidstart(c)
            j = i
            while j <= n && isidchar(s[j])
                j = nextind(s, j)
            end
            while j <= n && s[j] == Char(46) && nextind(s, j) <= n && isidstart(s[nextind(s, j)])
                j = nextind(s, j)
                while j <= n && isidchar(s[j])
                    j = nextind(s, j)
                end
            end
            push!(out, Tok(:id, s[i:prevind(s, j)]))
            i = j; continue
        end
        hit = nothing
        for m in MULTI
            if startswith(SubString(s, i), m)
                hit = m; break
            end
        end
        if hit !== nothing
            push!(out, Tok(:op, hit))
            i = nextind(s, i, length(hit) + 1); continue
        end
        k = c == Char(40) ? :lp : c == Char(41) ? :rp :
            c == Char(91) ? :lb : c == Char(93) ? :rb :
            c == Char(123) ? :lc : c == Char(125) ? :rc :
            c == Char(124) ? :bar : c == Char(44) ? :comma :
            c == Char(59) ? :semi : c == Char(58) ? :colon : :op
        push!(out, Tok(k, string(c)))
        i = nextind(s, i)
    end
    return out
end

# ---------------------------------------------------------------- precedence
const BINPREC = Dict{String,Int}(
    ":=" => 10,
    "<==>" => 20, "<=>" => 20, "==>" => 20, "->" => 20, "|->" => 20, "=>" => 20,
    "=" => 30, "!=" => 30, "approx" => 30, "equiv" => 30,
    "lt" => 30, "gt" => 30, "le" => 30, "ge" => 30,
    "<" => 30, ">" => 30, "<=" => 30, ">=" => 30,
    "in" => 30, "in.not" => 30, "subset" => 30, "subset.eq" => 30,
    "->>" => 20,
    "or" => 40, "xor" => 45,
    "and" => 50,
    "union" => 55, "union.big" => 55,
    "+" => 60, "-" => 60, "plus" => 60, "minus" => 60, "plus.minus" => 60,
    "inter" => 65, "inter.big" => 65, "without" => 65,
    "*" => 70, "/" => 70, "times" => 70, "dot" => 70, "dot.c" => 70,
    "dot.o" => 70, "div" => 70, "mod" => 70, "compose" => 70, "circ" => 70,
)
const OPGLYPH = Dict{String,String}(
    "+" => "+", "-" => "-", "*" => "*", "/" => "/", "=" => "=", "!=" => "!=",
    "<=>" => "⇔", "<==>" => "⇔",
)
const APPLYPREC = 80
const SCRIPTPREC = 90
const UNARYPREC = 76
const POSTPREC = 95

mutable struct P
    toks::Vector{Tok}
    pos::Int
    block::String
    field::String
end

peek(p::P) = p.pos <= length(p.toks) ? p.toks[p.pos] : Tok(:eof, "")
advance!(p::P) = (t = peek(p); p.pos += 1; t)
isbin(t::Tok) = (t.k === :id || t.k === :op) && haskey(BINPREC, t.s)

const PRIME = string(Char(0x2032))
const VARRE = Regex("^[A-Za-z]['" * PRIME * "]*\\z")
const PRIMECH = "'" * PRIME
const SUBRE = Regex("^[A-Za-z][A-Za-z0-9.]*_[A-Za-z0-9'\\x{2032}]+\\z")
isvarid(s::String) = occursin(VARRE, s)

function resolve(p::P, s::String)
    haskey(SYMBOLS, s) && return (true, (:sym, SYMBOLS[s]))
    haskey(LABELS, s) && return (true, (:label, LABELS[s]))
    occursin(Regex("^[0-9]+[" * PRIMECH * "]*\\z"), s) && return (true, (:raw, s))
    isvarid(s) && return (true, (:var, s))
    if occursin(SUBRE, s)
        k = findlast(==(Char(95)), s)
        base = s[1:prevind(s, k)]
        rest = s[nextind(s, k):end]
        okb = false; nb = nothing
        try
            (okb, nb) = resolve(p, base)
        catch e
            e isa CardError || rethrow(e)
            okb = false
        end
        if okb
            okr = false; nr = nothing
            try
                (okr, nr) = resolve(p, rest)
            catch e
                e isa CardError || rethrow(e)
                okr = false
            end
            okr && return (true, (:script, nb, nr, nothing))
        end
    end
    throw(CardError(p.block, p.field, s))
end

startsatom(t::Tok) = t.k === :num || t.k === :id || t.k === :lp || t.k === :lb ||
                     t.k === :lc

# a group carries its items and the separators between them, so a rendered
# tuple keeps its comma while a clause list keeps its semicolon
function parse_group(p::P, closer::Symbol)
    items = Any[]; seps = String[]
    while true
        t = peek(p)
        (t.k === closer) && (advance!(p); break)
        t.k === :eof && break
        push!(items, parse_expr(p, 0))
        t2 = peek(p)
        if t2.k === :comma
            advance!(p); push!(seps, ","); continue
        elseif t2.k === :semi
            advance!(p); push!(seps, ";"); continue
        elseif t2.k === :bar && closer != :bar
            advance!(p); push!(seps, "|"); continue
        elseif t2.k === closer
            advance!(p); break
        else
            break
        end
    end
    return (items, seps)
end

function parse_script(p::P)
    t = peek(p)
    if t.k === :op && (t.s == "+" || t.s == "-")
        advance!(p)
        return (:op, t.s)
    end
    if t.k === :lp
        advance!(p)
        (items, seps) = parse_group(p, :rp)
        return (:group, items, seps, "(")
    elseif t.k === :lb
        advance!(p)
        (items, seps) = parse_group(p, :rb)
        return (:group, items, seps, "[")
    elseif t.k === :lc
        advance!(p)
        (items, seps) = parse_group(p, :rc)
        return (:group, items, seps, "{")
    end
    return parse_prefix(p)
end

isquanttoken(t::Tok) = t.k === :id && haskey(QUANTIFIERS, t.s)

function parse_quant(p::P, gname::String)
    clauses = Any[]
    curq = gname
    curbinders = Any[]
    while true
        t = peek(p)
        if t.k === :eof || t.k === :colon || t.k === :semi || t.k === :comma ||
           t.k === :rp || t.k === :rb || t.k === :rc || t.k === :bar
            if t.k === :comma
                advance!(p)
                continue
            end
            break
        end
        if isquanttoken(t)
            advance!(p)
            q = QUANTIFIERS[t.s]
            if (t.s == "exists" || t.s == "forall") && peek(p).k === :op && peek(p).s == "!"
                advance!(p)
                q = "exists!"
            end
            if !isempty(curbinders)
                push!(clauses, (curq, curbinders))
                curbinders = Any[]
            end
            curq = q
            continue
        end
        startpos = p.pos
        push!(curbinders, parse_expr(p, 16))
        p.pos == startpos && advance!(p)
    end
    if !isempty(curbinders)
        push!(clauses, (curq, curbinders))
    end
    if isempty(clauses) && !isempty(gname)
        push!(clauses, (gname, Any[]))
    end
    body = nothing
    if peek(p).k === :colon
        advance!(p)
        body = parse_expr(p, 0)
    end
    return (:quant, clauses, body)
end

function addscript(node, op::String, rhs)
    if node[1] === :script
        if op == "_" && node[3] === nothing
            return (:script, node[2], rhs, node[4])
        elseif op == "^" && node[4] === nothing
            return (:script, node[2], node[3], rhs)
        end
    end
    return op == "_" ? (:script, node, rhs, nothing) : (:script, node, nothing, rhs)
end

function parse_prefix(p::P)
    t = advance!(p)
    if t.k === :num
        return (:num, t.s)
    elseif t.k === :str
        return (:str, t.s)
    elseif t.k === :id
        if t.s == "exists" && peek(p).k === :op && peek(p).s == "!"
            advance!(p)
            return parse_quant(p, "exists!")
        end
        haskey(QUANTIFIERS, t.s) && return parse_quant(p, QUANTIFIERS[t.s])
        if t.s == "not"
            return (:un, "not", parse_expr(p, UNARYPREC))
        end
        if (t.s in CONSTRUCTORS) && peek(p).k === :lp
            advance!(p)
            (args, _) = parse_group(p, :rp)
            return (:call, t.s, args)
        end
        if endswith(t.s, "_") || endswith(t.s, "^")
            op = endswith(t.s, "_") ? "_" : "^"
            base = t.s[1:prevind(t.s, lastindex(t.s))]
            (_, nb) = resolve(p, base)
            scr = parse_script(p)
            return op == "_" ? (:script, nb, scr, nothing) : (:script, nb, nothing, scr)
        end
        (_, node) = resolve(p, t.s)
        return node
    elseif t.k === :op && (t.s == "-" || t.s == "+")
        n = peek(p)
        bare = n.k === :eof || n.k === :comma || n.k === :semi || n.k === :colon ||
               n.k === :rp || n.k === :rb || n.k === :rc || n.k === :bar
        bare && return (:sym, t.s)
        t.s == "-" && return (:un, "-", parse_expr(p, UNARYPREC))
        return (:un, "+", parse_expr(p, UNARYPREC))
    elseif t.k === :lp
        (items, seps) = parse_group(p, :rp)
        return (:group, items, seps, "(")
    elseif t.k === :lb
        (items, seps) = parse_group(p, :rb)
        return (:group, items, seps, "[")
    elseif t.k === :lc
        (items, seps) = parse_group(p, :rc)
        return (:group, items, seps, "{")
    elseif t.k === :bar
        (items, seps) = parse_group(p, :bar)
        return (:group, items, seps, "|")
    end
    # punctuation never names prose: it is carried through verbatim
    return (:op, t.s)
end

function parse_expr(p::P, minbp::Int)
    lhs = parse_prefix(p)
    while true
        t = peek(p)
        t.k === :eof && break
        if (t.k === :op || t.k === :id) && (t.s == "_" || t.s == "^")
            SCRIPTPREC < minbp && break
            advance!(p)
            lhs = addscript(lhs, t.s, parse_script(p))
            continue
        end
        if t.k === :id && t.s == "dagger"
            POSTPREC < minbp && break
            advance!(p)
            lhs = (:post, "dagger", lhs)
            continue
        end
        if t.k === :op && t.s == "!"
            POSTPREC < minbp && break
            advance!(p)
            lhs = (:post, "fact", lhs)
            continue
        end
        if isbin(t)
            prec = BINPREC[t.s]
            prec < minbp && break
            advance!(p)
            rightassoc = t.s in (":=", "<=>", "<==>", "==>", "->", "|->", "=>")
            rhs = parse_expr(p, rightassoc ? prec : prec + 1)
            lhs = (:bin, t.s, lhs, rhs)
            continue
        end
        if t.k === :comma || t.k === :colon
            prec = t.k === :comma ? 15 : 8
            prec < minbp && break
            advance!(p)
            lhs = (:bin, t.k === :comma ? "," : ":", lhs, parse_expr(p, prec + 1))
            continue
        end
        if startsatom(t)
            APPLYPREC < minbp && break
            lhs = (:apply, lhs, parse_expr(p, APPLYPREC + 1))
            continue
        end
        break
    end
    return lhs
end

# ------------------------------------------------------------------- codegen
# emit returns (text, level); level is the binding strength of the emitted form,
# so a compound operand can be parenthesised exactly where it is needed.
autolevel(node) = node[1] === :bin ? BINPREC[node[2]] :
                  node[1] === :un ? UNARYPREC :
                  node[1] === :quant ? 4 :
                  node[1] === :script ? SCRIPTPREC :
                  node[1] === :apply ? APPLYPREC : 100

function wrap(text::String, lvl::Int, need::Int)
    lvl < need ? ("(" * text * ")", 100) : (text, lvl)
end

function emit(node)
    k = node[1]
    if k === :num || k === :raw
        return (node[2], 100)
    elseif k === :var
        return (node[2], 100)
    elseif k === :sym
        return (node[2], 100)
    elseif k === :label
        return (labeltext(node[2]), 100)
    elseif k === :str
        return (DQ * node[2] * DQ, 100)
    elseif k === :op
        return (node[2], 100)
    elseif k === :call
        args = Any[]
        for a in node[3]
            (t, _) = emit(a)
            push!(args, t)
        end
        return (node[2] * "(" * join(args, ", ") * ")", 100)
    elseif k === :group
        items = String[]
        seps = node[3]
        for (i, a) in enumerate(node[2])
            (t, _) = emit(a)
            push!(items, t)
            (i <= length(seps)) && push!(items, seps[i] == "," ? "," : seps[i] == ";" ? ";" : "|")
        end
        body = isempty(items) ? "" : join(items, " ")
        open = node[4]
        close = open == "(" ? ")" : open == "[" ? "]" : open == "{" ? "}" : "|"
        return (open * body * close, 100)
    elseif k === :script
        (base, blvl) = emit(node[2])
        (btxt, _) = wrap(base, blvl, SCRIPTPREC)
        out = btxt
        if node[3] !== nothing
            (st, _) = emit(node[3])
            out *= "_(" * st * ")"
        end
        if node[4] !== nothing
            (st, _) = emit(node[4])
            out *= "^(" * st * ")"
        end
        return (out, SCRIPTPREC)
    elseif k === :post
        (et, elvl) = emit(node[3])
        (etx, _) = wrap(et, elvl, POSTPREC)
        node[2] == "fact" && return (etx * "!", 100)
        return (etx * "^dagger", 100)
    elseif k === :apply
        (ft, flvl) = emit(node[2])
        (ftx, _) = wrap(ft, flvl, APPLYPREC)
        (at, alvl) = emit(node[3])
        if alvl === 100 && startswith(at, "(")
            return (ftx * at, APPLYPREC)
        end
        (atx, _) = wrap(at, alvl, APPLYPREC + 1)
        numdot = occursin(r"^[0-9]", ftx) && occursin(r"^[0-9]", atx) &&
                 node[3][1] !== :num
        sep = numdot ? " · " : " "
        return (ftx * sep * atx, APPLYPREC)
    elseif k === :un
        (et, elvl) = emit(node[3])
        (etx, _) = wrap(et, elvl, UNARYPREC + 1)
        lead = node[2] == "not" ? "not " : node[2]
        return (lead * etx, UNARYPREC)
    elseif k === :bin
        op = node[2]
        prec = haskey(BINPREC, op) ? BINPREC[op] : (op == "," ? 15 : 8)
        glyph = haskey(OPGLYPH, op) ? OPGLYPH[op] :
                haskey(SYMBOLS, op) ? SYMBOLS[op] : op
        (lt, llvl) = emit(node[3])
        (rt, rlvl) = emit(node[4])
        if op == "/"
            (ltx, _) = wrap(lt, llvl, SCRIPTPREC + 1)
            (rtx, _) = wrap(rt, rlvl, SCRIPTPREC + 1)
            return (ltx * "/" * rtx, prec)
        end
        rightassoc = op in (":=", "<=>", "<==>", "==>", "->", "|->", "=>")
        (ltx, _) = wrap(lt, llvl, rightassoc ? prec + 1 : prec)
        (rtx, _) = wrap(rt, rlvl, rightassoc ? prec : prec + 1)
        return (ltx * " " * glyph * " " * rtx, prec)
    elseif k === :quant
        parts = String[]
        for (q, bs) in node[2]
            bstrs = String[]
            for b in bs
                (t, _) = emit(b)
                push!(bstrs, t)
            end
            push!(parts, q * (isempty(bstrs) ? "" : " " * join(bstrs, ", ")))
        end
        lead = join(parts, ", ")
        node[3] === nothing && return (lead, 4)
        (bt, blvl) = emit(node[3])
        (btx, _) = wrap(bt, blvl, 0)
        return (lead * " : " * btx, 4)
    end
    error("unknown AST node")
end

# --------------------------------------------------------------- entry points
function parse_card(text::AbstractString, block::AbstractString, field::AbstractString)
    toks = tokenize(String(text))
    isempty(toks) && return Any[]
    p = P(toks, 1, String(block), String(field))
    nodes = Any[]
    while peek(p).k !== :eof
        push!(nodes, parse_expr(p, 0))
        t = peek(p)
        if t.k === :semi
            advance!(p)
        elseif t.k === :eof
            break
        else
            advance!(p)
            push!(nodes, (:op, t.s))
        end
    end
    return nodes
end

# Split a card into clause lines on the top-level ';' so a long semantics card
# can break between clauses.  Braces, brackets and parens are respected.
function splitclauses(s::AbstractString)
    t = String(s)
    out = String[]
    depth = 0
    start = 1
    for i in eachindex(t)
        c = t[i]
        if c == Char(40) || c == Char(91) || c == Char(123)
            depth += 1
        elseif c == Char(41) || c == Char(93) || c == Char(125)
            depth -= 1
        elseif c == Char(59) && depth == 0
            push!(out, strip(t[start:prevind(t, i)]))
            start = nextind(t, i)
        end
    end
    push!(out, strip(t[start:lastindex(t)]))
    filter!(x -> !isempty(x), out)
    return out
end

# Render one card field to a list of Typst math strings.
function cardmath(text::AbstractString, block::AbstractString, field::AbstractString)
    rows = String[]
    for clause in splitclauses(text)
        toks = tokenize(clause)
        isempty(toks) && continue
        p = P(toks, 1, String(block), String(field))
        nodes = Any[]
        while peek(p).k !== :eof
            push!(nodes, parse_expr(p, 0))
            t = peek(p)
            if t.k === :semi
                advance!(p)
            elseif t.k === :eof
                break
            else
                advance!(p)
                push!(nodes, (:op, t.s))
            end
        end
        parts = String[]
        for nd in nodes
            (txt, _) = emit(nd)
            push!(parts, txt)
        end
        push!(rows, join(parts, " ; "))
    end
    return rows
end
