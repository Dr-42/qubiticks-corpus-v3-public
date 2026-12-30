#!/usr/bin/env julia
# check_card.jl -- fast (<3 s) single-spec card validator (developer helper).
#
# Usage:  julia tools/check_card.jl Qubiticks/Era2/Strata6_Isotopic/<file>_Spec.lean
#
# Extracts the @block cards from ONE *_Spec.lean file and
#   * validates every @type / @semantics / @stmt / @proof formal field through
#     book/mathparse.jl (the same strict parser the book build uses),
#   * runs the decimal-float, "-/"-in-comment and raw-wrapper checks
#     (qEq / mMul / gOfRat / qOfInt outside quoted op("...") names),
#   * compiles just those cards into a scratch Typst snippet via "typst compile".
#
# This is a fast-loop helper only.  It never touches build/verified_blocks.json
# and is NOT a substitute for the stock tools/check_all.sh gate (in particular,
# "lake exe dump_blocks" remains mandatory before any gate or commit).

using JSON3
const HERE = @__DIR__
const ROOT = normpath(joinpath(HERE, ".."))
include(joinpath(ROOT, "book", "mathparse.jl"))

mutable struct Card
    id::String
    title::String
    kind::String
    card::String
    stmt::String
    typeLine::String
    sem::String
    basis::String
    math::String
    phys::String
    proof::Vector{String}
    decls::Vector{String}
end

# Same line-based docstring grammar as Qubiticks/Tools/DumpBlocks.lean.
function parsefile(path::String)
    content = read(path, String)
    blocks = Card[]
    cur = nothing
    for line0 in split(content, '\n')
        line = strip(line0)
        if startswith(line, "@block")
            if cur !== nothing; push!(blocks, cur); end
            parts = split(strip(line[7:end]), '|')
            getp(i) = i <= length(parts) ? strip(parts[i]) : ""
            cur = Card(getp(1), getp(2), getp(3), getp(4),
                       "", "", "", "", "", "", String[], String[])
        elseif cur !== nothing
            if startswith(line, "@stmt")
                cur.stmt = strip(line[6:end])
            elseif startswith(line, "@type")
                cur.typeLine = strip(line[6:end])
            elseif startswith(line, "@semantics")
                cur.sem = strip(line[11:end])
            elseif startswith(line, "@basis")
                cur.basis = strip(line[7:end])
            elseif startswith(line, "@math")
                cur.math = strip(line[6:end])
            elseif startswith(line, "@phys")
                cur.phys = strip(line[6:end])
            elseif startswith(line, "@proof")
                push!(cur.proof, strip(line[7:end]))
            elseif startswith(line, "@decl")
                push!(cur.decls, strip(line[6:end]))
            end
        end
    end
    if cur !== nothing; push!(blocks, cur); end
    return blocks
end

# The cite list is the TRAILING "| [ ... ]" (bars may occur inside the math).
function splitstep(step::String)
    p = findlast("| [", step)
    p === nothing && return (strip(step), "")
    lhs = step[firstindex(step):first(p) - 1]
    return (strip(lhs), "")
end

function formal_fields(c::Card)
    out = Pair{String,String}[]
    if startswith(c.id, "T.")
        push!(out, "@stmt" => c.stmt)
        for (i, s) in enumerate(c.proof)
            (lhs, _) = splitstep(s)
            push!(out, "@proof#" * string(i) => lhs)
        end
    else
        push!(out, "@type" => c.typeLine)
        push!(out, "@semantics" => c.sem)
    end
    return out
end

# ------------- checks that mirror components of the stock gate ----------------
const FLOAT_RE = r"(^|[^A-Za-z0-9_.])[0-9]{2,}\.[0-9]+"
const RAW_WRAPPERS = ["qEq", "mMul", "gOfRat", "qOfInt"]

function strip_quoted(s::String)
    parts = split(s, '"')
    return join(parts[1:2:end], " ")
end

function check_file(path::String)
    errors = String[]

    for (n, line) in enumerate(split(read(path, String), '\n'))
        occursin(FLOAT_RE, line) &&
            push!(errors, "decimal float literal at " * path * ":" * string(n) * " -> " * strip(line))
    end

    incomment = false
    done_header = false
    for (n, line0) in enumerate(split(read(path, String), '\n'))
        line = strip(line0)
        if startswith(line, "/-!") && !incomment
            incomment = true
        elseif incomment
            # a standalone "-/" (or trailing "-/") closes the header block;
            # an interior "-/ substring" inside the prose is the flagged defect.
            if line == "-/" || endswith(line, "-/")
                incomment = false
            elseif occursin("-/", line)
                push!(errors, "\"-/\" inside a /-! header comment at " * path * ":" * string(n))
            end
        end
    end

    blocks = parsefile(path)
    isempty(blocks) && (push!(errors, "no @block entries found in " * path); return blocks, errors)

    for c in blocks
        for (lbl, f) in formal_fields(c)
            bare = strip_quoted(f)
            for w in RAW_WRAPPERS
                occursin(Regex("\\b" * w * "\\b"), bare) &&
                    push!(errors, "raw wrapper " * w * " in " * c.id * " " * lbl)
            end
        end
    end
    return blocks, errors
end

function main()
    if length(ARGS) < 1
        println(stderr, "usage: julia tools/check_card.jl <SpecFile>")
        exit(2)
    end
    path = ARGS[1]
    blocks, errors = check_file(path)

    mathrows = String[]
    for c in blocks
        for (lbl, f) in formal_fields(c)
            try
                rows = cardmath(f, c.id, lbl)
                append!(mathrows, rows)
            catch err
                push!(errors, "parse error in " * c.id * " " * lbl * ": " * sprint(showerror, err))
            end
        end
    end

    if !isempty(errors)
        for e in errors
            println(stderr, "check_card: " * e)
        end
        println(stderr, "check_card: FAILED (" * string(length(errors)) * " issue(s)) in " * path)
        exit(1)
    end

    typst = Sys.which("typst")
    typst === nothing && (println(stderr, "check_card: typst not found on PATH"); exit(1))
    mkpath(joinpath(ROOT, "build", "checkcard"))
    tmp = joinpath(ROOT, "build", "checkcard", string(getpid()))
    mkpath(tmp)
    typ = joinpath(tmp, "cards.typ")
    pdf = joinpath(tmp, "cards.pdf")
    open(typ, "w") do io
        println(io, "#set page(width: auto, height: auto, margin: 8pt)")
        println(io, "#set text(size: 10pt)")
        for m in mathrows
            println(io, "\$ ", m, " \$")
            println(io)
        end
    end
    ok = success(pipeline(`$typst compile $typ $pdf`, stdout=devnull, stderr=stderr))
    if !ok
        println(stderr, "check_card: typst compile FAILED for " * path)
        println(stderr, "check_card: scratch source kept at " * typ)
        exit(1)
    end

    println("check_card: OK  " * path)
    println("check_card: " * string(length(blocks)) * " card(s), " *
            string(length(mathrows)) * " formal clause(s) parsed and rendered")
    rm(tmp; recursive=true, force=true)
end

main()
