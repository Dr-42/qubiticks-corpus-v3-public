#!/usr/bin/env julia
# refresh_cards_fast.jl -- draft-only fast prose refresh of build/verified_blocks.json.
#
# It re-parses ONLY the @block docstring fields (title, @math, @phys, @type,
# @semantics, @stmt, @proof, @basis) from Qubiticks/**/*_Spec.lean into
# build/verified_blocks.json, while preserving EVERY kernel-computed
# declarations[] record verbatim.  It is meant for fast prose/card drafting only.
#
# GUARDRAILS (by construction it can never mask a Lean change):
#   * it aborts (exit 1) if any block ID differs from the existing ledger;
#   * it aborts (exit 1) if any block @decl list differs from the existing ledger.
#
# ============================  MANDATORY REMINDER  ============================
# This helper does NOT rebuild or re-verify any Lean declaration.  Run
#   lake exe dump_blocks
# to regenerate the authoritative ledger before ANY gate or commit.  The stock
# tools/check_all.sh gate does this for you; this helper never replaces it.
# =============================================================================

using JSON3
const HERE = @__DIR__
const ROOT = normpath(joinpath(HERE, ".."))
const LEDGER = joinpath(ROOT, "build", "verified_blocks.json")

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

function toplain(x)
    if x isa JSON3.Object
        return Dict{String,Any}(String(k) => toplain(v) for (k, v) in pairs(x))
    elseif x isa JSON3.Array
        return Any[toplain(v) for v in x]
    else
        return x
    end
end

function main()
    isfile(LEDGER) || (println(stderr, "refresh_cards_fast: missing " * LEDGER); exit(1))
    data = toplain(JSON3.read(read(LEDGER, String)))
    blocks = data["blocks"]

    files = String[]
    for (root, dirs, fs) in walkdir(joinpath(ROOT, "Qubiticks"))
        for f in fs
            endswith(f, "_Spec.lean") && push!(files, joinpath(root, f))
        end
    end
    sort!(files)

    parsed = Dict{String,Card}()
    for f in files
        for c in parsefile(f)
            haskey(parsed, c.id) && (println(stderr, "refresh_cards_fast: duplicate block id " * c.id); exit(1))
            parsed[c.id] = c
        end
    end

    ledger_ids = Set{String}(String(b["id"]) for b in blocks)
    parsed_ids = Set{String}(keys(parsed))
    if ledger_ids != parsed_ids
        for id in setdiff(parsed_ids, ledger_ids)
            println(stderr, "refresh_cards_fast: block id in specs but not ledger: " * id)
        end
        for id in setdiff(ledger_ids, parsed_ids)
            println(stderr, "refresh_cards_fast: block id in ledger but not specs: " * id)
        end
        println(stderr, "refresh_cards_fast: ABORT -- block IDs differ from the ledger")
        exit(1)
    end

    for b in blocks
        id = String(b["id"])
        c = parsed[id]
        names = String[String(d["name"]) for d in b["declarations"]]
        if c.decls != names
            println(stderr, "refresh_cards_fast: @decl mismatch in " * id)
            println(stderr, "  spec  : " * join(c.decls, ", "))
            println(stderr, "  ledger: " * join(names, ", "))
            println(stderr, "refresh_cards_fast: ABORT -- @decl lists differ from the ledger")
            exit(1)
        end
    end

    for b in blocks
        id = String(b["id"])
        c = parsed[id]
        b["title"] = c.title
        b["kind"] = c.kind
        b["card"] = c.card
        b["type_line"] = c.typeLine
        b["semantics"] = c.sem
        b["stmt"] = c.stmt
        b["basis"] = c.basis
        b["math"] = c.math
        b["phys"] = c.phys
        b["proof"] = c.proof
    end

    write(LEDGER, JSON3.write(data))
    n = length(blocks)
    println("refresh_cards_fast: refreshed the prose fields of " * string(n) *
            " block(s) in build/verified_blocks.json")
    println("refresh_cards_fast: declarations[] preserved verbatim; block IDs and @decl lists verified.")
    println("refresh_cards_fast: REMINDER -- run 'lake exe dump_blocks' before any gate or commit;")
    println("refresh_cards_fast: this helper does not rebuild or verify any Lean declaration.")
end

main()
