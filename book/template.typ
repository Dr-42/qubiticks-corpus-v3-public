// template.typ — Qubiticks v3 monograph.
// One rhythm governs every vertical gap in the book: each component takes its
// space from the "rhythm" block below and none of them add margins of their
// own, so gaps cannot drift apart.  All formal material is math; only the
// appendix is raw Lean.

// ---- operator classes: textbook spacing for binary/relation glyphs ----
#let bDelta = math.class("binary", $Δ$)
#let bSect = math.class("binary", sym.inter)
#let bUnion = math.class("binary", sym.union)
#let bOplus = math.class("binary", $⊕$)
#let bSubset = math.class("relation", $subset.eq$)

// ---- palette ----
#let crimson = rgb("#8B1E3F")
#let navy = rgb("#1B3B6F")
#let muted = rgb("#5A6170")
#let faint = rgb("#8A9099")
#let ink = rgb("#1D2126")
#let body-ink = rgb("#2A2E35")

// ---- rhythm (the only source of vertical space) ----
#let r-block = 1.15em     // page material -> block heading
#let r-rule = 0.50em      // rule -> MATH prose
#let r-para = 0.42em      // MATH -> PHYS
#let r-sec = 0.82em       // content -> TYPE/STATEMENTS/PROOF label
#let r-secbody = 0.32em   // label -> its first row
#let r-qed = 0.32em       // last proof step -> ■
#let r-after = 0.74em     // block material -> next block head
#let r-math = 0.42em      // between two rows of one math grid (TYPE/STATEMENTS/PROOF)

// Every math row carries the same invisible strut, so the row pitch of a grid
// depends on the hidden ruler and not on which glyphs happen to stand there.
// box(height: H, baseline: D) has ascent H - D and depth D.
#let mstrut = box(width: 0pt, height: 1.08em, baseline: 0.22em)

// ---- sizes ----
#let sz-prose = 9.55pt     // MATH / PHYS running text
#let sz-type = 9.35pt      // TYPE grid, record headers
#let sz-proof = 9.55pt     // proof steps
#let sz-cite = 7.1pt       // citation tags
#let sz-label = 6.95pt     // small-caps section labels
#let sz-head = 11.3pt      // block headings
#let sz-meta = 7.4pt       // block metadata line

#let accent(kind) = if kind == "Axiom" { crimson } else { navy }

#let pill(body) = box(
  inset: (x: 3.6pt, y: 1.3pt),
  radius: 2pt,
  fill: rgb("#EEF0F4"),
  text(size: 6.8pt, fill: rgb("#41464F"))[#body],
)

// ---- formal field: real display math, flush with the body margin ----
// The card text is pure typst math and arrives already wrapped in $ ... $, so
// nothing here may inset, shift or clip it: a non-zero left inset on a
// width:100% block pushed the first glyphs out of the frame.
#let formal(body) = block(above: 0pt, below: 0pt, width: 100%)[
  #v(r-secbody)
  #set par(justify: false, leading: 0.78em, spacing: 0pt)
  #body
]

// ---- a formal field split into clause lines ----
// Display math does not wrap, so a long semantics card must be broken at its
// ';' separators; each clause becomes its own line, flush with the body margin.
#let formalrows(rows) = block(above: 0pt, below: 0pt, width: 100%)[
  #v(r-secbody)
  // The book sets top-edge/bottom-edge to cap-height/baseline, which is right for
  // running prose but makes every line box far shorter than a math line that
  // carries sub/superscripts -- consecutive clauses then overlap. Restore real
  // ascender/descender boxes, and lay the clauses out as ONE paragraph joined by
  // linebreaks so a single leading governs every line: a grid would add its own
  // row gutter on top of the leading and give two different rhythms in one block.
  #set text(top-edge: "ascender", bottom-edge: "descender")
  // typst's leading is ADDED to the line box (which is already about
  // ascender+descender = 1.2em), so 1.30em produced a 24pt pitch and the clauses
  // looked double-spaced. 0.30em gives a ~13pt pitch: single-spaced but clear.
  #set par(justify: false, leading: 0.30em, spacing: 0pt)
  #for (i, r) in rows.enumerate() {
    if i > 0 { linebreak() }
    r.at(0)
  }
]

// ---- section label: one gap above, one below, never inside a paragraph ----
#let seclabel(txt) = block(above: 0pt, below: 0pt, width: 100%, sticky: true)[
  #v(r-sec)
  #text(size: sz-label, weight: "bold", fill: muted, tracking: 0.13em)[#upper(txt)]
  #v(r-secbody)
]

// ---- MATH / PHYS paragraph ----
#let prosepara(label, body) = block(above: 0pt, below: 0pt, width: 100%)[
  #set par(justify: true, leading: 0.75em, spacing: 0.50em)
  #text(size: sz-prose, style: "italic", fill: body-ink)[
    #text(size: sz-label, weight: "bold", style: "normal", fill: muted, tracking: 0.09em)[#label.]
    #h(0.42em)#body
  ]
]

// ---- block heading: id + title left, kind + verification pill right, hairline ----
#let blockhead(id, title, kind, card, badge) = block(
    breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #set par(spacing: 0pt)
  #v(r-block)
  #heading(level: 2, numbering: none)[#text(fill: accent(kind))[#id#h(0.60em)#title]]
  #v(0.16em)
  // the pill is a filled box; without a small right inset its corner sits ~1.3pt
  // past the text edge and every page reports a margin overshoot.
  #align(right)[#block(inset: (right: 1.8pt))[
    #text(size: sz-meta, fill: muted)[#kind#h(0.28em)·#h(0.28em)#card#h(0.52em)#pill(badge)]
  ]]
  #v(0.24em)
  #line(length: 100%, stroke: (paint: accent(kind), thickness: 0.7pt))
  #v(r-rule)
]

// ---- curated prose (@math / @phys): italic running text, never math mode ----
// Each description carries its own qualifier, so a reader can tell the
// mathematical summary from the physical reading at a glance: "Math:" / "Phys:".
#let cardprose(lbl, txt) = block(above: 0pt, below: 0pt, width: 100%)[
  #v(r-para)
  #set par(justify: true, leading: 0.72em, spacing: 0pt)
  #text(size: sz-prose, style: "italic", fill: body-ink)[
    #text(size: sz-label, weight: "bold", style: "normal", fill: muted)[#lbl:]
    #h(0.45em)#txt
  ]
]

#let cardsection(txt) = seclabel(txt)

// ---- the @stmt of a T.* block ----
#let stmtbody(txt) = block(above: 0pt, below: 0pt, width: 100%, inset: (left: 0.85em))[
  #set par(justify: true, leading: 0.72em, spacing: 0pt)
  #text(size: sz-type, fill: body-ink)[#txt]
]

// ---- the @semantics of a D.* block: the defining equations ----
#let semantics(txt) = block(above: 0pt, below: 0pt, width: 100%, inset: (left: 0.85em))[
  #set par(justify: true, leading: 0.72em, spacing: 0pt)
  #text(size: sz-type, fill: body-ink)[#txt]
]

// ---- the @basis line ----
#let basisline(txt) = block(above: 0pt, below: 0pt, width: 100%)[
  #v(r-sec)
  #text(size: sz-meta, fill: muted)[#text(weight: "bold")[BASIS]#h(0.5em)#txt]
]

// ---- TYPE: one grid per block.  An item of length 1 is a record header that
// spans both columns, so every row keeps the same gutter and no two groups of
// type rows can end up flush against each other.
#let typerows(items) = block(above: 0pt, below: 0pt, width: 100%)[
  #grid(
    columns: (auto, 1fr),
    column-gutter: 0.95em,
    row-gutter: r-math,
    align: (right + horizon, left + horizon),
    inset: (left: 0.85em),
    ..items.map(it => if it.len() == 1 {
      (grid.cell(colspan: 2, align: left, inset: (top: 0.46em, bottom: 0.04em))[
        #text(size: sz-type, weight: "bold")[#mstrut#it.at(0)]
      ],)
    } else {
      (text(size: sz-type)[#mstrut#it.at(0)#h(0.16em):], text(size: sz-type)[#mstrut#it.at(1)])
    }).flatten(),
  )
]

// ---- STATEMENTS: one per line ----
#let statements(rows) = block(above: 0pt, below: 0pt, width: 100%)[
  #grid(columns: (1fr,), row-gutter: r-math, inset: (left: 0.85em), ..rows.map(r => [#mstrut#r]))
]

// ---- PROOF: step on the left, citation flush right ----
#let proofsteps(rows) = grid(
  columns: (1fr, auto),
  column-gutter: 1.35em,
  row-gutter: r-math,
  align: (left + horizon, right + horizon),
  ..rows.map(((st, ci)) => (
    block(inset: (left: 0.85em))[#text(size: sz-proof)[#mstrut#st]],
    text(size: sz-cite, fill: faint)[#mstrut#ci],
  )).flatten(),
)

#let qedmark() = block(above: 0pt, below: 0pt, width: 100%)[
  #v(r-qed)
  #align(right)[#text(size: 8.0pt)[■]]
  #v(r-after)
]

// ---- PROOF chain: conceptual step left, its citations right ----
#let proofchain(rows) = grid(
  columns: (1fr, auto),
  column-gutter: 1em,
  row-gutter: 0.62em,
  align: (left + horizon, right + top),
  inset: (left: 0.85em),
  ..rows.map(r => (
    // The left cell is a full-width block so a long symbolic chain WRAPS inside
    // its own column: inline math otherwise grows the column and collides with
    // the right-aligned citation list.
    block(width: 100%, inset: (left: 0pt))[
      #text(size: sz-proof, fill: body-ink)[#r.at(0)]
    ],
    text(size: sz-cite, fill: faint)[#r.at(1)],
  )).flatten(),
)

// ---- appendix heads ----
#let apphead(txt) = block(above: 0pt, below: 0pt, width: 100%)[
  #text(size: 12pt, weight: "bold", fill: navy)[#txt]
]

#let appnote(txt) = block(above: 0pt, below: 0pt, width: 100%)[
  #v(0.22em)
  #set par(justify: true)
  #text(size: 8pt, fill: muted)[#txt]
  #v(0.42em)
  #line(length: 100%, stroke: (paint: navy, thickness: 0.7pt))
  #v(0.30em)
]

// ---- Appendix B: symbol master table ----
#let symrows(rows) = table(
  columns: (auto, 1fr, auto),
  inset: (x: 4pt, y: 2.2pt),
  stroke: (bottom: 0.25pt + rgb("#E4E7EC")),
  align: (left + horizon, left + horizon, right + horizon),
  text(size: 6.9pt, weight: "bold", fill: muted)[SYMBOL],
  text(size: 6.9pt, weight: "bold", fill: muted)[INTRODUCED IN],
  text(size: 6.9pt, weight: "bold", fill: muted)[BLOCK],
  ..rows.map(((s, t, i)) => (
    text(size: 8.2pt)[#s],
    text(size: 7.4pt)[#t],
    text(size: 7.4pt, fill: muted)[#i],
  )).flatten(),
)

// ---- cover ----
// The cover block must be width: 100%: with the default auto width it
// shrink-wraps to its widest line and sits at the left margin, so the inner
// align(center) has no spare width to centre in (measured: content centred on
// x=410px while the page centre is 578.5px).
#let cover(title, sub, author, lines) = block(
    above: 0pt, below: 0pt, width: 100%, height: 100%)[
  #v(0.5cm)
  #align(center)[
    #text(size: 8.6pt, fill: muted, tracking: 0.24em)[CORPUS]
    #v(12pt)
    #text(size: 26pt, weight: "bold", fill: navy)[#title]
    #v(9pt)
    #text(size: 11.8pt, fill: body-ink)[#sub]
    #v(10pt)
    #text(size: 10.4pt, fill: body-ink)[#author]
    #v(15pt)
    #line(length: 36%, stroke: (paint: crimson, thickness: 1pt))
    #v(15pt)
    #for l in lines [#text(size: 8.3pt, fill: muted)[#l] #linebreak()]
  ]
  #v(1fr)
  #align(center)[
    #block(width: 78%)[#text(size: 7.5pt, fill: faint)[
      Every statement is locked in the specification files. Stratum 0 is verified
      by six independent kernels; Stratum 1 and above by the fresh kernel replay,
      with the six-kernel sweep deferred. The raw Lean ledger is in Appendix A.
    ]]
  ]
]

// ---- the stratum chapter: one page break, one big serif name, one running header ----
// The running header prints the era and the stratum of the page it sits on, so the
// state is updated by the chapter opener and read by the page header.
#let stratum-state = state("stratum", ("Era 0 — Informational", "Bitic"))

#let stratumhead(name, eraline, strataline) = {
  // the state is set BEFORE the break: the running header of a page is read at the
  // page start, so an update after the break would still print the previous stratum
  stratum-state.update((eraline, name))
  pagebreak()
  block(above: 0pt, below: 0pt, width: 100%)[
    #v(0.30cm)
    #heading(level: 1, numbering: none, outlined: true)[
      #text(size: 24pt, weight: "bold", fill: navy)[#name]]
    #v(0.28em)
    #text(size: 9.5pt, fill: muted)[#eraline#h(0.55em)·#h(0.55em)#strataline]
    #v(0.55em)
    #line(length: 100%, stroke: (paint: crimson, thickness: 1pt))
    #v(0.55em)
  ]
}

// ---- appendix: raw kernel ledger ----
#let appendixrows(rows) = table(
  columns: (23%, 61%, 16%),
  inset: (x: 5pt, y: 2.6pt),
  stroke: (bottom: 0.3pt + rgb("#E4E7EC")),
  align: (left + horizon, left + horizon, left + horizon),
  text(size: 6.9pt, weight: "bold", fill: muted, tracking: 0.06em)[DECLARATION],
  text(size: 6.9pt, weight: "bold", fill: muted, tracking: 0.06em)[RAW LEAN SIGNATURE],
  text(size: 6.9pt, weight: "bold", fill: muted, tracking: 0.06em)[AXIOMS],
  ..rows.map(((n, t, a)) => (
    text(size: 7.1pt, font: "DejaVu Sans Mono", hyphenate: false)[#n],
    text(size: 7.1pt, font: "DejaVu Sans Mono", hyphenate: false)[#t],
    text(size: 7.1pt, font: "DejaVu Sans Mono")[#a],
  )).flatten(),
)

#let book(doc) = {
  set page(paper: "a4", margin: (top: 23mm, bottom: 23mm, left: 25mm, right: 25mm))
  set text(size: 9.8pt, font: "New Computer Modern", fill: ink,
    top-edge: "cap-height", bottom-edge: "baseline")
  set par(justify: true, leading: 0.66em, spacing: 0.58em)
  set heading(numbering: none)
  set math.equation(numbering: none)
  show math.equation: set text(font: "New Computer Modern Math")
  show heading.where(level: 2): it => block(above: 0pt, below: 0pt, width: 100%)[
    #text(size: sz-head, weight: "bold")[#it.body]
  ]
  // the contents group the block entries under their Era and Stratum chapter: the
  // chapter is a level-1 entry and every block a level-2 entry below it, so the
  // outline's own indent and leader render the nesting.  No custom entry rule: the
  // entry field names differ between typst versions and the default already prints
  // the leader and the page number.

  show heading.where(level: 1): it => it.body
  set page(
    header: context {
      if counter(page).get().first() >= 2 {
        context {
          let (eraline, name) = stratum-state.get()
          let era = if eraline.starts-with("Era ") { eraline.split("—").at(0).trim() } else { eraline }
          align(right)[#text(size: 7.2pt, fill: faint)[Qubiticks v3 · #era · #name]]
        }
      }
    },
    footer: context {
      align(center)[#text(size: 8pt, fill: faint)[#counter(page).display()]]
    },
  )
  doc
}
