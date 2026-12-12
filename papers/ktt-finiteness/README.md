# Fixed-multiplicity finiteness for ordinary Littlewood–Richardson stretching

Jasper Groen · Version 0.2 · 12 December 2026

[Paper](ktt-finiteness.pdf) · [LaTeX](ktt-finiteness.tex) · [Lean supplement](../../formal/)

Theorem H.3 proposes a uniform degree bound for each fixed positive multiplicity. Section B explains why such a bound would yield only finitely many stretching polynomials. Section K gives a second criterion using sections of hive fibres.

Lean verifies [the reduction to bounded degree](../../formal/lean/PolyKTT.lean) and [the section criterion](../../formal/lean/StrictSections.lean). The existence of a uniform bound remains open in Lean. The proposed geometric proof is in the paper.

Run pdfLaTeX three times on the source to rebuild the paper. The [companion paper](../ktt-three/) studies the exact list for multiplicity three.
