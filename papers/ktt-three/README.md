# Stretching Littlewood–Richardson coefficients of value three

Jasper Groen · Version 0.2 · 12 December 2026

[Paper](ktt-three.pdf) · [LaTeX](ktt-three.tex) · [Lean supplement](../../formal/)

Theorem 1.1 proposes an exact classification at multiplicity three. The two formulas give 7 and 10 at scale three. Proposition A.8 shows independently that any exception would give at least 11 at that scale.

The [scale-three criterion](../../formal/lean/PlaneThree.lean), [lower bound for an exception](../../formal/lean/ThreeStack.lean) and [classification under cubic growth](../../formal/lean/InteriorThree.lean) are formalized. This includes all output partitions with at most four nonzero parts. The uniform inequality P(3) ≤ 10 remains open in Lean.

Run pdfLaTeX three times on the source to rebuild the paper. The [companion paper](../ktt-finiteness/) studies finiteness for every positive multiplicity.
