# A degree bound for stretched Littlewood–Richardson coefficients

Guus Adema · Version 0.1 · 13 December 2026

Proof developed with GPT-6.3 Astra and Claude Opus 5.5.

[Paper](ktt-degree-bound.pdf) · [LaTeX](ktt-degree-bound.tex) · [Lean supplement](../../formal/)

The manuscript proposes a rank-independent degree bound `D(c)` for ordinary Littlewood–Richardson stretching at each positive multiplicity `c = P(1)`. It derives finiteness of the stretching polynomials at fixed multiplicity and gives the two laws at `c = 3`, namely `2t + 1` and `(t + 1)(t + 2)/2`.

The proof builds on Jasper Groen’s [finiteness](../ktt-finiteness/) and [value-three](../ktt-three/) manuscripts. Sections 4 and 6 give the residual monodromy and cokernel recovery arguments. Section 7 bounds both degrees using a joint count of one-forms.

The geometric argument awaits independent expert review. Section 6 uses [Belmans and Petrella’s preprint](https://arxiv.org/abs/2610.03302v1). The existing Lean supplement verifies the [reduction to bounded degree](../../formal/lean/PolyKTT.lean) and [the value-three classification under cubic growth](../../formal/lean/InteriorThree.lean).

To rebuild the PDF, run `tectonic -X compile ktt-degree-bound.tex` in this directory.
