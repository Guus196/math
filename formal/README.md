# Littlewood–Richardson stretching in Lean

This supplement to the two manuscripts dated 12 December 2026 proves
polynomiality at every scale for positive multiplicity, a single-scale
classification criterion and positivity results in unbounded degree.

## What Lean proves

* **KTT 3.3 at multiplicity three.** In every rank, the two proposed laws
  exhaust the possibilities for a given triple exactly when P(3) ≤ 10.
  Lean proves the two laws under cubic growth, in particular whenever
  the output partition has at most four nonzero parts.
* **KTT 3.3 at every positive multiplicity.** Lean proves the equivalence
  between finiteness across ranks and a degree bound depending only on c.
  Section K gives a second criterion. The proposed geometric proof of
  the uniform bound is in the manuscript and has not been formalized.
* **KTT 3.1.** For wide horizontal strips with three positive content
  parts and at least three nonempty rows, `Day12Sign.tri_content_strict`
  proves strict positivity in the power basis under the width conditions
  of `WideTriContent`. For each degree d ≥ 2, `Day12Sign.every_degree_from_two`
  gives examples with strictly positive coefficients and at least three
  parts in each partition. Positivity for arbitrary triples remains open.

The [replay log](../verification/lean.txt) records 260 modules and 57
selected declarations. The Lean sources are unchanged from snapshot 02.

## Replay

Extract the complete folder. Use Python 3.10 or later and Lean 4.19.0.
With Lean on PATH, run `python3 replay.py` from the extracted folder.
Alternatively set LEAN_BIN to the absolute path of the Lean executable.
No Lake project, external Lean libraries or precompiled project files are
needed. The script checks SHA-256, compiles into a fresh temporary directory
with trust level zero and warnings as errors, and reimports the combined
sources in ReviewDay12.lean. It checks the axiom reports for the named
endpoints, allowing only propext, Classical.choice and Quot.sound. These
checks say nothing about the truth of an undischarged hypothesis. They
are not an audit of every definition or of every paper argument.

## Reading the statements

Take P(t) = c^{tν}_{tλ,tμ} in the ordinary LR model, represented by
EhrhartCells.signedStretch, and c = P(1) positive. All scales are natural.
See lean/ReviewDay12.lean and endpoints.txt for the selected declarations.
sources.tsv maps modules back to the original snapshot, including
byte-identical aliases. Source comments may mention earlier stages or
external papers. Only the Lean statements are part of this verification.

* PolyExact, PolyRows and PolyNewton give polynomiality at every scale,
  a degree bound by output length, and interpolation. RankSharp exhibits
  boundaries attaining the rank bound. SixSamples computes coefficients
  through degree six under the growth bound. It does not settle their signs.
* TriContentEven proves strict positivity for a family of wide horizontal
  strips with three positive content parts. The hypotheses on widths matter.
* BaryCore proves the multiplicity-one case. PairLaw classifies c through
  three in rank four. ThreeStack and FlatsPair give all-rank alternatives.
* ArraysCore and FlatsCode combine in CoreVisibility. General finiteness
  is equivalent to an arbitrary growth exponent depending only on c on
  the remaining core boundaries that fail BaseVisible. For each c the
  proof takes the maximum needed over finitely many possible divisors
  by bounding it with a finite sum. The missing uniform bound is open.
* EffLeanMain gives a separate conditional route. It needs a realization
  by pairs with axis growth, the three-flag identification above one,
  and local structural reductions including the terminal jet hypotheses.
  The arithmetic bounds computed by that induction are not claimed to
  be the maximal LR degrees.

## What this edition adds

* InteriorLR gives signed reciprocity for positive LR laws, a first
  interior scale at most d+1 for any upper growth degree d, and a
  count bound linear in c at fixed scale and degree. At c=3, a growth
  bound of degree three suffices for the two laws. It holds in
  particular for at most four nonzero parts of the output partition.
* Realize reduces a hypothetical failure to boundaries with six
  strict outer Horn inequalities. TermMain derives the effective
  conclusion under structural hypotheses on pairs and jets. The
  LR instance in Realize does not discharge those hypotheses.
* StrictSections.ktt33_iff_sections is an exact equivalence for all
  positive counts and all ranks. Read Remaining and SectionBound in
  StrictSections.lean. For each c ≥ 2 a single H must work across all
  remaining boundaries. At some positive scale admitting a relative
  interior hive one needs a feasible integral slack pattern retaining
  between 1 and c−1 base hives. Either the restricted slack differences
  span dimension at most H or at most 2H hives at that scale are lost.
  The parent fibre supplies the differences. The tight rows are those
  where every retained point meets the cut at equality. If finiteness
  fails, one fixed c defeats every H, simultaneously on both tests at
  every such scale of a boundary that may depend on H. Existence of
  the required uniform H remains open. This reduction and the earlier
  array-core reduction do not assert the same exceptional class.

This supplement was developed with AI assistance, including Opus 5.5
and GPT-6.3 Astra. It does not formalize the geometric argument in the
companion paper. No paper claim is imported as an axiom.
