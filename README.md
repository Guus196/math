# Hi, I'm Jasper.

I love coding with AI. After building a few software projects, I started wondering what I could do with the same tools in mathematics.

I'm still learning how to do research-level math. I couldn't have developed these arguments on my own. I worked mostly with GPT Astra models, with help from Claude Opus, to explore ideas, look for counterexamples, write proofs and formalize parts of the work in Lean.

## Papers

Both papers ask what happens to a Littlewood–Richardson coefficient when we multiply every part of each partition by the same integer. Write the new coefficient as P(t).

| Paper | Question |
| --- | --- |
| [Stretching Littlewood–Richardson coefficients of value three](papers/ktt-three/) | If P(1) = 3, are the only possibilities 2t + 1 and (t + 1)(t + 2)/2? |
| [Fixed-multiplicity finiteness for ordinary Littlewood–Richardson stretching](papers/ktt-finiteness/) | If we fix P(1) at any positive integer, can only finitely many polynomials occur across all ranks? |

These are proposed proofs. I’d especially welcome feedback on the geometric arguments. If you spot a gap, please open an issue with the section and the step you’re concerned about.

Guus Adema’s follow-up manuscript gives a proposed rank-independent degree bound and derives both the finiteness and value-three assertions. The proof was developed with GPT-6.3 Astra and Claude Opus 5.5. [A degree bound for stretched Littlewood–Richardson coefficients](papers/ktt-degree-bound/)

## What you can check

The [Lean supplement](formal/) includes a useful shortcut. For any one triple with P(1) = 3, the two proposed formulas cover that triple exactly when P(3) ≤ 10. Lean also verifies the reduction of general finiteness to a uniform degree bound, and proves strict positivity for a family with examples in every degree from two onward.

The [replay](verification/lean.txt) covers 260 modules and reports on 57 selected statements. The geometric arguments for the general bounds still need independent review. You can [inspect the statements](formal/lean/ReviewDay12.lean) and reproduce the checks with Lean 4.19.0 and Python 3.10 or later.

```sh
cd formal
python3 replay.py
```
