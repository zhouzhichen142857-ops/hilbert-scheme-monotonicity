# Strict monotonicity of local tangent-space maxima in three variables

[![Paperlane Lean build](https://pragyaangaur.dev/paperlane/lean/zhouzhichen142857-ops/hilbert-scheme-monotonicity.svg)](https://pragyaangaur.dev/paperlane/lean/zhouzhichen142857-ops/hilbert-scheme-monotonicity.html)

The badge links to the latest checked commit. For [Hexagon 2612.10611v3](Monotonicity.pdf), use [the revised Lean project](Monotonicity_Lean.zip) and [result mapping](paperlane.json). The root Lake project is older. A successful root build alone does not verify the archive or the external C++ computation.

> **AI-generated research draft · no human audit**
>
> This manuscript and its verification materials were generated with OpenAI ChatGPT and Codex. No human has audited the argument, the code or the correspondence between them. The full result is a proposed proof. Lean verifies only part of the argument.

**Contributor** · [Zhichen Zhou](https://orcid.org/0009-0003-2625-4471)

[Read the paper](StrictMonotonicity.pdf) · [LaTeX source](StrictMonotonicity.tex) · [Verification record](VERIFICATION.md) · [Guide for reviewers](HumanAudit.md)

## Claim

For Borel-fixed ideals of colength $\ell$ in $\mathbb C[x,y,z]$, let $M_m(\ell)$ be the largest tangent dimension among those for which $x^m$ is the first pure power of $x$ in the ideal. The manuscript proposes that

$$
M_m(\ell)<M_{m+1}(\ell)\qquad (m\ge 1,\ \ell\ge\binom{m+3}{3}).
$$

This is the three-variable instance of [Conjecture C of Ascott, Rezaee and Zhou](https://arxiv.org/abs/2506.17704). The argument compares plane slices with triangular staircases and bounds the ranks of the resulting compatibility equations.

## What has been checked

| Evidence | Scope |
|---|---|
| [Statement comparison](CheckStatement.lean) | Lean proves that the separately stated pointwise claim is equivalent to the project's maximum conjecture. |
| [Lean results](audit.txt) | All feasible lengths for the first three comparisons, all feasible comparisons through length 43, and additional ranges described in Section 7. |
| [Unfinished implication](Hilbert/Gap.lean) | The theorem `Hilbert.sufficient` takes `Hilbert.GapBound` as a hypothesis. The project supplies no proof of that hypothesis. |
| [Integer computation](certificate/verify_monotonicity.cpp) | A separate C++ program checks Section 4's normalized tests and the finite search in Section 5. Its output has not been imported as a Lean proof. |

The [review guide](HumanAudit.md) explains how to examine the estimates, the pruning decisions, and a four-length [Python cross-check](check_four.py). Reports of mathematical gaps, implementation errors or counterexamples are welcome.

## Reproduction

The root is both the Lean project and the location of the standalone pdfLaTeX source. See [VERIFICATION.md](VERIFICATION.md) for tool versions, commands and expected results. With pdfLaTeX and the packages listed in the preamble, compile the paper twice.

```sh
pdflatex -halt-on-error StrictMonotonicity.tex
pdflatex -halt-on-error StrictMonotonicity.tex
```
