# Guide for reviewers

This manuscript and its verification materials were generated with OpenAI ChatGPT and Codex. No human has audited the argument, the code or the correspondence between them. The full result is a proposed proof. Lean verifies only part of the argument.

Lean checks the equivalence between a short statement and the project conjecture. The main proof still has an unproved premise in Lean. The finite computation is a separate C++ program that reruns the search. There is no independently verified trace of all its pruning decisions.

Run these commands from the repository root. Equation numbers refer to [the manuscript](StrictMonotonicity.pdf).

## 1. Decide what theorem you mean

Before opening the Lean proof, write down the statement in your own words. Then read **only the first 31 lines** of `CheckStatement.lean` through `claim`. These definitions use ordinary mathlib objects and no Hilbert project definitions.

| Item | Check against the paper |
|---|---|
| `S` | Three polynomial variables over the complex numbers. Indices 0, 1, 2 denote $x,y,z$. |
| `admissible` | $S/I$ is finite dimensional of dimension $\ell$. The condition $x^n\in I\iff m\le n$ fixes the least pure power. Every nonzero term belongs to the ideal. |
| Last line of `admissible` | For $i<j$, membership of $uX_j$ implies membership of $uX_i$. In particular $uz\in I$ implies $ux,uy\in I$. Check this direction yourself. |
| `dimensionAt` | $\dim_{\mathbb C}\operatorname{Hom}_S(I,S/I)$. The arrow is $S$-linear. The dimension is over $\mathbb C$. |
| `claim` | For every $m\ge1$ and $\ell\ge\binom{m+3}{3}$, **each** admissible $I$ has some strictly better $J$ at exponent $m+1$ and the **same** length. |

There is no requirement that $J$ contain $I$. The class is defined by strong stability. If your intended theorem uses Borel fixedness, you must accept or verify the characteristic-zero equivalence, with this choice of variable order. Likewise the identification of the Hom space with the Hilbert-scheme tangent space is a mathematical interpretation external to this check.

**Why the quantifiers work.** Choose a maximizing $I$ to pass from the pointwise statement to strict increase of maxima. Conversely choose a maximizing $J$ to beat every $I$. Check `feasible`, `finiteT` and `attained` in the Lean output. They address vacuous classes, infinite dimension and the meaning of the supremum. In the original project the key passage is `max_iff_step` in `Hilbert/Feasible.lean`.

## 2. Check the proposition and the proof separately

Start with a clean checkout. The project uses Lean and mathlib 4.24.0. With elan, Git and network access for the dependencies, run these commands in Bash.

```bash
set -e
lake update
lake exe cache get
lake build
lake env lean CheckStatement.lean
lake env lean Audit.lean > local-audit.txt
tail -25 local-audit.txt
```

Look for these declarations. The type printed after a declaration is what Lean has checked.

```lean
HumanReview.same_statement : claim ↔ Hilbert.MaximumConjecture
Hilbert.final_reduction : Hilbert.MaximumConjecture ↔ Hilbert.Outstanding
Hilbert.sufficient (bound : Hilbert.GapBound) : Hilbert.MaximumConjecture
```

The first declaration checks the translation. The second is an equivalence. The third takes a proof of `GapBound` as an argument. **None is an unconditional proof of the conjecture.** The current axiom lists contain at most `propext`, `Classical.choice` and `Quot.sound`. Reject `sorryAx` or any unexplained extra axiom. A hypothesis in the type never needs to appear on the axiom list.

As a negative control, create a separate file with these two lines. Run it with `lake env lean Negative.lean`. Expect a type mismatch, since the argument to `sufficient` is missing.

```lean
import Hilbert
example : Hilbert.MaximumConjecture := Hilbert.sufficient
```

For a completed proof, demand a named theorem whose entire type is `Hilbert.MaximumConjecture`. Inspect its type with `#check` and its dependencies with `#print axioms`. A clean build alone cannot tell you which proposition was proved.

## 3. Reproduce the finite computation

From the same directory run the following. Use a C++17 compiler with signed 128-bit arithmetic and undefined-behaviour sanitizer support. Keep assertions enabled.

```bash
set -e
cd certificate
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined \
    verify_monotonicity.cpp -o verify
./verify 4 4
./verify > rerun.txt
diff -u verified.txt rerun.txt
tail -3 rerun.txt
cd ..
```

Expect a successful exit, an empty diff and the last line `range 1 .. 999 unresolved 0`. The full run visits 1,240,990,505 intervals and tests 1,643,504 complete tuples. It also checks 10,240 normalized inequalities for the large-exponent argument. The interval count includes internal nodes. It does not count individual ideals.

## 4. Check whether a successful run means what the proof needs

Start with this invariant. **If a counterexample exists, the search must retain at least one possible representation of it until a proved inequality eliminates it.** For each `return`, `continue` or `break`, identify that inequality. For a paper-to-code audit use this order in `certificate/verify_monotonicity.cpp`.

| Function | Audit question |
|---|---|
| `run` | Why does padding reduce to $\ell=C_r(s')+D-q$? Check the range $r\le D<4r$, $0\le q<r$, the early break and the sign of $G$ against (8) and §5.1. |
| `interval` | From (9), why is $t(m)\le s<s'$? Check that the left endpoint gives an **upper** bound for $A$, the right endpoint a **lower** bound for $K$, and that $B$ bounds the whole interval. The two children must cover every integer in it. |
| `power` | In (13) and (14), subtract linear terms and check positivity before cubing. The factors 9 and 72 come from $2\gamma^3$ and $2(2\gamma)^3$. An equality cannot eliminate a case. |
| `endblock` and `discrete` | Compare with (15) and (20). Check the permitted indices, the upward rounding of the square root and the weights, and that a skipped test allows the case to continue. |
| `enumerateW` and `enumerateE` | Match the strict width inequalities, volume budget, excess restriction and final loss to §5.3 and (8). An undecided tuple must cause a failure. |
| `normalized_boxes` | Match the four rows and 2,560 intervals per row to §4. Check the analytical steps that reduce every $m\ge1000$ to the tests. |
| `main` | Check that the default run really includes 1 through 999 and returns nonzero if any cases survive. |

The most important manual work is justifying (4), (5), (8) and the two weighted estimates (13)–(14). A reproducible program cannot establish those implications on its own.

## 5. Try a small independent calculation

Run `python3 check_four.py` from the project directory. It checks all four lengths left by `maximum_four` using Python integers, direct enumeration of widths and excesses, and (8). It omits the interval search and all weighted tests. It uses the excess restriction only when adjacent widths differ by one. This keeps a larger set of candidates and makes the test conservative.

| $\ell$ | $G$ | Minimum left side of (8) | Upper bound for $M_4$ | Lower bound for $M_5$ |
|---:|---:|---:|---:|---:|
| 44 | 2 | 7 | 352 | 362 |
| 45 | 5 | 7 | 361 | 365 |
| 48 | 1 | 7 | 388 | 400 |
| 49 | 4 | 9 | 393 | 403 |

For example, at $\ell=45$ the comparison widths $(6,4,3,2,1)$ give $C=41$ and $F=115$. Therefore $G=3\cdot45-15-115=5$. A failure would require loss at most 5. The smallest enumerated loss is 7, giving $9\cdot45-30-2\cdot7=361$ against $3\cdot45+2\cdot115=365$.

The last line is a deliberate negative control. Remove the consecutive-width restriction and $\ell=49$ admits the spurious tuple $w=(4,3,2,1)$, $e=(10,10,6,3)$. Its loss is 2. Check why it is impossible. When $w_0=w_1+1$, the excess in the first slice must cover that of the second plus at least the average excess of the second slice. Thus $3e_0\ge4e_1$, which here would require $30\ge40$. This is a concrete check on one pruning rule.

**Scope of this review.** The accompanying equivalence file was compiled locally against the matching Lean project modules. The C++ output was reproduced with GCC 14.2.0 and compared with `verified.txt`. The Python calculation checks these four lengths conditional on the paper's inequalities. Full formal verification of the mathematical and computational steps described in §7.4 remains outstanding.
