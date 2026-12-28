# Verification record

This manuscript and its verification materials were generated with OpenAI ChatGPT and Codex. No human has audited the argument, the code or the correspondence between them. The full result is a proposed proof. Lean verifies only part of the argument.

The companion paper is StrictMonotonicity.pdf. Sections 1–6 give the unrestricted computer-assisted argument. Section 7 explains the direct construction and the Lean results. This repository contains the two checks separately.

**The Lean formalization is incomplete.** The full proposition is `Hilbert.MaximumConjecture`. The unproved sufficient bound is `Hilbert.GapBound`. No C++ result is imported into Lean.

## Build and audit Lean

The project pins Lean and mathlib to version 4.24.0. With elan and Git installed, run the following in the project root.

```sh
lake update
lake exe cache get
lake build
lake env lean CheckStatement.lean
lake env lean Audit.lean
```

All project sources were compiled locally, in dependency order, with Lean 4.24.0 and matching mathlib compiled modules. The supplied `audit.txt` is the output of running Lean on `Audit.lean`. The audit lists the types of the principal declarations and their axiom dependencies. No project binaries or precompiled proofs are shipped. There are no proof holes, user axioms or native proof evaluation. The largest axiom set printed is `[propext, Classical.choice, Quot.sound]`.

## What to inspect

In `Hilbert/Statement.lean` the ring is the complex polynomial ring on three variables, ordered by indices 0, 1, 2. The tangent invariant is the complex dimension of the actual module of linear maps from the ideal to its quotient ring. The Borel condition is expressed as monomiality and strong stability. The identification of this class with group-theoretic Borel fixedness in characteristic zero is external. `Hilbert/Maxima.lean` defines the maximum, proves attainment for each nonempty class, and states the conjecture.

Write $r=m+1$, $H(t)=\binom{t+2}3$ and $V(r,d)=H(d)-H(d-r)$. The comparison concerns $m\ge1$ and $\ell\ge H(r)$.

| Lean declaration in namespace Hilbert | Result |
|---|---|
| `first_maximum`, `maximum_two`, `maximum_three` | Strictness for every feasible length when $m=1,2,3$ |
| `maximum_four` | Strictness at $m=4$ except for the four lengths 44, 45, 48 and 49 |
| `first_43` | Every feasible comparison for $\ell\le43$ |
| `maximum_slim` | For $d\ge r$, strictness for $\ell\ge V(r,d)$ as soon as $4d(d-r)\ge r^2$ |
| `comparison_lower` | The full lower value in (21), even with an arbitrary nonnegative length of the prolonged column |
| `near_equality` | If $m\ge2$ and the deficit in the uniform bound is at most one, the entire staircase is a slab |
| `slab_step` | Strictness at every feasible $\ell=V(m,a)$ with $a\ge m$ |
| `tie_step` | Strictness when the comparison value ties or beats the uniform upper bound, for $m\ge2$ |
| `tangent_obstruction`, `exact_deficit` | The exact rank formula and deficit in Section 7.4 |
| `Boxes.normalized`, `Boxes.meaning` | The 10,240 normalized integer comparisons of Section 4, checked by kernel reduction |
| `final_reduction` | Equivalence of the full conjecture with `Outstanding` |
| `sufficient` | A proof of `GapBound` would imply `MaximumConjecture` |

The original `Remaining` reduction and intermediate reductions are retained as earlier, weaker results. The strongest unconditional equivalence is in `Hilbert/Outstanding.lean`. The exact target inequality is in `Hilbert/Gap.lean`.

## What remains to formalize

The missing argument must establish the strict deficit inequality for the residual ideals. The proposed proof uses plane slices, the two kernel bounds in (4), weighted estimates (13)–(15), and scalar and finite checks. The Lean code proves the commutator obstruction identity before the diagonal splitting. It does not yet relate the ranks to the slice-by-slice estimates or certify the enumeration in Section 5. The formal implication `sufficient` has an explicit hypothesis. Its axiom audit does not discharge that hypothesis.

## Reproduce the integer certificate

The program uses C++17 signed 128-bit arithmetic. An optimized run and a second run with undefined-behaviour checks enabled both returned status zero and identical counts. The local compiler was GCC 14.2.0.

```sh
cd certificate
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined \
  verify_monotonicity.cpp -o verify
./verify > run.txt && diff -u verified.txt run.txt
```

The default run checks the normalized inequalities and all exponents from 1 to 999. The command `./verify 1 25` covers all 126 width sums requiring the final tuple enumeration. The complete run visited 1,240,990,505 intervals and tested 1,643,504 terminal tuples. Zero cases remained unresolved. The argument for unbounded exponents uses Section 4 of the paper, including its four rows of normalized tests.
