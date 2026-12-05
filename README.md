# A Certified Lower Bound of 229/125 = 1.832 for Erdős Problem #1038

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--05--000054-brightgreen)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000054&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24862416.svg)](https://doi.org/10.5281/zenodo.24862416)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

## Abstract & Main Result

In 1958, Paul Erdős, Fritz Herzog, and George Piranian posed the problem of determining the extremal Lebesgue measure of the sublevel set $`\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\}`$ as $`f`$ ranges over all nonconstant monic real polynomials whose roots are all real and lie in $`[-1, 1]`$ (**Erdős Problem #1038**):

```math
c_{1038} := \inf \Bigl\{ \mu\bigl(\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\}\bigr) : f \in \mathbb{R}[X] \text{ monic},\; f \ne 1,\; \text{all roots of } f \text{ in } [-1, 1] \Bigr\}.
```

While the corresponding supremum was settled at $`2\sqrt{2}`$ by Terence Tao (Dec. 2025), the exact value of the infimum $`c_{1038}`$ remains open, bounded above by the balayage extremal value $`c_* \approx 1.8344305 < 1.835`$.

We establish and mechanically verify in **Lean 4 (`v4.36.0`)** a new lower bound of $`229 / 125 = 1.832`$:

> **Theorem 1 (Pointwise Sublevel Measure Lower Bound).**
> For every nonconstant monic polynomial $`f \in \mathbb{R}[X]`$ all of whose roots are real and lie in $`[-1, 1]`$, the sublevel set $`\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\}`$ has Lebesgue measure at least $`229 / 125 = 1.832`$.

```math
\mu\bigl(\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\}\bigr) \ge \frac{229}{125} = 1.832.
```

> **Corollary 2 (Infimum Lower Bound & Strict Improvement).**
> Taking the infimum over all admissible polynomials gives $`c_{1038} \ge 229 / 125 = 1.832`$, strictly improving on Terence Tao ($`2^{4/3} - 1 \approx 1.5198421`$, Dec. 2025), Hua Xu ($`1.806304`$, May 2026), the Erdős Problems forum bound ($`1.814605`$), and Carlos Toledo ($`1.828`$, 2026). This closes **99.23%** of the gap $`[2^{4/3} - 1,\, c_*]`$ and **62.20%** of Toledo's remaining gap $`[1.828,\, c_*]`$, leaving at most $`0.0024305`$ to $`c_*`$.

This formally proves the exact verbatim upstream theorem `Erdos1038.erdos_1038.variants.inf_lowerBound` from `FormalConjectures/ErdosProblems/1038.lean` together with our stronger `229 / 125` pointwise and infimum bounds and strict separation `1828 / 1000 < c_{1038}`.

The entire proof is 100% elementary — using zero complex analysis and zero abstract potential theory — and is mechanically verified in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)**, with **zero `sorry`**, **zero `admit`**, **zero `axiom`**, **zero `native_decide`**, **zero compiler warnings** (`lake --wfail build`), zero heartbeat or recursion-depth overrides, and strictly the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### Headline Formalized Theorems

| Theorem | Module | Mathematical Statement |
| :--- | :--- | :--- |
| `Erdos1038.sublevel_measure_lower_bound` | [`Erdos1038LowerBound.lean`](Erdos1038LowerBound.lean) | For every admissible monic $`f \in \mathbb{R}[X]`$, $`\frac{229}{125} \le \mu(\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\})`$. |
| `Erdos1038.inf_lower_bound` | [`Erdos1038LowerBound.lean`](Erdos1038LowerBound.lean) | $`\frac{229}{125} \le \inf_f \mu(\{x \in \mathbb{R} : \lvert f(x) \rvert < 1\})`$ in $`\mathbb{R}_{\ge 0}^\infty`$. |
| `Erdos1038.erdos_1038.variants.inf_lowerBound` | [`Erdos1038LowerBound.lean`](Erdos1038LowerBound.lean) | **Exact verbatim upstream statement** from `FormalConjectures/ErdosProblems/1038.lean`: $`2^{4/3} - 1 \le \inf_f \mu(\{x : \lvert f(x) \rvert < 1\})`$. |
| `Erdos1038.inf_gt_toledo` | [`Erdos1038LowerBound.lean`](Erdos1038LowerBound.lean) | Strict improvement over $`1.828`$: $`\frac{1828}{1000} < \inf_f \mu(\{x : \lvert f(x) \rvert < 1\})`$. |
| `Erdos1038.Canonical.no_two_sided_escape` | [`Canonical.lean`](Erdos1038LowerBound/Canonical.lean) | **Lemma 1:** $`E(f) = \{x : \lvert f(x) \rvert \ge 1\}`$ cannot intersect both $`(-1, 0)`$ and $`(0, 1)`$. |
| `Erdos1038.Canonical.canonical_decomp` | [`Canonical.lean`](Erdos1038LowerBound/Canonical.lean) | **Lemma 2:** Canonical reflection and exact partition into $`(a, b, R, s_{\mathrm{in}})`$ with $`a + b + R + s_{\mathrm{in}} \le \mu(S(f))`$. |
| `Erdos1038.Sweep.sweep_contradiction` | [`Sweep.lean`](Erdos1038LowerBound/Sweep.lean) | **Lemma 3:** Disjoint-hole endpoint-sweep dual contradiction criterion with explicit constant $`C_1 = 2`$. |
| `Erdos1038.Stage1Cert.stage1_lower_bound` | [`Stage1Cert.lean`](Erdos1038LowerBound/Stage1Cert.lean) | **Lemma 4 (Stage 1):** $`\frac{357}{200} < a + b + R`$ via 122 point-only pure-kernel leaves. |
| `Erdos1038.Stage2Tree.stage2_contradiction` | [`Stage2Tree.lean`](Erdos1038LowerBound/Stage2Tree.lean) | **Lemma 4 (Stage 2):** Rules out $`a + b + R + s_{\mathrm{in}} \le \frac{229}{125}`$ for $`s_{\mathrm{in}} \le \frac{47}{1000}`$ via 632 swept-density leaves. |

---

## Context & Historical Progression

The table below summarizes the progression of bounds on the infimum $`c_{1038}`$ for Erdős Problem #1038:

| Reference | Bound | Direction | Notes / Method |
| :--- | :--- | :--- | :--- |
| Erdős–Herzog–Piranian (1958) | $`< 1.991 < 2`$ | Upper | Posed Problem #1038; explicit quartic $`(x + 1)(x - 1)^3`$ |
| Pommerenke (1961) | Metric bounds | Background | Foundational metric and measure bounds for real/complex polynomial sublevel sets |
| Tao (Dec. 2025) | $`2^{4/3} - 1 \approx 1.5198421`$ | Lower | Logarithmic-potential analysis; also proved $`\sup = 2\sqrt{2}`$ and $`\inf < 1.835`$ ($`c_* \approx 1.8344305`$) |
| Hua Xu (May 2026) | $`1.806304`$ | Lower | Dual test-measure optimization ([`HKUST-AARON/Erdos-Problem-1038`](https://github.com/HKUST-AARON/Erdos-Problem-1038)) |
| Erdős Problems Forum (2026) | $`1.814605`$ | Lower | Refined dual test-measure construction ([forum thread #1038](https://www.erdosproblems.com/forum/thread/1038)) |
| Carlos Toledo (2026) | $`1.828`$ | Lower | Certified potential-theoretic subdivision ([`erdos1038-inf.pdf`](https://carlostoledo.co/paper/erdos1038-inf.pdf), [post #8700](https://www.erdosproblems.com/forum/thread/1038#post-8700)) |
| **This repository** | **`229 / 125 = 1.832`** | **Lower** | **Elementary endpoint-sweep duality + 2-stage binary split tree (754 pure-kernel Lean 4 leaves)** |

---

## Mathematical Proof Overview

Let $`f(x) = \prod_{i=1}^n (x - r_i)`$ be a monic polynomial of degree $`n \ge 1`$ with all roots $`r_i \in [-1, 1]`$. Set

```math
U(x) := \frac{1}{n} \log \lvert f(x) \rvert = \frac{1}{n} \sum_{i=1}^n \log \lvert x - r_i \rvert, \qquad S(f) := \{x \in \mathbb{R} : \lvert f(x) \rvert < 1\}, \qquad E(f) := \{x \in \mathbb{R} : \lvert f(x) \rvert \ge 1\}.
```

Every point $`x \in E(f)`$ satisfies $`U(x) \ge 0`$, and therefore $`\int U\,d\nu \ge 0`$ for every nonnegative finite measure $`\nu`$ supported on $`E(f)`$. Conversely, if a nonnegative measure $`\nu`$ supported on $`E(f)`$ satisfies $`\int \log \lvert x - t \rvert\,d\nu(x) < 0`$ for every root $`t \in [-1, 1] \setminus E(f)`$, then averaging over $`r_1, \dots, r_n`$ yields $`0 \le \int U\,d\nu < 0`$, a contradiction.

### Lemma 1: No Two-Sided Interior Escape (`Canonical.lean`)

The escape set $`E(f)`$ cannot intersect both $`(-1, 0)`$ and $`(0, 1)`$. Indeed, if $`-u \in E(f) \cap (-1, 0)`$ and $`v \in E(f) \cap (0, 1)`$ with $`u, v \in (0, 1)`$, then taking $`p = \frac{v}{u + v}`$ and $`q = \frac{u}{u + v}`$ gives $`p, q > 0`$, $`p + q = 1`$, and for every $`t \in [-1, 1] \setminus \{-u, v\}`$:

- For $`t \in [-1, -u)`$: $`p\log\lvert t + u\rvert + q\log\lvert t - v\rvert \le p\log(1 - u) + q\log(1 + v) < p(-u) + qv = 0`$.
- For $`t \in (-u, v)`$: concavity of $`\log`$ applied to $`p\frac{t+u}{v} + q\frac{v-t}{u} = 1`$ gives $`p\log\lvert t+u\rvert + q\log\lvert t-v\rvert \le p\log v + q\log u < 0`$.
- For $`t \in (v, 1]`$: $`p\log\lvert t + u\rvert + q\log\lvert t - v\rvert \le p\log(1 + u) + q\log(1 - v) < pu + q(-v) = 0`$.

Averaging over the roots contradicts $`pU(-u) + qU(v) \ge 0`$.

### Lemma 2: Canonical Reflection & Partition (`Canonical.lean`)

Replacing $`f(x)`$ by $`(-1)^n f(-x)`$ preserves monicity, degree, roots in $`[-1, 1]`$, and $`\mu(S(f))`$. By Lemma 1, we may assume $`E(f) \cap (-1, 0) = \emptyset`$. If $`\mu(S(f)) \ge 2 > \frac{229}{125}`$ we are immediately done; otherwise $`\mu(S(f)) < 2`$, and we define:

- $`a \ge 1`$: set $`a := 1`$ if $`\lvert f(-1) \rvert \ge 1`$, otherwise the unique $`a \in (1, 2]`$ with $`\lvert f(-a) \rvert = 1`$ (using strict decrease of $`\lvert f \rvert`$ on $`(-\infty, -1]`$). Then $`-a \in E(f)`$ and $`(-a, 0) \subseteq S(f)`$.
- $`R \ge 0`$: set $`R := 0`$ if $`\lvert f(1) \rvert \ge 1`$, otherwise the unique $`R \in (0, 1]`$ with $`\lvert f(1 + R) \rvert = 1`$. Then $`1 + R \in E(f)`$ and $`(1, 1 + R) \subseteq S(f)`$.
- $`b := \inf(E(f) \cap [0, \infty)) \in [0, 1)`$: since $`E(f)`$ is closed, $`b \in E(f)`$ and $`(0, b) \subseteq S(f)`$; if $`b \ge 1`$ then $`(-a, 0) \cup (0, 1) \subseteq S(f)`$ would give $`\mu(S(f)) \ge a + 1 \ge 2`$.
- $`s_{\mathrm{in}} := \mu(S(f) \cap (b, 1)) \ge 0`$.

Disjointness of $`(-a, 0)`$, $`(0, b)`$, $`S(f) \cap (b, 1)`$, and $`(1, 1 + R)`$ yields

```math
a + b + R + s_{\mathrm{in}} \le \mu(S(f)).
```

Moreover, sorting the finite set of real roots of $`f^2 - 1`$ in $`[b, 1 + R]`$ together with $`\{b, 1 + R\}`$ produces strictly increasing partition nodes $`b = z_0 < z_1 < \dots < z_M = 1 + R`$ in $`E(f)`$ such that every elementary interval $`(z_j, z_{j+1})`$ is either wholly contained in $`E(f)`$ or wholly contained in $`S(f)`$ with interior length $`\min(z_{j+1}, 1) - z_j \le s_{\mathrm{in}}`$ whenever $`z_j < 1`$.

### Lemma 3: Disjoint-Hole Endpoint-Sweep Lemma (`Sweep.lean`)

Given any contiguous monotone block partition $`b \le c_0 < c_1 < \dots < c_K = 1`$ with nondecreasing nonnegative densities $`0 \le \rho_0 \le \dots \le \rho_{K-1}`$ (extended by $`0`$ on $`(-\infty, c_0)`$), we construct a nonnegative swept measure $`\tilde{\nu}`$ supported entirely on $`E(f)`$ by keeping $`\rho(x)\,dx`$ on $`E(f)`$-intervals and linearly sweeping each $`S(f)`$-interval $`(u, v) = (z_j, z_{j+1})`$ to its two escape endpoints $`\{u, v\} \subseteq E(f)`$ via weights $`\frac{v - x}{v - u}`$ and $`\frac{x - u}{v - u}`$.

For every root $`t \in [-1, 1] \setminus E(f)`$:

- On any $`S(f)`$-interval $`(u, v)`$ with $`t \notin (u, v)`$, concavity of $`x \mapsto \log\lvert x - t \rvert`$ on $`[u, v]`$ implies the pointwise sweep difference is $`\le 0`$.
- At most one $`S(f)`$-interval $`(u, v)`$ contains $`t`$. When $`t \in (u, v)`$, we have $`t > u \ge b`$, interior length $`L_{\mathrm{in}} := \min(v, 1) - u \le s_{\mathrm{in}}`$, and every point $`x \in (u, v) \cap [c_0, 1]`$ satisfies $`x \le \min(1, t + s_{\mathrm{in}})`$. Weighted concavity of $`\log`$ yields the pointwise bound $`\log((x - u) + (t - u)) - \log\lvert x - t \rvert`$, whose integral over $`(u, u + L_{\mathrm{in}})`$ equals $`L_{\mathrm{in}} \cdot H_{\mathrm{sweep}}((t - u) / L_{\mathrm{in}})`$, where

```math
H_{\mathrm{sweep}}(r) := (1 + r)\log(1 + r) - (1 - r)\log(1 - r) - 2r\log r \qquad (r \in (0, 1)).
```

Differentiating gives $`H_{\mathrm{sweep}}'(r) = \log\frac{1 - r^2}{r^2}`$, uniquely maximized at $`r = 1/\sqrt{2}`$ where

```math
H_{\mathrm{sweep}}\!\left(\frac{1}{\sqrt{2}}\right) = 2\log(1 + \sqrt{2}) < 2\log\!\left(\frac{5}{2}\right) < 2,
```

proved elementarily from $`\sqrt{2} < 3/2`$ and $`5/2 < e`$. Combining the swept density with point masses $`w_1, w_2, w_3 \ge 0`$ at $`\{-a, b, 1 + R\} \subseteq E(f)`$ yields:

```math
w_1 \log\lvert t + a \rvert + w_2 \log\lvert t - b \rvert + w_3 \log\lvert 1 + R - t \rvert + \sum_{k=0}^{K-1} \rho_k \int_{c_k}^{c_{k+1}} \log\lvert x - t \rvert\,dx + \mathrm{sweepPen}(t)\cdot s_{\mathrm{in}} < 0 \quad (\forall t \in [-1, 1] \setminus E(f)) \implies \bot,
```

where $`\mathrm{sweepPen}(t) := 2\rho_{\mathrm{sup}}(\min(1, t + s_{\mathrm{in}}))`$ when $`s_{\mathrm{in}} > 0`$, $`t > b`$, and $`\min(1, t + s_{\mathrm{in}}) > c_0`$, and $`0`$ otherwise.

### Lemma 4: Fixed-Point Arithmetic & Two-Stage Pure-Kernel Certificates (`LogBounds.lean`, `CellEval.lean`, `Stage1Cert.lean`, `Stage2Cert00..23.lean`, `Stage2Tree.lean`)

All arithmetic in the 754 leaf certificates runs purely in Lean's kernel via `by decide` using exact `Int` arithmetic (zero `Rat`, zero `Float`, zero `native_decide`):

1. **Unified Coordinate Grid**: All split midpoints, box bounds, block edges, and adaptive $`t`$-cell endpoints are exact integers at grid denominator $`Q = 1000 \cdot 2^{17} = 131{,}072{,}000`$ ($`Q_2 = 2Q = 262{,}144{,}000`$).
2. **36-Bit Pure-Kernel Logarithm (`LogBounds.lean`)**: Fixed-point scale $`S = 2^{36} = 68{,}719{,}476{,}736`$. An unrolled 5-step binary scaling reduces any ratio $`p/q \in [2^{-32}, 2^{32})`$ into $`[1, 2)`$; a balanced depth-6 binary-tree lookup table `logTbl` supplies $`S \cdot \log((64 + j)/64)`$ for $`0 \le j \le 64`$ (self-verified inside the kernel via a single `by decide` check of the 3-term $`\mathrm{atanh}`$ telescoping sum at auxiliary scale $`S_2 = 2^{48}`$); and the 2-term $`\mathrm{atanh}`$ approximation encloses the residual to within $`14/S`$.
3. **Cell Verification (`CellEval.lean`)**: Each leaf verifies `checkLeafHeader` and partitions $`[-Q, Q]`$ into adaptive cells $`[t_L, t_R]`$ checked in chunks of at most 12 cells per `by decide` theorem using either:
   - **Method 1 (Decoupled Monotone)**: upper-bounds $`a \le a_{\max} = m_0 - b_L - R_L - s_L`$ and linearizes each logarithmic term and block integral $`\int_u^v \log\lvert x - t\rvert\,dx`$ around cell midpoint $`t_m`$ (tangent outside $`[u, v]`$, secant inside $`[u, v]`$).
   - **Method 2 (Coupled Tangent)**: retains the coupled first-order derivatives in $`(t, b, R, s)`$ around the box/cell midpoint to capture cancellation across the simplex constraint $`a \le m_0 - b - R - s`$.
4. **Two-Stage Split Trees**:
   - **Stage 1 (`Stage1Cert.lean`)**: 122 leaves (121 binary splits, max depth 16, $`K = 0`$ integral blocks, 168 cell chunks, 1,310 adaptive $`t`$-cells: 982 monotone + 328 coupled) cover $`[0, 157/200]^2`$ to prove $`a + b + R > 357/200 = 1.785`$. Consequently, any polynomial with $`a + b + R + s_{\mathrm{in}} \le 229/125`$ must satisfy $`s_{\mathrm{in}} \le 47/1000`$.
   - **Stage 2 (`Stage2Cert00..23.lean` + `Stage2Tree.lean`)**: 632 leaves (631 binary splits, max depth 30, $`K \in \{0, 5, 6, 7, 8, 9, 10, 11\}`$ monotone blocks, 3,094 cell chunks, 33,579 adaptive $`t`$-cells: 20,790 monotone + 12,789 coupled) partitioned evenly across 24 parallel shards (26–27 leaves and 1,398–1,401 cells per shard) cover $`[0, 104/125]^2 \times [0, 47/1000]`$ to rule out $`a + b + R + s_{\mathrm{in}} \le 229/125`$.

---

## Formalization Architecture & Verification

### Module Dependency Structure

The Mermaid diagram below matches the exact direct `public import` graph of all 31 Lean 4 modules (`Stage2Cert00` through `Stage2Cert23` are 24 structurally identical parallel shard modules, each importing `Erdos1038LowerBound.CellEval` and imported by `Erdos1038LowerBound.Stage2Tree`):

```mermaid
flowchart LR
    Canonical["Erdos1038LowerBound.Canonical"] --> Sweep["Erdos1038LowerBound.Sweep"]
    Canonical --> Root["Erdos1038LowerBound"]
    Sweep --> LogBounds["Erdos1038LowerBound.LogBounds"]
    Sweep --> CellEval["Erdos1038LowerBound.CellEval"]
    LogBounds --> CellEval
    CellEval --> Stage1Cert["Erdos1038LowerBound.Stage1Cert"]
    CellEval --> Stage2Cert["Erdos1038LowerBound.Stage2Cert00..23 (24 shards)"]
    CellEval --> Stage2Tree["Erdos1038LowerBound.Stage2Tree"]
    Stage2Cert --> Stage2Tree
    Stage1Cert --> Root
    Stage2Tree --> Root
```

| Module | Lines | Public Decls | Contents |
| :--- | ---: | ---: | :--- |
| [`Erdos1038LowerBound/Canonical.lean`](Erdos1038LowerBound/Canonical.lean) | 844 | 61 | Admissibility, Lemma 1 (`no_two_sided_escape`), reflection invariance, and Lemma 2 (`canonical_decomp`). |
| [`Erdos1038LowerBound/Sweep.lean`](Erdos1038LowerBound/Sweep.lean) | 1,458 | 58 | Exact block integral `Ival`, tangent/secant bounds, `H_sweep_le_two`, and Lemma 3 (`sweep_contradiction`). |
| [`Erdos1038LowerBound/LogBounds.lean`](Erdos1038LowerBound/LogBounds.lean) | 850 | 41 | 36-bit pure-kernel `logInt`, `gFromLog`, `gInt`, self-certified depth-6 `logTbl`, and soundness proofs. |
| [`Erdos1038LowerBound/CellEval.lean`](Erdos1038LowerBound/CellEval.lean) | 2,006 | 87 | Pure-`Int` cell evaluator `checkCell`/`checkCells`, Method 1 & Method 2 soundness, `leaf_contradiction`, and box-split combinators. |
| [`Erdos1038LowerBound/Stage1Cert.lean`](Erdos1038LowerBound/Stage1Cert.lean) | 2,138 | 1 | 122 Stage-1 pure-kernel leaves (168 chunks, 1,310 cells) + binary split tree proving `stage1_lower_bound` ($`357/200 < a + b + R`$). |
| [`Erdos1038LowerBound/Stage2Cert00..23.lean`](Erdos1038LowerBound/Stage2Cert00.lean) | 13,300 | 632 | 24 parallel pure-kernel shards (`545–565` lines, `26–27` leaves, `1,398–1,401` cells each; 3,094 chunks, 33,579 cells total). |
| [`Erdos1038LowerBound/Stage2Tree.lean`](Erdos1038LowerBound/Stage2Tree.lean) | 2,795 | 1 | 632-leaf Stage-2 binary split tree (51 sub-lemmas) proving `stage2_contradiction` ($`a + b + R + s_{\mathrm{in}} > 229/125`$). |
| [`Erdos1038LowerBound.lean`](Erdos1038LowerBound.lean) | 131 | 4 | Root library module exporting all four headline theorems. |
| **Total (31 modules)** | **23,522** | **885** | **Max file 2,795 lines; 6,190 total declarations (incl. private/internal); 0 warnings, 0 disallowed axioms.** |

### Lean 4 Verification Guarantees

- **Zero `sorry` / `admit` / `axiom`**: Every definition, lemma, and theorem is completely proved across all 31 modules (885 public/non-internal declarations, 6,190 total declarations including private and internal helpers, 23,522 total lines).
- **Zero `native_decide`**: All 754 leaf headers, 3,262 cell chunks (34,889 adaptive $`t`$-cells), 26 box-tightening checks, and the 65-entry logarithm lookup table are verified purely by Lean's kernel `decide` tactic, with zero compiler-trust assumptions.
- **Zero option overrides**: Compiles cleanly under default `maxHeartbeats` and `maxRecDepth` with zero linter suppressions; every file uses Lean 4.36's `module` system, targeted `public import`s, and `@[expose] public section`.
- **Zero warnings**: Passes `lake --wfail build` cleanly with `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Standard axioms only**: Programmatically verified via `Lean.collectAxioms` over all 885 non-internal declarations and all 6,190 total declarations (`bad = 0`). Exact `#print axioms` output:

```text
'Erdos1038.sublevel_measure_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.inf_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.erdos_1038.variants.inf_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.inf_gt_toledo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.Canonical.no_two_sided_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.Canonical.canonical_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.Sweep.sweep_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.Stage1Cert.stage1_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1038.Stage2Tree.stage2_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Building & Reproducing

Requires [elan](https://github.com/leanprover/elan) with Lean `v4.36.0` (configured automatically via `lean-toolchain`) and Mathlib `v4.36.0`:

```bash
lake exe cache get
lake --wfail build
```

To verify axioms directly after building:

```bash
lake env lean --stdin <<'EOF'
import Erdos1038LowerBound
#print axioms Erdos1038.sublevel_measure_lower_bound
#print axioms Erdos1038.inf_lower_bound
#print axioms Erdos1038.erdos_1038.variants.inf_lowerBound
#print axioms Erdos1038.inf_gt_toledo
EOF
```

---

## References

1. P. Erdős, F. Herzog, and G. Piranian, *Metric properties of polynomials*, J. Analyse Math. **6** (1958), 125–148.
2. Ch. Pommerenke, *On metric properties of complex polynomials*, Michigan Math. J. **8**(2) (1961), 97–115.
3. T. Tao, *Sublevel sets of logarithmic potentials*, Dec. 2025 ([`erdos-1038-1.pdf`](https://terrytao.wordpress.com/wp-content/uploads/2025/12/erdos-1038-1.pdf)).
4. H. Xu, Lower bound $`1.806304`$ for Erdős Problem #1038, May 2026 ([`https://github.com/HKUST-AARON/Erdos-Problem-1038`](https://github.com/HKUST-AARON/Erdos-Problem-1038)).
5. Erdős Problems Forum, Thread #1038 (including bound $`1.814605`$), 2026 ([`https://www.erdosproblems.com/forum/thread/1038`](https://www.erdosproblems.com/forum/thread/1038)).
6. C. Toledo, Lower bound $`1.828`$ for Erdős Problem #1038, 2026 ([`https://carlostoledo.co/paper/erdos1038-inf.pdf`](https://carlostoledo.co/paper/erdos1038-inf.pdf), [forum post #8700](https://www.erdosproblems.com/forum/thread/1038#post-8700)).
