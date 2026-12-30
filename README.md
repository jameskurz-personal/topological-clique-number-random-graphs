# Clique Subdivisions in Random Graphs

**James Kurz** · Independent Researcher (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

![Clique Subdivisions in Random Graphs](assets/social-preview.png)

In 1981, Bollobás and Catlin pinned down the leading growth rate of the topological clique number $\operatorname{tcl}(G(n,p))$, showing that the largest subdivided complete graph inside a dense random graph scales like $\sqrt{2n/(1-p)}$ when each edge appears independently with fixed probability $p$. Four questions stayed open for decades: whether the densest-subgraph upper bound $T(G)$ is exact and where it breaks down as graphs get sparse, how tightly $\operatorname{tcl}(G(n,p))$ concentrates across dense and sparse densities, whether two-point concentration survives once $T$ and $\operatorname{tcl}$ pull apart, and what lies beyond the leading term at fixed $p$.

This 27-page manuscript answers all four questions across sparse and dense random graphs:

1. **Exact routing threshold (Theorem 1.1).** Whenever $p \le 1 - \varepsilon$ and $p\sqrt{n}/\log n \to \infty$, we prove $\operatorname{tcl}(G(n,p)) = T(G(n,p))$ with high probability using direct edges and length-2 paths, improving the earlier matching-based $p^2\sqrt{n}/\log n \to \infty$ barrier by a full factor of $n^{1/4}$ in $p$. Below the logarithmic scale, once $p = o(1)$ with $p\sqrt{n} \to \infty$ and $p\sqrt{n} \le (\frac{1}{2\sqrt{2}} - \varepsilon)\log n$, an isolated-vertex obstruction forces $T(G(n,p)) - \operatorname{tcl}(G(n,p)) \to \infty$ even with unrestricted path lengths, narrowing the routing boundary to a single constant factor in $p\sqrt{n}/\log n$.
2. **Two-point concentration down to $p\sqrt{n} \to \infty$ (Theorem 1.2).** Across the entire range $p \le 1 - \varepsilon$ with $p\sqrt{n} \to \infty$, $\operatorname{tcl}(G(n,p))$ lands on just two consecutive deterministic integers $\{\tau, \tau + 1\}$ with high probability. Above the logarithmic scale, this comes from superconcentration $\operatorname{Var}(M_t) = o(n)$ via Talagrand's $L^1$–$L^2$ inequality on the $p$-biased cube (and Efron–Stein when $p = o(1)$). Below the routing threshold, where $T - \operatorname{tcl} \to \infty$, we establish $\operatorname{tcl}(G(n,p)) \sim \sqrt{2n}$ and two-point concentration directly by repairing a subdivision after dropping one branch vertex and coupling on product space.
3. **Sharpness and fixed-edge transfer (Theorem 1.3).** For fixed $p \in (0,1)$, the two-point law is sharp: a single deterministic value suffices along a density-1 set of graph sizes $n$, two values are required along infinitely many $n$, and both the two-point law and the variance bound transfer to $G(n,m)$ with $m/\binom{n}{2} \to p$.
4. **Exact first-moment gap and third-order expansion (Theorem 1.4).** For fixed $p \in (0,1)$, a truncated second moment controlling degree sums on both sides of an overlap matches the local 1-swap obstruction up to a constant factor, proving $m_1(t) - M_t = \Theta_{a,b,p}(n^{11/16}/\log n)$ and $t_{\mathrm{FM}} - \operatorname{tcl}(G(n,p)) = \Theta_p(n^{3/16}/\log n)$ with high probability. At $p = 1/2$, retaining all logarithmic terms larger than the gap yields
   $$\operatorname{tcl}(G(n, 1/2)) = 2\sqrt{n} + n^{1/4}\sqrt{\log n + 2(1 - \log 2)} - \Theta\!\left(\frac{n^{3/16}}{\log n}\right) \quad \text{whp.}$$
   Evaluated at $t = K = \sqrt{n}$, this fixed-size gap contradicts the $O(K\log n)$ error asserted at the endpoint $\alpha = 1/2$ in Theorem 2.2 of the publicly accessible preprint `arXiv:2212.03925v1` (El Cheairi and Gamarnik; journal version in *SIAM J. Discrete Math.* **39**(2), 2025).

## Main Results

| Result | Statement (whp) | Key Mechanism |
| :--- | :--- | :--- |
| **Theorem 1.1** (Routing threshold) | $\operatorname{tcl} = T$ for $p\sqrt{n}/\log n \to \infty$ ($p \le 1-\varepsilon$); $T - \operatorname{tcl} \to \infty$ for $p\sqrt{n} \le (\frac{1}{2\sqrt{2}} - \varepsilon)\log n$ ($p = o(1), p\sqrt{n} \to \infty$) | Constrained common-neighbor switching + full pair-graph Hall + deletion stability of $B^*(G)$; isolated outside-vertex obstruction |
| **Theorem 1.2** (Two-point law) | $\operatorname{tcl}(G(n,p)) \in \{\tau, \tau + 1\}$ for all $p \le 1-\varepsilon$, $p\sqrt{n} \to \infty$ ($\operatorname{tcl} \sim \sqrt{2n}$ for $p = o(1)$); $\operatorname{Var}(M_t) = o(n)$ | Talagrand $L^1$–$L^2$ on the $p$-biased cube & Efron–Stein above $\log n$; expanding-core subdivision repair + sequential product-space coupling below $\log n$ |
| **Theorem 1.3** (Sharpness & $G(n,m)$) | Single value on a density-1 set of $n$; two values required for infinitely many $n$; transfers (including variance) to $G(n,m)$ (fixed $p$) | $p + 1/n$ likelihood-ratio anti-concentration + uniform vertex deletion + conditional monotonicity |
| **Theorem 1.4** (Exact gap & 3rd order) | $m_1(t) - M_t = \Theta(n^{11/16}/\log n)$ and $t_{\mathrm{FM}} - \operatorname{tcl} = \Theta(n^{3/16}/\log n)$ (fixed $p$); uniform 2nd order for $p^2\sqrt{n}/\log n \to \infty$ | Balanced 1-swap outer/inner degree penalty + truncated second moment controlling degree sums on both sides of an overlap |

## Quick Verification

Run all four zero-dependency deterministic Python suites, YAML metadata validation, and a temp-directory LaTeX build check:

```bash
./verify_all.sh --python-only
```

To also run the 4-gate Lean 4.37.0 companion audit (`lake build --wfail`, `leanchecker -v`, and the 35-theorem axiom audit plus full reachable constant sweep, requiring `git` and [elan](https://github.com/leanprover/elan)):

```bash
./verify_all.sh
```

## Verification and Formalization Scope

- **Lean 4.37.0 companion library ([`lean/`](lean/)):** Four `module`-headed files (`TCLGnp.lean`, `TCLGnp/DeterministicCore.lean`, `TCLGnp/ProbabilityCore.lean`, `Audit.lean`; `1,531` built lines, `1,596` lines total including `tools/AxiomSweep.lean`) compile with zero warnings under `lake build --wfail`, pass independent `leanchecker -v` kernel replay, contain zero `sorry`, `admit`, `native_decide`, or custom axioms, and depend strictly on `[propext, Classical.choice, Quot.sound]` across all 35 audited theorems and all 211 swept project constants (15,735 reachable constants with Mathlib). Lean proves the exact finite-graph core (Lemmas 2.1–2.3, swap optimality, greedy matching and Hall rounding), the finite $p$-biased cube influence accounting (Section 4.1), and the exact algebraic identities used in Sections 4 and 5.
- **Paper-proved asymptotics:** The asymptotic random-graph theorems (Theorems 1.1–1.4) are proved on paper in [`paper/paper.pdf`](paper/paper.pdf) (27 pages).
- **Deterministic verifiers & archival C++ code ([`verify/`](verify/)):** Includes four stdlib-only Python suites (`deterministic_and_cube.py`, `first_moment_and_overlap.py`, `entropy_and_theorem_d.py`, `verify_tcl_up.py`) plus the C++17 exhaustive $n \le 6$ census (`exhaustive_census.cpp`) and tabu-search / Hopcroft–Karp benchmark (`tabu_tcl.cpp`).

## Repository Layout

- [`paper/paper.pdf`](paper/paper.pdf) and [`paper/paper.tex`](paper/paper.tex): Complete 27-page manuscript.
- [`lean/`](lean/): Standalone Lean 4.37.0 companion library (`TCLGnp`), `Audit.lean`, `tools/AxiomSweep.lean`, [`lean/verify_all.sh`](lean/verify_all.sh), [`lean/formalization.yaml`](lean/formalization.yaml), and [`lean/README.md`](lean/README.md).
- [`verify/`](verify/): Four deterministic Python verification suites and archival C++17 census and simulation code.
- [`verify_all.sh`](verify_all.sh), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) (MIT), and [`paper/LICENSE.md`](paper/LICENSE.md) (CC BY 4.0).

## About and Links

James Kurz conceived the research problem, set the mathematical targets and verification standards, and directed the proof, adversarial refereeing, and formalization workflow. AI systems assisted with proof exploration, adversarial auditing, exposition, numerical verification code, and the Lean 4.37.0 companion library. This manuscript has not yet undergone external human peer review. Corrections and comments are welcome at `james.kurz@gmail.com`.

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Lean 4 companion guide](lean/README.md) · [Formalization metadata](lean/formalization.yaml)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript, figures, and documentation).
