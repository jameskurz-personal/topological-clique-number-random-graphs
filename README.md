# Clique Subdivisions in Random Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

![Clique Subdivisions in Random Graphs](assets/social-preview.png)

Bollobás and Catlin (1981) determined the leading size of the largest clique subdivision in a random graph, yet four basic questions remained open: where the natural degree-sum ceiling stops being achievable, how tightly the maximum concentrates, whether two-value concentration survives once sparse bottlenecks pull the maximum below that ceiling, and how far it sits below the first-moment prediction. We settle all four across sparse and dense random graphs, sharpening the routing threshold by a full factor of $n^{1/4}$ in density, establishing sharp two-point concentration down to $p\sqrt{n} \to \infty$, and identifying the exact third-order gap at scale $n^{3/16}/\log n$ (refuting an earlier $O(\sqrt{n}\log n)$ endpoint claim).

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 formalization](lean/) · [Deterministic verifiers](verify/)

## Main results

| Result | Statement (whp) | Key Mechanism |
| :--- | :--- | :--- |
| **Theorem 1.1** (Routing threshold) | $\operatorname{tcl}(G) = T(G)$ using direct edges and length-2 paths whenever $p\sqrt{n}/\log n \to \infty$ ($p \le 1 - \varepsilon$), improving $p^2\sqrt{n}/\log n \to \infty$ by $n^{1/4}$ in $p$. Below $p\sqrt{n} \le (\frac{1}{2\sqrt{2}} - \varepsilon)\log n$ ($p = o(1)$, $p\sqrt{n} \to \infty$), $T(G) - \operatorname{tcl}(G) \to \infty$ even with arbitrary path lengths. | Constrained common-neighbor switching, full pair-graph Hall matching, deletion stability of $B^*(G)$, and isolated outside-vertex obstruction. |
| **Theorem 1.2** (Two-point law) | $\operatorname{tcl}(G(n, p)) \in \{\tau, \tau + 1\}$ across all $p \le 1 - \varepsilon$ with $p\sqrt{n} \to \infty$ (with $\operatorname{tcl} \sim \sqrt{2n}$ for $p = o(1)$) and $\operatorname{Var}(M_t) = o(n)$. | Talagrand $L^1$–$L^2$ on the $p$-biased cube & Efron–Stein above $\log n$; expanding-core subdivision repair + product-space coupling below $\log n$. |
| **Theorem 1.3** (Sharpness & $G(n, m)$) | For fixed $p \in (0, 1)$, one deterministic value suffices on a density-1 set of $n$, two values are required along infinitely many $n$, and both the two-point law and variance bound transfer to $G(n, m)$. | $p + 1/n$ likelihood-ratio anti-concentration, uniform vertex deletion, and conditional monotonicity. |
| **Theorem 1.4** (Exact gap & 3rd order) | For fixed $p \in (0, 1)$, $m_1(t) - M_t = \Theta_{a,b,p}(n^{11/16}/\log n)$ and $t_{\mathrm{FM}} - \operatorname{tcl}(G(n, p)) = \Theta_p(n^{3/16}/\log n)$. At $p = 1/2$, $\operatorname{tcl}(G(n, 1/2)) = 2\sqrt{n} + n^{1/4}\sqrt{\log n + 2(1 - \log 2)} - \Theta(n^{3/16}/\log n)$. | Balanced 1-swap outer/inner degree penalty + truncated second moment controlling degree sums on both sides of an overlap. |

Evaluated at $t = K = \sqrt{n}$, the $\Theta(n^{11/16}/\log n)$ gap of Theorem 1.4 contradicts the $O(K\log n)$ error asserted at the endpoint $\alpha = 1/2$ in Theorem 2.2 of `arXiv:2212.03925v1` (El Cheairi and Gamarnik; *SIAM J. Discrete Math.* **39**(2), 2025).

## Quick Verification

Run all four zero-dependency deterministic Python suites, YAML metadata validation, and a temp-directory LaTeX build check:

```bash
./verify_all.sh --python-only
```

To also run the Lean 4.37.0 companion verification (`lake build --wfail`, `leanchecker -v`, and the 35-theorem axiom check plus full reachable-constant sweep, requiring `git` and [elan](https://github.com/leanprover/elan)):

```bash
./verify_all.sh
```

## Verification and Formalization Scope

- **Lean 4.37.0 companion library ([`lean/`](lean/)):** Four `module`-headed files (`TCLGnp.lean`, `TCLGnp/DeterministicCore.lean`, `TCLGnp/ProbabilityCore.lean`, `Audit.lean`; `1,531` built lines, `1,596` lines total including `tools/AxiomSweep.lean`) compile with zero warnings under `lake build --wfail`, pass independent `leanchecker -v` kernel replay, contain zero `sorry`, `admit`, `native_decide`, or custom axioms, and depend strictly on `[propext, Classical.choice, Quot.sound]` across all 35 checked theorems and all 211 swept project constants (15,735 reachable constants with Mathlib). Lean proves the exact finite-graph core (Lemmas 2.1–2.3, swap optimality, greedy matching and Hall rounding), the finite $p$-biased cube influence accounting (Section 4.1), and the exact algebraic identities used in Sections 4 and 5.
- **Paper-proved asymptotics:** The asymptotic random-graph theorems (Theorems 1.1–1.4) are proved on paper in [`paper/paper.pdf`](paper/paper.pdf) (27 pages).
- **Deterministic verifiers & archival C++ code ([`verify/`](verify/)):** Includes four stdlib-only Python suites (`deterministic_and_cube.py`, `first_moment_and_overlap.py`, `entropy_and_theorem_d.py`, `verify_tcl_up.py`) plus the C++17 exhaustive $n \le 6$ census (`exhaustive_census.cpp`) and tabu-search / Hopcroft–Karp benchmark (`tabu_tcl.cpp`).

## Repository Layout

- [`paper/paper.pdf`](paper/paper.pdf) and [`paper/paper.tex`](paper/paper.tex): Complete 27-page manuscript.
- [`lean/`](lean/): Standalone Lean 4.37.0 companion library (`TCLGnp`), `Audit.lean`, `tools/AxiomSweep.lean`, [`lean/verify_all.sh`](lean/verify_all.sh), [`lean/formalization.yaml`](lean/formalization.yaml), and [`lean/README.md`](lean/README.md).
- [`verify/`](verify/): Four deterministic Python verification suites and archival C++17 census and simulation code.
- [`verify_all.sh`](verify_all.sh), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) (MIT), and [`paper/LICENSE.md`](paper/LICENSE.md) (CC BY 4.0).

## Program Context

Clique subdivisions in random graphs (the routing threshold, two-point concentration down to $p\sqrt{n} \to \infty$, and the exact third-order gap) form the subdivision half of the random-graph structure track in **Program V (Graph Minors, Subdivisions & Vizing's Conjecture)** ([`program-minors-vizing`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-minors-vizing)), pairing with the two-point law for clique minors in [`hadwiger-number-random-graphs`](https://github.com/jameskurz-personal/hadwiger-number-random-graphs).

The Vizing-conjecture half of Program V consists of [`integer-domination-cartesian-products`](https://github.com/jameskurz-personal/integer-domination-cartesian-products) and [`sharp-gnm-threshold-vizing`](https://github.com/jameskurz-personal/sharp-gnm-threshold-vizing), and the full six-program directory lives at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About and Links

James Kurz conceived the research problem, set the mathematical targets and verification standards, and directed the proof, adversarial refereeing, and formalization workflow. AI systems assisted with proof exploration, adversarial auditing, exposition, numerical verification code, and the Lean 4.37.0 companion library. This manuscript has not yet undergone external human peer review. Corrections and comments are welcome at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Lean 4 companion guide](lean/README.md) · [Formalization metadata](lean/formalization.yaml)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript, figures, and documentation).
- Archival records: [Zenodo Concept DOI 10.5281/zenodo.25776690](https://doi.org/10.5281/zenodo.25776690) and [Hexagon 2612.11927](https://hexagonmath.org/2612.11927).
