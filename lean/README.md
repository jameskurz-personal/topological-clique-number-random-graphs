# `TCLGnp`: Lean 4.37.0 Companion Library

**Author:** James Kurz (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

This standalone Lean 4.37.0 library machine-checks the exact finite-graph core, finite $p$-biased cube influence accounting, and exact algebraic/analytic identities underlying *Clique Subdivisions in Random Graphs*.

## What Is Formalized

- **`TCLGnp/DeterministicCore.lean` (17 audited public theorems):**
  - `card_orderedPairs`, `inducedEdges_add_nonEdges`, `inducedEdges_le_choose`, `handshaking_induced`, `inducedEdges_erase`, `inducedEdges_insert`: exact induced edge/non-edge and vertex-deletion accounting on `SimpleGraph (Fin n)`.
  - `subdivision_forces_F_nonneg`, `tcl_le_T` (§2, Lemma 2.1): any $K_t$-subdivision forces $F_t(G) \ge 0$, hence $\operatorname{tcl}(G) \le T(G)$.
  - `maxInducedEdges_mono`, `maxInducedEdges_step_avg`, `F_step_bounds`, `F_strictAnti`, `deficitF_nonneg_iff_le_thresholdT` (§2, Lemma 2.2): exact two-sided step bounds $-(t+1) \le F_{t+1} - F_t \le 2M_{t+1}/(t+1) - (t+1) \le -1$ and strict monotonicity of $F_t$.
  - `firstMaximizer_delete_disjoint` (§2, Lemma 2.3): for any fixed deterministic tie-breaking order on vertex subsets restricted upon deletion, $W \cap B^*(G) = \emptyset \implies B^*(G) = B^*(G - W)$.
  - `maximizer_swap_ineq` (§5.2, Proposition 5.2): local 1-swap degree optimality for every densest $t$-set.
  - `exists_greedy_matching`, `hall_matching_rounding` (§3.3, Remark 3.3): every $s$-edge graph on $t \ge 2$ vertices has a matching of size at least $\lceil s/(2t-3)\rceil$, and for $s \ge \lfloor n/2\rfloor + 1$ this is at least $\lceil n/(4t)\rceil$.
- **`TCLGnp/ProbabilityCore.lean` (18 audited public theorems):**
  - `cubeWeight_sum_one`, `cubeExpect_indicator_mul_flipDiff`, `talagrandDeriv_L2_sq`, `talagrandDeriv_L1`, `influence_sum_le_expect`, `symmetric_influence_bound`, `talagrand_norm_ratio`, `maxInducedEdges_config_mono_and_lip`, `pivotal_edge_mem_every_maximizer` (§4.1, Theorem 1.2(ii)): exact finite $p$-biased product-cube influence accounting for $M_t(G)$ with $p \binom{n}{2} \delta \le \mathbb{E}_p[M_t]$, $\|\Delta_e M_t\|_2^2 = p(1-p)\delta$, and $\|\Delta_e M_t\|_1 = 2p(1-p)\delta$.
  - `second_moment_poly_identity`, `second_moment_poly_nonpos`, `overlap_uncancelled_coeff` (§4.3, Lemma 4.2 & Proposition 4.3): exact second-moment and overlap cancellation identities.
  - `likelihood_ratio_one_edge`, `likelihood_ratio_prod_bound` (§4.4, Theorem 1.3(ii)): $(p+h)^2/p + (q-h)^2/q = 1 + h^2/(pq)$ and $(1 + 1/(pqn^2))^{\binom{n}{2}} \le \exp(1/(2pq))$.
  - `theoremD_inner_exponent`, `theoremD_outer_inner_balance`, `theoremD_gap_exponent`, `theoremD_balance_optimal` (§5.1, Theorem 1.4): exact exponent balance $(7/16, 1/16, 3/16)$ and minimax optimality of $c = \sqrt{9/8}$.

## Honest Formalization Scope

Lean 4.37.0 kernel-proves all 35 audited finite-graph, finite biased-cube, and algebraic/analytic declarations above (`1,596` lines total across 5 Lean files, including the 65-line `tools/AxiomSweep.lean` runner). The asymptotic probabilistic theorems (Theorems 1.1–1.4, which rely on Talagrand's $L^1$–$L^2$ and convex-distance inequalities, binomial moderate deviations, and Stirling estimates) are proved on paper in [`../paper/paper.pdf`](../paper/paper.pdf).

## 4-Gate Verification

Every built file carries a Lean 4.37.0 `module` header. To run all four verification gates locally (requiring `git` and [elan](https://github.com/leanprover/elan)):

```bash
cd lean
lake exe cache get   # download prebuilt Mathlib 4.37.0 oleans
./verify_all.sh
```

The script enforces:
1. **Gate 1 (Hygiene):** Lean `v4.37.0`, `module` headers on all 4 files, zero `sorry`, `admit`, `native_decide`, `unsafe`, or custom `axiom`.
2. **Gate 2 (Strict build):** `lake build --wfail` with zero warnings and zero errors.
3. **Gate 3 (Kernel replay):** `lake env leanchecker -v` independently replaying all 4 modules (`TCLGnp.DeterministicCore`, `TCLGnp.ProbabilityCore`, `TCLGnp`, `Audit`).
4. **Gate 4 (Axiom audit + sweep):** `#print axioms` on all 35 declarations in `Audit.lean` plus a full reachable-constant sweep (`tools/AxiomSweep.lean`) confirming only standard axioms `[propext, Classical.choice, Quot.sound]`.
