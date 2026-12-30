module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import TCLGnp.DeterministicCore

/-!
# Probabilistic & Algebraic Core for the Topological Clique Number of Random Graphs

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Machine-checked Lean 4.37.0 formalization of the finite $p$-biased product-cube influence
accounting and exact algebraic/analytic identities underlying *The Topological Clique Number
of Random Graphs: Second-Order Term, Two-Point Concentration, and the First-Moment Gap*:

1. **Finite $p$-biased cube influence accounting (§4, Lemma 4.1):**
   On the finite product space $\Omega = \{0,1\}^E$ with weights
   $w_p(\omega) = \prod_{e \in E} p^{\omega_e} (1-p)^{1-\omega_e}$, for any monotone
   $1$-Lipschitz witness-certified observable $M : \Omega \to \mathbb{N}$ (instantiated on
   $M_t(G)$ with witness $E(G[B^*(G)])$):
   - $\sum_{\omega} w_p(\omega) = 1$,
   - exact coordinate independence $\mathbb{E}_p[\mathbf{1}_{\omega_e = 1} D_e] = p \delta_e$,
   - exact Talagrand derivative norms $\|\Delta_e M\|_2^2 = p(1-p)\delta_e$ and
     $\|\Delta_e M\|_1 = 2p(1-p)\delta_e$,
   - exact global influence bound $p \sum_e \delta_e \le \mathbb{E}_p[M]$, and under symmetry
     $p |E| \delta \le \mathbb{E}_p[M]$ (for $G(n,p)$, $p \binom{n}{2} \delta \le \mathbb{E}_p[M_t]$),
   - exact $L^2/L^1$ norm ratio $\sqrt{p q \delta} / (2 p q \delta) = 1 / (2 \sqrt{p q \delta})$.
2. **Exact second-moment polynomial identities (§3, Lemma 3.1 & El Cheairi–Gamarnik Prop. 5.1):**
   - $\frac{\alpha^2}{1+\alpha^2} - \frac{\alpha}{2} = -\frac{\alpha(1-\alpha)^2}{2(1+\alpha^2)} \le 0$
     for all $\alpha \ge 0$;
   - $\frac{2\alpha^2}{1+\alpha^2} - \alpha = -\frac{\alpha(1-\alpha)^2}{1+\alpha^2}$ (the exact
     uncancelled coefficient of $A$ in the version-specific disproof of Proposition 5.1).
3. **Exact likelihood-ratio second moment (§7, Theorem B′):**
   - $\frac{(p+h)^2}{p} + \frac{(q-h)^2}{q} = 1 + \frac{h^2}{pq}$ for $p+q = 1$,
   - $\left(1 + \frac{1}{pq n^2}\right)^{\binom{n}{2}} \le \exp\!\left(\frac{1}{2pq}\right)$.
4. **Exact Theorem D exponent balance (§7, Theorem D):**
   - $\frac{(\sqrt{2} - \sqrt{9/8})^2}{2} = \frac{1}{16}$,
   - $1 - \frac{(\sqrt{9/8})^2}{2} = \frac{1}{2} - \frac{(\sqrt{2}-\sqrt{9/8})^2}{2} = \frac{7}{16}$,
   - $\frac{7}{16} + \frac{1}{4} - \frac{1}{2} = \frac{3}{16}$,
   - unique minimax optimality of $c = \sqrt{9/8} = 3\sqrt{2}/4$ balancing outer and inner
     exponents $1 - c^2/2$ and $1/2 - (\sqrt{2}-c)^2/2$.
-/

@[expose] public section

namespace TCLGnp

open Finset

section BiasedCube

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Product probability weight `w_p(ω) = ∏ e, (if ω e then p else 1 - p)` on `{0, 1}^E`. -/
def cubeWeight (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p else (1 - p)

/-- Expectation under the `p`-biased product measure on `{0, 1}^E`. -/
def cubeExpect (p : ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  ∑ ω : E → Bool, cubeWeight p ω * f ω

omit [DecidableEq E] in
/-- `cubeWeight p ω` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem cubeWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : E → Bool) :
    0 ≤ cubeWeight p ω := by
  unfold cubeWeight
  refine Finset.prod_nonneg (fun e _ => ?_)
  cases ω e <;> simp <;> linarith

/-- The `p`-biased cube weights sum to `1`. -/
theorem cubeWeight_sum_one (p : ℝ) :
    ∑ ω : E → Bool, cubeWeight p ω = 1 := by
  unfold cubeWeight
  have h := (Fintype.prod_sum (fun (_ : E) (b : Bool) => if b then p else (1 - p))).symm
  rw [h]
  refine Finset.prod_eq_one (fun _ _ => ?_)
  simp

/-- Marginalization over a single coordinate `e`: splitting a sum over `E → Bool`
    into `(ω with e = true)` and `(ω with e = false)` weighted by `p` and `1 - p`. -/
theorem cubeExpect_coord_split (p : ℝ) (e : E) (f : (E → Bool) → ℝ) :
    cubeExpect p f =
      ∑ ω : E → Bool, cubeWeight p ω *
        (p * f (Function.update ω e true) + (1 - p) * f (Function.update ω e false)) := by
  classical
  -- Group ω by its restriction to E \ {e}, i.e., pair ω with `update ω e (!ω e)`.
  have hterm : ∀ b : Bool,
      ∑ ω : E → Bool, (if ω e = b then cubeWeight p ω * f ω else 0) =
      (if b then p else 1 - p) *
        ∑ ω : E → Bool, cubeWeight p ω * f (Function.update ω e b) := by
    intro b
    let S := (Finset.univ : Finset (E → Bool)).filter (fun ω => ω e = b)
    have hL : ∑ ω : E → Bool, (if ω e = b then cubeWeight p ω * f ω else 0) =
        ∑ ω ∈ S, cubeWeight p ω * f ω := by
      rw [Finset.sum_filter]
    have hR : ∑ ω : E → Bool, cubeWeight p ω * f (Function.update ω e b) =
        ∑ ω ∈ S, (cubeWeight p ω + cubeWeight p (Function.update ω e (!b))) * f ω := by
      let S' := (Finset.univ : Finset (E → Bool)).filter (fun ω => ω e = !b)
      have hpart : (Finset.univ : Finset (E → Bool)) = S ∪ S' := by
        ext ω
        simp only [mem_univ, mem_union, S, S', mem_filter, true_and, true_iff]
        cases h : ω e <;> cases b <;> simp
      have hdisj : Disjoint S S' := by
        rw [Finset.disjoint_left]
        intro ω h1 h2
        simp only [S, S', mem_filter] at h1 h2
        cases b <;> simp [h1.2] at h2
      rw [hpart, Finset.sum_union hdisj]
      have hS : ∑ ω ∈ S, cubeWeight p ω * f (Function.update ω e b) =
          ∑ ω ∈ S, cubeWeight p ω * f ω := by
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        have hωe : ω e = b := (Finset.mem_filter.mp hω).2
        rw [Function.update_eq_self_iff.mpr hωe.symm]
      have hS' : ∑ ω ∈ S', cubeWeight p ω * f (Function.update ω e b) =
          ∑ ω ∈ S, cubeWeight p (Function.update ω e (!b)) * f ω := by
        refine Finset.sum_bij (fun ω _ => Function.update ω e b) ?_ ?_ ?_ ?_
        · intro ω _
          simp [S]
        · intro ω₁ h₁ ω₂ h₂ heq
          have h1e : ω₁ e = !b := (Finset.mem_filter.mp h₁).2
          have h2e : ω₂ e = !b := (Finset.mem_filter.mp h₂).2
          funext x
          by_cases hx : x = e
          · subst hx; rw [h1e, h2e]
          · have := congrFun heq x
            simpa [Function.update, hx] using this
        · intro ω hω
          have hωe : ω e = b := (Finset.mem_filter.mp hω).2
          refine ⟨Function.update ω e (!b), ?_, ?_⟩
          · simp [S']
          · funext x
            by_cases hx : x = e
            · subst hx; simp [hωe]
            · simp [Function.update, hx]
        · intro ω hω
          have hωe : ω e = !b := (Finset.mem_filter.mp hω).2
          have hback : Function.update (Function.update ω e b) e (!b) = ω := by
            funext x
            by_cases hx : x = e
            · subst hx; simp [hωe]
            · simp [Function.update, hx]
          rw [hback]
      rw [hS, hS', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    have hweight_sum : ∀ ω ∈ S,
        cubeWeight p ω =
          (if b then p else 1 - p) * (cubeWeight p ω + cubeWeight p (Function.update ω e (!b))) := by
      intro ω hω
      have hωe : ω e = b := (Finset.mem_filter.mp hω).2
      have h1 : cubeWeight p ω =
          (if b then p else 1 - p) * ∏ x ∈ Finset.univ.erase e, (if ω x then p else 1 - p) := by
        unfold cubeWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), hωe]
      have h2 : cubeWeight p (Function.update ω e (!b)) =
          (if !b then p else 1 - p) * ∏ x ∈ Finset.univ.erase e, (if ω x then p else 1 - p) := by
        unfold cubeWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl (fun x hx => ?_)
        have hne : x ≠ e := (Finset.mem_erase.mp hx).1
        simp [Function.update, hne]
      rw [h1, h2]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;> ring
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    have hw := hweight_sum ω hω
    calc
      cubeWeight p ω * f ω
          = ((if b then p else 1 - p) * (cubeWeight p ω + cubeWeight p (Function.update ω e (!b)))) * f ω := by
            rw [← hw]
      _ = (if b then p else 1 - p) * ((cubeWeight p ω + cubeWeight p (Function.update ω e (!b))) * f ω) := by
            ring
  have hfull : cubeExpect p f =
      (∑ ω : E → Bool, if ω e = true then cubeWeight p ω * f ω else 0) +
      (∑ ω : E → Bool, if ω e = false then cubeWeight p ω * f ω else 0) := by
    unfold cubeExpect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    cases ω e <;> simp
  rw [hfull, hterm true, hterm false]
  simp only [↓reduceIte, Bool.false_eq_true, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

/-- Coordinate flip difference `D_e(ω) = M(ω + e) - M(ω - e)` as a real number. -/
def flipDiff (M : (E → Bool) → ℕ) (e : E) (ω : E → Bool) : ℝ :=
  (M (Function.update ω e true) : ℝ) - (M (Function.update ω e false) : ℝ)

/-- Centered Talagrand coordinate derivative `Δ_e M(ω) = (1_{ω_e = 1} - p) * D_e(ω)`. -/
def talagrandDeriv (p : ℝ) (M : (E → Bool) → ℕ) (e : E) (ω : E → Bool) : ℝ :=
  ((if ω e then (1 : ℝ) else 0) - p) * flipDiff M e ω

omit [Fintype E] in
/-- `flipDiff M e` does not depend on coordinate `e`. -/
theorem flipDiff_update (M : (E → Bool) → ℕ) (e : E) (ω : E → Bool) (b : Bool) :
    flipDiff M e (Function.update ω e b) = flipDiff M e ω := by
  unfold flipDiff
  simp [Function.update_idem]

/-- Exact independence identity (§4): `E_p[1_{e ∈ G} · D_e] = p · E_p[D_e]`. -/
theorem cubeExpect_indicator_mul_flipDiff (p : ℝ) (M : (E → Bool) → ℕ) (e : E) :
    cubeExpect p (fun ω => (if ω e then (1 : ℝ) else 0) * flipDiff M e ω) =
      p * cubeExpect p (flipDiff M e) := by
  rw [cubeExpect_coord_split p e]
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
    mul_zero, add_zero, flipDiff_update]
  unfold cubeExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

omit [Fintype E] in
/-- For a monotone 1-Lipschitz observable `M`, `D_e(ω) ∈ {0, 1}` and `D_e(ω)^2 = D_e(ω)`. -/
theorem flipDiff_sq_eq (M : (E → Bool) → ℕ) (e : E)
    (hmono : ∀ ω, M (Function.update ω e false) ≤ M (Function.update ω e true))
    (hlip : ∀ ω, M (Function.update ω e true) ≤ M (Function.update ω e false) + 1)
    (ω : E → Bool) :
    (flipDiff M e ω) ^ 2 = flipDiff M e ω ∧ 0 ≤ flipDiff M e ω := by
  have hm := hmono ω
  have hl := hlip ω
  unfold flipDiff
  have hcases : M (Function.update ω e true) = M (Function.update ω e false) ∨
      M (Function.update ω e true) = M (Function.update ω e false) + 1 := by omega
  rcases hcases with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

/-- Exact `L²` norm identity for the Talagrand derivative (§4):
    `‖Δ_e M‖₂² = p(1 - p) δ_e`. -/
theorem talagrandDeriv_L2_sq (p : ℝ) (M : (E → Bool) → ℕ) (e : E)
    (hmono : ∀ ω, M (Function.update ω e false) ≤ M (Function.update ω e true))
    (hlip : ∀ ω, M (Function.update ω e true) ≤ M (Function.update ω e false) + 1) :
    cubeExpect p (fun ω => (talagrandDeriv p M e ω) ^ 2) =
      p * (1 - p) * cubeExpect p (flipDiff M e) := by
  rw [cubeExpect_coord_split p e]
  have hsimp : ∀ ω : E → Bool,
      p * (talagrandDeriv p M e (Function.update ω e true)) ^ 2 +
      (1 - p) * (talagrandDeriv p M e (Function.update ω e false)) ^ 2 =
      p * (1 - p) * flipDiff M e ω := by
    intro ω
    unfold talagrandDeriv
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, flipDiff_update]
    have hsq := (flipDiff_sq_eq M e hmono hlip ω).1
    calc
      p * ((1 - p) * flipDiff M e ω) ^ 2 + (1 - p) * ((0 - p) * flipDiff M e ω) ^ 2
          = p * (1 - p) * (flipDiff M e ω) ^ 2 := by ring
      _ = p * (1 - p) * flipDiff M e ω := by rw [hsq]
  simp_rw [hsimp]
  unfold cubeExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

/-- Exact `L¹` norm identity for the Talagrand derivative (§4):
    `‖Δ_e M‖₁ = 2p(1 - p) δ_e` for `0 ≤ p ≤ 1`. -/
theorem talagrandDeriv_L1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : (E → Bool) → ℕ) (e : E)
    (hmono : ∀ ω, M (Function.update ω e false) ≤ M (Function.update ω e true))
    (hlip : ∀ ω, M (Function.update ω e true) ≤ M (Function.update ω e false) + 1) :
    cubeExpect p (fun ω => |talagrandDeriv p M e ω|) =
      2 * p * (1 - p) * cubeExpect p (flipDiff M e) := by
  rw [cubeExpect_coord_split p e]
  have hsimp : ∀ ω : E → Bool,
      p * |talagrandDeriv p M e (Function.update ω e true)| +
      (1 - p) * |talagrandDeriv p M e (Function.update ω e false)| =
      2 * p * (1 - p) * flipDiff M e ω := by
    intro ω
    unfold talagrandDeriv
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, flipDiff_update]
    have hnn := (flipDiff_sq_eq M e hmono hlip ω).2
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p),
      abs_of_nonpos (by linarith : 0 - p ≤ 0), abs_of_nonneg hnn]
    ring
  simp_rw [hsimp]
  unfold cubeExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

/-- Exact finite-cube influence accounting bound (§4, Lemma 4.1):
    if `M` is monotone 1-Lipschitz and every present pivotal edge belongs to a witness set
    of size `M(ω)`, then `p * ∑_e δ_e ≤ E_p[M]`. -/
theorem influence_sum_le_expect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : (E → Bool) → ℕ)
    (witness : (E → Bool) → Finset E)
    (hmono : ∀ e ω, M (Function.update ω e false) ≤ M (Function.update ω e true))
    (hlip : ∀ e ω, M (Function.update ω e true) ≤ M (Function.update ω e false) + 1)
    (hwcard : ∀ ω, (witness ω).card = M ω)
    (hpivot : ∀ ω e, ω e = true → M (Function.update ω e false) < M (Function.update ω e true) →
      e ∈ witness ω) :
    p * ∑ e : E, cubeExpect p (flipDiff M e) ≤ cubeExpect p (fun ω => (M ω : ℝ)) := by
  have hsum_id : p * ∑ e : E, cubeExpect p (flipDiff M e) =
      ∑ ω : E → Bool, cubeWeight p ω *
        (∑ e : E, (if ω e then (1 : ℝ) else 0) * flipDiff M e ω) := by
    rw [Finset.mul_sum]
    simp_rw [← cubeExpect_indicator_mul_flipDiff p M]
    unfold cubeExpect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.mul_sum]
  rw [hsum_id]
  unfold cubeExpect
  refine Finset.sum_le_sum (fun ω _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (cubeWeight_nonneg hp0 hp1 ω)
  have hpt : ∑ e : E, (if ω e then (1 : ℝ) else 0) * flipDiff M e ω ≤
      ∑ e : E, (if e ∈ witness ω then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum (fun e _ => ?_)
    have hm := hmono e ω
    have hl := hlip e ω
    have hcases : M (Function.update ω e true) = M (Function.update ω e false) ∨
        M (Function.update ω e true) = M (Function.update ω e false) + 1 := by omega
    by_cases hωe : ω e = true
    · rcases hcases with h | h
      · unfold flipDiff
        rw [h]
        by_cases hw : e ∈ witness ω <;> simp [hωe, hw]
      · have hew : e ∈ witness ω := hpivot ω e hωe (by omega)
        unfold flipDiff
        rw [h]
        push_cast
        simp [hωe, hew]
    · have hωf : ω e = false := Bool.eq_false_iff.mpr hωe
      by_cases hw : e ∈ witness ω <;> simp [hωf, hw]
  have hcard_sum : (∑ e : E, (if e ∈ witness ω then (1 : ℝ) else 0)) = (M ω : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hwcard ω]
  linarith

/-- Symmetric influence corollary (§4): if every coordinate has equal pivotal probability `δ`,
    then `p * |E| * δ ≤ E_p[M]`. -/
theorem symmetric_influence_bound {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : (E → Bool) → ℕ)
    (witness : (E → Bool) → Finset E)
    (hmono : ∀ e ω, M (Function.update ω e false) ≤ M (Function.update ω e true))
    (hlip : ∀ e ω, M (Function.update ω e true) ≤ M (Function.update ω e false) + 1)
    (hwcard : ∀ ω, (witness ω).card = M ω)
    (hpivot : ∀ ω e, ω e = true → M (Function.update ω e false) < M (Function.update ω e true) →
      e ∈ witness ω)
    (hsym : ∀ e : E, cubeExpect p (flipDiff M e) = δ) :
    p * (Fintype.card E : ℝ) * δ ≤ cubeExpect p (fun ω => (M ω : ℝ)) := by
  have h := influence_sum_le_expect hp0 hp1 M witness hmono hlip hwcard hpivot
  simp_rw [hsym] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- Exact `L² / L¹` norm ratio for the Talagrand derivative (§4, Lemma 4.1):
    `√(p(1-p)δ) / (2p(1-p)δ) = 1 / (2√(p(1-p)δ))`. -/
theorem talagrand_norm_ratio {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    Real.sqrt (p * (1 - p) * δ) / (2 * p * (1 - p) * δ) =
      1 / (2 * Real.sqrt (p * (1 - p) * δ)) := by
  have hpos : 0 < p * (1 - p) * δ := mul_pos (mul_pos hp0 (by linarith)) hδ
  have hsq : Real.sqrt (p * (1 - p) * δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hsq]
  rw [Real.sq_sqrt (le_of_lt hpos)]

end BiasedCube

section GraphCubeInstantiation

/-- The edge slot type `{e : Fin n × Fin n // e.1 < e.2}` of the complete graph `K_n`. -/
abbrev EdgeSlot (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Simple graph on `Fin n` determined by a Boolean edge configuration `ω : EdgeSlot n → Bool`. -/
def graphOfConfig {n : ℕ} (ω : EdgeSlot n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u < v then ω ⟨(u, v), h1⟩ = true
    else if h2 : v < u then ω ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨by
    intro u v h
    by_cases h1 : u < v
    · have h2 : ¬ (v < u) := not_lt.mpr (le_of_lt h1)
      simp only [h1, ↓reduceDIte] at h
      simp [h2, h1, h]
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at h
        simp [h2, h]
      · simp [h1, h2] at h⟩
  loopless := ⟨by
    intro u h
    simp at h⟩

instance graphOfConfigDecidableRel {n : ℕ} (ω : EdgeSlot n → Bool) :
    DecidableRel (graphOfConfig ω).Adj :=
  fun u v => by
    unfold graphOfConfig
    dsimp only
    split_ifs <;> infer_instance

/-- Monotonicity and 1-Lipschitzness of `M_t(G)` in a single edge slot (§4). -/
theorem maxInducedEdges_config_mono_and_lip {n : ℕ} (t : ℕ)
    (e : EdgeSlot n) (ω : EdgeSlot n → Bool) :
    maxInducedEdges (graphOfConfig (Function.update ω e false)) t ≤
      maxInducedEdges (graphOfConfig (Function.update ω e true)) t ∧
    maxInducedEdges (graphOfConfig (Function.update ω e true)) t ≤
      maxInducedEdges (graphOfConfig (Function.update ω e false)) t + 1 := by
  classical
  have hsub : ∀ B : Finset (Fin n),
      inducedEdgeSet (graphOfConfig (Function.update ω e false)) B ⊆
        inducedEdgeSet (graphOfConfig (Function.update ω e true)) B := by
    intro B p hp
    simp only [inducedEdgeSet, orderedPairs, mem_filter, mem_product] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hlt : p.1 < p.2 := hp.1.2
    simp only [graphOfConfig, hlt, ↓reduceDIte] at hp ⊢
    by_cases hpe : (⟨p, hlt⟩ : EdgeSlot n) = e
    · rw [hpe]; simp
    · simpa [Function.update, hpe] using hp.2
  have hins : ∀ B : Finset (Fin n),
      inducedEdgeSet (graphOfConfig (Function.update ω e true)) B ⊆
        insert e.1 (inducedEdgeSet (graphOfConfig (Function.update ω e false)) B) := by
    intro B p hp
    simp only [inducedEdgeSet, orderedPairs, mem_filter, mem_product, mem_insert] at hp ⊢
    by_cases hpe : p = e.1
    · exact Or.inl hpe
    · refine Or.inr ⟨hp.1, ?_⟩
      have hlt : p.1 < p.2 := hp.1.2
      have hne : (⟨p, hlt⟩ : EdgeSlot n) ≠ e := fun h => hpe (congrArg Subtype.val h)
      simp only [graphOfConfig, hlt, ↓reduceDIte, Function.update, hne] at hp ⊢
      exact hp.2
  constructor
  · unfold maxInducedEdges
    refine Finset.sup_le (fun B hB => ?_)
    exact (Finset.card_le_card (hsub B)).trans (Finset.le_sup (f := inducedEdges _) hB)
  · unfold maxInducedEdges
    refine Finset.sup_le (fun B hB => ?_)
    have hcard : inducedEdges (graphOfConfig (Function.update ω e true)) B ≤
        inducedEdges (graphOfConfig (Function.update ω e false)) B + 1 :=
      (Finset.card_le_card (hins B)).trans (Finset.card_insert_le _ _)
    have hle := Finset.le_sup (f := inducedEdges (graphOfConfig (Function.update ω e false))) hB
    omega

/-- Pivotal edge membership (§4): if `e` is present in `ω` and deleting `e` strictly lowers
    `M_t`, then `e` lies in `E(G[B])` for EVERY optimal `t`-set `B` of `G(ω)`. -/
theorem pivotal_edge_mem_every_maximizer {n : ℕ} {t : ℕ}
    {ω : EdgeSlot n → Bool} {e : EdgeSlot n}
    (he_present : ω e = true)
    (hpivot : maxInducedEdges (graphOfConfig (Function.update ω e false)) t <
      maxInducedEdges (graphOfConfig (Function.update ω e true)) t)
    {B : Finset (Fin n)} (hBcard : B.card = t)
    (hBmax : inducedEdges (graphOfConfig ω) B = maxInducedEdges (graphOfConfig ω) t) :
    e.1 ∈ inducedEdgeSet (graphOfConfig ω) B := by
  classical
  have hωtrue : Function.update ω e true = ω := Function.update_eq_self_iff.mpr he_present.symm
  rw [hωtrue] at hpivot
  by_contra hnotmem
  have hsub : inducedEdgeSet (graphOfConfig ω) B ⊆
      inducedEdgeSet (graphOfConfig (Function.update ω e false)) B := by
    intro p hp
    have hpe : p ≠ e.1 := fun h => hnotmem (h ▸ hp)
    simp only [inducedEdgeSet, orderedPairs, mem_filter, mem_product] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hlt : p.1 < p.2 := hp.1.2
    have hne : (⟨p, hlt⟩ : EdgeSlot n) ≠ e := fun h => hpe (congrArg Subtype.val h)
    simp only [graphOfConfig, hlt, ↓reduceDIte] at hp ⊢
    simpa [Function.update, hne] using hp.2
  have hle1 : inducedEdges (graphOfConfig ω) B ≤
      inducedEdges (graphOfConfig (Function.update ω e false)) B :=
    Finset.card_le_card hsub
  have hle2 : inducedEdges (graphOfConfig (Function.update ω e false)) B ≤
      maxInducedEdges (graphOfConfig (Function.update ω e false)) t :=
    inducedEdges_le_maxInducedEdges _ hBcard
  omega

end GraphCubeInstantiation

section AlgebraicIdentities

/-- Exact second-moment polynomial identity (§3, Lemma 3.1):
    `α² / (1 + α²) - α / 2 = -α (1 - α)² / (2 (1 + α²))`. -/
theorem second_moment_poly_identity (α : ℝ) :
    α ^ 2 / (1 + α ^ 2) - α / 2 = -(α * (1 - α) ^ 2) / (2 * (1 + α ^ 2)) := by
  have hpos : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Nonpositivity of the second-moment overlap exponent (§3, Lemma 3.1):
    `α² / (1 + α²) - α / 2 ≤ 0` for all `α ≥ 0`. -/
theorem second_moment_poly_nonpos {α : ℝ} (hα : 0 ≤ α) :
    α ^ 2 / (1 + α ^ 2) - α / 2 ≤ 0 := by
  rw [second_moment_poly_identity]
  have hnum : 0 ≤ α * (1 - α) ^ 2 := mul_nonneg hα (sq_nonneg _)
  have hden : 0 < 2 * (1 + α ^ 2) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)

/-- Exact uncancelled overlap coefficient in the version-specific disproof of
    El Cheairi–Gamarnik (`arXiv:2212.03925v1`, Prop. 5.1) and the exact second-moment
    upper bound (§3): for `α = 1 - x`,
    `2 α² / (1 + α²) - α = -α x² / (1 + α²)`. -/
theorem overlap_uncancelled_coeff (x : ℝ) :
    let α := 1 - x
    2 * α ^ 2 / (1 + α ^ 2) - α = -(α * x ^ 2) / (1 + α ^ 2) := by
  dsimp only
  have hpos : (1 : ℝ) + (1 - x) ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Exact one-edge likelihood-ratio second moment (§7, Theorem B′):
    `(p + h)² / p + (q - h)² / q = 1 + h² / (p q)` whenever `p + q = 1` and `p, q ≠ 0`. -/
theorem likelihood_ratio_one_edge {p q h : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q = 1) :
    (p + h) ^ 2 / p + (q - h) ^ 2 / q = 1 + h ^ 2 / (p * q) := by
  have hq' : q = 1 - p := by linarith
  subst hq'
  field_simp [hp, hq]
  ring

/-- Exponential upper bound on the `G(n, p)` to `G(n, p + 1/n)` likelihood-ratio second moment
    (§7, Theorem B′): `(1 + 1 / (p q n²)) ^ C(n, 2) ≤ exp(1 / (2 p q))`. -/
theorem likelihood_ratio_prod_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (p * q * (n : ℝ) ^ 2)) ^ (n.choose 2) ≤ Real.exp (1 / (2 * p * q)) := by
  have hterm : 1 + 1 / (p * q * (n : ℝ) ^ 2) ≤ Real.exp (1 / (p * q * (n : ℝ) ^ 2)) := by
    linarith [Real.add_one_le_exp (1 / (p * q * (n : ℝ) ^ 2))]
  have hnn : 0 ≤ 1 + 1 / (p * q * (n : ℝ) ^ 2) := by positivity
  have hpow : (1 + 1 / (p * q * (n : ℝ) ^ 2)) ^ (n.choose 2) ≤
      Real.exp ((n.choose 2 : ℝ) * (1 / (p * q * (n : ℝ) ^ 2))) := by
    calc
      (1 + 1 / (p * q * (n : ℝ) ^ 2)) ^ (n.choose 2)
          ≤ (Real.exp (1 / (p * q * (n : ℝ) ^ 2))) ^ (n.choose 2) :=
        pow_le_pow_left₀ hnn hterm _
      _ = Real.exp ((n.choose 2 : ℝ) * (1 / (p * q * (n : ℝ) ^ 2))) := by
        rw [← Real.exp_natCast_mul]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hchoose_le : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      clear hn hpow hnn hterm
      induction n with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
          simp only [Nat.add_sub_cancel] at ih ⊢
          linarith
    have hle : 2 * n.choose 2 ≤ n * n := by
      rw [hnat]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
    linarith [sq (n : ℝ)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < 2 * p * q * (n : ℝ) ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpq : 0 < p * q := mul_pos hp hq
  nlinarith

/-- Exact Theorem D inner-tail exponent identity (§7):
    `(√2 - √(9/8))² / 2 = 1 / 16`. -/
theorem theoremD_inner_exponent :
    (Real.sqrt 2 - Real.sqrt (9 / 8 : ℝ)) ^ 2 / 2 = 1 / 16 := by
  have h98 : Real.sqrt (9 / 8 : ℝ) = (3 / 4 : ℝ) * Real.sqrt 2 := by
    have h1 : (9 / 8 : ℝ) = (3 / 4 : ℝ) ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h98]
  have hsub : Real.sqrt 2 - 3 / 4 * Real.sqrt 2 = (1 / 4 : ℝ) * Real.sqrt 2 := by ring
  rw [hsub]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq2]

/-- Exact Theorem D outer/inner exponent balance (§7):
    both `1 - (√(9/8))² / 2` and `1/2 - (√2 - √(9/8))² / 2` equal `7 / 16`. -/
theorem theoremD_outer_inner_balance :
    1 - (Real.sqrt (9 / 8 : ℝ)) ^ 2 / 2 = 7 / 16 ∧
    (1 / 2 : ℝ) - (Real.sqrt 2 - Real.sqrt (9 / 8 : ℝ)) ^ 2 / 2 = 7 / 16 := by
  constructor
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [theoremD_inner_exponent]; norm_num

/-- Exact Theorem D threshold-gap exponent arithmetic (§7):
    `7/16 + 1/4 - 1/2 = 3/16`. -/
theorem theoremD_gap_exponent :
    (7 / 16 : ℚ) + 1 / 4 - 1 / 2 = 3 / 16 := by
  norm_num

/-- Minimax optimality of `c = √(9/8)` in Theorem D (§7):
    for every `c : ℝ`, `min (1 - c²/2) (1/2 - (√2 - c)²/2) ≤ 7/16`, with equality at
    `c = √(9/8)`. -/
theorem theoremD_balance_optimal (c : ℝ) :
    min (1 - c ^ 2 / 2) ((1 / 2 : ℝ) - (Real.sqrt 2 - c) ^ 2 / 2) ≤ 7 / 16 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hc : c ≤ (3 / 4 : ℝ) * Real.sqrt 2
  · refine min_le_of_right_le ?_
    have hdiff : (1 / 4 : ℝ) * Real.sqrt 2 ≤ Real.sqrt 2 - c := by linarith
    have hsq : ((1 / 4 : ℝ) * Real.sqrt 2) ^ 2 ≤ (Real.sqrt 2 - c) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    nlinarith [hsq2]
  · refine min_le_of_left_le ?_
    have hgt : (3 / 4 : ℝ) * Real.sqrt 2 ≤ c := le_of_not_ge hc
    have hsq : ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgt 2
    nlinarith [hsq2]

end AlgebraicIdentities

end TCLGnp
