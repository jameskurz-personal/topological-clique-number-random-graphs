module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# Deterministic Graph Core for the Topological Clique Number of Random Graphs

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Machine-checked Lean 4.37.0 formalization of the exact finite-graph inequalities and lemmas
underlying *The Topological Clique Number of Random Graphs: Second-Order Term, Two-Point
Concentration, and the First-Moment Gap* (§2, §6.2, §7):

1. **Missing-pair obstruction (`tcl_le_T`, §2.1):** Any subdivision of $K_t$ in an $n$-vertex
   simple graph $G$ forces $F_t(G) = M_t(G) - \binom{t}{2} + n - t \ge 0$, hence
   $\mathrm{tcl}(G) \le T(G)$.
2. **Exact two-sided step bounds and strict decrease (`F_step_bounds`, `F_strictAnti`, §2.2):**
   For $1 \le t < n$,
   $$-(t + 1) \le F_{t+1}(G) - F_t(G) \le \frac{2 M_{t+1}(G)}{t + 1} - (t + 1) \le -1,$$
   so $F_t(G)$ is strictly decreasing and $F_t(G) \ge 0 \iff t \le T(G)$.
3. **Deletion stability of the canonical first maximizer (`firstMaximizer_delete_disjoint`, §2.3):**
   With respect to any fixed deterministic total order on vertex subsets (restricted upon
   deletion), if $W \cap B^*(G) = \emptyset$ then $B^*(G)$ remains the unique first maximizer
   of $G - W$.
4. **Local swap optimality (`maximizer_swap_ineq`, §7):** For every maximizer $B$ of size $t$,
   every $v \in B$, and every $w \notin B$,
   $d_B(v) + \mathbf{1}_{vw \in E(G)} \ge d_B(w)$.
5. **Greedy matching bound and Hall rounding (`exists_greedy_matching`, `hall_matching_rounding`,
   §6.2):** Every $s$-edge simple graph on $t \ge 2$ vertices has a matching of size at least
   $\lceil s / (2t - 3) \rceil$, and for $s \ge \lfloor n/2 \rfloor + 1$ this is at least
   $\lceil n / (4t) \rceil$.
-/

@[expose] public section

namespace TCLGnp

open Finset

section InducedCounts

variable {n : ℕ}

/-- Ordered vertex pairs `(u, v)` in `B` with `u < v`. -/
def orderedPairs (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ B).filter (fun p => p.1 < p.2)

/-- Induced edge set of `G` on `B`, represented as ordered pairs `u < v`. -/
def inducedEdgeSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (orderedPairs B).filter (fun p => G.Adj p.1 p.2)

/-- Induced non-edge set of `G` on `B`, represented as ordered pairs `u < v`. -/
def inducedNonEdgeSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (orderedPairs B).filter (fun p => ¬ G.Adj p.1 p.2)

/-- Number of edges of `G` induced by `B`. -/
def inducedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : ℕ :=
  (inducedEdgeSet G B).card

/-- Number of non-edges of `G` induced by `B`. -/
def inducedNonEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : ℕ :=
  (inducedNonEdgeSet G B).card

/-- Degree of vertex `v` into `B` in graph `G`. -/
def degInto (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) (v : Fin n) : ℕ :=
  (B.filter (fun u => G.Adj v u)).card

/-- The number of ordered pairs `u < v` in `B` equals `B.card.choose 2`. -/
theorem card_orderedPairs (B : Finset (Fin n)) :
    (orderedPairs B).card = B.card.choose 2 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp [orderedPairs]
  | @insert a s ha ih =>
    have hsplit : orderedPairs (insert a s) =
        orderedPairs s ∪
          ((s.filter (fun b => a < b)).image (fun b => (a, b)) ∪
           (s.filter (fun b => b < a)).image (fun b => (b, a))) := by
      ext ⟨x, y⟩
      simp only [orderedPairs, mem_filter, mem_product, mem_insert, mem_union, mem_image]
      constructor
      · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
        · exact (lt_irrefl _ hxy).elim
        · exact Or.inr (Or.inl ⟨y, ⟨hy, hxy⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨x, ⟨hx, hxy⟩, rfl⟩)
        · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
      · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨b, ⟨hb, hab⟩, h⟩ | ⟨b, ⟨hb, hba⟩, h⟩)
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
        · cases h
          exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
        · cases h
          exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hba⟩
    have hdisj1 : Disjoint (orderedPairs s)
        ((s.filter (fun b => a < b)).image (fun b => (a, b)) ∪
         (s.filter (fun b => b < a)).image (fun b => (b, a))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [orderedPairs, mem_filter, mem_product] at hp1
      simp only [mem_union, mem_image, mem_filter] at hp2
      rcases hp2 with ⟨b, ⟨_, _⟩, rfl⟩ | ⟨b, ⟨_, _⟩, rfl⟩
      · exact ha hp1.1.1
      · exact ha hp1.1.2
    have hdisj2 : Disjoint ((s.filter (fun b => a < b)).image (fun b => (a, b)))
        ((s.filter (fun b => b < a)).image (fun b => (b, a))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_image, mem_filter] at hp1 hp2
      rcases hp1 with ⟨b₁, ⟨_, h₁⟩, rfl⟩
      rcases hp2 with ⟨b₂, ⟨_, h₂⟩, h⟩
      have hba : b₂ = a := by simpa using congrArg Prod.fst h
      exact (lt_irrefl a (hba ▸ h₂))
    have hinj1 : Function.Injective (fun b : Fin n => (a, b)) := by
      intro x y h; exact congrArg Prod.snd h
    have hinj2 : Function.Injective (fun b : Fin n => (b, a)) := by
      intro x y h; exact congrArg Prod.fst h
    have hcard_part : (s.filter (fun b => a < b)).card + (s.filter (fun b => b < a)).card = s.card := by
      have hcompl : s.filter (fun b => b < a) = s.filter (fun b => ¬ (a < b)) := by
        ext b
        simp only [mem_filter]
        constructor
        · intro ⟨hb, hba⟩; exact ⟨hb, not_lt.mpr (le_of_lt hba)⟩
        · intro ⟨hb, hna⟩
          refine ⟨hb, lt_of_le_of_ne (not_lt.mp hna) ?_⟩
          intro hba; exact ha (hba ▸ hb)
      have hdisj_p : Disjoint (s.filter (fun b => a < b)) (s.filter (fun b => ¬ (a < b))) := by
        rw [Finset.disjoint_left]
        intro b h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hcompl, ← Finset.card_union_of_disjoint hdisj_p, Finset.filter_union_filter_not_eq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      hcard_part, ih, Finset.card_insert_of_notMem ha]
    have hchoose : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

/-- Induced edges plus induced non-edges equal `C(|B|, 2)`. -/
theorem inducedEdges_add_nonEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) :
    inducedEdges G B + inducedNonEdges G B = B.card.choose 2 := by
  unfold inducedEdges inducedNonEdges inducedEdgeSet inducedNonEdgeSet
  have hdisj : Disjoint ((orderedPairs B).filter (fun p => G.Adj p.1 p.2))
      ((orderedPairs B).filter (fun p => ¬ G.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, card_orderedPairs]

/-- Induced edge count is bounded by `C(|B|, 2)`. -/
theorem inducedEdges_le_choose (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) :
    inducedEdges G B ≤ B.card.choose 2 := by
  have h := inducedEdges_add_nonEdges G B
  omega

/-- Handshaking lemma for the induced subgraph `G[B]`. -/
theorem handshaking_induced (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) :
    2 * inducedEdges G B = ∑ v ∈ B, degInto G B v := by
  classical
  let Eall := (B ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  have hsum : ∑ v ∈ B, degInto G B v = Eall.card := by
    unfold degInto Eall
    have h1 : (B ×ˢ B).filter (fun p => G.Adj p.1 p.2) =
        B.biUnion (fun v => (B.filter (fun u => G.Adj v u)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hv, hu⟩, hadj⟩
        exact ⟨v, hv, u, ⟨hu, hadj⟩, rfl⟩
      · rintro ⟨v', hv', u', ⟨hu', hadj⟩, h⟩
        cases h
        exact ⟨⟨hv', hu'⟩, hadj⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_image_of_injective]
      intro x y h; exact congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_image, mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  rw [hsum]
  let Elt := inducedEdgeSet G B
  let Egt := (B ×ˢ B).filter (fun p => p.2 < p.1 ∧ G.Adj p.1 p.2)
  have hpart : Eall = Elt ∪ Egt := by
    ext ⟨u, v⟩
    simp only [Eall, Elt, Egt, inducedEdgeSet, orderedPairs, mem_filter, mem_product, mem_union]
    constructor
    · rintro ⟨⟨hu, hv⟩, hadj⟩
      have hne : u ≠ v := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨⟨hu, hv⟩, hlt⟩, hadj⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt, hadj⟩
    · rintro (⟨⟨⟨hu, hv⟩, _⟩, hadj⟩ | ⟨⟨hu, hv⟩, _, hadj⟩)
      · exact ⟨⟨hu, hv⟩, hadj⟩
      · exact ⟨⟨hu, hv⟩, hadj⟩
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Elt, Egt, inducedEdgeSet, orderedPairs, mem_filter, mem_product] at hp1 hp2
    exact (lt_asymm hp1.1.2 hp2.2.1)
  have hswap : Egt = Elt.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [Egt, Elt, inducedEdgeSet, orderedPairs, mem_filter, mem_product, mem_image, Prod.swap]
    constructor
    · rintro ⟨⟨hu, hv⟩, hvu, hadj⟩
      exact ⟨(v, u), ⟨⟨⟨hv, hu⟩, hvu⟩, (G.adj_comm _ _).mp hadj⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hab⟩, hadj⟩, h⟩
      cases h
      exact ⟨⟨hb, ha⟩, hab, (G.adj_comm _ _).mp hadj⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, hswap,
    Finset.card_image_of_injective _ Prod.swap_injective]
  unfold inducedEdges
  change 2 * Elt.card = Elt.card + Elt.card
  omega

/-- Deleting a vertex `v ∈ B` removes exactly `degInto G B v` edges from `G[B]`. -/
theorem inducedEdges_erase (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) {v : Fin n} (hv : v ∈ B) :
    inducedEdges G (B.erase v) + degInto G B v = inducedEdges G B := by
  classical
  let E := inducedEdgeSet G B
  let E0 := inducedEdgeSet G (B.erase v)
  let Ev := E.filter (fun p => p.1 = v ∨ p.2 = v)
  have hpart : E = E0 ∪ Ev := by
    ext ⟨x, y⟩
    simp only [E, E0, Ev, inducedEdgeSet, orderedPairs, mem_filter, mem_product, mem_union, mem_erase]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hadj⟩
      by_cases h : x = v ∨ y = v
      · exact Or.inr ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hadj⟩, h⟩
      · push Not at h
        exact Or.inl ⟨⟨⟨⟨h.1, hx⟩, ⟨h.2, hy⟩⟩, hxy⟩, hadj⟩
    · rintro (⟨⟨⟨⟨_, hx⟩, ⟨_, hy⟩⟩, hxy⟩, hadj⟩ | ⟨h, _⟩)
      · exact ⟨⟨⟨hx, hy⟩, hxy⟩, hadj⟩
      · exact h
  have hdisj : Disjoint E0 Ev := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [E0, Ev, E, inducedEdgeSet, orderedPairs, mem_filter, mem_product, mem_erase] at h1 h2
    rcases h2.2 with rfl | rfl
    · exact h1.1.1.1.1 rfl
    · exact h1.1.1.2.1 rfl
  have hbij : Ev.card = degInto G B v := by
    unfold degInto
    refine Finset.card_bij (fun p _ => if p.1 = v then p.2 else p.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Ev, E, inducedEdgeSet, orderedPairs, mem_filter, mem_product] at hp
      simp only [mem_filter]
      rcases hp.2 with rfl | rfl
      · simp [hp.1.1.1.2, hp.1.2]
      · have hne : x ≠ y := ne_of_lt hp.1.1.2
        simp [hne, hp.1.1.1.1, (G.adj_comm _ _).mp hp.1.2]
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Ev, E, inducedEdgeSet, orderedPairs, mem_filter, mem_product] at h1 h2
      rcases h1.2 with hx1 | hy1 <;> rcases h2.2 with hx2 | hy2
      · simp only [hx1, hx2, ↓reduceIte] at heq
        exact Prod.ext (hx1.trans hx2.symm) heq
      · have hne2 : x₂ ≠ v := by rw [← hy2]; exact ne_of_lt h2.1.1.2
        simp only [hx1, hne2, ↓reduceIte] at heq
        have hlt1 : v < y₁ := hx1 ▸ h1.1.1.2
        have hlt2 : y₁ < v := heq ▸ hy2 ▸ h2.1.1.2
        exact (lt_asymm hlt1 hlt2).elim
      · have hne1 : x₁ ≠ v := by rw [← hy1]; exact ne_of_lt h1.1.1.2
        simp only [hne1, hx2, ↓reduceIte] at heq
        have hlt1 : x₁ < v := hy1 ▸ h1.1.1.2
        have hlt2 : v < x₁ := heq ▸ hx2 ▸ h2.1.1.2
        exact (lt_asymm hlt1 hlt2).elim
      · have hne1 : x₁ ≠ v := by rw [← hy1]; exact ne_of_lt h1.1.1.2
        have hne2 : x₂ ≠ v := by rw [← hy2]; exact ne_of_lt h2.1.1.2
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext heq (hy1.trans hy2.symm)
    · intro u hu
      simp only [mem_filter] at hu
      have hne : v ≠ u := G.ne_of_adj hu.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(v, u), ?_, by simp⟩
        simp only [Ev, E, inducedEdgeSet, orderedPairs, mem_filter, mem_product]
        exact ⟨⟨⟨⟨hv, hu.1⟩, hlt⟩, hu.2⟩, Or.inl trivial⟩
      · refine ⟨(u, v), ?_, by simp [ne_of_lt hgt]⟩
        simp only [Ev, E, inducedEdgeSet, orderedPairs, mem_filter, mem_product]
        exact ⟨⟨⟨⟨hu.1, hv⟩, hgt⟩, (G.adj_comm _ _).mp hu.2⟩, Or.inr trivial⟩
  unfold inducedEdges
  rw [show inducedEdgeSet G B = E from rfl, hpart, Finset.card_union_of_disjoint hdisj, hbij]

/-- Inserting a vertex `w ∉ B` adds exactly `degInto G B w` edges to `G[B]`. -/
theorem inducedEdges_insert (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) {w : Fin n} (hw : w ∉ B) :
    inducedEdges G (insert w B) = inducedEdges G B + degInto G B w := by
  have h1 := inducedEdges_erase G (insert w B) (Finset.mem_insert_self w B)
  rw [Finset.erase_insert hw] at h1
  have hdeg : degInto G (insert w B) w = degInto G B w := by
    unfold degInto
    congr 1
    ext u
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hu, hadj⟩
      · exact (G.ne_of_adj hadj rfl).elim
      · exact ⟨hu, hadj⟩
    · rintro ⟨hu, hadj⟩
      exact ⟨Or.inr hu, hadj⟩
  omega

/-- Adding a vertex never decreases the induced edge count. -/
theorem inducedEdges_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B₁ B₂ : Finset (Fin n)} (h : B₁ ⊆ B₂) :
    inducedEdges G B₁ ≤ inducedEdges G B₂ := by
  unfold inducedEdges inducedEdgeSet orderedPairs
  refine Finset.card_le_card ?_
  intro p hp
  simp only [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨⟨h hp.1.1.1, h hp.1.1.2⟩, hp.1.2⟩, hp.2⟩

end InducedCounts

section ThresholdAndStepBounds

variable {n : ℕ}

/-- Maximum number of edges induced by any `t`-vertex subset of `G`. -/
def maxInducedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard t).sup (inducedEdges G)

/-- Surplus / deficit function `F_t(G) = M_t(G) - C(t, 2) + n - t`. -/
def deficitF (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) : ℤ :=
  (maxInducedEdges G t : ℤ) - (t.choose 2 : ℤ) + (n : ℤ) - (t : ℤ)

/-- Threshold `T(G) = max {t ≤ n : F_t(G) ≥ 0}`. -/
def thresholdT (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((Finset.range (n + 1)).filter (fun t => 0 ≤ deficitF G t)).sup id

/-- Every `t`-subset has at most `M_t(G)` induced edges. -/
theorem inducedEdges_le_maxInducedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B : Finset (Fin n)} {t : ℕ} (hB : B.card = t) :
    inducedEdges G B ≤ maxInducedEdges G t := by
  unfold maxInducedEdges
  exact Finset.le_sup (f := inducedEdges G) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB⟩)

/-- For `t ≤ n`, there exists a `t`-subset attaining `M_t(G)`. -/
theorem exists_maximizer (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t ≤ n) :
    ∃ B : Finset (Fin n), B.card = t ∧ inducedEdges G B = maxInducedEdges G t := by
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard t).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using ht
  obtain ⟨B, hBmem, hBeq⟩ := Finset.exists_mem_eq_sup _ hne (inducedEdges G)
  exact ⟨B, (Finset.mem_powersetCard.mp hBmem).2, hBeq.symm⟩

/-- Upper bound `M_t(G) ≤ C(t, 2)` for `t ≤ n`. -/
theorem maxInducedEdges_le_choose (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t ≤ n) :
    maxInducedEdges G t ≤ t.choose 2 := by
  obtain ⟨B, hBcard, hBeq⟩ := exists_maximizer G ht
  rw [← hBeq, ← hBcard]
  exact inducedEdges_le_choose G B

/-- Extending an optimal `t`-set by an external vertex gives `M_t(G) ≤ M_{t+1}(G)`. -/
theorem maxInducedEdges_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t + 1 ≤ n) :
    maxInducedEdges G t ≤ maxInducedEdges G (t + 1) := by
  obtain ⟨B, hBcard, hBeq⟩ := exists_maximizer G (t := t) (by omega)
  have hne : (Finset.univ \ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hcard : (Finset.univ \ B).card = 0 := by rw [hemp]; rfl
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hBcard] at hcard
    omega
  obtain ⟨w, hw⟩ := hne
  have hwB : w ∉ B := (Finset.mem_sdiff.mp hw).2
  have hcard' : (insert w B).card = t + 1 := by rw [Finset.card_insert_of_notMem hwB, hBcard]
  calc
    maxInducedEdges G t = inducedEdges G B := hBeq.symm
    _ ≤ inducedEdges G (insert w B) := inducedEdges_mono G (Finset.subset_insert w B)
    _ ≤ maxInducedEdges G (t + 1) := inducedEdges_le_maxInducedEdges G hcard'

/-- Deleting a minimum-degree vertex from an optimal `(t + 1)`-set gives
    `(t + 1) * (M_{t+1}(G) - M_t(G)) ≤ 2 * M_{t+1}(G)` (§2.2). -/
theorem maxInducedEdges_step_avg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t + 1 ≤ n) :
    (t + 1) * (maxInducedEdges G (t + 1) - maxInducedEdges G t) ≤ 2 * maxInducedEdges G (t + 1) := by
  obtain ⟨B, hBcard, hBeq⟩ := exists_maximizer G ht
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hvB, hvmin⟩ := Finset.exists_min_image B (degInto G B) hBne
  have hsum_ge : (t + 1) * degInto G B v ≤ ∑ u ∈ B, degInto G B u := by
    calc
      (t + 1) * degInto G B v = B.card * degInto G B v := by rw [hBcard]
      _ = ∑ _u ∈ B, degInto G B v := by simp
      _ ≤ ∑ u ∈ B, degInto G B u := Finset.sum_le_sum (fun u hu => hvmin u hu)
  have hhs : ∑ u ∈ B, degInto G B u = 2 * maxInducedEdges G (t + 1) := by
    rw [← handshaking_induced G B, hBeq]
  have herase_card : (B.erase v).card = t := by
    rw [Finset.card_erase_of_mem hvB, hBcard]; omega
  have herase_le : inducedEdges G (B.erase v) ≤ maxInducedEdges G t :=
    inducedEdges_le_maxInducedEdges G herase_card
  have herase_eq : inducedEdges G (B.erase v) + degInto G B v = maxInducedEdges G (t + 1) := by
    rw [inducedEdges_erase G B hvB, hBeq]
  have hdiff : maxInducedEdges G (t + 1) - maxInducedEdges G t ≤ degInto G B v := by omega
  calc
    (t + 1) * (maxInducedEdges G (t + 1) - maxInducedEdges G t)
        ≤ (t + 1) * degInto G B v := Nat.mul_le_mul_left (t + 1) hdiff
    _ ≤ ∑ u ∈ B, degInto G B u := hsum_ge
    _ = 2 * maxInducedEdges G (t + 1) := hhs

/-- Exact two-sided step bounds on `F_{t+1}(G) - F_t(G)` (§2.2):
    `-(t + 1) ≤ F_{t+1} - F_t`,
    `(t + 1) * (F_{t+1} - F_t) ≤ 2 M_{t+1} - (t + 1)^2`,
    and `F_{t+1} - F_t ≤ -1`. -/
theorem F_step_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t + 1 ≤ n) :
    -(t + 1 : ℤ) ≤ deficitF G (t + 1) - deficitF G t ∧
    (t + 1 : ℤ) * (deficitF G (t + 1) - deficitF G t) ≤
      2 * (maxInducedEdges G (t + 1) : ℤ) - ((t + 1 : ℤ) * (t + 1 : ℤ)) ∧
    deficitF G (t + 1) - deficitF G t ≤ -1 := by
  have hchoose : ((t + 1).choose 2 : ℤ) = (t.choose 2 : ℤ) + (t : ℤ) := by
    have hc : (t + 1).choose 2 = t.choose 2 + t := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    exact_mod_cast hc
  have hdiff : deficitF G (t + 1) - deficitF G t =
      (maxInducedEdges G (t + 1) : ℤ) - (maxInducedEdges G t : ℤ) - (t + 1 : ℤ) := by
    unfold deficitF
    rw [hchoose]
    push_cast
    ring
  have hmono : maxInducedEdges G t ≤ maxInducedEdges G (t + 1) := maxInducedEdges_mono G ht
  have havg : (t + 1) * (maxInducedEdges G (t + 1) - maxInducedEdges G t) ≤
      2 * maxInducedEdges G (t + 1) := maxInducedEdges_step_avg G ht
  have hle_choose : maxInducedEdges G (t + 1) ≤ (t + 1).choose 2 :=
    maxInducedEdges_le_choose G ht
  have htwo_choose : 2 * (t + 1).choose 2 = (t + 1) * t := by
    clear hmono havg hle_choose hdiff hchoose ht
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  have havg_z : (t + 1 : ℤ) * ((maxInducedEdges G (t + 1) : ℤ) - (maxInducedEdges G t : ℤ)) ≤
      2 * (maxInducedEdges G (t + 1) : ℤ) := by
    have hsub : ((maxInducedEdges G (t + 1) - maxInducedEdges G t : ℕ) : ℤ) =
        (maxInducedEdges G (t + 1) : ℤ) - (maxInducedEdges G t : ℤ) := by
      exact Nat.cast_sub hmono
    rw [← hsub]
    exact_mod_cast havg
  have hupper_avg : (t + 1 : ℤ) * (deficitF G (t + 1) - deficitF G t) ≤
      2 * (maxInducedEdges G (t + 1) : ℤ) - ((t + 1 : ℤ) * (t + 1 : ℤ)) := by
    rw [hdiff]
    linarith
  have hupper_neg1 : deficitF G (t + 1) - deficitF G t ≤ -1 := by
    have h2m : (2 * (maxInducedEdges G (t + 1) : ℤ)) ≤ (t + 1 : ℤ) * (t : ℤ) := by
      have : 2 * maxInducedEdges G (t + 1) ≤ (t + 1) * t := by omega
      exact_mod_cast this
    have hprod : (t + 1 : ℤ) * (deficitF G (t + 1) - deficitF G t) ≤ -(t + 1 : ℤ) := by
      nlinarith
    nlinarith
  refine ⟨?_, hupper_avg, hupper_neg1⟩
  rw [hdiff]
  have hmono_z : (maxInducedEdges G t : ℤ) ≤ (maxInducedEdges G (t + 1) : ℤ) := by exact_mod_cast hmono
  linarith

/-- `F_t(G)` is strictly decreasing on `{0, 1, ..., n}` (§2.2). -/
theorem F_strictAnti (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2n : t₂ ≤ n) :
    deficitF G t₂ < deficitF G t₁ := by
  induction t₂ with
  | zero => omega
  | succ k ih =>
    have hstep := (F_step_bounds G h2n).2.2
    by_cases h : t₁ = k
    · subst h; linarith
    · have hlt : t₁ < k := by omega
      have hprev := ih hlt (by omega)
      linarith

/-- Characterization of `T(G)`: for `t ≤ n`, `F_t(G) ≥ 0 ↔ t ≤ T(G)` (§2.2). -/
theorem deficitF_nonneg_iff_le_thresholdT (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : t ≤ n) :
    0 ≤ deficitF G t ↔ t ≤ thresholdT G := by
  have h0 : 0 ≤ deficitF G 0 := by
    unfold deficitF maxInducedEdges
    simp
    omega
  have hne : ((Finset.range (n + 1)).filter (fun s => 0 ≤ deficitF G s)).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h0⟩⟩
  constructor
  · intro hFt
    unfold thresholdT
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), hFt⟩)
  · intro hle
    obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup _ hne id
    have hs_mem := Finset.mem_filter.mp hs
    have hs_le_n : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem.1)
    have hT_eq : thresholdT G = s := hseq
    rw [hT_eq] at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact le_of_lt (lt_of_le_of_lt hs_mem.2 (F_strictAnti G hlt hs_le_n))
    · exact hs_mem.2

end ThresholdAndStepBounds

section SubdivisionBound

variable {n : ℕ}

/-- A subdivision of `K_t` in `G`: a `t`-element branch set together with nonempty,
    pairwise disjoint sets of interior path vertices outside the branch set, one for each
    non-edge of `G[branch]`. -/
structure KSubdivision (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) where
  branch : Finset (Fin n)
  card_branch : branch.card = t
  interior : Fin n × Fin n → Finset (Fin n)
  interior_nonempty : ∀ p ∈ inducedNonEdgeSet G branch, (interior p).Nonempty
  interior_disjoint_branch : ∀ p ∈ inducedNonEdgeSet G branch, Disjoint (interior p) branch
  interior_pairwiseDisjoint :
    (inducedNonEdgeSet G branch : Set (Fin n × Fin n)).PairwiseDisjoint interior

/-- Every `K_t`-subdivision has at most `n - t` non-edges inside its branch set (§2.1). -/
theorem subdivision_nonedges_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (S : KSubdivision G t) :
    inducedNonEdges G S.branch ≤ n - t := by
  classical
  have hsub : (inducedNonEdgeSet G S.branch).biUnion S.interior ⊆ Finset.univ \ S.branch := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨p, hp, hvp⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    exact Finset.disjoint_left.mp (S.interior_disjoint_branch p hp) hvp
  have hcard_union : ((inducedNonEdgeSet G S.branch).biUnion S.interior).card =
      ∑ p ∈ inducedNonEdgeSet G S.branch, (S.interior p).card :=
    Finset.card_biUnion S.interior_pairwiseDisjoint
  have hsum_ge : inducedNonEdges G S.branch ≤
      ∑ p ∈ inducedNonEdgeSet G S.branch, (S.interior p).card := by
    unfold inducedNonEdges
    calc
      (inducedNonEdgeSet G S.branch).card = ∑ _p ∈ inducedNonEdgeSet G S.branch, 1 := by simp
      _ ≤ ∑ p ∈ inducedNonEdgeSet G S.branch, (S.interior p).card :=
        Finset.sum_le_sum (fun p hp => Finset.card_pos.mpr (S.interior_nonempty p hp))
  have hcompl_card : (Finset.univ \ S.branch).card = n - t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      S.card_branch]
  calc
    inducedNonEdges G S.branch ≤ ((inducedNonEdgeSet G S.branch).biUnion S.interior).card := by
      rw [hcard_union]; exact hsum_ge
    _ ≤ (Finset.univ \ S.branch).card := Finset.card_le_card hsub
    _ = n - t := hcompl_card

/-- Missing-pair obstruction (§2.1): if `G` contains a subdivision of `K_t`, then `F_t(G) ≥ 0`. -/
theorem subdivision_forces_F_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (S : KSubdivision G t) :
    0 ≤ deficitF G t := by
  have hne := subdivision_nonedges_le G S
  have hsum := inducedEdges_add_nonEdges G S.branch
  rw [S.card_branch] at hsum
  have hle_M : inducedEdges G S.branch ≤ maxInducedEdges G t :=
    inducedEdges_le_maxInducedEdges G S.card_branch
  have ht_le_n : t ≤ n := by
    have : S.branch.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [S.card_branch] using this
  unfold deficitF
  omega

/-- Deterministic upper bound `tcl(G) ≤ T(G)` (§2.1): any `K_t`-subdivision satisfies `t ≤ T(G)`. -/
theorem tcl_le_T (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (S : KSubdivision G t) :
    t ≤ thresholdT G := by
  have ht_le_n : t ≤ n := by
    have : S.branch.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [S.card_branch] using this
  exact (deficitF_nonneg_iff_le_thresholdT G ht_le_n).mp (subdivision_forces_F_nonneg G S)

end SubdivisionBound

section DeletionStabilityAndSwaps

variable {n : ℕ}

/-- Graph obtained from `G` by deleting all edges incident to `W` (modeling `G - W`
    on the surviving vertex set `univ \ W` while preserving the original vertex labels). -/
def deleteVertices (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ∉ W ∧ v ∉ W ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, (G.adj_comm _ _).mp h.2.2⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.2.2 rfl⟩

instance deleteVerticesDecidableRel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) : DecidableRel (deleteVertices G W).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- If `B` is disjoint from `W`, deleting `W` does not change `inducedEdges G B`. -/
theorem inducedEdges_deleteVertices_of_disjoint (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B W : Finset (Fin n)} (hdisj : Disjoint B W) :
    inducedEdges (deleteVertices G W) B = inducedEdges G B := by
  unfold inducedEdges inducedEdgeSet
  congr 1
  ext ⟨u, v⟩
  simp only [orderedPairs, mem_filter, mem_product]
  change (((u ∈ B ∧ v ∈ B) ∧ u < v) ∧ u ∉ W ∧ v ∉ W ∧ G.Adj u v) ↔
    (((u ∈ B ∧ v ∈ B) ∧ u < v) ∧ G.Adj u v)
  constructor
  · rintro ⟨huv, _, _, hadj⟩
    exact ⟨huv, hadj⟩
  · rintro ⟨⟨⟨hu, hv⟩, hlt⟩, hadj⟩
    exact ⟨⟨⟨hu, hv⟩, hlt⟩, Finset.disjoint_left.mp hdisj hu,
      Finset.disjoint_left.mp hdisj hv, hadj⟩

/-- Predicate stating that `B` is the first maximizer of `inducedEdges G` over a family `S`
    under a deterministic tie-breaking key `key : Finset (Fin n) → ℕ`. -/
def IsFirstMaximizer (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (key : Finset (Fin n) → ℕ) (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  B ∈ S ∧
  (∀ B' ∈ S, inducedEdges G B' ≤ inducedEdges G B) ∧
  (∀ B' ∈ S, inducedEdges G B' = inducedEdges G B → key B ≤ key B')

/-- With an injective tie-breaking key, the first maximizer over `S` is unique. -/
theorem firstMaximizer_unique (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {key : Finset (Fin n) → ℕ} (hkey : Function.Injective key)
    {S : Finset (Finset (Fin n))} {B₁ B₂ : Finset (Fin n)}
    (h1 : IsFirstMaximizer G key S B₁) (h2 : IsFirstMaximizer G key S B₂) :
    B₁ = B₂ := by
  have heq : inducedEdges G B₁ = inducedEdges G B₂ :=
    le_antisymm (h2.2.1 B₁ h1.1) (h1.2.1 B₂ h2.1)
  have hk1 : key B₁ ≤ key B₂ := h1.2.2 B₂ h2.1 heq.symm
  have hk2 : key B₂ ≤ key B₁ := h2.2.2 B₁ h1.1 heq
  exact hkey (le_antisymm hk1 hk2)

/-- Signature deletion-stability lemma (§2.3): if `B` is the first maximizer of `G` among all
    `t`-sets and `B` is disjoint from `W`, then `B` remains the first maximizer of `G - W`
    among all `t`-sets avoiding `W` (under the restricted deterministic order). -/
theorem firstMaximizer_delete_disjoint (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {key : Finset (Fin n) → ℕ} {t : ℕ} {B W : Finset (Fin n)}
    (hB : IsFirstMaximizer G key ((Finset.univ : Finset (Fin n)).powersetCard t) B)
    (hdisj : Disjoint B W) :
    IsFirstMaximizer (deleteVertices G W) key ((Finset.univ \ W).powersetCard t) B := by
  have hBcard : B.card = t := (Finset.mem_powersetCard.mp hB.1).2
  have hBsub : B ⊆ Finset.univ \ W := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisj hv⟩
  refine ⟨Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩, ?_, ?_⟩
  · intro B' hB'
    rcases Finset.mem_powersetCard.mp hB' with ⟨hB'sub, hB'card⟩
    have hB'disj : Disjoint B' W := by
      rw [Finset.disjoint_left]
      intro v hv
      exact (Finset.mem_sdiff.mp (hB'sub hv)).2
    rw [inducedEdges_deleteVertices_of_disjoint G hB'disj,
      inducedEdges_deleteVertices_of_disjoint G hdisj]
    exact hB.2.1 B' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B', hB'card⟩)
  · intro B' hB' heq
    rcases Finset.mem_powersetCard.mp hB' with ⟨hB'sub, hB'card⟩
    have hB'disj : Disjoint B' W := by
      rw [Finset.disjoint_left]
      intro v hv
      exact (Finset.mem_sdiff.mp (hB'sub hv)).2
    rw [inducedEdges_deleteVertices_of_disjoint G hB'disj,
      inducedEdges_deleteVertices_of_disjoint G hdisj] at heq
    exact hB.2.2 B' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B', hB'card⟩) heq

/-- Local 1-swap optimality inequality (§7, Theorem D): for any maximizer `B` of `inducedEdges G`
    among `t`-sets, every `v ∈ B` and every `w ∉ B`,
    `degInto G B v + 1_{vw ∈ E(G)} ≥ degInto G B w`. -/
theorem maximizer_swap_ineq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} {B : Finset (Fin n)} (hBcard : B.card = t)
    (hmax : inducedEdges G B = maxInducedEdges G t)
    {v w : Fin n} (hv : v ∈ B) (hw : w ∉ B) :
    degInto G B w ≤ degInto G B v + if G.Adj v w then 1 else 0 := by
  classical
  have hw_not_erase : w ∉ B.erase v := fun h => hw (Finset.mem_of_mem_erase h)
  let B' := insert w (B.erase v)
  have hB'card : B'.card = t := by
    rw [Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_of_mem hv, hBcard]
    have hpos : 1 ≤ t := by rw [← hBcard]; exact Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hle : inducedEdges G B' ≤ inducedEdges G B := by
    rw [hmax]
    exact inducedEdges_le_maxInducedEdges G hB'card
  have hB'eq : inducedEdges G B' = inducedEdges G (B.erase v) + degInto G (B.erase v) w :=
    inducedEdges_insert G (B.erase v) hw_not_erase
  have hBeq : inducedEdges G (B.erase v) + degInto G B v = inducedEdges G B :=
    inducedEdges_erase G B hv
  have hdeg_rel : degInto G B w = degInto G (B.erase v) w + if G.Adj v w then 1 else 0 := by
    unfold degInto
    have hpart : B.filter (fun u => G.Adj w u) =
        (B.erase v).filter (fun u => G.Adj w u) ∪
          (if G.Adj v w then {v} else ∅) := by
      ext u
      by_cases hadj : G.Adj v w
      · simp only [hadj, ↓reduceIte, mem_filter, mem_union, mem_erase, mem_singleton]
        constructor
        · intro ⟨hu, hwu⟩
          by_cases huv : u = v
          · exact Or.inr huv
          · exact Or.inl ⟨⟨huv, hu⟩, hwu⟩
        · rintro (⟨⟨_, hu⟩, hwu⟩ | rfl)
          · exact ⟨hu, hwu⟩
          · exact ⟨hv, (G.adj_comm _ _).mp hadj⟩
      · simp only [hadj, ↓reduceIte, mem_filter, mem_union, mem_erase, notMem_empty, or_false]
        constructor
        · intro ⟨hu, hwu⟩
          refine ⟨⟨?_, hu⟩, hwu⟩
          rintro rfl
          exact hadj ((G.adj_comm _ _).mp hwu)
        · rintro ⟨⟨_, hu⟩, hwu⟩
          exact ⟨hu, hwu⟩
    have hdisj : Disjoint ((B.erase v).filter (fun u => G.Adj w u))
        (if G.Adj v w then {v} else ∅) := by
      by_cases hadj : G.Adj v w
      · simp only [hadj, ↓reduceIte, Finset.disjoint_singleton_right, mem_filter, mem_erase]
        rintro ⟨⟨hne, _⟩, _⟩; exact hne rfl
      · simp [hadj]
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    by_cases hadj : G.Adj v w <;> simp [hadj]
  omega

end DeletionStabilityAndSwaps

section GreedyMatching

/-- A set of ordered pairs `M` is a matching if distinct pairs share no vertex. -/
def IsMatching {t : ℕ} (M : Finset (Fin t × Fin t)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Any ordered edge `(u, v)` with `u < v` in `Fin t` intersects at most `2t - 3`
    ordered edges (including itself). -/
theorem card_touching_ordered_edges_le {t : ℕ} (ht : 2 ≤ t)
    {e : Fin t × Fin t} (he : e.1 < e.2) :
    (((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).filter
      (fun f => f.1 < f.2 ∧ (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2))).card ≤ 2 * t - 3 := by
  classical
  let U : Finset (Fin t) := (Finset.univ.erase e.1).erase e.2
  have hUcard : U.card = t - 2 := by
    have he2 : e.2 ∈ (Finset.univ : Finset (Fin t)).erase e.1 :=
      Finset.mem_erase.mpr ⟨(ne_of_lt he).symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem he2, Finset.card_erase_of_mem (Finset.mem_univ e.1),
      Finset.card_univ, Fintype.card_fin]
    omega
  let S1 : Finset (Fin t × Fin t) := U.image (fun w => if w < e.1 then (w, e.1) else (e.1, w))
  let S2 : Finset (Fin t × Fin t) := U.image (fun w => if w < e.2 then (w, e.2) else (e.2, w))
  have hsub : (((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).filter
      (fun f => f.1 < f.2 ∧ (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2))) ⊆
      insert e (S1 ∪ S2) := by
    intro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_product, mem_univ, true_and] at hxy
    rcases hxy with ⟨hlt, htouch⟩
    simp only [mem_insert, mem_union, S1, S2, mem_image, U, mem_erase, mem_univ, and_true]
    by_cases hxe : (x, y) = e
    · exact Or.inl hxe
    · refine Or.inr ?_
      rcases htouch with rfl | rfl | rfl | rfl
      · have hy2 : y ≠ e.2 := fun h => hxe (Prod.ext rfl h)
        have hy1 : y ≠ e.1 := (ne_of_lt hlt).symm
        refine Or.inl ⟨y, ⟨hy2, hy1⟩, ?_⟩
        simp [not_lt.mpr (le_of_lt hlt)]
      · have hy1 : y ≠ e.1 := ne_of_gt (lt_trans he hlt)
        have hy2 : y ≠ e.2 := (ne_of_lt hlt).symm
        refine Or.inr ⟨y, ⟨hy2, hy1⟩, ?_⟩
        simp [not_lt.mpr (le_of_lt hlt)]
      · have hx1 : x ≠ e.1 := ne_of_lt hlt
        have hx2 : x ≠ e.2 := ne_of_lt (lt_trans hlt he)
        refine Or.inl ⟨x, ⟨hx2, hx1⟩, ?_⟩
        simp [hlt]
      · have hx1 : x ≠ e.1 := fun h => hxe (Prod.ext h rfl)
        have hx2 : x ≠ e.2 := ne_of_lt hlt
        refine Or.inr ⟨x, ⟨hx2, hx1⟩, ?_⟩
        simp [hlt]
  calc
    (((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).filter
        (fun f => f.1 < f.2 ∧ (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2))).card
        ≤ (insert e (S1 ∪ S2)).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + 1 := Finset.card_insert_le _ _
    _ ≤ S1.card + S2.card + 1 := by
        have := Finset.card_union_le S1 S2; omega
    _ ≤ U.card + U.card + 1 := by
        have h1 : S1.card ≤ U.card := Finset.card_image_le
        have h2 : S2.card ≤ U.card := Finset.card_image_le
        omega
    _ = 2 * t - 3 := by omega

/-- Greedy matching lower bound (§6.2): any graph `H` on `t ≥ 2` vertices has a matching `M ⊆ H`
    with `|H| ≤ (2t - 3) * |M|` (so `|M| ≥ ⌈|H| / (2t - 3)⌉`). -/
theorem exists_greedy_matching {t : ℕ} (ht : 2 ≤ t)
    (H : Finset (Fin t × Fin t)) (hH : ∀ e ∈ H, e.1 < e.2) :
    ∃ M : Finset (Fin t × Fin t), M ⊆ H ∧ IsMatching M ∧ H.card ≤ (2 * t - 3) * M.card := by
  classical
  induction hcard : H.card using Nat.strong_induction_on generalizing H with
  | ind k ih =>
    by_cases hemp : H = ∅
    · subst hemp
      exact ⟨∅, Finset.empty_subset _, by intro _ h; exact (Finset.notMem_empty _ h).elim,
        by simp at hcard; simp [← hcard]⟩
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      let H' := H.filter (fun f => f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2)
      have hH'sub : H' ⊆ H := Finset.filter_subset _ _
      have he_not : e ∉ H' := by
        simp only [H', mem_filter]
        rintro ⟨_, h1, _⟩; exact h1 rfl
      have hH'lt : H'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hH'sub, fun h => he_not (h ▸ he)⟩)
      obtain ⟨M', hM'sub, hM'match, hM'card⟩ :=
        ih H'.card hH'lt H' (fun f hf => hH f (hH'sub hf)) rfl
      have he_not_M' : e ∉ M' := fun h => he_not (hM'sub h)
      refine ⟨insert e M', ?_, ?_, ?_⟩
      · exact Finset.insert_subset he (hM'sub.trans hH'sub)
      · intro e₁ h1 e₂ h2 hne
        simp only [mem_insert] at h1 h2
        rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
        · exact (hne rfl).elim
        · have hf := (Finset.mem_filter.mp (hM'sub h2')).2
          exact ⟨hf.1.symm, hf.2.2.1.symm, hf.2.1.symm, hf.2.2.2.symm⟩
        · exact (Finset.mem_filter.mp (hM'sub h1')).2
        · exact hM'match e₁ h1' e₂ h2' hne
      · have hrem_sub : H \ H' ⊆
            (((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).filter
              (fun f => f.1 < f.2 ∧ (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2))) := by
          intro f hf
          rw [Finset.mem_sdiff] at hf
          simp only [H', mem_filter, not_and, not_not] at hf
          simp only [mem_filter, mem_product, mem_univ, true_and]
          refine ⟨hH f hf.1, ?_⟩
          by_cases h1 : f.1 = e.1
          · exact Or.inl h1
          · by_cases h2 : f.1 = e.2
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : f.2 = e.1
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (hf.2 hf.1 h1 h2 h3)))
        have hrem_card : (H \ H').card ≤ 2 * t - 3 :=
          (Finset.card_le_card hrem_sub).trans (card_touching_ordered_edges_le ht (hH e he))
        have htot : H.card = H'.card + (H \ H').card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH'sub]
          have := Finset.card_le_card hH'sub
          omega
        rw [Finset.card_insert_of_notMem he_not_M']
        nlinarith

/-- Hall rounding inequality (§6.2): for `t ≥ 2` and `s ≥ ⌊n/2⌋ + 1`,
    `⌈s / (2t - 3)⌉ ≥ ⌈n / (4t)⌉`. -/
theorem hall_matching_rounding {n t s : ℕ} (ht : 2 ≤ t) (hs : n / 2 + 1 ≤ s) :
    (n + 4 * t - 1) / (4 * t) ≤ (s + 2 * t - 4) / (2 * t - 3) := by
  set μ := (n + 4 * t - 1) / (4 * t)
  by_cases hμ : μ = 0
  · simp [hμ]
  · have hμ1 : 1 ≤ μ := Nat.pos_of_ne_zero hμ
    have h2t3 : 0 < 2 * t - 3 := by omega
    have hmul_le : 4 * t * μ ≤ n + 4 * t - 1 := by
      have h := Nat.div_mul_le_self (n + 4 * t - 1) (4 * t)
      rw [Nat.mul_comm] at h
      exact h
    have hmul_eq : 4 * t * (μ - 1) + 4 * t = 4 * t * μ := by
      have h : 4 * t * (μ - 1) + 4 * t = 4 * t * (μ - 1 + 1) := by ring
      rwa [Nat.sub_add_cancel hμ1] at h
    have hn_ge : 4 * t * (μ - 1) + 1 ≤ n := by omega
    have hdiv2 : 2 * t * (μ - 1) ≤ n / 2 := by
      have h1 : 2 * (2 * t * (μ - 1)) ≤ n := by
        have h2 : 2 * (2 * t * (μ - 1)) = 4 * t * (μ - 1) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hs_ge : 2 * t * (μ - 1) + 1 ≤ s := by omega
    have htarget : (2 * t - 3) * μ ≤ s + 2 * t - 4 := by
      have h1 : (2 * t - 3) * μ + 3 * μ = 2 * t * μ := by
        have hsub : (2 * t - 3) * μ + 3 * μ = (2 * t - 3 + 3) * μ := by ring
        rwa [Nat.sub_add_cancel (by omega : 3 ≤ 2 * t)] at hsub
      have h2 : 2 * t * (μ - 1) + 2 * t = 2 * t * μ := by
        have hadd : 2 * t * (μ - 1) + 2 * t = 2 * t * (μ - 1 + 1) := by ring
        rwa [Nat.sub_add_cancel hμ1] at hadd
      omega
    exact (Nat.le_div_iff_mul_le h2t3).mpr (by simpa [Nat.mul_comm] using htarget)

end GreedyMatching

end TCLGnp
