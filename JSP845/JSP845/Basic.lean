import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# JSP-000845 / Erdős Problem 1015: basic combinatorial formalization

The target is the eventual formula of Burr--Erdős--Spencer for the maximum
number of vertices left by a disjoint monochromatic clique packing.

This foundational module supports the complete formal proof assembled in
`JSP845/FinalTheorem.lean`.
-/

namespace JSP845

variable {V : Type*} [DecidableEq V]

/-- An edge two-colouring of the complete graph, represented by a symmetric
Boolean function. Values on loops are immaterial. -/
def IsEdgeColoring (color : V → V → Bool) : Prop :=
  ∀ u v, color u v = color v u

/-- A monochromatic `k`-clique in a two-coloured complete graph. -/
def IsMonochromaticClique (color : V → V → Bool) (k : ℕ)
    (s : Finset V) : Prop :=
  s.card = k ∧ ∃ b : Bool, ∀ u ∈ s, ∀ v ∈ s, u ≠ v → color u v = b

/-- A family of pairwise vertex-disjoint monochromatic `k`-cliques. -/
def IsPacking (color : V → V → Bool) (k : ℕ)
    (blocks : Finset (Finset V)) : Prop :=
  (∀ c ∈ blocks, IsMonochromaticClique color k c) ∧
    (blocks : Set (Finset V)).Pairwise (fun a b => Disjoint a b)

/-- Vertices covered by a packing. -/
def covered (blocks : Finset (Finset V)) : Finset V :=
  blocks.biUnion id

/-- The number left uncovered when a packing is restricted to `vertices`. -/
def leftover (vertices : Finset V) (blocks : Finset (Finset V)) : ℕ :=
  (vertices \ covered blocks).card

/-- The least integer `≥ t` congruent to `n` modulo `k` is monotone in `t`.
This arithmetic observation is used when optimizing the final remainder. -/
theorem remainder_monotone (n k t s : ℕ)
    (ht : t ≤ s) (hs : s ≤ n) :
    t + (n - t) % k ≤ s + (n - s) % k := by
  have hsub : n - s ≤ n - t := Nat.sub_le_sub_left ht n
  have hdiv : (n - s) / k ≤ (n - t) / k := Nat.div_le_div_right hsub
  have hmul := Nat.mul_le_mul_left k hdiv
  have hmodt := Nat.mod_add_div (n - t) k
  have hmods := Nat.mod_add_div (n - s) k
  omega

/-- Any monochromatic clique has the prescribed number of vertices. -/
theorem clique_card {color : V → V → Bool} {k : ℕ} {s : Finset V}
    (h : IsMonochromaticClique color k s) : s.card = k := h.1

/-- The empty family is a valid packing, for every colouring and clique size. -/
theorem empty_packing (color : V → V → Bool) (k : ℕ) :
    IsPacking color k (∅ : Finset (Finset V)) := by
  simp [IsPacking]

/-- The finite packing step of the Ramsey argument. If every set of at least
`R` vertices contains a monochromatic `k`-clique, greedily pack disjoint
cliques until fewer than `R` vertices remain. No symmetry assumption is needed
for this abstract combinatorial implication. -/
theorem greedy_packing (color : V → V → Bool) (k R : ℕ)
    (hk : 0 < k)
    (hRamsey : ∀ s : Finset V, R ≤ s.card →
      ∃ c : Finset V, c ⊆ s ∧ IsMonochromaticClique color k c)
    (vertices : Finset V) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧
      (∀ c ∈ blocks, c ⊆ vertices) ∧
      leftover vertices blocks < R := by
  induction vertices using Finset.strongInductionOn with
  | _ vertices ih =>
    by_cases hsmall : vertices.card < R
    · refine ⟨∅, empty_packing color k, ?_, ?_⟩
      · simp
      · simpa [leftover, covered] using hsmall
    · obtain ⟨c, hcsub, hcmono⟩ := hRamsey vertices (by omega)
      have hcnonempty : c.Nonempty := Finset.card_pos.mp (by
        rw [clique_card hcmono]
        exact hk)
      obtain ⟨blocks, hpacking, hsub, hrem⟩ :=
        ih (vertices \ c) (Finset.sdiff_ssubset hcsub hcnonempty)
      have hnotmem : c ∉ blocks := by
        intro hc
        obtain ⟨x, hx⟩ := hcnonempty
        have hxsub := hsub c hc hx
        simp only [Finset.mem_sdiff] at hxsub
        exact hxsub.2 hx
      have hdisj (b : Finset V) (hb : b ∈ blocks) : Disjoint c b := by
        apply Finset.disjoint_left.mpr
        intro x hxc hxb
        have hxbsub := hsub b hb hxb
        exact (Finset.mem_sdiff.mp hxbsub).2 hxc
      have hnewpacking : IsPacking color k (insert c blocks) := by
        constructor
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hcmono
          · exact hpacking.1 b hb
        · intro a ha b hb hab
          change a ∈ insert c blocks at ha
          change b ∈ insert c blocks at hb
          rcases Finset.mem_insert.mp ha with hac | ha'
          · subst a
            rcases Finset.mem_insert.mp hb with hbc | hb'
            · subst b
              exact (hab rfl).elim
            · exact hdisj b hb'
          · rcases Finset.mem_insert.mp hb with hbc | hb'
            · subst b
              exact (hdisj a ha').symm
            · exact hpacking.2 ha' hb' hab
      refine ⟨insert c blocks, hnewpacking, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hcsub
        · exact (hsub b hb).trans Finset.sdiff_subset
      · simp only [leftover, covered, Finset.biUnion_insert]
        rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left']
        exact hrem

/-- Every packing of `k`-cliques leaves a number of vertices congruent to the
total vertex count modulo `k`. This will turn the small greedy leftover into
the exact remainder. -/
theorem packing_leftover_mod (color : V → V → Bool) (k : ℕ)
    (vertices : Finset V) (blocks : Finset (Finset V))
    (hp : IsPacking color k blocks)
    (hsub : ∀ c ∈ blocks, c ⊆ vertices) :
    leftover vertices blocks % k = vertices.card % k := by
  have hcover : covered blocks ⊆ vertices := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    exact hsub c hc hxc
  have hcard : (covered blocks).card = blocks.card * k := by
    unfold covered
    have hpw : (blocks : Set (Finset V)).PairwiseDisjoint id := hp.2
    rw [Finset.card_biUnion hpw]
    calc
      (∑ c ∈ blocks, c.card) = ∑ _c ∈ blocks, k := by
        apply Finset.sum_congr rfl
        intro c hc
        exact clique_card (hp.1 c hc)
      _ = blocks.card * k := by simp
  have hcount : leftover vertices blocks + blocks.card * k = vertices.card := by
    simpa only [leftover, hcard] using Finset.card_sdiff_add_card_eq_card hcover
  calc
    leftover vertices blocks % k = (leftover vertices blocks + blocks.card * k) % k := by
      simp [Nat.add_mod]
    _ = vertices.card % k := congrArg (· % k) hcount

/-- A congruence-only lower bound: every disjoint `k`-clique packing leaves
at least `n % k` vertices uncovered. -/
theorem packing_remainder_lower (color : V → V → Bool) (k : ℕ)
    (vertices : Finset V) (blocks : Finset (Finset V))
    (hp : IsPacking color k blocks)
    (hsub : ∀ c ∈ blocks, c ⊆ vertices) :
    vertices.card % k ≤ leftover vertices blocks := by
  rw [← packing_leftover_mod color k vertices blocks hp hsub]
  exact Nat.mod_le _ _

/-- If the Ramsey threshold happens to equal `k`, the greedy algorithm is
already optimal and leaves exactly `n % k` vertices. -/
theorem perfect_packing_of_threshold (color : V → V → Bool) (k : ℕ)
    (hk : 0 < k)
    (hThreshold : ∀ s : Finset V, k ≤ s.card →
      ∃ c : Finset V, c ⊆ s ∧ IsMonochromaticClique color k c)
    (vertices : Finset V) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧
      (∀ c ∈ blocks, c ⊆ vertices) ∧
      leftover vertices blocks = vertices.card % k := by
  obtain ⟨blocks, hp, hsub, hsmall⟩ :=
    greedy_packing color k k hk hThreshold vertices
  refine ⟨blocks, hp, hsub, ?_⟩
  have hmod := packing_leftover_mod color k vertices blocks hp hsub
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  exact hmod

/-- In a symmetric two-colouring, every pair of distinct vertices is a
monochromatic 2-clique. -/
theorem pair_is_mono (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (c : Finset V) (hc : c.card = 2) :
    IsMonochromaticClique color 2 c := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  refine ⟨by simp [hab], ⟨color a b, ?_⟩⟩
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact hsym _ _
  · exact (huv rfl).elim

/-- The exact `k = 2` case: regardless of the red/blue edge-colouring, there
is a disjoint packing of monochromatic edges leaving precisely `n % 2`
uncovered vertices. The general-prize problem requires every fixed `k`. -/
theorem perfect_edge_packing (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (vertices : Finset V) :
    ∃ blocks : Finset (Finset V),
      IsPacking color 2 blocks ∧
      (∀ c ∈ blocks, c ⊆ vertices) ∧
      leftover vertices blocks = vertices.card % 2 := by
  have hR : ∀ s : Finset V, 2 ≤ s.card →
      ∃ c : Finset V, c ⊆ s ∧ IsMonochromaticClique color 2 c := by
    intro s hs
    obtain ⟨c, hcsub, hccard⟩ := Finset.exists_subset_card_eq hs
    exact ⟨c, hcsub, pair_is_mono color hsym c hccard⟩
  obtain ⟨blocks, hp, hsub, hsmall⟩ :=
    greedy_packing color 2 2 (by omega) hR vertices
  refine ⟨blocks, hp, hsub, ?_⟩
  have hmod := packing_leftover_mod color 2 vertices blocks hp hsub
  omega

/-- The `k = 2` packing is optimal among *all* disjoint monochromatic
2-clique packings: no other packing can leave fewer vertices. -/
theorem optimal_edge_packing (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (vertices : Finset V) :
    ∃ blocks : Finset (Finset V),
      IsPacking color 2 blocks ∧
      (∀ c ∈ blocks, c ⊆ vertices) ∧
      (∀ other : Finset (Finset V),
        IsPacking color 2 other →
        (∀ c ∈ other, c ⊆ vertices) →
        leftover vertices blocks ≤ leftover vertices other) := by
  obtain ⟨blocks, hp, hsub, hleft⟩ :=
    perfect_edge_packing color hsym vertices
  refine ⟨blocks, hp, hsub, ?_⟩
  intro other hop hosub
  rw [hleft]
  exact packing_remainder_lower color 2 vertices other hop hosub

end JSP845
