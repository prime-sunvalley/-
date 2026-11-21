import JSP845.Basic

/-!
# The extremal colouring: local obstruction lemma

This file develops the lower-bound construction in Burr--Erdős--Spencer's
Theorem 6. It does not assert the existence of the required Ramsey-critical
colouring; the obstruction is an explicit hypothesis.
-/

namespace JSP845

variable {V : Type*} [DecidableEq V]

/-- Inside `B`, keep `base`; outside `B`, make all edges red (`true`);
between the two parts, make every edge blue (`false`). -/
def obstructionColor (B : Finset V) (base : V → V → Bool) (u v : V) : Bool :=
  if u ∈ B then
    if v ∈ B then base u v else false
  else if v ∈ B then false else true

theorem obstructionColor_symmetric (B : Finset V) (base : V → V → Bool)
    (hbase : IsEdgeColoring base) :
    IsEdgeColoring (obstructionColor B base) := by
  intro u v
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  all_goals simp [obstructionColor, hu, hv, hbase u v]

/-- For a Ramsey-critical red/blue colouring on `B`, the red `k`-cliques
and the blue `(k-1)`-cliques are both forbidden. -/
def HasCriticalObstruction (base : V → V → Bool) (B : Finset V) (k : ℕ) : Prop :=
  (∀ c : Finset V, c ⊆ B → c.card = k →
    ¬ (∀ u ∈ c, ∀ v ∈ c, u ≠ v → base u v = true)) ∧
  (∀ c : Finset V, c ⊆ B → c.card = k - 1 →
    ¬ (∀ u ∈ c, ∀ v ∈ c, u ≠ v → base u v = false))

/-- **The obstruction lemma.** Under a colouring of `B` with no red
`k`-clique and no blue `(k-1)`-clique, no monochromatic `k`-clique in the
glued graph can use a vertex of `B`. -/
theorem obstruction_clique_avoids_B (B : Finset V) (base : V → V → Bool)
    (k : ℕ) (hk : 1 ≤ k)
    (hcrit : HasCriticalObstruction base B k)
    (c : Finset V)
    (hc : IsMonochromaticClique (obstructionColor B base) k c) :
    Disjoint c B := by
  by_contra hdisj
  have hinter : (c ∩ B).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    simpa [Finset.disjoint_iff_inter_eq_empty] using hdisj
  obtain ⟨x, hx⟩ := hinter
  have hxc : x ∈ c := (Finset.mem_inter.mp hx).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
  obtain ⟨hcard, b, hmono⟩ := hc
  cases b with
  | true =>
    have hsub : c ⊆ B := by
      intro y hy
      by_contra hyB
      have hne : x ≠ y := by
        intro hxy
        exact hyB (hxy ▸ hxB)
      have hred := hmono x hxc y hy hne
      simp [obstructionColor, hxB, hyB] at hred
    have hred : ∀ u ∈ c, ∀ v ∈ c, u ≠ v → base u v = true := by
      intro u hu v hv huv
      have huB := hsub hu
      have hvB := hsub hv
      simpa [obstructionColor, huB, hvB] using hmono u hu v hv huv
    exact (hcrit.1 c hsub hcard) hred
  | false =>
    have houtside : (c \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨huc, huB⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvc, hvB⟩ := Finset.mem_sdiff.mp hv
      by_contra hne
      have hblue := hmono u huc v hvc hne
      simp [obstructionColor, huB, hvB] at hblue
    have hintercard : k - 1 ≤ (c ∩ B).card := by
      have hpart := Finset.card_inter_add_card_sdiff c B
      omega
    obtain ⟨d, hdsub, hdcard⟩ := Finset.exists_subset_card_eq hintercard
    have hdB : d ⊆ B := hdsub.trans Finset.inter_subset_right
    have hdC : d ⊆ c := hdsub.trans Finset.inter_subset_left
    have hblue : ∀ u ∈ d, ∀ v ∈ d, u ≠ v → base u v = false := by
      intro u hu v hv huv
      have huB := hdB hu
      have hvB := hdB hv
      simpa [obstructionColor, huB, hvB] using hmono u (hdC hu) v (hdC hv) huv
    exact (hcrit.2 d hdB hdcard) hblue

/-- **Sharp lower-bound estimate, conditional on the critical colouring.**
In the glued colouring, every packing leaves all `B` vertices untouched;
the vertices outside `B` also leave the usual arithmetic remainder. Thus
at least `|B| + (|vertices \ B| mod k)` vertices remain uncovered. -/
theorem obstruction_lower_bound (vertices B : Finset V)
    (base : V → V → Bool) (k : ℕ) (hk : 1 ≤ k)
    (hBsub : B ⊆ vertices)
    (hcrit : HasCriticalObstruction base B k)
    (blocks : Finset (Finset V))
    (hp : IsPacking (obstructionColor B base) k blocks)
    (hsub : ∀ c ∈ blocks, c ⊆ vertices) :
    B.card + (vertices \ B).card % k ≤ leftover vertices blocks := by
  have hcovDis : Disjoint (covered blocks) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    have hcdis := obstruction_clique_avoids_B B base k hk hcrit c (hp.1 c hc)
    exact (Finset.disjoint_left.mp hcdis) hxc hxB
  have hsubA : ∀ c ∈ blocks, c ⊆ vertices \ B := by
    intro c hc x hx
    exact Finset.mem_sdiff.mpr ⟨hsub c hc hx,
      fun hxB => (Finset.disjoint_left.mp
        (obstruction_clique_avoids_B B base k hk hcrit c (hp.1 c hc))) hx hxB⟩
  have hA := packing_remainder_lower (obstructionColor B base) k
    (vertices \ B) blocks hp hsubA
  have hremdis : Disjoint ((vertices \ B) \ covered blocks) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxB
  have hpartition : vertices = (vertices \ B) ∪ B :=
    (Finset.sdiff_union_of_subset hBsub).symm
  have hcount : leftover vertices blocks =
      leftover (vertices \ B) blocks + B.card := by
    simp only [leftover]
    conv_lhs => rw [hpartition, Finset.union_sdiff_distrib]
    rw [Finset.sdiff_eq_self_of_disjoint hcovDis.symm,
      Finset.card_union_of_disjoint hremdis]
  omega

/-- The lower bound in the exact arithmetic form used in Theorem 6, taking
`R = r(k, k-1)` once a critical colouring of `R-1` vertices is available. -/
theorem prize_formula_lower_bound (vertices B : Finset V)
    (base : V → V → Bool) (k R : ℕ) (hk : 1 ≤ k)
    (hBsub : B ⊆ vertices) (hBcard : B.card = R - 1)
    (hcrit : HasCriticalObstruction base B k)
    (blocks : Finset (Finset V))
    (hp : IsPacking (obstructionColor B base) k blocks)
    (hsub : ∀ c ∈ blocks, c ⊆ vertices) :
    R - 1 + (vertices.card - (R - 1)) % k ≤ leftover vertices blocks := by
  have hAcard : (vertices \ B).card = vertices.card - (R - 1) := by
    simpa [hBcard] using Finset.card_sdiff_of_subset hBsub
  simpa [hBcard, hAcard] using
    obstruction_lower_bound vertices B base k hk hBsub hcrit blocks hp hsub

end JSP845
