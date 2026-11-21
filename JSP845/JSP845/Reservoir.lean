import JSP845.Basic

/-!
# Absorption from a monochromatic reservoir

These lemmas isolate the counting argument used in the upper bound of
Burr--Erdős--Spencer's Theorem 6. No global Ramsey theorem is assumed here.
-/

namespace JSP845

variable {V : Type*} [DecidableEq V]

/-- A `k-1`-clique extends to a `k`-clique when a new vertex sees all old
vertices in the desired colour. -/
theorem extend_monochromatic_clique (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (s : Finset V) (x : V) (k : ℕ) (b : Bool)
    (hnot : x ∉ s) (hcard : s.card + 1 = k)
    (hsmono : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → color u v = b)
    (hcross : ∀ y ∈ s, color x y = b) :
    IsMonochromaticClique color k (insert x s) := by
  refine ⟨by simpa [hnot] using hcard, ⟨b, ?_⟩⟩
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with (rfl | hu')
  · rcases Finset.mem_insert.mp hv with (rfl | hv')
    · exact (huv rfl).elim
    · exact hcross v hv'
  · rcases Finset.mem_insert.mp hv with (rfl | hv')
    · calc
        color u _ = color _ u := hsym _ _
        _ = b := hcross u hu'
    · exact hsmono u hu' v hv' huv

/-- The reservoir counting dichotomy. If `C` is large compared with the
number of red neighbours allowed for each vertex of `E`, either some `x∈E`
has `k-1` red neighbours in `C`, or a vertex of `C` is blue-adjacent to *all*
of `E`. -/
theorem reservoir_dichotomy (color : V → V → Bool) (C E : Finset V)
    (k : ℕ) (hk : 2 ≤ k) (hlarge : E.card * (k - 2) < C.card) :
    (∃ x ∈ E, ∃ T : Finset V, T ⊆ C ∧ T.card = k - 1 ∧
      ∀ y ∈ T, color x y = true) ∨
    (∃ y ∈ C, ∀ x ∈ E, color x y = false) := by
  classical
  let redNeighbors (x : V) := C.filter (fun y => color x y = true)
  by_cases hred : ∃ x ∈ E, ∃ T : Finset V, T ⊆ C ∧ T.card = k - 1 ∧
      ∀ y ∈ T, color x y = true
  · exact Or.inl hred
  right
  have hsmall (x : V) (hx : x ∈ E) : (redNeighbors x).card ≤ k - 2 := by
    by_contra hnot
    have hsize : k - 1 ≤ (redNeighbors x).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsize
    apply hred
    refine ⟨x, hx, T, hTsub.trans (Finset.filter_subset _ _), hTcard, ?_⟩
    intro y hy
    exact (Finset.mem_filter.mp (hTsub hy)).2
  by_contra hblue
  have hcovered : C ⊆ E.biUnion redNeighbors := by
    intro y hy
    by_contra hnot
    apply hblue
    refine ⟨y, hy, ?_⟩
    intro x hx
    have hneq : color x y ≠ true := by
      intro hxy
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
    cases hxy : color x y <;> simp_all
  have hsize : C.card ≤ ∑ x ∈ E, (redNeighbors x).card := by
    exact (Finset.card_le_card hcovered).trans Finset.card_biUnion_le
  have hsum : (∑ x ∈ E, (redNeighbors x).card) ≤ E.card * (k - 2) := by
    calc
      (∑ x ∈ E, (redNeighbors x).card) ≤ ∑ _x ∈ E, (k - 2) := by
        exact Finset.sum_le_sum (fun x hx => hsmall x hx)
      _ = E.card * (k - 2) := by simp
  omega

/-- If `C` is a red clique and `E` is a blue `(k-1)`-clique, and `C` is
large enough, one can form a monochromatic `k`-clique intersecting `E` and
using at most `k-1` vertices from the red reservoir. -/
theorem reservoir_absorbs (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (C E : Finset V) (k : ℕ)
    (hk : 2 ≤ k) (hdisj : Disjoint C E)
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true)
    (hEcard : E.card = k - 1)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → color u v = false)
    (hlarge : E.card * (k - 2) < C.card) :
    ∃ Q : Finset V, IsMonochromaticClique color k Q ∧
      Q ⊆ C ∪ E ∧ (Q ∩ E).Nonempty ∧ (Q ∩ C).card ≤ k - 1 := by
  rcases reservoir_dichotomy color C E k hk hlarge with
    ⟨x, hx, T, hTC, hTcard, hred⟩ | ⟨y, hy, hblue⟩
  · have hxnot : x ∉ T := by
      intro hxt
      exact (Finset.disjoint_left.mp hdisj) (hTC hxt) hx
    let Q := insert x T
    have hQ : IsMonochromaticClique color k Q := by
      apply extend_monochromatic_clique color hsym T x k true hxnot (by omega)
      · intro u hu v hv huv
        exact hC u (hTC hu) v (hTC hv) huv
      · exact hred
    refine ⟨Q, hQ, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with (rfl | hz)
      · exact Finset.mem_union_right C hx
      · exact Finset.mem_union_left E (hTC hz)
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx⟩⟩
    · have hxoutside : x ∉ C := by
        intro hxc
        exact (Finset.disjoint_left.mp hdisj) hxc hx
      have hcap : Q ∩ C ⊆ T := by
        intro z hz
        have hzQ := (Finset.mem_inter.mp hz).1
        have hzC := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_insert.mp hzQ with hzx | hzT
        · subst z
          exact (hxoutside hzC).elim
        · exact hzT
      have hle := Finset.card_le_card hcap
      omega
  · have hynot : y ∉ E := by
      intro hyE
      exact (Finset.disjoint_left.mp hdisj) hy hyE
    let Q := insert y E
    have hQ : IsMonochromaticClique color k Q := by
      apply extend_monochromatic_clique color hsym E y k false hynot (by omega)
      · exact hE
      · intro x hx
        exact (hsym y x).trans (hblue x hx)
    refine ⟨Q, hQ, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with (rfl | hz)
      · exact Finset.mem_union_left E hy
      · exact Finset.mem_union_right C hz
    · have hnon : E.Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨x, hx⟩ := hnon
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, hx⟩⟩
    · have hQcap : Q ∩ C = {y} := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzQ, hzC⟩ := Finset.mem_inter.mp hz
          rcases Finset.mem_insert.mp hzQ with hzy | hzE
          · simpa [hzy]
          · exact ((Finset.disjoint_left.mp hdisj) hzC hzE).elim
        · intro hz
          have hzy := Finset.mem_singleton.mp hz
          subst z
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hy⟩
      rw [hQcap]
      simp
      omega

end JSP845
