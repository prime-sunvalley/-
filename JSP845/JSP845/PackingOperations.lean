import JSP845.IteratedAbsorption

/-!
# Structural lemmas for assembling clique packings
-/

namespace JSP845

variable {V : Type} [DecidableEq V]

/-- Interchanging red and blue. -/
def flipColor (color : V → V → Bool) (x y : V) : Bool :=
  !color x y

theorem flipColor_symmetric (color : V → V → Bool)
    (hsym : IsEdgeColoring color) :
    IsEdgeColoring (flipColor color) := by
  intro x y
  simp [flipColor, hsym x y]

theorem flipColor_clique_iff (color : V → V → Bool) (k : ℕ)
    (s : Finset V) :
    IsMonochromaticClique (flipColor color) k s ↔
      IsMonochromaticClique color k s := by
  constructor
  · rintro ⟨hcard, b, hm⟩
    refine ⟨hcard, !b, ?_⟩
    intro u hu v hv hne
    simpa [flipColor] using congrArg Bool.not (hm u hu v hv hne)
  · rintro ⟨hcard, b, hm⟩
    refine ⟨hcard, !b, ?_⟩
    intro u hu v hv hne
    simp [flipColor, hm u hu v hv hne]

theorem flipColor_packing_iff (color : V → V → Bool) (k : ℕ)
    (blocks : Finset (Finset V)) :
    IsPacking (flipColor color) k blocks ↔ IsPacking color k blocks := by
  constructor
  · intro h
    exact ⟨fun c hc => (flipColor_clique_iff color k c).mp (h.1 c hc), h.2⟩
  · intro h
    exact ⟨fun c hc => (flipColor_clique_iff color k c).mpr (h.1 c hc), h.2⟩

/-- Covering commutes with union of block families. -/
theorem covered_union (A B : Finset (Finset V)) :
    covered (A ∪ B) = covered A ∪ covered B := by
  simp [covered, Finset.union_biUnion]

/-- Two packings with disjoint covered vertex sets can be combined. -/
theorem packing_union (color : V → V → Bool) (k : ℕ)
    (A B : Finset (Finset V))
    (hA : IsPacking color k A) (hB : IsPacking color k B)
    (hdisj : Disjoint (covered A) (covered B)) :
    IsPacking color k (A ∪ B) := by
  constructor
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hA.1 c hc
    · exact hB.1 c hc
  · intro a ha b hb hab
    change a ∈ A ∪ B at ha
    change b ∈ A ∪ B at hb
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb
    · exact hA.2 ha hb hab
    · apply Finset.disjoint_left.mpr
      intro x hxa hxb
      exact (Finset.disjoint_left.mp hdisj)
        (Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩)
        (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
    · apply Finset.disjoint_left.mpr
      intro x hxa hxb
      exact (Finset.disjoint_left.mp hdisj.symm)
        (Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩)
        (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
    · exact hB.2 ha hb hab

end JSP845
