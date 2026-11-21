import JSP845.ExactRamsey

/-!
# Iterating the reservoir absorption argument

This module formalizes the key missing upper-bound reduction: when a large
red clique `C` is available, one can repeatedly absorb vertices from the
remaining set `D` until `|D| < r(k,k-1)`.
-/

namespace JSP845

variable {V : Type} [DecidableEq V]

/-- The minimum reservoir size that can accommodate `m` absorption steps. -/
def reservoirBudget (k m : ℕ) : ℕ :=
  (k - 1) * (k - 2) + 1 + (k - 1) * m

/-- One possible reduction step: when `D` still exceeds the mixed Ramsey
threshold, there is a monochromatic `k`-clique that meets `D` and consumes at
most `k-1` vertices of the red reservoir `C`. -/
theorem reservoir_step (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (k : ℕ) (hk : 2 ≤ k)
    (C D : Finset V) (hdisj : Disjoint C D)
    (hred : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true)
    (hDlarge : ramseyNumber k (k - 1) ≤ D.card)
    (hbudget : reservoirBudget k D.card ≤ C.card) :
    ∃ Q : Finset V, IsMonochromaticClique color k Q ∧
      Q ⊆ C ∪ D ∧ (Q ∩ D).Nonempty ∧ (Q ∩ C).card ≤ k - 1 := by
  have hr := (ramseyNumber_spec k (k - 1)) V color hsym D hDlarge
  rcases hr with ⟨E, hED, hEcard, hEred⟩ | ⟨E, hED, hEcard, hEblue⟩
  · have hENonempty : E.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨E, ⟨hEcard, true, hEred⟩, ?_, ?_, ?_⟩
    · exact hED.trans Finset.subset_union_right
    · obtain ⟨x, hx⟩ := hENonempty
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, hED hx⟩⟩
    · have hed : Disjoint E C := (hdisj.mono_right hED).symm
      simp [Finset.disjoint_iff_inter_eq_empty.mp hed]
  · have hCD : Disjoint C E := hdisj.mono_right hED
    have hlarge : E.card * (k - 2) < C.card := by
      rw [hEcard]
      dsimp [reservoirBudget] at hbudget
      omega
    obtain ⟨Q, hQ, hQsub, hQmeet, hQuse⟩ :=
      reservoir_absorbs color hsym C E k hk hCD hred hEcard hEblue hlarge
    refine ⟨Q, hQ, ?_, ?_, hQuse⟩
    · intro z hz
      rcases Finset.mem_union.mp (hQsub hz) with hzC | hzE
      · exact Finset.mem_union_left D hzC
      · exact Finset.mem_union_right C (hED hzE)
    · obtain ⟨x, hx⟩ := hQmeet
      exact ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1, hED (Finset.mem_inter.mp hx).2⟩⟩

/-- **The iterated absorption theorem.** A red reservoir of size at least
`reservoirBudget k |D|` can absorb vertices from `D` until fewer than the
sharp mixed Ramsey number `r(k,k-1)` remain outside the reservoir. All
absorbed vertices belong to disjoint monochromatic `k`-cliques. -/
theorem absorb_until_small (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (k : ℕ) (hk : 2 ≤ k)
    (D : Finset V) :
    ∀ C : Finset V, Disjoint C D →
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true) →
      reservoirBudget k D.card ≤ C.card →
      ∃ blocks : Finset (Finset V),
        IsPacking color k blocks ∧
        (∀ q ∈ blocks, q ⊆ C ∪ D) ∧
        (D \ covered blocks).card < ramseyNumber k (k - 1) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro C hCD hCred hbudget
    by_cases hsmall : D.card < ramseyNumber k (k - 1)
    · refine ⟨∅, empty_packing color k, ?_, ?_⟩
      · simp
      · simpa [covered] using hsmall
    · have hDlarge : ramseyNumber k (k - 1) ≤ D.card := by omega
      obtain ⟨Q, hQmono, hQsub, hQmeet, hCuse⟩ :=
        reservoir_step color hsym k hk C D hCD hCred hDlarge hbudget
      have hQnonempty : Q.Nonempty := by
        obtain ⟨x, hx⟩ := hQmeet
        exact ⟨x, (Finset.mem_inter.mp hx).1⟩
      have hDcapNonempty : (D ∩ Q).Nonempty := by
        simpa [Finset.inter_comm] using hQmeet
      have hDcount := Finset.card_sdiff_add_card_inter D Q
      have hCcount := Finset.card_sdiff_add_card_inter C Q
      have hDlt : (D \ Q).card < D.card := by
        have hpos := Finset.card_pos.mpr hDcapNonempty
        omega
      have hDss : D \ Q ⊂ D :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => by rw [heq] at hDlt; omega⟩
      have hCuse' : (C ∩ Q).card ≤ k - 1 := by
        simpa [Finset.inter_comm] using hCuse
      have hbudget' : reservoirBudget k (D \ Q).card ≤ (C \ Q).card := by
        have hDplus : (D \ Q).card + 1 ≤ D.card := by omega
        have hmul := Nat.mul_le_mul_left (k - 1) hDplus
        simp only [Nat.mul_add, mul_one] at hmul
        dsimp [reservoirBudget] at hbudget ⊢
        omega
      have hCD' : Disjoint (C \ Q) (D \ Q) :=
        hCD.mono Finset.sdiff_subset Finset.sdiff_subset
      have hCred' : ∀ u ∈ C \ Q, ∀ v ∈ C \ Q,
          u ≠ v → color u v = true := by
        intro u hu v hv hne
        exact hCred u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hne
      obtain ⟨blocks, hpack, hBlockSub, hrem⟩ :=
        ih (D \ Q) hDss (C \ Q) hCD' hCred' hbudget'
      have hQdisj : Disjoint Q ((C \ Q) ∪ (D \ Q)) := by
        apply Finset.disjoint_left.mpr
        intro x hxQ hx
        rcases Finset.mem_union.mp hx with hxC | hxD
        · exact (Finset.mem_sdiff.mp hxC).2 hxQ
        · exact (Finset.mem_sdiff.mp hxD).2 hxQ
      have hQnot : Q ∉ blocks := by
        intro hmem
        obtain ⟨x, hx⟩ := hQnonempty
        exact (Finset.disjoint_left.mp hQdisj) hx (hBlockSub Q hmem hx)
      have hQdisjBlock (b : Finset V) (hb : b ∈ blocks) : Disjoint Q b := by
        exact hQdisj.mono_right (hBlockSub b hb)
      have hnewPack : IsPacking color k (insert Q blocks) := by
        constructor
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hQmono
          · exact hpack.1 b hb
        · intro a ha b hb hne
          change a ∈ insert Q blocks at ha
          change b ∈ insert Q blocks at hb
          rcases Finset.mem_insert.mp ha with haQ | ha'
          · subst a
            rcases Finset.mem_insert.mp hb with hbQ | hb'
            · subst b
              exact (hne rfl).elim
            · exact hQdisjBlock b hb'
          · rcases Finset.mem_insert.mp hb with hbQ | hb'
            · subst b
              exact (hQdisjBlock a ha').symm
            · exact hpack.2 ha' hb' hne
      refine ⟨insert Q blocks, hnewPack, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hQsub
        · intro x hx
          rcases Finset.mem_union.mp (hBlockSub b hb hx) with hxC | hxD
          · exact Finset.mem_union_left D (Finset.mem_sdiff.mp hxC).1
          · exact Finset.mem_union_right C (Finset.mem_sdiff.mp hxD).1
      · simp only [covered, Finset.biUnion_insert]
        rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left']
        exact hrem

end JSP845
