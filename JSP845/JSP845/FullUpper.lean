import JSP845.PackingOperations
import JSP845.Arithmetic

/-!
# Assembling the sharp upper bound

The combinatorial core of Theorem 6: after absorbing the small remainder,
tile the remaining red reservoir and use modular arithmetic to obtain the
exact sharp upper-bound expression.
-/

namespace JSP845

variable {V : Type} [DecidableEq V]

/-- A completely red vertex set has a monochromatic `k`-clique packing
leaving exactly the ordinary division remainder. -/
theorem red_reservoir_pack (color : V → V → Bool) (k : ℕ) (hk : 0 < k)
    (C : Finset V)
    (hred : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧
      (∀ q ∈ blocks, q ⊆ C) ∧
      leftover C blocks = C.card % k := by
  have hAll : ∀ s : Finset V, k ≤ s.card →
      ∃ c : Finset V, c ⊆ s ∧
        IsMonochromaticClique (fun _ _ : V => true) k c := by
    intro s hs
    obtain ⟨c, hcsub, hccard⟩ := Finset.exists_subset_card_eq hs
    refine ⟨c, hcsub, hccard, true, ?_⟩
    simp
  obtain ⟨blocks, hp, hsub, hleft⟩ :=
    perfect_packing_of_threshold (fun _ _ : V => true) k hk hAll C
  refine ⟨blocks, ?_, hsub, hleft⟩
  constructor
  · intro c hc
    have hcsub : c ⊆ C := hsub c hc
    have hccard := (hp.1 c hc).1
    refine ⟨hccard, true, ?_⟩
    intro u hu v hv huv
    exact hred u (hcsub hu) v (hcsub hv) huv
  · exact hp.2

/-- After the iterated absorption, the residual red reservoir can also be
packed. The resulting number of uncovered vertices is bounded by the exact
expression involving the **sharp** mixed Ramsey number. -/
theorem finish_reservoir (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (k : ℕ) (hk : 2 ≤ k)
    (C D : Finset V) (hCD : Disjoint C D)
    (hCred : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true)
    (hbudget : reservoirBudget k D.card ≤ C.card)
    (hN : ramseyNumber k (k - 1) - 1 ≤ (C ∪ D).card) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧
      (∀ q ∈ blocks, q ⊆ C ∪ D) ∧
      leftover (C ∪ D) blocks ≤
        ramseyNumber k (k - 1) - 1 +
          ((C ∪ D).card - (ramseyNumber k (k - 1) - 1)) % k := by
  obtain ⟨P2, hp2, hsub2, hrem2⟩ :=
    absorb_until_small color hsym k hk D C hCD hCred hbudget
  let C1 := C \ covered P2
  let D1 := D \ covered P2
  have hC1red : ∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → color u v = true := by
    intro u hu v hv huv
    exact hCred u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  obtain ⟨P3, hp3, hsub3, hrem3⟩ :=
    red_reservoir_pack color k (by omega) C1 hC1red
  have hcovered3 : covered P3 ⊆ C1 := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    exact hsub3 q hq hxq
  have hdisj23 : Disjoint (covered P2) (covered P3) := by
    apply Finset.disjoint_left.mpr
    intro x hx2 hx3
    exact (Finset.mem_sdiff.mp (hcovered3 hx3)).2 hx2
  have hpack23 : IsPacking color k (P2 ∪ P3) :=
    packing_union color k P2 P3 hp2 hp3 hdisj23
  have hsub23 : ∀ q ∈ P2 ∪ P3, q ⊆ C ∪ D := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hsub2 q hq
    · exact (hsub3 q hq).trans
        (Finset.sdiff_subset.trans Finset.subset_union_left)
  let C2 := C1 \ covered P3
  have hdisjD1C2 : Disjoint D1 C2 :=
    hCD.symm.mono Finset.sdiff_subset
      (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hcovered3C : covered P3 ⊆ C :=
    hcovered3.trans Finset.sdiff_subset
  have hremEq : (C ∪ D) \ covered (P2 ∪ P3) = D1 ∪ C2 := by
    ext x
    have hxcD : ¬ (x ∈ C ∧ x ∈ D) := by
      intro h
      exact (Finset.disjoint_left.mp hCD) h.1 h.2
    have hxP3C : x ∈ covered P3 → x ∈ C := fun hx => hcovered3C hx
    simp only [covered_union, C1, D1, C2, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  have hcount : leftover (C ∪ D) (P2 ∪ P3) = D1.card + C2.card := by
    simp only [leftover, hremEq]
    exact Finset.card_union_of_disjoint hdisjD1C2
  have hCsmall : C2.card < k := by
    have hC : C2.card = C1.card % k := by simpa [C2, leftover] using hrem3
    rw [hC]
    exact Nat.mod_lt _ (by omega)
  have hDsmall : D1.card < ramseyNumber k (k - 1) := hrem2
  have hsmallSum : D1.card + C2.card ≤ (C ∪ D).card := by
    rw [← hcount]
    exact Finset.card_le_card Finset.sdiff_subset
  have hmod := packing_leftover_mod color k (C ∪ D) (P2 ∪ P3)
    hpack23 hsub23
  rw [hcount] at hmod
  have hres : C2.card = ((C ∪ D).card - D1.card) % k :=
    residual_mod_identity (C ∪ D).card k D1.card C2.card (by omega)
      hsmallSum hCsmall hmod
  have hDle : D1.card ≤ ramseyNumber k (k - 1) - 1 := by omega
  refine ⟨P2 ∪ P3, hpack23, hsub23, ?_⟩
  calc
    leftover (C ∪ D) (P2 ∪ P3) = D1.card + C2.card := hcount
    _ = D1.card + ((C ∪ D).card - D1.card) % k := by rw [hres]
    _ ≤ ramseyNumber k (k - 1) - 1 +
        ((C ∪ D).card - (ramseyNumber k (k - 1) - 1)) % k :=
      remainder_monotone (C ∪ D).card k D1.card
        (ramseyNumber k (k - 1) - 1) hDle hN

/-- A convenient initial red reservoir size, deliberately chosen larger than
the 1975 paper's optimized threshold to simplify the formal induction. -/
noncomputable def initialReservoirSize (k : ℕ) : ℕ :=
  reservoirBudget k (ramseyNumber k k) + ramseyNumber k (k - 1)

/-- Given a sufficiently large **red** clique inside `S`, perform the first
greedy packing outside it, reduce the residual by absorption, tile the red
reservoir, and obtain the exact sharp upper-bound formula for `S`. -/
theorem global_upper_with_red_clique (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (k : ℕ) (hk : 2 ≤ k)
    (S C : Finset V) (hCS : C ⊆ S)
    (hCcard : C.card = initialReservoirSize k)
    (hCred : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → color u v = true)
    (hN : ramseyNumber k (k - 1) - 1 ≤ S.card) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧ (∀ q ∈ blocks, q ⊆ S) ∧
      leftover S blocks ≤ ramseyNumber k (k - 1) - 1 +
        (S.card - (ramseyNumber k (k - 1) - 1)) % k := by
  let A := S \ C
  have hDiag : ∀ s : Finset V, ramseyNumber k k ≤ s.card →
      ∃ c : Finset V, c ⊆ s ∧ IsMonochromaticClique color k c := by
    intro s hs
    rcases (ramseyNumber_spec k k) V color hsym s hs with
      ⟨c, hsub, hcard, hred⟩ | ⟨c, hsub, hcard, hblue⟩
    · exact ⟨c, hsub, hcard, true, hred⟩
    · exact ⟨c, hsub, hcard, false, hblue⟩
  obtain ⟨P1, hp1, hsub1, hrem1⟩ :=
    greedy_packing color k (ramseyNumber k k) (by omega) hDiag A
  let D := A \ covered P1
  have hDsmall : D.card < ramseyNumber k k := hrem1
  have hDA : D ⊆ A := Finset.sdiff_subset
  have hCover1 : covered P1 ⊆ A := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    exact hsub1 q hq hxq
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    exact (Finset.mem_sdiff.mp (hDA hxD)).2 hxC
  have hbudget : reservoirBudget k D.card ≤ C.card := by
    have hDle : D.card ≤ ramseyNumber k k := by omega
    have hmult := Nat.mul_le_mul_left (k - 1) hDle
    rw [hCcard]
    dsimp [initialReservoirSize, reservoirBudget]
    omega
  have hN' : ramseyNumber k (k - 1) - 1 ≤ (C ∪ D).card := by
    have hCge : ramseyNumber k (k - 1) ≤ C.card := by
      rw [hCcard]
      unfold initialReservoirSize
      omega
    have hCsubset : C.card ≤ (C ∪ D).card :=
      Finset.card_le_card Finset.subset_union_left
    omega
  obtain ⟨P2, hp2, hsub2, hupper⟩ :=
    finish_reservoir color hsym k hk C D hCD hCred hbudget hN'
  have hDsubS : D ⊆ S :=
    hDA.trans Finset.sdiff_subset
  have hsub2S : ∀ q ∈ P2, q ⊆ S := by
    intro q hq x hx
    rcases Finset.mem_union.mp (hsub2 q hq hx) with hxC | hxD
    · exact hCS hxC
    · exact hDsubS hxD
  have hsub1S : ∀ q ∈ P1, q ⊆ S := by
    intro q hq
    exact (hsub1 q hq).trans Finset.sdiff_subset
  have hdisj12 : Disjoint (covered P1) (covered P2) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    rcases Finset.mem_union.mp (show x ∈ C ∪ D from by
      obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx2
      exact hsub2 q hq hxq) with hxC | hxD
    · exact (Finset.mem_sdiff.mp (hCover1 hx1)).2 hxC
    · exact (Finset.mem_sdiff.mp hxD).2 hx1
  have hpack12 : IsPacking color k (P1 ∪ P2) :=
    packing_union color k P1 P2 hp1 hp2 hdisj12
  have hsub12 : ∀ q ∈ P1 ∪ P2, q ⊆ S := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hsub1S q hq
    · exact hsub2S q hq
  have hSrem : S \ covered P1 = C ∪ D := by
    ext x
    have hxCsub : x ∈ C → x ∈ S := fun hx => hCS hx
    have hxCoverNotC : x ∈ covered P1 → x ∉ C :=
      fun hx => (Finset.mem_sdiff.mp (hCover1 hx)).2
    simp only [A, D, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hSrem2 : S \ covered (P1 ∪ P2) = (C ∪ D) \ covered P2 := by
    rw [covered_union, Finset.sdiff_union_distrib,
      ← Finset.sdiff_sdiff_left', hSrem]
  have hmod : (C ∪ D).card % k = S.card % k := by
    simpa only [leftover, hSrem] using
      (packing_leftover_mod color k S P1 hp1 hsub1S)
  have hshift := remainder_sub_common (C ∪ D).card S.card k
    (ramseyNumber k (k - 1) - 1) hN' hN hmod
  refine ⟨P1 ∪ P2, hpack12, hsub12, ?_⟩
  calc
    leftover S (P1 ∪ P2) = leftover (C ∪ D) P2 := by
      simp [leftover, hSrem2]
    _ ≤ ramseyNumber k (k - 1) - 1 +
         ((C ∪ D).card - (ramseyNumber k (k - 1) - 1)) % k := hupper
    _ = ramseyNumber k (k - 1) - 1 +
         (S.card - (ramseyNumber k (k - 1) - 1)) % k := by rw [hshift]

/-- An explicit finite threshold after which the exact sharp decomposition
formula is guaranteed. The bound is intentionally enormous but rigorous. -/
noncomputable def prizeThreshold (k : ℕ) : ℕ :=
  ramseyNumber (initialReservoirSize k) (initialReservoirSize k) +
    ramseyNumber k (k - 1)

/-- **Unconditional eventual sharp upper bound.** For any symmetric red/blue
edge-colouring of a sufficiently large finite complete graph, one can pack
pairwise disjoint monochromatic `k`-cliques leaving no more than the
Burr--Erdős--Spencer expression. -/
theorem eventual_upper_bound (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hsize : prizeThreshold k ≤ S.card) :
    ∃ blocks : Finset (Finset V),
      IsPacking color k blocks ∧ (∀ q ∈ blocks, q ⊆ S) ∧
      leftover S blocks ≤ ramseyNumber k (k - 1) - 1 +
        (S.card - (ramseyNumber k (k - 1) - 1)) % k := by
  have hEnough : ramseyNumber (initialReservoirSize k)
      (initialReservoirSize k) ≤ S.card := by
    dsimp [prizeThreshold] at hsize
    omega
  have hN : ramseyNumber k (k - 1) - 1 ≤ S.card := by
    dsimp [prizeThreshold] at hsize
    omega
  rcases (ramseyNumber_spec (initialReservoirSize k)
      (initialReservoirSize k)) V color hsym S hEnough with
    ⟨C, hCS, hCcard, hCred⟩ | ⟨C, hCS, hCcard, hCblue⟩
  · exact global_upper_with_red_clique color hsym k hk S C
      hCS hCcard hCred hN
  · have hFlipSym := flipColor_symmetric color hsym
    have hFlipRed : ∀ u ∈ C, ∀ v ∈ C,
        u ≠ v → flipColor color u v = true := by
      intro u hu v hv huv
      simp [flipColor, hCblue u hu v hv huv]
    obtain ⟨blocks, hp, hsub, hleft⟩ :=
      global_upper_with_red_clique (flipColor color) hFlipSym k hk S C
        hCS hCcard hFlipRed hN
    exact ⟨blocks, (flipColor_packing_iff color k blocks).mp hp,
      hsub, hleft⟩

end JSP845
