import JSP845.FullUpper

/-!
# Realizing the sharp lower bound on exactly `n` vertices

Transport the Ramsey-critical colouring of `r(k,k-1)-1` vertices into the
left summand of a larger vertex type. The other summand provides exactly the
additional vertices needed to reach order `n`.
-/

namespace JSP845

variable {V : Type} [DecidableEq V]

/-- Extend a colouring on `V` to `V ⊕ ℕ`. Only edges between two left-summand
vertices retain the original colouring. -/
def sumBaseColor (base : V → V → Bool) :
    Sum V ℕ → Sum V ℕ → Bool
  | Sum.inl x, Sum.inl y => base x y
  | _, _ => false

theorem sumBaseColor_symmetric (base : V → V → Bool)
    (hsym : IsEdgeColoring base) :
    IsEdgeColoring (sumBaseColor base) := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => exact hsym u v
    | inr n => rfl
  | inr n =>
    cases y with
    | inl v => rfl
    | inr m => rfl

/-- A subset of an injective image is exactly the image of its pullback. -/
private theorem sum_pullback_image (B : Finset V)
    (d : Finset (Sum V ℕ))
    (hsub : d ⊆ B.image (fun v => (Sum.inl v : Sum V ℕ))) :
    (B.filter (fun v => (Sum.inl v : Sum V ℕ) ∈ d)).image
      (fun v => (Sum.inl v : Sum V ℕ)) = d := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx
    subst x
    exact (Finset.mem_filter.mp hv).2
  · intro hx
    obtain ⟨v, hvB, hvx⟩ := Finset.mem_image.mp (hsub hx)
    subst x
    exact Finset.mem_image.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hvB, hx⟩, rfl⟩

/-- Ramsey-criticality is preserved by embedding the old vertex set as the
left summand of `V ⊕ ℕ`. -/
theorem critical_sum_image (base : V → V → Bool) (B : Finset V)
    (k : ℕ) (hcrit : HasCriticalObstruction base B k) :
    HasCriticalObstruction (sumBaseColor base)
      (B.image (fun v => (Sum.inl v : Sum V ℕ))) k := by
  constructor
  · intro d hdsub hdcard hdred
    let c := B.filter (fun v => (Sum.inl v : Sum V ℕ) ∈ d)
    have himage := sum_pullback_image B d hdsub
    have hcardImage : c.card = d.card := by
      have he : (c.image (fun v : V => (Sum.inl v : Sum V ℕ))).card = c.card :=
        Finset.card_image_of_injective c (fun a b h => Sum.inl_injective h)
      change (c.image (fun v : V => (Sum.inl v : Sum V ℕ))) = d at himage
      rw [himage] at he
      exact he.symm
    have hccard : c.card = k := by omega
    have hcred : ∀ u ∈ c, ∀ v ∈ c, u ≠ v → base u v = true := by
      intro u hu v hv huv
      have huD : (Sum.inl u : Sum V ℕ) ∈ d :=
        (Finset.mem_filter.mp hu).2
      have hvD : (Sum.inl v : Sum V ℕ) ∈ d :=
        (Finset.mem_filter.mp hv).2
      exact hdred _ huD _ hvD (by simpa using huv)
    exact (hcrit.1 c (Finset.filter_subset _ _) hccard) hcred
  · intro d hdsub hdcard hdblue
    let c := B.filter (fun v => (Sum.inl v : Sum V ℕ) ∈ d)
    have himage := sum_pullback_image B d hdsub
    have hcardImage : c.card = d.card := by
      have he : (c.image (fun v : V => (Sum.inl v : Sum V ℕ))).card = c.card :=
        Finset.card_image_of_injective c (fun a b h => Sum.inl_injective h)
      change (c.image (fun v : V => (Sum.inl v : Sum V ℕ))) = d at himage
      rw [himage] at he
      exact he.symm
    have hccard : c.card = k - 1 := by omega
    have hcblue : ∀ u ∈ c, ∀ v ∈ c, u ≠ v → base u v = false := by
      intro u hu v hv huv
      have huD : (Sum.inl u : Sum V ℕ) ∈ d :=
        (Finset.mem_filter.mp hu).2
      have hvD : (Sum.inl v : Sum V ℕ) ∈ d :=
        (Finset.mem_filter.mp hv).2
      exact hdblue _ huD _ hvD (by simpa using huv)
    exact (hcrit.2 c (Finset.filter_subset _ _) hccard) hcblue

/-- **Unconditional sharp lower-bound witness, at every sufficiently large
order `n`.** There exists a finite vertex set of *exactly* `n` vertices and
a symmetric two-colouring such that every disjoint monochromatic `k`-clique
packing leaves at least the Burr--Erdős--Spencer expression. -/
theorem lower_bound_realized (k n : ℕ) (hk : 2 ≤ k)
    (hn : ramseyNumber k (k - 1) - 1 ≤ n) :
    ∃ (W : Type) (_ : DecidableEq W) (S : Finset W)
      (color : W → W → Bool),
      IsEdgeColoring color ∧ S.card = n ∧
      (∀ blocks : Finset (Finset W),
        IsPacking color k blocks →
        (∀ q ∈ blocks, q ⊆ S) →
        ramseyNumber k (k - 1) - 1 +
          (n - (ramseyNumber k (k - 1) - 1)) % k ≤
          leftover S blocks) := by
  classical
  obtain ⟨V₀, inst, base, B, hbase, hBcard, hcrit⟩ :=
    critical_coloring_exists k hk
  letI : DecidableEq V₀ := inst
  let W := Sum V₀ ℕ
  let B' : Finset W := B.image (fun v => (Sum.inl v : W))
  let A' : Finset W := (Finset.range (n - (ramseyNumber k (k - 1) - 1))).image
    (fun t : ℕ => (Sum.inr t : W))
  let S := A' ∪ B'
  let newbase : W → W → Bool := sumBaseColor base
  let color : W → W → Bool := obstructionColor B' newbase
  have hBcard' : B'.card = ramseyNumber k (k - 1) - 1 := by
    have he : B'.card = B.card :=
      Finset.card_image_of_injective B (fun a b h => Sum.inl_injective h)
    omega
  have hAcard : A'.card = n - (ramseyNumber k (k - 1) - 1) := by
    simpa [A'] using Finset.card_image_of_injective
      (Finset.range (n - (ramseyNumber k (k - 1) - 1)))
      (fun a b h => Sum.inr_injective h : Function.Injective
        (fun t : ℕ => (Sum.inr t : W)))
  have hABdisj : Disjoint A' B' := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hxB
    exact Sum.inl_ne_inr hEq
  have hScard : S.card = n := by
    have hcount := Finset.card_union_of_disjoint hABdisj
    dsimp [S] at hcount ⊢
    rw [hcount, hAcard, hBcard']
    omega
  have hcritical : HasCriticalObstruction newbase B' k :=
    critical_sum_image base B k hcrit
  have hnewSym : IsEdgeColoring newbase :=
    sumBaseColor_symmetric base hbase
  have hcolorSym : IsEdgeColoring color :=
    obstructionColor_symmetric B' newbase hnewSym
  refine ⟨W, inferInstance, S, color, hcolorSym, hScard, ?_⟩
  intro blocks hp hsub
  have hLower := prize_formula_lower_bound S B' newbase k
    (ramseyNumber k (k - 1)) (by omega) Finset.subset_union_right
    hBcard' hcritical blocks hp hsub
  simpa [hScard] using hLower

end JSP845
