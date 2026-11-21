import JSP845.Reservoir

/-!
# A completely formal finite two-colour Ramsey theorem

We construct an explicit (not sharp) recursive bound. This ensures that
the least sharp mixed Ramsey number used in JSP-000845 exists.
-/

namespace JSP845

variable {V : Type*} [DecidableEq V]

/-- A prescribed-colour complete subgraph of size `n` inside `s`. -/
def HasColorClique (color : V → V → Bool) (n : ℕ) (b : Bool)
    (s : Finset V) : Prop :=
  ∃ c : Finset V, c ⊆ s ∧ c.card = n ∧
    ∀ u ∈ c, ∀ v ∈ c, u ≠ v → color u v = b

/-- A recursive upper bound for ordinary mixed two-colour Ramsey numbers. -/
def ramseyBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 =>
      ramseyBound a (b + 1) + ramseyBound (a + 1) b + 1
termination_by a b => a + b
decreasing_by all_goals omega

/-- Add a vertex to a prescribed-colour clique in its same-colour
neighbourhood. -/
private theorem colorClique_extend (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (s t : Finset V) (v : V) (n : ℕ)
    (b : Bool) (hvs : v ∈ s) (hts : t ⊆ s) (hvnot : v ∉ t)
    (hcross : ∀ x ∈ t, color v x = b)
    (hclique : HasColorClique color n b t) :
    HasColorClique color (n + 1) b s := by
  obtain ⟨c, hcsub, hcCard, hcMono⟩ := hclique
  have hvnotc : v ∉ c := by
    intro hv
    exact hvnot (hcsub hv)
  refine ⟨insert v c, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hvs
    · exact hts (hcsub hx)
  · simp [hvnotc, hcCard]
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with (rfl | hx')
    · rcases Finset.mem_insert.mp hy with (rfl | hy')
      · exact (hne rfl).elim
      · exact hcross y (hcsub hy')
    · rcases Finset.mem_insert.mp hy with (rfl | hy')
      · calc
          color x _ = color _ x := hsym _ _
          _ = b := hcross x (hcsub hx')
      · exact hcMono x hx' y hy' hne

/-- **Finite two-colour Ramsey theorem.** For an arbitrary symmetric edge
colouring of an arbitrarily chosen finite set with at least `ramseyBound a b`
vertices, there is either a red `a`-clique or a blue `b`-clique. The bound is
not sharp, but it is computable and fully proved in Lean. -/
theorem finite_ramsey (a b : ℕ) (color : V → V → Bool)
    (hsym : IsEdgeColoring color) (s : Finset V)
    (hsize : ramseyBound a b ≤ s.card) :
    HasColorClique color a true s ∨ HasColorClique color b false s := by
  cases a with
  | zero =>
    left
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ a =>
    cases b with
    | zero =>
      right
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ b =>
      have htotal : ramseyBound (a + 1) (b + 1) =
          ramseyBound a (b + 1) + ramseyBound (a + 1) b + 1 := by
        simp [ramseyBound]
      obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      let t := s.erase v
      let red := t.filter (fun x => color v x = true)
      let blue := t.filter (fun x => ¬ color v x = true)
      have hredSub : red ⊆ s :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hblueSub : blue ⊆ s :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hvnotRed : v ∉ red := by simp [red, t]
      have hvnotBlue : v ∉ blue := by simp [blue, t]
      have hredCross : ∀ x ∈ red, color v x = true := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      have hblueCross : ∀ x ∈ blue, color v x = false := by
        intro x hx
        have hneq : color v x ≠ true := (Finset.mem_filter.mp hx).2
        cases h : color v x <;> simp_all
      have hpartition : red.card + blue.card = t.card := by
        exact Finset.card_filter_add_card_filter_not (s := t)
          (p := fun x => color v x = true)
      have herase : t.card = s.card - 1 := Finset.card_erase_of_mem hv
      by_cases hredEnough : ramseyBound a (b + 1) ≤ red.card
      · rcases finite_ramsey a (b + 1) color hsym red hredEnough with hr | hb
        · left
          exact colorClique_extend color hsym s red v a true hv hredSub
            hvnotRed hredCross hr
        · right
          obtain ⟨c, hcsub, hcard, hmono⟩ := hb
          exact ⟨c, hcsub.trans hredSub, hcard, hmono⟩
      · have hblueEnough : ramseyBound (a + 1) b ≤ blue.card := by omega
        rcases finite_ramsey (a + 1) b color hsym blue hblueEnough with hr | hb
        · left
          obtain ⟨c, hcsub, hcard, hmono⟩ := hr
          exact ⟨c, hcsub.trans hblueSub, hcard, hmono⟩
        · right
          exact colorClique_extend color hsym s blue v b false hv hblueSub
            hvnotBlue hblueCross hb
termination_by a + b
decreasing_by all_goals omega

end JSP845
