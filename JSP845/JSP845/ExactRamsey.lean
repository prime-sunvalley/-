import JSP845.Ramsey
import JSP845.LowerBound

/-!
# The least mixed Ramsey threshold

The elementary recursive Ramsey bound guarantees that the universal Ramsey
property has a least natural threshold. This is the number `r(a,b)` used in
the Burr--Erdős--Spencer exact decomposition formula.
-/

namespace JSP845

/-- `R` is a universal two-colour Ramsey threshold for red `K_a` or blue
`K_b`, on every finite set of vertices of any (small-universe) type. -/
def RamseyProperty (a b R : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (color : V → V → Bool),
    IsEdgeColoring color → ∀ (s : Finset V), R ≤ s.card →
      HasColorClique color a true s ∨ HasColorClique color b false s

theorem ramsey_property_exists (a b : ℕ) : ∃ R, RamseyProperty a b R := by
  refine ⟨ramseyBound a b, ?_⟩
  intro V _ color hsym s hs
  exact finite_ramsey a b color hsym s hs

/-- The actual minimal Ramsey number `r(a,b)`, independent of an arbitrary
choice of a finite vertex set. -/
noncomputable def ramseyNumber (a b : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (ramsey_property_exists a b)

theorem ramseyNumber_spec (a b : ℕ) :
    RamseyProperty a b (ramseyNumber a b) := by
  classical
  exact Nat.find_spec (ramsey_property_exists a b)

theorem ramseyNumber_min (a b t : ℕ) (ht : t < ramseyNumber a b) :
    ¬ RamseyProperty a b t := by
  classical
  exact Nat.find_min (ramsey_property_exists a b) (by simpa [ramseyNumber] using ht)

theorem ramsey_property_zero_false (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ¬ RamseyProperty a b 0 := by
  intro hp
  have h : HasColorClique (fun _ _ : Fin 0 => true) a true (∅ : Finset (Fin 0)) ∨
      HasColorClique (fun _ _ : Fin 0 => true) b false (∅ : Finset (Fin 0)) := by
    apply hp (Fin 0) (fun _ _ => true)
    · intro u v
      rfl
    · simp
  rcases h with ⟨c, hcsub, hcCard, _⟩ | ⟨c, hcsub, hcCard, _⟩
  · have hzero : c.card = 0 := by simp [Finset.subset_empty.mp hcsub]
    omega
  · have hzero : c.card = 0 := by simp [Finset.subset_empty.mp hcsub]
    omega

theorem ramseyNumber_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < ramseyNumber a b := by
  by_contra hnot
  have hzero : ramseyNumber a b = 0 := by omega
  exact ramsey_property_zero_false a b ha hb (hzero ▸ ramseyNumber_spec a b)

/-- The sharp `r(k,k-1)` threshold has a critical witness on precisely
`r(k,k-1)-1` vertices, avoiding red `k`-cliques and blue `(k-1)`-cliques.
This removes the existence assumption from the lower-bound construction. -/
theorem critical_coloring_exists (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : DecidableEq V) (color : V → V → Bool) (B : Finset V),
      IsEdgeColoring color ∧
      B.card = ramseyNumber k (k - 1) - 1 ∧
      HasCriticalObstruction color B k := by
  classical
  let R := ramseyNumber k (k - 1)
  have hRpos : 0 < R := ramseyNumber_pos k (k - 1) (by omega) (by omega)
  have hfailure : ¬ RamseyProperty k (k - 1) (R - 1) :=
    ramseyNumber_min k (k - 1) (R - 1) (by omega)
  unfold RamseyProperty at hfailure
  push_neg at hfailure
  obtain ⟨V, inst, color, hsym, s, hsSize, hnoRed, hnoBlue⟩ := hfailure
  letI : DecidableEq V := inst
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hsSize
  refine ⟨V, inst, color, B, hsym, hBcard, ?_⟩
  constructor
  · intro c hcsub hcCard hred
    exact hnoRed ⟨c, hcsub.trans hBsub, hcCard, hred⟩
  · intro c hcsub hcCard hblue
    exact hnoBlue ⟨c, hcsub.trans hBsub, hcCard, hblue⟩

end JSP845
