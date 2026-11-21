import JSP845.LowerRealization

/-!
# JSP-000845: The exact eventual Burr--Erdős--Spencer formula

This file defines Moon's extremal leftover function `f(n,k)` as the least
universal guarantee over all symmetric red/blue colourings of finite complete
graphs with exactly `n` vertices. The proof combines a universal upper bound
with an explicitly realized lower-bound colouring.
-/

namespace JSP845

/-- A bound `b` can be achieved by a disjoint monochromatic `k`-clique
packing for *every* symmetric two-colouring of a complete graph on exactly
`n` vertices. Varying the finite vertex type is equivalent to using `Fin n`.
-/
def UniversalPackingBound (n k b : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (color : V → V → Bool),
    IsEdgeColoring color → ∀ (S : Finset V), S.card = n →
      ∃ blocks : Finset (Finset V),
        IsPacking color k blocks ∧
        (∀ q ∈ blocks, q ⊆ S) ∧
        leftover S blocks ≤ b

/-- Deleting no vertices always leaves at most the original `n` vertices,
so the set of universal packing bounds is nonempty. -/
theorem universalPackingBound_exists (n k : ℕ) :
    ∃ b, UniversalPackingBound n k b := by
  refine ⟨n, ?_⟩
  intro V _ color hsym S hcard
  refine ⟨∅, empty_packing color k, ?_, ?_⟩
  · simp
  · simp [leftover, covered, hcard]

/-- Moon's and Erdős's extremal leftover function. This is mathematically
identical to `f(n,k)` in §5 of Burr--Erdős--Spencer (1975). -/
noncomputable def erdosMoonF (n k : ℕ) : ℕ := by
  classical
  exact Nat.find (universalPackingBound_exists n k)

theorem erdosMoonF_spec (n k : ℕ) :
    UniversalPackingBound n k (erdosMoonF n k) := by
  classical
  exact Nat.find_spec (universalPackingBound_exists n k)

theorem erdosMoonF_min (n k b : ℕ) (hb : b < erdosMoonF n k) :
    ¬ UniversalPackingBound n k b := by
  classical
  exact Nat.find_min (universalPackingBound_exists n k)
    (by simpa [erdosMoonF] using hb)

/-- The expression occurring in Theorem 6. -/
noncomputable def prizeFormula (n k : ℕ) : ℕ :=
  ramseyNumber k (k - 1) - 1 +
    (n - (ramseyNumber k (k - 1) - 1)) % k

/-- **JSP-000845, complete formal theorem.** For each fixed clique size
`k >= 2`, and all `n` above the explicitly given finite threshold, the
maximum optimal leftover under red/blue edge colouring is exactly the
Burr--Erdős--Spencer formula involving the sharp off-diagonal Ramsey number
`r(k,k-1)`. All proof obligations are closed in Lean. -/
theorem JSP_000845 (k n : ℕ) (hk : 2 ≤ k)
    (hn : prizeThreshold k ≤ n) :
    erdosMoonF n k = prizeFormula n k := by
  have hUpper : UniversalPackingBound n k (prizeFormula n k) := by
    intro V _ color hsym S hS
    have hSize : prizeThreshold k ≤ S.card := by omega
    simpa [prizeFormula, hS] using
      (eventual_upper_bound color hsym k hk S hSize)
  have hFle : erdosMoonF n k ≤ prizeFormula n k := by
    by_contra hnot
    exact (erdosMoonF_min n k (prizeFormula n k) (by omega)) hUpper
  have hR : ramseyNumber k (k - 1) - 1 ≤ n := by
    dsimp [prizeThreshold] at hn
    omega
  obtain ⟨V, inst, S, color, hsym, hSCard, hLower⟩ :=
    lower_bound_realized k n hk hR
  letI : DecidableEq V := inst
  obtain ⟨blocks, hpack, hsub, hBest⟩ :=
    (erdosMoonF_spec n k) V color hsym S hSCard
  have hLowerBound : prizeFormula n k ≤ erdosMoonF n k := by
    exact (show prizeFormula n k ≤ leftover S blocks from by
      simpa [prizeFormula] using hLower blocks hpack hsub).trans hBest
  omega

/-- The exact original logical form: for each fixed `k >= 2` there exists
a threshold beyond which the Burr--Erdős--Spencer equality holds for every
integer `n`. -/
theorem JSP_000845_eventually (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      erdosMoonF n k = prizeFormula n k := by
  exact ⟨prizeThreshold k, fun n hn => JSP_000845 k n hk hn⟩

end JSP845
