import JSP845.Basic

namespace JSP845

/-- Recover the small residual part of a count from its total modulo `k`. -/
theorem residual_mod_identity (n k t u : ℕ) (hk : 0 < k)
    (hbound : t + u ≤ n) (hsmall : u < k)
    (hmod : (t + u) % k = n % k) :
    u = (n - t) % k := by
  have hn : n = t + (n - t) := by omega
  have hcong : t + u ≡ t + (n - t) [MOD k] := by
    change (t + u) % k = (t + (n - t)) % k
    rw [← hn]
    exact hmod
  have hcancel := Nat.ModEq.add_left_cancel' t hcong
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hsmall] using hcancel

/-- Equal residues remain equal after subtracting a common amount, provided
both differences are defined without truncation. -/
theorem remainder_sub_common (n m k r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (hmod : n % k = m % k) :
    (n - r) % k = (m - r) % k := by
  have hcong : (n - r) + r ≡ (m - r) + r [MOD k] := by
    change ((n - r) + r) % k = ((m - r) + r) % k
    simpa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] using hmod
  exact Nat.ModEq.add_right_cancel' r hcong

end JSP845
