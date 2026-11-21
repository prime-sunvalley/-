# JSP-000845 / Erdős Problem 1015 — Complete Lean 4 formalization

**Status: the full eventual exact formula is proved and Lean-compiled.**
Official prize recognition, priority adjudication, and award confirmation are
**not** implied by a local successful build; the external submission and review
process is still required.

This project formalizes Theorem 6 of Burr, Erdős and Spencer, *Ramsey Theorems
for Multiple Copies of Graphs*, Transactions of the AMS 209 (1975), pp. 87–99,
§5, pp. 94–95. It corresponds to Justin Sun Prize problem **JSP-000845** and
Erdős Problem **1015**.

A Chinese-language installation and submission overview is in `README_CN.md`.

## Main result

Given a symmetric red/blue colouring of the edges of the complete graph on
`n` vertices, we pack pairwise **vertex-disjoint** monochromatic cliques of
size `k`. The cliques in one packing are permitted to have different colours.
Let `f(n,k)` be the smallest integer guaranteeing that every such colouring
admits a packing with at most `f(n,k)` vertices left uncovered. The result is:

For every `k ≥ 2` there exists `N(k)` such that for every `n ≥ N(k)`,

    f(n,k) = r(k,k−1) − 1 + (n − r(k,k−1) + 1) mod k.

Here `r(a,b)` is the **least** Ramsey threshold forcing a red `K_a` or a blue
`K_b` in every red/blue colouring. Our `N(k)`, named `prizeThreshold k`, is
an **explicit finite** (nonoptimized) function of Ramsey numbers. The source
does not assume any Ramsey conjecture or any existence of a special colouring.

The formal theorem is

```lean
theorem JSP845.JSP_000845 (k n : ℕ) (hk : 2 ≤ k)
    (hn : prizeThreshold k ≤ n) :
    erdosMoonF n k = prizeFormula n k
```

in [`JSP845/FinalTheorem.lean`](JSP845/FinalTheorem.lean). Its definitions
are in the same file; Ramsey's minimum is in `JSP845/ExactRamsey.lean`.
The corollary `JSP845.JSP_000845_eventually` also states the paper's
“for every fixed k, there exists N such that for every n ≥ N” formulation
with an explicit witness `N = prizeThreshold k`.

## Exact correspondence of the formal statement

| Paper | Lean | Meaning |
| --- | --- | --- |
| Complete graph with two edge colours | `IsEdgeColoring color` | Boolean colouring, symmetric in the two endpoints; diagonal values are irrelevant |
| Monochromatic copy of `K_k` | `IsMonochromaticClique color k c` | Exactly `k` vertices and one common edge colour on distinct pairs |
| Vertex-disjoint copies of possibly different colours | `IsPacking color k blocks` | All blocks monochromatic and pairwise disjoint |
| Uncovered vertices | `leftover S blocks` | Cardinality of vertices outside the union of blocks |
| Universally achievable remainder bound | `UniversalPackingBound n k b` | Every edge colouring on any vertex set of cardinal `n` admits an in-set packing with at most `b` leftovers |
| Least universal bound `f(n,k)` | `erdosMoonF n k` | `Nat.find` applied to the nonempty predicate of universal bounds |
| Sharp off-diagonal number `r(a,b)` | `ramseyNumber a b` | Least threshold satisfying the universal red-`a`/blue-`b` Ramsey property |
| Large enough `n` | `prizeThreshold k ≤ n` | Explicit, stronger sufficient threshold for “all sufficiently large n” |

Quantifying over arbitrary vertex types `V` and finite subsets `S` is
equivalent to formulating the question on `Fin n`: every finite set of `n`
vertices can be relabelled by `Fin n`; conversely `Fin n` is included in the
universal quantifier. The choice to quantify over `V,S` lets the constructive
lower-bound witness use a disjoint sum of vertex sets.

## Proof modules

1. `Basic.lean`: cliques, pairwise-disjoint packings, congruence of the leftover count, greedy packing, and elementary `k = 2` sanity checks.
2. `Ramsey.lean`: a proved finite two-colour Ramsey theorem with a recursive bound.
3. `ExactRamsey.lean`: the least mixed Ramsey threshold and existence of a critical colouring on exactly `r(k,k−1)−1` vertices.
4. `LowerBound.lean`: the critical-colouring obstruction and its sharp arithmetic lower bound.
5. `Reservoir.lean`: the counting dichotomy that absorbs a problematic residual clique using a monochromatic reservoir.
6. `IteratedAbsorption.lean`: termination, disjointness and cardinality invariants for repeated absorption.
7. `PackingOperations.lean` and `Arithmetic.lean`: colour-flip symmetry, union of packings and remainder identities.
8. `FullUpper.lean`: a complete, unconditional eventual upper bound in every colouring.
9. `LowerRealization.lean`: an unconditional worst-case colouring on exactly `n` vertices, matching the upper-bound expression.
10. `FinalTheorem.lean`: minimum-bound definition and equality of the two sharp bounds.

## Reproduce the kernel check

Requires Lean 4.36.0, Lake, network access to Mathlib for first setup, and
the project files included in this repository. From the project root:

```bash
lake exe cache get
lake build JSP845
lake env lean Verification.lean
```

The project is pinned to `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`
through `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

The completed project build succeeded on 2026-11-21. The `#print axioms`
output for `JSP845.JSP_000845` was precisely:

```
'JSP845.JSP_000845' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `sorry` tactic, `admit`, or custom axioms appear in the proof's
axiom dependencies. See `AUDIT.md` for reproducible checks.
The included GitHub Actions workflow repeats the build and final theorem audit
automatically after the project is pushed to the claimant's repository.

## Submission status

The formalization is technically complete and publicly committed under the
submitting account `prime-sunvalley` on the branch
`jsp-000845-lean-formalization`. Its publicly available Lean files are not yet
independently reviewed or accepted by the prize organizers, and no priority or
award entitlement is claimed. An earlier complete formalization is recorded in
[issue #24](https://github.com/TheJustinSunPrize/awards/issues/24), and a
separate submission is pending in [PR #1115](https://github.com/TheJustinSunPrize/awards/pull/1115).
See `ATTRIBUTION.md` for the authorship and AI-assistance disclosure and
`SUBMISSION.md` for the official review procedure.

## Sources

- Original paper: https://combinatorica.hu/~p_erdos/1975-35.pdf (Theorem 6).
- Problem: https://www.erdosproblems.com/1015
- Official catalog: https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0801-0900.md#jsp-000845--how-few-vertices-need-remain-uncovered-by-disjoint-monochromatic-cliques-in-an-edge-colored-complete-graph
- Participation and claiming rules: https://www.hejustinsun.com/prize/participation
- Official contribution guide: https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md
