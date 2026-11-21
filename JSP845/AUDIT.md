# Verification and proof-statement audit

Date of local verification: 2026-11-21 (UTC).

## Reproduction

From the project root with the specified Lean toolchain:

```bash
lake exe cache get
lake build JSP845
lake env lean Verification.lean
```

Observed result: `Build completed successfully (6394 jobs).` The build
produced non-fatal Mathlib-style linter warnings; it did not produce a Lean
error. The main theorem was compiled as a project dependency.

`Verification.lean` contains `#print axioms` checks on the combinatorial,
Ramsey, lower-bound, upper-bound and final equality statements. In particular:

```
'JSP845.eventual_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP845.lower_bound_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP845.JSP_000845' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP845.JSP_000845_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` and no added proof-bypassing axiom are present in the main
theorem's dependencies. A source search also found no `sorry` tactic, `admit`,
or custom `axiom` declaration. This check is independent of the source's
explanatory comments.

An additional post-build command was executed successfully (exit status 0):

```bash
lake env leanchecker JSP845.FinalTheorem
lake env leanchecker-paranoid JSP845.FinalTheorem
```

Both the ordinary and paranoid Lean 4 checkers returned exit status 0. These
revalidate the compiled module. GitHub Actions will repeat these checks when
the proof repository is made public.

## Semantic audit

1. `IsEdgeColoring` expresses the symmetry needed for a red/blue edge
   colouring. Loop colours are intentionally ignored by the clique predicate.
2. `IsMonochromaticClique` requires exactly `k` distinct vertices. Its witness
   Boolean can depend on the block, so the packing mixes red and blue blocks.
3. `IsPacking` additionally enforces pairwise *vertex* disjointness, not merely
   edge disjointness.
4. All packed blocks must be subsets of the given finite `S`, eliminating
   out-of-graph vertices from the upper-bound quantifiers.
5. `erdosMoonF` is the **minimum** universal bound, not an arbitrary bound.
6. `ramseyNumber` is the **minimum** off-diagonal Ramsey threshold, not the
   larger recursive upper bound used to prove existence.
7. `lower_bound_realized` constructs, for each valid `n`, one symmetric
   colouring where *every* admissible packing leaves at least the claimed
   remainder; no critical-colouring hypothesis survives in its statement.
8. `eventual_upper_bound` produces a valid packing for *every* colouring once
   `n` passes the explicit threshold.
9. `JSP_000845` combines the extremal construction with the universal
   upper bound into exact equality for every `k ≥ 2` and every sufficiently
   large `n`, matching Burr–Erdős–Spencer Theorem 6.

## Scope of the audit

This is a local Lean kernel build and formal-statement cross-check. It is
not an independent referee report, does not establish authorship or earliest
priority, and is not official award acceptance. For an award application,
publish an original attributable repository and obtain a third-party clean
rebuild at a pinned public commit, followed by the organizers' review.
