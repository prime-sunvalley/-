# JSP-000845: official submission preparation

**Technical claim:** complete Lean proof of the eventual exact formula for
the minimum universal leftover in vertex-disjoint monochromatic `K_k`
packings, following Burr–Erdős–Spencer Theorem 6 (1975).

**Official status:** *not yet submitted, reviewed, accepted or awarded*.
The author/claimant must initiate the official GitHub submission and claim
from an account they control. No priority or payout is guaranteed.

The official FAQ expressly permits applications by individuals and
human–AI collaborative teams without blanket restrictions on nationality,
academic affiliation or background. It nevertheless requires authentic
attribution, applicable legal eligibility, identity/compliance checks, and
personal initiation of the claim; being a student is not itself an obstacle.
See https://www.hejustinsun.com/prize/faq and the Selection Rules.

## Verified evidence

- JSP ID: `JSP-000845`; original Erdős Problem `1015`.
- Mathematical publication: S. A. Burr, P. Erdős, J. H. Spencer, *Ramsey
  Theorems for Multiple Copies of Graphs*, Trans. Amer. Math. Soc. 209
  (1975), 87–99, Theorem 6, §5, pp. 94–95;
  https://combinatorica.hu/~p_erdos/1975-35.pdf.
- Full formal statement and proof: `JSP845/FinalTheorem.lean`, theorem
  `JSP845.JSP_000845`, with the equivalent eventual-quantifier corollary
  `JSP845.JSP_000845_eventually` in the same file.
- Supporting modules: `JSP845/Basic.lean`, `JSP845/Ramsey.lean`,
  `JSP845/ExactRamsey.lean`, `JSP845/Reservoir.lean`,
  `JSP845/IteratedAbsorption.lean`, `JSP845/FullUpper.lean`,
  `JSP845/LowerBound.lean`, `JSP845/LowerRealization.lean`,
  `JSP845/PackingOperations.lean`, `JSP845/Arithmetic.lean`.
- Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.
- Reproduction: `lake exe cache get && lake build JSP845 && lake env lean Verification.lean`.
- Main theorem axiom audit: `[propext, Classical.choice, Quot.sound]`; no
  `sorryAx`, no placeholders or new assumptions.
- Formal-definition correspondence: `README.md` and `AUDIT.md`.

## Public release and priority evidence still needed

1. Under the **claimant's own GitHub account**, create a public original
   repository, commit the whole Lean project, and push it. Do not copy
   someone else's repository as if it were your own original contribution.
   Keep the authored history and accurately disclose any AI assistance.
2. Obtain a full 40-character Git commit SHA (`git rev-parse HEAD`) and
   branch name (`git branch --show-current`). Link the source **at that SHA**,
   especially `JSP845/FinalTheorem.lean` and `Verification.lean`.
3. Independently reproduce the pinned build and include its outcome/log.
4. Search **all** existing and historical official PRs, candidate entries,
   closed issues, and formalization publications for JSP-000845 and its paper
   before asserting that this formalization has priority. The `Lean proof: No`
   catalog status does not by itself prove that no earlier contributor exists.
5. Fork `TheJustinSunPrize/awards`, and change only the appropriate fields of
   JSP-000845 in `problems/catalog-0801-0900.md`. Add references to the original
   public proof repository, branch, pinned SHA, theorem/statement locations,
   original paper, reproduction evidence and attribution. Do not put the Lean
   source or ZIP directly into the official catalog PR.
6. Open a PR against the official award repository, complete its contribution
   template, and respond to mathematical/Lean verification questions. The
   existing 1975 authors are the mathematical problem solvers; the claim for
   this new work would ordinarily concern the **Lean-formalizer role**, subject
   to the organizers' actual authorship and eligibility decision.
7. After the PR is merged, the claimant personally opens the official
   `claim-award` Issue. The organizers then conduct public review, priority
   checks, personal confirmation and final award decisions.

Official rules: https://www.hejustinsun.com/prize/participation

Contribution requirements: https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md

Official catalog: https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0801-0900.md

Claim Issue form: https://github.com/TheJustinSunPrize/awards/issues/new?template=claim-award.yml

## Suggested technical description for the PR

> This submission supplies a complete Lean 4.36.0/Mathlib v4.36.0
> formalization of Theorem 6 in Burr–Erdős–Spencer (1975), addressing
> JSP-000845 / Erdős Problem 1015. It establishes for every integer k ≥ 2,
> and all n above an explicit finite k-dependent threshold, the exact
> universal minimum of uncovered vertices left by a vertex-disjoint
> monochromatic K_k packing in a two-coloured complete graph:
> r(k,k−1)−1 + (n−r(k,k−1)+1) mod k. The proof derives both the universal
> upper bound and an unconditional matching extremal colouring. The theorem
> is JSP845.JSP_000845 in JSP845/FinalTheorem.lean. The project builds
> successfully with Lake, and the transitive axiom audit contains only
> propext, Classical.choice and Quot.sound. Source, branch, pinned full
> commit SHA, reproducibility log, formalizer credit and any AI-assistance
> disclosure must be supplied from the claimant's original public repository.

Before posting, replace any missing repository/author identity details with
true verifiable values. Do not use invented timestamps, commit IDs, personal
identities or claims that official verification has already happened.
