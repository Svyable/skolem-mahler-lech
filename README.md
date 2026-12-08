# Skolem–Mahler–Lech — learn-and-scaffold

**Status: learn-and-scaffold only. No repo, no PR, no submission.**

## What this is

The Alpöge triage ranked `SkolemProblem`'s `SkolemZeroSet` conjunct as the #1 target.
Learning it properly changed the target — see `LEARN.md` §2 for the full argument:

- The file's `SkolemZeroSet` demands a **computable** function returning the exact
  finite exceptional set and the exact arithmetic progressions. That version is
  **open**: it implies decidability of the Skolem problem (compute `Z`, check whether
  both lists are empty), which is famously open (decidable only for order ≤ 4).
  The periodic part is computable; the finite exceptional set is the hard part.
- The winnable target is the **classical existential Skolem–Mahler–Lech theorem**:
  the zero set of an integer linear recurrence is a finite set plus finitely many
  arithmetic progressions, with no computability claim. That is what
  `Challenge.lean` states, in the file's `recSeqList` language.

## Files

- `LEARN.md` — the proof in my own words, the computability correction, the
  ingredient scan (exists vs missing), and the build plan.
- `Challenge.lean` — the target theorem (existential SML).
- `Solution.lean` — skeleton: the first lemma (`mahler_expansion_subseq`, pure
  algebra) plus sorry-marked TODOs for the analyticity criterion, Strassman, and
  the assembly. Nothing here is proved yet.
- `formalization.yaml` — DRAFT Palomar-style package description (Palomar first,
  formal-conjectures PR as the alternate venue). Do not submit as-is.
- `lakefile.toml`, `lean-toolchain` — pin `leanprover/lean4:v4.35.0-rc2`, Mathlib
  rev `065356127b1dc0016f66b7283ce0ce2c4055aa55` (same as the triage project and
  erdos-514).

## Build plan (scan → build → branch → review → ship-on-certification)

1. **First lemma** — `mahler_expansion_subseq` (Mahler expansion of a
   matrix-power subsequence). Pure algebra; smallest certifiable piece.
2. Companion matrix, defined locally (Mathlib has none) + "first component of
   $A^k u_0$ is $u_k$".
3. Mahler analyticity criterion ($a_k/k! \to 0$ ⟺ analytic on ℤ_p). Missing.
4. **Strassman's theorem** — the hardest step; missing from Mathlib.
5. Assembly into `skolem_mahler_lech`, then review, then ship (Palomar entry).

## Venues (spray-and-pray, taps still Sven's)

- **Palomar first**: standalone theorem entry (`formalization.yaml` + comparator,
  toolchain v4.35.0-rc2).
- **formal-conjectures alternate**: only if a matching fc statement is added;
  do NOT ship the file's full `Statement` (its decidability conjuncts are open).
