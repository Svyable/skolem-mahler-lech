# SML attack (3SM) — status

## Cell
- Start: load 0.96 / 0.35 / 0.22 (quiet), 1 Lean job running.
- Elaboration route: `lake env lean` from `~/workspace/erdos-cook/erdos-514`
  (prebuilt rc2 Mathlib oleans at `.lake/packages/mathlib/.lake/build/lib/lean/`).

## `mahler_expansion_subseq` (first lemma)
- Status: PROOF ATTEMPT PENDING — a `#check` probe for the exact
  `Commute.add_pow` / `Matrix.sum_mulVec` / `smul_mulVec_assoc` /
  dotProduct-distribution lemma signatures is running (backgrounded after
  121s on olean load). Full proof attempt runs once the probe returns.
- No verdict yet. Nothing claimed.

## Strassman fragment — scoped (written-only)
- `strassman_finite` in `Solution.lean` (sorry-marked, full proof sketch in
  docstring): a power series `∑ cₙ xⁿ`, `cₙ → 0`, on the closed unit disc of
  `ℚ_[p]` is either identically zero or has finitely many zeros there.
- Key correction to the naive plan: the global identity theorem does NOT
  apply — `ℤ_[p]` is totally disconnected, so the closed ball is not
  preconnected. The genuinely `p`-adic ingredient is the local-to-global
  identity (Taylor coefficients at any point determine the global
  coefficients by binomial inversion), which replaces connectedness.
  Ingredients verified to exist in Mathlib:
  `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` (local dichotomy),
  `HasFPowerSeriesAt.locally_zero_iff`, `ProperSpace ℚ_[p]` (closed balls
  compact).
- Smallest piece: `binom_inversion` (finite binomial inversion identity,
  pure algebra over any commutative ring) — stated in `Solution.lean`,
  sorry-marked, proof attempt pending (runs with the mahler attempt).

## Notes / traps
- `Solution.lean`'s existing `mahler_analytic_of_coeff_div_factorial` uses
  `ℚ_[p]` with only `(hp : p.Prime)` in context — `ℚ_[p]` needs a
  `Fact p.Prime` instance, so that binder likely needs `[Fact p.Prime]`
  (as added to `strassman_finite`) before the file elaborates. Fix when
  moving verified content in.
- Existential SML only — never the file's computable-`Z` version.

## 2026-12-08 ~13:30 CST — v1 attempt FAILED (fixable), v2 launched

### v1 verdict (session proc_d159f3ce0592, 30m54s wall, user 10.3s, sys 2m09s — cache warm)
- `mahler_expansion_subseq`: NOT proved. `binom_inversion`: NOT proved. Both depend on
  `sorryAx` via error recovery (i.e. the `#print axioms` lines list sorryAx — do not
  treat either as proved).
- Errors, all diagnosed by source grep against the rc2 Mathlib checkout:
  1. **Wrong statement.** v1 proved a `funext` form with a `•` scalar. The scaffold's
     `Solution.lean:37-42` states the single-`n` form with a `*` scalar
     `(n.choose k : ℤ) * (p : ℤ)^k * dotProduct ...`. v2 uses the scaffold statement verbatim.
  2. **dotProduct API is ROOT namespace, not `Matrix.DotProduct`.** `Mul.lean:65` is
     `section DotProduct`, not a namespace; the file has no `namespace Matrix` before
     line 286. Correct names: `add_dotProduct`, `dotProduct_add`, `smul_dotProduct`,
     `dotProduct_smul`, `zero_dotProduct` (all root). `Matrix.dotProduct_*` and
     `Matrix.DotProduct.*` are both unknown constants.
  3. **Antidiagonal mismatch.** `Commute.add_pow'` sums over `HasAntidiagonal.antidiagonal`;
     `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` is about `Finset.Nat.antidiagonal`;
     the rewrite did not fire. v2 uses `Commute.add_pow` (range form, probe-verified)
     + a cast bridge `hcast : M * ↑m = ↑m • M` (via `mul_comm`, `← nsmul_eq_mul`,
     `← natCast_zsmul` — all three verified to exist).
  4. **`Finset.sum_Icc_eq_sum_range` does not exist.** v2 converts Icc→Ico by ext/omega
     (`Finset.Icc n k = Finset.Ico n (k + 1)`) then `Finset.sum_Ico_eq_sum_range`
     (confirmed by usage in Mathlib source).
  5. **`exact_mod_cast Nat.choose_mul` failed on cast placement.** v2 uses
     `rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hjn]`.
  6. **Per-term tail was short one `smul_eq_mul`.** v2 ends with
     `simp only [smul_eq_mul, mul_assoc]`.
  7. **`hpow` used `pow_mul` (direction unverified; v1 output was truncated before the
     hpow error, if any).** v2 proves `A^(m*T) = (A^T)^m` by induction
     (`Nat.succ_mul` via `ring`, `pow_add`, `pow_succ`) — no `pow_mul` anywhere.
- `*ᵥ` is `infixr:73` (Mul.lean:702), so `a *ᵥ b *ᵥ c = a *ᵥ (b *ᵥ c)` — the v1
  per-term goal display was consistent with the intended term after all.
- Verified to exist (source grep): `smul_eq_mul` (Action/Defs.lean:75),
  `nsmul_eq_mul` (Ring/Defs.lean:187), `natCast_zsmul` (used at Data/Int/Cast/Lemmas.lean:105),
  `Int.cast_natCast` (Data/Int/Cast/Basic.lean:71), `Commute.all` (Commute/Defs.lean:121),
  `Matrix.sum_mulVec` (Data/Matrix/Basic.lean:936), `zero_pow` (GroupWithZero/Basic.lean:219),
  `Finset.sum_Ico_eq_sum_range` (by usage in Analysis/Analytic/Basic.lean:642,
  Analysis/SumIntegralComparisons.lean:244).

### v2 (launched ~13:31 CST, session proc_c2b27fd1e7bd)
- File: `/tmp/sml_attempt2.lean` (5606 bytes). Full output → `/tmp/sml_attempt2.log`
  (v1's `tail -40` truncated earlier errors — do not repeat that).
- Contains scaffold-verbatim `mahler_expansion_subseq` + fixed `binom_inversion`.
- Awaiting verdict; do not claim either proved until the run lands.

## 2026-12-08 ~14:25 CST — v2 verdict: binom_inversion PROVED; mahler down to 5 errors; v3 launched

### v2 verdict (session proc_c2b27fd1e7bd, 42m41s wall, user 12.5s, sys 1m58s)
- **`binom_inversion`: PROVED, axiom-clean.** `#print axioms` gives
  `[propext, Classical.choice, Quot.sound]` — NO sorryAx. First Lean-checked SML lemma.
  Fixes that worked: `rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hjn]` for `e1`;
  Icc→Ico by ext/omega + `Finset.sum_Ico_eq_sum_range`; `hadd` via `Commute.add_pow`
  + per-term `ring`. File `/tmp/sml_attempt2.lean`, log `/tmp/sml_attempt2.log`.
- `mahler_expansion_subseq`: NOT proved (sorryAx via error recovery). Five errors, all
  diagnosed from the full log (v2 saved full output this time):
  1. **Line 19 `exact zero_dotProduct`: typeclass stuck** (`NonUnitalNonAssocSemiring ?m`).
     `zero_dotProduct` sits inside `section NonUnitalNonAssocSemiring` (Mul.lean:101-157),
     so its instance arg can't be inferred from the goal. Fix: empty case is now
     `simp [dotProduct]` (literally how `zero_dotProduct` itself is proved).
  2. **Line 33 `rw [mul_comm]`: pattern `?a * ?b` not found.** Bare `mul_comm` leaves
     the type a metavariable and kabstract can't match. Fix: explicit args
     `mul_comm M ((m : ℕ) : Matrix ...)`; `← nsmul_eq_mul, ← natCast_zsmul` left bare
     (their patterns carry the cast/smul structure). `natCast_zsmul` confirmed to exist
     (used in Mathlib CharZero/Quotient.lean, Data/Int/Cast/Lemmas.lean:105).
  3. **Line 52 `Finset.sum_range_reflect _ n`: wrong form.** In this Mathlib the lemma is
     `∑ j ∈ range n, f (n - 1 - j) = ∑ j ∈ range n, f j` — range `n`, not `n+1`.
     Fix: explicit `f` at `n+1`, then `simp only [Nat.add_sub_cancel] at hr`, `exact hr`.
  4. **Line 58 per-term mismatch `↑p ^ k` vs `p ^ k`.** In hexp's RHS I wrote `↑p ^ k`,
     which elaborated as a NAT power with nsmul (`↑p : ℕ` is the identity coercion),
     while `smul_pow` produces `(↑p : ℤ)^k` with zsmul. Fix: explicit `(p : ℤ) ^ k`
     in hexp's statement (line 35) and calc step 3 (line 58).
  5. **Line 62 `Matrix.mulVec_mulVec` direction.** The lemma is
     `M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v` (probe confirmed); our term is the RHS pattern.
     Fix: `← Matrix.mulVec_mulVec`.
- Also confirmed: `*ᵥ` is `infixr:73` (Mul.lean:702); `hdot` insert case, `hpow`
  induction, `Nat.choose_symm`, first calc step all elaborated clean in v2 (no errors).
  The line-58 calc-step error was a consequence of (4), not separate.

### v3 (launched ~14:26 CST, session proc_61fe244db93e)
- File: `/tmp/sml_attempt3.lean` (v2 + the 5 fixes above). Full output → `/tmp/sml_attempt3.log`.
- `binom_inversion` unchanged from v2 — should stay green.
- Awaiting verdict; do not claim `mahler_expansion_subseq` proved until the run lands.

## 2026-12-08 ~15:00 CST — v3 verdict: ONE error left (mul_comm on matrices); v4 launched

### v3 verdict (session proc_61fe244db93e, 24m50s wall, user 10.5s, sys 1m42s)
- `binom_inversion`: still PROVED, axiom-clean (no sorryAx). Second clean run.
- `mahler_expansion_subseq`: still NOT proved, but down to a SINGLE error, and the
  v3 log contains no other error — meaning the v2 fixes for the empty case
  (`simp [dotProduct]`), `sum_range_reflect`, the `(p : ℤ)` cast, and
  `← Matrix.mulVec_mulVec` ALL elaborated clean, as did the main chain (lines 62-66).
- The one error (line 32, hcast): `failed to synthesize CommMagma (Matrix (Fin d) (Fin d) ℤ)`.
  Root cause, now certain: **`mul_comm` cannot be used on matrices at all** — matrix
  multiplication is not commutative, so no `CommMagma` instance exists. v2's
  "pattern not found" was the same failure with the type still a metavariable.
  Lesson: never `rw [mul_comm]` on a matrix product; Nat.cast centrality is the
  correct tool.
- Fix (verified by source): `Nat.cast_comm (n : ℕ) (x : α) : (↑n) * x = x * ↑n`
  exists at `Mathlib/Data/Nat/Cast/Commute.lean:51` (namespace Nat, needs only
  `[NonAssocSemiring α]`); also `Nat.cast_commute` at :44. v4 hcast is
  `rw [natCast_zsmul, (Nat.cast_comm m M).symm, nsmul_eq_mul]`:
  `(↑m:ℤ) • M → m • M → (centrality) → ↑m * M`, closed by `nsmul_eq_mul`.

### v4 (launched ~15:00 CST, session proc_567c39aad909)
- File: `/tmp/sml_attempt4.lean` (v3 with ONLY the hcast line changed).
  Full output → `/tmp/sml_attempt4.log`.
- If v4 lands clean, BOTH lemmas are Lean-checked and the next step is moving them
  into `~/workspace/alpoge-statements/skolem-mahler-lech/Solution.lean` (replacing the
  sorry-marked `mahler_expansion_subseq` and `binom_inversion`, keeping the scaffold's
  statement verbatim — v4 already uses it) and reporting to the parent for pushing.
- Awaiting verdict; do not claim `mahler_expansion_subseq` proved until the run lands.

## 2026-12-08 ~15:20 CST — v4 verdict: BOTH LEMMAS PROVED; moved into Solution.lean; integration check running

### v4 verdict (session proc_567c39aad909, 24m17s wall, user 10.3s, sys 1m34s)
- **EXIT 0, zero errors, zero warnings in the log.** Both theorems depend only on
  `[propext, Classical.choice, Quot.sound]` — standard axioms, NO sorryAx.
  - `mahler_expansion_subseq`: PROVED (scaffold's exact statement).
  - `binom_inversion`: PROVED, third clean run.
- The fix that closed it: hcast is now
  `rw [natCast_zsmul, (Nat.cast_comm m M).symm, nsmul_eq_mul]`, using
  `Nat.cast_comm (n) (x) : (↑n) * x = x * ↑n`
  (`Mathlib/Data/Nat/Cast/Commute.lean:51`, namespace Nat, `[NonAssocSemiring α]`).
  Lesson recorded: `mul_comm` is unusable on matrices (no `CommMagma` instance);
  Nat.cast centrality (`Nat.cast_comm`) is the correct tool.

### Integration into the scaffold (done ~15:20 CST, local only, no push)
- File: `~/workspace/alpoge-statements/skolem-mahler-lech/Solution.lean`.
- `mahler_expansion_subseq`: sorry replaced with the v4 proof (statement verbatim
  from the scaffold). Docstring updated: `pow_add` + induction (not `pow_mul`).
- `binom_inversion`: sorry replaced with the v4 proof (statement verbatim; scaffold
  has `{n k}` implicit and `(k.choose j : R)` casts — same terms as v4's explicit
  form, so the proof body pasted unchanged). Docstring marked PROVED.
- `mahler_analytic_of_coeff_div_factorial`: added the missing `[Fact p.Prime]`
  binder (flagged trap: `ℚ_[p]` needs the instance; `strassman_finite` already had it).
  Statement fix only, no math change; still sorry-marked TODO.
- Header comment updated: two lemmas proved, three TODOs remain
  (`mahler_analytic_of_coeff_div_factorial`, `strassman_finite`, assembly
  `skolem_mahler_lech_of_strassman`).
- No `#print axioms` lines left in the real file.

### Integration verification (running, session proc_5c4ba9630248)
- Run 1: `lake env lean` on the full `Solution.lean` → expect exit 0, sorry warnings
  only at the 3 remaining TODO theorems. Log `/tmp/sml_solution.log`.
- Run 2: copy at `/tmp/sml_solution_check.lean` with `#print axioms` appended for
  both proved theorems (in the `SkolemMahlerLech` namespace) → expect standard
  axioms only. Log `/tmp/sml_solution_check.log`.
- Awaiting verdict; do not claim the integrated file is green until these land.

## 2026-12-08 ~16:10 CST — DONE: both lemmas proved, file fully green (exit 0)

### Final verification (two-module test, session proc_7b5e11e5bb72, ~18.6 min wall)
- CHALLENGE EXIT: 0 (only its own sorry warning).
- SOLUTION EXIT: 0 — zero errors. Only 3 sorry warnings, exactly the 3 remaining
  TODO theorems: `mahler_analytic_of_coeff_div_factorial` (:110),
  `strassman_finite` (:150), `skolem_mahler_lech_of_strassman` (:212).
- Both proved theorems depend only on `[propext, Classical.choice, Quot.sound]`
  (standard axioms, NO sorryAx), confirmed by `#print axioms` in the test copy.
- Test setup (the real files' layout, reproduced in /tmp/sml_mod): `Challenge.lean`
  compiled to `Challenge.olean` first, then `Solution.lean` elaborated with
  `LEAN_PATH=/tmp/sml_mod:$LEAN_PATH`. The /tmp copy of Solution.lean was the real
  file + `public import Challenge` + `#print axioms` lines (inert).
- NOTE: /tmp was wiped by a runtime restart between the v4 run and this test
  (all /tmp attempt files/logs gone). The real files in ~/workspace are intact;
  attempt history lives in this STATUS.md. Do not rely on /tmp paths persisting.

### Pre-existing scaffold errors found and fixed (NOT in the two proved lemmas)
1. **`k !` factorial notation (Solution.lean:110)**: parse error, pre-existing —
   the scaffold was never Lean-checked, and `k !` does not parse in this file's
   context (only `open Matrix Finset`). Fixed to `(Nat.factorial k : ℚ_[p])`,
   same term. Now only a sorry warning remains there.
2. **`recSeqList` unknown (Solution.lean:214)**: the assembly theorem references
   `recSeqList`, defined in Challenge.lean — but in Lean 4.35's module system,
   declarations in a `module` file are PRIVATE by default: the public
   `Challenge.olean` was 1,512 bytes vs 45,528 for `Challenge.olean.private`.
   Fix: marked all four Challenge.lean declarations `public`
   (`recStep`, `recSeq`, `recSeqList`, `skolem_mahler_lech` — no statement
   changes, export only) and added `public import Challenge` to Solution.lean.
   Verified by the two-module test above. A bare `lean` probe of the import was
   killed by SIGTERM at ~19.5 min during a loaded-cell period; the re-run
   completed in ~18.6 min.

### Files (local only, no push — parent pushes)
- `~/workspace/alpoge-statements/skolem-mahler-lech/Solution.lean` — both proofs in,
  statements verbatim from the scaffold; `[Fact p.Prime]` added to
  `mahler_analytic_of_coeff_div_factorial`; `public import Challenge` added.
- `~/workspace/alpoge-statements/skolem-mahler-lech/Challenge.lean` — 4× `public`
  markers only, no statement changes.
- `~/workspace/alpoge-statements/skolem-mahler-lech/STATUS.md` — full attempt log.

### Next (not done here)
- The Mahler analyticity criterion (step 3) is next: needs `a k / k ! → 0` (p odd)
  → analytic on `ℤ_[p]`; Mathlib has the Mahler basis but not the criterion.
  Then the Strassman fragment's Taylor-coefficient steps (step 3 of its sketch),
  then assembly. The Strassman fragment statement + proof sketch + `binom_inversion`
  (now proved) are already in Solution.lean.
