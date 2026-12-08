# Skolem–Mahler–Lech — learning note

Sources: Evan Chen, "A trailer for p-adic analysis, second half: Mahler coefficients"
(blog.evanchen.cc/p-adic-2/, after Schikhof, *Ultrametric Calculus*);
Bell–Burris–Yeats, "On the set of zero coefficients of a function satisfying a linear
differential equation" (arXiv:1105.6078, Thm 1.1 and history);
Tao, "Open question: effective Skolem–Mahler–Lech theorem" (2007);
Wikipedia, "Constant-recursive sequence" and "Skolem problem";
Ouaknine–Worrell et al., "On the p-adic Skolem Problem" (STACS 2026, LIPIcs 364).

## 1. What the theorem says (classical, existential)

Let $(u_k)_{k \ge 0}$ be a sequence of integers satisfying a linear recurrence with
constant coefficients, $u_{n} = a_1 u_{n-1} + \dots + a_d u_{n-d}$ for $n \ge d$.
Then the zero set $\{k : u_k = 0\}$ is a **finite set together with finitely many
arithmetic progressions**. Equivalently, the zero set is eventually periodic.
Skolem proved it over ℚ (1934), Mahler over algebraic numbers, Lech over fields of
characteristic 0. Every known proof uses $p$-adic methods in some form.

## 2. CORRECTION to the triage: the file's `SkolemZeroSet` is OPEN, not known

The Alpöge file's conjunct is not the classical theorem. It is:

```
SkolemZeroSet : ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧
  ∀ p k, recSeqList p.1 p.2 k = 0 ↔
    k ∈ (Z p).1 ∨ ∃ prog ∈ (Z p).2, prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2
```

i.e. a **computable** function returning the exact finite exceptional set and the exact
list of arithmetic progressions. That version is **not a known theorem — it is open**,
because it implies decidability of the Skolem problem:

*Proof of the implication.* Given such a computable `Z`, decide "∃k, u_k = 0" by
computing `Z(c, u0) = (F, APs)` and checking whether `F` and `APs` are both empty.
If some `k` is a zero, the ↔ puts it in `F` (so `F ≠ []`) or in some AP (so
`APs ≠ []`). Conversely, if `F ≠ []` then any of its elements is a zero by the ↔,
and if `(a, d) ∈ APs` then `k = a` satisfies `a ≤ a` and `a % d = a % d`, so it is
a zero. Hence `SkolemZeroSet → SkolemDecidable`. The Skolem problem is famously
open (decidable only for order ≤ 4; NP-hard for integer recurrences). So the file's
computable version cannot be a known theorem. (Conversely, a Skolem oracle plus the
computable periodic part below would compute the decomposition, so the two are
essentially equivalent.)

The triage's error was conflating two different computability facts, which the
literature keeps apart (Wikipedia, "Skolem problem"; "Constant-recursive sequence"):

- **The periodic part IS computable.** There is an algorithm to test whether a
  recurrence has infinitely many zeros and, if so, to construct the decomposition of
  those zeros into periodic subsequences, from the algebraic properties of the
  characteristic roots (root-of-unity relations). That is why "infinitely many zeros"
  is decidable.
- **The finite exceptional set is NOT known to be computable.** "The remaining
  difficult part of the Skolem problem is determining whether the finite set of
  non-repeating zeros is empty or not." Tao (2007): the theorem "comes with an
  ineffective bound – a bound which is provably finite, but which cannot be computed",
  and "all the known proofs use [the finiteness ⇒ boundedness step] at some point".

**Consequence for the attack.** The winnable target is the **existential** SML:
`∃ F, APs, zero set = F ∪ ⋃ APs`, with no computability claim. That is the
classical theorem and it is formalizable in principle. Do NOT ship the file's
`SkolemZeroSet` verbatim — its `Computable Z` is the open problem in disguise.
The scaffold in this directory targets the existential restatement (see
`Challenge.lean`).

## 3. The proof, in my own words

**Step 1 — matrix form (linear algebra).** Write the recurrence with its companion
matrix $A$ (the $d \times d$ matrix with the coefficients in the last row and 1's on
the subdiagonal). Then $u_k = \langle A^k u_0, v\rangle$ where $u_0$ is the vector of
initial values and $v = e_0$ picks out the first coordinate. Nothing analytic yet:
this is just "the state vector evolves by $A$, read off one coordinate".

**Step 2 — pick a prime and a period (finite group theory).** Choose a prime
$p \nmid \det A$. Then $A$ is invertible mod $p$, so $A$ has finite order in the
finite group $GL_d(\mathbb{F}_p)$: there is $T \ge 1$ with $A^T \equiv 1 \pmod p$,
i.e. $A^T = 1 + pB$ for an integer matrix $B$. Fix a residue $r \bmod T$ and look at
the subsequence $f(n) = u_{nT+r}$. The point of the period: $A^{nT} = (A^T)^n =
(1 + pB)^n$, so $p$-adic smallness enters through the binomial theorem.

**Step 3 — Mahler expansion (binomial theorem, pure algebra).** Expand:
$$f(n) = \langle (1+pB)^n A^r u_0, v\rangle
      = \sum_{k=0}^{n} \binom{n}{k} p^k \langle B^k A^r u_0, v\rangle
      = \sum_{k \ge 0} a_k \binom{n}{k}, \quad a_k := p^k \langle B^k A^r u_0, v\rangle.$$
The coefficients satisfy $a_k \in p^k \mathbb{Z}$ — divisible by higher and higher
powers of $p$. This finite sum is the **first lemma** (see §6 / `Solution.lean`):
it is pure algebra, no analysis, no convergence, and it is the only step that
produces the Mahler coefficients. Note the sum is finite for each $n$ (terms
$k > n$ vanish since $\binom{n}{k} = 0$), so no convergence question arises here.

**Step 4 — from Mahler series to analytic function (Mahler's theorem).**
Mahler's theorem says a continuous $f : \mathbb{Z}_p \to \mathbb{Q}_p$ is exactly a
series $\sum a_k \binom{x}{k}$ with $a_k \to 0$ $p$-adically, and $f$ is
**analytic** iff $a_k / k! \to 0$ (Schikhof Thm 54.4). Here $a_k \in p^k\mathbb{Z}$,
so $v_p(a_k) \ge k$, while Legendre gives $v_p(k!) \le k/(p-1)$. Hence
$v_p(a_k/k!) \ge k - k/(p-1) \to \infty$ — **provided $p$ is odd**. (For $p = 2$,
$v_2(k!) = k - s_2(k)$ can be as large as $k-1$, so $v_2(a_k/k!)$ need not tend to
infinity; the proof simply chooses an odd prime $p \nmid \det A$, which always
exists.) So each subsequence $f$ extends to a $p$-adic analytic function on
$\mathbb{Z}_p$.

**Step 5 — Strassman (the only analysis).** Strassman's theorem: a $p$-adic analytic
function on $\mathbb{Z}_p$ is either identically zero or has finitely many zeros.
Apply it to each $f_r$:
- If $f_r \equiv 0$, then $u_k = 0$ for **every** $k \equiv r \pmod T$ — one full
  arithmetic progression.
- If $f_r \not\equiv 0$, it has finitely many zeros in $\mathbb{Z}_p$, hence
  finitely many natural-number zeros — a finite contribution.
Union over the finitely many residues $r \bmod T$: the zero set is finitely many
full APs plus a finite set. ∎

**Where the ineffectivity lives.** Step 5's "finitely many" is where computability
dies: Strassman bounds the *number* of zeros (via the Newton polygon / first
nonzero coefficient) but gives no bound on their *size* as natural numbers, and
finding the first nonzero coefficient is an unbounded search. Deciding the
$f_r \equiv 0$ case, by contrast, is a finite check (the sequence
$b_k = \langle B^k w, v\rangle$ satisfies a linear recurrence of order $\le d$,
so its first $d$ values decide it — Cayley–Hamilton). So: APs computable, finite
set not. That is exactly the split in §2.

## 4. Where Strassman enters, and what is elementary

- **Elementary / algebra:** Steps 1–3 (companion matrix, finite order mod $p$,
  binomial expansion). No analysis, no deep number theory.
- **One analysis input:** Mahler's theorem (continuity ↔ Mahler series) and the
  analyticity criterion $a_k/k! \to 0$. Both are standard $p$-adic analysis.
- **One analysis input:** Strassman's theorem. This is the entire analytic content
  of SML; everything else is algebra around it.
- **Not needed for SML itself:** Baker's theorem on linear forms in logarithms,
  S-unit theory, Bilu–Hanrot–Voutier, or any effective Diophantine approximation.
  Those belong to *effective* SML, to positivity/decidability
  (SkolemPositivity's Ouaknine–Worrell route), and to the other Alpöge files
  (EffectiveRoth/Ridout/Subspace, FourTermEquation). The triage correctly lists
  Baker as missing for those files; for SML the missing pieces are smaller:
  Strassman + the Mahler analyticity criterion, both bounded lemmas, not theories.

## 5. Ingredient scan (Mathlib rev `0653561…`, checked by source in the erdos-514 checkout)

| Ingredient | Verdict | Evidence |
|---|---|---|
| Companion matrix | **MISSING** (buildable locally) | No `compMatrix`/`Companion` anywhere in Mathlib (`grep -rn compMatrix` = 0 hits). ~30-line local definition + "first component of $A^k u_0$ is $u_k$" + charpoly fact. Not a blocker. |
| Mahler basis / Mahler series on ℤ_p | **EXISTS** | `Mathlib/NumberTheory/Padics/MahlerBasis.lean`: `mahler k` (binomial basis, :103), `mahlerSeries` (:280), `hasSum_mahler` (:339, every continuous $f$ is a Mahler series of its forward differences), `mahlerEquiv` (:357, isometric linear equiv $C(\mathbb{Z}_p,E) \simeq C_0(\mathbb{N},E)$). Continuity side is done. |
| Analyticity criterion ($a_k/k! \to 0$ ⟺ analytic) | **MISSING** | No such statement in `MahlerBasis.lean` or `AmiceTransform.lean` (grep `nalytic` there = 0 hits). General `AnalyticOn`/`HasFPowerSeriesOnBall` API exists for normed fields (so ℚ_p qualifies in principle), but the Mahler-series criterion must be built. |
| Strassman's theorem | **MISSING** (the critical gap) | `grep -ri strassman` over all of Mathlib = 0 hits, both spellings. No Newton-polygon zero count either. Must be built from scratch (power-series form: a convergent $\sum c_n x^n$ on the closed unit disc with $c_n \to 0$ has finitely many zeros unless identically zero). |
| Isolated zeros of analytic functions | **EXISTS** (general) | `Mathlib/Analysis/Analytic/IsolatedZeros.lean` works over any `NontriviallyNormedField` — usable as a tool, but it is not Strassman (it needs an accumulation point; Strassman's content is the *finiteness on the compact disc* via the Newton polygon). |
| $v_p(n!)$ (Legendre) | **EXISTS** | `Nat.factorization_factorial`, `Mathlib/Data/Nat/Choose/Factorization.lean:42`. |
| Finite order of a matrix mod $p$ | **DERIVABLE** (no named lemma) | `Matrix (Fin d) (Fin d) (ZMod p)` is a `Fintype`; $A \bmod p$ invertible iff $p \nmid \det A$; pigeonhole on powers gives $T$. Small assembly, no new theory. |
| $p$-adic integers/numbers, $p$-adic valuation | **EXISTS** | `Mathlib/NumberTheory/Padics/PadicIntegers.lean`, `PadicNumbers.lean`, `PadicVal/`; `ℤ_[p]`, `ℚ_[p]` notation. |

**Bottom line of the scan.** The continuity/Mahler half of the proof is already in
Mathlib; the analytic half is not. The build is: (1) companion matrix (local),
(2) Mahler expansion lemma (first lemma, pure algebra), (3) analyticity criterion,
(4) Strassman, (5) assembly. Steps (3)–(4) are the real work; neither needs a new
theory, but Strassman is a genuine $p$-adic analysis formalization (Newton polygon
+ Weierstrass preparation in miniature).

## 6. The shippable target (restated) and the first lemma

**Target theorem** (`Challenge.lean`): the existential SML, in the file's
`recSeqList` language, with no computability claim:

```lean
theorem skolem_mahler_lech (c u0 : List ℤ) :
    ∃ (F : List ℕ) (APs : List (ℕ × ℕ)), ∀ k : ℕ,
      recSeqList c u0 k = 0 ↔
        k ∈ F ∨ ∃ p ∈ APs, p.1 ≤ k ∧ k % p.2 = p.1 % p.2
```

**First lemma** (`Solution.lean`, `mahler_expansion_subseq`): the Mahler expansion
of a matrix-power subsequence — the exact statement is in `Solution.lean`. It is
pure algebra (binomial theorem + linearity of the dot product), needs only the
companion-matrix-free matrix setup, and is the smallest self-contained piece Lean
can certify now. Its coefficients visibly lie in $p^k\mathbb{Z}$, which is exactly
the input Step 4 needs.

**Single hardest step.** Strassman's theorem for $p$-adic analytic functions on
$\mathbb{Z}_p$ (step 4 of the build): it is absent from Mathlib, it is the only
piece that is analysis rather than algebra, and everything downstream (the
finiteness of the exceptional set) depends on it. The analyticity criterion is
second; both are bounded lemmas, not missing theories — which is why this lane
stays first.
