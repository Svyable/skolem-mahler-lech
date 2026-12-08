/-
  Challenge — Skolem–Mahler–Lech (existential restatement).

  This is a RESTATEMENT of the Alpöge file's `SkolemZeroSet` conjunct, and the
  difference matters (see LEARN.md §2): the file demands a COMPUTABLE function
  returning the exact finite set and arithmetic progressions. That version implies
  decidability of the Skolem problem, which is famously open — so it is NOT a
  known theorem and must not be shipped as stated. The classical theorem is the
  existential version below: the zero set IS a finite set plus finitely many
  arithmetic progressions, with no computability claim. That is the shippable
  target.

  The sequence definitions are copied verbatim from the Alpöge file
  (`SkolemProblem.lean`): `recSeqList c u0 k` is the k-th term of the integer
  recurrence with coefficient list `c` and initial-value list `u0`. An
  arithmetic progression is a pair `(a, d)` meaning
  `{k : a ≤ k ∧ k ≡ a (mod d)}`, the file's convention.
-/
module

public import Mathlib

namespace SkolemMahlerLech

/-- One companion step of the recurrence state vector. -/
public def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

/-- The k-th term of the recurrence, read off the first component of the
    iterated state vector. -/
public def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

/-- The k-th term of the integer linear recurrence with coefficient list `c`
    and initial-value list `u0`. -/
public def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

/-- Skolem–Mahler–Lech (existential form). The zero set of an integer linear
    recurrence is a finite set together with finitely many arithmetic
    progressions. Classical theorem: Skolem (1934) over ℚ, Mahler over algebraic
    numbers, Lech over fields of characteristic 0. No computability claim:
    the finite exceptional set is not known to be computable (that would decide
    the Skolem problem, which is open). -/
public theorem skolem_mahler_lech (c u0 : List ℤ) :
    ∃ (F : List ℕ) (APs : List (ℕ × ℕ)), ∀ k : ℕ,
      recSeqList c u0 k = 0 ↔
        k ∈ F ∨ ∃ p ∈ APs, p.1 ≤ k ∧ k % p.2 = p.1 % p.2 := by
  sorry

end SkolemMahlerLech
