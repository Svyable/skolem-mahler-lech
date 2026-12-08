/-
  Solution skeleton — Skolem–Mahler–Lech (existential form).

  Nothing here is proved yet: every lemma is a sorry-marked TODO. The order is
  the build order (LEARN.md §5). The FIRST LEMMA is `mahler_expansion_subseq`:
  pure algebra (binomial theorem + linearity of the dot product), the smallest
  self-contained piece Lean can certify now. It needs no companion matrix, no
  p-adic analysis, and no new Mathlib theory — only `Commute.add_pow`,
  `smul_pow`, and bilinearity of `Matrix.dotProduct`.
-/
module

public import Mathlib
public import Challenge

open Matrix Finset

namespace SkolemMahlerLech

/-- FIRST LEMMA (step 2 of the build; SML step 3 in LEARN.md §3).
    Mahler expansion of a matrix-power subsequence.

    If `A ^ T = 1 + (p : ℤ) • B`, then the subsequence `n ↦ ⟪A ^ (n * T + r) *ᵥ u₀, v⟫`
    is a finite binomial (Mahler) sum whose k-th coefficient is visibly divisible
    by `p ^ k`:

      ⟪A ^ (n*T+r) *ᵥ u₀, v⟫ = ∑_{k=0}^{n} (n.choose k) * p ^ k * ⟪B ^ k *ᵥ (A ^ r *ᵥ u₀), v⟫

    Proof idea (routine assembly of existing Mathlib lemmas):
    `A ^ (n * T + r) = (A ^ T) ^ n * A ^ r` by `pow_add` / `pow_mul`;
    `(1 + (p : ℤ) • B) ^ n = ∑ k, (n.choose k : ℤ) • ((p : ℤ) • B) ^ k` by
    `Commute.add_pow` (1 commutes with everything); `((p : ℤ) • B) ^ k =
    (p : ℤ) ^ k • B ^ k` by `smul_pow`; then distribute `*ᵥ` over the sum and
    `dotProduct` over the sum (`Matrix.sum_mulVec`, `Matrix.dotProduct` bilinear).
    The coefficient `a k := (p : ℤ) ^ k * ⟪B ^ k *ᵥ (A ^ r *ᵥ u₀), v⟫` satisfies
    `(p : ℤ) ^ k ∣ a k` by definition — exactly the input the analyticity
    criterion (next lemma) needs. -/
theorem mahler_expansion_subseq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)
    (u₀ v : Fin d → ℤ) (p T r : ℕ) (hT : A ^ T = 1 + (p : ℤ) • B) (n : ℕ) :
    dotProduct (A ^ (n * T + r) *ᵥ u₀) v
      = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * (p : ℤ) ^ k *
            dotProduct (B ^ k *ᵥ (A ^ r *ᵥ u₀)) v := by
  sorry

/-- TODO (step 3 of the build): Mahler analyticity criterion. MISSING in Mathlib.
    A Mahler series `x ↦ ∑ a k * (x.choose k)` on `ℤ_[p]` with
    `a k / k ! → 0` p-adically defines an analytic function on `ℤ_[p]`.
    (Schikhof, Ultrametric Calculus, Thm 54.4.) The criterion is what turns the
    coefficients of `mahler_expansion_subseq` — which lie in `p ^ k • ℤ` — into
    analyticity, using Legendre's formula `Nat.factorization_factorial` and the
    choice of an ODD prime `p` (for `p = 2`, `v₂ (k !)` can be as large as
    `k - 1`, so `a k / k !` need not tend to 0; see LEARN.md §3 step 4). -/
theorem mahler_analytic_of_coeff_div_factorial {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (a : ℕ → ℚ_[p]) (ha : Filter.Tendsto (fun k => a k / (k ! : ℚ_[p])) Filter.atTop (nhds 0)) :
    True := by
  sorry

/-- TODO (step 4 of the build, the HARDEST step): Strassman's theorem. MISSING
    in Mathlib (zero hits for either spelling). A `p`-adic analytic function on
    `ℤ_[p]` is either identically zero or has finitely many zeros. The standard
    proof is via the Newton polygon / Weierstrass preparation for power series
    on the closed unit disc. This is the only piece of the build that is analysis
    rather than algebra. -/
theorem strassman {p : ℕ} (f : ℤ_[p] → ℚ_[p]) (hf : True) :
    (∀ x, f x = 0) ∨ (Set.Finite {x | f x = 0}) := by
  sorry

/-- TODO (step 5 of the build): assembly. Combine the companion-matrix form
    (Step 1: `u k = ⟪A ^ k *ᵥ u₀, e₀⟫`, companion matrix defined locally since
    Mathlib has none), the finite-order period `T` with `A ^ T = 1 + p • B`,
    `mahler_expansion_subseq`, the analyticity criterion, and Strassman, to get
    the existential decomposition for each residue class `r mod T`. -/
theorem skolem_mahler_lech_of_strassman (c u0 : List ℤ) :
    ∃ (F : List ℕ) (APs : List (ℕ × ℕ)), ∀ k : ℕ,
      recSeqList c u0 k = 0 ↔
        k ∈ F ∨ ∃ p ∈ APs, p.1 ≤ k ∧ k % p.2 = p.1 % p.2 := by
  sorry

end SkolemMahlerLech
