/-
  Solution skeleton — Skolem–Mahler–Lech (existential form).

  PROVED (Lean-checked, standard axioms only): `mahler_expansion_subseq` and
  `binom_inversion`. The remaining lemmas are sorry-marked TODOs. The order is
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
    `A ^ (n * T + r) = (A ^ T) ^ n * A ^ r` by `pow_add` and induction on `n`;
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
  have hdot : ∀ (f : ℕ → Fin d → ℤ) (s : Finset ℕ),
      dotProduct (∑ k ∈ s, f k) v = ∑ k ∈ s, dotProduct (f k) v := by
    intro f s
    induction s using Finset.induction with
    | empty =>
      simp [dotProduct]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_dotProduct, Finset.sum_insert ha, ih]
  have hpow : A ^ (n * T + r) = (A ^ T) ^ n * A ^ r := by
    have key : ∀ m : ℕ, A ^ (m * T) = (A ^ T) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show (m + 1) * T = m * T + T by ring, pow_add, ih, pow_succ]
    rw [pow_add, key]
  have hcast : ∀ (M : Matrix (Fin d) (Fin d) ℤ) (m : ℕ),
      M * ((m : ℕ) : Matrix (Fin d) (Fin d) ℤ) = ((m : ℤ)) • M := by
    intro M m
    rw [natCast_zsmul, (Nat.cast_comm m M).symm, nsmul_eq_mul]
  have hexp : (1 + (p : ℤ) • B) ^ n
      = ∑ k ∈ Finset.range (n + 1), (↑(n.choose k) : ℤ) • ((p : ℤ) ^ k • B ^ k) := by
    have hrefl : ∑ m ∈ Finset.range (n + 1),
        ((p : ℤ) • B) ^ (n - m) * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ)
        = ∑ m ∈ Finset.range (n + 1),
          ((p : ℤ) • B) ^ m * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ) := by
      have h1 : ∀ m ∈ Finset.range (n + 1),
          ((p : ℤ) • B) ^ (n - m) * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ)
            = ((p : ℤ) • B) ^ (n - m) * ((n.choose (n - m) : ℕ) : Matrix (Fin d) (Fin d) ℤ) := by
        intro m hm
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      calc ∑ m ∈ Finset.range (n + 1),
            ((p : ℤ) • B) ^ (n - m) * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ)
          = ∑ m ∈ Finset.range (n + 1),
            ((p : ℤ) • B) ^ (n - m) * ((n.choose (n - m) : ℕ) : Matrix (Fin d) (Fin d) ℤ) :=
            Finset.sum_congr rfl h1
        _ = ∑ m ∈ Finset.range (n + 1),
            ((p : ℤ) • B) ^ m * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ) := by
            have hr := Finset.sum_range_reflect
              (fun j => ((p : ℤ) • B) ^ j * ((n.choose j : ℕ) : Matrix (Fin d) (Fin d) ℤ)) (n + 1)
            simp only [Nat.add_sub_cancel] at hr
            exact hr
    calc (1 + (p : ℤ) • B) ^ n
        = ∑ m ∈ Finset.range (n + 1), ((p : ℤ) • B) ^ (n - m) * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ) := by
          rw [Commute.add_pow (Commute.one_left _)]
          simp only [one_pow, one_mul]
      _ = ∑ m ∈ Finset.range (n + 1), ((p : ℤ) • B) ^ m * ((n.choose m : ℕ) : Matrix (Fin d) (Fin d) ℤ) := hrefl
      _ = ∑ k ∈ Finset.range (n + 1), (↑(n.choose k) : ℤ) • ((p : ℤ) ^ k • B ^ k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [smul_pow, hcast]
  rw [hpow, hT, hexp, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec, hdot]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul, mul_assoc]

/-- TODO (step 3 of the build): Mahler analyticity criterion. MISSING in Mathlib.
    A Mahler series `x ↦ ∑ a k * (x.choose k)` on `ℤ_[p]` with
    `a k / k ! → 0` p-adically defines an analytic function on `ℤ_[p]`.
    (Schikhof, Ultrametric Calculus, Thm 54.4.) The criterion is what turns the
    coefficients of `mahler_expansion_subseq` — which lie in `p ^ k • ℤ` — into
    analyticity, using Legendre's formula `Nat.factorization_factorial` and the
    choice of an ODD prime `p` (for `p = 2`, `v₂ (k !)` can be as large as
    `k - 1`, so `a k / k !` need not tend to 0; see LEARN.md §3 step 4). -/
theorem mahler_analytic_of_coeff_div_factorial {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : 2 < p)
    (a : ℕ → ℚ_[p]) (ha : Filter.Tendsto (fun k => a k / (Nat.factorial k : ℚ_[p])) Filter.atTop (nhds 0)) :
    True := by
  sorry

/-- FRAGMENT (step 4 of the build, the HARDEST step): Strassman's theorem,
    Newton-polygon-free form. MISSING in Mathlib (zero hits for either
    spelling). A power series `∑ cₙ xⁿ` with `cₙ → 0` — i.e. an analytic
    function on the closed unit disc of `ℚ_[p]` — is either identically zero
    on the disc or has finitely many zeros there. This is exactly what SML
    needs (finiteness only; no zero-count bound, no Weierstrass preparation).

    Why the naive "isolated zeros + compactness" proof does NOT work as
    stated: `ℤ_[p]` is totally disconnected, so the closed ball is not
    preconnected and Mathlib's global identity theorem
    (`AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected`) does
    not apply. The genuinely `p`-adic ingredient is the LOCAL-TO-GLOBAL
    IDENTITY (step 3 below): a power series vanishing in a neighborhood of
    ANY point of the disc vanishes identically, because the Taylor
    coefficients at that point determine the global coefficients by binomial
    inversion. That replaces connectedness.

    Proof sketch (complete):
    (1) Taylor expansion at `z₀` (‖z₀‖ ≤ 1): `f (z₀ + h) = ∑' j, t j * h ^ j`
    with `t j = ∑' k ≥ j, c k * (k.choose j) * z₀ ^ (k - j)`; both series
    converge since `‖c k‖ → 0` and binomial coefficients / powers of `z₀`
    have norm ≤ 1 (ultrametric double-sum swap).
    (2) Local dichotomy (Mathlib, exists):
    `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` — at each zero
    `z₀`, either `f ≡ 0` in a neighborhood of `z₀` or `z₀` is isolated in
    the zero set.
    (3) Local-to-global identity: if `f ≡ 0` near `z₀` then all `t j = 0`
    (via `HasFPowerSeriesAt.locally_zero_iff`), and binomial inversion
    (`binom_inversion` below) gives
    `c n = ∑' j ≥ n, t j * (j.choose n) * (-z₀) ^ (j - n) = 0` for all `n`,
    so `f ≡ 0` on the whole disc. Hence, unless `f ≡ 0` globally, every
    zero is isolated.
    (4) The zero set is closed in the compact closed ball (`f` continuous;
    `ProperSpace ℚ_[p]` gives compactness of closed balls) and discrete
    (step 3) — hence finite. -/
theorem strassman_finite {p : ℕ} [Fact p.Prime] (c : ℕ → ℚ_[p])
    (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (f : ℚ_[p] → ℚ_[p]) (hf : ∀ x, ‖x‖ ≤ 1 → f x = ∑' n, c n * x ^ n) :
    (∀ x, ‖x‖ ≤ 1 → f x = 0) ∨ (Set.Finite {x | ‖x‖ ≤ 1 ∧ f x = 0}) := by
  sorry

/-- PROVED. SMALLEST PIECE of the Strassman fragment: the finite binomial inversion
    identity that makes the local-to-global identity (step 3 above) work.
    Pure algebra over any commutative ring; no analysis, no `p`-adics.
    Proof idea: `(k.choose j) * (j.choose n) = (k.choose n) * ((k-n).choose (j-n))`,
    then reindex `i = j - n` and apply the binomial theorem to
    `(z + (-z)) ^ (k - n) = 0 ^ (k - n)`. -/
theorem binom_inversion {R : Type*} [CommRing R] (z : R) {n k : ℕ} (h : n ≤ k) :
    ∑ j ∈ Finset.Icc n k, (k.choose j : R) * (j.choose n : R) * z ^ (k - j) * (-z) ^ (j - n)
      = if k = n then 1 else 0 := by
  have e1 : ∀ j ∈ Finset.Icc n k,
      (↑(k.choose j) : R) * ↑(j.choose n)
        = ↑(k.choose n) * ↑((k - n).choose (j - n)) := by
    intro j hj
    have hjn : n ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hjn]
  have hterm : ∀ j ∈ Finset.Icc n k,
      (↑(k.choose j) : R) * ↑(j.choose n) * z ^ (k - j) * (-z) ^ (j - n)
        = ↑(k.choose n) * (↑((k - n).choose (j - n)) * z ^ (k - n - (j - n)) * (-z) ^ (j - n)) := by
    intro j hj
    have hjn : n ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [e1 j hj]
    have hexp1 : k - j = k - n - (j - n) := by omega
    rw [hexp1]
    ring
  have hIcc : Finset.Icc n k = Finset.Ico n (k + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hconv : ∀ (f : ℕ → R), ∑ j ∈ Finset.Icc n k, f j
      = ∑ i ∈ Finset.range (k + 1 - n), f (n + i) := by
    intro f
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hadd : (z + -z) ^ (k - n) = ∑ i ∈ Finset.range (k - n + 1),
      ↑((k - n).choose i) * z ^ (k - n - i) * (-z) ^ i := by
    rw [show z + -z = -z + z by ring, Commute.add_pow (Commute.all (-z) z)]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    hconv (fun j => ↑((k - n).choose (j - n)) * z ^ (k - n - (j - n)) * (-z) ^ (j - n))]
  rw [show k + 1 - n = (k - n) + 1 by omega]
  simp only [Nat.add_sub_cancel_left]
  rw [← hadd]
  by_cases hkn : k = n
  · subst hkn
    simp
  · have hne : k - n ≠ 0 := by omega
    rw [show z + -z = 0 by ring, zero_pow hne, mul_zero]
    simp [hkn]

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
