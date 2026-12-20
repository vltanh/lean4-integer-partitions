module

public import IntegerPartitions.Basic
public import IntegerPartitions.ErdosLehner.SieveSums
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Erdős-Lehner: the number of parts of a random partition

With `C = π √(2/3)` and `n = C⁻¹ √m log m + x √m`,

`q(m, n) / p(m) → exp(-(2/C) e^{-C x/2})` as `m → ∞`

(Erdős and Lehner, 1941, Theorem 1.1). The limit is a distribution function in `x` (Gumbel's), so
the number of parts of a uniformly random partition of `m`, centred at `C⁻¹ √m log m` and scaled
by `√m`, converges in law. Here `C⁻¹ = √6/(2π)`, `2/C = √6/π` and `C/2 = π/√6`.

The number of parts `n` is an integer: the statement holds along any `n(m)` with
`(n(m) - C⁻¹ √m log m)/√m → x` (`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`), in
particular for the integer part of `C⁻¹ √m log m + x √m`
(`Nat.tendsto_partitionNumberAtMost_floor_div_partitionNumber`).

The proof is that of Erdős and Lehner (§2): the sieve over the distinct parts larger than `n`
with Bonferroni's inequalities (`ErdosLehner/Sieve.lean`, `ErdosLehner/Bonferroni.lean`), the
sieve sums estimated with the Hardy-Ramanujan formula (`ErdosLehner/Ratio.lean`,
`ErdosLehner/SieveSums.lean`), and the exponential series.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Theorem 1.1.
-/

@[expose] public section

open Filter Real Topology

namespace Nat

/-- The sieve, divided by `p(m)`: `q(m, n)/p(m) ≤ ∑_{r ≤ 2ν} (-1)^r S'_r/p(m)`. -/
private theorem div_le_sieve (m n ν : ℕ) :
    (partitionNumberAtMost m n : ℝ) / partitionNumber m ≤
      ∑ r ∈ Finset.range (2 * ν + 1),
        (-1) ^ r * ((LimitLaw.sieveSum m n r : ℝ) / partitionNumber m) := by
  have h : ((partitionNumberAtMost m n : ℤ) : ℝ) ≤
      ((∑ r ∈ Finset.range (2 * ν + 1), (-1) ^ r * (LimitLaw.sieveSum m n r : ℤ) : ℤ) : ℝ) :=
    Int.cast_le.2 (LimitLaw.partitionNumberAtMost_le_sieve m n ν)
  push_cast at h
  have hp : (0 : ℝ) < partitionNumber m := by exact_mod_cast partitionNumber_pos m
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hp.le

/-- The sieve, divided by `p(m)`: `∑_{r ≤ 2ν+1} (-1)^r S'_r/p(m) ≤ q(m, n)/p(m)`. -/
private theorem sieve_le_div (m n ν : ℕ) :
    ∑ r ∈ Finset.range (2 * ν + 2),
        (-1) ^ r * ((LimitLaw.sieveSum m n r : ℝ) / partitionNumber m) ≤
      (partitionNumberAtMost m n : ℝ) / partitionNumber m := by
  have h : ((∑ r ∈ Finset.range (2 * ν + 2), (-1) ^ r * (LimitLaw.sieveSum m n r : ℤ) : ℤ) : ℝ) ≤
      ((partitionNumberAtMost m n : ℤ) : ℝ) :=
    Int.cast_le.2 (LimitLaw.sieve_le_partitionNumberAtMost m n ν)
  push_cast at h
  have hp : (0 : ℝ) < partitionNumber m := by exact_mod_cast partitionNumber_pos m
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hp.le

/-- **Erdős-Lehner, Theorem 1.1**: with `C = π √(2/3)`, if `(n(m) - C⁻¹ √m log m)/√m → x` then
`q(m, n(m)) / p(m) → exp(-(2/C) e^{-C x/2})`.

The proof is that of Erdős and Lehner (§2). The partitions of `m` into at most `n` parts are, by
conjugation, those whose parts are at most `n`, that is, which contain none of the integers in
`(n, m]` as a part; a partition containing a set `T` of distinct parts corresponds to a partition of
`m - ∑ T` (their footnote 2). Bonferroni's inequalities, which they cite from Landau as the
principle of Bruns' method and which are proved here by the standard argument
(`Finset.bonferroni_even`, `Finset.bonferroni_odd`), give their (2.1)-(2.2):
`∑_{r ≤ 2ν+1} (-1)^r S_r ≤ q(m, n)/p(m) ≤ ∑_{r ≤ 2ν} (-1)^r S_r`. Each `S_r` tends to
`λ^r/r!`, `λ = (2/C) e^{-Cx/2}` (their (2.3)-(2.5), `Nat.LimitLaw.tendsto_sieveSum_div`), so the
two bounds tend to partial sums of `∑ (-λ)^r/r! = e^{-λ}`, which are as close to `e^{-λ}` as
wanted once `ν` is large.

Departure from the source: in the estimate of `S₁` (and of every `S_r`) Erdős and Lehner split
the sum at `r ≤ n^{3/4}`, where the expansion `√(n - k - r) ≈ √n - (k + r)/(2√n)` has an error
`O((k + r)²/n^{3/2})` that is not `o(1)`, so that their termwise approximation of `Σ₁` fails near
the split (their conclusion on the sum holds, the terms there being exponentially small). The
split is at `⌈√m log² m⌉` instead, where that error is `O(log⁴ m/√m)`; past the split the terms
are bounded as in their `Σ₂`, by (1.1) for every term (`Nat.LimitLaw.exists_ratio_le`). -/
theorem tendsto_partitionNumberAtMost_div_partitionNumber {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (π * √(2 / 3))⁻¹ * √m * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m ↦ (partitionNumberAtMost m (k m) : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  set lam := 2 / LimitLaw.C * Real.exp (-LimitLaw.C * x / 2) with hlam
  have htarget : Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)) =
      Real.exp (-lam) := by
    rw [hlam, LimitLaw.C, neg_mul]
  rw [htarget]
  have hS := LimitLaw.tendsto_sieveSum_div (k := k) (x := x) hk
  set L : ℕ → ℕ → ℝ := fun J m ↦
    ∑ r ∈ Finset.range J, (-1) ^ r * ((LimitLaw.sieveSum m (k m) r : ℝ) / partitionNumber m)
  set a : ℕ → ℝ := fun J ↦ ∑ r ∈ Finset.range J, (-1) ^ r * (lam ^ r / r !)
  have hL : ∀ J, Tendsto (L J) atTop (𝓝 (a J)) := fun J ↦
    tendsto_finsetSum _ fun r _ ↦ (hS r).const_mul _
  have ha : Tendsto a atTop (𝓝 (Real.exp (-lam))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-lam)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.tendsto_sum_nat.congr fun J ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_pow, mul_div_assoc]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (lt_mem_nhds hb))
    have hb' : b < a (2 * N + 2) := hN _ (by omega)
    filter_upwards [(hL (2 * N + 2)).eventually (lt_mem_nhds hb')] with m hm
    exact hm.trans_le (sieve_le_div m (k m) N)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hb))
    have hb' : a (2 * N + 1) < b := hN _ (by omega)
    filter_upwards [(hL (2 * N + 1)).eventually (gt_mem_nhds hb')] with m hm
    exact (div_le_sieve m (k m) N).trans_lt hm

/-- **Erdős-Lehner, Theorem 1.1**, at `n = ⌊C⁻¹ √m log m + x √m⌋`, `C = π √(2/3)`:
`q(m, n) / p(m) → exp(-(2/C) e^{-C x/2})`. Once `C⁻¹ √m log m + x √m ≥ 0`, the integer part lies
within `1` below it, so that `(n - C⁻¹ √m log m)/√m` lies between `x - 1/√m` and `x`. -/
theorem tendsto_partitionNumberAtMost_floor_div_partitionNumber (x : ℝ) :
    Tendsto (fun m : ℕ ↦ (partitionNumberAtMost m
        ⌊(π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m⌋₊ : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  refine tendsto_partitionNumberAtMost_div_partitionNumber
    (k := fun m : ℕ ↦ ⌊(π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m⌋₊) ?_
  have hinv : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : Tendsto (fun m : ℕ ↦ x - (√(m : ℝ))⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hinv
  have hL : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCinv : 0 < (π * √(2 / 3))⁻¹ := inv_pos.2 (mul_pos pi_pos (Real.sqrt_pos.2 (by norm_num)))
  have hpos : ∀ᶠ m : ℕ in atTop, 0 ≤ (π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m := by
    filter_upwards [hL.eventually (eventually_ge_atTop (|x| / (π * √(2 / 3))⁻¹))] with m hm
    have h1 : |x| ≤ (π * √(2 / 3))⁻¹ * Real.log m := by rwa [div_le_iff₀ hCinv, mul_comm] at hm
    have h2 : -|x| ≤ x := neg_abs_le x
    have hs := Real.sqrt_nonneg (m : ℝ)
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos, eventually_gt_atTop 0] with m hv hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have h := Nat.lt_floor_add_one ((π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m)
    rw [le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne']
    linarith
  · filter_upwards [hpos, eventually_gt_atTop 0] with m hv hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have h := Nat.floor_le hv
    rw [div_le_iff₀ hs]
    linarith

end Nat
