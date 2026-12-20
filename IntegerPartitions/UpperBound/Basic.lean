module

public import IntegerPartitions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The elementary upper bound `log p(m) ≤ π √(2m/3)`

The generating-function argument: for `0 ≤ x < 1`,

* `p(m) x^m ≤ ∏_{k=1}^{m} (1 - x^k)⁻¹`, since the right side is a power series in `x` with
  nonnegative coefficients whose coefficient of `x^m` is `p(m)`;
* `log ∏_{k=1}^{N} (1 - x^k)⁻¹ = ∑_k ∑_{j ≥ 1} x^(kj)/j ≤ (π²/6) x/(1 - x)`, from
  `1 - x^j ≥ j x^(j-1) (1 - x)` and `∑ 1/j² = π²/6`;

so that `log p(m) ≤ m t + (π²/6)/(e^t - 1) ≤ m t + π²/(6t)` at `x = e^{-t}`, which is
`π √(2m/3)` at `t = π/√(6m)`. Hence `q(m, n) ≤ p(m) ≤ exp(π √(2m/3))`.

## Main statements

* `Nat.partitionNumber_mul_pow_le_prod`, `Nat.log_prod_inv_one_sub_pow_le`: the two steps.
* `Nat.partitionNumber_le_exp`, `Nat.log_partitionNumber_le`: the bound.
* `Nat.partitionNumberAtMost_le_exp`: the bound for `q(m, n)`.
-/

@[expose] public section

open Finset Real

namespace Nat

theorem partitionNumber_pos (m : ℕ) : 0 < partitionNumber m :=
  Fintype.card_pos

/-- `p(m) x^m ≤ ∏_{k=1}^{m} (1 - x^k)⁻¹` for `0 ≤ x < 1`. -/
theorem partitionNumber_mul_pow_le_prod {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    (partitionNumber m : ℝ) * x ^ m ≤ ∏ k ∈ Icc 1 m, (1 - x ^ k)⁻¹ := by
  sorry

/-- `log ∏_{k=1}^{N} (1 - x^k)⁻¹ ≤ (π²/6) x/(1 - x)` for `0 ≤ x < 1`. -/
theorem log_prod_inv_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    Real.log (∏ k ∈ Icc 1 N, (1 - x ^ k)⁻¹) ≤ π ^ 2 / 6 * (x / (1 - x)) := by
  sorry

/-- **The elementary bound** `p(m) ≤ exp(π √(2m/3))`. -/
theorem partitionNumber_le_exp (m : ℕ) :
    (partitionNumber m : ℝ) ≤ Real.exp (π * √(2 * m / 3)) := by
  sorry

/-- **The elementary bound** `log p(m) ≤ π √(2m/3)`. -/
theorem log_partitionNumber_le (m : ℕ) : Real.log (partitionNumber m) ≤ π * √(2 * m / 3) :=
  (Real.log_le_iff_le_exp (by exact_mod_cast partitionNumber_pos m)).2 (partitionNumber_le_exp m)

/-- `q(m, n) ≤ p(m) ≤ exp(π √(2m/3))`. -/
theorem partitionNumberAtMost_le_exp (m n : ℕ) :
    (partitionNumberAtMost m n : ℝ) ≤ Real.exp (π * √(2 * m / 3)) :=
  le_trans (by exact_mod_cast Finset.card_filter_le _ _) (partitionNumber_le_exp m)

end Nat
