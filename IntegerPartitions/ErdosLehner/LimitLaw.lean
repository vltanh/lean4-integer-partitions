module

public import IntegerPartitions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Erdős-Lehner: the number of parts of a random partition

With `C = π √(2/3)` and `n = C⁻¹ √m log m + x √m`,

`q(m, n) / p(m) → exp(-(2/C) e^{-C x/2})` as `m → ∞`

(Erdős and Lehner, 1941, Theorem 1.1). The limit is a distribution function in `x` (Gumbel's), so
the number of parts of a uniformly random partition of `m`, centred at `C⁻¹ √m log m` and scaled
by `√m`, converges in law. In terms of `m`, `C⁻¹ = √6/(2π)`, `2/C = √6/π` and `C/2 = π/√6`.

The number of parts `n` is an integer: the statement holds along any `n(m)` with
`(n(m) - C⁻¹ √m log m)/√m → x` (`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`), in
particular for the integer part of `C⁻¹ √m log m + x √m`
(`Nat.tendsto_partitionNumberAtMost_floor_div_partitionNumber`).

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Theorem 1.1.
-/

@[expose] public section

open Filter Real Topology

namespace Nat

/-- **Erdős-Lehner, Theorem 1.1**: with `C = π √(2/3)`, if `(n(m) - C⁻¹ √m log m)/√m → x` then
`q(m, n(m)) / p(m) → exp(-(2/C) e^{-C x/2})`. -/
theorem tendsto_partitionNumberAtMost_div_partitionNumber {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (π * √(2 / 3))⁻¹ * √m * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m ↦ (partitionNumberAtMost m (k m) : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  sorry

/-- **Erdős-Lehner, Theorem 1.1**, at `n = ⌊C⁻¹ √m log m + x √m⌋`, `C = π √(2/3)`:
`q(m, n) / p(m) → exp(-(2/C) e^{-C x/2})`. -/
theorem tendsto_partitionNumberAtMost_floor_div_partitionNumber (x : ℝ) :
    Tendsto (fun m : ℕ ↦ (partitionNumberAtMost m
        ⌊(π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m⌋₊ : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  sorry

end Nat
