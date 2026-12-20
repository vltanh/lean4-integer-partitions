module

public import IntegerPartitions.Basic
public import IntegerPartitions.HardyRamanujan.GenFun
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The Hardy-Ramanujan asymptotic formula

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞` (Hardy and Ramanujan, 1918, formula (1.41)).

## Main statements

* `Nat.hasSum_partitionNumber_mul_pow`: the generating function
  `∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹` for `0 ≤ x < 1`.
* `Nat.isEquivalent_tsum_partitionNumber_mul_exp`: its behaviour at `x = e^{-t}`, `t → 0+`:
  `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))`, from the modular transformation of Dedekind's eta
  function.
* `Nat.isEquivalent_partitionNumber`: the Hardy-Ramanujan formula.

## References

* G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math.
  Soc. (2) 17 (1918), 75-115.
-/

@[expose] public section

open Filter Real Asymptotics Topology

namespace Nat

/-- The generating function of the partition numbers on `[0, 1)`:
`∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹`. -/
theorem hasSum_partitionNumber_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m ↦ (partitionNumber m : ℝ) * x ^ m) (∏' k : ℕ, (1 - x ^ (k + 1))⁻¹) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  rw [(HardyRamanujan.hasProd_genFun hx).tprod_eq]
  exact HardyRamanujan.hasSum_genFun hx

/-- The generating function near `x = 1`: `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))` as
`t → 0+`. -/
theorem isEquivalent_tsum_partitionNumber_mul_exp :
    (fun t : ℝ ↦ ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t))) ~[𝓝[>] 0]
      fun t ↦ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  sorry

/-- **The Hardy-Ramanujan formula**: `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`. -/
theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) := by
  sorry

end Nat
