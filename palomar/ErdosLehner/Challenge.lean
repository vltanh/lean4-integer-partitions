module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Int

/-!
# Challenge: the theorems of Erdős and Lehner on the number of parts

The number `q(m, n)` of partitions of `m` into at most `n` parts, for few parts and for the typical
number of parts, after

* [EL] P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a
  positive integer*, Duke Math. J. 8 (1941), 335-345: Theorem 1.1 (§§1-3) and Theorem 4.1 (§4);
* [C] E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6: Comment 5, the count of the compositions
  with a repeated part that the proof of [EL, Theorem 4.1] needs.

## Conventions

* A partition of `m` is Mathlib's `Nat.Partition m`; `Nat.partitionNumber m = p(m)` is the number
  of them, and `Nat.partitionNumberAtMost m n = q(m, n)` the number of those with at most `n`
  parts.
* `(m - 1).choose (n - 1)` is the binomial coefficient `C(m - 1, n - 1)`, the number of
  compositions of `m` into `n` positive parts, and `n !` the factorial.
* `C = π √(2/3)`; `⌊x⌋₊` is the integer part of `x ≥ 0`.

## Statements

* `erdosLehner_fewParts` ([EL, Theorem 4.1], with the uniformity of its main text):
  `q(m, n) ~ C(m - 1, n - 1)/n!` uniformly for `n = o(m^(1/3))`: for every `ε > 0` there are
  `δ > 0` and `M` such that `|q(m, n) / (C(m - 1, n - 1)/n!) - 1| ≤ ε` for `m ≥ M`, `n ≥ 1` and
  `n³ ≤ δ m`. `isEquivalent_partitionNumberAtMost_choose`: the same along a sequence `n(m)`.
* `tendsto_partitionNumberAtMost_div_partitionNumber` ([EL, Theorem 1.1]): if
  `(n(m) - C⁻¹ √m log m)/√m → x`, then `q(m, n(m))/p(m) → exp(-(2/C) e^{-C x/2})`.
  `tendsto_partitionNumberAtMost_floor_div_partitionNumber`: in particular for
  `n(m) = ⌊C⁻¹ √m log m + x √m⌋`. Since `q(m, n)/p(m)` is the probability that a uniformly random
  partition of `m` has at most `n` parts, the number of parts, centred at `C⁻¹ √m log m` and
  scaled by `√m`, converges in law to the distribution function `exp(-(2/C) e^{-C x/2})`.

The definitions are copied word for word from `IntegerPartitions/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in `palomar/ErdosLehner/Solution.lean`.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS: partitions

namespace Nat

open Finset

namespace Partition

/-- The finset of partitions of `m` into at most `n` parts. -/
def atMostParts (m n : ℕ) : Finset m.Partition :=
  univ.filter fun p ↦ p.parts.card ≤ n

end Partition

/-- The partition function `p(m)`: the number of partitions of `m`. -/
def partitionNumber (m : ℕ) : ℕ :=
  Fintype.card m.Partition

/-- The number `q(m, n)` of partitions of `m` into at most `n` parts. -/
def partitionNumberAtMost (m n : ℕ) : ℕ :=
  #(Partition.atMostParts m n)

end Nat

-- END SHARED DEFINITIONS: partitions

namespace ErdosLehnerChallenge

open Filter Real Asymptotics Topology Nat

/-- **Erdős–Lehner, Theorem 4.1**: `q(m, n) ~ C(m-1, n-1)/n!` uniformly for `n = o(m^(1/3))`. For
every `ε > 0` there are `δ > 0` and `M` such that `q(m, n) / (C(m-1, n-1)/n!)` is within `ε` of
`1` for all `m ≥ M` and `1 ≤ n` with `n³ ≤ δ m`. -/
theorem erdosLehner_fewParts {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 3 ≤ δ * m →
      |(partitionNumberAtMost m n : ℝ) / ((m - 1).choose (n - 1) / (n ! : ℝ)) - 1| ≤ ε := by
  sorry

/-- `q(m, n(m)) ~ C(m-1, n(m)-1)/n(m)!` along any `n(m) ≥ 1` with `n(m) = o(m^(1/3))`. -/
theorem isEquivalent_partitionNumberAtMost_choose {k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m)
    (hk : (fun m ↦ (k m : ℝ)) =o[atTop] fun m ↦ (m : ℝ) ^ (1 / 3 : ℝ)) :
    (fun m ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m ↦ ((m - 1).choose (k m - 1) : ℝ) / (k m)! := by
  sorry

/-- **Erdős–Lehner, Theorem 1.1**: with `C = π √(2/3)`, if `(n(m) - C⁻¹ √m log m)/√m → x` then
`q(m, n(m)) / p(m) → exp(-(2/C) e^{-C x/2})`. -/
theorem tendsto_partitionNumberAtMost_div_partitionNumber {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (π * √(2 / 3))⁻¹ * √m * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m ↦ (partitionNumberAtMost m (k m) : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  sorry

/-- **Erdős–Lehner, Theorem 1.1**, at `n = ⌊C⁻¹ √m log m + x √m⌋`, `C = π √(2/3)`:
`q(m, n) / p(m) → exp(-(2/C) e^{-C x/2})`. -/
theorem tendsto_partitionNumberAtMost_floor_div_partitionNumber (x : ℝ) :
    Tendsto (fun m : ℕ ↦ (partitionNumberAtMost m
        ⌊(π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m⌋₊ : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) := by
  sorry

end ErdosLehnerChallenge
