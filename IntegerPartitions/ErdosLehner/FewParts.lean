module

public import IntegerPartitions.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Erdős-Lehner: partitions into few parts

`q(m, n) ~ C(m-1, n-1)/n!` uniformly for `n = o(m^(1/3))` (Erdős and Lehner, 1941, Theorem 4.1):
for every `ε > 0` the ratio stays within `ε` of `1` once `m` is large and `n³/m` is small. The
binomial coefficient `C(m-1, n-1)` counts the compositions of `m` into `n` positive parts, and
`n!` the orders of `n` distinct parts.

## Main statements

* `Nat.erdosLehner_fewParts`: the uniform form.
* `Nat.isEquivalent_partitionNumberAtMost_choose`: `q(m, n(m)) ~ C(m-1, n(m)-1)/n(m)!` along any
  `n(m) ≥ 1` with `n(m) = o(m^(1/3))`.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Theorem 4.1.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- **Erdős-Lehner, Theorem 4.1**: `q(m, n) ~ C(m-1, n-1)/n!` uniformly for `n = o(m^(1/3))`. For
every `ε > 0` there are `δ > 0` and `M` such that `q(m, n) / (C(m-1, n-1)/n!)` is within `ε` of
`1` for all `m ≥ M` and `1 ≤ n` with `n³ ≤ δ m`: the uniformity "for `k = o(n^(1/3))`" of the
main text (p. 341). Footnote 6 states it with the same `ε` bounding both `k³/n` and the ratio's
distance to `1`; read literally, that is false for large `ε` (the ratio tends to `e^(c/4)` when
`k³/n → c`), so the bound on `n³/m` has its own `δ`. -/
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

end Nat
