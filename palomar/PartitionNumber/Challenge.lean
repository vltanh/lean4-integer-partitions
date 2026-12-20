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
# Challenge: the partition function

Euler's recurrence for the partition function `p(m)`, the elementary bound
`log p(m) ≤ π √(2m/3)`, Euler's generating function on `[0, 1)` and its behaviour at `1`, and the
Hardy–Ramanujan asymptotic formula `p(m) ~ exp(π √(2m/3)) / (4 √3 m)`, after

* [HR] G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London
  Math. Soc. (2) 17 (1918), 75-115: (1.41);
* [FS] P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009:
  Section VIII.6, (61), (67), (70), Example VIII.8 and Proposition VIII.6;
* [BM] S. Brassesco, A. Meyroneinc, *An expansion for the number of partitions of an integer*,
  Ramanujan J. 51 (2020), 563-592: (4.8).

## Conventions

* A partition of `m` is Mathlib's `Nat.Partition m`, and `Nat.partitionNumber m = p(m)` is the
  number of them (`p(0) = 1`).
* `pentagonal k = k (3k - 1)/2` is Mathlib's generalized pentagonal number of an integer `k`, and
  `Int.negOnePow k = (-1)^k`. In Euler's recurrence the terms whose argument `m - k(3k-1)/2` would
  be negative are `0`.
* `f ~[atTop] g` is Mathlib's asymptotic equivalence, `f - g = o(g)`; `𝓝[>] 0` is the filter of
  the right neighbourhoods of `0`.

## Statements

* `partitionNumber_eq_sum_pentagonal`, `hasSum_pentagonal_partitionNumber` (Euler's recurrence):
  `p(m) = ∑_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)` for `m ≥ 1`, as a finite sum over
  `0 < |k| ≤ m` and as a sum over all nonzero integers.
  `not_forall_partitionNumber_eq_sum_pentagonal_pos`: the sum over the positive `k` alone fails.
* `partitionNumber_le_exp`, `log_partitionNumber_le`: `log p(m) ≤ π √(2m/3)` for every `m`.
* `hasSum_partitionNumber_mul_pow` ([FS, (61)]): `∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹` for
  `0 ≤ x < 1`.
* `isEquivalent_tsum_partitionNumber_mul_exp` ([FS, (67)] up to `o(1)`, from the modular
  transformation [FS, (70)]):
  `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))` as `t → 0+`.
* `isEquivalent_partitionNumber` ([HR, (1.41)], by the proof of [FS, Section VIII.6] with the bound
  [BM, (4.8)] off the central arc): `p(m) ~ exp(π √(2m/3)) / (4 √3 m)`.

The definitions are copied word for word from `IntegerPartitions/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in
`palomar/PartitionNumber/Solution.lean`.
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

namespace PartitionNumberChallenge

open Finset Filter Real Asymptotics Topology Nat

/-- **Euler's recurrence**, as a finite sum: for `m ≥ 1`,
`p(m) = ∑_{0 < |k| ≤ m} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero.
-/
theorem partitionNumber_eq_sum_pentagonal {m : ℕ} (hm : 0 < m) :
    (partitionNumber m : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        ((k - 1).negOnePow : ℤ) *
          if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 := by
  sorry

/-- **Euler's recurrence**, as a sum over all nonzero integers `k`: for `m ≥ 1`,
`p(m) = ∑_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero. -/
theorem hasSum_pentagonal_partitionNumber {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦ ((k.val - 1).negOnePow : ℤ) *
      if pentagonal k.val ≤ m then (partitionNumber (m - pentagonal k.val) : ℤ) else 0)
      (partitionNumber m) := by
  sorry

/-- The sum over the positive `k` alone does not give `p(m)`: it fails at `m = 2`. -/
theorem not_forall_partitionNumber_eq_sum_pentagonal_pos :
    ¬ ∀ m : ℕ, 0 < m → (partitionNumber m : ℤ) =
      ∑ k ∈ Icc (1 : ℤ) m, ((k - 1).negOnePow : ℤ) *
        if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 := by
  sorry

/-- **The elementary bound** `p(m) ≤ exp(π √(2m/3))`. -/
theorem partitionNumber_le_exp (m : ℕ) :
    (partitionNumber m : ℝ) ≤ Real.exp (π * √(2 * m / 3)) := by
  sorry

/-- **The elementary bound** `log p(m) ≤ π √(2m/3)`. -/
theorem log_partitionNumber_le (m : ℕ) : Real.log (partitionNumber m) ≤ π * √(2 * m / 3) := by
  sorry

/-- **Euler's generating function** on `[0, 1)` ([FS, (61)]):
`∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹`. -/
theorem hasSum_partitionNumber_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m ↦ (partitionNumber m : ℝ) * x ^ m) (∏' k : ℕ, (1 - x ^ (k + 1))⁻¹) := by
  sorry

/-- The generating function near `x = 1` ([FS, (67)] up to `o(1)`):
`∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))` as `t → 0+`. -/
theorem isEquivalent_tsum_partitionNumber_mul_exp :
    (fun t : ℝ ↦ ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t))) ~[𝓝[>] 0]
      fun t ↦ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  sorry

/-- **The Hardy–Ramanujan formula** ([HR, (1.41)]): `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as
`m → ∞`. -/
theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) := by
  sorry

end PartitionNumberChallenge
