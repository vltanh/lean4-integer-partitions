module

public import IntegerPartitions.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int

/-! # Euler's recurrence for the partition function

For `m ≥ 1`,

`p(m) = ∑_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)`,

the sum over all nonzero integers `k`, with the generalized pentagonal numbers `k(3k-1)/2`
(Mathlib's `pentagonal k`) and with the terms whose argument `m - k(3k-1)/2` is negative read as
zero. It is the coefficient of `X^m` in `(∑ p(n) X^n) ⋅ ∏ (1 - X^k) = 1`, where the product is
`∑_k (-1)^k X^(k(3k-1)/2)` by the pentagonal number theorem
(`PowerSeries.WithPiTopology.tprod_one_sub_X_pow`).

The sum runs over the negative `k` as well: the sum over `k > 0` alone is not `p(m)`. At `m = 2`
it is `p(1) = 1`, while `p(2) = 2` (`Nat.not_forall_partitionNumber_eq_sum_pentagonal_pos`).

## Main statements

* `Nat.partitionSeries_mul_pentagonalSeries`: `(∑ p(n) X^n) ⋅ ∑_k (-1)^k X^(k(3k-1)/2) = 1`.
* `Nat.partitionNumber_eq_sum_pentagonal`: Euler's recurrence, as a finite sum over
  `0 < |k| ≤ m`.
* `Nat.hasSum_pentagonal_partitionNumber`: the same, as a sum over all nonzero integers.
* `Nat.not_forall_partitionNumber_eq_sum_pentagonal_pos`: the sum over `k > 0` alone fails.
-/

@[expose] public section

open Finset PowerSeries

namespace Nat

/-- `p(0) = 1`. -/
theorem partitionNumber_zero : partitionNumber 0 = 1 :=
  Fintype.card_unique

/-- `p(1) = 1`. -/
theorem partitionNumber_one : partitionNumber 1 = 1 :=
  Fintype.card_unique

/-- `p(2) = 2`: the partitions `2` and `1 + 1`. -/
theorem partitionNumber_two : partitionNumber 2 = 2 := by
  sorry

/-- The partition generating function times the pentagonal series is `1`:
`(∑ p(n) X^n) ⋅ ∑_k (-1)^k X^(k(3k-1)/2) = 1`. -/
theorem partitionSeries_mul_pentagonalSeries :
    PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  sorry

/-- **Euler's recurrence**, as a finite sum: for `m ≥ 1`,
`p(m) = ∑_{0 < |k| ≤ m} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero.
The terms with `|k| > m` are zero too, since `k(3k-1)/2 ≥ |k|` for `k ≠ 0`. -/
theorem partitionNumber_eq_sum_pentagonal {m : ℕ} (hm : 0 < m) :
    (partitionNumber m : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        ((k - 1).negOnePow : ℤ) *
          if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 := by
  sorry

/-- **Euler's recurrence**, as a sum over all nonzero integers `k`: for `m ≥ 1`,
`p(m) = ∑_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero. -/
theorem hasSum_pentagonal_partitionNumber {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦ ((k.1 - 1).negOnePow : ℤ) *
      if pentagonal k.1 ≤ m then (partitionNumber (m - pentagonal k.1) : ℤ) else 0)
      (partitionNumber m) := by
  sorry

/-- The sum over `k > 0` alone at `m = 2`: `∑_{k = 1}^{2} (-1)^(k-1) p(2 - k(3k-1)/2) = p(1) = 1`
(the term `k = 2` is zero, as `2 ⋅ 5 / 2 = 5 > 2`). -/
theorem sum_pentagonal_pos_two :
    ∑ k ∈ Icc (1 : ℤ) 2, ((k - 1).negOnePow : ℤ) *
      (if pentagonal k ≤ 2 then (partitionNumber (2 - pentagonal k) : ℤ) else 0) = 1 := by
  rw [show Icc (1 : ℤ) 2 = {1, 2} by decide]
  simp [show pentagonal 1 = 1 by rw [pentagonal_def]; decide,
    show pentagonal 2 = 5 by rw [pentagonal_def]; decide, partitionNumber_one]

/-- The sum over the positive `k` alone does not give `p(m)`: it fails at `m = 2`, where it is `1`
while `p(2) = 2`. -/
theorem not_forall_partitionNumber_eq_sum_pentagonal_pos :
    ¬ ∀ m : ℕ, 0 < m → (partitionNumber m : ℤ) =
      ∑ k ∈ Icc (1 : ℤ) m, ((k - 1).negOnePow : ℤ) *
        if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 := by
  intro h
  have h2 := h 2 two_pos
  rw [partitionNumber_two] at h2
  push_cast at h2
  rw [sum_pentagonal_pos_two] at h2
  exact absurd h2 (by norm_num)

end Nat
