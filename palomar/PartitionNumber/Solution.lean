module

public import IntegerPartitions.EulerRecurrence.Basic
public import IntegerPartitions.HardyRamanujan.Basic
public import IntegerPartitions.UpperBound.Basic

/-!
# Solution: the partition function

The statements of `palomar/PartitionNumber/Challenge.lean`, word for word, proved from the library.
-/

@[expose] public section

namespace PartitionNumberChallenge

open Finset Filter Real Asymptotics Topology Nat

theorem partitionNumber_eq_sum_pentagonal {m : ℕ} (hm : 0 < m) :
    (partitionNumber m : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        ((k - 1).negOnePow : ℤ) *
          if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 :=
  Nat.partitionNumber_eq_sum_pentagonal hm

theorem hasSum_pentagonal_partitionNumber {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦ ((k.val - 1).negOnePow : ℤ) *
      if pentagonal k.val ≤ m then (partitionNumber (m - pentagonal k.val) : ℤ) else 0)
      (partitionNumber m) :=
  Nat.hasSum_pentagonal_partitionNumber hm

theorem not_forall_partitionNumber_eq_sum_pentagonal_pos :
    ¬ ∀ m : ℕ, 0 < m → (partitionNumber m : ℤ) =
      ∑ k ∈ Icc (1 : ℤ) m, ((k - 1).negOnePow : ℤ) *
        if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 :=
  Nat.not_forall_partitionNumber_eq_sum_pentagonal_pos

theorem partitionNumber_le_exp (m : ℕ) :
    (partitionNumber m : ℝ) ≤ Real.exp (π * √(2 * m / 3)) :=
  Nat.partitionNumber_le_exp m

theorem log_partitionNumber_le (m : ℕ) : Real.log (partitionNumber m) ≤ π * √(2 * m / 3) :=
  Nat.log_partitionNumber_le m

theorem hasSum_partitionNumber_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m ↦ (partitionNumber m : ℝ) * x ^ m) (∏' k : ℕ, (1 - x ^ (k + 1))⁻¹) :=
  Nat.hasSum_partitionNumber_mul_pow hx0 hx1

theorem isEquivalent_tsum_partitionNumber_mul_exp :
    (fun t : ℝ ↦ ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t))) ~[𝓝[>] 0]
      fun t ↦ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) :=
  Nat.isEquivalent_tsum_partitionNumber_mul_exp

theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) :=
  Nat.isEquivalent_partitionNumber

end PartitionNumberChallenge
