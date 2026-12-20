module

public import IntegerPartitions.Basic

/-! # The recurrence of `q(m, n)`

The number `q(m, n)` of partitions of `m` into at most `n` parts (`Nat.partitionNumberAtMost`)
satisfies

`q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m` (`Nat.partitionNumberAtMost_eq_add`):

a partition of `m` into at most `n` parts has at most `n - 1` parts, or exactly `n` parts, and
subtracting one from each of `n` parts is a bijection onto the partitions of `m - n` into at most
`n` parts. Its boundary values are `q(0, n) = 1`, `q(m, 0) = 0` for `m > 0`, `q(m, 1) = 1`, and
`q(m, n) = q(m, m) = p(m)` for `n ≥ m`.

## Main statements

* `Nat.partitionNumberAtMost_eq_add`: the recurrence.
* `Nat.partitionNumberAtMost_zero_left`, `Nat.partitionNumberAtMost_zero_right`,
  `Nat.partitionNumberAtMost_one_right`, `Nat.partitionNumberAtMost_of_le`: the boundary values.
* `Nat.partitionNumberAtMost_le_partitionNumber`: `q(m, n) ≤ p(m)`.
-/

@[expose] public section

open Finset

namespace Nat

theorem partitionNumberAtMost_le_partitionNumber (m n : ℕ) :
    partitionNumberAtMost m n ≤ partitionNumber m :=
  card_filter_le _ _

/-- The number of parts of a partition of `m` is at most `m`. -/
theorem Partition.card_parts_le {m : ℕ} (p : m.Partition) : p.parts.card ≤ m := by
  have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx ↦ p.parts_pos hx
  simpa [p.parts_sum] using h

/-- For `n ≥ m`, every partition of `m` has at most `n` parts: `q(m, n) = p(m)`. -/
theorem partitionNumberAtMost_of_le {m n : ℕ} (h : m ≤ n) :
    partitionNumberAtMost m n = partitionNumber m := by
  rw [partitionNumberAtMost, Partition.atMostParts,
    filter_true_of_mem fun p _ ↦ p.card_parts_le.trans h, card_univ, partitionNumber]

/-- `q(m, m) = p(m)`. -/
theorem partitionNumberAtMost_self (m : ℕ) : partitionNumberAtMost m m = partitionNumber m :=
  partitionNumberAtMost_of_le le_rfl

/-- `q(0, n) = 1`: the empty partition. -/
theorem partitionNumberAtMost_zero_left (n : ℕ) : partitionNumberAtMost 0 n = 1 := by
  rw [partitionNumberAtMost_of_le (Nat.zero_le n), partitionNumber, Fintype.card_unique]

/-- `q(m, 0) = 0` for `m > 0`. -/
theorem partitionNumberAtMost_zero_right {m : ℕ} (hm : 0 < m) : partitionNumberAtMost m 0 = 0 := by
  rw [partitionNumberAtMost, card_eq_zero, eq_empty_iff_forall_notMem]
  intro p hp
  rw [Partition.mem_atMostParts, Nat.le_zero, Multiset.card_eq_zero] at hp
  have h := p.parts_sum
  rw [hp, Multiset.sum_zero] at h
  omega

/-- `q(m, 1) = 1`: the only partition into at most one part is `m` itself (the empty partition
when `m = 0`). -/
theorem partitionNumberAtMost_one_right (m : ℕ) : partitionNumberAtMost m 1 = 1 := by
  sorry

/-- `q(m, n)` is monotone in `n`. -/
theorem partitionNumberAtMost_mono_right (m : ℕ) : Monotone (partitionNumberAtMost m) := by
  intro n n' h
  exact card_le_card fun p hp ↦
    Partition.mem_atMostParts.2 ((Partition.mem_atMostParts.1 hp).trans h)

/-- **The recurrence** `q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m`. -/
theorem partitionNumberAtMost_eq_add {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    partitionNumberAtMost m n =
      partitionNumberAtMost m (n - 1) + partitionNumberAtMost (m - n) n := by
  sorry

end Nat
