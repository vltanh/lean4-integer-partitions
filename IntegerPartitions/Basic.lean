module

public import IntegerPartitions.Defs

/-! # The partition numbers

The definitions, in `IntegerPartitions/Defs.lean`:

* `Nat.partitionNumber m`: the partition function `p(m)`, the number of partitions of `m`.
* `Nat.Partition.atMostParts m n`: the finset of partitions of `m` into at most `n` parts.
* `Nat.partitionNumberAtMost m n`: the number `q(m, n)` of partitions of `m` into at most `n`
  parts.

The partitions of `m` whose parts are all at most `n` form Mathlib's
`Nat.Partition.restricted m (· ≤ n)`. -/

@[expose] public section

namespace Nat

/-- `p(0) = 1`: the empty partition. -/
theorem partitionNumber_zero : partitionNumber 0 = 1 :=
  Fintype.card_unique

end Nat

namespace Nat.Partition

theorem mem_atMostParts {m n : ℕ} {p : m.Partition} : p ∈ atMostParts m n ↔ p.parts.card ≤ n := by
  simp [atMostParts]

end Nat.Partition
