module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-! # The partition numbers

* `Nat.partitionNumber m`: the partition function `p(m)`, the number of partitions of `m`.
* `Nat.Partition.atMostParts m n`: the finset of partitions of `m` into at most `n` parts.
* `Nat.partitionNumberAtMost m n`: the number `q(m, n)` of partitions of `m` into at most `n`
  parts.

The partitions of `m` whose parts are all at most `n` form Mathlib's
`Nat.Partition.restricted m (· ≤ n)`. -/

@[expose] public section

open Finset

namespace Nat

namespace Partition

/-- The finset of partitions of `m` into at most `n` parts. -/
def atMostParts (m n : ℕ) : Finset m.Partition :=
  univ.filter fun p ↦ p.parts.card ≤ n

theorem mem_atMostParts {m n : ℕ} {p : m.Partition} : p ∈ atMostParts m n ↔ p.parts.card ≤ n := by
  simp [atMostParts]

end Partition

/-- The partition function `p(m)`: the number of partitions of `m`. -/
def partitionNumber (m : ℕ) : ℕ :=
  Fintype.card m.Partition

/-- The number `q(m, n)` of partitions of `m` into at most `n` parts. -/
def partitionNumberAtMost (m n : ℕ) : ℕ :=
  #(Partition.atMostParts m n)

end Nat
