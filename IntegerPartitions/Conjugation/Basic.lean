module

public import IntegerPartitions.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-! # Conjugation: at most `n` parts against parts at most `n`

The conjugate of a partition (`Nat.Partition.conjugate`, the transpose of its Young diagram) has as
many parts as the largest part of the partition. Hence conjugation maps the partitions of `m` into
at most `n` parts bijectively onto the partitions of `m` whose parts are all at most `n`
(Mathlib's `Nat.Partition.restricted m (· ≤ n)`).

## Main statements

* `Nat.Partition.card_parts_conjugate`: the number of parts of the conjugate is the largest part.
* `Nat.Partition.conjugate_mem_restricted_le_iff`: `p.conjugate` has all its parts at most `n` if
  and only if `p` has at most `n` parts.
* `Nat.Partition.atMostPartsEquivRestricted`: the bijection.
* `Nat.partitionNumberAtMost_eq_card_restricted`: `q(m, n)` counts the partitions of `m` into parts
  at most `n`.
-/

@[expose] public section

open Finset

namespace Nat.Partition

/-- The number of parts of the conjugate partition is the largest part of the partition (`0` for
the empty partition). -/
theorem card_parts_conjugate {m : ℕ} (p : m.Partition) : p.conjugate.parts.card = p.parts.sup := by
  sorry

/-- The parts of `p.conjugate` are all at most `n` if and only if `p` has at most `n` parts. -/
theorem conjugate_mem_restricted_le_iff {m n : ℕ} {p : m.Partition} :
    p.conjugate ∈ restricted m (· ≤ n) ↔ p ∈ atMostParts m n := by
  sorry

/-- Conjugation, as a bijection from the partitions of `m` into at most `n` parts onto the
partitions of `m` whose parts are all at most `n`. -/
def atMostPartsEquivRestricted (m n : ℕ) : atMostParts m n ≃ restricted m (· ≤ n) where
  toFun p := ⟨p.1.conjugate, conjugate_mem_restricted_le_iff.2 p.2⟩
  invFun p := ⟨p.1.conjugate, conjugate_mem_restricted_le_iff.1 (by simp [p.2])⟩
  left_inv p := by simp
  right_inv p := by simp

theorem card_atMostParts_eq_card_restricted (m n : ℕ) :
    #(atMostParts m n) = #(restricted m (· ≤ n)) :=
  card_nbij' conjugate conjugate (fun _ hp ↦ conjugate_mem_restricted_le_iff.2 hp)
    (fun _ hp ↦ conjugate_mem_restricted_le_iff.1 (by simpa using hp))
    (fun p _ ↦ conjugate_conjugate p) (fun p _ ↦ conjugate_conjugate p)

end Nat.Partition

namespace Nat

/-- `q(m, n)` is the number of partitions of `m` whose parts are all at most `n`. -/
theorem partitionNumberAtMost_eq_card_restricted (m n : ℕ) :
    partitionNumberAtMost m n = #(Partition.restricted m (· ≤ n)) :=
  Partition.card_atMostParts_eq_card_restricted m n

end Nat
