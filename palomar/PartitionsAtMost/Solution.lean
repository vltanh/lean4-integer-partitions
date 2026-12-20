module

public import IntegerPartitions.Conjugation.Basic
public import IntegerPartitions.Recurrence.Basic

/-!
# Solution: partitions into at most `n` parts

The statements of `palomar/PartitionsAtMost/Challenge.lean`, word for word, proved from the
library.
-/

@[expose] public section

namespace PartitionsAtMostChallenge

open Finset Nat Nat.Partition

theorem partitionNumberAtMost_eq_add {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    partitionNumberAtMost m n =
      partitionNumberAtMost m (n - 1) + partitionNumberAtMost (m - n) n :=
  Nat.partitionNumberAtMost_eq_add hn hnm

theorem partitionNumberAtMost_zero_left (n : ℕ) : partitionNumberAtMost 0 n = 1 :=
  Nat.partitionNumberAtMost_zero_left n

theorem partitionNumberAtMost_zero_right {m : ℕ} (hm : 0 < m) : partitionNumberAtMost m 0 = 0 :=
  Nat.partitionNumberAtMost_zero_right hm

theorem partitionNumberAtMost_one_right (m : ℕ) : partitionNumberAtMost m 1 = 1 :=
  Nat.partitionNumberAtMost_one_right m

theorem partitionNumberAtMost_of_le {m n : ℕ} (h : m ≤ n) :
    partitionNumberAtMost m n = partitionNumber m :=
  Nat.partitionNumberAtMost_of_le h

theorem partitionNumberAtMost_le_partitionNumber (m n : ℕ) :
    partitionNumberAtMost m n ≤ partitionNumber m :=
  Nat.partitionNumberAtMost_le_partitionNumber m n

theorem card_parts_conjugate {m : ℕ} (p : m.Partition) : p.conjugate.parts.card = p.parts.sup :=
  Nat.Partition.card_parts_conjugate p

theorem conjugate_mem_restricted_le_iff {m n : ℕ} {p : m.Partition} :
    p.conjugate ∈ restricted m (· ≤ n) ↔ p ∈ atMostParts m n :=
  Nat.Partition.conjugate_mem_restricted_le_iff

theorem exists_equiv_conjugate (m n : ℕ) :
    ∃ e : atMostParts m n ≃ restricted m (· ≤ n),
      ∀ p, (e p : m.Partition) = (p : m.Partition).conjugate :=
  ⟨Nat.Partition.atMostPartsEquivRestricted m n, fun _ ↦ rfl⟩

theorem partitionNumberAtMost_eq_card_restricted (m n : ℕ) :
    partitionNumberAtMost m n = #(restricted m (· ≤ n)) :=
  Nat.partitionNumberAtMost_eq_card_restricted m n

end PartitionsAtMostChallenge
