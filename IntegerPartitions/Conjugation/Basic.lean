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

/-- The largest row length of a Young diagram is the length of its first row: the row lengths
decrease, and the first row is empty only when the diagram is. -/
private theorem sup_rowLens (μ : YoungDiagram) :
    (μ.rowLens : Multiset ℕ).sup = μ.rowLen 0 := by
  refine le_antisymm (Multiset.sup_le.2 fun x hx ↦ ?_) ?_
  · rw [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact μ.rowLen_anti 0 i (Nat.zero_le i)
  · rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h | h
    · simp [h]
    · refine Multiset.le_sup (Multiset.mem_coe.2 ?_)
      rw [YoungDiagram.rowLens, List.mem_map]
      refine ⟨0, List.mem_range.2 ?_, rfl⟩
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      exact h

/-- The number of parts of the conjugate partition is the largest part of the partition (`0` for
the empty partition), by the standard argument on the Ferrers diagram: the parts of the conjugate
are the column lengths of the diagram, so their number is the length of its first row, which is
the largest part. It gives the equality of the numbers of partitions into at most `n` parts and
into parts at most `n`, which Erdős and Lehner (*The distribution of the number of summands in the
partitions of a positive integer*, Duke Math. J. 8 (1941), p. 335) recall as easily seen. -/
theorem card_parts_conjugate {m : ℕ} (p : m.Partition) : p.conjugate.parts.card = p.parts.sup := by
  set μ := YoungDiagram.ofPartition p
  have hparts : p.parts = (μ.rowLens : Multiset ℕ) := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hconj : p.conjugate.parts = (μ.transpose.rowLens : Multiset ℕ) := rfl
  rw [hconj, Multiset.coe_card, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose,
    hparts, sup_rowLens]

/-- The parts of `p.conjugate` are all at most `n` if and only if `p` has at most `n` parts: the
largest part of `p.conjugate` is the number of parts of `p`. -/
theorem conjugate_mem_restricted_le_iff {m n : ℕ} {p : m.Partition} :
    p.conjugate ∈ restricted m (· ≤ n) ↔ p ∈ atMostParts m n := by
  have h := card_parts_conjugate p.conjugate
  rw [conjugate_conjugate] at h
  simp only [restricted, mem_filter, mem_univ, true_and, mem_atMostParts, h, ← Multiset.sup_le]

/-- Conjugation, as a bijection from the partitions of `m` into at most `n` parts onto the
partitions of `m` whose parts are all at most `n`. -/
def atMostPartsEquivRestricted (m n : ℕ) : atMostParts m n ≃ restricted m (· ≤ n) where
  toFun p := ⟨p.val.conjugate, conjugate_mem_restricted_le_iff.2 p.property⟩
  invFun p := ⟨p.val.conjugate, conjugate_mem_restricted_le_iff.1 (by simp [p.property])⟩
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
