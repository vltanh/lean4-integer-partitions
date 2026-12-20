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
    filter_true_of_mem fun p _ ↦ p.card_parts_le.trans h, Finset.card_univ, partitionNumber]

/-- `q(m, m) = p(m)`. -/
theorem partitionNumberAtMost_self (m : ℕ) : partitionNumberAtMost m m = partitionNumber m :=
  partitionNumberAtMost_of_le le_rfl

/-- `q(0, n) = 1`: the empty partition. -/
theorem partitionNumberAtMost_zero_left (n : ℕ) : partitionNumberAtMost 0 n = 1 := by
  rw [partitionNumberAtMost_of_le (Nat.zero_le n), partitionNumber, Fintype.card_unique]

/-- `q(m, 0) = 0` for `m > 0`. -/
theorem partitionNumberAtMost_zero_right {m : ℕ} (hm : 0 < m) : partitionNumberAtMost m 0 = 0 := by
  rw [partitionNumberAtMost, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro p hp
  rw [Partition.mem_atMostParts, Nat.le_zero, Multiset.card_eq_zero] at hp
  have h := p.parts_sum
  rw [hp, Multiset.sum_zero] at h
  omega

/-- `q(m, 1) = 1`: the only partition into at most one part is `m` itself (the empty partition
when `m = 0`). -/
theorem partitionNumberAtMost_one_right (m : ℕ) : partitionNumberAtMost m 1 = 1 := by
  rw [partitionNumberAtMost, card_eq_one]
  refine ⟨Partition.indiscrete m, ?_⟩
  ext p
  rw [Partition.mem_atMostParts, mem_singleton]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim p (Partition.indiscrete 0)]
  constructor
  · intro hp
    ext1
    rw [Partition.indiscrete_parts hm.ne']
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with h | h
    · have hs := p.parts_sum
      rw [Multiset.card_eq_zero.1 h, Multiset.sum_zero] at hs
      omega
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
      have hs := p.parts_sum
      rw [ha, Multiset.sum_singleton] at hs
      rw [ha, hs]
  · rintro rfl
    simp [Partition.indiscrete_parts hm.ne']

/-- `q(m, n)` is monotone in `n`. -/
theorem partitionNumberAtMost_mono_right (m : ℕ) : Monotone (partitionNumberAtMost m) := by
  intro n n' h
  exact card_le_card fun p hp ↦
    Partition.mem_atMostParts.2 ((Partition.mem_atMostParts.1 hp).trans h)

/-- Removing one from each part of a partition of `m` leaves parts of sum `m` minus the number of
parts. -/
private theorem sum_map_sub_one {m : ℕ} (p : m.Partition) :
    (p.parts.map (· - 1)).sum = m - Multiset.card p.parts := by
  have h1 : p.parts.map (fun x ↦ x - 1 + 1) = p.parts := by
    conv_rhs => rw [← Multiset.map_id p.parts]
    exact Multiset.map_congr rfl fun x hx ↦ Nat.sub_add_cancel (p.parts_pos hx)
  have h2 := congrArg Multiset.sum h1
  rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
    p.parts_sum] at h2
  omega

/-- Adding one to each part of a partition of `m - n` into at most `n` parts, and padding with
parts `1` up to `n` parts, gives parts of sum `m`. -/
private theorem sum_map_add_one_add_replicate {m n : ℕ} (hnm : n ≤ m) (q : (m - n).Partition)
    (hq : Multiset.card q.parts ≤ n) :
    (q.parts.map (· + 1) + Multiset.replicate (n - Multiset.card q.parts) 1).sum = m := by
  rw [Multiset.sum_add, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
    Multiset.sum_replicate, Multiset.map_id', q.parts_sum, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  omega

/-- The partitions of `m` into exactly `n` parts are as many as the partitions of `m - n` into at
most `n` parts: remove one from each of the `n` parts, and conversely add one to each part and pad
with parts `1`. -/
private theorem card_card_parts_eq {m n : ℕ} (hnm : n ≤ m) :
    #(univ.filter fun p : m.Partition ↦ Multiset.card p.parts = n) =
      partitionNumberAtMost (m - n) n := by
  rw [partitionNumberAtMost]
  refine card_bij'
    (fun p hp ↦ Partition.ofSums (m - n) (p.parts.map (· - 1))
      (by rw [sum_map_sub_one, (mem_filter.1 hp).2]))
    (fun q hq ↦ ⟨q.parts.map (· + 1) + Multiset.replicate (n - Multiset.card q.parts) 1,
      fun {i} hi ↦ ?_, sum_map_add_one_add_replicate hnm q (Partition.mem_atMostParts.1 hq)⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rcases Multiset.mem_add.1 hi with hi | hi
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.succ_pos j
    · rw [Multiset.eq_of_mem_replicate hi]
      exact Nat.one_pos
  · rw [Partition.mem_atMostParts, Partition.ofSums_parts, ← (mem_filter.1 hp).2]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (Multiset.card_map _ _).le
  · have hq' := Partition.mem_atMostParts.1 hq
    simp only [mem_filter, mem_univ, true_and, Multiset.card_add, Multiset.card_map,
      Multiset.card_replicate]
    omega
  · have hp' := (mem_filter.1 hp).2
    ext1
    simp only [Partition.ofSums_parts, Multiset.filter_map, Multiset.card_map]
    set s := p.parts.filter ((fun x ↦ x ≠ 0) ∘ fun x ↦ x - 1)
    have hs : (s.map (· - 1)).map (· + 1) = s := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id s]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have h := Multiset.of_mem_filter hx
      simp only [Function.comp_apply, ne_eq] at h
      simp only [Function.comp_apply, id_eq]
      omega
    have hr : Multiset.replicate (n - Multiset.card s) 1 =
        p.parts.filter fun a ↦ ¬ ((fun x ↦ x ≠ 0) ∘ fun x ↦ x - 1) a := by
      symm
      rw [Multiset.eq_replicate]
      refine ⟨?_, fun b hb ↦ ?_⟩
      · have h := congrArg Multiset.card (Multiset.filter_add_not
          ((fun x ↦ x ≠ 0) ∘ fun x ↦ x - 1) p.parts)
        rw [Multiset.card_add, hp'] at h
        change Multiset.card s + _ = n at h
        omega
      · have h1 := Multiset.of_mem_filter hb
        have h2 := p.parts_pos (Multiset.mem_of_mem_filter hb)
        simp only [Function.comp_apply, ne_eq, not_not] at h1
        omega
    rw [hs, hr, Multiset.filter_add_not]
  · ext1
    simp only [Partition.ofSums_parts, Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
    have h : q.parts.map ((fun x ↦ x - 1) ∘ fun x ↦ x + 1) = q.parts := by simp
    rw [h, Multiset.filter_add, Multiset.filter_eq_self.2 fun a ha ↦ (q.parts_pos ha).ne',
      Multiset.filter_eq_nil.2 fun a ha ↦ by simp [Multiset.eq_of_mem_replicate ha], add_zero]

/-- **The recurrence** `q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m` (E. R. Canfield,
*From recursions to asymptotics: on Szekeres' formula for the number of partitions*, Electron. J.
Combin. 4(2) (1997), R6, Step 1, with the proof of its Comment 1): a partition of `m` into at most
`n` parts has fewer than `n` parts, and is counted by `q(m, n - 1)`, or exactly `n` parts, and
reducing each part by one gives a partition counted by `q(m - n, n)`. -/
theorem partitionNumberAtMost_eq_add {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    partitionNumberAtMost m n =
      partitionNumberAtMost m (n - 1) + partitionNumberAtMost (m - n) n := by
  rw [partitionNumberAtMost,
    ← card_filter_add_card_filter_not (s := Partition.atMostParts m n)
      (fun p : m.Partition ↦ Multiset.card p.parts ≤ n - 1), ← card_card_parts_eq hnm,
    partitionNumberAtMost]
  congr 2
  · ext p
    simp only [mem_filter, Partition.mem_atMostParts]
    omega
  · ext p
    simp only [mem_filter, Partition.mem_atMostParts, mem_univ, true_and]
    omega

end Nat
