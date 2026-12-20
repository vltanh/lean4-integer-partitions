module

public import IntegerPartitions.ErdosLehner.Compositions

/-! # Erdős-Lehner, Lemma 4.2: partitions into at most `k` and at most `k + 1` parts

Write `q(m, k)` for the number of partitions of `m` into at most `k` parts (`p_k(m)` in Erdős and
Lehner). Lemma 4.2 of Erdős and Lehner compares `q(m, k)` with `q(m, k + 1)` by splitting a part
into two. Splitting the largest part gives (4.31), `m q(m, k) ≤ (k+1)³ q(m, k+1)`; splitting every
distinct part, and counting the distinct parts through (4.42)-(4.45), gives
`m q(m, k) ≤ 4 (k+1) k q(m, k+1)` when `4k³ ≤ m`.

## Main statements

* `Nat.FewParts.sum_sum_div_two_add_one_le`: the splitting count (4.33), (4.41).
* `Nat.FewParts.mul_partitionNumberAtMost_le_cube`: (4.31).
* `Nat.FewParts.card_replicate_le_parts`: removing `u` copies of a part `s`, the step behind (4.42)
  and (4.43).
* `Nat.FewParts.mul_partitionNumberAtMost_le_four_mul_sum`: (4.42)-(4.45).
* `Nat.FewParts.mul_partitionNumberAtMost_le`: Lemma 4.2.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Lemma 4.2.
-/

@[expose] public section

open Finset

namespace Nat.FewParts

/-! ### Splitting a part into two -/

/-- The partition of `m` obtained from `p` by splitting its part `a` into `x` and `a - x` (the part
`x` dropped when it is `0`). -/
def split {m : ℕ} (p : m.Partition) (a x : ℕ) : m.Partition :=
  partitionOf m (p.parts.erase a + {x, a - x})

theorem parts_split {m : ℕ} {p : m.Partition} {a x : ℕ} (ha : a ∈ p.parts) (hx : x ≤ a / 2) :
    (split p a x).parts = p.parts.erase a + ({x, a - x} : Multiset ℕ).filter (· ≠ 0) := by
  have hsum : (p.parts.erase a + {x, a - x}).sum = m := by
    have h1 := Multiset.sum_erase ha
    rw [p.parts_sum] at h1
    rw [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  rw [split, parts_partitionOf hsum, Multiset.filter_add, Multiset.filter_eq_self.2]
  intro b hb
  exact (p.parts_pos (Multiset.mem_of_mem_erase hb)).ne'

theorem parts_split_zero {m : ℕ} {p : m.Partition} {a : ℕ} (ha : a ∈ p.parts) :
    (split p a 0).parts = p.parts := by
  have ha0 : a ≠ 0 := (p.parts_pos ha).ne'
  have h : ({0, a - 0} : Multiset ℕ).filter (· ≠ 0) = {a} := by
    simp [Multiset.insert_eq_cons, ha0]
  rw [parts_split ha (Nat.zero_le _), h, Multiset.add_comm, Multiset.singleton_add,
    Multiset.cons_erase ha]

theorem parts_split_of_ne_zero {m : ℕ} {p : m.Partition} {a x : ℕ} (ha : a ∈ p.parts)
    (hx : x ≤ a / 2) (hx0 : x ≠ 0) : (split p a x).parts = p.parts.erase a + {x, a - x} := by
  rw [parts_split ha hx, Multiset.filter_eq_self.2]
  intro b hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  omega

/-- **The splitting count** (Erdős-Lehner, (4.33) and (4.41)). Splitting a part `a` of a
partition of `m` into at most `k` parts into two parts `x ≤ a - x` (`x = 0` allowed, as the source
allows zero parts) gives a partition into at most `k + 1` parts, in `⌊a/2⌋ + 1` ways for each
distinct part `a`. "No partition is duplicated more than `C(k+1, 2)` times": the split is
recovered from the pair `{x, a - x}` of parts of the result, the result padded with zeros to
`k + 1` parts. -/
theorem sum_sum_div_two_add_one_le (m k : ℕ) :
    ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, (a / 2 + 1) ≤
      (k + 1).choose 2 * partitionNumberAtMost m (k + 1) := by
  classical
  set S := (Partition.atMostParts m k).sigma fun p ↦
    p.parts.toFinset.sigma fun a ↦ range (a / 2 + 1) with hS_def
  have hS : #S = ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, (a / 2 + 1) := by
    simp [S, Finset.card_sigma]
  have hmem : ∀ {p : m.Partition} {a x : ℕ}, (⟨p, a, x⟩ : Σ _ : m.Partition, Σ _ : ℕ, ℕ) ∈ S →
      p ∈ Partition.atMostParts m k ∧ a ∈ p.parts ∧ x ≤ a / 2 := by
    intro p a x hs
    simp only [S, mem_sigma, Multiset.mem_toFinset, mem_range] at hs
    exact ⟨hs.1, hs.2.1, by omega⟩
  rw [← hS, partitionNumberAtMost]
  refine card_le_mul_card_image_of_maps_to (f := fun s ↦ split s.1 s.2.1 s.2.2) ?_ _ ?_
  · rintro ⟨p, a, x⟩ hs
    obtain ⟨hp, ha, hx⟩ := hmem hs
    rw [Partition.mem_atMostParts] at hp ⊢
    simp only
    rw [parts_split ha hx, Multiset.card_add, Multiset.card_erase_of_mem ha, Nat.pred_eq_sub_one]
    have := Multiset.card_le_card (Multiset.filter_le (· ≠ 0) ({x, a - x} : Multiset ℕ))
    rw [Multiset.card_pair] at this
    have := Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩
    omega
  · intro q hq
    rw [Partition.mem_atMostParts] at hq
    set q' := q.parts + Multiset.replicate (k + 1 - q.parts.card) 0 with hq'_def
    have hq' : Multiset.card q' = k + 1 := by
      rw [hq'_def, Multiset.card_add, Multiset.card_replicate]
      omega
    calc #{s ∈ S | split s.1 s.2.1 s.2.2 = q}
        ≤ #(Multiset.powersetCard 2 q').toFinset := by
          refine card_le_card_of_injOn (fun s ↦ ({s.2.2, s.2.1 - s.2.2} : Multiset ℕ)) ?_ ?_
          · rintro ⟨p, a, x⟩ hs
            rw [coe_filter, Set.mem_ofPred_eq] at hs
            obtain ⟨hp, ha, hx⟩ := hmem hs.1
            have hqs := hs.2
            simp only at hqs
            rw [mem_coe, Multiset.mem_toFinset, Multiset.mem_powersetCard]
            refine ⟨?_, Multiset.card_pair _ _⟩
            change ({x, a - x} : Multiset ℕ) ≤ q'
            by_cases hx0 : x = 0
            · subst hx0
              have hqp : q.parts = p.parts := by rw [← hqs, parts_split_zero ha]
              rw [Partition.mem_atMostParts] at hp
              have hr : 0 ∈ Multiset.replicate (k + 1 - q.parts.card) 0 :=
                Multiset.mem_replicate.2 ⟨by rw [hqp]; omega, rfl⟩
              have e : ({0, a - 0} : Multiset ℕ) = {a} + {0} := by
                rw [Nat.sub_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm]
              have ha' : a ∈ q.parts := by rw [hqp]; exact ha
              rw [e, hq'_def]
              exact (Multiset.add_le_add_right (Multiset.singleton_le.2 ha')).trans
                (Multiset.add_le_add_left (Multiset.singleton_le.2 hr))
            · rw [← hqs, parts_split_of_ne_zero ha hx hx0] at hq'_def
              rw [hq'_def]
              exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)
          · rintro ⟨p, a, x⟩ hs ⟨p', a', x'⟩ hs' heq
            rw [coe_filter, Set.mem_ofPred_eq] at hs hs'
            obtain ⟨hp, ha, hx⟩ := hmem hs.1
            obtain ⟨hp', ha', hx'⟩ := hmem hs'.1
            simp only at heq hs hs'
            have hsum := congrArg Multiset.sum heq
            simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
            have h1 : x ∈ ({x', a' - x'} : Multiset ℕ) := heq ▸ by simp
            have h2 : x' ∈ ({x, a - x} : Multiset ℕ) := heq ▸ by simp
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
            have haa : a = a' := by omega
            have hxx : x = x' := by omega
            subst haa hxx
            have hpp : p.parts.erase a = p'.parts.erase a := by
              have := hs.2.trans hs'.2.symm
              rw [Partition.ext_iff, parts_split ha hx, parts_split ha' hx] at this
              exact add_right_cancel this
            have : p = p' := by
              rw [Partition.ext_iff, ← Multiset.cons_erase ha, ← Multiset.cons_erase ha', hpp]
            subst this
            rfl
      _ ≤ Multiset.card (Multiset.powersetCard 2 q') := Multiset.toFinset_card_le _
      _ = (k + 1).choose 2 := by rw [Multiset.card_powersetCard, hq']

/-- **Erdős-Lehner (4.31)**: `m q(m, k) ≤ (k+1)² k q(m, k+1)`, hence `≤ (k+1)³ q(m, k+1)`. The
largest part `a` of a partition of `m` into at most `k` parts satisfies `k a ≥ m`, and splitting it
gives at least `a/2 > m/(2(k+1))` partitions into at most `k + 1` parts; each of these arises at
most `C(k+1, 2)` times. -/
theorem mul_partitionNumberAtMost_le_cube (m k : ℕ) :
    m * partitionNumberAtMost m k ≤ (k + 1) * ((k + 1) * k) * partitionNumberAtMost m (k + 1) := by
  have hp : ∀ p ∈ Partition.atMostParts m k,
      m ≤ 2 * (k + 1) * ∑ a ∈ p.parts.toFinset, (a / 2 + 1) := by
    intro p hp
    rw [Partition.mem_atMostParts] at hp
    rcases Multiset.empty_or_exists_mem p.parts with h | ⟨b, hb⟩
    · have := p.parts_sum
      rw [h, Multiset.sum_zero] at this
      omega
    obtain ⟨a, ha, hmax⟩ := Multiset.exists_max_image id (s := p.parts)
      (fun h ↦ by simp [h] at hb)
    have hsum : m ≤ k * a := by
      rw [← p.parts_sum]
      calc p.parts.sum ≤ Multiset.card p.parts • a :=
            Multiset.sum_le_card_nsmul _ _ fun x hx ↦ hmax x hx
        _ ≤ k * a := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hp
    have h1 : a / 2 + 1 ≤ ∑ a ∈ p.parts.toFinset, (a / 2 + 1) :=
      single_le_sum (f := fun a ↦ a / 2 + 1) (fun _ _ ↦ Nat.zero_le _)
        (Multiset.mem_toFinset.2 ha)
    have h2 : k * a ≤ 2 * (k + 1) * (a / 2 + 1) := by
      have : a ≤ 2 * (a / 2 + 1) := by omega
      calc k * a ≤ (k + 1) * (2 * (a / 2 + 1)) := Nat.mul_le_mul (by omega) this
        _ = 2 * (k + 1) * (a / 2 + 1) := by ring
    calc m ≤ 2 * (k + 1) * (a / 2 + 1) := hsum.trans h2
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  calc m * partitionNumberAtMost m k = ∑ _p ∈ Partition.atMostParts m k, m := by
        rw [sum_const, smul_eq_mul, partitionNumberAtMost, mul_comm]
    _ ≤ ∑ p ∈ Partition.atMostParts m k, 2 * (k + 1) * ∑ a ∈ p.parts.toFinset, (a / 2 + 1) :=
        sum_le_sum hp
    _ = 2 * (k + 1) * ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, (a / 2 + 1) := by
        rw [mul_sum]
    _ ≤ 2 * (k + 1) * ((k + 1).choose 2 * partitionNumberAtMost m (k + 1)) :=
        Nat.mul_le_mul_left _ (sum_sum_div_two_add_one_le m k)
    _ = (k + 1) * ((k + 1) * k) * partitionNumberAtMost m (k + 1) := by
        rw [show (k + 1) * k = (k + 1).choose 2 * 2 by simpa using Nat.add_one_mul_choose_eq k 1]
        ring

/-- The geometric series of (4.44): when `2 (j+1)³ ≤ N`, (4.31) gives `2 q(N, j) ≤ q(N, j+1)`. -/
theorem two_mul_partitionNumberAtMost_le {N j : ℕ} (h : 2 * (j + 1) ^ 3 ≤ N) :
    2 * partitionNumberAtMost N j ≤ partitionNumberAtMost N (j + 1) := by
  have h31 := mul_partitionNumberAtMost_le_cube N j
  have hc : (j + 1) * ((j + 1) * j) ≤ (j + 1) ^ 3 :=
    calc (j + 1) * ((j + 1) * j) ≤ (j + 1) * ((j + 1) * (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ j))
      _ = (j + 1) ^ 3 := by ring
  have hpos : 0 < (j + 1) ^ 3 := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (j + 1) ^ 3 * (2 * partitionNumberAtMost N j)
      = 2 * (j + 1) ^ 3 * partitionNumberAtMost N j := by ring
    _ ≤ N * partitionNumberAtMost N j := Nat.mul_le_mul_right _ h
    _ ≤ (j + 1) * ((j + 1) * j) * partitionNumberAtMost N (j + 1) := h31
    _ ≤ (j + 1) ^ 3 * partitionNumberAtMost N (j + 1) := Nat.mul_le_mul_right _ hc

/-- The sum in braces of (4.44) is less than twice its first term: when `2 j³ ≤ N`,
`q(N, 0) + q(N, 1) + ⋯ + q(N, j) ≤ 2 q(N, j)`, since each term is at most half the next. -/
theorem sum_partitionNumberAtMost_le {N j : ℕ} (h : 2 * j ^ 3 ≤ N) :
    ∑ i ∈ range (j + 1), partitionNumberAtMost N i ≤ 2 * partitionNumberAtMost N j := by
  induction j with
  | zero =>
    rw [zero_add, sum_range_one]
    omega
  | succ j ih =>
    have hj : 2 * j ^ 3 ≤ N :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) 3)) h
    rw [sum_range_succ]
    have := two_mul_partitionNumberAtMost_le h
    have := ih hj
    omega

/-! ### Counting the parts: (4.42) and (4.43) -/

/-- A partition of `m` with the part `s` at least `u` times has `u s ≤ m`. -/
theorem mul_le_of_replicate_le_parts {m u s : ℕ} {p : m.Partition}
    (h : Multiset.replicate u s ≤ p.parts) : u * s ≤ m := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 h
  have := congrArg Multiset.sum ht
  rw [Multiset.sum_add, p.parts_sum, Multiset.sum_replicate, smul_eq_mul] at this
  omega

/-- **Removing `u` copies of a part `s`** (Erdős-Lehner, (4.42), (4.43), and footnote 2: "the
partitions of `n` which include the part `j` number `p(n - j)`"): for `1 ≤ s`, `u ≤ k` and
`u s ≤ m`, the partitions of `m` into at most `k` parts that contain `s` at least `u` times number
`q(m - u s, k - u)`. -/
theorem card_replicate_le_parts {m k s u : ℕ} (hs : 1 ≤ s) (hu : u ≤ k) (hum : u * s ≤ m) :
    #{p ∈ Partition.atMostParts m k | Multiset.replicate u s ≤ p.parts} =
      partitionNumberAtMost (m - u * s) (k - u) := by
  classical
  set R := Multiset.replicate u s
  have hRsum : R.sum = u * s := by simp [R]
  have hRcard : Multiset.card R = u := Multiset.card_replicate _ _
  rw [partitionNumberAtMost]
  refine card_nbij' (fun p ↦ partitionOf (m - u * s) (p.parts - R))
    (fun q ↦ partitionOf m (q.parts + R)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [coe_filter, Set.mem_ofPred_eq, Partition.mem_atMostParts] at hp
    have hsum : (p.parts - R).sum = m - u * s := by
      have := congrArg Multiset.sum (tsub_add_cancel_of_le hp.2)
      rw [Multiset.sum_add, p.parts_sum, hRsum] at this
      omega
    rw [mem_coe, Partition.mem_atMostParts, parts_partitionOf_of_pos hsum fun x hx ↦
      p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), Multiset.card_sub hp.2,
      hRcard]
    omega
  · intro q hq
    rw [mem_coe, Partition.mem_atMostParts] at hq
    have hsum : (q.parts + R).sum = m := by
      rw [Multiset.sum_add, q.parts_sum, hRsum]
      omega
    have hpos : ∀ x ∈ q.parts + R, 0 < x := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact q.parts_pos hx
      · rw [Multiset.eq_of_mem_replicate hx]; omega
    rw [coe_filter, Set.mem_ofPred_eq, Partition.mem_atMostParts,
      parts_partitionOf_of_pos hsum hpos, Multiset.card_add, hRcard]
    exact ⟨by omega, Multiset.le_add_left _ _⟩
  · intro p hp
    rw [coe_filter, Set.mem_ofPred_eq] at hp
    have hsum : (p.parts - R).sum = m - u * s := by
      have := congrArg Multiset.sum (tsub_add_cancel_of_le hp.2)
      rw [Multiset.sum_add, p.parts_sum, hRsum] at this
      omega
    have hpos : ∀ x ∈ p.parts - R, 0 < x := fun x hx ↦
      p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    ext1
    simp only
    rw [parts_partitionOf_of_pos hsum hpos, tsub_add_cancel_of_le hp.2]
    exact parts_partitionOf_of_pos p.parts_sum fun x hx ↦ p.parts_pos hx
  · intro q hq
    have hsum : (q.parts + R).sum = m := by
      rw [Multiset.sum_add, q.parts_sum, hRsum]
      omega
    have hpos : ∀ x ∈ q.parts + R, 0 < x := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact q.parts_pos hx
      · rw [Multiset.eq_of_mem_replicate hx]; omega
    ext1
    simp only
    rw [parts_partitionOf_of_pos hsum hpos, add_tsub_cancel_right]
    exact parts_partitionOf_of_pos q.parts_sum fun x hx ↦ q.parts_pos hx

/-- Adding a part `b ≥ 1` (Erdős-Lehner, (4.44) and footnote 2): `q(N, j) ≤ q(N + b, j + 1)`. -/
theorem partitionNumberAtMost_le_add_part {N b j : ℕ} (hb : 1 ≤ b) :
    partitionNumberAtMost N j ≤ partitionNumberAtMost (N + b) (j + 1) := by
  classical
  refine card_le_card_of_injOn (fun q ↦ partitionOf (N + b) (b ::ₘ q.parts)) ?_ ?_
  · intro q hq
    rw [mem_coe, Partition.mem_atMostParts] at hq ⊢
    rw [parts_partitionOf_of_pos (by rw [Multiset.sum_cons, q.parts_sum, add_comm])
      (fun x hx ↦ by
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · omega
        · exact q.parts_pos hx), Multiset.card_cons]
    omega
  · intro q _ q' _ h
    have hpos : ∀ q : N.Partition, ∀ x ∈ b ::ₘ q.parts, 0 < x := fun q x hx ↦ by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · exact q.parts_pos hx
    have := congrArg Partition.parts h
    simp only at this
    rw [parts_partitionOf_of_pos (by rw [Multiset.sum_cons, q.parts_sum, add_comm]) (hpos q),
      parts_partitionOf_of_pos (by rw [Multiset.sum_cons, q'.parts_sum, add_comm]) (hpos q'),
      Multiset.cons_inj_right] at this
    exact Partition.ext this

/-- **Erdős-Lehner (4.43)**: summing all the parts of all the partitions of `m` into at most `k`
parts gives `m q(m, k) = ∑_{s=1}^{m} s ∑_{u=1}^{k} #{p : p has the part s at least u times}`. -/
theorem mul_partitionNumberAtMost_eq_sum (m k : ℕ) :
    m * partitionNumberAtMost m k = ∑ s ∈ Icc 1 m, s * ∑ u ∈ Icc 1 k,
      #{p ∈ Partition.atMostParts m k | Multiset.replicate u s ≤ p.parts} := by
  classical
  have hp : ∀ p ∈ Partition.atMostParts m k, m = ∑ s ∈ Icc 1 m, s *
      ∑ u ∈ Icc 1 k, if Multiset.replicate u s ≤ p.parts then 1 else 0 := by
    intro p hp
    rw [Partition.mem_atMostParts] at hp
    have hcount : ∀ s, ∑ u ∈ Icc 1 k, (if Multiset.replicate u s ≤ p.parts then 1 else 0) =
        p.parts.count s := by
      intro s
      rw [← card_filter]
      have : {u ∈ Icc 1 k | Multiset.replicate u s ≤ p.parts} = Icc 1 (p.parts.count s) := by
        ext u
        simp only [mem_filter, mem_Icc, ← Multiset.le_count_iff_replicate_le]
        have := Multiset.count_le_card s p.parts
        omega
      rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    simp_rw [hcount]
    conv_lhs => rw [← p.parts_sum, Finset.sum_multiset_count]
    refine (sum_subset (fun s hs ↦ ?_) (fun s _ hs ↦ ?_)).trans (sum_congr rfl fun s _ ↦ ?_)
    · rw [Multiset.mem_toFinset] at hs
      rw [mem_Icc]
      exact ⟨p.parts_pos hs, Partition.le_of_mem_parts hs⟩
    · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hs
      rw [hs, zero_nsmul]
    · rw [smul_eq_mul, mul_comm]
  calc m * partitionNumberAtMost m k = ∑ _p ∈ Partition.atMostParts m k, m := by
        rw [sum_const, smul_eq_mul, partitionNumberAtMost, mul_comm]
    _ = ∑ p ∈ Partition.atMostParts m k, ∑ s ∈ Icc 1 m, s *
          ∑ u ∈ Icc 1 k, if Multiset.replicate u s ≤ p.parts then 1 else 0 := sum_congr rfl hp
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← mul_sum, sum_comm]
        simp_rw [card_filter]

/-- **Erdős-Lehner (4.42)**: the sum of the distinct parts of the partitions of `m` into at most `k`
parts is `∑_{s=1}^{m} s #{p : s is a part of p}`. -/
theorem sum_sum_toFinset_eq (m k : ℕ) :
    ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, a = ∑ s ∈ Icc 1 m, s *
      #{p ∈ Partition.atMostParts m k | Multiset.replicate 1 s ≤ p.parts} := by
  classical
  have hp : ∀ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, a =
      ∑ s ∈ Icc 1 m, s * if Multiset.replicate 1 s ≤ p.parts then 1 else 0 := by
    intro p _
    simp_rw [mul_ite, mul_one, mul_zero, Multiset.replicate_one, Multiset.singleton_le]
    rw [← sum_filter]
    congr 1
    ext s
    simp only [Multiset.mem_toFinset, mem_filter, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨p.parts_pos h, Partition.le_of_mem_parts h⟩, h⟩, fun h ↦ h.2⟩
  rw [sum_congr rfl hp, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sum, card_filter]

/-! ### Lemma 4.2 -/

/-- **Erdős-Lehner (4.44) and (4.45)**: when `1 ≤ k` and `4k³ ≤ m` (the precise form of
`k = o(m^(1/3))` used), `m q(m, k)` is at most four times the sum of the distinct parts of the
partitions of `m` into at most `k` parts. In (4.43), the terms of a part `s` other than the first
are `q(m - u s, k - u) ≤ q(m - s, k - u + 1)` for `u ≥ 2`; for `2s < m`, (4.31) bounds their sum
by twice the first term `q(m - s, k - 1)` (the source states "less than `3 p_{k-2}(n-s)`", and its
computation gives the bound `2 p_{k-2}(n-s)` proved here), and for `2s ≥ m` only `u = 2` remains.

Departure from the source: the source says that for `s ≥ m/2` the right member of (4.43) reduces
to its first term; for `2s = m` the term `q(0, k - 2) = 1` of `u = 2` remains, and it is bounded by
the first term through the inequality `q(m - 2s, k - 2) ≤ q(m - s, k - 1)` of (4.44). -/
theorem mul_partitionNumberAtMost_le_four_mul_sum {m k : ℕ} (hk : 1 ≤ k) (hkm : 4 * k ^ 3 ≤ m) :
    m * partitionNumberAtMost m k ≤
      4 * ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, a := by
  classical
  set r : ℕ → ℕ → ℕ := fun s u ↦
    #{p ∈ Partition.atMostParts m k | Multiset.replicate u s ≤ p.parts} with hr
  rw [mul_partitionNumberAtMost_eq_sum, sum_sum_toFinset_eq, mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  rw [mem_Icc] at hs
  change s * ∑ u ∈ Icc 1 k, r s u ≤ 4 * (s * r s 1)
  rw [mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  -- the first term
  have hr1 : r s 1 = partitionNumberAtMost (m - s) (k - 1) := by
    rw [hr]
    simpa using card_replicate_le_parts (k := k) hs.1 hk (by simpa using hs.2)
  -- the other terms
  have hru : ∀ u ∈ Icc 2 k, r s u ≤ partitionNumberAtMost (m - s) (k + 1 - u) := by
    intro u hu
    rw [mem_Icc] at hu
    by_cases hum : u * s ≤ m
    · rw [hr]
      simp only
      rw [card_replicate_le_parts hs.1 hu.2 hum]
      have h := partitionNumberAtMost_le_add_part (N := m - u * s) (b := (u - 1) * s)
        (j := k - u) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
      have e1 : m - u * s + (u - 1) * s = m - s := by
        have : (u - 1) * s + s = u * s := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rwa [e1, show k - u + 1 = k + 1 - u by omega] at h
    · have : r s u = 0 := by
        rw [hr]
        simp only
        rw [Finset.card_eq_zero, filter_eq_empty_iff]
        intro p _ hle
        exact hum (mul_le_of_replicate_le_parts hle)
      rw [this]
      exact Nat.zero_le _
  have hsplit : ∑ u ∈ Icc 1 k, r s u = r s 1 + ∑ u ∈ Icc 2 k, r s u := by
    have : Icc 1 k = insert 1 (Icc 2 k) := (Finset.insert_Icc_add_one_left_eq_Icc hk).symm
    rw [this, sum_insert (by simp)]
  rw [hsplit]
  by_cases h2s : 2 * s < m
  · -- the geometric series
    have hgeo : ∑ u ∈ Icc 2 k, r s u ≤ 2 * partitionNumberAtMost (m - s) (k - 1) := by
      calc ∑ u ∈ Icc 2 k, r s u ≤ ∑ u ∈ Icc 2 k, partitionNumberAtMost (m - s) (k + 1 - u) :=
            sum_le_sum hru
        _ = ∑ i ∈ Icc 1 (k - 1), partitionNumberAtMost (m - s) i := by
            refine sum_nbij' (fun u ↦ k + 1 - u) (fun i ↦ k + 1 - i) ?_ ?_ ?_ ?_ ?_
            · intro u hu; simp only [mem_Icc] at hu ⊢; omega
            · intro i hi; simp only [mem_Icc] at hi ⊢; omega
            · intro u hu; simp only [mem_Icc] at hu; omega
            · intro i hi; simp only [mem_Icc] at hi; omega
            · intro u _; rfl
        _ ≤ ∑ i ∈ range (k - 1 + 1), partitionNumberAtMost (m - s) i := by
            refine sum_le_sum_of_subset fun i hi ↦ ?_
            rw [mem_Icc] at hi
            rw [mem_range]
            omega
        _ ≤ 2 * partitionNumberAtMost (m - s) (k - 1) := by
            refine sum_partitionNumberAtMost_le ?_
            have : (k - 1) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (Nat.sub_le k 1) 3
            omega
    rw [hr1]
    omega
  · -- `2s ≥ m`: only `u = 2` remains
    have hrest : ∑ u ∈ Icc 2 k, r s u ≤ partitionNumberAtMost (m - s) (k - 1) := by
      calc ∑ u ∈ Icc 2 k, r s u
          ≤ ∑ u ∈ Icc 2 k, if u = 2 then partitionNumberAtMost (m - s) (k - 1) else 0 := by
            refine sum_le_sum fun u hu ↦ ?_
            split_ifs with hu2
            · subst hu2
              simpa [show k + 1 - 2 = k - 1 by omega] using hru 2 hu
            · rw [mem_Icc] at hu
              have hzero : r s u = 0 := by
                rw [hr]
                simp only
                rw [Finset.card_eq_zero, filter_eq_empty_iff]
                intro p _ hle
                have := mul_le_of_replicate_le_parts hle
                have : 3 * s ≤ u * s := Nat.mul_le_mul_right _ (by omega)
                omega
              rw [hzero]
        _ ≤ partitionNumberAtMost (m - s) (k - 1) := by
            rw [sum_ite_eq']
            split_ifs <;> simp
    rw [hr1]
    omega

/-- **Erdős-Lehner, Lemma 4.2**: for `1 ≤ k` and `4k³ ≤ m`,
`m q(m, k) ≤ 4 (k+1) k q(m, k+1)`. Splitting each distinct part `a` of each partition into at most
`k` parts into two gives at least `a/2` partitions into at most `k + 1` parts (4.41), each
obtained at most `C(k+1, 2)` times, and the distinct parts sum to at least `m q(m, k) / 4`
(4.45).

Departure from the source: the source states `p_k(n) > ½ (n/k²) p_{k-1}(n)` (4.2). Its proof
combines (4.41) and (4.45) into "at least `¼ n p_{k-1}(n)` partitions" and concludes from
`¼ n p_{k-1}(n) < p_k(n) C(k, 2)`; this drops the factor `½` of (4.41), with which the count is at
least `½ · ¼ n p_{k-1}(n) = ⅛ n p_{k-1}(n)`. So the argument gives `⅛ n p_{k-1}(n) <
p_k(n) C(k, 2)`, that is the factor `¼` in place of `½`, and this is the form proved here;
Corollary 4.3 and Lemma 4.4 need only some constant. -/
theorem mul_partitionNumberAtMost_le {m k : ℕ} (hk : 1 ≤ k) (hkm : 4 * k ^ 3 ≤ m) :
    m * partitionNumberAtMost m k ≤ 4 * (k + 1) * k * partitionNumberAtMost m (k + 1) := by
  have h1 := mul_partitionNumberAtMost_le_four_mul_sum hk hkm
  have h2 : ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, a ≤
      2 * ∑ p ∈ Partition.atMostParts m k, ∑ a ∈ p.parts.toFinset, (a / 2 + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun a _ ↦ by omega
  have h3 := sum_sum_div_two_add_one_le m k
  have h4 : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
      Nat.add_sub_cancel]
  calc m * partitionNumberAtMost m k
      ≤ 4 * (2 * ((k + 1).choose 2 * partitionNumberAtMost m (k + 1))) := by
        refine h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3)))
    _ = 4 * (k + 1) * k * partitionNumberAtMost m (k + 1) := by
        rw [← mul_assoc 2, h4]; ring

end Nat.FewParts
