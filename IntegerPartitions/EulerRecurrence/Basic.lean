module

public import IntegerPartitions.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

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
open scoped PowerSeries.WithPiTopology

namespace Nat

/-- `p(0) = 1`. -/
theorem partitionNumber_zero : partitionNumber 0 = 1 :=
  Fintype.card_unique

/-- `p(1) = 1`. -/
theorem partitionNumber_one : partitionNumber 1 = 1 :=
  Fintype.card_unique

/-- `p(2) = 2`: the partitions `2` and `1 + 1`. -/
theorem partitionNumber_two : partitionNumber 2 = 2 := by
  let q : Partition 2 := ⟨{1, 1}, by simp, by simp⟩
  have key : ∀ p : Partition 2, p = Partition.indiscrete 2 ∨ p = q := by
    intro p
    have hs := p.parts_sum
    have hcard : Multiset.card p.parts ≤ 2 := by
      have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx ↦ p.parts_pos hx
      simpa [hs] using h
    rcases (by omega : Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 ∨
      Multiset.card p.parts = 2) with hc | hc | hc
    · rw [Multiset.card_eq_zero.1 hc, Multiset.sum_zero] at hs
      omega
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
      rw [ha, Multiset.sum_singleton] at hs
      left
      ext1
      rw [Partition.indiscrete_parts two_ne_zero, ha, hs]
    · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 hc
      have ha : 0 < a := p.parts_pos (by simp [hab])
      have hb : 0 < b := p.parts_pos (by simp [hab])
      rw [hab, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
      right
      ext1
      change p.parts = {1, 1}
      rw [hab, show a = 1 by omega, show b = 1 by omega]
  have hne : Partition.indiscrete 2 ≠ q := fun h ↦ by
    have h' := congrArg (fun p : Partition 2 ↦ Multiset.card p.parts) h
    simp [q] at h'
  rw [partitionNumber, ← Finset.card_univ,
    show (univ : Finset (Partition 2)) = {Partition.indiscrete 2, q} from
      (eq_univ_of_forall fun p ↦ by simpa using key p).symm,
    card_pair hne]

/-- The partition generating function times the pentagonal series is `1`:
`(∑ p(n) X^n) ⋅ ∑_k (-1)^k X^(k(3k-1)/2) = 1`. The generating function is Mathlib's product
`∏_{i ≥ 1} ∑_j X^(ij)` (`Nat.Partition.hasProd_powerSeriesMk_card_restricted`, the case of
`Nat.Partition.hasProd_genFun` with every part allowed), the pentagonal series is
`∏_{i ≥ 1} (1 - X^i)` by Mathlib's pentagonal number theorem
(`PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`), and the product of the two factors of index
`i` is the geometric series of `X^i` times `1 - X^i`, which is `1`. -/
theorem partitionSeries_mul_pentagonalSeries :
    PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have hP := Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)
  have hQ := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h := hP.mul hQ
  have hP' : PowerSeries.mk (fun n ↦ (#(Partition.restricted n (fun _ ↦ True)) : ℤ)) =
      PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) := by
    congr 1
    ext n
    simp [Partition.restricted, partitionNumber]
  rw [hP'] at h
  refine h.unique ?_
  convert hasProd_one with i
  simp only [ite_true]
  simpa [pow_mul] using PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (f := (X : ℤ⟦X⟧) ^ (i + 1)) (by simp)

/-- `|k| ≤ k(3k-1)/2` for every integer `k`. -/
private theorem natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with hk | hk
  · have hk' : k = 0 ∨ 1 ≤ k := by omega
    zify
    rw [abs_of_nonneg hk]
    rcases hk' with rfl | hk'
    · simp
    · nlinarith
  · zify
    rw [abs_of_neg hk]
    nlinarith

/-- The coefficient of `X^m` in `(∑ p(n) X^n) ⋅ ∑_k (-1)^k X^(k(3k-1)/2)`, as a sum over
`|k| ≤ m`. -/
private theorem sum_pentagonal_eq_coeff (m : ℕ) :
    ∑ k ∈ Icc (-(m : ℤ)) m, ((k.negOnePow : ℤ) *
        if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0) =
      coeff m (PowerSeries.mk (fun n ↦ (partitionNumber n : ℤ)) * pentagonalSeries ℤ) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (pentagonalSeries ℤ) * coeff j (PowerSeries.mk _))]
  simp only [coeff_mk]
  simp_rw [coeff_pentagonalSeries_mul_eq_extend _ _ (fun j ↦ (partitionNumber (m - j) : ℤ))]
  refine sum_bij_ne_zero (fun k _ _ ↦ pentagonal k) (fun k _ hk ↦ ?_)
    (fun k _ _ k' _ _ h ↦ pentagonal_injective h) (fun j hj hg ↦ ?_) (fun k _ hk ↦ ?_)
  · rw [mem_range]
    by_contra h
    exact hk (by rw [ite_eq_right (by omega), mul_zero])
  · by_cases hj' : ∃ k, pentagonal k = j
    · obtain ⟨k, rfl⟩ := hj'
      have hkm : pentagonal k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      refine ⟨k, mem_Icc.2 ?_, ?_, rfl⟩
      · have := natAbs_le_pentagonal k
        omega
      · rw [pentagonal_injective.extend_apply] at hg
        simpa [ite_eq_left hkm] using hg
    · exact absurd (Function.extend_apply' _ _ _ hj') hg
  · have hkm : pentagonal k ≤ m := by
      by_contra h
      exact hk (by rw [ite_eq_right h, mul_zero])
    rw [pentagonal_injective.extend_apply, ite_eq_left hkm, Int.cast_id]

/-- **Euler's recurrence**, as a finite sum: for `m ≥ 1`,
`p(m) = ∑_{0 < |k| ≤ m} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero.
The terms with `|k| > m` are zero too, since `k(3k-1)/2 ≥ |k|` for `k ≠ 0`. It is the coefficient
of `X^m` in `partitionSeries_mul_pentagonalSeries`, whose term `k = 0` is `p(m)`. -/
theorem partitionNumber_eq_sum_pentagonal {m : ℕ} (hm : 0 < m) :
    (partitionNumber m : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        ((k - 1).negOnePow : ℤ) *
          if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0 := by
  have h := sum_pentagonal_eq_coeff m
  rw [partitionSeries_mul_pentagonalSeries, coeff_one, ite_eq_right hm.ne',
    ← add_sum_erase _ _ (mem_Icc.2 ⟨by omega, by omega⟩ : (0 : ℤ) ∈ Icc (-(m : ℤ)) m)] at h
  have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
  have hsub : ∀ k : ℤ, ((k - 1).negOnePow : ℤ) = -(k.negOnePow : ℤ) := fun k ↦ by
    rw [Int.negOnePow_sub, Int.negOnePow_one]
    simp
  simp only [h0, Int.negOnePow_zero, Units.val_one, Nat.zero_le, ite_eq_left, Nat.sub_zero,
    one_mul] at h
  simp_rw [hsub, neg_mul, sum_neg_distrib]
  linarith

/-- **Euler's recurrence**, as a sum over all nonzero integers `k`: for `m ≥ 1`,
`p(m) = ∑_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero. The
terms with `|k| > m` vanish, so this is the finite sum of `partitionNumber_eq_sum_pentagonal`. -/
theorem hasSum_pentagonal_partitionNumber {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦ ((k.val - 1).negOnePow : ℤ) *
      if pentagonal k.val ≤ m then (partitionNumber (m - pentagonal k.val) : ℤ) else 0)
      (partitionNumber m) := by
  rw [partitionNumber_eq_sum_pentagonal hm]
  set f : ℤ → ℤ := fun k ↦ ((k - 1).negOnePow : ℤ) *
    if pentagonal k ≤ m then (partitionNumber (m - pentagonal k) : ℤ) else 0
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (s := ((Icc (-(m : ℤ)) m).erase 0).subtype (· ≠ 0)) (f := fun k : {k : ℤ // k ≠ 0} ↦ f k.val)
    fun k hk ↦ by
      have hk' : k.val ∉ Icc (-(m : ℤ)) m := fun h ↦
        hk (mem_subtype.2 (mem_erase.2 ⟨k.property, h⟩))
      have := natAbs_le_pentagonal k.val
      rw [mem_Icc] at hk'
      simp only [f]
      rw [ite_eq_right (by omega), mul_zero]
  rwa [sum_subtype_eq_sum_filter f, filter_true_of_mem fun k hk ↦ ne_of_mem_erase hk] at h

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
