module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-! # Bonferroni's inequalities

Attach to each object `a` of a finset `s` a finset `D a ⊆ U`. The inclusion-exclusion formula

`#{a ∈ s | D a = ∅} = ∑_{T ⊆ U} (-1)^{#T} #{a ∈ s | T ⊆ D a}`

truncated to the sets `T` of at most `J` elements overestimates its left side when `J` is even and
underestimates it when `J` is odd: these are Bonferroni's inequalities, which Erdős and Lehner
(*The distribution of the number of summands in the partitions of a positive integer*, Duke Math.
J. 8 (1941), (2.2)) cite as the principle of Bruns' method (Landau, *Vorlesungen über
Zahlentheorie* I, p. 75). The proof is the standard one: exchanging the sums, the truncated sum
is `∑_{a ∈ s} ∑_{r ≤ J} (-1)^r C(#(D a), r)`, and for `#(D a) = d + 1` the inner sum is
`(-1)^J C(d, J)`, of the sign of `(-1)^J`.

## Main statements

* `Finset.bonferroni_even`: the truncation at an even `J` is an upper bound.
* `Finset.bonferroni_odd`: the truncation at an odd `J` is a lower bound.
-/

@[expose] public section

open Finset

namespace Finset

variable {α β : Type*} [DecidableEq β]

/-- The truncated alternating sum of the numbers of subsets of `D`: `1` if `D` is empty, and
`(-1)^J C(#D - 1, J)` otherwise. -/
private theorem sum_range_neg_one_pow_mul_card_powersetCard (D : Finset β) (J : ℕ) :
    ∑ r ∈ range (J + 1), (-1 : ℤ) ^ r * #(D.powersetCard r) =
      if D = ∅ then 1 else (-1) ^ J * ((#D - 1).choose J : ℤ) := by
  simp_rw [card_powersetCard]
  split_ifs with h
  · subst h
    rw [sum_range_succ']
    simp
  · obtain ⟨d, hd⟩ : ∃ d, #D = d + 1 :=
      Nat.exists_eq_add_one.2 (card_pos.2 (ne_empty_iff_nonempty.1 h))
    rw [hd, Nat.add_sub_cancel]
    exact Int.alternating_sum_range_choose_eq_choose

/-- Exchange of the sums in the truncated inclusion-exclusion formula. -/
private theorem sum_powersetCard_card_filter_subset {s : Finset α} {U : Finset β} {D : α → Finset β}
    (hD : ∀ a ∈ s, D a ⊆ U) (r : ℕ) :
    ∑ T ∈ U.powersetCard r, (#{a ∈ s | T ⊆ D a} : ℤ) = ∑ a ∈ s, (#((D a).powersetCard r) : ℤ) := by
  simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  have h : (D a).powersetCard r = {T ∈ U.powersetCard r | T ⊆ D a} := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h ↦ ⟨⟨h.1.trans (hD a ha), h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [h, card_filter]
  push_cast
  rfl

/-- The truncated inclusion-exclusion sum, object by object. -/
private theorem sum_range_neg_one_pow_mul_sum_card_filter {s : Finset α} {U : Finset β}
    {D : α → Finset β} (hD : ∀ a ∈ s, D a ⊆ U) (J : ℕ) :
    ∑ r ∈ range (J + 1), (-1 : ℤ) ^ r * ∑ T ∈ U.powersetCard r, (#{a ∈ s | T ⊆ D a} : ℤ) =
      ∑ a ∈ s, if D a = ∅ then 1 else (-1) ^ J * ((#(D a) - 1).choose J : ℤ) := by
  simp_rw [sum_powersetCard_card_filter_subset hD, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_range_neg_one_pow_mul_card_powersetCard (D a) J

private theorem card_filter_eq_empty_eq_sum {s : Finset α} {D : α → Finset β} :
    (#{a ∈ s | D a = ∅} : ℤ) = ∑ a ∈ s, if D a = ∅ then 1 else 0 := by
  rw [card_filter]
  push_cast
  rfl

/-- **Bonferroni's inequality** at an even truncation `J = 2ν`: the number of objects `a` with
`D a = ∅` is at most `∑_{r ≤ 2ν} (-1)^r ∑_{#T = r} #{a | T ⊆ D a}`. -/
theorem bonferroni_even {s : Finset α} {U : Finset β} {D : α → Finset β}
    (hD : ∀ a ∈ s, D a ⊆ U) (ν : ℕ) :
    (#{a ∈ s | D a = ∅} : ℤ) ≤
      ∑ r ∈ range (2 * ν + 1), (-1) ^ r * ∑ T ∈ U.powersetCard r, (#{a ∈ s | T ⊆ D a} : ℤ) := by
  rw [sum_range_neg_one_pow_mul_sum_card_filter hD, card_filter_eq_empty_eq_sum]
  refine sum_le_sum fun a _ ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [pow_mul, neg_one_sq, one_pow, one_mul]
    positivity

/-- **Bonferroni's inequality** at an odd truncation `J = 2ν + 1`: the number of objects `a` with
`D a = ∅` is at least `∑_{r ≤ 2ν+1} (-1)^r ∑_{#T = r} #{a | T ⊆ D a}`. -/
theorem bonferroni_odd {s : Finset α} {U : Finset β} {D : α → Finset β}
    (hD : ∀ a ∈ s, D a ⊆ U) (ν : ℕ) :
    ∑ r ∈ range (2 * ν + 2), (-1) ^ r * ∑ T ∈ U.powersetCard r, (#{a ∈ s | T ⊆ D a} : ℤ) ≤
      #{a ∈ s | D a = ∅} := by
  rw [sum_range_neg_one_pow_mul_sum_card_filter hD, card_filter_eq_empty_eq_sum]
  refine sum_le_sum fun a _ ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_nonpos]
    positivity

end Finset
