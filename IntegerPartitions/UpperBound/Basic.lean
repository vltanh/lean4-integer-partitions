module

public import IntegerPartitions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues

/-! # The elementary upper bound `log p(m) ≤ π √(2m/3)`

The proof is Flajolet and Sedgewick's saddle-point bound ((63) and (66) of *Analytic
Combinatorics*, Section VIII.6): for `0 ≤ x < 1`,

* `p(m) x^m ≤ ∏_{k=1}^{m} (1 - x^k)⁻¹`, since the right side is a power series in `x` with
  nonnegative coefficients whose coefficient of `x^m` is `p(m)`;
* `log ∏_{k=1}^{N} (1 - x^k)⁻¹ = ∑_k ∑_{j ≥ 1} x^(kj)/j ≤ (π²/6) x/(1 - x)`, from
  `1 - x^j ≥ j x^(j-1) (1 - x)` and `∑ 1/j² = π²/6`;

so that `log p(m) ≤ m t + (π²/6)/(e^t - 1) ≤ m t + π²/(6t)` at `x = e^{-t}`, which is
`π √(2m/3)` at `t = π/√(6m)`. Hence `q(m, n) ≤ p(m) ≤ exp(π √(2m/3))`. Flajolet and Sedgewick take
`x = 1 - π/√(6m)` (their (65)) and state the bound with a factor `1 + o(1)` in the exponent (66);
at `x = e^{-t}` the same two steps give it with none.

## Main statements

* `Nat.partitionNumber_mul_pow_le_prod`, `Nat.log_prod_inv_one_sub_pow_le`: the two steps.
* `Nat.partitionNumber_le_exp`, `Nat.log_partitionNumber_le`: the bound.
* `Nat.partitionNumberAtMost_le_exp`: the bound for `q(m, n)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, (63)-(66).
-/

@[expose] public section

open Finset Real

namespace Nat

theorem partitionNumber_pos (m : ℕ) : 0 < partitionNumber m :=
  Fintype.card_pos

/-- The multiplicities of the parts `1, …, m` of a partition of `m` determine it. -/
private theorem upperBound_count_injective (m : ℕ) :
    Function.Injective fun (p : m.Partition) (i : Fin m) ↦ p.parts.count ((i : ℕ) + 1) := by
  intro p q h
  ext1
  refine Multiset.ext.2 fun a ↦ ?_
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.2 fun h ↦ (p.parts_pos h).ne' rfl,
      Multiset.count_eq_zero.2 fun h ↦ (q.parts_pos h).ne' rfl]
  rcases le_or_gt a m with ham | ham
  · have := congrFun h ⟨a - 1, by omega⟩
    simp only [Nat.sub_add_cancel ha] at this
    exact this
  · rw [Multiset.count_eq_zero.2 fun h ↦ (p.le_of_mem_parts h).not_gt ham,
      Multiset.count_eq_zero.2 fun h ↦ (q.le_of_mem_parts h).not_gt ham]

/-- `p(m) x^m ≤ ∏_{k=1}^{m} (1 - x^k)⁻¹` for `0 ≤ x < 1`: each factor is at least
`∑_{j ≤ m} x^(kj)`, and the expanded product of these sums has nonnegative terms, among them a term
`x^m` for each partition of `m`, indexed by the multiplicities of its parts `1, …, m`. -/
theorem partitionNumber_mul_pow_le_prod {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    (partitionNumber m : ℝ) * x ^ m ≤ ∏ k ∈ Icc 1 m, (1 - x ^ k)⁻¹ := by
  have hgeom : ∀ k ∈ Icc 1 m, ∑ j ∈ range (m + 1), (x ^ k) ^ j ≤ (1 - x ^ k)⁻¹ := fun k hk ↦
    sum_le_hasSum _ (fun j _ ↦ by positivity) (hasSum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ hx0 hx1 (by have := (mem_Icc.1 hk).1; omega)))
  refine le_trans ?_ (prod_le_prod₀ (fun k _ ↦ by positivity) hgeom)
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ ∑ j ∈ range (m + 1), (x ^ (1 + i)) ^ j), prod_univ_sum]
  set mult : m.Partition → Fin m → ℕ := fun p i ↦ p.parts.count ((i : ℕ) + 1)
  have hmem : ∀ p, mult p ∈ Fintype.piFinset fun _ : Fin m ↦ range (m + 1) := fun p ↦ by
    refine Fintype.mem_piFinset.2 fun i ↦ mem_range.2 (Nat.lt_succ_of_le ?_)
    refine (Multiset.count_le_card _ _).trans ?_
    have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx ↦ p.parts_pos hx
    simpa [p.parts_sum] using h
  have hval : ∀ p, ∏ i : Fin m, (x ^ (1 + (i : ℕ))) ^ mult p i = x ^ m := fun p ↦ by
    simp_rw [← pow_mul]
    rw [prod_pow_eq_pow_sum]
    congr 1
    -- `∑_{a = 1}^{m} a ⋅ count a = m` (`Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag`)
    have h := (mem_finsuppAntidiag.1 p.toFinsuppAntidiag_mem_finsuppAntidiag).1
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      ← Fin.sum_univ_eq_sum_range] at h
    conv_rhs => rw [← h]
    simp [mult, Partition.toFinsuppAntidiag, mul_comm, add_comm]
  calc (partitionNumber m : ℝ) * x ^ m = ∑ p : m.Partition, x ^ m := by
        rw [sum_const, Finset.card_univ, nsmul_eq_mul, partitionNumber]
    _ = ∑ f ∈ univ.image mult, ∏ i : Fin m, (x ^ (1 + (i : ℕ))) ^ f i := by
        rw [sum_image fun p _ q _ h ↦ upperBound_count_injective m h]
        exact sum_congr rfl fun p _ ↦ (hval p).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun p _ ↦ hmem p)
        fun _ _ _ ↦ by positivity

/-- `x^(j+1)/(1 - x^(j+1)) ≤ x/((j+1)(1 - x))` for `0 ≤ x < 1`: it is
`1 - x^(j+1) ≥ (j+1) x^j (1 - x)`, since `1 - x^(j+1) = (1 - x) ∑_{i ≤ j} x^i` and each `x^i` is
at least `x^j`. -/
private theorem upperBound_pow_div_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (j : ℕ) :
    x ^ (j + 1) / (1 - x ^ (j + 1)) ≤ x / ((j + 1) * (1 - x)) := by
  have hy : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hgeom := mul_neg_geom_sum x (j + 1)
  have hsum : ((j : ℝ) + 1) * x ^ j ≤ ∑ i ∈ range (j + 1), x ^ i := by
    have h := card_nsmul_le_sum (range (j + 1)) (fun i ↦ x ^ i) (x ^ j) fun i hi ↦
      pow_le_pow_of_le_one hx0 hx1.le (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simpa using h
  rw [div_le_div_iff₀ (by linarith) (mul_pos (by positivity) (by linarith))]
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  calc x ^ (j + 1) * ((j + 1) * (1 - x)) = x * (1 - x) * (((j : ℝ) + 1) * x ^ j) := by ring
    _ ≤ x * (1 - x) * ∑ i ∈ range (j + 1), x ^ i := mul_le_mul_of_nonneg_left hsum h1
    _ = x * (1 - x ^ (j + 1)) := by rw [← hgeom]; ring

/-- **The upper half of Flajolet and Sedgewick's (63)**, for the partial products:
`log ∏_{k=1}^{N} (1 - x^k)⁻¹ ≤ (π²/6) x/(1 - x)` for `0 ≤ x < 1`. The logarithm is
`∑_k ∑_{j ≥ 1} x^(kj)/j`, the inner sums over `k` are at most `x^j/(1 - x^j) ≤ x/(j (1 - x))` (their
`j x^{j-1} < 1 + x + ⋯ + x^{j-1}`), and `∑_{j ≥ 1} 1/j² = π²/6` (`hasSum_zeta_two`). -/
theorem log_prod_inv_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    Real.log (∏ k ∈ Icc 1 N, (1 - x ^ k)⁻¹) ≤ π ^ 2 / 6 * (x / (1 - x)) := by
  have hxk : ∀ k ∈ Icc 1 N, x ^ k < 1 := fun k hk ↦
    pow_lt_one₀ hx0 hx1 (by have := (mem_Icc.1 hk).1; omega)
  rw [Real.log_prod fun k hk ↦ inv_ne_zero (by linarith [hxk k hk])]
  simp_rw [Real.log_inv]
  have hlog : ∀ k ∈ Icc 1 N,
      HasSum (fun j : ℕ ↦ (x ^ k) ^ (j + 1) / (j + 1)) (-Real.log (1 - x ^ k)) := fun k hk ↦
    Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_nonneg (by positivity)]; exact hxk k hk)
  have hzeta : HasSum (fun j : ℕ ↦ x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2))
      (x / (1 - x) * (π ^ 2 / 6)) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [range_one, sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
    simpa using h.mul_left (x / (1 - x))
  refine (hasSum_le (fun j ↦ ?_) (hasSum_sum hlog) hzeta).trans_eq (by ring)
  have hy0 : 0 ≤ x ^ (j + 1) := by positivity
  have hy1 : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hgeom : ∑ k ∈ Icc 1 N, (x ^ (j + 1)) ^ k ≤ x ^ (j + 1) / (1 - x ^ (j + 1)) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp_rw [pow_add, pow_one, ← mul_sum]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun i _ ↦ by positivity)
      (hasSum_geometric_of_lt_one hy0 hy1)) hy0
  have hj : (0 : ℝ) < j + 1 := by positivity
  calc ∑ k ∈ Icc 1 N, (x ^ k) ^ (j + 1) / ((j : ℝ) + 1)
      = (∑ k ∈ Icc 1 N, (x ^ (j + 1)) ^ k) / ((j : ℝ) + 1) := by
        rw [sum_div]
        exact sum_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ x / (((j : ℝ) + 1) * (1 - x)) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right
          (hgeom.trans (upperBound_pow_div_one_sub_pow_le hx0 hx1 j)) hj.le
    _ = x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2) := by
        field_simp

/-- **The elementary bound** `p(m) ≤ exp(π √(2m/3))`, by Flajolet and Sedgewick's saddle-point
bound (66) at `x = e^{-t}` with `t = π/√(6m)`: `p(m) e^{-mt} ≤ exp((π²/6) x/(1 - x))` and
`x/(1 - x) = 1/(e^t - 1) ≤ 1/t`, so that `p(m) ≤ exp(m t + π²/(6t)) = exp(π √(2m/3))`. -/
theorem partitionNumber_le_exp (m : ℕ) :
    (partitionNumber m : ℝ) ≤ Real.exp (π * √(2 * m / 3)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [partitionNumber, Fintype.card_unique]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set r := √(2 * m / 3)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * m / 3 := Real.sq_sqrt (by positivity)
  -- `t = π/√(6m) = π/(3 √(2m/3))`
  set t := Real.pi / (3 * r) with ht_def
  have ht : 0 < t := _root_.div_pos Real.pi_pos (by positivity)
  set x := Real.exp (-t) with hx_def
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hprod : 0 < ∏ k ∈ Icc 1 m, (1 - x ^ k)⁻¹ := prod_pos fun k hk ↦
    inv_pos.2 (by linarith [pow_lt_one₀ (n := k) hx0.le hx1 (by have := (mem_Icc.1 hk).1; omega)])
  have h1 := partitionNumber_mul_pow_le_prod hx0.le hx1 m
  have h2 := (Real.log_le_iff_le_exp hprod).1 (log_prod_inv_one_sub_pow_le hx0.le hx1 m)
  -- `x/(1 - x) = 1/(e^t - 1) ≤ 1/t`
  have h3 : x / (1 - x) ≤ 1 / t := by
    rw [div_le_div_iff₀ (by linarith) ht, one_mul]
    have h := Real.add_one_le_exp t
    have hxe : x * Real.exp t = 1 := by rw [hx_def, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hxm : x ^ m = Real.exp (-(m * t)) := by
    rw [hx_def, ← Real.exp_natCast_mul]
    ring_nf
  have h4 : (partitionNumber m : ℝ) ≤ Real.exp (m * t + Real.pi ^ 2 / 6 * (1 / t)) := by
    rw [Real.exp_add]
    have h5 : (partitionNumber m : ℝ) * Real.exp (-(m * t)) ≤
        Real.exp (Real.pi ^ 2 / 6 * (1 / t)) :=
      (hxm ▸ h1).trans (h2.trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left h3 (by positivity))))
    calc (partitionNumber m : ℝ)
        = (partitionNumber m : ℝ) * Real.exp (-(m * t)) * Real.exp (m * t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (Real.pi ^ 2 / 6 * (1 / t)) * Real.exp (m * t) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp (m * t) * Real.exp (Real.pi ^ 2 / 6 * (1 / t)) := mul_comm _ _
  refine h4.trans_eq (congrArg Real.exp ?_)
  rw [ht_def]
  field_simp
  nlinarith [hr2]

/-- **The elementary bound** `log p(m) ≤ π √(2m/3)`. -/
theorem log_partitionNumber_le (m : ℕ) : Real.log (partitionNumber m) ≤ π * √(2 * m / 3) :=
  (Real.log_le_iff_le_exp (by exact_mod_cast partitionNumber_pos m)).2 (partitionNumber_le_exp m)

/-- `q(m, n) ≤ p(m) ≤ exp(π √(2m/3))`. -/
theorem partitionNumberAtMost_le_exp (m n : ℕ) :
    (partitionNumberAtMost m n : ℝ) ≤ Real.exp (π * √(2 * m / 3)) :=
  le_trans (by exact_mod_cast Finset.card_filter_le _ _) (partitionNumber_le_exp m)

end Nat
