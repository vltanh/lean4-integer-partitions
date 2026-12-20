module

public import IntegerPartitions.Szekeres.BaseCase
public import IntegerPartitions.Szekeres.LargeParts
import IntegerPartitions.Recurrence.Basic

/-! # The induction on the relative error (Canfield's Steps 9, 10, 15, 16, 19, 20, 22)

Canfield bounds the relative error `b(m, n) = q(m, n)/Φ(m, n) - 1` by `C n^α/m^β` (Step 9) by
induction: on an initial segment `m^{δ1} ≤ n ≤ m^{δ2}` from the base case (Step 10); for
`m^{δ2} < n ≤ 25 √m log m` from the recursion of Step 11 and the product expansion of Steps 14 and
18, using the lower bounds of the crucial difference `α e^{-g'}/n - β e^{-v} n/m` for small
`u ≤ ε0` (Step 15) and large `u ≥ ε0` (Step 19); and for `n > 25 √m log m` by his Lemma (Step 21).
With `α = 1/3 + ε`, `β = 1/3`, `δ2 = 1/4` and `δ1 = β/(1 + α)` (Step 22) this gives
`b(m, n) = O(m^{-1/6+ε})` for `n ≥ m^{1/6}`.

## Main statements

* `Nat.Szekeres.IsSolution.initial_segment`: Steps 9 and 10.
* `Nat.Szekeres.IsSolution.crucial_small`, `Nat.Szekeres.IsSolution.crucial_large`: Steps 15
  and 19.
* `Nat.Szekeres.IsSolution.inductive_step`: Steps 16 and 20.
* `Nat.Szekeres.IsSolution.szekeres`: Step 22, Szekeres's formula for a solution of (1.3).

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 9-22.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

lemma partitionNumberAtMost_pos {m n : ℕ} (hn : 1 ≤ n) : 0 < partitionNumberAtMost m n := by
  rw [partitionNumberAtMost, Finset.card_pos]
  refine ⟨Partition.indiscrete m, Partition.mem_atMostParts.2 ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · exact (Partition.card_parts_le _).trans (Nat.zero_le _)
  · rw [Partition.indiscrete_parts hm]; simpa using hn

/-- `|e^x - 1| ≤ |x| e^{|x|}`. -/
lemma abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h := Real.add_one_le_exp x
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- `n³/m ≤ n^α/m^β` when `n⁴ ≤ m` and `(3 - α)/4 ≤ 1 - β` (Canfield's Step 10,
`(3 - α) δ2 ≤ 1 - β` with `δ2 = 1/4`). -/
lemma pow_three_div_le {m n α β : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h4 : n ^ 4 ≤ m) (hα3 : α ≤ 3)
    (h2 : (3 - α) / 4 ≤ 1 - β) : n ^ 3 / m ≤ n ^ α / m ^ β := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hn14 : n ≤ m ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h
  have h3 : n ^ (3 - α) ≤ m ^ (1 - β) := by
    calc n ^ (3 - α) ≤ (m ^ (1 / 4 : ℝ)) ^ (3 - α) :=
          Real.rpow_le_rpow hn0.le hn14 (by linarith)
      _ = m ^ ((3 - α) / 4) := by rw [← Real.rpow_mul hm0.le]; ring_nf
      _ ≤ m ^ (1 - β) := Real.rpow_le_rpow_of_exponent_le hm h2
  have e1 : n ^ 3 = n ^ (3 - α) * n ^ α := by
    rw [← Real.rpow_add hn0, sub_add_cancel, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have e2 : m = m ^ (1 - β) * m ^ β := by
    rw [← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one]
  rw [e1, div_le_div_iff₀ hm0 (by positivity)]
  conv_rhs => rw [e2]
  have : 0 < n ^ α := by positivity
  have : 0 < m ^ β := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ n ^ α * m ^ β)]

/-- `1/n ≤ n^α/m^β` when `m^δ ≤ n` and `β ≤ (1 + α) δ` (Canfield's Step 10). -/
lemma one_div_le_rpow {m n α β δ : ℝ} (hm : 1 ≤ m) (hn : 0 < n) (hδ : m ^ δ ≤ n)
    (hα : 0 ≤ 1 + α) (h1 : β ≤ (1 + α) * δ) : 1 / n ≤ n ^ α / m ^ β := by
  have hm0 : 0 < m := by linarith
  have h : m ^ β ≤ n ^ (1 + α) := by
    calc m ^ β ≤ m ^ ((1 + α) * δ) := Real.rpow_le_rpow_of_exponent_le hm h1
      _ = (m ^ δ) ^ (1 + α) := by rw [← Real.rpow_mul hm0.le]; ring_nf
      _ ≤ n ^ (1 + α) := Real.rpow_le_rpow (by positivity) hδ hα
  rw [Real.rpow_add hn, Real.rpow_one] at h
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

lemma err_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    err V m n = Real.exp (Real.log (partitionNumberAtMost m n / approx V m n)) - 1 := by
  rw [Real.exp_log (_root_.div_pos (by exact_mod_cast partitionNumberAtMost_pos hn)
    (hV.approx_pos hm hn))]
  rfl

/-- **Canfield's Steps 9 and 10**: on the initial segment `m^{δ1} ≤ n ≤ m^{1/4}`,
`|b(m, n)| ≤ C n^α/m^β`, from Step 8's `b = O(n³/m + 1/n)` when `β ≤ (1 + α) δ1` and
`(3 - α)/4 ≤ 1 - β`. -/
theorem initial_segment {α β δ1 : ℝ} (hα0 : 0 ≤ α) (hα3 : α ≤ 3) (hδ1 : 0 ≤ δ1)
    (h1 : β ≤ (1 + α) * δ1) (h2 : (3 - α) / 4 ≤ 1 - β) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ δ1 ≤ n → (n : ℝ) ^ 4 ≤ m →
      |err V m n| ≤ C * (n : ℝ) ^ α / (m : ℝ) ^ β := by
  obtain ⟨K, M, hK⟩ := hV.base_case
  refine ⟨2 * |K| * Real.exp (2 * |K|), max M 1, fun m n hm hδ h4 ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := (Real.one_le_rpow hm' hδ1).trans hδ
    exact_mod_cast this
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hE := hK m n (le_of_max_le_left hm) hn1 h4
  set E := Real.log (partitionNumberAtMost m n / approx V m n)
  have hx0 : 0 ≤ (n : ℝ) ^ 3 / m + 1 / n := by positivity
  have hE' : |E| ≤ |K| * ((n : ℝ) ^ 3 / m + 1 / n) :=
    hE.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hx0)
  have hx2 : (n : ℝ) ^ 3 / m + 1 / n ≤ 2 := by
    have : (n : ℝ) ^ 3 / m ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith [pow_le_pow_right₀ hn' (show 3 ≤ 4 by norm_num)]
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
    linarith
  have hE2 : |E| ≤ 2 * |K| := by nlinarith [abs_nonneg K]
  have hrp := pow_three_div_le hn' hm' h4 hα3 h2
  have hrq := one_div_le_rpow hm' (by linarith) hδ (by linarith) h1
  rw [hV.err_eq hm1 hn1]
  calc |Real.exp E - 1| ≤ |E| * Real.exp |E| := abs_exp_sub_one_le_mul_exp E
    _ ≤ (|K| * ((n : ℝ) ^ 3 / m + 1 / n)) * Real.exp (2 * |K|) := by gcongr
    _ ≤ (|K| * (2 * ((n : ℝ) ^ α / (m : ℝ) ^ β))) * Real.exp (2 * |K|) := by gcongr; linarith
    _ = 2 * |K| * Real.exp (2 * |K|) * (n : ℝ) ^ α / (m : ℝ) ^ β := by ring

/-- **Canfield's Step 15**: for `u > 0` with `4 α u² ≤ α - β` (this defines `ε0`),
`α e^{-g'}/u - β e^{-v} u ≥ ((α - β)/2) u`, from `e^{-g'} = 1 - e^{-v} ≥ u² - 2u⁴` and
`e^{-v} ≤ 1` (Comment 15). Multiplied by `1/√m`, this is
`α e^{-g'}/n - β e^{-v} n/m ≥ ((α - β)/2) u/√m`. -/
lemma crucial_small {α β u : ℝ} (hβ0 : 0 ≤ β) (hu : 0 < u) (hu2 : 4 * α * u ^ 2 ≤ α - β)
    (hα0 : 0 ≤ α) :
    (α - β) / 2 * u ≤ α * (1 - Real.exp (-V u)) / u - β * Real.exp (-V u) * u := by
  have hv := hV.pos hu
  have hlo := hV.sq_sub_le hu
  have hhi := hV.le_sq hu
  have e2 := exp_neg_le_quadratic hv.le
  have he1 : Real.exp (-V u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hv.le)
  have hv2 : V u ^ 2 ≤ u ^ 4 := by nlinarith
  have h1e : u ^ 2 - 2 * u ^ 4 ≤ 1 - Real.exp (-V u) := by nlinarith
  have k1 : α * (u - 2 * u ^ 3) ≤ α * (1 - Real.exp (-V u)) / u := by
    rw [le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left h1e hα0]
  have k2 : β * Real.exp (-V u) * u ≤ β * u := by
    have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hβ0 hu.le); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu2 hu.le]

/-- **Canfield's Step 19**: `α e^{-g'}/u - β e^{-v} u ≥ (α - β) e^{-g'}/u` for all `u > 0`,
from `e^v - 1 ≥ u²` (Comment 19, `t/(e^t - 1)` decreasing), so that `e^{-v} u² ≤ 1 - e^{-v}`.
Multiplied by `1/√m`, this is `α e^{-g'}/n - β e^{-v} n/m ≥ (α - β)(1 - e^{-v})/n`. -/
lemma crucial_large {α β u : ℝ} (hβ0 : 0 ≤ β) (hu : 0 < u) :
    (α - β) * (1 - Real.exp (-V u)) / u ≤
      α * (1 - Real.exp (-V u)) / u - β * Real.exp (-V u) * u := by
  have h := hV.sq_le_exp_sub_one hu
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos (-V u)
  have k : Real.exp (-V u) * u ^ 2 ≤ 1 - Real.exp (-V u) := by nlinarith
  have k2 : β * Real.exp (-V u) * u ≤ β * (1 - Real.exp (-V u)) / u := by
    rw [le_div_iff₀ hu]; nlinarith [mul_le_mul_of_nonneg_left k hβ0]
  have e : (α - β) * (1 - Real.exp (-V u)) / u =
      α * (1 - Real.exp (-V u)) / u - β * (1 - Real.exp (-V u)) / u := by ring
  linarith

/-- `1 - e^{-v} ≥ c/(1 + c)` when `u² ≥ c ≥ 0`, as `e^v ≥ 1 + u²`: the constant `c1` of
Canfield's Step 19 for `u ≥ ε0`. -/
lemma le_one_sub_exp_neg {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) (hcu : c ≤ u ^ 2) :
    c / (1 + c) ≤ 1 - Real.exp (-V u) := by
  have h := hV.sq_le_exp_sub_one hu
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos (-V u)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end IsSolution

end Nat.Szekeres
