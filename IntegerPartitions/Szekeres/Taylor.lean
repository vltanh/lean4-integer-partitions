module

public import IntegerPartitions.Basic
public import IntegerPartitions.Szekeres.Estimates
import IntegerPartitions.Recurrence.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # The recursion for the relative error and its Taylor expansion

Canfield's Steps 6, 11, 12, 13, 14, 17, 18. With `q(m, n)` the number of partitions of `m` into at
most `n` parts, `u = n/√m` and Canfield's approximation
`Φ(m, n) = f(u)/m · exp(√m g(u))` (Steps 2, 6), the relative error `b = q/Φ - 1` satisfies, by the
recursion `q(m, n) = q(m - n, n) + q(m, n - 1)` (Step 1),

`1 + b(m, n) = T1 (1 + b(m - n, n)) + T2 (1 + b(m, n - 1))` (Step 11),

`T1 = Φ(m - n, n)/Φ(m, n)`, `T2 = Φ(m, n - 1)/Φ(m, n)`. Taylor's formula with remainder (Comments 13
and 17) gives `log T1 = -v + A1/√m + O(1/m)` and `log T2 = -g' + A2/√m + O(1/m)` with explicit
remainders, and then, by (2.1) and (2.2), the product expansion of Steps 14 and 18:

`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`

uniformly for `n ≤ 25 √m log m` (`Nat.Szekeres.IsSolution.T_expansion`).

The expansion of `(m - n)^{1/2} g(n (m - n)^{-1/2})` in (3.1) is carried out in the variable
`r = (1 - n/m)^{1/2}`, as a Taylor expansion of `ρ ↦ ρ g(u/ρ)` at `ρ = 1`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 6, 11-14, 17, 18.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-! ### Taylor's formula with remainder -/

/-- The mean value inequality on `[[x, y]]`. -/
lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ t ∈ uIcc x y, HasDerivAt f (f' t) t) (hM : ∀ t ∈ uIcc x y, |f' t| ≤ M) :
    |f y - f x| ≤ M * |y - x| := by
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM t ht)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- Taylor's formula of order one with remainder:
`|f(y) - f(x) - f'(x)(y - x)| ≤ M (y - x)²` when `|f''| ≤ M` between `x` and `y`. -/
lemma taylor1_le {f f1 f2 : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ t ∈ uIcc x y, HasDerivAt f (f1 t) t) (hf1 : ∀ t ∈ uIcc x y, HasDerivAt f1 (f2 t) t)
    (hM : ∀ t ∈ uIcc x y, |f2 t| ≤ M) :
    |f y - f x - f1 x * (y - x)| ≤ M * (y - x) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x left_mem_uIcc)
  have hg : ∀ t ∈ uIcc x y, HasDerivAt (fun t ↦ f t - f1 x * t) (f1 t - f1 x) t := fun t ht ↦
    ((hf t ht).sub ((hasDerivAt_id' t).const_mul (f1 x))).congr_deriv (by ring)
  have hb : ∀ t ∈ uIcc x y, |f1 t - f1 x| ≤ M * |y - x| := fun t ht ↦ by
    have := abs_sub_le_of_hasDerivAt (fun s hs ↦ hf1 s (uIcc_subset_uIcc_left ht hs))
      (fun s hs ↦ hM s (uIcc_subset_uIcc_left ht hs))
    exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hM0)
  have := abs_sub_le_of_hasDerivAt hg hb
  calc |f y - f x - f1 x * (y - x)| = |(f y - f1 x * y) - (f x - f1 x * x)| := by ring_nf
    _ ≤ M * |y - x| * |y - x| := this
    _ = M * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Taylor's formula of order two with remainder:
`|f(y) - f(x) - f'(x)(y - x) - f''(x)(y - x)²/2| ≤ M |y - x|³` when `|f'''| ≤ M` between `x`
and `y` (the form Canfield states in Comment 13, with a cruder constant). -/
lemma taylor2_le {f f1 f2 f3 : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ t ∈ uIcc x y, HasDerivAt f (f1 t) t) (hf1 : ∀ t ∈ uIcc x y, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t ∈ uIcc x y, HasDerivAt f2 (f3 t) t) (hM : ∀ t ∈ uIcc x y, |f3 t| ≤ M) :
    |f y - f x - f1 x * (y - x) - f2 x * (y - x) ^ 2 / 2| ≤ M * |y - x| ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x left_mem_uIcc)
  have hg : ∀ t ∈ uIcc x y, HasDerivAt (fun t ↦ f t - f1 x * t - f2 x * (t - x) ^ 2 / 2)
      (f1 t - f1 x - f2 x * (t - x)) t := fun t ht ↦ by
    have h := ((hf t ht).sub ((hasDerivAt_id t).const_mul (f1 x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (f2 x) |>.div_const 2)
    refine h.congr_deriv ?_
    simp; ring
  have hb : ∀ t ∈ uIcc x y, |f1 t - f1 x - f2 x * (t - x)| ≤ M * |y - x| ^ 2 := fun t ht ↦ by
    have := taylor1_le (fun s hs ↦ hf1 s (uIcc_subset_uIcc_left ht hs))
      (fun s hs ↦ hf2 s (uIcc_subset_uIcc_left ht hs))
      (fun s hs ↦ hM s (uIcc_subset_uIcc_left ht hs))
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [← sq_abs (t - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc ht) 2
  have := abs_sub_le_of_hasDerivAt hg hb
  calc |f y - f x - f1 x * (y - x) - f2 x * (y - x) ^ 2 / 2|
      = |(f y - f1 x * y - f2 x * (y - x) ^ 2 / 2) - (f x - f1 x * x - f2 x * (x - x) ^ 2 / 2)| := by
        ring_nf
    _ ≤ M * |y - x| ^ 2 * |y - x| := this
    _ = M * |y - x| ^ 3 := by ring

/-! ### Elementary expansions -/

/-- `√(1 - x) = 1 - x/2 - x²/8 + O(x³)`: for `0 ≤ x ≤ 1/2`,
`1 - x/2 - x²/8 - x³ ≤ √(1 - x) ≤ 1 - x/2 - x²/8`. -/
lemma sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 - x / 2 - x ^ 2 / 8 - x ^ 3 ≤ √(1 - x) ∧ √(1 - x) ≤ 1 - x / 2 - x ^ 2 / 8 := by
  have hr := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - x)
  have hr0 := Real.sqrt_nonneg (1 - x)
  constructor
  · have hp : 0 ≤ 1 - x / 2 - x ^ 2 / 8 - x ^ 3 := by nlinarith
    have h : (1 - x / 2 - x ^ 2 / 8 - x ^ 3) ^ 2 ≤ √(1 - x) ^ 2 := by
      rw [hr]; nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5, pow_nonneg hx0 6]
    exact (pow_le_pow_iff_left₀ hp hr0 two_ne_zero).1 h
  · have hp : 0 ≤ 1 - x / 2 - x ^ 2 / 8 := by nlinarith
    have h : √(1 - x) ^ 2 ≤ (1 - x / 2 - x ^ 2 / 8) ^ 2 := by
      rw [hr]; nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4]
    exact (pow_le_pow_iff_left₀ hr0 hp two_ne_zero).1 h

/-- `1/√(1 - x) = 1 + x/2 + O(x²)`: for `0 ≤ x ≤ 1/2`,
`1 + x/2 ≤ 1/√(1 - x) ≤ 1 + x/2 + x²`. -/
lemma inv_sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 + x / 2 ≤ 1 / √(1 - x) ∧ 1 / √(1 - x) ≤ 1 + x / 2 + x ^ 2 := by
  have hr := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - x)
  have hrpos : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  constructor
  · rw [le_div_iff₀ hrpos]
    have h : ((1 + x / 2) * √(1 - x)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hr]; nlinarith [pow_nonneg hx0 3]
    exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h
  · rw [div_le_iff₀ hrpos]
    have h : 1 ^ 2 ≤ ((1 + x / 2 + x ^ 2) * √(1 - x)) ^ 2 := by
      rw [mul_pow, hr]; nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
    exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 h

/-- `-log(1 - x) = x + O(x²)`: `|-log(1 - x) - x| ≤ 2x²` for `x ≤ 1/2`. -/
lemma abs_neg_log_one_sub_sub_le {x : ℝ} (hx : x ≤ 1 / 2) :
    |-Real.log (1 - x) - x| ≤ 2 * x ^ 2 := by
  have h1 := neg_log_one_sub_le (t := x) (by linarith)
  have h2 : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - x); linarith
  have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [abs_le]; constructor <;> linarith

/-! ### The approximation and the relative error (Steps 2, 6, 11) -/

/-- Canfield's approximation `Φ(m, n) = f(u)/m · exp(√m g(u))`, `u = n/√m` (Steps 2 and 6). -/
noncomputable def approx (V : ℝ → ℝ) (m n : ℕ) : ℝ :=
  F V (n / √(m : ℝ)) / m * Real.exp (√(m : ℝ) * G V (n / √(m : ℝ)))

/-- Canfield's relative error `b(m, n) = q(m, n)/Φ(m, n) - 1` (Step 6). -/
noncomputable def err (V : ℝ → ℝ) (m n : ℕ) : ℝ :=
  partitionNumberAtMost m n / approx V m n - 1

/-- Canfield's `T1(m, n) = Φ(m - n, n)/Φ(m, n)` (Step 11). -/
noncomputable def T1 (V : ℝ → ℝ) (m n : ℕ) : ℝ :=
  approx V (m - n) n / approx V m n

/-- Canfield's `T2(m, n) = Φ(m, n - 1)/Φ(m, n)` (Step 11). -/
noncomputable def T2 (V : ℝ → ℝ) (m n : ℕ) : ℝ :=
  approx V m (n - 1) / approx V m n

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

lemma approx_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < approx V m n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (_root_.div_pos (hV.F_pos (_root_.div_pos hn' (Real.sqrt_pos.2 hm'))) hm')
    (Real.exp_pos _)

/-- **Canfield's Step 11**: `1 + b(m, n) = T1 (1 + b(m - n, n)) + T2 (1 + b(m, n - 1))` for
`2 ≤ n < m`, from the recursion `q(m, n) = q(m, n - 1) + q(m - n, n)` (Step 1, Comment 1). -/
lemma one_add_err_eq {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    1 + err V m n = T1 V m n * (1 + err V (m - n) n) + T2 V m n * (1 + err V m (n - 1)) := by
  have h0 := hV.approx_pos (m := m) (n := n) (by omega) (by omega)
  have h1 := hV.approx_pos (m := m - n) (n := n) (by omega) (by omega)
  have h2 := hV.approx_pos (m := m) (n := n - 1) (by omega) (by omega)
  have hrec := partitionNumberAtMost_eq_add (m := m) (n := n) (by omega) hnm.le
  simp only [err, T1, T2]
  rw [hrec]
  push_cast
  field_simp
  ring

end IsSolution

end Nat.Szekeres
