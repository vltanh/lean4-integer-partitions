module

public import IntegerPartitions.Basic
public import IntegerPartitions.Szekeres.Estimates
import IntegerPartitions.Recurrence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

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

Departure from the source: Comments 13 and 17 are proved together, with remainders bounded for
all `u ≤ 25 log m` through the bounds `|g''| ≤ 2/u`, `|g'''| ≤ 14/u²`, `|a'| ≤ 4/u + 2`,
`|a''| ≤ 306 (1 + 1/u²)` valid for every `u > 0`; for `u ≥ ε0` they are coarser than Comment
17's `O(u⁴/m)` and `O(u² e^{-v}/m)`. The product expansion then has error `O(1/m)` for all these
`u`. Canfield's Step 18 writes `O(u e^{-v}/m)`, but its term `e^{-g'} O(n⁻²)` is of order `1/m`
for `u ≥ ε0`; an error `O(1/m)` is what Step 20's condition `(1 - α)/2 < 1 - β` requires.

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
      = |(f y - f1 x * y - f2 x * (y - x) ^ 2 / 2) -
          (f x - f1 x * x - f2 x * (x - x) ^ 2 / 2)| := by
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

/-- `-log(1 - x) = x + O(x²)`: `|-log(1 - x) - x| ≤ 2x²` for `x ≤ 1/2`. At `x = n/m` and
`x = 1/n` this is Canfield's Step 12: `(m/(m - n))^β = exp(βn/m + O(n²/m²))` and
`((n - 1)/n)^α = exp(-α/n + O(n⁻²))`. -/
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

/-! ### The expansions of `log T1` and `log T2` (Comments 3, 13, 17) -/

/-- `Φ(ρ) = ρ g(u/ρ)`: `(m - n)^{1/2} g(n (m - n)^{-1/2}) = √m Φ(r)` with `r = (1 - n/m)^{1/2}`. -/
noncomputable def Phi (V : ℝ → ℝ) (u ρ : ℝ) : ℝ := ρ * G V (u / ρ)

/-- `Φ'(ρ) = g(u/ρ) - (u/ρ) g'(u/ρ)`. -/
noncomputable def Phi1 (V : ℝ → ℝ) (u ρ : ℝ) : ℝ := G V (u / ρ) - u / ρ * gd1 V (u / ρ)

/-- `Φ''(ρ) = u² g''(u/ρ)/ρ³`. -/
noncomputable def Phi2 (V : ℝ → ℝ) (u ρ : ℝ) : ℝ := u ^ 2 * gd2 V (u / ρ) / ρ ^ 3

/-- `Φ'''(ρ) = -(u³ g'''(u/ρ)/ρ⁵ + 3u² g''(u/ρ)/ρ⁴)`. -/
noncomputable def Phi3 (V : ℝ → ℝ) (u ρ : ℝ) : ℝ :=
  -(u ^ 3 * gd3 V (u / ρ) / ρ ^ 5 + 3 * u ^ 2 * gd2 V (u / ρ) / ρ ^ 4)

/-- The logarithm of `T1` in the variables `u = n/√m`, `s = 1/√m`, `x = us = n/m`:
`-log(1 - x) + a(u/√(1 - x)) - a(u) + (Φ(√(1 - x)) - Φ(1))/s`. -/
noncomputable def L1 (V : ℝ → ℝ) (u s : ℝ) : ℝ :=
  -Real.log (1 - u * s) + (A V (u / √(1 - u * s)) - A V u) +
    (Phi V u (√(1 - u * s)) - Phi V u 1) / s

/-- The logarithm of `T2`: `a(u - s) - a(u) + (g(u - s) - g(u))/s`. -/
noncomputable def L2 (V : ℝ → ℝ) (u s : ℝ) : ℝ :=
  (A V (u - s) - A V u) + (G V (u - s) - G V u) / s

lemma hasDerivAt_div_left {u ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ ↦ u / ρ) (-(u / ρ ^ 2)) ρ := by
  have h := (hasDerivAt_const ρ u).div (hasDerivAt_id' ρ) hρ.ne'
  exact h.congr_deriv (by ring)

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

lemma hasDerivAt_Phi {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi V u) (Phi1 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have h := (hasDerivAt_id' ρ).mul ((hV.hasDerivAt_G hw).comp ρ (hasDerivAt_div_left hρ))
  refine h.congr_deriv ?_
  simp only [Phi1, Function.comp]
  field_simp
  ring

lemma hasDerivAt_Phi1 {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi1 V u) (Phi2 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have hd := hasDerivAt_div_left (u := u) hρ
  have h := ((hV.hasDerivAt_G hw).comp ρ hd).sub
    (hd.mul ((hV.hasDerivAt_gd1 hw).comp ρ hd))
  refine h.congr_deriv ?_
  simp only [Phi2, Function.comp]
  field_simp
  ring

lemma hasDerivAt_Phi2 {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi2 V u) (Phi3 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have hd := hasDerivAt_div_left (u := u) hρ
  have h := (((hV.hasDerivAt_gd2 hw).comp ρ hd).const_mul (u ^ 2)).div
    ((hasDerivAt_id' ρ).pow 3) (pow_ne_zero 3 hρ.ne')
  refine h.congr_deriv ?_
  simp only [Phi3, Function.comp, Pi.pow_apply]
  field_simp
  ring

/-- `|Φ'''(ρ)| ≤ 20u/ρ³`, from `|g''| ≤ 2/w` and `|g'''| ≤ 14/w²` at `w = u/ρ`. -/
lemma abs_Phi3_le {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) : |Phi3 V u ρ| ≤ 20 * u / ρ ^ 3 := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have h2 := hV.abs_gd2_le hw
  have h3 := hV.abs_gd3_le hw
  rw [Phi3, abs_neg]
  calc |u ^ 3 * gd3 V (u / ρ) / ρ ^ 5 + 3 * u ^ 2 * gd2 V (u / ρ) / ρ ^ 4|
      ≤ |u ^ 3 * gd3 V (u / ρ) / ρ ^ 5| + |3 * u ^ 2 * gd2 V (u / ρ) / ρ ^ 4| := abs_add_le _ _
    _ = u ^ 3 * |gd3 V (u / ρ)| / ρ ^ 5 + 3 * u ^ 2 * |gd2 V (u / ρ)| / ρ ^ 4 := by
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < u ^ 3),
          abs_of_pos (by positivity : (0:ℝ) < ρ ^ 5), abs_of_pos (by positivity : (0:ℝ) < ρ ^ 4),
          abs_of_pos (by positivity : (0:ℝ) < 3), abs_of_pos (by positivity : (0:ℝ) < u ^ 2)]
    _ ≤ u ^ 3 * (14 / (u / ρ) ^ 2) / ρ ^ 5 + 3 * u ^ 2 * (2 / (u / ρ)) / ρ ^ 4 := by gcongr
    _ = 20 * u / ρ ^ 3 := by field_simp; ring

/-- The expansion of `a(n(m - n)^{-1/2})` in Comment 13: with `w = u/√(1 - x)` and
`w - u = u²s/2 + O(u³s²)`, Taylor's formula of order one and `|a''| ≤ 306(1 + 1/u²)` give
`a(w) - a(u) = (u²s/2) a'(u) + O((u² + u³ + u⁴) s²)`. -/
lemma abs_A_sub_T1_le {u w s : ℝ} (hu : 0 < u) (hs : 0 < s) (hwu : u ≤ w)
    (hw1 : w - u ≤ u ^ 2 * s) (hw2 : |w - u - u ^ 2 * s / 2| ≤ u ^ 3 * s ^ 2) :
    |A V w - A V u - u ^ 2 * s / 2 * ad1 V u| ≤
      (306 * u ^ 4 + 310 * u ^ 2 + 2 * u ^ 3) * s ^ 2 := by
  have hbM : ∀ t ∈ uIcc u w, |ad2 V t| ≤ 306 * (1 + 1 / u ^ 2) := fun t ht ↦ by
    rw [uIcc_of_le hwu] at ht
    have ht0 : 0 < t := hu.trans_le ht.1
    refine (hV.abs_ad2_le ht0).trans ?_
    gcongr
    exact ht.1
  have hb1 := taylor1_le (f := A V) (f1 := ad1 V) (f2 := ad2 V)
    (fun t ht ↦ hV.hasDerivAt_A (hu.trans_le (by rw [uIcc_of_le hwu] at ht; exact ht.1)))
    (fun t ht ↦ hV.hasDerivAt_ad1 (hu.trans_le (by rw [uIcc_of_le hwu] at ht; exact ht.1))) hbM
  have had1 := hV.abs_ad1_le hu
  have e1 : (w - u) ^ 2 ≤ u ^ 4 * s ^ 2 := by
    have : (w - u) ^ 2 ≤ (u ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by linarith) hw1 2
    linarith [show (u ^ 2 * s) ^ 2 = u ^ 4 * s ^ 2 by ring]
  have e2 : |(w - u - u ^ 2 * s / 2) * ad1 V u| ≤ (4 * u ^ 2 + 2 * u ^ 3) * s ^ 2 := by
    rw [abs_mul]
    have e : u ^ 3 * s ^ 2 * (4 / u + 2) = (4 * u ^ 2 + 2 * u ^ 3) * s ^ 2 := by field_simp
    rw [← e]
    exact mul_le_mul hw2 had1 (abs_nonneg _) (by positivity)
  have e3 : 306 * (1 + 1 / u ^ 2) * (w - u) ^ 2 ≤ (306 * u ^ 4 + 306 * u ^ 2) * s ^ 2 := by
    have e : 306 * (1 + 1 / u ^ 2) * (u ^ 4 * s ^ 2) = (306 * u ^ 4 + 306 * u ^ 2) * s ^ 2 := by
      field_simp
    rw [← e]
    gcongr
  have hsplit : A V w - A V u - u ^ 2 * s / 2 * ad1 V u =
      (A V w - A V u - ad1 V u * (w - u)) + (w - u - u ^ 2 * s / 2) * ad1 V u := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The expansion of `(m - n)^{1/2} g(n(m - n)^{-1/2})` in Comment 13, in the variable
`r = √(1 - x)`: Taylor's formula of order two for `Φ(ρ) = ρ g(u/ρ)` at `ρ = 1`, with
`Φ'(1) = 2v/u`, `Φ''(1) = u² g''(u)`, `|Φ'''| ≤ 160u` on `[1/2, 1]`, and
`r = 1 - x/2 - x²/8 + O(x³)`, gives
`Φ(r) - Φ(1) = s(-v - s uv/4 + s u⁴g''/8) + O(u⁴s³)`. -/
lemma abs_Phi_sub_le {u s r : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2)
    (hr1 : 1 - u * s / 2 - (u * s) ^ 2 / 8 - (u * s) ^ 3 ≤ r)
    (hr2 : r ≤ 1 - u * s / 2 - (u * s) ^ 2 / 8) :
    |Phi V u r - Phi V u 1 - s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))| ≤
      164 * u ^ 4 * s ^ 3 := by
  set x := u * s with hxdef
  have hx0 : 0 < x := mul_pos hu hs
  have hxx2 : x ^ 2 ≤ x / 2 := by nlinarith
  have hxx3 : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith
  have hx3pos : 0 ≤ x ^ 3 := by positivity
  have hrhalf : 1 / 2 ≤ r := by linarith
  have hr1' : r ≤ 1 := by nlinarith
  have hcM : ∀ t ∈ uIcc 1 r, |Phi3 V u t| ≤ 160 * u := fun t ht ↦ by
    rw [uIcc_of_ge hr1'] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    refine (hV.abs_Phi3_le hu ht0).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 8 ≤ t ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) (hrhalf.trans ht.1) 3; norm_num at this ⊢; linarith
    nlinarith
  have hc1 := taylor2_le (f := Phi V u) (f1 := Phi1 V u) (f2 := Phi2 V u) (f3 := Phi3 V u)
    (x := 1) (y := r)
    (fun t ht ↦ hV.hasDerivAt_Phi hu (by rw [uIcc_of_ge hr1'] at ht; linarith [ht.1]))
    (fun t ht ↦ hV.hasDerivAt_Phi1 hu (by rw [uIcc_of_ge hr1'] at ht; linarith [ht.1]))
    (fun t ht ↦ hV.hasDerivAt_Phi2 hu (by rw [uIcc_of_ge hr1'] at ht; linarith [ht.1])) hcM
  have hP1 : Phi1 V u 1 = 2 * V u / u := by
    simp only [Phi1, div_one, G, gd1]; ring
  have hP2 : Phi2 V u 1 = u ^ 2 * gd2 V u := by simp [Phi2]
  rw [hP1, hP2] at hc1
  have hvu := hV.le_sq hu
  have hv := hV.pos hu
  have hgd2 := hV.abs_gd2_le hu
  have hr1abs : |r - 1| ≤ x := by rw [abs_of_nonpos (by linarith)]; linarith
  have hD1 : |r - 1 + x / 2 + x ^ 2 / 8| ≤ x ^ 3 := by rw [abs_le]; constructor <;> linarith
  have hD2 : |(r - 1) ^ 2 - x ^ 2 / 4| ≤ 2 * x ^ 3 := by
    have h1 : |r - 1 + x / 2| ≤ x ^ 2 := by rw [abs_le]; constructor <;> linarith
    have h2 : |r - 1 - x / 2| ≤ 2 * x := by rw [abs_le]; constructor <;> linarith
    have e : (r - 1) ^ 2 - x ^ 2 / 4 = (r - 1 + x / 2) * (r - 1 - x / 2) := by ring
    rw [e, abs_mul]
    have e2 : x ^ 2 * (2 * x) = 2 * x ^ 3 := by ring
    rw [← e2]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hR : 160 * u * |r - 1| ^ 3 ≤ 160 * u * x ^ 3 := by gcongr
  have hVu : 2 * V u / u ≤ 2 * u := by rw [div_le_iff₀ hu]; nlinarith
  have k1 : |2 * V u / u * (r - 1 + x / 2 + x ^ 2 / 8)| ≤ 2 * u * x ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul hVu hD1 (abs_nonneg _) (by positivity)
  have k2 : |u ^ 2 * gd2 V u * ((r - 1) ^ 2 - x ^ 2 / 4) / 2| ≤ 2 * u * x ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < u ^ 2)]
    have e : u ^ 2 * (2 / u) * (2 * x ^ 3) / 2 = 2 * u * x ^ 3 := by field_simp
    rw [← e]
    gcongr
  have hsplit : Phi V u r - Phi V u 1 -
      s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8)) =
      (Phi V u r - Phi V u 1 - 2 * V u / u * (r - 1) - u ^ 2 * gd2 V u * (r - 1) ^ 2 / 2) +
      2 * V u / u * (r - 1 + x / 2 + x ^ 2 / 8) +
      u ^ 2 * gd2 V u * ((r - 1) ^ 2 - x ^ 2 / 4) / 2 := by
    rw [hxdef]; field_simp; ring
  rw [hsplit]
  have hx3 : 164 * u * x ^ 3 = 164 * u ^ 4 * s ^ 3 := by rw [hxdef]; ring
  rw [← hx3]
  refine (abs_add_three _ _ _).trans ?_
  linarith [hc1.trans hR]

/-- **Canfield's Comments 3 and 13 for `T1`**: for `x = us ≤ 1/2`,
`log T1 = -v + s A1 + O((u² + u³ + u⁴) s²)`, from the expansions of `-log(1 - x)`,
`a(n(m - n)^{-1/2})` (`abs_A_sub_T1_le`) and `(m - n)^{1/2} g(n(m - n)^{-1/2})`
(`abs_Phi_sub_le`). -/
lemma abs_L1_sub_le {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2) :
    |L1 V u s - (-V u + s * A1 V u)| ≤ 500 * (u ^ 2 + u ^ 3 + u ^ 4) * s ^ 2 := by
  have hx0 : 0 < u * s := mul_pos hu hs
  obtain ⟨hr1, hr2⟩ := sqrt_one_sub_bounds hx0.le hx
  obtain ⟨hi1, hi2⟩ := inv_sqrt_one_sub_bounds hx0.le hx
  have hrpos : 0 < √(1 - u * s) := Real.sqrt_pos.2 (by linarith)
  have hw : u / √(1 - u * s) = u * (1 / √(1 - u * s)) := by ring
  have hxx2 : (u * s) ^ 2 ≤ u * s / 2 := by nlinarith
  have hwu : u ≤ u / √(1 - u * s) := by rw [hw]; nlinarith
  have hw1 : u / √(1 - u * s) - u ≤ u ^ 2 * s := by
    rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hi2 hu.le]
  have hw2 : |u / √(1 - u * s) - u - u ^ 2 * s / 2| ≤ u ^ 3 * s ^ 2 := by
    have e : u / √(1 - u * s) - u - u ^ 2 * s / 2 = u * (1 / √(1 - u * s) - 1 - u * s / 2) := by
      rw [hw]; ring
    rw [e, abs_mul, abs_of_pos hu]
    have h : |1 / √(1 - u * s) - 1 - u * s / 2| ≤ (u * s) ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc u * |1 / √(1 - u * s) - 1 - u * s / 2| ≤ u * (u * s) ^ 2 := by gcongr
      _ = u ^ 3 * s ^ 2 := by ring
  have ha := abs_neg_log_one_sub_sub_le hx
  have hb := hV.abs_A_sub_T1_le hu hs hwu hw1 hw2
  have hc := hV.abs_Phi_sub_le hu hs hx hr1 hr2
  have hcs : |(Phi V u (√(1 - u * s)) - Phi V u 1 -
      s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))) / s| ≤ 164 * u ^ 4 * s ^ 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [show 164 * u ^ 4 * s ^ 3 = 164 * u ^ 4 * s ^ 2 * s by ring]
  have hfinal : L1 V u s - (-V u + s * A1 V u) = (-Real.log (1 - u * s) - u * s) +
      (A V (u / √(1 - u * s)) - A V u - u ^ 2 * s / 2 * ad1 V u) +
      (Phi V u (√(1 - u * s)) - Phi V u 1 -
        s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))) / s := by
    simp only [L1, A1]; field_simp; ring
  rw [hfinal]
  refine (abs_add_three _ _ _).trans ?_
  have e : 2 * (u * s) ^ 2 + (306 * u ^ 4 + 310 * u ^ 2 + 2 * u ^ 3) * s ^ 2 +
      164 * u ^ 4 * s ^ 2 = (312 * u ^ 2 + 2 * u ^ 3 + 470 * u ^ 4) * s ^ 2 := by ring
  have h500 : (312 * u ^ 2 + 2 * u ^ 3 + 470 * u ^ 4) * s ^ 2 ≤
      500 * (u ^ 2 + u ^ 3 + u ^ 4) * s ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    nlinarith [pow_pos hu 2, pow_pos hu 3, pow_pos hu 4]
  linarith

/-- **Canfield's Comments 3 and 13 for `T2`**: for `2s ≤ u`,
`log T2 = -g' + s A2 + O((1 + 1/u²) s²)`, by Taylor's formula of order two for `g` on `[u - s, u]`
(`|g'''(t)| ≤ 14/t² ≤ 56/u²`) and of order one for `a` (`|a''(t)| ≤ 306(1 + 4/u²)`). -/
lemma abs_L2_sub_le {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hsu : 2 * s ≤ u) :
    |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ 1300 * (1 + 1 / u ^ 2) * s ^ 2 := by
  have hus : u - s ≤ u := by linarith
  have hmem : ∀ t ∈ uIcc u (u - s), u / 2 ≤ t := fun t ht ↦ by
    rw [uIcc_of_ge hus] at ht; linarith [ht.1]
  have hpos : ∀ t ∈ uIcc u (u - s), 0 < t := fun t ht ↦ by linarith [hmem t ht]
  have hinv : ∀ t ∈ uIcc u (u - s), 1 / t ^ 2 ≤ 4 / u ^ 2 := fun t ht ↦ by
    have h := hmem t ht
    have ht := hpos t ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hG := taylor2_le (f := G V) (f1 := gd1 V) (f2 := gd2 V) (f3 := gd3 V) (x := u) (y := u - s)
    (M := 56 / u ^ 2) (fun t ht ↦ hV.hasDerivAt_G (hpos t ht))
    (fun t ht ↦ hV.hasDerivAt_gd1 (hpos t ht)) (fun t ht ↦ hV.hasDerivAt_gd2 (hpos t ht))
    (fun t ht ↦ by
      refine (hV.abs_gd3_le (hpos t ht)).trans ?_
      have := hinv t ht
      rw [show 14 / t ^ 2 = 14 * (1 / t ^ 2) by ring, show 56 / u ^ 2 = 14 * (4 / u ^ 2) by ring]
      linarith)
  have hA := taylor1_le (f := A V) (f1 := ad1 V) (f2 := ad2 V) (x := u) (y := u - s)
    (M := 306 * (1 + 4 / u ^ 2)) (fun t ht ↦ hV.hasDerivAt_A (hpos t ht))
    (fun t ht ↦ hV.hasDerivAt_ad1 (hpos t ht))
    (fun t ht ↦ by
      refine (hV.abs_ad2_le (hpos t ht)).trans ?_
      have := hinv t ht
      linarith)
  have e1 : u - s - u = -s := by ring
  rw [e1, abs_neg, abs_of_pos hs] at hG
  rw [e1] at hA
  have hGs : |(G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2)| ≤ 56 / u ^ 2 * s ^ 2 := by
    have e : (G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2) =
        (G V (u - s) - G V u - gd1 V u * -s - gd2 V u * (-s) ^ 2 / 2) / s := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [show 56 / u ^ 2 * s ^ 3 = 56 / u ^ 2 * s ^ 2 * s by ring]
  have hsplit : L2 V u s - (-gd1 V u + s * A2 V u) = (A V (u - s) - A V u - ad1 V u * -s) +
      ((G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2)) := by
    simp only [L2, A2]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hb : 306 * (1 + 4 / u ^ 2) * (-s) ^ 2 + 56 / u ^ 2 * s ^ 2 ≤
      1300 * (1 + 1 / u ^ 2) * s ^ 2 := by
    have e : 306 * (1 + 4 / u ^ 2) * (-s) ^ 2 + 56 / u ^ 2 * s ^ 2 =
        (306 + 1280 * (1 / u ^ 2)) * s ^ 2 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    have : 0 ≤ 1 / u ^ 2 := by positivity
    linarith
  linarith


/-- `|A1 + βu| ≤ 4(1 + u)³` for `0 ≤ β ≤ 1` (Canfield: `A1 = O(u)` for small `u`, `O(u²)` for
large `u`), from `v ≤ u²`, `|g''| ≤ 2/u`, `|a'| ≤ 4/u + 2`. -/
lemma abs_A1_add_le {u β : ℝ} (hu : 0 < u) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |A1 V u + β * u| ≤ 4 * (1 + u) ^ 3 := by
  have hgd2 := hV.abs_gd2_le hu
  have had1 := hV.abs_ad1_le hu
  have hvu := hV.le_sq hu
  have hv := hV.pos hu
  have e2 : |u ^ 4 * gd2 V u / 8| ≤ u ^ 3 / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4),
      abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have : u ^ 4 * |gd2 V u| ≤ u ^ 4 * (2 / u) := by gcongr
    have e : u ^ 4 * (2 / u) = 2 * u ^ 3 := by field_simp
    linarith
  have e3 : |u ^ 2 * ad1 V u / 2| ≤ 2 * u + u ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2), abs_two]
    have : u ^ 2 * |ad1 V u| ≤ u ^ 2 * (4 / u + 2) := by gcongr
    have e : u ^ 2 * (4 / u + 2) = 4 * u + 2 * u ^ 2 := by field_simp
    linarith
  have e1 : |-(u * V u / 4)| ≤ u ^ 3 / 4 := by
    rw [abs_neg, abs_of_pos (by positivity)]; nlinarith
  have e4 : |β * u| ≤ u := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_of_pos hu]; nlinarith
  have hsum : |A1 V u + β * u| ≤
      |-(u * V u / 4)| + |u ^ 4 * gd2 V u / 8| + |u ^ 2 * ad1 V u / 2| + |u| + |β * u| := by
    simp only [A1]
    refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
    exact abs_add_three _ _ _
  rw [abs_of_pos hu] at hsum
  nlinarith [pow_pos hu 2, pow_pos hu 3]

/-- `|A2 - α/u| ≤ 6/u + 2` for `0 ≤ α ≤ 1` (Canfield: `A2 = O(1/u)`). -/
lemma abs_A2_sub_le {u α : ℝ} (hu : 0 < u) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |A2 V u - α / u| ≤ 6 / u + 2 := by
  have hgd2 := hV.abs_gd2_le hu
  have had1 := hV.abs_ad1_le hu
  have e1 : |α / u| ≤ 1 / u := by
    rw [abs_div, abs_of_nonneg hα0, abs_of_pos hu]; gcongr
  have e2 : |gd2 V u / 2| ≤ 1 / u := by
    rw [abs_div, abs_two]; linarith [show 2 / u / 2 = 1 / u by ring]
  have : |A2 V u - α / u| ≤ |gd2 V u / 2| + |ad1 V u| + |α / u| := by
    simp only [A2]
    refine (abs_sub _ _).trans (_root_.add_le_add ?_ le_rfl)
    exact abs_sub _ _
  linarith [show 6 / u + 2 = 1 / u + (4 / u + 2) + 1 / u by ring]

/-- The exponent of `T1 (1 - x)^{-β} e^{v}`: `|L1 - β log(1 - x) + v - s(A1 + βu)| ≤
1502 (1 + u)⁶ s²` for `x = us ≤ 1/2`. -/
lemma abs_y1_sub_le {u s β : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |L1 V u s - β * Real.log (1 - u * s) + V u - s * (A1 V u + β * u)| ≤
      1502 * (1 + u) ^ 6 * s ^ 2 := by
  have hL1 := hV.abs_L1_sub_le hu hs hx
  have ha := abs_neg_log_one_sub_sub_le hx
  have e : L1 V u s - β * Real.log (1 - u * s) + V u - s * (A1 V u + β * u) =
      (L1 V u s - (-V u + s * A1 V u)) + β * (-Real.log (1 - u * s) - u * s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hβ0]
  have hb : β * |-Real.log (1 - u * s) - u * s| ≤ 2 * (u * s) ^ 2 :=
    (mul_le_mul hβ1 ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : u ^ 2 ≤ (1 + u) ^ 6 :=
    (pow_le_pow_left₀ hu.le (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h3 : u ^ 3 ≤ (1 + u) ^ 6 :=
    (pow_le_pow_left₀ hu.le (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h4 : u ^ 4 ≤ (1 + u) ^ 6 :=
    (pow_le_pow_left₀ hu.le (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have e2 : 500 * (u ^ 2 + u ^ 3 + u ^ 4) * s ^ 2 + 2 * (u * s) ^ 2 =
      (502 * u ^ 2 + 500 * u ^ 3 + 500 * u ^ 4) * s ^ 2 := by ring
  have h5 : (502 * u ^ 2 + 500 * u ^ 3 + 500 * u ^ 4) * s ^ 2 ≤ 1502 * (1 + u) ^ 6 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  linarith

/-- The exponent of `T2 (1 - 1/n)^α e^{g'}`: `|L2 + α log(1 - s/u) + g' - s(A2 - α/u)| ≤
1302 (1 + 1/u²) s²` for `2s ≤ u`. -/
lemma abs_y2_sub_le {u s α : ℝ} (hu : 0 < u) (hs : 0 < s) (hsu : 2 * s ≤ u)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |L2 V u s + α * Real.log (1 - s / u) + gd1 V u - s * (A2 V u - α / u)| ≤
      1302 * (1 + 1 / u ^ 2) * s ^ 2 := by
  have hL2 := hV.abs_L2_sub_le hu hs hsu
  have hsu' : s / u ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith
  have ha := abs_neg_log_one_sub_sub_le hsu'
  have e : L2 V u s + α * Real.log (1 - s / u) + gd1 V u - s * (A2 V u - α / u) =
      (L2 V u s - (-gd1 V u + s * A2 V u)) - α * (-Real.log (1 - s / u) - s / u) := by
    field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hα0]
  have hb : α * |-Real.log (1 - s / u) - s / u| ≤ 2 * (1 / u ^ 2) * s ^ 2 := by
    calc α * |-Real.log (1 - s / u) - s / u| ≤ 1 * (2 * (s / u) ^ 2) :=
          mul_le_mul hα1 ha (abs_nonneg _) zero_le_one
      _ = 2 * (1 / u ^ 2) * s ^ 2 := by ring
  have : 0 ≤ 1 / u ^ 2 * s ^ 2 := by positivity
  have e2 : 1300 * (1 + 1 / u ^ 2) * s ^ 2 + 2 * (1 / u ^ 2) * s ^ 2 ≤
      1302 * (1 + 1 / u ^ 2) * s ^ 2 := by nlinarith [sq_nonneg s]
  linarith

end IsSolution

/-- The algebra of Canfield's Steps 14 and 18: if `|y_i - c_i| ≤ E_i ≤ 1` and `|y_i| ≤ 1`, then
`e e^{y1} + (1 - e) e^{y2} = 1 + e c1 + (1 - e) c2 + O(e(c1² + E1) + (1 - e)(c2² + E2))`, from
`|e^y - 1 - y| ≤ y²`. -/
lemma abs_mul_exp_add_le {e y1 y2 c1 c2 E1 E2 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : |y1 - c1| ≤ E1) (h2 : |y2 - c2| ≤ E2) (hy1 : |y1| ≤ 1) (hy2 : |y2| ≤ 1)
    (hE1 : E1 ≤ 1) (hE2 : E2 ≤ 1) :
    |e * Real.exp y1 + (1 - e) * Real.exp y2 - 1 - (e * c1 + (1 - e) * c2)| ≤
      e * (2 * c1 ^ 2 + 3 * E1) + (1 - e) * (2 * c2 ^ 2 + 3 * E2) := by
  have k1 := Real.abs_exp_sub_one_sub_id_le hy1
  have k2 := Real.abs_exp_sub_one_sub_id_le hy2
  have hE10 : 0 ≤ E1 := (abs_nonneg _).trans h1
  have hE20 : 0 ≤ E2 := (abs_nonneg _).trans h2
  have q1 : y1 ^ 2 ≤ 2 * c1 ^ 2 + 2 * E1 := by
    have : (y1 - c1) ^ 2 ≤ E1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (y1 - 2 * c1), mul_le_mul_of_nonneg_left hE1 hE10]
  have q2 : y2 ^ 2 ≤ 2 * c2 ^ 2 + 2 * E2 := by
    have : (y2 - c2) ^ 2 ≤ E2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (y2 - 2 * c2), mul_le_mul_of_nonneg_left hE2 hE20]
  have he1' : 0 ≤ 1 - e := by linarith
  have t1 : |e * (Real.exp y1 - 1 - y1) + e * (y1 - c1)| ≤ e * (2 * c1 ^ 2 + 3 * E1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg he0]
    nlinarith [mul_le_mul_of_nonneg_left (k1.trans q1) he0, mul_le_mul_of_nonneg_left h1 he0]
  have t2 : |(1 - e) * (Real.exp y2 - 1 - y2) + (1 - e) * (y2 - c2)| ≤
      (1 - e) * (2 * c2 ^ 2 + 3 * E2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg he1']
    nlinarith [mul_le_mul_of_nonneg_left (k2.trans q2) he1', mul_le_mul_of_nonneg_left h2 he1']
  have hsplit : e * Real.exp y1 + (1 - e) * Real.exp y2 - 1 - (e * c1 + (1 - e) * c2) =
      (e * (Real.exp y1 - 1 - y1) + e * (y1 - c1)) +
      ((1 - e) * (Real.exp y2 - 1 - y2) + (1 - e) * (y2 - c2)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (_root_.add_le_add t1 t2)

/-- `(1 + u)^6 ≤ 64 (1 + u⁶)` for `u ≥ 0`. -/
lemma one_add_pow_six_le {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 6 ≤ 64 * (1 + u ^ 6) := by
  rcases le_total u 1 with h | h
  · have : (1 + u) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    nlinarith [pow_nonneg hu 6]
  · have : (1 + u) ^ 6 ≤ (2 * u) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    nlinarith [pow_nonneg hu 6]

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- The size of the remainder in Steps 14 and 18: with `c1 = s(A1 + βu)`, `c2 = s(A2 - α/u)`,
`e = e^{-v}`, `E1 = 1502(1 + u)⁶s²`, `E2 = 1302(1 + 1/u²)s²`, the bound of
`abs_mul_exp_add_le` is `O(s²)`, using `e^{-v}(1 + u)⁶ ≤ C` and `e^{-g'} = 1 - e^{-v} ≤ u²`. -/
lemma T_remainder_le {C : ℝ} (hC : ∀ u, 0 < u → (1 + u) ^ 6 * Real.exp (-V u) ≤ C)
    {u s α β : ℝ} (hu : 0 < u) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.exp (-V u) * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (1502 * (1 + u) ^ 6 * s ^ 2)) +
      (1 - Real.exp (-V u)) * (2 * (s * (A2 V u - α / u)) ^ 2 +
        3 * (1302 * (1 + 1 / u ^ 2) * s ^ 2)) ≤ (4538 * C + 7972) * s ^ 2 := by
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have h1e : 1 - e ≤ u ^ 2 := hV.one_sub_exp_neg_le hu
  have hCp := hC u hu
  have hA1 := hV.abs_A1_add_le hu hβ0 hβ1
  have hA2 := hV.abs_A2_sub_le hu hα0 hα1
  have hpow36 : (1 + u) ^ 3 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc1s : (A1 V u + β * u) ^ 2 ≤ 16 * (1 + u) ^ 6 := by
    have : |A1 V u + β * u| ^ 2 ≤ (4 * (1 + u) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA1 2
    rw [sq_abs] at this
    have e2 : (4 * (1 + u) ^ 3) ^ 2 = 16 * (1 + u) ^ 6 := by ring
    linarith
  have hiu : (1 - e) * (1 / u ^ 2) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; exact h1e
  have hc2s : (1 - e) * (A2 V u - α / u) ^ 2 ≤ 80 := by
    have : |A2 V u - α / u| ^ 2 ≤ (6 / u + 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA2 2
    rw [sq_abs] at this
    have h3 : (6 / u + 2) ^ 2 ≤ 72 * (1 / u ^ 2) + 8 := by
      have e : (6 / u + 2) ^ 2 = 36 * (1 / u ^ 2) + 24 * (1 / u) + 4 := by field_simp; ring
      rw [e]
      nlinarith [sq_nonneg (6 * (1 / u) - 2), show 1 / u ^ 2 = (1 / u) ^ 2 by ring]
    calc (1 - e) * (A2 V u - α / u) ^ 2 ≤ (1 - e) * (72 * (1 / u ^ 2) + 8) :=
          mul_le_mul_of_nonneg_left (this.trans h3) (by linarith)
      _ ≤ 80 := by nlinarith
  have k1 : e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (1502 * (1 + u) ^ 6 * s ^ 2)) ≤
      4538 * C * s ^ 2 := by
    have : 2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (1502 * (1 + u) ^ 6 * s ^ 2) ≤
        4538 * (1 + u) ^ 6 * s ^ 2 := by
      have e2 : 2 * (s * (A1 V u + β * u)) ^ 2 = 2 * s ^ 2 * (A1 V u + β * u) ^ 2 := by ring
      rw [e2]
      nlinarith [sq_nonneg s]
    calc e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (1502 * (1 + u) ^ 6 * s ^ 2)) ≤
          e * (4538 * (1 + u) ^ 6 * s ^ 2) := by gcongr
      _ = 4538 * ((1 + u) ^ 6 * e) * s ^ 2 := by ring
      _ ≤ 4538 * C * s ^ 2 := by gcongr
  have k2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * (1302 * (1 + 1 / u ^ 2) * s ^ 2)) ≤
      7972 * s ^ 2 := by
    have e2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * (1302 * (1 + 1 / u ^ 2) * s ^ 2)) =
        s ^ 2 * (2 * ((1 - e) * (A2 V u - α / u) ^ 2) +
          3906 * ((1 - e) + (1 - e) * (1 / u ^ 2))) := by
      ring
    rw [e2]
    have : 2 * ((1 - e) * (A2 V u - α / u) ^ 2) + 3906 * ((1 - e) + (1 - e) * (1 / u ^ 2)) ≤
        7972 := by linarith
    nlinarith [sq_nonneg s]
  linarith

/-- **Canfield's Steps 14 and 18** in the variables `u`, `s = 1/√m`, uniformly in
`0 ≤ α, β ≤ 1`: with `x = us = n/m` and `s/u = 1/n`,
`T1 (1 - x)^{-β} + T2 (1 - 1/n)^α = 1 + β e^{-v} x - α e^{-g'} s/u + O(s²)`, where
`T1 = exp L1`, `T2 = exp L2`. The linear terms `s(e^{-v} A1 + e^{-g'} A2)` cancel by (2.2), and
`e^{-v} + e^{-g'} = 1` (2.1). -/
theorem T_core : ∃ K : ℝ, ∀ u s α β : ℝ, 0 < u → 0 < s → s ≤ u / 100 →
    s * (1 + u) ^ 6 ≤ 1 / 100 → 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) + Real.exp (L2 V u s + α * Real.log (1 - s / u))
      - 1 - β * Real.exp (-V u) * (u * s) + α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2 := by
  obtain ⟨C6, hC6⟩ := hV.pow_mul_exp_neg_le 6
  have hC : ∀ u, 0 < u → (1 + u) ^ 6 * Real.exp (-V u) ≤ 64 * (1 + C6) := fun u hu ↦ by
    have h1 := hC6 u hu
    have h2 := one_add_pow_six_le hu.le
    have h3 : Real.exp (-V u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
    have h4 := Real.exp_pos (-V u)
    nlinarith
  refine ⟨4538 * (64 * (1 + C6)) + 7972, fun u s α β hu hs hsu hsu6 hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have hu6 : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith)
  have hs1 : s ≤ 1 / 100 := by nlinarith
  have hupow : u ≤ (1 + u) ^ 6 :=
    (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
  have hx : u * s ≤ 1 / 100 := by nlinarith
  have ht : s / u ≤ 1 / 100 := by rw [div_le_iff₀ hu]; linarith
  have hy1c := hV.abs_y1_sub_le hu hs (by linarith) hβ0 hβ1
  have hy2c := hV.abs_y2_sub_le hu hs (by linarith) hα0 hα1
  have hA1 := hV.abs_A1_add_le hu hβ0 hβ1
  have hA2 := hV.abs_A2_sub_le hu hα0 hα1
  set y1 := L1 V u s - β * Real.log (1 - u * s) + V u with hy1
  set y2 := L2 V u s + α * Real.log (1 - s / u) + gd1 V u with hy2
  set c1 := s * (A1 V u + β * u) with hc1def
  set c2 := s * (A2 V u - α / u) with hc2def
  have hs2u : s ^ 2 * (1 + u) ^ 6 ≤ 1 / 10000 := by nlinarith
  have hs2u2 : s ^ 2 * (1 / u ^ 2) ≤ 1 / 10000 := by
    have : (s / u) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
    have e : (s / u) ^ 2 = s ^ 2 * (1 / u ^ 2) := by ring
    nlinarith
  have hE1 : 1502 * (1 + u) ^ 6 * s ^ 2 ≤ 1 / 5 := by nlinarith
  have hE2 : 1302 * (1 + 1 / u ^ 2) * s ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg s]
  have hc1 : |c1| ≤ 4 / 100 := by
    rw [hc1def, abs_mul, abs_of_pos hs]
    have hpow36 : (1 + u) ^ 3 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hA1 hs.le]
  have hc2 : |c2| ≤ 8 / 100 := by
    rw [hc2def, abs_mul, abs_of_pos hs]
    have : s * (6 / u + 2) ≤ 8 / 100 := by
      have e : s * (6 / u + 2) = 6 * (s / u) + 2 * s := by ring
      rw [e]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hA2 hs.le]
  have hy1' : |y1| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub y1 c1; linarith
  have hy2' : |y2| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub y2 c2; linarith
  have key := abs_mul_exp_add_le he0.le he1 hy1c hy2c hy1' hy2' (by linarith) (by linarith)
  have hexp1 : Real.exp (L1 V u s - β * Real.log (1 - u * s)) = e * Real.exp y1 := by
    rw [he, ← Real.exp_add]; congr 1; rw [hy1]; ring
  have hexp2 : Real.exp (L2 V u s + α * Real.log (1 - s / u)) = (1 - e) * Real.exp y2 := by
    rw [he, ← hV.exp_neg_gd1 hu, ← Real.exp_add]; congr 1; rw [hy2]; ring
  have hlin : e * c1 + (1 - e) * c2 = β * e * (u * s) - α * (1 - e) * (s / u) := by
    have h22 := hV.exp_neg_mul_A1_add hu
    rw [← he] at h22
    have e2 : e * c1 + (1 - e) * c2 =
        s * (e * A1 V u + (1 - e) * A2 V u) + (β * e * (u * s) - α * (1 - e) * (s / u)) := by
      rw [hc1def, hc2def]; ring
    rw [e2, h22, mul_zero, zero_add]
  rw [hexp1, hexp2]
  have hfin := hV.T_remainder_le hC hu hs hα0 hα1 hβ0 hβ1
  rw [← he, ← hc1def, ← hc2def] at hfin
  calc _ = |e * Real.exp y1 + (1 - e) * Real.exp y2 - 1 - (e * c1 + (1 - e) * c2)| := by
        rw [hlin]; ring_nf
    _ ≤ _ := key.trans hfin

end IsSolution

/-- `(1 + c log x)^k ≤ (1 + 4kc)^k x^{1/4}` for `x ≥ 1`, `c ≥ 0`, `k ≥ 1`, from
`log x ≤ 4k x^{1/(4k)}`. -/
lemma one_add_mul_log_pow_le {x c : ℝ} {k : ℕ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hk : 1 ≤ k) :
    (1 + c * Real.log x) ^ k ≤ (1 + 4 * k * c) ^ k * x ^ (1 / 4 : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : (0 : ℝ) < 1 / (4 * k) := by positivity
  have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have h1 : 1 ≤ x ^ (1 / (4 * k : ℝ)) := Real.one_le_rpow hx hε.le
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : 1 + c * Real.log x ≤ (1 + 4 * k * c) * x ^ (1 / (4 * k : ℝ)) := by
    have : Real.log x ≤ 4 * k * x ^ (1 / (4 * k : ℝ)) := by
      rw [div_div_eq_mul_div, div_one] at hlog; linarith
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  calc (1 + c * Real.log x) ^ k ≤ ((1 + 4 * k * c) * x ^ (1 / (4 * k : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) h2 k
    _ = (1 + 4 * k * c) ^ k * x ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by linarith)]
        congr 2
        field_simp

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- `T1 = exp L1` at `u = n/√m`, `s = 1/√m`: `√(m - n) = √m √(1 - n/m)`,
`n/√(m - n) = u/√(1 - n/m)`, and `f = exp a`. -/
lemma T1_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    T1 V m n = Real.exp (L1 V (n / √(m : ℝ)) (1 / √(m : ℝ))) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hsm := Real.sqrt_pos.2 hm
  have hcast : ((m - n : ℕ) : ℝ) = m - n := by push_cast [hnm.le]; ring
  have hx : (n : ℝ) / √(m : ℝ) * (1 / √(m : ℝ)) = n / m := by
    field_simp; rw [Real.sq_sqrt hm.le]
  have h1x : 0 < 1 - (n : ℝ) / m := by rw [sub_pos, div_lt_one hm]; exact hnm'
  set r := √(1 - (n : ℝ) / m) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 h1x
  have hsqrt : √((m : ℝ) - n) = √(m : ℝ) * r := by
    rw [hr, ← Real.sqrt_mul hm.le]; congr 1; field_simp
  have hw : (n : ℝ) / √((m : ℝ) - n) = n / √(m : ℝ) / r := by rw [hsqrt]; field_simp
  have hu : 0 < (n : ℝ) / √(m : ℝ) := by positivity
  have hw' : 0 < (n : ℝ) / √(m : ℝ) / r := by positivity
  simp only [L1, Phi, hx, ← hr]
  simp only [T1, approx, hcast, hsqrt]
  rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log h1x, Real.exp_sub, A, A,
    Real.exp_log (hV.F_pos hw'), Real.exp_log (hV.F_pos hu), div_one, one_mul]
  have hFu := hV.F_pos hu
  have hFw := hV.F_pos hw'
  have e : (r * G V (n / √(m : ℝ) / r) - G V (n / √(m : ℝ))) / (1 / √(m : ℝ)) =
      √(m : ℝ) * r * G V (n / √(m : ℝ) / r) - √(m : ℝ) * G V (n / √(m : ℝ)) := by
    field_simp
  rw [e, Real.exp_sub]
  have hmn : (0 : ℝ) < m - n := by linarith
  field_simp

/-- `T2 = exp L2` at `u = n/√m`, `s = 1/√m`: `(n - 1)/√m = u - s`. -/
lemma T2_eq {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    T2 V m n = Real.exp (L2 V (n / √(m : ℝ)) (1 / √(m : ℝ))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsm := Real.sqrt_pos.2 hm'
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [show 1 ≤ n by omega]; ring
  have hsub : ((n : ℝ) - 1) / √(m : ℝ) = n / √(m : ℝ) - 1 / √(m : ℝ) := by ring
  have hu : 0 < (n : ℝ) / √(m : ℝ) := by positivity
  have hus : 0 < (n : ℝ) / √(m : ℝ) - 1 / √(m : ℝ) := by
    rw [← hsub]; exact _root_.div_pos (by linarith) hsm
  simp only [T2, approx, L2, hcast, hsub]
  rw [Real.exp_add, Real.exp_sub, A, A, Real.exp_log (hV.F_pos hus), Real.exp_log (hV.F_pos hu)]
  have e : (G V (n / √(m : ℝ) - 1 / √(m : ℝ)) - G V (n / √(m : ℝ))) / (1 / √(m : ℝ)) =
      √(m : ℝ) * G V (n / √(m : ℝ) - 1 / √(m : ℝ)) - √(m : ℝ) * G V (n / √(m : ℝ)) := by
    field_simp
  rw [e, Real.exp_sub]
  have hFu := hV.F_pos hu
  have hFw := hV.F_pos hus
  field_simp

/-- **Canfield's Steps 13, 14, 17, 18**: uniformly for `0 ≤ α, β ≤ 1` and
`N ≤ n ≤ 25 √m log m`,
`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`,
with `e^{-g'} = 1 - e^{-v}`, `v = v(n/√m)`. At `α = β = 0` this is `T1 + T2 = 1 + O(1/m)`. -/
theorem T_expansion : ∃ K : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
    (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |T1 V m n * ((m : ℝ) / (m - n)) ^ β + T2 V m n * (((n : ℝ) - 1) / n) ^ α - 1 -
      β * Real.exp (-V (n / √(m : ℝ))) * (n / m) +
      α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n| ≤ K / m := by
  obtain ⟨K, hK⟩ := hV.T_core
  set B : ℝ := (1 + 4 * 6 * 25) ^ 6
  have hB : 0 < B := by positivity
  obtain ⟨M1, hM1⟩ := exists_nat_ge ((100 * B) ^ 4 + 1)
  refine ⟨K, max 100 (50 * M1), fun m n hN hnm α β hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hn100 : 100 ≤ n := le_of_max_le_left hN
  have hnM : 50 * M1 ≤ n := le_of_max_le_right hN
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  -- `m` is large: `n ≤ 25 √m log m ≤ 50 m`
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hnm; linarith
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hsm := Real.sqrt_pos.2 hm'
  have hlogm : Real.log m ≤ 2 * √(m : ℝ) := by
    have := Real.log_le_rpow_div hm'.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hn50 : (n : ℝ) ≤ 50 * m := by
    have : 25 * √(m : ℝ) * Real.log m ≤ 25 * √(m : ℝ) * (2 * √(m : ℝ)) := by gcongr
    have e : 25 * √(m : ℝ) * (2 * √(m : ℝ)) = 50 * m := by
      rw [show 25 * √(m : ℝ) * (2 * √(m : ℝ)) = 50 * (√(m : ℝ) * √(m : ℝ)) by ring,
        Real.mul_self_sqrt hm'.le]
    linarith
  have hmM1 : (M1 : ℝ) ≤ m := by
    have : (50 * M1 : ℝ) ≤ n := by exact_mod_cast hnM
    linarith
  have hmB : (100 * B) ^ 4 ≤ m := by linarith
  -- the variables of `T_core`
  set u := (n : ℝ) / √(m : ℝ) with hudef
  set s := 1 / √(m : ℝ) with hsdef
  have hu : 0 < u := by positivity
  have hs : 0 < s := by positivity
  have hus : u * s = n / m := by
    rw [hudef, hsdef]; field_simp; rw [Real.sq_sqrt hm'.le]
  have hsu' : s / u = 1 / n := by rw [hudef, hsdef]; field_simp
  have hs2 : s ^ 2 = 1 / m := by rw [hsdef, div_pow, Real.sq_sqrt hm'.le, one_pow]
  have hsu : s ≤ u / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    have : s * 100 ≤ s * n := by gcongr
    have e : s * n = u := by rw [hsdef, hudef]; ring
    linarith
  have hulog : u ≤ 25 * Real.log m := by
    rw [hudef, div_le_iff₀ hsm]; linarith
  have hsu6 : s * (1 + u) ^ 6 ≤ 1 / 100 := by
    have h1 : (1 + u) ^ 6 ≤ (1 + 25 * Real.log m) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h2 := one_add_mul_log_pow_le (x := m) (c := 25) (k := 6) hm1 (by norm_num) (by norm_num)
    push_cast at h2
    have h3 : (m : ℝ) ^ (1 / 4 : ℝ) * (100 * B) ≤ √(m : ℝ) := by
      have hq : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = √(m : ℝ) := by
        rw [← Real.rpow_add hm', Real.sqrt_eq_rpow]; norm_num
      have h4 : 100 * B ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hmB (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
      rw [← hq]; gcongr
    rw [hsdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ hsm]
    have : (1 + u) ^ 6 ≤ B * (m : ℝ) ^ (1 / 4 : ℝ) := h1.trans h2
    nlinarith [Real.rpow_nonneg hm'.le (1 / 4 : ℝ)]
  have hcore := hK u s α β hu hs hsu hsu6 hα0 hα1 hβ0 hβ1
  have hnm2 : n < m := by
    have hup : u ≤ (1 + u) ^ 6 := (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have : (n : ℝ) / m ≤ 1 / 100 := by
      rw [← hus]; nlinarith [mul_le_mul_of_nonneg_left hup hs.le]
    have : (n : ℝ) < m := by
      rw [div_le_iff₀ hm'] at this; linarith
    exact_mod_cast this
  have h1 : T1 V m n * ((m : ℝ) / (m - n)) ^ β =
      Real.exp (L1 V u s - β * Real.log (1 - u * s)) := by
    rw [hV.T1_eq (by omega) hnm2, ← hudef, ← hsdef]
    have hpos : (0 : ℝ) < m / (m - n) := by
      have : (n : ℝ) < m := by exact_mod_cast hnm2
      exact _root_.div_pos hm' (by linarith)
    rw [Real.rpow_def_of_pos hpos]
    have hl : Real.log ((m : ℝ) / (m - n)) = -Real.log (1 - n / m) := by
      rw [← Real.log_inv]; congr 1
      have : (n : ℝ) < m := by exact_mod_cast hnm2
      field_simp
    rw [hl, ← Real.exp_add, hus]; congr 1; ring
  have h2 : T2 V m n * (((n : ℝ) - 1) / n) ^ α =
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) := by
    rw [hV.T2_eq (by omega) hm0, ← hudef, ← hsdef, Real.exp_add, hsu']
    have hpos : (0 : ℝ) < ((n : ℝ) - 1) / n := _root_.div_pos (by linarith) (by linarith)
    rw [Real.rpow_def_of_pos hpos]
    have hl : Real.log (((n : ℝ) - 1) / n) = Real.log (1 - 1 / n) := by
      congr 1; field_simp
    rw [hl, mul_comm (Real.log _)]
  rw [h1, h2]
  have e : α * (1 - Real.exp (-V u)) / n = α * (1 - Real.exp (-V u)) * (s / u) := by
    rw [hsu']; ring
  have e2 : K / (m : ℝ) = K * s ^ 2 := by rw [hs2]; ring
  rw [e, e2, ← hus]
  exact hcore

end IsSolution

end Nat.Szekeres
