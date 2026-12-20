module

public import IntegerPartitions.Basic
public import IntegerPartitions.Szekeres.Estimates
import IntegerPartitions.Recurrence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The recursion for the relative error and its Taylor expansion

Canfield's Steps 6, 11, 12, 13, 14, 17, 18. With `q(m, n)` the number of partitions of `m` into at
most `n` parts, `u = n/√m` and Canfield's approximation
`Φ(m, n) = f(u)/m · exp(√m g(u))` (Steps 2, 6), the relative error `b = q/Φ - 1` satisfies, by the
recursion `q(m, n) = q(m - n, n) + q(m, n - 1)` (Step 1),

`1 + b(m, n) = T1 (1 + b(m - n, n)) + T2 (1 + b(m, n - 1))` (Step 11),

`T1 = Φ(m - n, n)/Φ(m, n)`, `T2 = Φ(m, n - 1)/Φ(m, n)`. Canfield fills the ellipses of the
expansions (3.1) and (3.2) of `log T1` and `log T2` by Taylor's formula with remainder (Comments 13
and 17). This module states that step in a generic form, with the bounds on the derivatives of `g`
and `a` as hypotheses: `Nat.Szekeres.IsSolution.abs_L1_sub_le` gives
`log T1 = -v + s A1 + O(R1 s²)` and `Nat.Szekeres.IsSolution.abs_L2_sub_le` gives
`log T2 = -g' + s A2 + O(R2 s²)`, `s = 1/√m`, with `R1`, `R2` in terms of those bounds. The
expansion of `(m - n)^{1/2} g(n (m - n)^{-1/2})` in (3.1) is carried out in the variable
`r = (1 - n/m)^{1/2}`, as a Taylor expansion of `ρ ↦ ρ g(u/ρ)` at `ρ = 1`.
`Nat.Szekeres.IsSolution.T_expansion_of_core` passes from a product expansion of Steps 14 and 18
in the variables `u`, `s`,

`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`,

to the variables `m`, `n`, uniformly for `n ≤ 25 √m log m`. Comments 13 and 17 and Steps 14 and
18 themselves, with the bounds (3.6) and (3.8), are in `IntegerPartitions/Szekeres/Comments.lean`.

This module also proves Steps 13 to 18 by a shorter route, which the proof of Szekeres's formula
does not use: one set of bounds for every `u > 0`, `|g''| ≤ 2/u`, `|g'''| ≤ 14/u²`,
`|a'| ≤ 4/u + 2`, `|a''| ≤ 306 (1 + 1/u²)`, gives `log T1 = -v + s A1 + O((u² + u³ + u⁴) s²)`
and `log T2 = -g' + s A2 + O((1 + 1/u²) s²)` for all `u`
(`Nat.Szekeres.IsSolution.abs_L1_sub_le_uniform`, `Nat.Szekeres.IsSolution.abs_L2_sub_le_uniform`),
whose weighted sum in the product expansion is `O(1/m)` without a split at `ε0`
(`Nat.Szekeres.IsSolution.T_core`, `Nat.Szekeres.IsSolution.T_expansion_uniform`).

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 6, 11-14, 17, 18.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-! ### Taylor's formula with remainder -/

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
    have := (convex_uIcc x t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf1 s (uIcc_subset_uIcc_left ht hs)).hasDerivWithinAt)
      (fun s hs ↦ hM s (uIcc_subset_uIcc_left ht hs)) left_mem_uIcc right_mem_uIcc
    exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hM0)
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg t ht).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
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
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg t ht).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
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

/-- `-log(1 - x) = x + O(x²)`: `|-log(1 - x) - x| ≤ 2x²` for `0 ≤ x ≤ 1/2`, from Mathlib's bound on
the partial sums of the series of `log(1 - x)` (`Real.abs_log_sub_add_sum_range_le`). At
`x = n/m` and `x = 1/n` this is Canfield's Step 12: `(m/(m - n))^β = exp(βn/m + O(n²/m²))` and
`((n - 1)/n)^α = exp(-α/n + O(n⁻²))`. -/
lemma abs_neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |-Real.log (1 - x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, zero_add, Nat.cast_zero,
    div_one, abs_of_nonneg hx0, show (1 + 1 : ℕ) = 2 by rfl] at h
  rw [show -Real.log (1 - x) - x = -(x + Real.log (1 - x)) by ring, abs_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]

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

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

lemma hasDerivAt_Phi {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi V u) (Phi1 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have hd := (hasDerivAt_const ρ u).fun_div (hasDerivAt_id' ρ) hρ.ne'
  have h := (hasDerivAt_id' ρ).mul ((hV.hasDerivAt_G hw).comp ρ hd)
  refine h.congr_deriv ?_
  simp only [Phi1, Function.comp]
  field_simp
  ring

lemma hasDerivAt_Phi1 {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi1 V u) (Phi2 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have hd := (hasDerivAt_const ρ u).fun_div (hasDerivAt_id' ρ) hρ.ne'
  have h := ((hV.hasDerivAt_G hw).comp ρ hd).sub
    (hd.mul ((hV.hasDerivAt_gd1 hw).comp ρ hd))
  refine h.congr_deriv ?_
  simp only [Phi2, Function.comp]
  field_simp
  ring

lemma hasDerivAt_Phi2 {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) :
    HasDerivAt (Phi2 V u) (Phi3 V u ρ) ρ := by
  have hw : 0 < u / ρ := _root_.div_pos hu hρ
  have hd := (hasDerivAt_const ρ u).fun_div (hasDerivAt_id' ρ) hρ.ne'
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

/-- `|Φ'''| ≤ 160u` on `[1/2, 1]`, from `abs_Phi3_le`. -/
lemma abs_Phi3_le_of_mem {u : ℝ} (hu : 0 < u) : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |Phi3 V u t| ≤ 160 * u :=
  fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    refine (hV.abs_Phi3_le hu ht0).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 8 ≤ t ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) ht.1 3; norm_num at this ⊢; linarith
    nlinarith

omit hV in
/-- `|Φ'''(ρ)| ≤ 32u³B3 + 48u²B2` for `1/2 ≤ ρ ≤ 1` when `|g''| ≤ B2` and `|g'''| ≤ B3` at
`u/ρ`. -/
lemma abs_Phi3_le_of_bounds {u ρ B2 B3 : ℝ} (hu : 0 < u) (hρ : 1 / 2 ≤ ρ)
    (h2 : |gd2 V (u / ρ)| ≤ B2) (h3 : |gd3 V (u / ρ)| ≤ B3) :
    |Phi3 V u ρ| ≤ 32 * u ^ 3 * B3 + 48 * u ^ 2 * B2 := by
  have hρ0 : 0 < ρ := by linarith
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans h2
  have hB3 : 0 ≤ B3 := (abs_nonneg _).trans h3
  have h5 : 1 / ρ ^ 5 ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) hρ 5; norm_num at this ⊢; linarith
  have h4 : 1 / ρ ^ 4 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) hρ 4; norm_num at this ⊢; linarith
  rw [Phi3, abs_neg]
  calc |u ^ 3 * gd3 V (u / ρ) / ρ ^ 5 + 3 * u ^ 2 * gd2 V (u / ρ) / ρ ^ 4|
      ≤ |u ^ 3 * gd3 V (u / ρ) / ρ ^ 5| + |3 * u ^ 2 * gd2 V (u / ρ) / ρ ^ 4| := abs_add_le _ _
    _ = u ^ 3 * |gd3 V (u / ρ)| * (1 / ρ ^ 5) + 3 * u ^ 2 * |gd2 V (u / ρ)| * (1 / ρ ^ 4) := by
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < u ^ 3),
          abs_of_pos (by positivity : (0:ℝ) < ρ ^ 5), abs_of_pos (by positivity : (0:ℝ) < ρ ^ 4),
          abs_of_pos (by positivity : (0:ℝ) < 3), abs_of_pos (by positivity : (0:ℝ) < u ^ 2)]
        ring
    _ ≤ u ^ 3 * B3 * 32 + 3 * u ^ 2 * B2 * 16 := by gcongr
    _ = 32 * u ^ 3 * B3 + 48 * u ^ 2 * B2 := by ring

/-- The expansion of `a(n(m - n)^{-1/2})` in Comments 13 and 17, by Taylor's formula of order one:
with `w = u/√(1 - x)` and `w - u = u²s/2 + O(u³s²)`, if `|a'(u)| ≤ Ma1` and `|a''| ≤ Ma2` on
`[u, w]`, then `a(w) - a(u) = (u²s/2) a'(u) + O((Ma1 u³ + Ma2 u⁴) s²)`. -/
lemma abs_A_sub_T1_le {u w s Ma1 Ma2 : ℝ} (hu : 0 < u) (hs : 0 < s) (hwu : u ≤ w)
    (hw1 : w - u ≤ u ^ 2 * s) (hw2 : |w - u - u ^ 2 * s / 2| ≤ u ^ 3 * s ^ 2)
    (ha1 : |ad1 V u| ≤ Ma1) (ha2 : ∀ t ∈ Icc u w, |ad2 V t| ≤ Ma2) :
    |A V w - A V u - u ^ 2 * s / 2 * ad1 V u| ≤ (Ma1 * u ^ 3 + Ma2 * u ^ 4) * s ^ 2 := by
  have hbM : ∀ t ∈ uIcc u w, |ad2 V t| ≤ Ma2 := fun t ht ↦
    ha2 t (by rwa [uIcc_of_le hwu] at ht)
  have hMa2 : 0 ≤ Ma2 := (abs_nonneg _).trans (ha2 u ⟨le_rfl, hwu⟩)
  have hb1 := taylor1_le (f := A V) (f1 := ad1 V) (f2 := ad2 V)
    (fun t ht ↦ hV.hasDerivAt_A (hu.trans_le (by rw [uIcc_of_le hwu] at ht; exact ht.1)))
    (fun t ht ↦ hV.hasDerivAt_ad1 (hu.trans_le (by rw [uIcc_of_le hwu] at ht; exact ht.1))) hbM
  have e1 : (w - u) ^ 2 ≤ u ^ 4 * s ^ 2 := by
    have : (w - u) ^ 2 ≤ (u ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by linarith) hw1 2
    linarith [show (u ^ 2 * s) ^ 2 = u ^ 4 * s ^ 2 by ring]
  have e2 : |(w - u - u ^ 2 * s / 2) * ad1 V u| ≤ Ma1 * u ^ 3 * s ^ 2 := by
    rw [abs_mul]
    calc |w - u - u ^ 2 * s / 2| * |ad1 V u| ≤ u ^ 3 * s ^ 2 * Ma1 :=
          mul_le_mul hw2 ha1 (abs_nonneg _) (by positivity)
      _ = Ma1 * u ^ 3 * s ^ 2 := by ring
  have e3 : Ma2 * (w - u) ^ 2 ≤ Ma2 * u ^ 4 * s ^ 2 := by
    calc Ma2 * (w - u) ^ 2 ≤ Ma2 * (u ^ 4 * s ^ 2) := by gcongr
      _ = Ma2 * u ^ 4 * s ^ 2 := by ring
  have hsplit : A V w - A V u - u ^ 2 * s / 2 * ad1 V u =
      (A V w - A V u - ad1 V u * (w - u)) + (w - u - u ^ 2 * s / 2) * ad1 V u := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith [show (Ma1 * u ^ 3 + Ma2 * u ^ 4) * s ^ 2 = Ma1 * u ^ 3 * s ^ 2 + Ma2 * u ^ 4 * s ^ 2
    by ring]

/-- The expansion of `(m - n)^{1/2} g(n(m - n)^{-1/2})` in Comments 13 and 17, in the variable
`r = √(1 - x)`: Taylor's formula of order two for `Φ(ρ) = ρ g(u/ρ)` at `ρ = 1`, with
`Φ'(1) = 2v/u`, `Φ''(1) = u² g''(u)`, and `r = 1 - x/2 - x²/8 + O(x³)`. If `|Φ'''| ≤ M3` on
`[1/2, 1]` and `|g''(u)| ≤ Mg2`, then
`Φ(r) - Φ(1) = s(-v - s uv/4 + s u⁴g''/8) + O((M3 + 2u + u² Mg2) u³s³)`. -/
lemma abs_Phi_sub_le {u s r M3 Mg2 : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2)
    (hr1 : 1 - u * s / 2 - (u * s) ^ 2 / 8 - (u * s) ^ 3 ≤ r)
    (hr2 : r ≤ 1 - u * s / 2 - (u * s) ^ 2 / 8)
    (hM3 : ∀ t ∈ Icc (1 / 2) 1, |Phi3 V u t| ≤ M3) (hg2 : |gd2 V u| ≤ Mg2) :
    |Phi V u r - Phi V u 1 - s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))| ≤
      (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 3 := by
  set x := u * s with hxdef
  have hx0 : 0 < x := mul_pos hu hs
  have hxx2 : x ^ 2 ≤ x / 2 := by nlinarith
  have hxx3 : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith
  have hx3pos : 0 ≤ x ^ 3 := by positivity
  have hrhalf : 1 / 2 ≤ r := by linarith
  have hr1' : r ≤ 1 := by nlinarith
  have hcM : ∀ t ∈ uIcc 1 r, |Phi3 V u t| ≤ M3 := fun t ht ↦ by
    rw [uIcc_of_ge hr1'] at ht
    exact hM3 t ⟨hrhalf.trans ht.1, ht.2⟩
  have hM30 : 0 ≤ M3 := (abs_nonneg _).trans (hM3 1 ⟨by norm_num, le_rfl⟩)
  have hMg20 : 0 ≤ Mg2 := (abs_nonneg _).trans hg2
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
  have hR : M3 * |r - 1| ^ 3 ≤ M3 * x ^ 3 := by gcongr
  have hVu : 2 * V u / u ≤ 2 * u := by rw [div_le_iff₀ hu]; nlinarith
  have k1 : |2 * V u / u * (r - 1 + x / 2 + x ^ 2 / 8)| ≤ 2 * u * x ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul hVu hD1 (abs_nonneg _) (by positivity)
  have k2 : |u ^ 2 * gd2 V u * ((r - 1) ^ 2 - x ^ 2 / 4) / 2| ≤ u ^ 2 * Mg2 * x ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < u ^ 2)]
    have e : u ^ 2 * Mg2 * (2 * x ^ 3) / 2 = u ^ 2 * Mg2 * x ^ 3 := by ring
    rw [← e]
    gcongr
  have hsplit : Phi V u r - Phi V u 1 -
      s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8)) =
      (Phi V u r - Phi V u 1 - 2 * V u / u * (r - 1) - u ^ 2 * gd2 V u * (r - 1) ^ 2 / 2) +
      2 * V u / u * (r - 1 + x / 2 + x ^ 2 / 8) +
      u ^ 2 * gd2 V u * ((r - 1) ^ 2 - x ^ 2 / 4) / 2 := by
    rw [hxdef]; field_simp; ring
  rw [hsplit]
  have hx3 : (M3 + 2 * u + u ^ 2 * Mg2) * x ^ 3 = (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 3 := by
    rw [hxdef]; ring
  rw [← hx3]
  refine (abs_add_three _ _ _).trans ?_
  nlinarith [hc1.trans hR]

/-- **Canfield's Comments 3, 13 and 17 for `T1`**, from Taylor's formula with remainder: for
`x = us ≤ 1/2`, if `|a'(u)| ≤ Ma1`, `|a''| ≤ Ma2` on `[u, 2u]`, `|Φ'''| ≤ M3` on `[1/2, 1]` and
`|g''(u)| ≤ Mg2`, then `log T1 = -v + s A1 + O(R1 s²)` with
`R1 = 2u² + Ma1 u³ + Ma2 u⁴ + (M3 + 2u + u² Mg2) u³`: the expansions of `-log(1 - x)`,
`a(n(m - n)^{-1/2})` (`abs_A_sub_T1_le`) and `(m - n)^{1/2} g(n(m - n)^{-1/2})`
(`abs_Phi_sub_le`). -/
lemma abs_L1_sub_le {u s Ma1 Ma2 M3 Mg2 : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2)
    (ha1 : |ad1 V u| ≤ Ma1) (ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ Ma2)
    (hM3 : ∀ t ∈ Icc (1 / 2) 1, |Phi3 V u t| ≤ M3) (hg2 : |gd2 V u| ≤ Mg2) :
    |L1 V u s - (-V u + s * A1 V u)| ≤
      (2 * u ^ 2 + Ma1 * u ^ 3 + Ma2 * u ^ 4 + (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3) * s ^ 2 := by
  have hx0 : 0 < u * s := mul_pos hu hs
  obtain ⟨hr1, hr2⟩ := sqrt_one_sub_bounds hx0.le hx
  obtain ⟨hi1, hi2⟩ := inv_sqrt_one_sub_bounds hx0.le hx
  have hrpos : 0 < √(1 - u * s) := Real.sqrt_pos.2 (by linarith)
  have hw : u / √(1 - u * s) = u * (1 / √(1 - u * s)) := by ring
  have hxx2 : (u * s) ^ 2 ≤ u * s / 2 := by nlinarith
  have hwu : u ≤ u / √(1 - u * s) := by rw [hw]; nlinarith
  have hw1 : u / √(1 - u * s) - u ≤ u ^ 2 * s := by
    rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hi2 hu.le]
  have hw2u : u / √(1 - u * s) ≤ 2 * u := by nlinarith
  have hw2 : |u / √(1 - u * s) - u - u ^ 2 * s / 2| ≤ u ^ 3 * s ^ 2 := by
    have e : u / √(1 - u * s) - u - u ^ 2 * s / 2 = u * (1 / √(1 - u * s) - 1 - u * s / 2) := by
      rw [hw]; ring
    rw [e, abs_mul, abs_of_pos hu]
    have h : |1 / √(1 - u * s) - 1 - u * s / 2| ≤ (u * s) ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc u * |1 / √(1 - u * s) - 1 - u * s / 2| ≤ u * (u * s) ^ 2 := by gcongr
      _ = u ^ 3 * s ^ 2 := by ring
  have ha := abs_neg_log_one_sub_sub_le hx0.le hx
  have hb := hV.abs_A_sub_T1_le hu hs hwu hw1 hw2 ha1
    (fun t ht ↦ ha2 t ⟨ht.1, ht.2.trans hw2u⟩)
  have hc := hV.abs_Phi_sub_le hu hs hx hr1 hr2 hM3 hg2
  have hcs : |(Phi V u (√(1 - u * s)) - Phi V u 1 -
      s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))) / s| ≤
      (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [show (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 3 =
      (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 2 * s by ring]
  have hfinal : L1 V u s - (-V u + s * A1 V u) = (-Real.log (1 - u * s) - u * s) +
      (A V (u / √(1 - u * s)) - A V u - u ^ 2 * s / 2 * ad1 V u) +
      (Phi V u (√(1 - u * s)) - Phi V u 1 -
        s * (-V u - s * (u * V u / 4) + s * (u ^ 4 * gd2 V u / 8))) / s := by
    simp only [L1, A1]; field_simp; ring
  rw [hfinal]
  refine (abs_add_three _ _ _).trans ?_
  have e : (2 * u ^ 2 + Ma1 * u ^ 3 + Ma2 * u ^ 4 + (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3) * s ^ 2 =
      2 * (u * s) ^ 2 + (Ma1 * u ^ 3 + Ma2 * u ^ 4) * s ^ 2 +
      (M3 + 2 * u + u ^ 2 * Mg2) * u ^ 3 * s ^ 2 := by ring
  linarith

/-- **Canfield's Comments 3, 13 and 17 for `T2`**, from Taylor's formula with remainder: for
`2s ≤ u`, if `|g'''| ≤ Mg3` and `|a''| ≤ Ma2` on `[u - s, u]`, then
`log T2 = -g' + s A2 + O((Mg3 + Ma2) s²)`, by Taylor's formula of order two for `g` and of order
one for `a`. -/
lemma abs_L2_sub_le {u s Mg3 Ma2 : ℝ} (hs : 0 < s) (hsu : 2 * s ≤ u)
    (hg3 : ∀ t ∈ Icc (u - s) u, |gd3 V t| ≤ Mg3) (ha2 : ∀ t ∈ Icc (u - s) u, |ad2 V t| ≤ Ma2) :
    |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ (Mg3 + Ma2) * s ^ 2 := by
  have hus : u - s ≤ u := by linarith
  have hmem : ∀ t ∈ uIcc u (u - s), t ∈ Icc (u - s) u := fun t ht ↦ by
    rwa [uIcc_of_ge hus] at ht
  have hpos : ∀ t ∈ uIcc u (u - s), 0 < t := fun t ht ↦ by
    have := (hmem t ht).1; linarith
  have hG := taylor2_le (f := G V) (f1 := gd1 V) (f2 := gd2 V) (f3 := gd3 V) (x := u) (y := u - s)
    (M := Mg3) (fun t ht ↦ hV.hasDerivAt_G (hpos t ht))
    (fun t ht ↦ hV.hasDerivAt_gd1 (hpos t ht)) (fun t ht ↦ hV.hasDerivAt_gd2 (hpos t ht))
    (fun t ht ↦ hg3 t (hmem t ht))
  have hA := taylor1_le (f := A V) (f1 := ad1 V) (f2 := ad2 V) (x := u) (y := u - s)
    (M := Ma2) (fun t ht ↦ hV.hasDerivAt_A (hpos t ht))
    (fun t ht ↦ hV.hasDerivAt_ad1 (hpos t ht)) (fun t ht ↦ ha2 t (hmem t ht))
  have e1 : u - s - u = -s := by ring
  rw [e1, abs_neg, abs_of_pos hs] at hG
  rw [e1] at hA
  have hGs : |(G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2)| ≤ Mg3 * s ^ 2 := by
    have e : (G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2) =
        (G V (u - s) - G V u - gd1 V u * -s - gd2 V u * (-s) ^ 2 / 2) / s := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [show Mg3 * s ^ 3 = Mg3 * s ^ 2 * s by ring]
  have hsplit : L2 V u s - (-gd1 V u + s * A2 V u) = (A V (u - s) - A V u - ad1 V u * -s) +
      ((G V (u - s) - G V u) / s + gd1 V u - s * (gd2 V u / 2)) := by
    simp only [L2, A2]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have e : (-s) ^ 2 = s ^ 2 := by ring
  rw [e] at hA
  linarith [show (Mg3 + Ma2) * s ^ 2 = Ma2 * s ^ 2 + Mg3 * s ^ 2 by ring]

/-- The remainders of Comments 13 and 17 with the bounds valid for every `u > 0`: `|g''| ≤ 2/u`,
`|g'''| ≤ 14/u²`, `|a'| ≤ 4/u + 2`, `|a''| ≤ 306(1 + 1/u²)`, for `x = us ≤ 1/2`:
`log T1 = -v + s A1 + O((u² + u³ + u⁴) s²)`. -/
lemma abs_L1_sub_le_uniform {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2) :
    |L1 V u s - (-V u + s * A1 V u)| ≤ 500 * (u ^ 2 + u ^ 3 + u ^ 4) * s ^ 2 := by
  have hM3 := hV.abs_Phi3_le_of_mem hu
  have ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ 306 * (1 + 1 / u ^ 2) := fun t ht ↦ by
    have ht0 : 0 < t := hu.trans_le ht.1
    refine (hV.abs_ad2_le ht0).trans ?_
    gcongr
    exact ht.1
  have h := hV.abs_L1_sub_le hu hs hx (hV.abs_ad1_le hu) ha2 hM3 (hV.abs_gd2_le hu)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
  have e : 2 * u ^ 2 + (4 / u + 2) * u ^ 3 + 306 * (1 + 1 / u ^ 2) * u ^ 4 +
      (160 * u + 2 * u + u ^ 2 * (2 / u)) * u ^ 3 = 312 * u ^ 2 + 2 * u ^ 3 + 470 * u ^ 4 := by
    field_simp; ring
  rw [e]
  nlinarith [pow_pos hu 2, pow_pos hu 3, pow_pos hu 4]

/-- The remainder of `T2` with the bounds valid for every `u > 0`, for `2s ≤ u`:
`log T2 = -g' + s A2 + O((1 + 1/u²) s²)` (`|g'''(t)| ≤ 14/t² ≤ 56/u²`,
`|a''(t)| ≤ 306(1 + 4/u²)` on `[u - s, u]`). -/
lemma abs_L2_sub_le_uniform {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hsu : 2 * s ≤ u) :
    |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ 1300 * (1 + 1 / u ^ 2) * s ^ 2 := by
  have hmem : ∀ t ∈ Icc (u - s) u, u / 2 ≤ t := fun t ht ↦ by linarith [ht.1]
  have hinv : ∀ t ∈ Icc (u - s) u, 1 / t ^ 2 ≤ 4 / u ^ 2 := fun t ht ↦ by
    have h := hmem t ht
    have ht : 0 < t := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h := hV.abs_L2_sub_le hs hsu (Mg3 := 56 / u ^ 2) (Ma2 := 306 * (1 + 4 / u ^ 2))
    (fun t ht ↦ by
      have ht0 : 0 < t := by linarith [hmem t ht]
      refine (hV.abs_gd3_le ht0).trans ?_
      have := hinv t ht
      rw [show 14 / t ^ 2 = 14 * (1 / t ^ 2) by ring, show 56 / u ^ 2 = 14 * (4 / u ^ 2) by ring]
      linarith)
    (fun t ht ↦ by
      have ht0 : 0 < t := by linarith [hmem t ht]
      refine (hV.abs_ad2_le ht0).trans ?_
      have := hinv t ht
      linarith)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
  have : 0 ≤ 1 / u ^ 2 := by positivity
  have e : 56 / u ^ 2 + 306 * (1 + 4 / u ^ 2) = 306 + 1280 * (1 / u ^ 2) := by ring
  rw [e]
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
  have hL1 := hV.abs_L1_sub_le_uniform hu hs hx
  have ha := abs_neg_log_one_sub_sub_le (mul_pos hu hs).le hx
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
  have hL2 := hV.abs_L2_sub_le_uniform hu hs hsu
  have hsu' : s / u ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith
  have ha := abs_neg_log_one_sub_sub_le (_root_.div_pos hs hu).le hsu'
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

/-- Steps 14 and 18 by the shorter route, with the bounds valid for every `u > 0`, in the variables
`u`, `s = 1/√m`, uniformly in `0 ≤ α, β ≤ 1`: with `x = us = n/m` and `s/u = 1/n`,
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
    have h2 := add_pow_le zero_le_one hu.le 6
    norm_num at h2
    have h3 : Real.exp (-V u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
    have h4 := Real.exp_pos (-V u)
    nlinarith [mul_le_mul_of_nonneg_right h2 h4.le, mul_pos (pow_pos hu 6) h4]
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

/-- From the product expansion of Steps 14 and 18 in the variables `u = n/√m`, `s = 1/√m` to the
variables `m`, `n`: if, for some `D ≥ 100`, the expansion holds with error `K s²` whenever
`s ≤ u/D` and `s (1 + u)⁶ ≤ 1/D`, then uniformly for `0 ≤ α, β ≤ 1` and `N ≤ n ≤ 25 √m log m`,
`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(K/m)`, with
`e^{-g'} = 1 - e^{-v}`, `v = v(n/√m)`. Here `T1 = exp L1`, `T2 = exp L2`
(`Nat.Szekeres.IsSolution.T1_eq`, `Nat.Szekeres.IsSolution.T2_eq`), and for `n ≤ 25 √m log m`
the conditions on `s` hold once `n ≥ N`. -/
theorem T_expansion_of_core (D : ℕ) (hD : 100 ≤ D) {K : ℝ}
    (hK : ∀ u s α β : ℝ, 0 < u → 0 < s → s ≤ u / D → s * (1 + u) ^ 6 ≤ 1 / D → 0 ≤ α → α ≤ 1 →
      0 ≤ β → β ≤ 1 →
      |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
        Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
        α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
    (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |T1 V m n * ((m : ℝ) / (m - n)) ^ β + T2 V m n * (((n : ℝ) - 1) / n) ^ α - 1 -
      β * Real.exp (-V (n / √(m : ℝ))) * (n / m) +
      α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n| ≤ K / m := by
  have hD' : (100 : ℝ) ≤ D := by exact_mod_cast hD
  set B : ℝ := (1 + 4 * 6 * 25) ^ 6
  have hB : 0 < B := by positivity
  obtain ⟨M1, hM1⟩ := exists_nat_ge ((D * B) ^ 4 + 1)
  refine ⟨max D (50 * M1), fun m n hN hnm α β hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hnD : D ≤ n := le_of_max_le_left hN
  have hnM : 50 * M1 ≤ n := le_of_max_le_right hN
  have hnD' : (D : ℝ) ≤ n := by exact_mod_cast hnD
  have hn' : (100 : ℝ) ≤ n := hD'.trans hnD'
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
  have hmB : (D * B) ^ 4 ≤ m := by linarith
  -- the variables of `T_core`
  set u := (n : ℝ) / √(m : ℝ) with hudef
  set s := 1 / √(m : ℝ) with hsdef
  have hu : 0 < u := by positivity
  have hs : 0 < s := by positivity
  have hus : u * s = n / m := by
    rw [hudef, hsdef]; field_simp; rw [Real.sq_sqrt hm'.le]
  have hsu' : s / u = 1 / n := by rw [hudef, hsdef]; field_simp
  have hs2 : s ^ 2 = 1 / m := by rw [hsdef, div_pow, Real.sq_sqrt hm'.le, one_pow]
  have hsu : s ≤ u / D := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < D)]
    have : s * D ≤ s * n := by gcongr
    have e : s * n = u := by rw [hsdef, hudef]; ring
    linarith
  have hulog : u ≤ 25 * Real.log m := by
    rw [hudef, div_le_iff₀ hsm]; linarith
  have hsu6 : s * (1 + u) ^ 6 ≤ 1 / D := by
    have h1 : (1 + u) ^ 6 ≤ (1 + 25 * Real.log m) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h2 := one_add_mul_log_pow_le (x := m) (c := 25) (k := 6) hm1 (by norm_num) (by norm_num)
    push_cast at h2
    have h3 : (m : ℝ) ^ (1 / 4 : ℝ) * (D * B) ≤ √(m : ℝ) := by
      have hq : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = √(m : ℝ) := by
        rw [← Real.rpow_add hm', Real.sqrt_eq_rpow]; norm_num
      have h4 : D * B ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hmB (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
      rw [← hq]; gcongr
    rw [hsdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ hsm]
    have : (1 + u) ^ 6 ≤ B * (m : ℝ) ^ (1 / 4 : ℝ) := h1.trans h2
    have hD0 : (0 : ℝ) < D := by linarith
    calc (1 + u) ^ 6 ≤ B * (m : ℝ) ^ (1 / 4 : ℝ) := this
      _ = 1 / D * ((m : ℝ) ^ (1 / 4 : ℝ) * (D * B)) := by field_simp
      _ ≤ 1 / D * √(m : ℝ) := by gcongr
  have hcore := hK u s α β hu hs hsu hsu6 hα0 hα1 hβ0 hβ1
  have hnm2 : n < m := by
    have hup : u ≤ (1 + u) ^ 6 := (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have h1D : 1 / (D : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hD'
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

/-- Steps 13, 14, 17 and 18 with the bounds valid for every `u > 0` (`T_core`): the expansion of
`T_expansion_of_core` with one set of remainders for all `u ≤ 25 log m`, a shorter route than
Canfield's Comments 13 and 17. -/
theorem T_expansion_uniform : ∃ K : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
    (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |T1 V m n * ((m : ℝ) / (m - n)) ^ β + T2 V m n * (((n : ℝ) - 1) / n) ^ α - 1 -
      β * Real.exp (-V (n / √(m : ℝ))) * (n / m) +
      α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n| ≤ K / m := by
  obtain ⟨K, hK⟩ := hV.T_core
  exact ⟨K, hV.T_expansion_of_core 100 le_rfl fun u s α β hu hs h1 h2 ↦
    hK u s α β hu hs (by exact_mod_cast h1) (by exact_mod_cast h2)⟩

end IsSolution

end Nat.Szekeres
