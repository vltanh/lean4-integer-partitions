module

public import IntegerPartitions.HardyRamanujan.Circle
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The parameters of the saddle-point integral for `p(n)`

Flajolet and Sedgewick's saddle-point analysis of `p(n)` (Section VIII.6, Example VIII.8)
integrates `P(q) q^{-n-1}` over a circle near `|q| = 1 - π/√(6n)` (their (65)) and splits it at
the angle `θ₀ = n^{-7/10}` (their choice, as in Example VIII.7). This file holds the parameters
that do not depend on the exact radius: `t = π/√(6n)`, `N = nt = π²/(6t)` (so that
`2N = π√(2n/3)`), `θ₀` and `n^{1/10}`, and three identities of complex arithmetic used on the
central arc.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8, and Example VIII.7.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace Nat.HardyRamanujan

/-- The saddle point `t = π/√(6n)`: the circle of integration is `|q| = e^{-t}`. -/
noncomputable def saddle (n : ℕ) : ℝ := π / √(6 * n)

/-- `N = nt`, which is `π²/(6t)` (`pi_sq_eq_saddle_mul_saddleN`). -/
noncomputable def saddleN (n : ℕ) : ℝ := n * saddle n

/-- The half-width `θ₀ = n^{-7/10}` of the central arc. -/
noncomputable def centralAngle (n : ℕ) : ℝ := (n : ℝ) ^ (-(7 / 10 : ℝ))

section Parameters

variable {n : ℕ}

theorem saddle_pos (hn : 0 < n) : 0 < saddle n := by
  unfold saddle
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem saddle_sq (hn : 0 < n) : saddle n ^ 2 = π ^ 2 / (6 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [saddle, div_pow, Real.sq_sqrt (by positivity)]

theorem saddleN_pos (hn : 0 < n) : 0 < saddleN n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos this (saddle_pos hn)

/-- `π² = 6 t N`, that is `π²/(6t) = N = nt`. -/
theorem pi_sq_eq_saddle_mul_saddleN (hn : 0 < n) : π ^ 2 = 6 * saddle n * saddleN n := by
  have h := saddle_sq hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [saddleN]
  field_simp at h
  linarith

theorem saddle_eq (n : ℕ) : saddle n = π / √6 / √n := by
  rw [saddle, Real.sqrt_mul (by norm_num), div_div]

theorem saddleN_eq (n : ℕ) : saddleN n = π / √6 * √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [saddleN]
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [saddleN, saddle_eq]
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  field_simp
  linear_combination -h

theorem centralAngle_pos (hn : 0 < n) : 0 < centralAngle n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- `n^{1/10}`, in which the powers of `n` below are polynomial. -/
noncomputable def tenthRoot (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 10)

theorem tenthRoot_pos (hn : 0 < n) : 0 < tenthRoot n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem tenthRoot_nonneg (n : ℕ) : 0 ≤ tenthRoot n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem tenthRoot_pow_ten (n : ℕ) : tenthRoot n ^ 10 = n := by
  rw [tenthRoot, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem one_le_tenthRoot (hn : 0 < n) : 1 ≤ tenthRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem sqrt_natCast_eq_tenthRoot (n : ℕ) : √(n : ℝ) = tenthRoot n ^ 5 := by
  rw [← tenthRoot_pow_ten n, show tenthRoot n ^ 10 = (tenthRoot n ^ 5) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (tenthRoot_nonneg n) 5)]

theorem centralAngle_eq_tenthRoot (n : ℕ) : centralAngle n = (tenthRoot n ^ 7)⁻¹ := by
  rw [centralAngle, tenthRoot, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  norm_num

theorem tendsto_tenthRoot : Tendsto tenthRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- `θ₀ ≤ t`: the central arc lies within `|θ| ≤ t`. -/
theorem centralAngle_le_saddle (hn : 0 < n) : centralAngle n ≤ saddle n := by
  have hw := tenthRoot_pos hn
  have hw1 := one_le_tenthRoot hn
  rw [centralAngle_eq_tenthRoot n, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have h6 : √6 < π := by
    rw [Real.sqrt_lt' Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have h60 : 0 < √6 := by positivity
  rw [div_div, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have : tenthRoot n ^ 5 ≤ tenthRoot n ^ 7 := pow_le_pow_right₀ hw1 (by norm_num)
  nlinarith [pow_pos hw 5]

/-- `θ₀²/t³ = 6√6 n^{1/10}/π³`. -/
theorem centralAngle_sq_div (hn : 0 < n) :
    centralAngle n ^ 2 / saddle n ^ 3 = 6 * √6 * tenthRoot n / π ^ 3 := by
  have hw := tenthRoot_pos hn
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [centralAngle_eq_tenthRoot, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have : (0 : ℝ) < √6 := by positivity
  field_simp
  linear_combination h6

theorem saddle_le_pi (hn : 0 < n) : saddle n ≤ π := by
  rw [saddle]
  have h1 : (1 : ℝ) ≤ √(6 * n) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact _root_.div_le_self Real.pi_pos.le h1

theorem tendsto_saddle : Tendsto saddle atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h.inv_tendsto_atTop.const_mul (π / √6)
  rw [mul_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [saddle_eq, div_eq_mul_inv (π / √6)]
  rfl

theorem tendsto_saddleN : Tendsto saddleN atTop atTop := by
  have h : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact (h.const_mul_atTop (by positivity : (0 : ℝ) < π / √6)).congr fun n ↦ (saddleN_eq n).symm

/-- `2N = π√(2n/3)`. -/
theorem two_mul_saddleN (n : ℕ) : 2 * saddleN n = π * √(2 * n / 3) := by
  rw [saddleN_eq]
  have h2 : √(2 * (n : ℝ) / 3) = √2 / √3 * √n := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h2, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h20 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h20]

end Parameters

/-! ### Complex arithmetic on the central arc -/

/-- `Re(a/(1 + is)) = a/(1 + s²)` for real `a` and `s`. -/
theorem re_ofReal_div_one_add_I_mul (a s : ℝ) :
    ((a : ℂ) / (1 + I * s)).re = a / (1 + s ^ 2) := by
  rw [div_re, normSq_apply]
  simp
  ring

theorem norm_sqrt_one_add_I_mul_le {s : ℝ} (hs : s ^ 2 ≤ 1) :
    ‖Complex.sqrt (1 + I * s)‖ ≤ 2 := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h : ‖(1 : ℂ) + I * s‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : |s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hs
    linarith
  calc √‖(1 : ℂ) + I * s‖ ≤ √4 := Real.sqrt_le_sqrt h
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem re_neg_sq_div (u s : ℝ) :
    (-(u : ℂ) ^ 2 / (1 + I * s)).re = -u ^ 2 / (1 + s ^ 2) := by
  rw [show -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_div_one_add_I_mul]

end Nat.HardyRamanujan
