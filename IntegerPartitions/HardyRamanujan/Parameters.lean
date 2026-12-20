module

public import IntegerPartitions.HardyRamanujan.Circle
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The parameters of the saddle-point integral for `p(n)`

Flajolet and Sedgewick's saddle-point analysis of `p(n)` (Section VIII.6, Example VIII.8)
integrates `P(q) q^{-n-1}` over the circle `|q| = 1 - π/√(6n)` (their (65)) and splits it at the
angle `θ₀ = n^{-7/10}` (their choice, as in Example VIII.7). This file holds the parameters:
`t = π/√(6n)`, `N = nt = π²/(6t)` (so that `2N = π√(2n/3)`), `θ₀` and `n^{1/10}`; the exponent
`t' = -log(1 - t)` of their circle `|q| = e^{-t'}` and `N₁ = π²/(6t')`, with `t ≤ t' ≤ t + 2t²`,
`0 ≤ nt' - N₁ ≤ π²` and `0 ≤ N₁ + nt' - 2N ≤ π² t` for `n ≥ 7`; and three identities of complex
arithmetic used on the central arc.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8, (65), and Example VIII.7.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace Nat.HardyRamanujan

/-- `t = π/√(6n)`, the saddle point of `π²/(6t) + nt`: Flajolet and Sedgewick's circle is
`|q| = 1 - t` (their (65)). -/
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

/-! ### Flajolet and Sedgewick's circle -/

/-- The circle of Flajolet and Sedgewick, `|q| = 1 - π/√(6n)` (their (65)), is `|q| = e^{-t'}`
with `t' = -log(1 - π/√(6n))`. -/
noncomputable def circleExp (n : ℕ) : ℝ := -Real.log (1 - saddle n)

/-- `N₁ = π²/(6t')`, the main part of `log P(e^{-t'})` by (67). -/
noncomputable def circleN (n : ℕ) : ℝ := π ^ 2 / (6 * circleExp n)

section Circle

variable {n : ℕ}

/-- `t = π/√(6n) ≤ 1/2` for `n ≥ 7`. -/
theorem saddle_le_half (hn : 7 ≤ n) : saddle n ≤ 1 / 2 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have h := saddle_sq (n := n) (by omega)
  have hπ : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : saddle n ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (saddle_pos (by omega)).le (by norm_num) two_ne_zero).1 h2

/-- `e^{-t'} = 1 - π/√(6n)`. -/
theorem exp_neg_circleExp (hn : 7 ≤ n) : Real.exp (-circleExp n) = 1 - saddle n := by
  rw [circleExp, neg_neg, Real.exp_log (by linarith [saddle_le_half hn])]

/-- `t ≤ t'`, as `log(1 - t) ≤ -t`. -/
theorem saddle_le_circleExp (hn : 7 ≤ n) : saddle n ≤ circleExp n := by
  have h := Real.log_le_sub_one_of_pos (x := 1 - saddle n) (by linarith [saddle_le_half hn])
  rw [circleExp]
  linarith

/-- `t' ≤ t + 2t²`, as `log(1 - t) ≥ 1 - 1/(1 - t) = -t/(1 - t)`. -/
theorem circleExp_le (hn : 7 ≤ n) : circleExp n ≤ saddle n + 2 * saddle n ^ 2 := by
  have ht := saddle_le_half hn
  have ht0 := saddle_pos (n := n) (by omega)
  have h1 : 0 < 1 - saddle n := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  rw [circleExp]
  have h2 : 1 - (1 - saddle n)⁻¹ = -(saddle n / (1 - saddle n)) := by
    field_simp; ring
  have h3 : saddle n / (1 - saddle n) ≤ saddle n + 2 * saddle n ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

/-- `θ₀ ≤ t'`. -/
theorem centralAngle_le_circleExp (hn : 7 ≤ n) : centralAngle n ≤ circleExp n :=
  (centralAngle_le_saddle (by omega)).trans (saddle_le_circleExp hn)

theorem circleExp_pos (hn : 7 ≤ n) : 0 < circleExp n :=
  (saddle_pos (by omega)).trans_le (saddle_le_circleExp hn)

theorem circleExp_le_one (hn : 7 ≤ n) : circleExp n ≤ 1 := by
  have := circleExp_le hn
  have := saddle_le_half hn
  nlinarith [saddle_pos (n := n) (by omega)]

theorem circleN_pos (hn : 7 ≤ n) : 0 < circleN n := by
  have := circleExp_pos hn
  unfold circleN
  positivity

/-- `π² = 6 t' N₁`. -/
theorem pi_sq_eq_circleExp_mul_circleN (hn : 7 ≤ n) : π ^ 2 = 6 * circleExp n * circleN n := by
  have := circleExp_pos hn
  unfold circleN
  field_simp

/-- `0 ≤ nt' - N₁ ≤ π²`: with `6nt² = π²`, `nt' - π²/(6t') = n(t'² - t²)/t'`. -/
theorem circleN_le_and_sub_le (hn : 7 ≤ n) :
    circleN n ≤ n * circleExp n ∧ n * circleExp n - circleN n ≤ π ^ 2 := by
  have ht0 := saddle_pos (n := n) (by omega)
  have h1 := saddle_le_circleExp hn
  have h2 := circleExp_le hn
  have hh := saddle_le_half hn
  have hc := circleExp_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : 6 * n * saddle n ^ 2 = π ^ 2 := by
    rw [saddle_sq (by omega)]; field_simp
  unfold circleN
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 h1 ht0.le hc.le]
  · have key : n * circleExp n - π ^ 2 / (6 * circleExp n) =
        (6 * n * circleExp n ^ 2 - π ^ 2) / (6 * circleExp n) := by
      field_simp
    rw [key, div_le_iff₀ (by positivity)]
    have h3 : (circleExp n - saddle n) * (circleExp n + saddle n) ≤ 2 * saddle n ^ 2 *
        (2 * circleExp n) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 6 * n)
    have h5 : 0 ≤ π ^ 2 * circleExp n := by positivity
    nlinarith

/-- `0 ≤ N₁ + nt' - 2N ≤ π² t`: with `6nt² = π²`, `N₁ + nt' - 2nt = n(t' - t)²/t'`. -/
theorem circleN_add_sub_le (hn : 7 ≤ n) :
    2 * saddleN n ≤ circleN n + n * circleExp n ∧
      circleN n + n * circleExp n - 2 * saddleN n ≤ π ^ 2 * saddle n := by
  have ht0 := saddle_pos (n := n) (by omega)
  have h1 := saddle_le_circleExp hn
  have h2 := circleExp_le hn
  have hh := saddle_le_half hn
  have hc := circleExp_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : 6 * n * saddle n ^ 2 = π ^ 2 := by
    rw [saddle_sq (by omega)]; field_simp
  have key : circleN n + n * circleExp n - 2 * saddleN n =
      n * (circleExp n - saddle n) ^ 2 / circleExp n := by
    unfold circleN saddleN
    rw [← hsq]
    field_simp
    ring
  have hd : 0 ≤ circleExp n - saddle n := by linarith
  constructor
  · have : 0 ≤ n * (circleExp n - saddle n) ^ 2 / circleExp n := by positivity
    linarith
  · rw [key, div_le_iff₀ hc]
    have h3 : (circleExp n - saddle n) ^ 2 ≤ (2 * saddle n ^ 2) ^ 2 :=
      pow_le_pow_left₀ hd (by linarith) 2
    have h4 : n * (2 * saddle n ^ 2) ^ 2 = 2 * π ^ 2 / 3 * saddle n ^ 2 := by
      rw [← hsq]; ring
    calc n * (circleExp n - saddle n) ^ 2 ≤ n * (2 * saddle n ^ 2) ^ 2 := by gcongr
      _ = 2 * π ^ 2 / 3 * saddle n ^ 2 := h4
      _ ≤ π ^ 2 * saddle n * circleExp n := by
          have : 0 ≤ π ^ 2 * saddle n := by positivity
          nlinarith

theorem tendsto_circleExp : Tendsto circleExp atTop (𝓝 0) := by
  have h2 : Tendsto (fun n ↦ saddle n + 2 * saddle n ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_saddle.add ((tendsto_saddle.pow 2).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_saddle h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 7] with n hn using saddle_le_circleExp hn
  · filter_upwards [eventually_ge_atTop 7] with n hn using circleExp_le hn

theorem tendsto_circleN : Tendsto circleN atTop atTop := by
  have h0 : Tendsto circleExp atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_circleExp, (eventually_ge_atTop 7).mono
      fun n hn ↦ circleExp_pos hn⟩
  have := (h0.inv_tendsto_nhdsGT_zero).const_mul_atTop (by positivity : (0 : ℝ) < π ^ 2 / 6)
  refine this.congr' ((eventually_ge_atTop 7).mono fun n hn ↦ ?_)
  simp only [Pi.inv_apply, circleN]
  field_simp

end Circle

/-! ### Complex arithmetic on the central arc -/

/-- `Re(a/(1 + is)) = a/(1 + s²)` for real `a` and `s`, from Mathlib's `Complex.div_re`. -/
theorem re_ofReal_div_one_add_I_mul (a s : ℝ) :
    ((a : ℂ) / (1 + I * s)).re = a / (1 + s ^ 2) := by
  rw [div_re, normSq_apply]
  simp
  ring

/-- `|√(1 + is)| ≤ 2` for `s² ≤ 1`, from Mathlib's `Complex.norm_cpow_real`; Mathlib has no norm
lemma for `Complex.sqrt`. -/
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

/-- `Re(-u²/(1 + is)) = -u²/(1 + s²)`, the case `a = -u²` of `re_ofReal_div_one_add_I_mul`. -/
theorem re_neg_sq_div (u s : ℝ) :
    (-(u : ℂ) ^ 2 / (1 + I * s)).re = -u ^ 2 / (1 + s ^ 2) := by
  rw [show -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_div_one_add_I_mul]

end Nat.HardyRamanujan
