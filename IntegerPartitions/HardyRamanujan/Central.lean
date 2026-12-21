module

public import IntegerPartitions.HardyRamanujan.Circle
public import IntegerPartitions.HardyRamanujan.MellinExpansion
public import IntegerPartitions.HardyRamanujan.Parameters
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The central arc of the saddle-point integral for `p(n)`

Flajolet and Sedgewick's central approximation (Section VIII.6, Example VIII.8 (i)): on their
circle `|z| = r = 1 - t`, `t = π/√(6n)` (their (65)), and its central arc `|θ| ≤ θ₀ = n^{-7/10}`
(their choice, as in Example VIII.7), the integrand `P(re^{iθ}) e^{-niθ}` of Cauchy's formula in
polar coordinates (their (22)) is expanded with their (68) in `w = 1 - z`, which holds throughout
the central arc (`Nat.HardyRamanujan.exists_norm_logGenFun_sub_le_one_sub_exp`), and the integral
is reduced to a Gaussian integral in their variable `θ`, as in their Examples VIII.3 and VIII.7.

* The exponent. By (68), `log P(z) - n log z` is
  `π²/(6w) - n log r - inθ + ½ log w - π²/12 - log √(2π) + O(w)`. Its main part
  `π²/(6w) - inθ`, with `n = π²/(6t²)` and `N = π²/(6t) = nt`, has the expansion
  `N - iNθ - ½ β θ² + O(θ³/t⁴)` uniformly for `|θ| ≤ 1`, where
  `β = π² r(1 + r)/(6t³)` is their `β(r)` of (25) for the main part
  (`Nat.HardyRamanujan.norm_mainPart_sub_le`): the uniform version of (25) that their method
  requires, with the error `O(f'''θ³)`, `f''' = O(n²)`, of their dimensioning heuristic (21). The
  circle passes near the saddle point, not through it (p. 554: such paths "will still lead to valid
  conclusions"), so the expansion has a linear term `-iNθ`; on the central arc it is
  `O(n^{-1/5})`. With `½ log w = ½ log t + O(θ₀/t)` and the error `O(w) = O(t)` of (68), the
  integrand is `e^{c} e^{-βθ²/2} e^{X(θ)}` with `c = nt' + N - π²/12 + ½ log(t/2π)`,
  `t' = -log r`, and `|X(θ)| ≤ δ_n` on the arc, where `δ_n = O(n^{-1/10})` collects
  `N θ₀ = O(n^{-1/5})`, `θ₀³/t⁴ = O(n^{-1/10})`, `θ₀/t = O(n^{-1/5})` and `t = O(n^{-1/2})`
  (`Nat.HardyRamanujan.norm_centralError_le`).
* The Gaussian integral, as in their (29)-(32): `∫_{-θ₀}^{θ₀} e^{-βθ²/2} dθ` is
  `β^{-1/2} ∫_{-θ₀√β}^{θ₀√β} e^{-x²/2} dx`, and `θ₀√β → ∞`, so that the tails can be completed:
  it is `√(2π/β)(1 + o(1))` (`Nat.HardyRamanujan.tendsto_integral_gaussian_div`). The factor
  `e^{X(θ)} = 1 + O(δ_n)` changes it by `O(δ_n)` relatively.
* The prefactor. `e^{c} √(2π/β)` against `2π e^{π√(2n/3)}/(4√3 n)` is
  `e^{n(t' - t - t²/2)} √(2/((1 - t)(2 - t)))`, which tends to `1`: the constant `-π²/12` of (68)
  cancels the term `nt²/2 = π²/12` of `-n log r = nt + nt²/2 + O(nt³)`
  (`Nat.HardyRamanujan.tendsto_centralPrefactor_div`).

Flajolet and Sedgewick's display before Proposition VIII.6,
`P_n ∼ [z^n] e^{-π²/12} √(1 - z) exp(π²/(6(1 - z)))`, lacks the factor `1/√(2π)` that (68)
carries; the computation here keeps it, and with it gives their (72).

## Main statements

* `Nat.HardyRamanujan.norm_mainPart_sub_le`: the expansion of the main part of the exponent to
  second order in `θ`, uniformly.
* `Nat.HardyRamanujan.norm_centralError_le`: the error of the quadratic approximation on the
  central arc.
* `Nat.HardyRamanujan.tendsto_integral_central_div`: the integral over the central arc divided by
  `2π e^{π√(2n/3)}/(4√3 n)` tends to `1`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.3, (21)-(32), Example VIII.7, and Section VIII.6, Example VIII.8 (i), (65), (68)
  and Proposition VIII.6.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan

/-! ### The expansion of the exponent -/

section Expansion

/-- `1/(t - x) = 1/t + x/t² + x²/t³ + x³/(t³(t - x))` at `x = (1 - t)(a + ρ)`, multiplied by
`π²/6` and arranged by the powers of `a`. -/
private theorem mainPart_identity (t a ρ : ℂ) (ht : t ≠ 0) (hw : t - (1 - t) * (a + ρ) ≠ 0) :
    π ^ 2 / (6 * (t - (1 - t) * (a + ρ))) - π ^ 2 / (6 * t ^ 2) * a -
      (π ^ 2 / (6 * t) - π ^ 2 / (6 * t) * a +
        π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) * a ^ 2 / 2) =
    π ^ 2 / 6 * ((1 - t) * (ρ - a ^ 2 / 2) / t ^ 2 + (1 - t) ^ 2 * (2 * a * ρ + ρ ^ 2) / t ^ 3 +
      ((1 - t) * (a + ρ)) ^ 3 / (t ^ 3 * (t - (1 - t) * (a + ρ)))) := by
  field_simp
  ring

/-- **The expansion of the main part of the exponent to second order in `θ`**, uniformly in
`θ` (the uniform version of Flajolet and Sedgewick's (25)): on the circle `z = (1 - t)e^{iθ}`,
with `w = 1 - z`, `n = π²/(6t²)` and `N = π²/(6t)`,
`|π²/(6w) - inθ - (N - iNθ - ½ β θ²)| ≤ π² |θ|³/t⁴` for `0 < t ≤ 1/2` and `|θ| ≤ 1`, where
`β = π²(1 - t)(2 - t)/(6t³)`. From `1/(t - x) = 1/t + x/t² + x²/t³ + x³/(t³(t - x))` at
`x = (1 - t)(e^{iθ} - 1)`, with `e^{iθ} = 1 + iθ - θ²/2 + O(θ³)` (Mathlib's `Complex.exp_bound`),
`|e^{iθ} - 1| ≤ |θ|` and `|w| ≥ 1 - |z| = t`. -/
theorem norm_mainPart_sub_le {t θ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hθ : |θ| ≤ 1) :
    ‖π ^ 2 / (6 * (1 - (1 - t) * cexp (θ * I))) - π ^ 2 / (6 * t ^ 2) * θ * I -
      (π ^ 2 / (6 * t) - π ^ 2 / (6 * t) * θ * I -
        π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) * θ ^ 2 / 2)‖ ≤ π ^ 2 * |θ| ^ 3 / t ^ 4 := by
  set ρ : ℂ := cexp (θ * I) - 1 - θ * I with hρ
  have ha : ‖(θ : ℂ) * I‖ = |θ| := by simp
  have ha2 : ((θ : ℂ) * I) ^ 2 = -(θ : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : 1 - (1 - (t : ℂ)) * cexp (θ * I) = t - (1 - t) * (θ * I + ρ) := by rw [hρ]; ring
  have hr : ‖(1 - (t : ℂ))‖ = 1 - t := by
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  -- `|w| ≥ t`
  have hw : t ≤ ‖(t : ℂ) - (1 - t) * (θ * I + ρ)‖ := by
    rw [← hz]
    have h1 : ‖(1 - (t : ℂ)) * cexp (θ * I)‖ = 1 - t := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, hr]
    have := norm_sub_norm_le (1 : ℂ) ((1 - (t : ℂ)) * cexp (θ * I))
    rw [norm_one, h1] at this
    linarith
  have hw0 : (t : ℂ) - (1 - t) * (θ * I + ρ) ≠ 0 := norm_pos_iff.1 (by linarith)
  -- the expansion of `e^{iθ}`
  have hρ1 : ‖ρ‖ ≤ θ ^ 2 := by
    have := norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * I) (by rw [ha]; exact hθ)
    rwa [ha, sq_abs] at this
  have hσ : ‖ρ - ((θ : ℂ) * I) ^ 2 / 2‖ ≤ 2 / 9 * |θ| ^ 3 := by
    have h := Complex.exp_bound (x := (θ : ℂ) * I) (by rw [ha]; exact hθ) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have e : ρ - ((θ : ℂ) * I) ^ 2 / 2 = cexp (θ * I) - (1 + θ * I + (θ * I) ^ 2 / 2) := by
      rw [hρ]; ring
    rw [e]
    linarith
  have hε : ‖(θ : ℂ) * I + ρ‖ ≤ |θ| := by
    have e : (θ : ℂ) * I + ρ = cexp (I * θ) - 1 := by rw [hρ, mul_comm (θ : ℂ) I]; ring
    rw [e]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  -- the identity
  have key : π ^ 2 / (6 * (1 - (1 - (t : ℂ)) * cexp (θ * I))) - π ^ 2 / (6 * t ^ 2) * θ * I -
      (π ^ 2 / (6 * t) - π ^ 2 / (6 * t) * θ * I -
        π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) * θ ^ 2 / 2) =
      π ^ 2 / 6 * ((1 - t) * (ρ - (θ * I) ^ 2 / 2) / t ^ 2 +
        (1 - t) ^ 2 * (2 * (θ * I) * ρ + ρ ^ 2) / t ^ 3 +
        ((1 - t) * (θ * I + ρ)) ^ 3 / (t ^ 3 * (t - (1 - t) * (θ * I + ρ)))) := by
    rw [hz, ← mainPart_identity (t : ℂ) (θ * I) ρ ht0 hw0]
    linear_combination ((π : ℂ) ^ 2 * (1 - t) * (2 - t) / (12 * t ^ 3)) * ha2
  rw [key]
  -- the bounds
  have ht4 : 0 < t ^ 4 := by positivity
  have hθ0 := abs_nonneg θ
  have hπ : ‖(π : ℂ) ^ 2 / 6‖ = π ^ 2 / 6 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  have hn2 : ‖(t : ℂ) ^ 2‖ = t ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hn3 : ‖(t : ℂ) ^ 3‖ = t ^ 3 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hr1 : 1 - t ≤ 1 := by linarith
  have hr0 : 0 ≤ 1 - t := by linarith
  have h1 : ‖(1 - (t : ℂ)) * (ρ - (θ * I) ^ 2 / 2) / t ^ 2‖ ≤ 2 / 9 * |θ| ^ 3 / t ^ 2 := by
    rw [norm_div, norm_mul, hr, hn2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (1 - t) * ‖ρ - (θ * I) ^ 2 / 2‖ ≤ 1 * (2 / 9 * |θ| ^ 3) := by gcongr
      _ = _ := one_mul _
  have h2 : ‖(1 - (t : ℂ)) ^ 2 * (2 * (θ * I) * ρ + ρ ^ 2) / t ^ 3‖ ≤ 3 * |θ| ^ 3 / t ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, hr, hn3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hb : ‖2 * ((θ : ℂ) * I) * ρ + ρ ^ 2‖ ≤ 3 * |θ| ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ha, norm_pow, Complex.norm_two]
      have h4 : θ ^ 2 * θ ^ 2 ≤ |θ| ^ 3 := by
        rw [← sq_abs θ]
        nlinarith [pow_nonneg hθ0 3]
      have : 2 * |θ| * ‖ρ‖ ≤ 2 * |θ| * θ ^ 2 := by gcongr
      have : ‖ρ‖ ^ 2 ≤ (θ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ1 2
      have e : |θ| * θ ^ 2 = |θ| ^ 3 := by rw [← sq_abs θ]; ring
      nlinarith
    calc (1 - t) ^ 2 * ‖2 * ((θ : ℂ) * I) * ρ + ρ ^ 2‖ ≤ 1 * (3 * |θ| ^ 3) := by
          gcongr
          exact pow_le_one₀ hr0 hr1
      _ = _ := one_mul _
  have h3 : ‖((1 - (t : ℂ)) * (θ * I + ρ)) ^ 3 / (t ^ 3 * (t - (1 - t) * (θ * I + ρ)))‖ ≤
      |θ| ^ 3 / t ^ 4 := by
    rw [norm_div, norm_pow, norm_mul, norm_mul, hr, hn3]
    have hnum : ((1 - t) * ‖(θ : ℂ) * I + ρ‖) ^ 3 ≤ |θ| ^ 3 := by
      gcongr
      calc (1 - t) * ‖(θ : ℂ) * I + ρ‖ ≤ 1 * |θ| := by gcongr
        _ = |θ| := one_mul _
    rw [div_le_div_iff₀ (by positivity) ht4]
    calc ((1 - t) * ‖(θ : ℂ) * I + ρ‖) ^ 3 * t ^ 4 ≤ |θ| ^ 3 * (t ^ 3 * t) := by
          rw [show t ^ 4 = t ^ 3 * t by ring]; gcongr
      _ ≤ |θ| ^ 3 * (t ^ 3 * ‖(t : ℂ) - (1 - t) * (θ * I + ρ)‖) := by gcongr
  rw [norm_mul, hπ]
  calc π ^ 2 / 6 * ‖(1 - (t : ℂ)) * (ρ - (θ * I) ^ 2 / 2) / t ^ 2 +
        (1 - t) ^ 2 * (2 * (θ * I) * ρ + ρ ^ 2) / t ^ 3 +
        ((1 - t) * (θ * I + ρ)) ^ 3 / (t ^ 3 * (t - (1 - t) * (θ * I + ρ)))‖
      ≤ π ^ 2 / 6 * (2 / 9 * |θ| ^ 3 / t ^ 2 + 3 * |θ| ^ 3 / t ^ 3 + |θ| ^ 3 / t ^ 4) :=
        by gcongr; exact norm_add₃_le.trans (by linarith)
    _ = π ^ 2 / 6 * |θ| ^ 3 * (2 / 9 * t ^ 2 + 3 * t + 1) / t ^ 4 := by
        field_simp
    _ ≤ π ^ 2 / 6 * |θ| ^ 3 * 6 / t ^ 4 := by
        gcongr
        nlinarith
    _ = π ^ 2 * |θ| ^ 3 / t ^ 4 := by ring

end Expansion

/-! ### The integrand on the central arc -/

/-- `β = π² r(1 + r)/(6t³)`, `r = 1 - t`, `t = π/√(6n)`: Flajolet and Sedgewick's `β(r)` of (25)
for the main part `π²/(6(1 - z)) - n log z` of the exponent, on their circle `|z| = r`. -/
noncomputable def centralBeta (n : ℕ) : ℝ :=
  π ^ 2 * (1 - saddle n) * (2 - saddle n) / (6 * saddle n ^ 3)

/-- The error `X(θ)` of the quadratic approximation of the exponent at the point
`z = e^{-(t' - iθ)} = re^{iθ}` of the circle: `log P(z) - n log z` minus
`nt' + N - π²/12 + ½ log(t/2π) - βθ²/2`. -/
noncomputable def centralError (n : ℕ) (θ : ℝ) : ℂ :=
  logGenFun (circleExp n - θ * I) - n * θ * I -
    (saddleN n - π ^ 2 / 12 + (Complex.log (saddle n) - Complex.log (2 * π)) / 2 -
      centralBeta n * θ ^ 2 / 2)

/-- The prefactor `e^{nt' + N - π²/12} √(t/2π) √(2π/β)` of the central integral. -/
noncomputable def centralPrefactor (n : ℕ) : ℝ :=
  Real.exp (n * circleExp n + saddleN n - π ^ 2 / 12) * √(saddle n / (2 * π)) *
    √(2 * π / centralBeta n)

section Integrand

variable {n : ℕ}

theorem centralBeta_pos (hn : 7 ≤ n) : 0 < centralBeta n := by
  have ht := saddle_pos (n := n) (by omega)
  have ht1 := saddle_le_half hn
  unfold centralBeta
  have : 0 < 1 - saddle n := by linarith
  have : 0 < 2 - saddle n := by linarith
  positivity

/-- `√(t/2π) = exp(½ (log t - log 2π))` for `t > 0`, in `ℂ`. -/
theorem cexp_half_log_sub {t : ℝ} (ht : 0 < t) :
    cexp ((Complex.log t - Complex.log (2 * π)) / 2) = ((√(t / (2 * π)) : ℝ) : ℂ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log ht.le,
    ← Complex.ofReal_log h2π.le, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity), Real.log_div ht.ne' h2π.ne']
  congr 2
  ring

/-- **The integrand at the angle `θ`** of the circle `z = re^{iθ}`, `r = e^{-t'}`:
`r^{-n} P(re^{iθ}) e^{-inθ} = e^{nt' + N - π²/12} √(t/2π) · e^{-βθ²/2} · e^{X(θ)}`. The left
side is the integrand of `Nat.HardyRamanujan.integral_genFun_mul_exp` at `-θ`. -/
theorem circleIntegrand_neg_eq (hn : 7 ≤ n) (θ : ℝ) :
    genFun (cexp (-(circleExp n + ((-θ : ℝ) : ℂ) * I))) *
        cexp (n * (circleExp n + ((-θ : ℝ) : ℂ) * I)) =
      ((Real.exp (n * circleExp n + saddleN n - π ^ 2 / 12) * √(saddle n / (2 * π)) : ℝ) : ℂ) *
        ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) * cexp (centralError n θ) := by
  have hre : 0 < ((circleExp n : ℂ) - θ * I).re := by simpa using circleExp_pos hn
  have h1 : -((circleExp n : ℂ) + ((-θ : ℝ) : ℂ) * I) = -((circleExp n : ℂ) - θ * I) := by
    push_cast; ring
  rw [h1, ← exp_logGenFun hre, ← Complex.exp_add, Complex.ofReal_mul, ← cexp_half_log_sub
    (saddle_pos (by omega)), Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [centralError]
  push_cast
  ring

/-- `θ₀/t = √6/(π n^{1/5})`. -/
theorem centralAngle_div_saddle (hn : 0 < n) :
    centralAngle n / saddle n = √6 / π / tenthRoot n ^ 2 := by
  have hw := tenthRoot_pos hn
  have h6 : (0 : ℝ) < √6 := by positivity
  rw [centralAngle_eq_tenthRoot, saddle_eq, sqrt_natCast_eq_tenthRoot]
  field_simp

/-- `N θ₀ = π/(√6 n^{1/5})`. -/
theorem saddleN_mul_centralAngle (hn : 0 < n) :
    saddleN n * centralAngle n = π / √6 / tenthRoot n ^ 2 := by
  have hw := tenthRoot_pos hn
  have h6 : (0 : ℝ) < √6 := by positivity
  rw [centralAngle_eq_tenthRoot, saddleN_eq, sqrt_natCast_eq_tenthRoot]
  field_simp

/-- `θ₀³/t⁴ = 36/(π⁴ n^{1/10})`. -/
theorem centralAngle_pow_three_div (hn : 0 < n) :
    centralAngle n ^ 3 / saddle n ^ 4 = 36 / π ^ 4 / tenthRoot n := by
  have hw := tenthRoot_pos hn
  have h6 : (0 : ℝ) < √6 := by positivity
  have h66 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [centralAngle_eq_tenthRoot, saddle_eq, sqrt_natCast_eq_tenthRoot]
  field_simp
  rw [show √6 ^ 4 = (√6 ^ 2) ^ 2 by ring, h66]
  ring

/-- **The error of the quadratic approximation on the central arc**: for `|θ| ≤ θ₀`,
`|X(θ)| ≤ C(t + θ₀) + π² θ₀³/t⁴ + N θ₀ + (3/4) θ₀/t`, where `C` is the constant of (68). The four
terms are the error `O(w)` of (68), the cubic error of the expansion of the main part
(`Nat.HardyRamanujan.norm_mainPart_sub_le`), its linear term `-iNθ`, and `½ log(w/t)`. -/
theorem norm_centralError_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ τ : ℂ, 0 < τ.re → |τ.im| ≤ τ.re → ‖τ‖ ≤ 1 / 2 →
      ‖logGenFun τ - (π ^ 2 / (6 * (1 - cexp (-τ))) + Complex.log (1 - cexp (-τ)) / 2 -
        π ^ 2 / 12 - Complex.log (2 * π) / 2)‖ ≤ C * ‖1 - cexp (-τ)‖)
    (hn : 7 ≤ n) (ht8 : saddle n ≤ 1 / 8) (hθt : centralAngle n ≤ saddle n / 4) {θ : ℝ}
    (hθ : |θ| ≤ centralAngle n) :
    ‖centralError n θ‖ ≤ C * (saddle n + centralAngle n) +
      π ^ 2 * centralAngle n ^ 3 / saddle n ^ 4 + saddleN n * centralAngle n +
      3 / 4 * (centralAngle n / saddle n) := by
  set t := saddle n with htdef
  set θ₀ := centralAngle n with hθ₀def
  have ht := saddle_pos (n := n) (by omega)
  have ht2 := saddle_le_half hn
  have hc := circleExp_pos hn
  have hcle := circleExp_le hn
  have hθ₀ := centralAngle_pos (n := n) (by omega)
  have hθ1 : |θ| ≤ 1 := by linarith
  set τ : ℂ := circleExp n - θ * I with hτ
  set w : ℂ := 1 - cexp (-τ) with hw
  -- `z = e^{-τ} = (1 - t) e^{iθ}`
  have hz : cexp (-τ) = (1 - t) * cexp (θ * I) := by
    rw [hτ, show -((circleExp n : ℂ) - θ * I) = ((-circleExp n : ℝ) : ℂ) + θ * I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, exp_neg_circleExp hn]
    push_cast
    ring
  -- (68) applies at `τ`
  have hτre : τ.re = circleExp n := by simp [hτ]
  have hτim : τ.im = -θ := by simp [hτ]
  have hE : ‖logGenFun τ - (π ^ 2 / (6 * w) + Complex.log w / 2 - π ^ 2 / 12 -
      Complex.log (2 * π) / 2)‖ ≤ C * ‖w‖ := by
    refine hC τ (by rw [hτre]; exact hc) ?_ ?_
    · rw [hτre, hτim, abs_neg]
      exact hθ.trans (centralAngle_le_circleExp hn)
    · refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hc.le, norm_mul, Complex.norm_real, norm_I,
        mul_one, Real.norm_eq_abs]
      nlinarith
  -- `|w - t| ≤ |θ|`
  have hwt : ‖w - t‖ ≤ |θ| := by
    have e : w - t = -((1 - t) * (cexp (I * θ) - 1)) := by
      rw [hw, hz, mul_comm (θ : ℂ) I]; ring
    rw [e, norm_neg, norm_mul]
    have hr : ‖(1 - (t : ℂ))‖ = 1 - t := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [hr]
    calc (1 - t) * ‖cexp (I * θ) - 1‖ ≤ 1 * |θ| := by
          gcongr
          · linarith
          · simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      _ = |θ| := one_mul _
  have hwn : ‖w‖ ≤ t + θ₀ := by
    have := norm_le_norm_add_norm_sub' w (t : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at this
    linarith
  -- the main part
  have hM := norm_mainPart_sub_le ht ht2 hθ1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnt : (n : ℂ) = π ^ 2 / (6 * t ^ 2) := by
    have h := saddle_sq (n := n) (by omega)
    rw [← htdef] at h
    have : (n : ℝ) = π ^ 2 / (6 * t ^ 2) := by
      rw [h]; field_simp
    exact_mod_cast this
  have hN : (saddleN n : ℂ) = π ^ 2 / (6 * t) := by
    rw [saddleN, ← htdef]
    push_cast
    rw [hnt]
    field_simp
  have hβ : (centralBeta n : ℂ) = π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) := by
    rw [centralBeta, ← htdef]; push_cast; ring
  rw [← hz, ← hw] at hM
  -- the logarithm
  have hlog : ‖(Complex.log w - Complex.log t) / 2‖ ≤ 3 / 4 * (θ₀ / t) := by
    set x : ℂ := w / t - 1 with hx
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hx1 : ‖x‖ ≤ θ₀ / t := by
      rw [hx, show w / t - 1 = (w - t) / t by field_simp, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      gcongr
      exact hwt.trans hθ
    have hx2 : ‖x‖ ≤ 1 / 2 := by
      refine hx1.trans ?_
      rw [div_le_iff₀ ht]
      linarith
    have hw0 : w ≠ 0 := by
      intro h
      have := hwt
      rw [h, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le] at this
      linarith
    have e : Complex.log w - Complex.log t = Complex.log (1 + x) := by
      rw [hx, add_sub_cancel, show w / t = w * ((t⁻¹ : ℝ) : ℂ) by push_cast; ring,
        log_mul_ofReal _ (inv_pos.2 ht) _ hw0, Real.log_inv, ← Complex.ofReal_log ht.le]
      push_cast
      ring
    rw [e, norm_div, Complex.norm_two]
    have := norm_log_one_add_half_le_self hx2
    linarith
  -- the decomposition
  have hdec : centralError n θ =
      (logGenFun τ - (π ^ 2 / (6 * w) + Complex.log w / 2 - π ^ 2 / 12 -
        Complex.log (2 * π) / 2)) +
      (π ^ 2 / (6 * w) - π ^ 2 / (6 * t ^ 2) * θ * I -
        (π ^ 2 / (6 * t) - π ^ 2 / (6 * t) * θ * I -
          π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) * θ ^ 2 / 2)) -
      π ^ 2 / (6 * t) * θ * I + (Complex.log w - Complex.log t) / 2 := by
    rw [centralError, ← hτ, hnt, hN, hβ]
    ring
  have hlin : ‖(π : ℂ) ^ 2 / (6 * t) * θ * I‖ = saddleN n * |θ| := by
    rw [← hN, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (saddleN_pos (by omega)).le, Real.norm_eq_abs]
  rw [hdec]
  have hθ3 : |θ| ^ 3 ≤ θ₀ ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
  have hNθ : saddleN n * |θ| ≤ saddleN n * θ₀ := by
    gcongr
    exact (saddleN_pos (by omega)).le
  calc _ ≤ ‖logGenFun τ - (π ^ 2 / (6 * w) + Complex.log w / 2 - π ^ 2 / 12 -
          Complex.log (2 * π) / 2)‖ +
        ‖π ^ 2 / (6 * w) - π ^ 2 / (6 * t ^ 2) * θ * I -
          (π ^ 2 / (6 * t) - π ^ 2 / (6 * t) * θ * I -
            π ^ 2 * (1 - t) * (2 - t) / (6 * t ^ 3) * θ ^ 2 / 2)‖ +
        ‖(π : ℂ) ^ 2 / (6 * t) * θ * I‖ + ‖(Complex.log w - Complex.log t) / 2‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ C * (t + θ₀) + π ^ 2 * θ₀ ^ 3 / t ^ 4 + saddleN n * θ₀ + 3 / 4 * (θ₀ / t) := by
        rw [hlin]
        gcongr
        · exact hE.trans (by gcongr)
        · exact hM.trans (by gcongr)

end Integrand

/-! ### The Gaussian integral -/

section Gaussian

variable {n : ℕ}

/-- `θ₀ √β → ∞`: `θ₀² β ≥ (π²/8) θ₀²/t³ = (6√6/(8π)) n^{1/10}`. -/
theorem tendsto_centralAngle_mul_sqrt_centralBeta :
    Tendsto (fun n ↦ centralAngle n * √(centralBeta n)) atTop atTop := by
  have hlow : ∀ᶠ n in atTop, 6 * √6 / (8 * π) * tenthRoot n ≤
      (centralAngle n * √(centralBeta n)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    have ht := saddle_pos (n := n) (by omega)
    have ht2 := saddle_le_half hn
    have hθ := centralAngle_sq_div (n := n) (by omega)
    rw [mul_pow, Real.sq_sqrt (centralBeta_pos hn).le, centralBeta]
    have hπ := Real.pi_pos
    have h34 : 3 / 4 ≤ (1 - saddle n) * (2 - saddle n) := by nlinarith
    have e : centralAngle n ^ 2 * (π ^ 2 * (1 - saddle n) * (2 - saddle n) /
        (6 * saddle n ^ 3)) = centralAngle n ^ 2 / saddle n ^ 3 * (π ^ 2 / 6) *
          ((1 - saddle n) * (2 - saddle n)) := by
      field_simp
    rw [e, hθ]
    have h0 : 0 ≤ 6 * √6 * tenthRoot n / π ^ 3 * (π ^ 2 / 6) :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (tenthRoot_nonneg n)) (by positivity))
        (by positivity)
    calc 6 * √6 / (8 * π) * tenthRoot n = 6 * √6 * tenthRoot n / π ^ 3 * (π ^ 2 / 6) * (3 / 4) :=
          by field_simp; ring
      _ ≤ 6 * √6 * tenthRoot n / π ^ 3 * (π ^ 2 / 6) * ((1 - saddle n) * (2 - saddle n)) := by
          gcongr
  have h := tendsto_tenthRoot.const_mul_atTop (by positivity : (0 : ℝ) < 6 * √6 / (8 * π))
  have h2 : Tendsto (fun n ↦ (centralAngle n * √(centralBeta n)) ^ 2) atTop atTop :=
    tendsto_atTop_mono' _ hlow h
  refine (Real.tendsto_sqrt_atTop.comp h2).congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  have := centralAngle_pos (n := n) (by omega)
  simp [Real.sqrt_sq (mul_nonneg this.le (Real.sqrt_nonneg _))]

/-- **The Gaussian approximation, with its tails completed** (Flajolet and Sedgewick, (29)-(32)):
`∫_{-θ₀}^{θ₀} e^{-βθ²/2} dθ ~ √(2π/β)`. With `x = θ√β` the integral is
`β^{-1/2} ∫_{-θ₀√β}^{θ₀√β} e^{-x²/2} dx`, and `θ₀√β → ∞`. -/
theorem tendsto_integral_gaussian_div :
    Tendsto (fun n ↦ (∫ θ in -centralAngle n..centralAngle n,
      Real.exp (-(centralBeta n * θ ^ 2 / 2))) / √(2 * π / centralBeta n)) atTop (𝓝 1) := by
  have hint : MeasureTheory.Integrable fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hG : ∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2) = √(2 * π) := by
    rw [integral_gaussian]; congr 1; field_simp
  have hlim := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot.comp tendsto_centralAngle_mul_sqrt_centralBeta)
    tendsto_centralAngle_mul_sqrt_centralBeta
  rw [hG] at hlim
  have h2π : (0 : ℝ) < √(2 * π) := by positivity
  have h := hlim.div_const (√(2 * π))
  rw [div_self h2π.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  have hβ := centralBeta_pos hn
  have hb : 0 < √(centralBeta n) := Real.sqrt_pos.2 hβ
  have hsub := intervalIntegral.integral_comp_mul_left (a := -centralAngle n) (b := centralAngle n)
    (fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2)) hb.ne'
  have e : (fun θ : ℝ ↦ Real.exp (-(1 / 2) * (√(centralBeta n) * θ) ^ 2)) =
      fun θ ↦ Real.exp (-(centralBeta n * θ ^ 2 / 2)) := by
    ext θ
    rw [mul_pow, Real.sq_sqrt hβ.le]
    ring_nf
  simp only [e] at hsub
  rw [Function.comp_def, hsub, smul_eq_mul, Real.sqrt_div' _ hβ.le, mul_neg]
  field_simp

end Gaussian

/-! ### The prefactor -/

section Prefactor

variable {n : ℕ}

/-- `|t' - t - t²/2| ≤ 2t³`, `t' = -log(1 - t)`, by Mathlib's `Real.abs_log_sub_add_sum_range_le`.
-/
theorem abs_circleExp_sub_le (hn : 7 ≤ n) :
    |circleExp n - saddle n - saddle n ^ 2 / 2| ≤ 2 * saddle n ^ 3 := by
  have ht := saddle_pos (n := n) (by omega)
  have ht2 := saddle_le_half hn
  have h := Real.abs_log_sub_add_sum_range_le (x := saddle n)
    (by rw [abs_of_pos ht]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_of_pos ht] at h
  have e : circleExp n - saddle n - saddle n ^ 2 / 2 =
      -(saddle n + saddle n ^ 2 / 2 + Real.log (1 - saddle n)) := by
    rw [circleExp]; ring
  rw [e, abs_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_pos ht 3]

/-- The prefactor against the main term:
`e^{nt' + N - π²/12} √(t/2π) √(2π/β) / (2π e^{π√(2n/3)}/(4√3 n))
  = e^{n(t' - t - t²/2)} √(2/((1 - t)(2 - t)))`, as `N = nt`, `π²/12 = nt²/2` and
`n²t⁴ = π⁴/36`. -/
theorem centralPrefactor_div_eq (hn : 7 ≤ n) :
    centralPrefactor n / (2 * π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n))) =
      Real.exp (n * (circleExp n - saddle n - saddle n ^ 2 / 2)) *
        √(2 / ((1 - saddle n) * (2 - saddle n))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := saddle_pos (n := n) (by omega)
  have ht2 := saddle_le_half hn
  have hβ := centralBeta_pos hn
  have hπ := Real.pi_pos
  have hsq : 6 * n * saddle n ^ 2 = π ^ 2 := by
    rw [saddle_sq (by omega)]; field_simp
  have hr1 : 0 < 1 - saddle n := by linarith
  have hr2 : 0 < 2 - saddle n := by linarith
  -- the exponentials
  have hexp : Real.exp (n * circleExp n + saddleN n - π ^ 2 / 12) /
      Real.exp (π * √(2 * n / 3)) = Real.exp (n * (circleExp n - saddle n - saddle n ^ 2 / 2)) := by
    rw [← two_mul_saddleN, ← Real.exp_sub, saddleN, ← hsq]
    congr 1
    ring
  -- the square roots
  have hroot : √(saddle n / (2 * π)) * √(2 * π / centralBeta n) * (4 * √3 * n) / (2 * π) =
      √(2 / ((1 - saddle n) * (2 - saddle n))) := by
    have h3 : (4 * √3 * n) / (2 * π) = √(12 * n ^ 2 / π ^ 2) := by
      have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [show 12 * (n : ℝ) ^ 2 / π ^ 2 = ((4 * √3 * n) / (2 * π)) ^ 2 by
        rw [div_pow, mul_pow, mul_pow, h33]; field_simp; ring]
      exact (Real.sqrt_sq (by positivity)).symm
    rw [mul_div_assoc, h3, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [centralBeta]
    have h36 : (n : ℝ) ^ 2 * saddle n ^ 4 = π ^ 4 / 36 := by
      rw [show (n : ℝ) ^ 2 * saddle n ^ 4 = (n * saddle n ^ 2) ^ 2 by ring,
        show (n : ℝ) * saddle n ^ 2 = π ^ 2 / 6 by linarith]
      ring
    field_simp
    linear_combination 72 * h36
  rw [centralPrefactor, ← hexp, ← hroot]
  field_simp

/-- **The prefactor tends to the main term**: `e^{nt' + N - π²/12} √(t/2π) √(2π/β)` divided by
`2π e^{π√(2n/3)}/(4√3 n)` tends to `1`, as `n(t' - t - t²/2) = O(nt³) = O(t)` and `t → 0`. -/
theorem tendsto_centralPrefactor_div :
    Tendsto (fun n ↦ centralPrefactor n /
      (2 * π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ n * (circleExp n - saddle n - saddle n ^ 2 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun n ↦ π ^ 2 / 3 * saddle n) atTop (𝓝 0) := by
      simpa using tendsto_saddle.const_mul (π ^ 2 / 3)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsq : 6 * n * saddle n ^ 2 = π ^ 2 := by
      rw [saddle_sq (by omega)]; field_simp
    rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs]
    calc (n : ℝ) * |circleExp n - saddle n - saddle n ^ 2 / 2| ≤ n * (2 * saddle n ^ 3) := by
          gcongr; exact abs_circleExp_sub_le hn
      _ = π ^ 2 / 3 * saddle n := by rw [← hsq]; ring
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (n * (circleExp n - saddle n - saddle n ^ 2 / 2)))
      atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at this
    exact this
  have hr : Tendsto (fun n ↦ √(2 / ((1 - saddle n) * (2 - saddle n)))) atTop (𝓝 1) := by
    have h : Tendsto (fun n ↦ 2 / ((1 - saddle n) * (2 - saddle n))) atTop (𝓝 (2 / ((1 - 0) *
        (2 - 0)))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.sub tendsto_saddle).mul
        (tendsto_const_nhds.sub tendsto_saddle)) (by norm_num)
    norm_num at h
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this
    exact this
  have h := hexp.mul hr
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  exact (centralPrefactor_div_eq hn).symm

end Prefactor

/-! ### The central integral -/

section Limit

variable {n : ℕ}

theorem continuous_centralError (hn : 7 ≤ n) : Continuous (centralError n) := by
  have hc := circleExp_pos hn
  have hL : Continuous fun θ : ℝ ↦ logGenFun (circleExp n - θ * I) :=
    continuousOn_logGenFun.comp_continuous (by fun_prop) fun θ ↦ by
      change 0 < ((circleExp n : ℂ) - θ * I).re
      simpa using hc
  unfold centralError
  fun_prop

/-- **The central integral**: with `θ ↦ -θ`,
`∫_{-θ₀}^{θ₀} P(e^{-(t'+iθ)}) e^{n(t'+iθ)} dθ = ∫_{-θ₀}^{θ₀} r^{-n} P(re^{iθ}) e^{-inθ} dθ`
`= e^{nt' + N - π²/12} √(t/2π) ∫_{-θ₀}^{θ₀} e^{-βθ²/2} e^{X(θ)} dθ`. -/
theorem integral_central (hn : 7 ≤ n) :
    ∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)) =
      ((Real.exp (n * circleExp n + saddleN n - π ^ 2 / 12) * √(saddle n / (2 * π)) : ℝ) : ℂ) *
        ∫ θ in -centralAngle n..centralAngle n,
          ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) * cexp (centralError n θ) := by
  have h := intervalIntegral.integral_comp_neg (a := -centralAngle n) (b := centralAngle n)
    (fun θ : ℝ ↦ genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)))
  rw [neg_neg] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; ring] at *
  have := circleIntegrand_neg_eq hn θ
  push_cast at this ⊢
  rw [this]
  ring

/-- **The central approximation** (Flajolet and Sedgewick, Example VIII.8 (i), with Example VIII.7
and their (29)-(32)): the integral over the central arc `|θ| ≤ n^{-7/10}` of their circle,
divided by `2π e^{π√(2n/3)}/(4√3 n)`, tends to `1`. By `Nat.HardyRamanujan.integral_central` it
is the prefactor (`Nat.HardyRamanujan.tendsto_centralPrefactor_div`) times
`(∫ e^{-βθ²/2} e^{X(θ)} dθ)/√(2π/β)`, which is the Gaussian ratio
(`Nat.HardyRamanujan.tendsto_integral_gaussian_div`) plus at most `2δ_n` times it, since
`|e^{X} - 1| ≤ 2|X| ≤ 2δ_n` (`Nat.HardyRamanujan.norm_centralError_le`) and `δ_n → 0`. -/
theorem tendsto_integral_central_div :
    Tendsto (fun n : ℕ ↦ (∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I))) /
      ((2 * π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)) : ℝ) : ℂ)) atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_logGenFun_sub_le_one_sub_exp
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ τ : ℂ, 0 < τ.re → |τ.im| ≤ τ.re → ‖τ‖ ≤ 1 / 2 →
      ‖logGenFun τ - (π ^ 2 / (6 * (1 - cexp (-τ))) + Complex.log (1 - cexp (-τ)) / 2 -
        π ^ 2 / 12 - Complex.log (2 * π) / 2)‖ ≤ C * ‖1 - cexp (-τ)‖ :=
    fun τ h1 h2 h3 ↦ (hC₀ τ h1 h2 h3).trans (by gcongr; exact le_max_left _ _)
  -- the bound `δ_n` and its limit
  set δ : ℕ → ℝ := fun n ↦ C * (saddle n + centralAngle n) +
    π ^ 2 * centralAngle n ^ 3 / saddle n ^ 4 + saddleN n * centralAngle n +
    3 / 4 * (centralAngle n / saddle n) with hδ
  have hT2 : Tendsto (fun n ↦ tenthRoot n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_tenthRoot
  have hθt : Tendsto (fun n ↦ centralAngle n / saddle n) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop hT2).congr' ((eventually_gt_atTop 0).mono fun n hn ↦
      (centralAngle_div_saddle hn).symm)
  have hθ0 : Tendsto centralAngle atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_saddle ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using (centralAngle_pos hn).le
    · filter_upwards [eventually_gt_atTop 0] with n hn using centralAngle_le_saddle hn
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C * (saddle n + centralAngle n)) atTop (𝓝 0) := by
      simpa using (tendsto_saddle.add hθ0).const_mul C
    have h2 : Tendsto (fun n ↦ π ^ 2 * centralAngle n ^ 3 / saddle n ^ 4) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := 36 / π ^ 4)).div_atTop tendsto_tenthRoot
      have h := this.const_mul (π ^ 2)
      rw [mul_zero] at h
      refine h.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      change _ = π ^ 2 * centralAngle n ^ 3 / saddle n ^ 4
      rw [mul_div_assoc, centralAngle_pow_three_div hn]
    have h3 : Tendsto (fun n ↦ saddleN n * centralAngle n) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop hT2).congr' ((eventually_gt_atTop 0).mono fun n hn ↦
        (saddleN_mul_centralAngle hn).symm)
    have h4 := hθt.const_mul (3 / 4)
    rw [mul_zero] at h4
    simpa [hδ] using ((h1.add h2).add h3).add h4
  -- the Gaussian ratio and the prefactor
  set G : ℕ → ℝ := fun n ↦ ∫ θ in -centralAngle n..centralAngle n,
    Real.exp (-(centralBeta n * θ ^ 2 / 2)) with hGdef
  set S : ℕ → ℝ := fun n ↦ √(2 * π / centralBeta n) with hSdef
  set D : ℕ → ℂ := fun n ↦ (∫ θ in -centralAngle n..centralAngle n,
    ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) * (cexp (centralError n θ) - 1)) /
      (S n : ℂ) with hDdef
  have hGS : Tendsto (fun n ↦ G n / S n) atTop (𝓝 1) := tendsto_integral_gaussian_div
  have hD : Tendsto D atTop (𝓝 0) := by
    have hb : Tendsto (fun n ↦ 2 * δ n * (G n / S n)) atTop (𝓝 0) := by
      simpa using (hδ0.const_mul 2).mul hGS
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 7,
      tendsto_saddle.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hθt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hδ0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn ht8 hθ4 hδ1
    have ht := saddle_pos (n := n) (by omega)
    have hθt' : centralAngle n ≤ saddle n / 4 := by
      rw [div_le_iff₀ ht] at hθ4; linarith
    have hβ := centralBeta_pos hn
    have hS : 0 < S n := Real.sqrt_pos.2 (by positivity)
    have hθ₀ := centralAngle_pos (n := n) (by omega)
    have hpt (θ : ℝ) (hθ : θ ∈ Set.Ioc (-centralAngle n) (centralAngle n)) :
        ‖((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) * (cexp (centralError n θ) - 1)‖ ≤
          Real.exp (-(centralBeta n * θ ^ 2 / 2)) * (2 * δ n) := by
      have hX := norm_centralError_le hC0 hC hn ht8 hθt' (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact (norm_exp_sub_one_le (hX.trans hδ1)).trans (by gcongr)
    have hcont : Continuous fun θ : ℝ ↦ Real.exp (-(centralBeta n * θ ^ 2 / 2)) * (2 * δ n) := by
      fun_prop
    have hI := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
      (ae_of_all _ hpt) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const] at hI
    simp only [hDdef]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le, div_le_iff₀ hS]
    calc _ ≤ G n * (2 * δ n) := hI
      _ = 2 * δ n * (G n / S n) * S n := by field_simp
  have hP : Tendsto (fun n ↦ ((centralPrefactor n /
      (2 * π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n))) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := (continuous_ofReal.tendsto 1).comp tendsto_centralPrefactor_div
    rw [ofReal_one] at this
    exact this
  have hGSc : Tendsto (fun n ↦ ((G n / S n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := (continuous_ofReal.tendsto 1).comp hGS
    rw [ofReal_one] at this
    exact this
  have h := hP.mul (hGSc.add hD)
  rw [add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hβ := centralBeta_pos hn
  have hS : 0 < S n := Real.sqrt_pos.2 (by positivity)
  have hM : (0 : ℝ) < 2 * π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)) := by positivity
  have hcont : Continuous fun θ : ℝ ↦ ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) := by
    fun_prop
  have hcont2 : Continuous fun θ : ℝ ↦ ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) *
      (cexp (centralError n θ) - 1) :=
    hcont.mul ((continuous_centralError hn).cexp.sub continuous_const)
  have hsplit : ∫ θ in -centralAngle n..centralAngle n,
      ((Real.exp (-(centralBeta n * θ ^ 2 / 2)) : ℝ) : ℂ) * cexp (centralError n θ) =
      (G n : ℂ) + D n * (S n : ℂ) := by
    simp only [hDdef, hGdef]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hS.ne'), ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _)]
    congr 1
    ext θ
    ring
  have hSc : ((S n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [integral_central hn, hsplit, centralPrefactor]
  simp only [hGdef, hSdef] at hSc ⊢
  push_cast at hSc ⊢
  field_simp

end Limit

end Nat.HardyRamanujan
