module

public import IntegerPartitions.HardyRamanujan.Circle
public import IntegerPartitions.HardyRamanujan.MellinExpansion
public import IntegerPartitions.HardyRamanujan.Parameters
public import IntegerPartitions.HardyRamanujan.Tails
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The Hardy-Ramanujan formula by (67) in the variable `t = -log q`

Another proof of the Hardy-Ramanujan formula, which the proof of `Nat.isEquivalent_partitionNumber`
does not use. It differs from Flajolet and Sedgewick's (Section VIII.6, Example VIII.8) in the
variable of the central arc: there the integrand is expanded with their (68), in `1 - q`, and
here with their (67), in `t = -log q`.

Their circle `|q| = 1 - π/√(6n)` (their (65)) is `|q| = e^{-t'}`, `t' = -log(1 - π/√(6n))`; its
point at the angle `-θ` is `q = e^{-z}`, `z = t' + iθ`, and on the central arc
`|θ| ≤ θ₀ = n^{-7/10}` (their choice, as in Example VIII.7) `z = t'(1 + is)` with
`|s| ≤ θ₀/t' ≤ 1`, so that `|arg z| ≤ π/4` and (67) holds
(`Nat.HardyRamanujan.exists_norm_mellinRemainder_le`). In this variable the main part
`π²/(6z) + nz` of the exponent is a rational function of `θ`, and its expansion about the real
axis is exact, with no cubic error term: with `N₁ = π²/(6t')`, `N₂ = nt'`, `θ = c u`,
`c = t'/√N₁` and `s = u/√N₁`, `π²/(6z) + nz = N₁ + N₂ + is(N₂ - N₁) - u²/(1 + is)`, so that (67)
gives

`P(e^{-z}) e^{nz} = √(t'/2π) e^{N₁+N₂} · √(1 + is) exp(-u²/(1 + is)) e^{is(N₂ - N₁)}`
`· e^{-z/24 + R(z)}`,

where `R(z) = O(|z|²)` is the remainder of (67). As `n → ∞` the last factor tends to `e^{-u²}`:
`s → 0` while `N₂ - N₁` stays in `[0, π²]`, and `z → 0`. On the central range
`|u| ≤ U = θ₀/c` it is at most a constant times `e^{-u²/2}`, so by dominated convergence its
integral tends to `∫ e^{-u²} du = √π`. The prefactor `c √(t'/2π) e^{N₁+N₂}` is
`(t'/t)² e^{N₁+N₂-2N}` times `2√π e^{π√(2n/3)}/(4√3 n)`, `t = π/√(6n)`, and the first factor tends
to `1`. Off the central arc the proof is that of `Nat.isEquivalent_partitionNumber`
(`Nat.HardyRamanujan.norm_integral_tail_le`).

## Main statements

* `Nat.HardyRamanujan.LogVariable.integral_central`: the central integral in the scaled variable.
* `Nat.HardyRamanujan.LogVariable.tendsto_integral_centralIntegrand`: its limit `√π`.
* `Nat.HardyRamanujan.LogVariable.tendsto_centralPrefactor_div`: the prefactor against
  `2√π e^{π√(2n/3)}/(4√3 n)`.
* `Nat.HardyRamanujan.LogVariable.isEquivalent_partitionNumber`: the Hardy-Ramanujan formula.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8, (65), (67) and (68), and Example VIII.7.
-/

@[expose] public section

open Asymptotics Complex Filter Topology MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan.LogVariable

/-- The scale `c = t'/√N₁` of the substitution `θ = c u`. -/
noncomputable def centralScale (n : ℕ) : ℝ := circleExp n / √(circleN n)

/-- The half-width `U = θ₀/c` of the central range in the variable `u`. -/
noncomputable def centralRange (n : ℕ) : ℝ := centralAngle n / centralScale n

/-- The point `z = t'(1 + is)`, `s = u/√N₁`, of the circle at the angle `θ = c u`. -/
noncomputable def centralPoint (n : ℕ) (u : ℝ) : ℂ :=
  circleExp n * (1 + I * ((u / √(circleN n) : ℝ) : ℂ))

/-- The central integrand in the variable `u`:
`√(1 + is) exp(-u²/(1 + is)) e^{is(N₂ - N₁)} e^{-z/24 + R(z)}`, `s = u/√N₁`, `z = t'(1 + is)`. -/
noncomputable def centralIntegrand (n : ℕ) (u : ℝ) : ℂ :=
  Complex.sqrt (1 + I * ((u / √(circleN n) : ℝ) : ℂ)) *
    cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(circleN n) : ℝ) : ℂ))) *
    cexp (I * ((u / √(circleN n) : ℝ) : ℂ) * ((n * circleExp n - circleN n : ℝ) : ℂ)) *
    cexp (-centralPoint n u / 24 + mellinRemainder (centralPoint n u))

/-- The prefactor `c √(t'/2π) e^{N₁+N₂}` of the central integral. -/
noncomputable def centralPrefactor (n : ℕ) : ℝ :=
  centralScale n * √(circleExp n / (2 * π)) * Real.exp (circleN n + n * circleExp n)

/-! ### The parameters -/

section Parameters

variable {n : ℕ}

theorem centralScale_pos (hn : 7 ≤ n) : 0 < centralScale n :=
  _root_.div_pos (circleExp_pos hn) (Real.sqrt_pos.2 (circleN_pos hn))

theorem centralScale_mul_sqrt (hn : 7 ≤ n) : centralScale n * √(circleN n) = circleExp n :=
  div_mul_cancel₀ _ (Real.sqrt_pos.2 (circleN_pos hn)).ne'

theorem centralRange_pos (hn : 7 ≤ n) : 0 < centralRange n :=
  _root_.div_pos (centralAngle_pos (by omega)) (centralScale_pos hn)

theorem centralScale_mul_centralRange (hn : 7 ≤ n) :
    centralScale n * centralRange n = centralAngle n :=
  mul_div_cancel₀ _ (centralScale_pos hn).ne'

/-- On the central range, `s² = u²/N₁ ≤ θ₀²/t'² ≤ 1`. -/
theorem sq_div_circleN_le_one (hn : 7 ≤ n) {u : ℝ} (hu : |u| ≤ centralRange n) :
    (u / √(circleN n)) ^ 2 ≤ 1 := by
  have hN := Real.sqrt_pos.2 (circleN_pos hn)
  have hc := centralScale_pos hn
  rw [div_pow, div_le_one (by positivity), ← sq_abs u]
  have h1 : |u| ^ 2 ≤ centralRange n ^ 2 := by gcongr
  have h2 : centralRange n ≤ √(circleN n) := by
    rw [centralRange, div_le_iff₀ hc, mul_comm, centralScale_mul_sqrt hn]
    exact centralAngle_le_circleExp hn
  nlinarith [centralRange_pos hn]

/-- `U² = θ₀² π²/(6t'³) ≥ (√6/(8π)) n^{1/10}`, as `t' ≤ 2t`. -/
theorem tendsto_centralRange : Tendsto centralRange atTop atTop := by
  have hlow : ∀ᶠ n in atTop, √6 / (8 * π) * tenthRoot n ≤ centralRange n ^ 2 := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    have ht := saddle_pos (n := n) (by omega)
    have hc := circleExp_pos hn
    have hN := circleN_pos hn
    have h2 : circleExp n ≤ 2 * saddle n := by
      have := circleExp_le hn; have := saddle_le_half hn; nlinarith
    have hU : centralRange n ^ 2 = centralAngle n ^ 2 * π ^ 2 / (6 * circleExp n ^ 3) := by
      rw [centralRange, centralScale, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hN.le,
        circleN]
      field_simp
    have hθ := centralAngle_sq_div (n := n) (by omega)
    rw [hU, le_div_iff₀ (by positivity)]
    have h3 : circleExp n ^ 3 ≤ (2 * saddle n) ^ 3 := pow_le_pow_left₀ hc.le h2 3
    have h4 : centralAngle n ^ 2 = 6 * √6 * tenthRoot n / π ^ 3 * saddle n ^ 3 := by
      rw [← hθ]; field_simp
    rw [h4]
    have hπ := Real.pi_pos
    have h6 : 0 ≤ √6 / (8 * π) * tenthRoot n :=
      mul_nonneg (by positivity) (tenthRoot_nonneg n)
    calc √6 / (8 * π) * tenthRoot n * (6 * circleExp n ^ 3)
        ≤ √6 / (8 * π) * tenthRoot n * (6 * (2 * saddle n) ^ 3) := by gcongr
      _ = 6 * √6 * tenthRoot n / π ^ 3 * saddle n ^ 3 * π ^ 2 := by
          field_simp; ring
  have h := ((tendsto_tenthRoot.const_mul_atTop (by positivity : (0 : ℝ) < √6 / (8 * π))))
  have h2 : Tendsto (fun n ↦ centralRange n ^ 2) atTop atTop := tendsto_atTop_mono' _ hlow h
  have h3 := Real.tendsto_sqrt_atTop.comp h2
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  simp [Real.sqrt_sq (centralRange_pos hn).le]

/-- **The prefactor**: `c √(t'/2π) = (t'/t)² · 2√π/(4√3 n)`, by squaring: both squares are
`3t'⁴/π³` times... with `t⁴ = π⁴/(36 n²)`. -/
theorem centralScale_mul_sqrt_eq (hn : 7 ≤ n) :
    centralScale n * √(circleExp n / (2 * π)) =
      (circleExp n / saddle n) ^ 2 * (2 * √π / (4 * √3 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := saddle_pos (n := n) (by omega)
  have hc := circleExp_pos hn
  have hN := circleN_pos hn
  have hlhs : 0 ≤ centralScale n * √(circleExp n / (2 * π)) :=
    mul_nonneg (centralScale_pos hn).le (Real.sqrt_nonneg _)
  have hrhs : 0 ≤ (circleExp n / saddle n) ^ 2 * (2 * √π / (4 * √3 * n)) := by positivity
  rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
  congr 1
  have e1 : (centralScale n * √(circleExp n / (2 * π))) ^ 2 = 3 * circleExp n ^ 4 / π ^ 3 := by
    rw [mul_pow, centralScale, div_pow, Real.sq_sqrt hN.le, Real.sq_sqrt (by positivity),
      circleN]
    field_simp
    ring
  have e2 : ((circleExp n / saddle n) ^ 2 * (2 * √π / (4 * √3 * n))) ^ 2 =
      circleExp n ^ 4 / saddle n ^ 4 * (π / (12 * n ^ 2)) := by
    have hs : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((circleExp n / saddle n) ^ 2 * (2 * √π / (4 * √3 * n))) ^ 2
        = circleExp n ^ 4 / saddle n ^ 4 * (4 * √π ^ 2 / (16 * √3 ^ 2 * n ^ 2)) := by
          field_simp
          norm_num
      _ = circleExp n ^ 4 / saddle n ^ 4 * (π / (12 * n ^ 2)) := by
          rw [hs, h3]; field_simp; norm_num
  have h4 : saddle n ^ 4 = π ^ 4 / (36 * n ^ 2) := by
    rw [show saddle n ^ 4 = (saddle n ^ 2) ^ 2 by ring, saddle_sq (by omega)]
    ring
  rw [e1, e2, h4]
  field_simp
  ring

/-- **The prefactor tends to the main term**: `c √(t'/2π) e^{N₁+N₂}` divided by
`2√π e^{π√(2n/3)}/(4√3 n)` is `(t'/t)² e^{N₁+N₂-2N}`, which tends to `1`. -/
theorem tendsto_centralPrefactor_div :
    Tendsto (fun n ↦ centralPrefactor n /
      (2 * √π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)))) atTop (𝓝 1) := by
  have hratio : Tendsto (fun n ↦ circleExp n / saddle n) atTop (𝓝 1) := by
    have hup : Tendsto (fun n ↦ 1 + 2 * saddle n) atTop (𝓝 1) := by
      simpa using (tendsto_saddle.const_mul 2).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 7] with n hn
      rw [le_div_iff₀ (saddle_pos (by omega)), one_mul]
      exact saddle_le_circleExp hn
    · filter_upwards [eventually_ge_atTop 7] with n hn
      have ht := saddle_pos (n := n) (by omega)
      rw [div_le_iff₀ ht]
      nlinarith [circleExp_le hn]
  have hexp : Tendsto (fun n ↦ Real.exp (circleN n + n * circleExp n - 2 * saddleN n)) atTop
      (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ circleN n + n * circleExp n - 2 * saddleN n) atTop (𝓝 0) := by
      have hup : Tendsto (fun n ↦ π ^ 2 * saddle n) atTop (𝓝 0) := by
        simpa using tendsto_saddle.const_mul (π ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 7] with n hn
        linarith [(circleN_add_sub_le hn).1]
      · filter_upwards [eventually_ge_atTop 7] with n hn
        exact (circleN_add_sub_le hn).2
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have h := (hratio.pow 2).mul hexp
  rw [one_pow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : 0 < 2 * √π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)) := by positivity
  rw [centralPrefactor, centralScale_mul_sqrt_eq hn, ← two_mul_saddleN, Real.exp_sub]
  field_simp

end Parameters

/-! ### The integrand -/

section Integrand

variable {n : ℕ}

theorem centralPoint_re (u : ℝ) : (centralPoint n u).re = circleExp n := by
  simp [centralPoint]

theorem centralPoint_ne_zero (hn : 7 ≤ n) (u : ℝ) : centralPoint n u ≠ 0 := fun h ↦ by
  have := congrArg re h
  rw [centralPoint_re, zero_re] at this
  exact (circleExp_pos hn).ne' this

/-- `π²/(6z) + nz = N₁ + N₂ + is(N₂ - N₁) - u²/(1 + is)` for `z = t(1 + is)`, when `π² = 6tN₁`,
`N₂ = nt` and `u² = N₁ s²`. -/
private theorem exponent_identity (t N₁ N₂ s u m p : ℂ) (ht : t ≠ 0) (hA : 1 + I * s ≠ 0)
    (hp : p ^ 2 = 6 * t * N₁) (hN₂ : N₂ = m * t) (hu : u ^ 2 = N₁ * s ^ 2) :
    p ^ 2 / (6 * (t * (1 + I * s))) + m * (t * (1 + I * s)) =
      N₁ + N₂ + -u ^ 2 / (1 + I * s) + I * s * (N₂ - N₁) := by
  rw [hu, hp, hN₂]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `exp(½ (log z - log 2π)) = √(t'/2π) √(1 + is)`. -/
private theorem exp_half_log_sub (hn : 7 ≤ n) (u : ℝ) :
    cexp ((Complex.log (centralPoint n u) - Complex.log (2 * π)) / 2) =
      √(circleExp n / (2 * π)) * Complex.sqrt (1 + I * ((u / √(circleN n) : ℝ) : ℂ)) := by
  have hz0 := centralPoint_ne_zero hn u
  have hc := circleExp_pos hn
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hlog : Complex.log (centralPoint n u) - Complex.log (2 * π) =
      Complex.log (centralPoint n u / (2 * π)) := by
    rw [show centralPoint n u / (2 * π) = centralPoint n u * (((2 * π)⁻¹ : ℝ) : ℂ) by
        push_cast; ring,
      log_mul_ofReal _ (inv_pos.2 h2π) _ hz0, Real.log_inv,
      show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_log h2π.le]
    push_cast
    ring
  have hw : centralPoint n u / (2 * π) =
      ((circleExp n / (2 * π) : ℝ) : ℂ) * (1 + I * ((u / √(circleN n) : ℝ) : ℂ)) := by
    rw [centralPoint]
    push_cast
    ring
  have hw0 : centralPoint n u / (2 * π) ≠ 0 :=
    div_ne_zero hz0 (by exact_mod_cast h2π.ne')
  rw [hlog, show Complex.log (centralPoint n u / (2 * π)) / 2 =
      Complex.log (centralPoint n u / (2 * π)) * (2⁻¹ : ℂ) by ring, ← cpow_def_of_ne_zero hw0,
    hw, ofReal_mul_cpow (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  norm_num

/-- **The central integrand**: at `θ = c u`, by (67),
`P(e^{-z}) e^{nz} = √(t'/2π) e^{N₁+N₂} · √(1 + is) exp(-u²/(1 + is)) e^{is(N₂-N₁)}`
`· e^{-z/24 + R(z)}`. -/
theorem genFun_mul_exp_centralScale (hn : 7 ≤ n) (u : ℝ) :
    genFun (cexp (-(circleExp n + (centralScale n * u : ℝ) * I))) *
        cexp (n * (circleExp n + (centralScale n * u : ℝ) * I)) =
      ((√(circleExp n / (2 * π)) * Real.exp (circleN n + n * circleExp n) : ℝ) : ℂ) *
        centralIntegrand n u := by
  have hc := circleExp_pos hn
  have hN := circleN_pos hn
  have hsN := Real.sqrt_pos.2 hN
  have hz : (circleExp n : ℂ) + (centralScale n * u : ℝ) * I = centralPoint n u := by
    rw [centralPoint, centralScale]
    push_cast
    field_simp
  have hre : 0 < (centralPoint n u).re := by rw [centralPoint_re]; exact hc
  rw [hz, genFun_exp_neg_eq_exp hre]
  set z := centralPoint n u with hzdef
  have hA0 : (1 : ℂ) + I * ((u / √(circleN n) : ℝ) : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have hu' : u ^ 2 = circleN n * (u / √(circleN n)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hN.le]; field_simp
  have hexp : (π : ℂ) ^ 2 / (6 * z) + n * z =
      ((circleN n + n * circleExp n : ℝ) : ℂ) +
        -(u : ℂ) ^ 2 / (1 + I * ((u / √(circleN n) : ℝ) : ℂ)) +
        I * ((u / √(circleN n) : ℝ) : ℂ) * ((n * circleExp n - circleN n : ℝ) : ℂ) := by
    have h := exponent_identity (circleExp n) (circleN n) (n * circleExp n)
      ((u / √(circleN n) : ℝ) : ℂ) u n π (by exact_mod_cast hc.ne') hA0
      (by exact_mod_cast pi_sq_eq_circleExp_mul_circleN hn) rfl (by exact_mod_cast hu')
    rw [hzdef, centralPoint]
    push_cast at h ⊢
    rw [h]
  have key : cexp ((π : ℂ) ^ 2 / (6 * z) + (Complex.log z - Complex.log (2 * π)) / 2 - z / 24 +
      mellinRemainder z) * cexp (n * z) =
      cexp ((π : ℂ) ^ 2 / (6 * z) + n * z) *
        cexp ((Complex.log z - Complex.log (2 * π)) / 2) * cexp (-z / 24 + mellinRemainder z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [key, hexp, exp_half_log_sub hn u, centralIntegrand, Complex.exp_add, Complex.exp_add]
  push_cast
  ring

end Integrand

/-! ### Dominated convergence -/

section Limit

variable {n : ℕ}

theorem continuous_centralIntegrand (hn : 7 ≤ n) : Continuous (centralIntegrand n) := by
  have hc := circleExp_pos hn
  have hA : Continuous fun u : ℝ ↦ (1 : ℂ) + I * ((u / √(circleN n) : ℝ) : ℂ) := by fun_prop
  have hA0 (u : ℝ) : (1 : ℂ) + I * ((u / √(circleN n) : ℝ) : ℂ) ≠ 0 := by
    simp [Complex.ext_iff]
  have hz : Continuous (centralPoint n) := by unfold centralPoint; fun_prop
  have hsq : Continuous fun u : ℝ ↦ Complex.sqrt (1 + I * ((u / √(circleN n) : ℝ) : ℂ)) :=
    continuous_iff_continuousAt.2 fun u ↦
      (continuousAt_sqrt (Or.inl (by simp))).comp hA.continuousAt
  have hG : Continuous fun u : ℝ ↦
      cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(circleN n) : ℝ) : ℂ))) :=
    ((continuous_ofReal.pow 2).neg.div hA hA0).cexp
  have hR : Continuous fun u ↦ mellinRemainder (centralPoint n u) :=
    continuous_iff_continuousAt.2 fun u ↦ (continuousAt_mellinRemainder
      (by rw [centralPoint_re]; exact hc)).comp hz.continuousAt
  unfold centralIntegrand
  exact ((hsq.mul hG).mul (by fun_prop)).mul ((hz.neg.div_const 24).add hR).cexp

/-- On the central range and for `R(z)` bounded by `C|z|²` on `|Im z| ≤ Re z`, the integrand is at
most `2 e^{1 + 4C} e^{-u²/2}`. -/
theorem norm_centralIntegrand_le (hn : 7 ≤ n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t : ℂ, 0 < t.re → |t.im| ≤ t.re → ‖mellinRemainder t‖ ≤ C * ‖t‖ ^ 2) {u : ℝ}
    (hu : |u| ≤ centralRange n) :
    ‖centralIntegrand n u‖ ≤ 2 * Real.exp (1 + 4 * C) * Real.exp (-(1 / 2) * u ^ 2) := by
  have hc := circleExp_pos hn
  have hc1 := circleExp_le_one hn
  have hs := sq_div_circleN_le_one hn hu
  set s := u / √(circleN n) with hs_def
  have hs1 : |s| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hs
  have hzre : (centralPoint n u).re = circleExp n := centralPoint_re u
  have hzim : (centralPoint n u).im = circleExp n * s := by simp [centralPoint, hs_def]
  have hznorm : ‖centralPoint n u‖ ≤ 2 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [hzre, hzim, abs_mul, abs_of_pos hc]
    nlinarith [abs_nonneg s]
  have hsec : |(centralPoint n u).im| ≤ (centralPoint n u).re := by
    rw [hzre, hzim, abs_mul, abs_of_pos hc]
    nlinarith [abs_nonneg s]
  have hR : ‖mellinRemainder (centralPoint n u)‖ ≤ 4 * C := by
    refine (hC _ (by rw [hzre]; exact hc) hsec).trans ?_
    have : ‖centralPoint n u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (centralPoint n u)]
    nlinarith
  have hE : ‖cexp (-centralPoint n u / 24 + mellinRemainder (centralPoint n u))‖ ≤
      Real.exp (1 + 4 * C) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ((norm_add_le _ _).trans ?_))
    rw [norm_div, norm_neg, show ‖(24 : ℂ)‖ = 24 by norm_num]
    linarith
  have hI : ‖cexp (I * (s : ℂ) * ((n * circleExp n - circleN n : ℝ) : ℂ))‖ = 1 := by
    rw [norm_exp]
    simp
  have hG : ‖cexp (-(u : ℂ) ^ 2 / (1 + I * s))‖ ≤ Real.exp (-(1 / 2) * u ^ 2) := by
    rw [norm_exp, re_neg_sq_div]
    apply Real.exp_le_exp.2
    have h2 : u ^ 2 / 2 ≤ u ^ 2 / (1 + s ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    rw [neg_div]
    linarith
  unfold centralIntegrand
  rw [← hs_def, norm_mul, norm_mul, norm_mul, hI]
  have h1 := norm_sqrt_one_add_I_mul_le hs
  calc ‖Complex.sqrt (1 + I * s)‖ * ‖cexp (-(u : ℂ) ^ 2 / (1 + I * s))‖ * 1 *
        ‖cexp (-centralPoint n u / 24 + mellinRemainder (centralPoint n u))‖
      ≤ 2 * Real.exp (-(1 / 2) * u ^ 2) * 1 * Real.exp (1 + 4 * C) := by gcongr
    _ = _ := by ring

/-- For each `u`, the central integrand tends to `e^{-u²}`. -/
theorem tendsto_centralIntegrand (u : ℝ) :
    Tendsto (fun n ↦ centralIntegrand n u) atTop (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
  obtain ⟨C, hC⟩ := exists_norm_mellinRemainder_le
  have hs : Tendsto (fun n ↦ u / √(circleN n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_circleN)
  have hsc : Tendsto (fun n ↦ ((u / √(circleN n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp hs
  have hA : Tendsto (fun n ↦ (1 : ℂ) + I * ((u / √(circleN n) : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hsc)
  have hsq : Tendsto (fun n ↦ Complex.sqrt (1 + I * ((u / √(circleN n) : ℝ) : ℂ))) atTop
      (𝓝 1) := by
    simpa only [Function.comp_def, Complex.sqrt_one] using
      ((continuousAt_sqrt (Or.inl (by simp))).tendsto).comp hA
  have hG : Tendsto (fun n ↦ cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(circleN n) : ℝ) : ℂ))))
      atTop (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
    have := ((tendsto_const_nhds (x := -(u : ℂ) ^ 2)).div hA one_ne_zero).cexp
    rwa [div_one] at this
  have hI : Tendsto (fun n ↦ cexp (I * ((u / √(circleN n) : ℝ) : ℂ) *
      ((n * circleExp n - circleN n : ℝ) : ℂ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ I * ((u / √(circleN n) : ℝ) : ℂ) *
        ((n * circleExp n - circleN n : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun n ↦ |u / √(circleN n)| * π ^ 2) atTop (𝓝 0) := by
        simpa using (hs.abs).mul_const (π ^ 2)
      refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hb
      filter_upwards [eventually_ge_atTop 7] with n hn
      obtain ⟨h1, h2⟩ := circleN_le_and_sub_le hn
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ n * circleExp n - circleN n by linarith)]
      gcongr
    simpa using h0.cexp
  have hz : Tendsto (fun n ↦ centralPoint n u) atTop (𝓝 0) := by
    simpa only [centralPoint, Function.comp_def, ofReal_zero, zero_mul] using
      ((continuous_ofReal.tendsto 0).comp tendsto_circleExp).mul hA
  have hRem : Tendsto (fun n ↦ mellinRemainder (centralPoint n u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun n ↦ C * ‖centralPoint n u‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((continuous_norm.tendsto 0).comp hz |>.pow 2).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop 7, hs.eventually (Metric.ball_mem_nhds 0 one_pos)]
      with n hn hsn
    rw [Real.dist_eq, sub_zero] at hsn
    have hc := circleExp_pos hn
    have hzre : (centralPoint n u).re = circleExp n := centralPoint_re u
    have hzim : (centralPoint n u).im = circleExp n * (u / √(circleN n)) := by
      simp [centralPoint]
    refine hC _ (by rw [hzre]; exact hc) ?_
    rw [hzre, hzim, abs_mul, abs_of_pos hc]
    nlinarith
  have hE : Tendsto (fun n ↦ cexp (-centralPoint n u / 24 + mellinRemainder (centralPoint n u)))
      atTop (𝓝 1) := by
    simpa using ((hz.neg.div_const 24).add hRem).cexp
  have := ((hsq.mul hG).mul hI).mul hE
  simpa [centralIntegrand] using this

/-- **The central integral tends to `√π`**: `∫_{-U}^{U} (...) du → ∫ e^{-u²} du`. -/
theorem tendsto_integral_centralIntegrand :
    Tendsto (fun n ↦ ∫ u in -centralRange n..centralRange n, centralIntegrand n u) atTop
      (𝓝 (√π : ℂ)) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_mellinRemainder_le
  set C := max C₀ 0
  have hC : ∀ t : ℂ, 0 < t.re → |t.im| ≤ t.re → ‖mellinRemainder t‖ ≤ C * ‖t‖ ^ 2 :=
    fun t h1 h2 ↦ (hC₀ t h1 h2).trans (by gcongr; exact le_max_left _ _)
  have hlim : ∫ u : ℝ, cexp (-(u : ℂ) ^ 2) = (√π : ℂ) := by
    have h : (fun u : ℝ ↦ cexp (-(u : ℂ) ^ 2)) = fun u ↦ ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := by
      ext u; push_cast; ring_nf
    rw [h, integral_complex_ofReal, integral_gaussian, div_one]
  rw [← hlim]
  have hcongr : ∀ᶠ n in atTop, ∫ u in -centralRange n..centralRange n, centralIntegrand n u =
      ∫ u, (Set.Ioc (-centralRange n) (centralRange n)).indicator (centralIntegrand n) u := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    rw [intervalIntegral.integral_of_le (by linarith [centralRange_pos hn]),
      integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ 2 * Real.exp (1 + 4 * C) * Real.exp (-(1 / 2) * u ^ 2)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 7] with n hn
    exact (continuous_centralIntegrand hn).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop 7] with n hn
    refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc (-centralRange n) (centralRange n)
    · rw [Set.indicator_of_mem hu]
      exact norm_centralIntegrand_le hn (le_max_right _ _) hC (abs_le.2 ⟨hu.1.le, hu.2⟩)
    · rw [Set.indicator_of_notMem hu, norm_zero]
      positivity
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  · refine ae_of_all _ fun u ↦ (tendsto_centralIntegrand u).congr' ?_
    filter_upwards [tendsto_centralRange.eventually_gt_atTop |u|] with n hn
    rw [Set.indicator_of_mem]
    exact ⟨by linarith [neg_abs_le u], (le_abs_self u).trans hn.le⟩

/-- **The central integral** in the variable `u`: with `θ = c u`,
`∫_{-θ₀}^{θ₀} P(e^{-(t'+iθ)}) e^{n(t'+iθ)} dθ = c √(t'/2π) e^{N₁+N₂} ∫_{-U}^{U} (...) du`. -/
theorem integral_central (hn : 7 ≤ n) :
    ∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)) =
      (centralPrefactor n : ℂ) * ∫ u in -centralRange n..centralRange n, centralIntegrand n u := by
  have hc := centralScale_pos hn
  have h := intervalIntegral.integral_comp_mul_left (a := -centralRange n) (b := centralRange n)
    (fun θ : ℝ ↦ genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)))
    hc.ne'
  rw [mul_neg, centralScale_mul_centralRange hn] at h
  have h' : ∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)) =
      centralScale n • ∫ u in -centralRange n..centralRange n,
        genFun (cexp (-(circleExp n + (centralScale n * u : ℝ) * I))) *
          cexp (n * (circleExp n + (centralScale n * u : ℝ) * I)) := by
    rw [h, smul_inv_smul₀ hc.ne']
  rw [h']
  simp only [genFun_mul_exp_centralScale hn, intervalIntegral.integral_const_mul]
  rw [Complex.real_smul, centralPrefactor]
  push_cast
  ring

end Limit

/-! ### The Hardy-Ramanujan formula -/

/-- **The Hardy-Ramanujan formula** by (67) in the variable `t = -log q`:
`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞` (Hardy and Ramanujan, (1.41)). Cauchy's coefficient
formula on Flajolet and Sedgewick's circle `|q| = 1 - π/√(6n)`, split at `|θ| = n^{-7/10}` as in
`Nat.isEquivalent_partitionNumber`; on the central arc their (67) in the variable `z = t' + iθ`
(`Nat.HardyRamanujan.LogVariable.integral_central`,
`Nat.HardyRamanujan.LogVariable.tendsto_integral_centralIntegrand`,
`Nat.HardyRamanujan.LogVariable.tendsto_centralPrefactor_div`), and off it their step (ii)
(`Nat.HardyRamanujan.norm_integral_tail_le`, `Nat.HardyRamanujan.tendsto_tailBound_div`). -/
theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) := by
  set M : ℕ → ℝ := fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) with hM
  set F : ℕ → ℝ → ℂ := fun n θ ↦
    genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)) with hF
  set J : ℕ → ℂ := fun n ↦ ∫ u in -centralRange n..centralRange n, centralIntegrand n u with hJ
  set A : ℕ → ℝ := fun n ↦ centralPrefactor n / (2 * √π * M n) with hA
  set B : ℕ → ℂ := fun n ↦
    (∫ θ in -π..-centralAngle n, F n θ) + ∫ θ in centralAngle n..π, F n θ with hB
  have hM0 {n : ℕ} (hn : 0 < n) : 0 < M n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hM]
    positivity
  have hsplit {n : ℕ} (hn : 7 ≤ n) :
      ((partitionNumber n / M n : ℝ) : ℂ) = (A n : ℂ) * J n / √π + B n / (2 * π * M n) := by
    have ht := circleExp_pos hn
    have hθπ : centralAngle n ≤ π :=
      (centralAngle_le_circleExp hn).trans ((circleExp_le_one hn).trans
        (by linarith [Real.pi_gt_three]))
    have hq (θ : ℝ) : cexp (-(circleExp n + θ * I)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Complex.norm_exp] using ht
    have hcont : Continuous (F n) := by
      simp only [hF]
      exact (continuousOn_genFun_ball.comp_continuous (by fun_prop) hq).mul (by fun_prop)
    have hint : ∫ θ in -π..π, F n θ = 2 * π * partitionNumber n :=
      integral_genFun_mul_exp ht n
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -centralAngle n)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := -centralAngle n)
      (b := centralAngle n) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)] at hint
    have hc : ∫ θ in -centralAngle n..centralAngle n, F n θ = (centralPrefactor n : ℂ) * J n :=
      integral_central hn
    rw [hc] at hint
    have hMn := hM0 (show 0 < n by omega)
    have hsπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hMc : (M n : ℂ) ≠ 0 := by exact_mod_cast hMn.ne'
    have hAn : (centralPrefactor n : ℂ) = (A n : ℂ) * (2 * √π * M n) := by
      simp only [hA]
      push_cast
      field_simp
    rw [hAn] at hint
    change _ = (A n : ℂ) * J n / √π + ((∫ θ in -π..-centralAngle n, F n θ) +
      ∫ θ in centralAngle n..π, F n θ) / (2 * π * M n)
    generalize (∫ θ in -π..-centralAngle n, F n θ) = L at hint ⊢
    generalize (∫ θ in centralAngle n..π, F n θ) = R at hint ⊢
    generalize J n = Jn at hint ⊢
    generalize (A n : ℂ) = An at hint ⊢
    push_cast at hint ⊢
    generalize (M n : ℂ) = Mc at hint hMc ⊢
    field_simp
    linear_combination (-(√π : ℂ)) * hint + 2 * An * Mc * Jn * hsq
  have h1 : Tendsto (fun n ↦ (A n : ℂ) * J n / √π) atTop (𝓝 1) := by
    have hsπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hA1 : Tendsto (fun n ↦ (A n : ℂ)) atTop (𝓝 1) := by
      have h := (continuous_ofReal.tendsto 1).comp tendsto_centralPrefactor_div
      rw [ofReal_one] at h
      exact h
    simpa [div_self hsπ] using (hA1.mul tendsto_integral_centralIntegrand).div_const (√π : ℂ)
  have h2 : Tendsto (fun n ↦ B n / (2 * π * M n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_tailBound_div
    filter_upwards [eventually_ge_atTop 7] with n hn
    obtain ⟨hr, hl⟩ := norm_integral_tail_le hn
    have hr' : ‖∫ θ in centralAngle n..π, F n θ‖ ≤ π * tailBound n := hr
    have hl' : ‖∫ θ in -π..-centralAngle n, F n θ‖ ≤ π * tailBound n := hl
    have hMn := hM0 (show 0 < n by omega)
    rw [norm_div, show (2 * π * M n : ℂ) = ((2 * π * M n : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
      hMn]
    calc ‖B n‖ * M n ≤ (π * tailBound n + π * tailBound n) * M n := by
          gcongr
          exact (norm_add_le _ _).trans (_root_.add_le_add hl' hr')
      _ = tailBound n * (2 * π * M n) := by ring
  have h3 : Tendsto (fun n ↦ ((partitionNumber n / M n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr' ((eventually_ge_atTop 7).mono fun n hn ↦ (hsplit hn).symm)
  refine isEquivalent_of_tendsto_one ?_
  have := (Complex.continuous_re.tendsto _).comp h3
  simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at this
  exact this

end Nat.HardyRamanujan.LogVariable
