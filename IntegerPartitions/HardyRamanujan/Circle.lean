module

public import IntegerPartitions.HardyRamanujan.GenFun
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The partition numbers as an integral over a circle, and the bound off the real axis

* `Nat.HardyRamanujan.integral_genFun_mul_exp`: Cauchy's coefficient formula on the circle
  `|q| = e^{-t}`, `∫_{-π}^{π} P(e^{-(t+iθ)}) e^{n(t+iθ)} dθ = 2π p(n)`, where
  `P(q) = ∑ p(m) q^m`.
* `Nat.HardyRamanujan.norm_genFun_le_exp`: for `|w| = r < 1`,
  `|P(w)| ≤ P(r) exp(Re(w/(1-w)) - r/(1-r))`. By the exp-log form
  `log P(w) = ∑_k ∑_j w^{kj}/j` (Flajolet and Sedgewick, (62)) every term has real part at most
  its value at `r`, and the terms with `j = 1` sum to `w/(1-w)`: the factor `exp(w/(1-w))` is the
  generating function of fragmented permutations of Flajolet and Sedgewick's Example VIII.7.
* `Nat.HardyRamanujan.norm_genFun_exp_le`: on the circle `w = e^{-(t+iθ)}`,
  `|P(w)| ≤ P(r) exp(-r(1+r)(1-cos θ)/((1-r)((1-r)² + 2r(1-cos θ))))`, `r = e^{-t}`: the modulus
  of `exp(w/(1-w))` decreases as `|θ|` increases (Flajolet and Sedgewick, p. 563). This is the
  bound (4.8) of Brassesco and Meyroneinc.
* `Nat.HardyRamanujan.le_concentration`: for `0 < θ₀ ≤ min(t, |θ|)`, `|θ| ≤ π`, the exponent
  above is at least `e^{-t} θ₀²/(π² t³)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6 and Example VIII.7.
* S. Brassesco, A. Meyroneinc, *An expansion for the number of partitions of an integer*,
  Ramanujan J. 51 (2020), 563-592, (4.8).
-/

@[expose] public section

open Complex Filter Topology Finset MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan

theorem norm_exp_neg_add_mul_I (t θ : ℝ) : ‖cexp (-(t + θ * I))‖ = Real.exp (-t) := by
  rw [norm_exp]
  simp

/-- `∫_{-π}^{π} e^{ikθ} dθ` is `2π` for `k = 0` and `0` otherwise. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in -π..π, cexp (k * θ * I) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · simp [hk]
    ring
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have h := intervalIntegral.integral_comp_mul_left (a := -π) (b := π)
      (fun x : ℝ ↦ cexp (x * I)) hk'
    simp only [ofReal_mul, ofReal_intCast] at h
    rw [h, mul_neg, integral_exp_mul_I_eq_sin, Real.sin_int_mul_pi]
    simp

/-- **Cauchy's coefficient formula** on the circle `|q| = e^{-t}`:
`∫_{-π}^{π} P(e^{-(t+iθ)}) e^{n(t+iθ)} dθ = 2π p(n)`. -/
theorem integral_genFun_mul_exp {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ θ in -π..π, genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I)) =
      2 * π * partitionNumber n := by
  have hq (θ : ℝ) : ‖cexp (-(t + θ * I))‖ < 1 := by
    rw [norm_exp_neg_add_mul_I, Real.exp_lt_one_iff]
    linarith
  set F : ℕ → ℝ → ℂ := fun m θ ↦
    (partitionNumber m : ℂ) * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)) with hF
  have hF' (m : ℕ) (θ : ℝ) : F m θ = (partitionNumber m : ℂ) * cexp (((n : ℤ) - m : ℤ) * t) *
      cexp (((n : ℤ) - m : ℤ) * θ * I) := by
    simp only [hF, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint (m : ℕ) :
      ∫ θ in -π..π, F m θ = if m = n then (2 * π * partitionNumber n : ℂ) else 0 := by
    simp_rw [hF']
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    split_ifs with h1 h2 h2
    · subst h2; simp; ring
    · omega
    · omega
    · simp
  have hsum : HasSum (fun m ↦ ∫ θ in -π..π, F m θ) (2 * π * partitionNumber n) := by
    simp_rw [hint]
    exact hasSum_ite_eq n (2 * π * partitionNumber n : ℂ)
  have hbound (m : ℕ) (θ : ℝ) :
      ‖F m θ‖ = partitionNumber m * Real.exp (-t) ^ m * Real.exp (n * t) := by
    simp only [hF, norm_mul, norm_pow, Complex.norm_natCast, norm_exp]
    simp
  have hsummable : Summable fun m ↦ (partitionNumber m : ℝ) * Real.exp (-t) ^ m *
      Real.exp (n * t) :=
    (summable_partitionNumber_mul_pow_real (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_right _
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ ↦ genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I)))
    (fun m θ ↦ (partitionNumber m : ℝ) * Real.exp (-t) ^ m * Real.exp (n * t))
    (fun m ↦ (by simp only [hF]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun θ _ ↦ (hbound m θ).le)
    (ae_of_all _ fun θ _ ↦ hsummable) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hasSum_genFun (hq θ)).mul_right _)
  exact h.unique hsum

/-- `|(1 - u)⁻¹| ≤ (1 - |u|)⁻¹ exp(Re u - |u|)` for `|u| < 1`: in
`-log |1 - u| = ∑_j Re(u^j)/j`, every term with `j ≥ 2` is at most `|u|^j/j`. -/
theorem norm_inv_one_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖(1 - u)⁻¹‖ ≤ (1 - ‖u‖)⁻¹ * Real.exp (u.re - ‖u‖) := by
  have h1 := hasSum_re (hasSum_taylorSeries_neg_log' hu)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖u‖) (by rwa [abs_norm])
  have h3 := h1.sub h2
  have h4 : HasSum (fun n : ℕ ↦ if n = 0 then u.re - ‖u‖ else 0) (u.re - ‖u‖) :=
    hasSum_ite_eq 0 _
  have hle := hasSum_le (fun n ↦ ?_) h3 h4
  · have hu1 : 0 < 1 - ‖u‖ := by linarith
    have hne : 0 < ‖1 - u‖ := by
      have := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at this
      linarith
    rw [neg_re, log_re] at hle
    calc ‖(1 - u)⁻¹‖ = Real.exp (-Real.log ‖1 - u‖) := by
          rw [norm_inv, Real.exp_neg, Real.exp_log hne]
      _ ≤ Real.exp (-Real.log (1 - ‖u‖) + (u.re - ‖u‖)) := by gcongr; linarith
      _ = (1 - ‖u‖)⁻¹ * Real.exp (u.re - ‖u‖) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log hu1]
  · have hn : ((u ^ (n + 1) / (n + 1)).re) = (u ^ (n + 1)).re / (n + 1) := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, div_ofReal_re]
    rw [hn]
    split_ifs with h
    · subst h; simp
    · have := re_le_norm (u ^ (n + 1))
      rw [norm_pow] at this
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [sub_nonpos]
      gcongr

/-- **The bound off the real axis**: for `|w| < 1`,
`|P(w)| ≤ P(|w|) exp(Re(w/(1-w)) - |w|/(1-|w|))`. -/
theorem norm_genFun_le_exp {w : ℂ} (hw : ‖w‖ < 1) :
    ‖genFun w‖ ≤ genFun ‖w‖ * Real.exp ((w / (1 - w)).re - ‖w‖ / (1 - ‖w‖)) := by
  have hw' : ‖(‖w‖ : ℝ)‖ < 1 := by rwa [norm_norm]
  have hP := (hasProd_genFun hw).tendsto_prod_nat.norm
  have hPr := (hasProd_genFun hw').tendsto_prod_nat
  have hgw : HasSum (fun k : ℕ ↦ w ^ (k + 1)) (w / (1 - w)) := by
    rw [div_eq_mul_inv]
    convert (hasSum_geometric_of_norm_lt_one hw).mul_left w using 1
    ext k
    ring
  have hgr : HasSum (fun k : ℕ ↦ ‖w‖ ^ (k + 1)) (‖w‖ / (1 - ‖w‖)) := by
    rw [div_eq_mul_inv]
    convert (hasSum_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖ using 1
    ext k
    ring
  have hS := ((hasSum_re hgw).sub hgr).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' hP (hPr.mul ((Real.continuous_exp.tendsto _).comp hS))
    fun K ↦ ?_
  simp only [Function.comp_apply, Real.exp_sum, ← prod_mul_distrib, norm_prod]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  have hk : ‖w ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by omega)
  simpa [norm_pow] using norm_inv_one_sub_le hk

/-- `Re(w/(1-w)) = (Re w - |w|²)/(1 - 2 Re w + |w|²)`. -/
theorem re_div_one_sub (w : ℂ) :
    (w / (1 - w)).re = (w.re - normSq w) / (1 - 2 * w.re + normSq w) := by
  have h : normSq (1 - w) = 1 - 2 * w.re + normSq w := by
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im]
    ring
  rw [div_re, h]
  simp only [sub_re, one_re, sub_im, one_im, normSq_apply]
  ring

/-- **The bound off the real axis on the circle** `|q| = r = e^{-t}`:
`|P(e^{-(t+iθ)})| ≤ P(r) exp(-r(1+r)(1-cos θ)/((1-r)((1-r)² + 2r(1-cos θ))))`. -/
theorem norm_genFun_exp_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖genFun (cexp (-(t + θ * I)))‖ ≤ genFun (Real.exp (-t)) *
      Real.exp (-(Real.exp (-t) * (1 + Real.exp (-t)) * (1 - Real.cos θ) /
        ((1 - Real.exp (-t)) * ((1 - Real.exp (-t)) ^ 2 +
          2 * Real.exp (-t) * (1 - Real.cos θ))))) := by
  set r := Real.exp (-t) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  have hw : ‖cexp (-(t + θ * I))‖ = r := norm_exp_neg_add_mul_I t θ
  have hre : (cexp (-(t + θ * I))).re = r * Real.cos θ := by
    rw [exp_re]
    simp [hr]
  have hns : normSq (cexp (-(t + θ * I))) = r ^ 2 := by
    rw [normSq_eq_norm_sq, hw]
  refine (norm_genFun_le_exp (hw ▸ hr1)).trans_eq ?_
  rw [hw, re_div_one_sub, hre, hns]
  congr 2
  have h1r : 0 < 1 - r := by linarith
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden : 0 < (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    have : 0 ≤ 2 * r * (1 - Real.cos θ) := by
      have : 0 ≤ 1 - Real.cos θ := by linarith
      positivity
    positivity
  have hden' : 1 - 2 * (r * Real.cos θ) + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    ring
  rw [hden']
  field_simp
  ring

/-- `1 - cos θ₀ ≥ 2θ₀²/π²` for `0 ≤ θ₀ ≤ π`, from `1 - cos θ₀ = 2 sin²(θ₀/2)` and Jordan's
inequality. -/
theorem two_mul_sq_div_le_one_sub_cos {θ₀ : ℝ} (h0 : 0 ≤ θ₀) (hπ : θ₀ ≤ π) :
    2 * θ₀ ^ 2 / π ^ 2 ≤ 1 - Real.cos θ₀ := by
  have hcos : Real.cos θ₀ = 1 - 2 * Real.sin (θ₀ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ₀ / 2)
    rw [show 2 * (θ₀ / 2) = θ₀ by ring] at this
    rw [this]
    nlinarith [Real.sin_sq_add_cos_sq (θ₀ / 2)]
  have hsin := Real.mul_le_sin (x := θ₀ / 2) (by positivity) (by linarith)
  have hpos : 0 ≤ 2 / π * (θ₀ / 2) := by positivity
  rw [hcos]
  have : (θ₀ / π) ^ 2 ≤ Real.sin (θ₀ / 2) ^ 2 := by
    rw [show θ₀ / π = 2 / π * (θ₀ / 2) by field_simp]
    gcongr
  have hπ0 : 0 < π := Real.pi_pos
  calc 2 * θ₀ ^ 2 / π ^ 2 = 2 * (θ₀ / π) ^ 2 := by ring
    _ ≤ 2 * Real.sin (θ₀ / 2) ^ 2 := by gcongr
    _ = 1 - (1 - 2 * Real.sin (θ₀ / 2) ^ 2) := by ring

/-- **Concentration**: off the central arc `|θ| < θ₀`, with `θ₀ ≤ t`, the exponent of
`norm_genFun_exp_le` is at least `e^{-t} θ₀²/(π² t³)`. -/
theorem le_concentration {t θ₀ θ : ℝ} (ht : 0 < t) (hθ₀ : 0 < θ₀) (hθ₀t : θ₀ ≤ t)
    (hθ : θ₀ ≤ |θ|) (hθπ : |θ| ≤ π) :
    Real.exp (-t) * θ₀ ^ 2 / (π ^ 2 * t ^ 3) ≤
      Real.exp (-t) * (1 + Real.exp (-t)) * (1 - Real.cos θ) /
        ((1 - Real.exp (-t)) * ((1 - Real.exp (-t)) ^ 2 + 2 * Real.exp (-t) * (1 - Real.cos θ)))
      := by
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have h1rt : 1 - r ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hπ0 : 0 < π := Real.pi_pos
  set x := 1 - Real.cos θ with hx
  set x₀ := 1 - Real.cos θ₀ with hx₀
  have hxx₀ : x₀ ≤ x := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hθ₀.le hθπ hθ
    rw [Real.cos_abs] at this
    linarith
  have hx₀low : 2 * θ₀ ^ 2 / π ^ 2 ≤ x₀ :=
    two_mul_sq_div_le_one_sub_cos hθ₀.le (hθ.trans hθπ)
  have hx₀up : x₀ ≤ θ₀ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ₀)]
  have hx₀0 : 0 < x₀ := lt_of_lt_of_le (by positivity) hx₀low
  calc r * θ₀ ^ 2 / (π ^ 2 * t ^ 3)
      = r * (1 / t) * ((2 * θ₀ ^ 2 / π ^ 2) / (2 * t ^ 2)) := by field_simp
    _ ≤ r * (1 / (1 - r)) * (x₀ / (t ^ 2 + θ₀ ^ 2)) := by
        gcongr
        nlinarith
    _ ≤ r * (1 / (1 - r)) * (x₀ / ((1 - r) ^ 2 + 2 * r * x₀)) := by
        gcongr
        nlinarith
    _ ≤ r * (1 / (1 - r)) * (x / ((1 - r) ^ 2 + 2 * r * x)) := by
        gcongr ?_ * ?_
        rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
    _ ≤ r * (1 + r) * x / ((1 - r) * ((1 - r) ^ 2 + 2 * r * x)) := by
        have hD : 0 < (1 - r) ^ 2 + 2 * r * x := by nlinarith
        have hx0 : 0 ≤ x := by linarith
        rw [show r * (1 / (1 - r)) * (x / ((1 - r) ^ 2 + 2 * r * x)) =
          r * 1 * x / ((1 - r) * ((1 - r) ^ 2 + 2 * r * x)) by field_simp]
        gcongr
        linarith

end Nat.HardyRamanujan
