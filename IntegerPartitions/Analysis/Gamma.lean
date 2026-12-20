module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The Gamma function on vertical lines and with a complex scale

* `Complex.norm_Gamma_one_add_mul_I_sq`: `|Γ(1 + iy)|² = πy/sinh(πy)` for `y ≠ 0`, from the
  reflection formula, and the bound `|Γ(1 + iy)|² ≤ 2(1 + π|y|) e^{-π|y|}` for every `y`
  (`Complex.norm_Gamma_one_add_mul_I_sq_le`): the exponential decay of `Γ` along vertical lines
  that the inversion of a Mellin transform and the shift of its line of integration need. Mathlib
  has the reflection formula `Complex.Gamma_mul_Gamma_one_sub` and `Complex.Gamma_conj`, and no
  bound on `Γ` along vertical lines.
* `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`:
  `∫₀^∞ t^{a-1} e^{-bt} dt = (1/b)^a Γ(a)` for complex `b` with `Re b > 0` (Mathlib's
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi` is the case of a real `b`), by the identity theorem
  in `b`: the Mellin transform of `e^{-bx}`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology Metric
open scoped Real ComplexConjugate

namespace Complex

/-- **`|Γ(1 + iy)|² = πy/sinh(πy)`** for `y ≠ 0`: by the reflection formula
`Γ(iy) Γ(1 - iy) = π/sin(πiy)` (`Complex.Gamma_mul_Gamma_one_sub`), `Γ(1 + iy) = iy Γ(iy)` and
`Γ(1 - iy) = conj Γ(1 + iy)` (`Complex.Gamma_conj`). -/
theorem norm_Gamma_one_add_mul_I_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Gamma (1 + y * I)‖ ^ 2 = π * y / Real.sinh (π * y) := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hy) I_ne_zero
  have hsinh : Real.sinh (π * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    exact mul_ne_zero Real.pi_ne_zero hy
  have hrefl := Gamma_mul_Gamma_one_sub ((y : ℂ) * I)
  have hconj : conj (Gamma (1 + y * I)) = Gamma (1 - y * I) := by
    rw [← Gamma_conj]
    simp [conj_ofReal, sub_eq_add_neg]
  have hsin : sin (π * (y * I)) = Real.sinh (π * y) * I := by
    rw [← mul_assoc, sin_mul_I]
    push_cast
    ring
  have h1 : Gamma (1 + y * I) = y * I * Gamma (y * I) := by
    rw [add_comm, Gamma_add_one _ hyI]
  apply ofReal_injective
  rw [ofReal_pow, ← mul_conj', hconj, h1, mul_assoc, hrefl, hsin]
  push_cast
  field_simp

/-- **The decay of `Γ` on the line `Re s = 1`**: `|Γ(1 + iy)|² ≤ 2(1 + π|y|) e^{-π|y|}`. -/
theorem norm_Gamma_one_add_mul_I_sq_le (y : ℝ) :
    ‖Gamma (1 + y * I)‖ ^ 2 ≤ 2 * (1 + π * |y|) * Real.exp (-(π * |y|)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [norm_Gamma_one_add_mul_I_sq hy]
  set x := π * |y| with hx
  have hx0 : 0 < x := by positivity
  have he : π * y / Real.sinh (π * y) = x / Real.sinh x := by
    rcases lt_or_gt_of_ne hy with h | h
    · rw [hx, abs_of_neg h, mul_neg, Real.sinh_neg, div_neg, neg_div, neg_neg]
    · rw [hx, abs_of_pos h]
  rw [he]
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx0
  rw [div_le_iff₀ hs, Real.sinh_eq]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  nlinarith [mul_pos h4 h4, Real.exp_pos x]

/-- `|Γ(1 + iy)| ≤ 3(1 + |y|) e^{-π|y|/2}`, from `Complex.norm_Gamma_one_add_mul_I_sq_le`. -/
theorem norm_Gamma_one_add_mul_I_le (y : ℝ) :
    ‖Gamma (1 + y * I)‖ ≤ 3 * (1 + |y|) * Real.exp (-(π * |y|) / 2) := by
  have h := norm_Gamma_one_add_mul_I_sq_le y
  have hy := abs_nonneg y
  have he : Real.exp (-(π * |y|)) = Real.exp (-(π * |y|) / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 |>.trans' (le_abs_self _)
  rw [abs_norm]
  refine h.trans ?_
  rw [he, mul_pow]
  have hπ := Real.pi_le_four
  gcongr
  nlinarith [Real.pi_pos]

/-- `|Γ(2 + iy)| ≤ 3(1 + |y|)² e^{-π|y|/2}`, from `Γ(2 + iy) = (1 + iy) Γ(1 + iy)`
(`Complex.Gamma_add_one`). -/
theorem norm_Gamma_two_add_mul_I_le (y : ℝ) :
    ‖Gamma (2 + y * I)‖ ≤ 3 * (1 + |y|) ^ 2 * Real.exp (-(π * |y|) / 2) := by
  have h1 : (2 : ℂ) + y * I = (1 + y * I) + 1 := by ring
  have h0 : (1 : ℂ) + y * I ≠ 0 := by simp [Complex.ext_iff]
  rw [h1, Gamma_add_one _ h0, norm_mul]
  have hn : ‖(1 : ℂ) + y * I‖ ≤ 1 + |y| := by
    refine (norm_add_le _ _).trans ?_
    simp
  calc ‖(1 : ℂ) + y * I‖ * ‖Gamma (1 + y * I)‖
      ≤ (1 + |y|) * (3 * (1 + |y|) * Real.exp (-(π * |y|) / 2)) := by
        gcongr
        exact norm_Gamma_one_add_mul_I_le y
    _ = _ := by ring

/-- The Mellin transform of `e^{-bx}` for complex `b`: `∫₀^∞ t^{a-1} e^{-bt} dt = (1/b)^a Γ(a)`
for `Re a > 0` and `Re b > 0`. It extends `Complex.integral_cpow_mul_exp_neg_mul_Ioi`, the case of
a real `b`: both sides are holomorphic in `b` on the right half-plane and agree for real `b`. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-(b * t)) = (1 / b) ^ a * Gamma a := by
  set U : Set ℂ := {b | 0 < b.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  set F : ℂ → ℂ := fun b ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-(b * t)) with hF
  set G : ℂ → ℂ := fun b ↦ (1 / b) ^ a * Gamma a with hG
  -- the integrand and its derivative in `b`
  have hnorm {b : ℂ} {t : ℝ} (ht : 0 < t) :
      ‖(t : ℂ) ^ (a - 1) * cexp (-(b * t))‖ = t ^ (a.re - 1) * Real.exp (-(b.re * t)) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
    simp
  have hF_diff : DifferentiableOn ℂ F U := by
    intro b₀ hb₀
    have hb₀' : 0 < b₀.re := hb₀
    set ε := b₀.re / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hre {b : ℂ} (h : b ∈ ball b₀ ε) : ε < b.re := by
      have h1 : |b.re - b₀.re| ≤ ‖b - b₀‖ := by
        rw [← sub_re]; exact abs_re_le_norm _
      rw [mem_ball, dist_eq_norm] at h
      have := (abs_lt.1 (h1.trans_lt h)).1
      linarith
    have hmeas (b : ℂ) : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(b * t))) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt
    have hmeas' (b : ℂ) : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * (-(t : ℂ) * cexp (-(b * t))))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt
    have hint0 : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(b₀ * t)))
        (volume.restrict (Ioi 0)) := by
      have hs : (-1 : ℝ) < a.re - 1 := by linarith
      refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_rpow hs
        (zero_lt_one' ℝ) hb₀') (hmeas b₀) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
      rw [hnorm ht, Real.rpow_one, neg_mul]
    have hbound : Integrable (fun t : ℝ ↦ t ^ a.re * Real.exp (-ε * t ^ (1 : ℝ)))
        (volume.restrict (Ioi 0)) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (zero_lt_one' ℝ) hε0
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun (b : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * cexp (-(b * t)))
      (F' := fun (b : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * (-(t : ℂ) * cexp (-(b * t))))
      (x₀ := b₀) (ball_mem_nhds b₀ hε0) (Eventually.of_forall hmeas) hint0 (hmeas' b₀) ?_ hbound ?_
    · exact h.2.differentiableAt.differentiableWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) b hb ↦ ?_)
      rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht, norm_exp,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_one]
      have e1 : t ^ (a - 1).re * t = t ^ a.re := by
        rw [sub_re, one_re, Real.rpow_sub ht, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos ht a.re).ne']
      rw [← mul_assoc, e1]
      gcongr
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
      have := hre hb
      nlinarith
    · refine ae_of_all _ fun t b _ ↦ ?_
      have h1 : HasDerivAt (fun b : ℂ ↦ -(b * t)) (-(t : ℂ)) b := by
        simpa using ((hasDerivAt_id b).mul_const (t : ℂ)).fun_neg
      simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.cexp).const_mul ((t : ℂ) ^ (a - 1))
  have hG_diff : DifferentiableOn ℂ G U := by
    intro b hb
    have hb' : 0 < b.re := hb
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb'
    have hs : 1 / b ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      rw [one_div, inv_re]
      exact div_pos hb' (normSq_pos.2 hb0)
    exact (((differentiableAt_const _).div differentiableAt_id hb0).cpow_const hs).mul_const _
      |>.differentiableWithinAt
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 0
  have h1U : (1 : ℂ) ∈ U := by simp [hU]
  have heq : EqOn F G U := by
    refine (hF_diff.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
      (hG_diff.analyticOnNhd hUo) hconv.isPreconnected h1U ?_
    have hreal : ∀ᶠ x : ℝ in 𝓝[≠] 1, F x = G x := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
      have := integral_cpow_mul_exp_neg_mul_Ioi ha hx
      simp only [hF, hG]
      rw [← this]
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact htend.frequently hreal.frequently
  exact heq hb

end Complex

/-- `(1 + |y|)ⁿ e^{-c|y|}` is integrable on `ℝ` for `c > 0`: it is at most a constant times
`(1 + y²)⁻¹`, which is integrable by Mathlib's `integrable_inv_one_add_sq`, since
`(1 + x)^{n+2} ≤ (n+2)! e^c c^{-(n+2)} e^{cx}` for `x ≥ 0`. -/
theorem integrable_one_add_abs_pow_mul_exp_neg_mul_abs (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable fun y : ℝ ↦ (1 + |y|) ^ n * Real.exp (-(c * |y|)) := by
  set C := ((n + 2).factorial : ℝ) * Real.exp c / c ^ (n + 2)
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun y ↦ ?_)
  have hy := abs_nonneg y
  have h1 : 0 < 1 + y ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ h1]
  have h2 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y]
  have h3 := Real.pow_div_factorial_le_exp (x := c * (1 + |y|)) (by positivity) (n + 2)
  have h4 : Real.exp (c * (1 + |y|)) = Real.exp c * Real.exp (c * |y|) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : Real.exp (-(c * |y|)) * Real.exp (c * |y|) = 1 := by
    rw [← Real.exp_add]; simp
  rw [h4, div_le_iff₀ (by positivity), mul_pow] at h3
  calc (1 + |y|) ^ n * Real.exp (-(c * |y|)) * (1 + y ^ 2)
      ≤ (1 + |y|) ^ n * Real.exp (-(c * |y|)) * (1 + |y|) ^ 2 := by gcongr
    _ = (1 + |y|) ^ (n + 2) * Real.exp (-(c * |y|)) := by ring
    _ ≤ C := by
      rw [show C = ((n + 2).factorial : ℝ) * Real.exp c / c ^ (n + 2) from rfl,
        le_div_iff₀ (by positivity)]
      have h6 : 0 < Real.exp (-(c * |y|)) := Real.exp_pos _
      calc (1 + |y|) ^ (n + 2) * Real.exp (-(c * |y|)) * c ^ (n + 2)
          = c ^ (n + 2) * (1 + |y|) ^ (n + 2) * Real.exp (-(c * |y|)) := by ring
        _ ≤ Real.exp c * Real.exp (c * |y|) * ((n + 2).factorial : ℝ) *
            Real.exp (-(c * |y|)) := by gcongr
        _ = ((n + 2).factorial : ℝ) * Real.exp c := by
          rw [mul_assoc (Real.exp c * _), mul_comm _ (Real.exp (-(c * |y|))), ← mul_assoc,
            mul_assoc (Real.exp c), mul_comm (Real.exp (c * |y|)), h5]
          ring
