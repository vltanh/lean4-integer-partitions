module

public import IntegerPartitions.Dilogarithm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.MonotoneContinuity

/-! # The equation of Szekeres's `v(u)`

Canfield's equation (1.3) for `v = v(u) > 0` is `u² ∫₀^v t/(e^t - 1) dt = v²`. This file studies
any function `V` solving it for every `u > 0` (`Nat.Szekeres.IsSolution`), so that the results
apply to `Nat.szekeresV`.

## Main statements

* `Nat.Szekeres.IsSolution.sq_le_exp_sub_one`, `Nat.Szekeres.IsSolution.le_sq`: Canfield's
  Comment 19, `u² ≤ e^v - 1`, and `v ≤ u²`.
* `Nat.Szekeres.IsSolution.le_mul`, `Nat.Szekeres.IsSolution.mul_le`: `v ≤ (π/√6) u`, and
  `v ≥ u log 2` for `u ≥ 1`.
* `Nat.Szekeres.IsSolution.strictMonoOn`, `Nat.Szekeres.IsSolution.continuousAt`: `v` increases
  and is continuous (Canfield's Remark after the Theorem: the right side of (1.3) increases).
* `Nat.Szekeres.IsSolution.hasDerivAt`: `v' = (v/u)(e^v - 1)/(e^v - 1 - u²/2)` (Comment 4).
* `Nat.Szekeres.tendsto_primitive`: `∫₀^∞ t/(e^t - 1) dt = π²/6`, by Canfield's expansion of
  `(e^t - 1)⁻¹` as `∑_{m ≥ 1} e^{-mt}` (Comment 17).
* `Nat.Szekeres.IsSolution.tendsto_div`: `v/u → π/√6` as `u → ∞` (Comment 17, (3.7)).

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6.
-/

@[expose] public section

open Filter Real Set Topology MeasureTheory
open scoped Interval

namespace Nat.Szekeres

/-- The integral `∫₀^v t/(e^t - 1) dt` of Canfield's equation (1.3). -/
noncomputable def primitive (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1)

/-- `V` solves Canfield's equation (1.3): `V u > 0` and `u² ∫₀^{V u} t/(e^t - 1) dt = (V u)²` for
every `u > 0`. -/
def IsSolution (V : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → 0 < V u ∧ u ^ 2 * primitive (V u) = V u ^ 2

/-- `0 < t/(e^t - 1) ≤ 1` for `t > 0`, since `e^t - 1 ≥ t`. -/
lemma div_exp_sub_one_pos_le {t : ℝ} (ht : 0 < t) :
    0 < t / (Real.exp t - 1) ∧ t / (Real.exp t - 1) ≤ 1 := by
  have h : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  exact ⟨_root_.div_pos ht (ht.trans_le h), (div_le_one (ht.trans_le h)).2 h⟩

/-- `t/(e^t - 1)` decreases on `(0, ∞)` (Canfield, Comment 19): by the convexity of `exp`, the slope
`(e^t - 1)/t` of its secant through `0` increases. -/
lemma div_exp_sub_one_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    t / (Real.exp t - 1) ≤ s / (Real.exp s - 1) := by
  have h := convexOn_exp.secant_mono (a := 0) (x := s) (y := t) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hs.ne' (hs.trans_le hst).ne' hst
  simp only [Real.exp_zero, sub_zero] at h
  rw [← inv_div (Real.exp t - 1), ← inv_div (Real.exp s - 1)]
  exact inv_anti₀ (_root_.div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hs)) hs) h

/-- Canfield's Comment 19: `v²/(e^v - 1) ≤ ∫₀^v t/(e^t - 1) dt`, since the integrand decreases. -/
lemma sq_div_le_primitive {v : ℝ} (hv : 0 < v) : v * v / (Real.exp v - 1) ≤ primitive v := by
  unfold primitive
  simpa using intervalIntegral.integral_mono_on_of_le_Ioo hv.le intervalIntegrable_const
    (dilog_intervalIntegrable_div_exp_sub_one 0 v)
    (fun t ht ↦ div_exp_sub_one_anti ht.1 ht.2.le)

/-- `∫₀^v t/(e^t - 1) dt ≤ v`, since the integrand is at most `1`. -/
lemma primitive_le {v : ℝ} (hv : 0 < v) : primitive v ≤ v := by
  unfold primitive
  simpa using intervalIntegral.integral_mono_on_of_le_Ioo hv.le
    (dilog_intervalIntegrable_div_exp_sub_one 0 v) intervalIntegrable_const
    (fun t ht ↦ (div_exp_sub_one_pos_le ht.1).2)

lemma primitive_pos {v : ℝ} (hv : 0 < v) : 0 < primitive v :=
  (_root_.div_pos (_root_.mul_pos hv hv) (sub_pos.2 (Real.one_lt_exp_iff.2 hv))).trans_le
    (sq_div_le_primitive hv)

/-- The integral increases with its upper limit on `[0, ∞)`: the integrand is nonnegative. -/
lemma primitive_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : primitive a ≤ primitive b := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (dilog_intervalIntegrable_div_exp_sub_one 0 a) (dilog_intervalIntegrable_div_exp_sub_one a b)
  have hnn : 0 ≤ ∫ t in a..b, t / (Real.exp t - 1) := by
    refine intervalIntegral.integral_nonneg hab fun t ht ↦ ?_
    rcases (ha.trans ht.1).eq_or_lt with h | h
    · simp [← h]
    · exact (div_exp_sub_one_pos_le h).1.le
  simp only [primitive]
  linarith

/-- The mean `(1/v) ∫₀^v t/(e^t - 1) dt` of the decreasing integrand does not increase:
`a ∫₀^b ≤ b ∫₀^a` for `0 < a ≤ b`. -/
lemma mul_primitive_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * primitive b ≤ b * primitive a := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (dilog_intervalIntegrable_div_exp_sub_one 0 a) (dilog_intervalIntegrable_div_exp_sub_one a b)
  have hab' : ∫ t in a..b, t / (Real.exp t - 1) ≤ (b - a) * a / (Real.exp a - 1) := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo hab
      (dilog_intervalIntegrable_div_exp_sub_one a b) intervalIntegrable_const
      (fun t ht ↦ div_exp_sub_one_anti ha ht.1.le)
  have hlow := sq_div_le_primitive ha
  rw [mul_div_assoc] at hab' hlow
  simp only [primitive] at hlow ⊢
  rw [← hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hab' ha.le,
    mul_le_mul_of_nonneg_left hlow (sub_nonneg.2 hab)]

/-- The right side `v²/∫₀^v t/(e^t - 1) dt` of Canfield's (1.3) increases on `(0, ∞)` (his Remark
after the Theorem). -/
lemma strictMonoOn_sq_div_primitive :
    StrictMonoOn (fun v ↦ v ^ 2 / primitive v) (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have hIa := primitive_pos ha
  have hIb := primitive_pos hb
  simp only
  rw [div_lt_div_iff₀ hIa hIb]
  nlinarith [mul_le_mul_of_nonneg_left (mul_primitive_le ha hab.le) ha.le,
    mul_lt_mul_of_pos_right hab (_root_.mul_pos hb hIa)]

/-- `∫₀^v t/(e^t - 1) dt ≤ π²/6`: it is `Li₂(1 - e^{-v}) = ∑_{k ≥ 1} (1 - e^{-v})^k/k²`, termwise
at most `∑_{k ≥ 1} 1/k² = Li₂(1) = π²/6`. -/
lemma primitive_le_pi_sq {v : ℝ} (hv : 0 ≤ v) : primitive v ≤ π ^ 2 / 6 := by
  have hz0 : 0 ≤ 1 - Real.exp (-v) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hv); linarith
  have hz1 : 1 - Real.exp (-v) ≤ 1 := by linarith [Real.exp_pos (-v)]
  rw [primitive, ← dilog_one_sub_exp_neg, ← dilog_one]
  refine hasSum_le (fun k ↦ ?_) (hasSum_dilog (abs_le.2 ⟨by linarith, hz1⟩))
    (hasSum_dilog (by simp))
  gcongr

/-- `Li₂(z) = ∑ z^k/k²` for `0 ≤ z ≤ 1`, written as a power series with zero constant term. -/
lemma dilog_eq_tsum {z : ℝ} (hz : |z| ≤ 1) :
    dilog z = ∑' k : ℕ, 1 / (k : ℝ) ^ 2 * z ^ k := by
  have h := hasSum_dilog hz
  have h' : HasSum (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 * z ^ k) (dilog z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [div_eq_inv_mul, mul_comm] using h
  exact h'.tsum_eq.symm

/-- `∫₀^v t e^{-ct} dt = 1/c² - (v/c + 1/c²) e^{-cv}` for `c > 0`. -/
lemma integral_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (v : ℝ) :
    ∫ t in (0 : ℝ)..v, t * Real.exp (-(c * t)) =
      1 / c ^ 2 - (v / c + 1 / c ^ 2) * Real.exp (-(c * v)) := by
  have hderiv : ∀ t ∈ uIcc 0 v, HasDerivAt (fun t ↦ -(t / c + 1 / c ^ 2) * Real.exp (-(c * t)))
      (t * Real.exp (-(c * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t ↦ -(t / c + 1 / c ^ 2)) (-(1 / c)) t :=
      (((hasDerivAt_id t).div_const c).add_const (1 / c ^ 2)).neg
    have h2 : HasDerivAt (fun t ↦ Real.exp (-(c * t))) (Real.exp (-(c * t)) * (-c)) t := by
      simpa using (((hasDerivAt_id t).const_mul c).neg).exp
    convert h1.mul h2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

/-- For `t > 0`, `t/(e^t - 1) = ∑_{m ≥ 1} t e^{-mt}`. -/
lemma hasSum_mul_exp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ t * Real.exp (-((m + 1) * t))) (t / (Real.exp t - 1)) := by
  have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := (hasSum_geometric_of_lt_one he0 he1).mul_left (t * Real.exp (-t))
  have hpow (m : ℕ) : Real.exp (-((m + 1) * t)) = Real.exp (-t) * Real.exp (-t) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  have hval : t * Real.exp (-t) * (1 - Real.exp (-t))⁻¹ = t / (Real.exp t - 1) := by
    have hE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have : Real.exp t - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 ht)).ne'
    field_simp
    nlinarith [hE]
  rw [← hval]
  convert h using 1
  ext m
  rw [hpow]; ring

/-- **Canfield's `∫₀^∞ t/(e^t - 1) dt = π²/6`** (Comment 17), as `∫₀^v t/(e^t - 1) dt → π²/6` for
`v → ∞`, by his argument: `(e^t - 1)⁻¹ = ∑_{m ≥ 1} e^{-mt}` for `t > 0`, so that, the terms being
nonnegative, `∫₀^v t/(e^t - 1) dt = ∑_{m ≥ 1} ∫₀^v t e^{-mt} dt`; each term increases to
`∫₀^∞ t e^{-mt} dt = 1/m²` as `v → ∞`, and `∑_{m ≥ 1} 1/m² = π²/6` (`hasSum_zeta_two`). -/
lemma tendsto_primitive : Tendsto primitive atTop (𝓝 (π ^ 2 / 6)) := by
  set f : ℝ → ℕ → ℝ := fun v m ↦ ∫ t in (0 : ℝ)..v, t * Real.exp (-((m + 1) * t)) with hf
  have hc (m : ℕ) : (0 : ℝ) < m + 1 := by positivity
  -- termwise integration on `[0, v]`
  have hsum : ∀ v, 0 ≤ v → HasSum (f v) (primitive v) := by
    intro v hv
    have hmem : ∀ t ∈ Ι (0 : ℝ) v, 0 < t := fun t ht ↦ by
      rw [uIoc_of_le hv] at ht; exact ht.1
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m t ↦ t * Real.exp (-((m + 1) * t)))
      (fun m ↦ (by fun_prop : Continuous fun t : ℝ ↦
        t * Real.exp (-((m + 1) * t))).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hmem t ht).le (Real.exp_pos _).le)])
      (ae_of_all _ fun t ht ↦ (hasSum_mul_exp_neg (hmem t ht)).summable) ?_
      (ae_of_all _ fun t ht ↦ hasSum_mul_exp_neg (hmem t ht))
    exact (dilog_intervalIntegrable_div_exp_sub_one 0 v).congr fun t ht ↦
      ((hasSum_mul_exp_neg (hmem t ht)).tsum_eq).symm
  -- each term increases to `1/(m+1)²`
  have hterm (v : ℝ) (m : ℕ) : f v m = 1 / ((m : ℝ) + 1) ^ 2 -
      (v / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) ^ 2) * Real.exp (-(((m : ℝ) + 1) * v)) :=
    integral_mul_exp_neg_mul (hc m) v
  have hlim (m : ℕ) : Tendsto (fun v ↦ f v m) atTop (𝓝 (1 / ((m : ℝ) + 1) ^ 2)) := by
    simp_rw [hterm]
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((m : ℝ) + 1) (hc m)
    have h2 : Tendsto (fun v : ℝ ↦ Real.exp (-(((m : ℝ) + 1) * v))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hc m))
    have h3 : Tendsto (fun v : ℝ ↦ (v / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) ^ 2) *
        Real.exp (-(((m : ℝ) + 1) * v))) atTop (𝓝 0) := by
      have := (h1.div_const ((m : ℝ) + 1)).add (h2.const_mul (1 / ((m : ℝ) + 1) ^ 2))
      simp only [Real.rpow_one, zero_div, mul_zero, add_zero] at this
      refine this.congr fun v ↦ ?_
      simp only [neg_mul]; ring
    have h4 := (tendsto_const_nhds (x := 1 / ((m : ℝ) + 1) ^ 2)).sub h3
    rwa [sub_zero] at h4
  have hbound : ∀ᶠ v in atTop, ∀ m, ‖f v m‖ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
    filter_upwards [eventually_ge_atTop 0] with v hv m
    have h0 : 0 ≤ f v m := intervalIntegral.integral_nonneg hv fun t ht ↦
      mul_nonneg ht.1 (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h0, hterm]
    have : 0 ≤ (v / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) ^ 2) *
        Real.exp (-(((m : ℝ) + 1) * v)) := by
      have := hc m; positivity
    linarith
  have hzeta : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have := tendsto_tsum_of_dominated_convergence hzeta.summable hlim hbound
  rw [hzeta.tsum_eq] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with v hv
  exact (hsum v hv).tsum_eq

/-- The integral has derivative `v/(e^v - 1)` at `v > 0` (fundamental theorem of calculus). -/
lemma hasDerivAt_primitive {v : ℝ} (hv : 0 < v) :
    HasDerivAt primitive (v / (Real.exp v - 1)) v := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t / (Real.exp t - 1)) (Ioi 0) := fun t ht ↦
    (continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const)
      (sub_pos.2 (Real.one_lt_exp_iff.2 ht)).ne').continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (dilog_intervalIntegrable_div_exp_sub_one 0 v)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hcont.continuousAt (Ioi_mem_nhds hv))

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V) {u : ℝ}
include hV

lemma pos (hu : 0 < u) : 0 < V u := (hV u hu).1

lemma eq (hu : 0 < u) : u ^ 2 * primitive (V u) = V u ^ 2 := (hV u hu).2

/-- `(v/u)² = ∫₀^v t/(e^t - 1) dt`. -/
lemma div_sq (hu : 0 < u) : (V u / u) ^ 2 = primitive (V u) := by
  rw [div_pow, ← hV.eq hu]
  field_simp

/-- The right side of (1.3) at `v(u)` is `u²`. -/
lemma sq_div_primitive (hu : 0 < u) : V u ^ 2 / primitive (V u) = u ^ 2 := by
  rw [← hV.eq hu]
  field_simp [(primitive_pos (hV.pos hu)).ne']

/-- Canfield's Comment 19: `u² ≤ e^v - 1`, from `v²/(e^v - 1) ≤ ∫₀^v t/(e^t - 1) dt`. -/
lemma sq_le_exp_sub_one (hu : 0 < u) : u ^ 2 ≤ Real.exp (V u) - 1 := by
  have hv := hV.pos hu
  have he := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := sq_div_le_primitive hv
  rw [div_le_iff₀ he] at h1
  have h2 : u ^ 2 * (V u * V u) ≤ V u ^ 2 * (Real.exp (V u) - 1) := by
    calc u ^ 2 * (V u * V u) ≤ u ^ 2 * (primitive (V u) * (Real.exp (V u) - 1)) := by gcongr
      _ = (u ^ 2 * primitive (V u)) * (Real.exp (V u) - 1) := by ring
      _ = V u ^ 2 * (Real.exp (V u) - 1) := by rw [hV.eq hu]
  have h3 : V u ^ 2 * u ^ 2 ≤ V u ^ 2 * (Real.exp (V u) - 1) := by nlinarith
  exact _root_.le_of_mul_le_mul_left h3 (by positivity)

/-- `v ≤ u²`, from `∫₀^v t/(e^t - 1) dt ≤ v`. -/
lemma le_sq (hu : 0 < u) : V u ≤ u ^ 2 := by
  have hv := hV.pos hu
  have h := hV.eq hu
  have h1 : V u * V u ≤ u ^ 2 * V u := by
    calc V u * V u = u ^ 2 * primitive (V u) := by rw [h]; ring
      _ ≤ u ^ 2 * V u := by gcongr; exact primitive_le hv
  nlinarith

/-- `log(1 + u²) ≤ v`, the logarithmic form of Comment 19. -/
lemma log_le (hu : 0 < u) : Real.log (1 + u ^ 2) ≤ V u := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith [hV.sq_le_exp_sub_one hu]

/-- `v ≤ (π/√6) u`, from `∫₀^v t/(e^t - 1) dt ≤ π²/6`. -/
lemma le_mul (hu : 0 < u) : V u ≤ π / √6 * u := by
  have hv := hV.pos hu
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h : V u ^ 2 ≤ (π / √6 * u) ^ 2 := by
    rw [← hV.eq hu, mul_pow, div_pow, h6]
    have := primitive_le_pi_sq hv.le
    nlinarith [sq_nonneg u]
  exact (pow_le_pow_iff_left₀ hv.le (by positivity) two_ne_zero).1 h

/-- `v ≥ u log 2` for `u ≥ 1`: then `v ≥ log 2`, and `∫₀^v t/(e^t - 1) dt ≥ (log 2)²` by Comment 19
at `log 2`. -/
lemma mul_le (hu : 1 ≤ u) : Real.log 2 * u ≤ V u := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hv := hV.pos hu0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hvl : Real.log 2 ≤ V u :=
    (Real.log_le_log two_pos (by nlinarith)).trans (hV.log_le hu0)
  have hP : Real.log 2 ^ 2 ≤ primitive (V u) := by
    have h := sq_div_le_primitive hl2
    rw [Real.exp_log two_pos] at h
    norm_num at h
    nlinarith [primitive_mono hl2.le hvl]
  have h : (Real.log 2 * u) ^ 2 ≤ V u ^ 2 := by
    rw [← hV.eq hu0]
    nlinarith [sq_nonneg u]
  exact (pow_le_pow_iff_left₀ (by positivity) hv.le two_ne_zero).1 h

/-- `v` increases on `(0, ∞)`: the right side of (1.3) increases in `v`. -/
lemma strictMonoOn : StrictMonoOn V (Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  by_contra h
  have h' := (strictMonoOn_sq_div_primitive.le_iff_le (hV.pos hb) (hV.pos ha)).2 (not_lt.1 h)
  simp only [hV.sq_div_primitive ha, hV.sq_div_primitive hb] at h'
  nlinarith

/-- Every `v > 0` is `v(u)` for `u = v/√(∫₀^v t/(e^t - 1) dt)`: both solve (1.3), whose right side
is injective. -/
lemma exists_eq {v : ℝ} (hv : 0 < v) : ∃ u, 0 < u ∧ V u = v := by
  have hP := primitive_pos hv
  set u := v / √(primitive v) with hu_def
  have hu : 0 < u := _root_.div_pos hv (Real.sqrt_pos.2 hP)
  refine ⟨u, hu, strictMonoOn_sq_div_primitive.injOn (hV.pos hu) hv ?_⟩
  rw [hV.sq_div_primitive hu, hu_def, div_pow, Real.sq_sqrt hP.le]

/-- `v` is continuous: it is monotone and maps `(0, ∞)` onto `(0, ∞)`. -/
lemma continuousAt (hu : 0 < u) : ContinuousAt V u := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds hV.strictMonoOn.monotoneOn
    (Ioi_mem_nhds hu) (mem_of_superset (Ioi_mem_nhds (hV.pos hu)) fun v hv ↦ ?_)
  obtain ⟨w, hw, hwv⟩ := hV.exists_eq hv
  exact ⟨w, hw, hwv⟩

/-- `e^v - 1 - u²/2 > 0`, as `e^v - 1 ≥ u²` (Comment 19). -/
lemma exp_sub_one_sub_pos (hu : 0 < u) : 0 < Real.exp (V u) - 1 - u ^ 2 / 2 := by
  have := hV.sq_le_exp_sub_one hu
  nlinarith

/-- **Canfield's Comment 4**, `v' = (v/u)(e^v - 1)/(e^v - 1 - u²/2)`. The function
`F(v) = v/√(∫₀^v t/(e^t - 1) dt)` is a left inverse of `v(u)` (by (1.3)), with derivative
`(u/v)(e^v - 1 - u²/2)/(e^v - 1)` at `v(u)`; the inverse function rule gives `v'`. -/
lemma hasDerivAt (hu : 0 < u) :
    HasDerivAt V (V u * (Real.exp (V u) - 1) / (u * (Real.exp (V u) - 1 - u ^ 2 / 2))) u := by
  have hv := hV.pos hu
  have hP := primitive_pos hv
  have hQ := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have hE := hV.exp_sub_one_sub_pos hu
  have hsq : ∀ y, 0 < y → √(primitive (V y)) = V y / y := fun y hy ↦ by
    rw [← hV.div_sq hy, Real.sqrt_sq (_root_.div_pos (hV.pos hy) hy).le]
  have hF := (hasDerivAt_id (V u)).div ((hasDerivAt_primitive hv).sqrt hP.ne')
    (Real.sqrt_ne_zero'.2 hP)
  simp only [id] at hF
  rw [hsq u hu] at hF
  have hval : (1 * (V u / u) - V u * (V u / (Real.exp (V u) - 1) / (2 * (V u / u)))) /
      (V u / u) ^ 2 = u * (Real.exp (V u) - 1 - u ^ 2 / 2) / (V u * (Real.exp (V u) - 1)) := by
    field_simp
  rw [hval] at hF
  have hne : u * (Real.exp (V u) - 1 - u ^ 2 / 2) / (V u * (Real.exp (V u) - 1)) ≠ 0 := by
    positivity
  have hinv := HasDerivAt.of_local_left_inverse (hV.continuousAt hu) hF hne
    (by
      filter_upwards [Ioi_mem_nhds hu] with y hy
      change V y / √(primitive (V y)) = y
      rw [hsq y hy]
      field_simp [(hV.pos hy).ne'])
  rwa [inv_div] at hinv

/-- `v → ∞` as `u → ∞`, since `v ≥ log(1 + u²)`. -/
lemma tendsto_atTop : Tendsto V atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)))
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact hV.log_le hu

/-- **Canfield's (3.7)**: `v/u → π/√6` as `u → ∞`, from (1.3): `(v/u)² = ∫₀^v t/(e^t - 1) dt`,
`v → ∞`, and `∫₀^∞ t/(e^t - 1) dt = π²/6` (`Nat.Szekeres.tendsto_primitive`). -/
lemma tendsto_div : Tendsto (fun u ↦ V u / u) atTop (𝓝 (π / √6)) := by
  have h : Tendsto (fun u ↦ √(primitive (V u))) atTop (𝓝 (π / √6)) := by
    have := (tendsto_primitive.comp hV.tendsto_atTop).sqrt
    rwa [Real.sqrt_div (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le] at this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [← hV.div_sq hu, Real.sqrt_sq (_root_.div_pos (hV.pos hu) hu).le]

end IsSolution

end Nat.Szekeres
