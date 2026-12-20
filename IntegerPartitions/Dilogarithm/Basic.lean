module

public import IntegerPartitions.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-! # The real dilogarithm

`Real.dilog z = Li₂(z) = -∫₀^z log(1 - t)/t dt`, defined in `IntegerPartitions/Defs.lean`.

For `z ≤ 1` this is the dilogarithm, `∑_{k ≥ 1} z^k/k²` on `[-1, 1]`. For `z > 1`, Mathlib's
`Real.log` is `log |1 - t|`, and the integral is the real part of the complex dilogarithm. The
integrand at `t = 0` is `Real.log 1 / 0 = 0`, which does not change the integral.

## Main statements

* `Real.hasSum_dilog`: the series `∑_{k ≥ 1} z^k/k²` on `[-1, 1]`.
* `Real.dilog_one`: `Li₂(1) = π²/6`.
* `Real.tendsto_dilog_nhdsLT_one`: `Li₂(z) → π²/6` as `z → 1⁻`, by Abel's theorem.
* `Real.dilog_one_sub_exp_neg`: `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`.
* `Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`: Landen's identity at `z = 1 - e^v`,
  `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Real

/-- `Li₂(z) = ∑_{k ≥ 1} z^k/k²` for `|z| ≤ 1`.

Termwise integration of `-log(1 - t)/t = ∑_{k ≥ 0} t^k/(k + 1)`, which holds for `0 < |t| < 1`,
hence almost everywhere between `0` and `z`. The integral of `|t^k/(k + 1)|` between `0` and `z`
is `|z|^(k+1)/(k + 1)² ≤ 1/(k + 1)²`, a summable sequence, so the integral of the sum is the sum
of the integrals `z^(k+1)/(k + 1)²`, also at `z = ±1`. -/
theorem hasSum_dilog {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2) (dilog z) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ t ^ k / (k + 1)
  have hint (k : ℕ) : Integrable (F k) (volume.restrict (Ι 0 z)) :=
    Continuous.integrableOn_uIoc (by fun_prop)
  have hnorm (k : ℕ) : ∫ t in Ι 0 z, ‖F k t‖ = |z| ^ (k + 1) / (k + 1) ^ 2 := by
    have h := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := z) (n := k)
    simp only [sub_zero] at h
    have : ∀ t, ‖F k t‖ = |t| ^ k / (k + 1) := fun t ↦ by
      simp only [F, norm_div, norm_pow, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
    simp_rw [this, integral_div, h]
    field_simp
  have hsum : Summable fun k ↦ ∫ t in Ι 0 z, ‖F k t‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
    push_cast
    gcongr
    exact pow_le_one₀ (abs_nonneg z) hz
  have hae : (fun t ↦ ∑' k, F k t) =ᵐ[volume.restrict (Ι 0 z)]
      fun t ↦ -(Real.log (1 - t) / t) := by
    have h01 : ∀ᵐ t ∂(volume.restrict (Ι 0 z)), t ∉ ({0, 1} : Set ℝ) :=
      ae_restrict_of_ae ((Set.toFinite _).countable.ae_notMem volume)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, h01] with t ht h01
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h01
    have hz' := abs_le.1 hz
    have : |t| < 1 := by
      rcases Set.mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) h01.2⟩
      · exact abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) h01.1 |>.trans zero_lt_one⟩
    -- the series `-log(1 - t) = ∑_{k ≥ 0} t^(k+1)/(k + 1)`, divided by `t`
    convert ((Real.hasSum_pow_div_log_of_abs_lt_one this).div_const t).tsum_eq using 1
    · refine tsum_congr fun k ↦ ?_
      simp only [F]
      rw [pow_succ]
      field_simp [h01.1]
    · ring
  have h := (hasSum_integral_of_summable_integral_norm hint hsum).const_smul
    (if (0 : ℝ) ≤ z then (1 : ℝ) else -1)
  rw [integral_congr_ae hae, ← intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.integral_neg] at h
  rw [dilog]
  convert h using 1
  funext k
  rw [← intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [F, intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  ring

/-- `Li₂(1) = π²/6`: the series of `hasSum_dilog` at `z = 1` is `∑_{k ≥ 1} 1/k² = ζ(2)`, which
is `π²/6` by `hasSum_zeta_two`. -/
theorem dilog_one : dilog 1 = π ^ 2 / 6 := by
  have h := hasSum_dilog (z := 1) (by simp)
  have hz := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [one_pow, Nat.cast_add, Nat.cast_one, one_div, Finset.range_one,
    Finset.sum_singleton, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, inv_zero, sub_zero] at h hz
  exact h.unique hz

/-- `Li₂(z) → π²/6 = Li₂(1)` as `z → 1⁻`: Abel's theorem for the series `∑ z^k/k²`
(`Real.tendsto_tsum_powerSeries_nhdsWithin_lt`), with `∑ 1/k² = π²/6`. -/
theorem tendsto_dilog_nhdsLT_one : Tendsto dilog (𝓝[<] 1) (𝓝 (π ^ 2 / 6)) := by
  have habel : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, 1 / (k : ℝ) ^ 2 * x ^ k) (𝓝[<] 1)
      (𝓝 (π ^ 2 / 6)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hasSum_zeta_two.tendsto_sum_nat
  refine habel.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have h := hasSum_dilog (abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩)
  have h' : HasSum (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 * z ^ k) (dilog z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [div_eq_inv_mul, mul_comm] using h
  exact h'.tsum_eq

/-- `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`, by the substitution `t ↦ 1 - e^{-t}`: it maps the
interval between `0` and `v` one to one onto the interval between `0` and `1 - e^{-v}`, has
derivative `e^{-t}`, and turns `log(1 - t)/t` into `-t/(1 - e^{-t})`. -/
theorem dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp (-v)) = ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) := by
  set f : ℝ → ℝ := fun s ↦ 1 - Real.exp (-s) with hf
  have hmono : StrictMono f := fun x y hxy ↦ by
    simp only [f]
    linarith [Real.exp_lt_exp.2 (neg_lt_neg hxy)]
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv (x : ℝ) : HasDerivAt f (Real.exp (-x)) x := by
    simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
  have hmem (s : ℝ) : s ∈ Ι 0 v ↔ f s ∈ Ι 0 (f v) := by
    conv_rhs => rw [← hf0]
    simp only [Set.mem_uIoc, hmono.lt_iff_lt, hmono.le_iff_le]
  have himage : f '' Ι 0 v = Ι 0 (f v) := by
    ext y
    refine ⟨fun ⟨s, hs, hsy⟩ ↦ hsy ▸ (hmem s).1 hs, fun hy ↦ ?_⟩
    have hy1 : y < 1 := by
      rcases Set.mem_uIoc.1 hy with ⟨-, h⟩ | ⟨-, h⟩
      · exact h.trans_lt (by simp [f, Real.exp_pos])
      · exact h.trans_lt one_pos
    have hfy : f (-Real.log (1 - y)) = y := by
      simp [f, Real.exp_log (sub_pos.2 hy1)]
    exact ⟨-Real.log (1 - y), (hmem _).2 (by rw [hfy]; exact hy), hfy⟩
  have hsign : (if (0 : ℝ) ≤ 1 - Real.exp (-v) then (1 : ℝ) else -1) =
      if 0 ≤ v then 1 else -1 := by
    refine if_congr ?_ rfl rfl
    have := hmono.le_iff_le (a := 0) (b := v)
    rwa [hf0] at this
  rw [dilog, intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, hsign, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_uIoc
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) hmono.injective.injOn, ← smul_neg,
    ← integral_neg]
  congr 2
  funext s
  simp only [f, smul_eq_mul, abs_of_pos (Real.exp_pos _), sub_sub_cancel, Real.log_exp]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h1 : Real.exp s - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact hs
    have h2 : 1 - Real.exp (-s) ≠ 0 := by
      rw [sub_ne_zero, Ne, eq_comm, Real.exp_eq_one_iff]; exact neg_ne_zero.2 hs
    rw [Real.exp_neg] at h2 ⊢
    field_simp

/-- `|t/(e^t - 1)| ≤ 1 + |t|`: for `t > 0`, `0 < t ≤ e^t - 1`; for `t < 0`,
`e^t (1 - t) ≤ e^t e^{-t} = 1`. -/
private lemma abs_div_exp_sub_one_le (t : ℝ) : |t / (Real.exp t - 1)| ≤ 1 + |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : Real.exp t - 1 < 0 := by linarith [Real.exp_lt_one_iff.2 ht]
    have hpos : 0 < t / (Real.exp t - 1) := div_pos_of_neg_of_neg ht hd
    rw [abs_of_pos hpos, abs_of_neg ht, div_le_iff_of_neg hd]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos t]
  · simp
  · have hd : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hpos : 0 < t / (Real.exp t - 1) := div_pos ht (ht.trans_le hd)
    rw [abs_of_pos hpos]
    have : t / (Real.exp t - 1) ≤ 1 := (div_le_one (ht.trans_le hd)).2 hd
    linarith [abs_nonneg t]

/-- The integrand `t/(e^t - 1)` of `Li₂(1 - e^{-v})` is integrable on every interval: it is
measurable and bounded by `1 + |t|`. -/
theorem dilog_intervalIntegrable_div_exp_sub_one (a b : ℝ) :
    IntervalIntegrable (fun t ↦ t / (Real.exp t - 1)) volume a b := by
  refine ((continuous_const.add continuous_abs : Continuous fun t : ℝ ↦ 1 + |t|).intervalIntegrable
    a b).mono_fun (measurable_id.div (Real.measurable_exp.sub_const 1)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Real.norm_eq_abs]
  exact (abs_div_exp_sub_one_le t).trans (le_abs_self _)

/-- Landen's identity at `z = 1 - e^v`: `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`.

By `dilog_one_sub_exp_neg` at `-v` and `v` and the reflection `s ↦ -s`, both terms are integrals
over `[0, v]`: `Li₂(1 - e^v) = -∫₀^v (-s)/(e^{-s} - 1) ds` and
`Li₂(1 - e^{-v}) = ∫₀^v s/(e^s - 1) ds`. Their integrands add up to `-s`, the derivative in `v`
of `-v²/2`. -/
theorem dilog_one_sub_exp_add_dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp v) + dilog (1 - Real.exp (-v)) = -v ^ 2 / 2 := by
  have h1 : dilog (1 - Real.exp v) = -∫ t in (0 : ℝ)..v, -t / (Real.exp (-t) - 1) := by
    rw [← neg_neg v, dilog_one_sub_exp_neg (-v), neg_neg, intervalIntegral.integral_symm,
      neg_inj, intervalIntegral.integral_comp_neg (fun t ↦ t / (Real.exp t - 1)), neg_zero]
  have hint : IntervalIntegrable (fun t ↦ -t / (Real.exp (-t) - 1)) volume 0 v := by
    simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).1
      (dilog_intervalIntegrable_div_exp_sub_one 0 (-v))
  rw [h1, dilog_one_sub_exp_neg, neg_add_eq_sub, ← intervalIntegral.integral_sub
    (dilog_intervalIntegrable_div_exp_sub_one 0 v) hint]
  have h2 (t : ℝ) : t / (Real.exp t - 1) - -t / (Real.exp (-t) - 1) = -t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h3 : Real.exp t - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact ht
      have h4 : (Real.exp t)⁻¹ - 1 ≠ 0 := by
        rw [← Real.exp_neg, sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact neg_ne_zero.2 ht
      have h5 : 1 - Real.exp t ≠ 0 := fun h ↦ h3 (by linarith)
      rw [Real.exp_neg]
      field_simp
      ring
  simp_rw [h2]
  rw [intervalIntegral.integral_neg, integral_id]
  ring

end Real
