module

public import IntegerPartitions.Szekeres.Taylor
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The Reversion Theorem for `v(u)` and `a(u)` near `u = 0` (Canfield's Comment 7)

Canfield's Comment 7: "By the Reversion Theorem and other standard results on real power series
(Knopp, Ch. 5, §21) it follows that first `v(u)`, then `a(u)` due to fortuitous cancelling among
logarithmic terms, are represented by convergent power series in some interval about `u = 0`.
Given this, the assertions about `a'` and `a''` follow from that about `a`":
`a = -log 2π + O(u⁴)`, `a' = O(u³)`, `a'' = O(u²)` (3.6).

The equation (1.3) reads `u² = φ(v)` with `φ(v) = v²/∫₀^v t/(e^t - 1) dt = v²/Li₂(1 - e^{-v})`.
With `w(v) = 1 - e^{-v}`, `φ(v) = v/((w(v)/v)(Li₂(w)/w))` is a convergent power series at `0`
(`Li₂(z) = ∑ z^k/k²`), with `φ(0) = 0`, `φ'(0) = 1`; its analytic local inverse `ψ` (the Reversion
Theorem, here Mathlib's `AnalyticAt.analyticAt_localInverse`) gives `v(u) = ψ(u²)`. Writing
`ψ(y) = y P(y)` and `1 - (1 + y/2) e^{-ψ(y)} = y R(y)`, with `R = P - 1/2 + y T` and `T(0) = 0`,

`a(u) = H(u²)`, `H(y) = log P(y) - ½ log R(y) - log(2^{3/2} π)`,

an analytic function with `H(0) = -log 2π` and `H'(0) = P'(0) - R'(0)/(2R(0)) = 0` (the cancelling
among the logarithmic terms). Hence `a(u) + log 2π = O(u⁴)`, `a'(u) = 2u H'(u²) = O(u³)` and
`a''(u) = 2H'(u²) + 4u² H''(u²) = O(u²)`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comment 7.
* K. Knopp, *Theory and Application of Infinite Series*, Ch. 5, §21.
-/

@[expose] public section

open Filter Real Set Topology FormalMultilinearSeries

namespace Nat.Szekeres

/-! ### `Li₂` as a convergent power series at `0` -/

/-- The coefficients `1/k²` of `Li₂(z) = ∑_{k ≥ 1} z^k/k²` (`0` at `k = 0`). -/
noncomputable def dilogCoeff (k : ℕ) : ℝ := 1 / (k : ℝ) ^ 2

/-- The power series `∑ z^k/k²` has radius at least `1`. -/
lemma one_le_radius_dilog : (1 : ENNReal) ≤ (ofScalars ℝ dilogCoeff).radius := by
  have h := (ofScalars ℝ dilogCoeff).le_radius_of_bound 1 (r := 1) fun n ↦ by
    rw [ofScalars_norm, NNReal.coe_one, one_pow, mul_one, dilogCoeff, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hn)) (by positivity)
  simpa using h

/-- `Li₂` is analytic at `0`, with derivative `1` there. -/
lemma dilog_hasFPowerSeriesAt :
    HasFPowerSeriesAt dilog (ofScalars ℝ dilogCoeff) 0 := by
  have hp := (ofScalars ℝ dilogCoeff).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos one_le_radius_dilog)
  refine hp.hasFPowerSeriesAt.congr ?_
  have : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [this] with z hz
  rw [dilog_eq_tsum (abs_le.2 ⟨hz.1.le, hz.2.le⟩)]
  change ofScalarsSum dilogCoeff z = _
  rw [ofScalars_sum_eq]
  simp [dilogCoeff, smul_eq_mul]

lemma analyticAt_dilog : AnalyticAt ℝ dilog 0 := dilog_hasFPowerSeriesAt.analyticAt

lemma deriv_dilog_zero : deriv dilog 0 = 1 := by
  have h := dilog_hasFPowerSeriesAt.hasStrictDerivAt.hasDerivAt.deriv
  rw [h]
  have := coeff_ofScalars (p := dilogCoeff) (n := 1) (𝕜 := ℝ)
  rw [FormalMultilinearSeries.coeff] at this
  change (ofScalars ℝ dilogCoeff 1) 1 = 1
  rw [this]; simp [dilogCoeff]

lemma dilog_zero : dilog 0 = 0 := by simp [dilog]

/-! ### The function `φ` and its local inverse `ψ` -/

/-- `w(v) = 1 - e^{-v}`. -/
noncomputable def wFun (v : ℝ) : ℝ := 1 - Real.exp (-v)

/-- `φ(v) = v/((w(v)/v)(Li₂(w)/w))`, the analytic form of `v²/∫₀^v t/(e^t - 1) dt`. -/
noncomputable def phiFun (v : ℝ) : ℝ := v / (dslope wFun 0 v * dslope dilog 0 (wFun v))

lemma analyticAt_wFun (v : ℝ) : AnalyticAt ℝ wFun v := by
  unfold wFun; fun_prop

lemma wFun_zero : wFun 0 = 0 := by simp [wFun]

lemma deriv_wFun (v : ℝ) : deriv wFun v = Real.exp (-v) := by
  have : HasDerivAt wFun (Real.exp (-v)) v :=
    (((hasDerivAt_neg v).exp).const_sub 1).congr_deriv (by simp)
  exact this.deriv

lemma phiFun_denom_zero : dslope wFun 0 0 * dslope dilog 0 (wFun 0) = 1 := by
  rw [wFun_zero, dslope_same, dslope_same, deriv_wFun, deriv_dilog_zero]; simp

lemma analyticAt_phiFun : AnalyticAt ℝ phiFun 0 := by
  have h1 : AnalyticAt ℝ (dslope wFun 0) 0 := (analyticAt_wFun 0).dslope 0
  have h2 : AnalyticAt ℝ (fun v ↦ dslope dilog 0 (wFun v)) 0 := by
    have hd : AnalyticAt ℝ (dslope dilog 0) (wFun 0) := by
      rw [wFun_zero]; exact analyticAt_dilog.dslope 0
    exact hd.comp (analyticAt_wFun 0)
  have h3 : dslope wFun 0 0 * dslope dilog 0 (wFun 0) ≠ 0 := by rw [phiFun_denom_zero]; norm_num
  exact analyticAt_id.div (h1.mul h2) h3

lemma phiFun_zero : phiFun 0 = 0 := by simp [phiFun]

lemma deriv_phiFun_zero : deriv phiFun 0 = 1 := by
  have h1 : AnalyticAt ℝ (fun v ↦ dslope wFun 0 v * dslope dilog 0 (wFun v)) 0 := by
    have hd : AnalyticAt ℝ (dslope dilog 0) (wFun 0) := by
      rw [wFun_zero]; exact analyticAt_dilog.dslope 0
    exact ((analyticAt_wFun 0).dslope 0).mul (hd.comp (analyticAt_wFun 0))
  have h := (hasDerivAt_id' (0 : ℝ)).div h1.differentiableAt.hasDerivAt
    (by rw [phiFun_denom_zero]; norm_num)
  have e : phiFun = (fun x ↦ x) / fun v ↦ dslope wFun 0 v * dslope dilog 0 (wFun v) := rfl
  rw [e]
  refine (h.congr_deriv ?_).deriv
  rw [phiFun_denom_zero]; simp

/-- `φ(v) = v²/∫₀^v t/(e^t - 1) dt` for `v ≠ 0`. -/
lemma phiFun_eq {v : ℝ} (hv : v ≠ 0) : phiFun v = v ^ 2 / primitive v := by
  have hw : wFun v ≠ 0 := by
    simp only [wFun, sub_ne_zero, ne_eq]
    intro h
    have := Real.exp_eq_one_iff (-v) |>.1 h.symm
    exact hv (neg_eq_zero.1 this)
  rw [phiFun, dslope_of_ne _ hv, dslope_of_ne _ hw, slope_def_field, slope_def_field, wFun_zero,
    dilog_zero, primitive, ← dilog_one_sub_exp_neg]
  field_simp
  simp only [sub_zero, wFun]

lemma deriv_phiFun_ne_zero : deriv phiFun 0 ≠ 0 := by rw [deriv_phiFun_zero]; norm_num

/-- The analytic local inverse `ψ` of `φ` at `0` (the Reversion Theorem). -/
noncomputable def psiFun : ℝ → ℝ :=
  HasStrictDerivAt.localInverse phiFun (deriv phiFun 0) 0 analyticAt_phiFun.hasStrictDerivAt
    deriv_phiFun_ne_zero

lemma analyticAt_psiFun : AnalyticAt ℝ psiFun 0 := by
  have h := analyticAt_phiFun.analyticAt_localInverse deriv_phiFun_ne_zero
  rw [phiFun_zero] at h
  exact h

lemma eventually_psiFun_phiFun : ∀ᶠ x in 𝓝 (0 : ℝ), psiFun (phiFun x) = x :=
  HasStrictDerivAt.eventually_left_inverse analyticAt_phiFun.hasStrictDerivAt deriv_phiFun_ne_zero

lemma psiFun_zero : psiFun 0 = 0 := by
  have := eventually_psiFun_phiFun.self_of_nhds
  rwa [phiFun_zero] at this

lemma deriv_psiFun_zero : deriv psiFun 0 = 1 := by
  have h := HasStrictDerivAt.to_localInverse analyticAt_phiFun.hasStrictDerivAt
    deriv_phiFun_ne_zero
  have h2 : deriv psiFun (phiFun 0) = (deriv phiFun 0)⁻¹ := h.hasDerivAt.deriv
  rw [phiFun_zero] at h2
  rw [h2, deriv_phiFun_zero, inv_one]

/-! ### `a(u) = H(u²)` with `H` analytic and `H'(0) = 0` -/

/-- `P = dslope ψ 0`, so that `ψ(y) = y P(y)` and `P(0) = ψ'(0) = 1`. -/
noncomputable def PFun : ℝ → ℝ := dslope psiFun 0

/-- `g2 = dslope (dslope w 0) 0`, so that `w(x) = x + x² g2(x)` and `g2(0) = -1/2`. -/
noncomputable def g2Fun : ℝ → ℝ := dslope (dslope wFun 0) 0

/-- `T(y) = P² g2(yP)(1 + y/2) + P/2`. -/
noncomputable def TFun (y : ℝ) : ℝ := PFun y ^ 2 * g2Fun (y * PFun y) * (1 + y / 2) + PFun y / 2

/-- `R(y) = P(y) - 1/2 + y T(y)`, so that `1 - (1 + y/2) e^{-ψ(y)} = y R(y)`. -/
noncomputable def RFun (y : ℝ) : ℝ := PFun y - 1 / 2 + y * TFun y

/-- `H(y) = log P(y) - ½ log R(y) - log(2^{3/2} π)`, so that `a(u) = H(u²)`. -/
noncomputable def HFun (y : ℝ) : ℝ :=
  Real.log (PFun y) - Real.log (RFun y) / 2 - Real.log (2 ^ (3 / 2 : ℝ) * π)

lemma mul_PFun (y : ℝ) : y * PFun y = psiFun y := by
  have h := sub_smul_dslope psiFun 0 y
  rw [psiFun_zero, sub_zero, sub_zero, smul_eq_mul] at h
  exact h

lemma PFun_zero : PFun 0 = 1 := by rw [PFun, dslope_same, deriv_psiFun_zero]

lemma dslope_wFun_zero : dslope wFun 0 0 = 1 := by rw [dslope_same, deriv_wFun]; simp

lemma wFun_eq (x : ℝ) : wFun x = x + x ^ 2 * g2Fun x := by
  have h1 := sub_smul_dslope wFun 0 x
  have h2 := sub_smul_dslope (dslope wFun 0) 0 x
  rw [wFun_zero, sub_zero, sub_zero, smul_eq_mul] at h1
  rw [dslope_wFun_zero, sub_zero, smul_eq_mul] at h2
  rw [g2Fun, ← h1]
  linear_combination (-x) * h2

lemma mul_RFun (y : ℝ) : y * RFun y = 1 - (1 + y / 2) * Real.exp (-psiFun y) := by
  have h := wFun_eq (psiFun y)
  rw [wFun] at h
  have he : Real.exp (-psiFun y) = 1 - psiFun y - psiFun y ^ 2 * g2Fun (psiFun y) := by linarith
  rw [he, ← mul_PFun y, RFun, TFun]
  ring

lemma analyticAt_PFun : AnalyticAt ℝ PFun 0 := analyticAt_psiFun.dslope 0

lemma analyticAt_g2Fun (x : ℝ) : AnalyticAt ℝ g2Fun x := by
  unfold g2Fun; exact ((analyticAt_wFun x).dslope 0).dslope 0

/-- `g2(0) = -1/2`: `g2(x) = (1 - e^{-x} - x)/x²` for `x ≠ 0`, and
`|e^{-x} - (1 - x + x²/2)| ≤ (2/9)|x|³` for `|x| ≤ 1`, so `g2(x) → -1/2`. -/
lemma g2Fun_zero : g2Fun 0 = -1 / 2 := by
  have hcont : Tendsto g2Fun (𝓝[≠] 0) (𝓝 (g2Fun 0)) :=
    (analyticAt_g2Fun 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto g2Fun (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have hb : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |g2Fun x - (-1 / 2)| ≤ 2 / 9 * |x| := by
      have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 :=
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos |> fun h ↦ by
          filter_upwards [h] with x hx; simpa [Real.dist_eq] using hx)
      filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
      have hx0' : x ≠ 0 := hx0
      have hw := wFun_eq x
      rw [wFun] at hw
      have hg : g2Fun x = (1 - Real.exp (-x) - x) / x ^ 2 := by
        field_simp; linarith
      have hexp := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg] at hexp
      norm_num [Nat.factorial] at hexp
      rw [hg, show (1 - Real.exp (-x) - x) / x ^ 2 - -1 / 2 =
        -(Real.exp (-x) - (1 + -x + x ^ 2 / 2)) / x ^ 2 by field_simp; ring, abs_div, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < x ^ 2), div_le_iff₀ (by positivity)]
      have : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ, sq_abs]; ring
      nlinarith [abs_nonneg x]
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero_norm' (a := fun x : ℝ ↦ 2 / 9 * |x|) ?_ ?_)
    · filter_upwards [hb] with x hx; simpa [Real.norm_eq_abs] using hx
    · have : Tendsto (fun x : ℝ ↦ 2 / 9 * |x|) (𝓝 0) (𝓝 (2 / 9 * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont hlim

lemma TFun_zero : TFun 0 = 0 := by
  rw [TFun, PFun_zero, zero_mul, g2Fun_zero]; norm_num

lemma RFun_zero : RFun 0 = 1 / 2 := by
  rw [RFun, PFun_zero]; norm_num

lemma analyticAt_TFun : AnalyticAt ℝ TFun 0 := by
  have hin : AnalyticAt ℝ (fun y ↦ y * PFun y) 0 := by
    have := analyticAt_PFun; fun_prop
  have hg : AnalyticAt ℝ (fun y ↦ g2Fun (y * PFun y)) 0 :=
    (analyticAt_g2Fun 0).comp_of_eq hin (by simp)
  have hP := analyticAt_PFun
  unfold TFun
  fun_prop

lemma analyticAt_RFun : AnalyticAt ℝ RFun 0 := by
  have hP := analyticAt_PFun
  have hT := analyticAt_TFun
  unfold RFun
  fun_prop

lemma analyticAt_HFun : AnalyticAt ℝ HFun 0 := by
  have hP := analyticAt_PFun.log (by rw [PFun_zero]; norm_num)
  have hR := analyticAt_RFun.log (by rw [RFun_zero]; norm_num)
  unfold HFun
  fun_prop

lemma HFun_zero : HFun 0 = -Real.log (2 * π) := by
  rw [HFun, PFun_zero, RFun_zero, Real.log_one, Real.log_mul (by positivity) Real.pi_pos.ne',
    Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_rpow two_pos, one_div, Real.log_inv]
  ring

/-- **The cancelling among the logarithmic terms**: `H'(0) = P'(0) - R'(0)/(2R(0)) = 0`, as
`R'(0) = P'(0) + T(0) = P'(0)` and `R(0) = 1/2`. -/
lemma deriv_HFun_zero : deriv HFun 0 = 0 := by
  have hP := analyticAt_PFun.differentiableAt.hasDerivAt
  have hT := analyticAt_TFun.differentiableAt.hasDerivAt
  have hR : HasDerivAt RFun (deriv PFun 0 + (1 * TFun 0 + 0 * deriv TFun 0)) 0 :=
    (hP.sub_const (1 / 2)).add ((hasDerivAt_id' 0).mul hT)
  have hH := ((hP.log (by rw [PFun_zero]; norm_num)).sub
    ((hR.log (by rw [RFun_zero]; norm_num)).div_const 2)).sub_const (Real.log (2 ^ (3 / 2 : ℝ) * π))
  have hH' : HasDerivAt HFun (deriv PFun 0 / PFun 0 -
      (deriv PFun 0 + (1 * TFun 0 + 0 * deriv TFun 0)) / RFun 0 / 2) 0 := hH
  rw [hH'.deriv, PFun_zero, RFun_zero, TFun_zero]
  ring

/-- Bounds on `H''` near `0`: `H` is analytic on a ball, so `H'` and `H''` exist and are
continuous there, hence bounded on a smaller closed interval. -/
lemma HFun_bounds : ∃ r > 0, ∃ M ≥ 0, ∀ y, |y| ≤ r →
    HasDerivAt HFun (deriv HFun y) y ∧ HasDerivAt (deriv HFun) (deriv (deriv HFun) y) y ∧
      |deriv (deriv HFun) y| ≤ M := by
  obtain ⟨r0, hr0, hAn⟩ := analyticAt_HFun.exists_ball_analyticOnNhd
  have h1 := hAn.deriv
  have h2 := h1.deriv
  have hsub : Metric.closedBall (0 : ℝ) (r0 / 2) ⊆ Metric.ball 0 r0 :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (r0 / 2)).exists_bound_of_continuousOn
    (h2.continuousOn.mono hsub)
  refine ⟨r0 / 2, by linarith, max M 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hyb : y ∈ Metric.ball (0 : ℝ) r0 := hsub (by simpa [Real.dist_eq] using hy)
  refine ⟨(hAn y hyb).differentiableAt.hasDerivAt, (h1 y hyb).differentiableAt.hasDerivAt, ?_⟩
  have h := hM y (by simpa [Real.dist_eq] using hy)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- For small `u > 0`, `v(u) = ψ(u²)` (as `φ(v(u)) = u²` and `ψ` inverts `φ` near `0`) and
`a(u) = H(u²)`. -/
lemma eq_HFun : ∃ η > 0, ∀ u, 0 < u → u < η → A V u = HFun (u ^ 2) := by
  obtain ⟨δ, hδ, hinv⟩ := Metric.eventually_nhds_iff.1 eventually_psiFun_phiFun
  have hP : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < PFun y :=
    analyticAt_PFun.continuousAt.eventually (lt_mem_nhds (by rw [PFun_zero]; norm_num))
  have hR : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < RFun y :=
    analyticAt_RFun.continuousAt.eventually (lt_mem_nhds (by rw [RFun_zero]; norm_num))
  obtain ⟨ε, hε, hPR⟩ := Metric.eventually_nhds_iff.1 (hP.and hR)
  refine ⟨min 1 (min δ ε), lt_min one_pos (lt_min hδ hε), fun u hu hη ↦ ?_⟩
  have hu1 : u < 1 := hη.trans_le (min_le_left _ _)
  have huδ : u < δ := hη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huε : u < ε := hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hv := hV.pos hu
  have hvle := hV.le_sq hu
  have hphi : phiFun (V u) = u ^ 2 := by
    rw [phiFun_eq hv.ne', hV.sq_div_primitive hu]
  have hpsi : psiFun (u ^ 2) = V u := by
    rw [← hphi]
    exact hinv (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; linarith)
  obtain ⟨hPu, hRu⟩ := hPR (show dist (u ^ 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hVu : V u = u ^ 2 * PFun (u ^ 2) := by rw [mul_PFun, hpsi]
  have hD : 1 - (1 + u ^ 2 / 2) * Real.exp (-V u) = u ^ 2 * RFun (u ^ 2) := by
    rw [mul_RFun, hpsi]
  have hden : den V u = Real.exp (V u) * (u ^ 2 * RFun (u ^ 2)) := by
    rw [← hD, one_sub_mul_exp_neg, ← mul_assoc, ← Real.exp_add]; simp
  have hu0 : (0 : ℝ) < u ^ 2 := by positivity
  rw [hV.A_eq hu, hden, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul hu0.ne' hRu.ne', hVu, Real.log_mul hu0.ne' hPu.ne', Real.log_pow, HFun]
  push_cast
  ring

/-- **Canfield's (3.6) for `a`** (Comment 7, from the Reversion Theorem): uniformly for small
`u > 0`, `a(u) = -log 2π + O(u⁴)`, `a'(u) = O(u³)` and `a''(u) = O(u²)`. With `a = H(u²)`,
`H(0) = -log 2π`, `H'(0) = 0` and `|H''| ≤ M` near `0`: Taylor's formula gives
`|H(y) + log 2π| ≤ M y²` and `|H'(y)| ≤ M |y|`, and `a' = 2u H'(u²)`,
`a'' = 2H'(u²) + 4u² H''(u²)`. -/
theorem reversion_estimates : ∃ η > 0, ∃ K, ∀ u, 0 < u → u < η →
    |A V u + Real.log (2 * π)| ≤ K * u ^ 4 ∧ |ad1 V u| ≤ K * u ^ 3 ∧ |ad2 V u| ≤ K * u ^ 2 := by
  obtain ⟨η1, hη1, hAH⟩ := hV.eq_HFun
  obtain ⟨r, hr, M, hM0, hH⟩ := HFun_bounds
  refine ⟨min η1 (min 1 r), lt_min hη1 (lt_min one_pos hr), 6 * M, fun u hu hη ↦ ?_⟩
  have hη1' : ∀ t, 0 < t → t < min η1 (min 1 r) → A V t = HFun (t ^ 2) := fun t ht htη ↦
    hAH t ht (htη.trans_le (min_le_left _ _))
  have hsq : ∀ t, 0 < t → t < min η1 (min 1 r) → |t ^ 2| ≤ r := fun t ht htη ↦ by
    have h1 : t < 1 := htη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : t < r := htη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_of_pos (by positivity)]; nlinarith
  -- `a' = 2t H'(t²)` and `a'' = 2H'(t²) + 4t² H''(t²)` on `(0, η)`
  have hopen : ∀ t, 0 < t → t < min η1 (min 1 r) →
      ∀ᶠ s in 𝓝 t, A V s = HFun (s ^ 2) := fun t ht htη ↦ by
    filter_upwards [Ioo_mem_nhds ht htη] with s hs using hη1' s hs.1 hs.2
  have had1 : ∀ t, 0 < t → t < min η1 (min 1 r) → ad1 V t = deriv HFun (t ^ 2) * (2 * t) :=
    fun t ht htη ↦ by
      have h1 := hV.hasDerivAt_A ht
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun s ↦ HFun (s ^ 2)) (deriv HFun (t ^ 2) * (2 * t)) t :=
        HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) t (hH (t ^ 2) (hsq t ht htη)).1 hp
      exact h1.unique (h2.congr_of_eventuallyEq (hopen t ht htη))
  have had2 : ad2 V u = deriv (deriv HFun) (u ^ 2) * (2 * u) * (2 * u) +
      deriv HFun (u ^ 2) * 2 := by
    have h1 := hV.hasDerivAt_ad1 hu
    have h2 : HasDerivAt (fun s ↦ deriv HFun (s ^ 2) * (2 * s))
        (deriv (deriv HFun) (u ^ 2) * (2 * u) * (2 * u) + deriv HFun (u ^ 2) * 2) u := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hc := HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) u (hH (u ^ 2) (hsq u hu hη)).2.1 hp
      exact (hc.mul ((hasDerivAt_id' u).const_mul 2)).congr_deriv
        (by simp only [Function.comp]; ring)
    have heq : ∀ᶠ s in 𝓝 u, ad1 V s = deriv HFun (s ^ 2) * (2 * s) := by
      filter_upwards [Ioo_mem_nhds hu hη] with s hs using had1 s hs.1 hs.2
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  -- Taylor's formula for `H` and `H'` on `[0, u²]`
  have hmem : ∀ y ∈ uIcc 0 (u ^ 2), |y| ≤ r := fun y hy ↦ by
    rw [uIcc_of_le (by positivity)] at hy
    rw [abs_of_nonneg hy.1]; exact hy.2.trans ((le_abs_self _).trans (hsq u hu hη))
  have hT := taylor1_le (f := HFun) (f1 := deriv HFun) (f2 := deriv (deriv HFun)) (x := 0)
    (y := u ^ 2) (M := M) (fun y hy ↦ (hH y (hmem y hy)).1) (fun y hy ↦ (hH y (hmem y hy)).2.1)
    (fun y hy ↦ (hH y (hmem y hy)).2.2)
  rw [deriv_HFun_zero, HFun_zero, zero_mul, sub_zero, sub_zero] at hT
  have hD : |deriv HFun (u ^ 2) - deriv HFun 0| ≤ M * |u ^ 2 - 0| :=
    (convex_uIcc 0 (u ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hH y (hmem y hy)).2.1.hasDerivWithinAt) (fun y hy ↦ (hH y (hmem y hy)).2.2)
      left_mem_uIcc right_mem_uIcc
  rw [deriv_HFun_zero, sub_zero, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2)] at hD
  have hH2 := (hH (u ^ 2) (hsq u hu hη)).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hη1' u hu hη, show HFun (u ^ 2) + Real.log (2 * π) = HFun (u ^ 2) - -Real.log (2 * π) by
      ring]
    calc _ ≤ M * (u ^ 2) ^ 2 := hT
      _ ≤ 6 * M * u ^ 4 := by nlinarith [pow_nonneg (sq_nonneg u) 2]
  · rw [had1 u hu hη, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * u)]
    calc |deriv HFun (u ^ 2)| * (2 * u) ≤ M * u ^ 2 * (2 * u) := by gcongr
      _ ≤ 6 * M * u ^ 3 := by nlinarith [pow_pos hu 3]
  · rw [had2]
    calc |deriv (deriv HFun) (u ^ 2) * (2 * u) * (2 * u) + deriv HFun (u ^ 2) * 2|
        ≤ |deriv (deriv HFun) (u ^ 2)| * (2 * u) * (2 * u) + |deriv HFun (u ^ 2)| * 2 := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul (deriv (deriv HFun) (u ^ 2) * (2 * u)) (2 * u),
            abs_mul (deriv (deriv HFun) (u ^ 2)) (2 * u), abs_mul (deriv HFun (u ^ 2)) 2,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * u), abs_two]
      _ ≤ M * (2 * u) * (2 * u) + M * u ^ 2 * 2 := by gcongr
      _ = 6 * M * u ^ 2 := by ring

end IsSolution

end Nat.Szekeres
