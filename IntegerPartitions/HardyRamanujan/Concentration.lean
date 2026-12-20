module

public import IntegerPartitions.HardyRamanujan.Modular
public import IntegerPartitions.HardyRamanujan.Parameters
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A bound off the central arc without the modular transformation

Another proof that the tails of the saddle-point integral for `p(n)` on the circle
`|q| = e^{-π/√(6n)}` are negligible, in place of Flajolet and Sedgewick's bound from the modular
transformation (`Nat.HardyRamanujan.Modular.norm_integral_tail_le`); the proofs of
`Nat.isEquivalent_partitionNumber` and of `Nat.HardyRamanujan.Modular.isEquivalent_partitionNumber`
do not use it. Its first step is that of Brassesco and Meyroneinc's proof of their (4.8); the rest
is an estimate of this library.

* `Nat.HardyRamanujan.norm_genFun_le_exp`: for `|w| = r < 1`,
  `|P(w)| ≤ P(r) exp(Re(w/(1-w)) - r/(1-r))`. By the exp-log form
  `log P(w) = ∑_j (1/j) ∑_k w^{kj}` (Flajolet and Sedgewick, (62)),
  `log |P(w)/P(r)| = ∑_j (1/j) (Re(w^j/(1 - w^j)) - r^j/(1 - r^j))`, where every term is at most
  `0`; the term `j = 1` is kept. This is the first step of Brassesco and Meyroneinc's proof of
  (4.8) ("the sum is estimated by taking only its first term"), which they take from
  Báez-Duarte (1997, p. 119). The factor `exp(w/(1-w))` is the generating function of
  fragmented permutations of Flajolet and Sedgewick's Example VIII.7.
* `Nat.HardyRamanujan.norm_genFun_exp_le`: that term on the circle `w = e^{-(t+iθ)}`,
  `r = e^{-t}`, is `-r(1+r)(1-cos θ)/((1-r)((1-r)² + 2r(1-cos θ)))`, Brassesco and Meyroneinc's
  expression at `ℓ = 1` (with `1 - cos θ = 2 sin²(θ/2)`).
* `Nat.HardyRamanujan.le_concentration`: for `0 < θ₀ ≤ min(t, |θ|)`, `|θ| ≤ π`, this exponent is
  at least `e^{-t} θ₀²/(π² t³)`, by `1 - cos θ ≥ 2θ²/π²`: the modulus of `exp(w/(1-w))`
  decreases along the circle, as in Example VIII.7. Brassesco and Meyroneinc bound the exponent
  instead on their region `|θ| > a(1 - r)` by the monotonicity of `sin x` and `x/sin x`, which
  gives `e^{-C√n}`; the estimate here, on Flajolet and Sedgewick's region `|θ| ≥ θ₀ = n^{-7/10}`,
  is this library's and gives `e^{-c n^{1/10}}`.
* `Nat.HardyRamanujan.norm_integral_tail_le_concentrationBound`,
  `Nat.HardyRamanujan.tendsto_concentrationBound_div`: the tails with this bound, which are
  `O(n^{3/4} exp(-c n^{1/10}))` times `e^{π√(2n/3)}/n`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6 and Example VIII.7.
* S. Brassesco, A. Meyroneinc, *An expansion for the number of partitions of an integer*,
  Ramanujan J. 51 (2020), 563-592, proof of (4.8).
-/

@[expose] public section

open Complex Filter Topology Finset MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan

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

/-- **The first step of Brassesco and Meyroneinc's proof of (4.8)**: for `|w| < 1`,
`|P(w)| ≤ P(|w|) exp(Re(w/(1-w)) - |w|/(1-|w|))`, keeping the first term of the exp-log form. -/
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

/-- The first term on the circle `|q| = r = e^{-t}`:
`|P(e^{-(t+iθ)})| ≤ P(r) exp(-r(1+r)(1-cos θ)/((1-r)((1-r)² + 2r(1-cos θ))))`. -/
theorem norm_genFun_exp_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖genFun (cexp (-(t + θ * I)))‖ ≤ genFun (Real.exp (-t)) *
      Real.exp (-(Real.exp (-t) * (1 + Real.exp (-t)) * (1 - Real.cos θ) /
        ((1 - Real.exp (-t)) * ((1 - Real.exp (-t)) ^ 2 +
          2 * Real.exp (-t) * (1 - Real.cos θ))))) := by
  set r := Real.exp (-t) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  have hw : ‖cexp (-(t + θ * I))‖ = r := by simp [hr, Complex.norm_exp]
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
  have hx₀low : 2 * θ₀ ^ 2 / π ^ 2 ≤ x₀ := by
    have := Real.cos_le_one_sub_mul_cos_sq (x := θ₀) (by rw [abs_of_pos hθ₀]; exact hθ.trans hθπ)
    linarith [show 2 / π ^ 2 * θ₀ ^ 2 = 2 * θ₀ ^ 2 / π ^ 2 by ring]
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

/-- The bound `P(e^{-t}) exp(-e^{-t} θ₀²/(π² t³)) e^{nt}` on the integrand off the central arc,
from `norm_genFun_exp_le` and `le_concentration`. -/
noncomputable def concentrationBound (n : ℕ) : ℝ :=
  genFun (Real.exp (-saddle n)) *
    Real.exp (-(Real.exp (-saddle n) * centralAngle n ^ 2 / (π ^ 2 * saddle n ^ 3))) *
    Real.exp (n * saddle n)

variable {n : ℕ}

theorem norm_circleIntegrand_le_concentrationBound (hn : 0 < n) {θ : ℝ}
    (h1 : centralAngle n ≤ |θ|) (h2 : |θ| ≤ π) :
    ‖genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤
      concentrationBound n := by
  have ht := saddle_pos hn
  have hP := genFun_pos (Real.exp_pos (-saddle n)).le (Real.exp_lt_one_iff.2 (by linarith))
  rw [norm_mul, concentrationBound]
  have hexp : ‖cexp (n * (saddle n + θ * I))‖ = Real.exp (n * saddle n) := by
    rw [norm_exp]
    simp
  rw [hexp]
  refine mul_le_mul_of_nonneg_right ((norm_genFun_exp_le ht θ).trans ?_) (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hP.le
  exact le_concentration ht (centralAngle_pos hn) (centralAngle_le_saddle hn) h1 h2

theorem norm_integral_tail_le_concentrationBound (hn : 0 < n) :
    ‖∫ θ in centralAngle n..π,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤
        π * concentrationBound n ∧
      ‖∫ θ in -π..-centralAngle n,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤
        π * concentrationBound n := by
  have hθπ : centralAngle n ≤ π := (centralAngle_le_saddle hn).trans (saddle_le_pi hn)
  have hθ0 := centralAngle_pos hn
  have hT : 0 ≤ concentrationBound n := by
    have := genFun_pos (Real.exp_pos (-saddle n)).le
      (Real.exp_lt_one_iff.2 (by linarith [saddle_pos hn]))
    unfold concentrationBound
    positivity
  constructor
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := concentrationBound n)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hθπ] at hθ
      have h0 : 0 ≤ θ := hθ0.le.trans hθ.1.le
      exact norm_circleIntegrand_le_concentrationBound hn
        (by rw [abs_of_nonneg h0]; exact hθ.1.le) (by rw [abs_of_nonneg h0]; exact hθ.2)
    · rw [abs_of_nonneg (by linarith), mul_comm]
      gcongr
      linarith
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := concentrationBound n)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      have h0 : θ ≤ 0 := hθ.2.trans (by linarith)
      exact norm_circleIntegrand_le_concentrationBound hn
        (by rw [abs_of_nonpos h0]; linarith [hθ.2]) (by rw [abs_of_nonpos h0]; linarith [hθ.1])
    · rw [abs_of_nonneg (by linarith), mul_comm]
      gcongr
      linarith

/-- `n √t = √(π/√6) n^{3/4}`, with `n^{3/4} = (n^{1/10})^{15/2}`. -/
private theorem natCast_mul_sqrt_saddle (hn : 0 < n) :
    n * √(saddle n) = √(π / √6) * tenthRoot n ^ (15 / 2 : ℝ) := by
  have hw := tenthRoot_pos hn
  have h52 : √(tenthRoot n ^ 5) = tenthRoot n ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    norm_num
  have hsum : tenthRoot n ^ (15 / 2 : ℝ) * tenthRoot n ^ (5 / 2 : ℝ) = n := by
    rw [← Real.rpow_add hw, ← tenthRoot_pow_ten n, ← Real.rpow_natCast]
    norm_num
  have h52pos : 0 < tenthRoot n ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hw _
  rw [saddle_eq, sqrt_natCast_eq_tenthRoot, Real.sqrt_div' _ (by positivity), h52]
  rw [← hsum]
  field_simp

/-- The tails are negligible with this bound: its ratio to `e^{π√(2n/3)}/(4√3 n)` tends to `0`,
by the modular transformation on the real axis, `P(e^{-t}) ≤ √(t/2π) e^{nt} P(e^{-2π})`. -/
theorem tendsto_concentrationBound_div :
    Tendsto (fun n ↦ concentrationBound n / (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n))) atTop
      (𝓝 0) := by
  set G := genFun (Real.exp (-(2 * π))) with hG
  set a := Real.exp (-π) * (6 * √6 / π ^ 3) / π ^ 2 with ha
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by positivity
  have hG0 : 0 < G := genFun_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  set K := 4 * √3 / √(2 * π) * G * √(π / √6) with hK
  have hlim : Tendsto (fun n ↦ K * (tenthRoot n ^ (15 / 2 : ℝ) * Real.exp (-a * tenthRoot n)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15 / 2) a ha0).comp
      tendsto_tenthRoot).const_mul K
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := genFun_pos (Real.exp_pos (-saddle n)).le
      (Real.exp_lt_one_iff.2 (by linarith [saddle_pos hn]))
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold concentrationBound
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := saddle_pos hn
  have htπ := saddle_le_pi hn
  -- `P(e^{-t}) ≤ √(t/2π) e^{nt} P(e^{-2π})`
  have hP : genFun (Real.exp (-saddle n)) ≤
      √(saddle n / (2 * π)) * Real.exp (n * saddle n) * G := by
    rw [genFun_exp_neg_real ht]
    have h1 : Real.exp (π ^ 2 / (6 * saddle n) - saddle n / 24) ≤ Real.exp (n * saddle n) := by
      gcongr
      have : π ^ 2 / (6 * saddle n) = n * saddle n := by
        rw [pi_sq_eq_saddle_mul_saddleN hn, saddleN]
        field_simp
      linarith [this, ht]
    have h2 : genFun (Real.exp (-(4 * π ^ 2 / saddle n))) ≤ G := by
      refine genFun_le_genFun (Real.exp_pos _).le ?_ (Real.exp_lt_one_iff.2 (by linarith))
      gcongr
      rw [le_div_iff₀ ht]
      nlinarith
    have h3 := genFun_pos (Real.exp_pos (-(4 * π ^ 2 / saddle n))).le
      (Real.exp_lt_one_iff.2 (by
        have : 0 < 4 * π ^ 2 / saddle n := by positivity
        linarith))
    gcongr
  -- `exp(-e^{-t} θ₀²/(π² t³)) ≤ exp(-a n^{1/10})`
  have hD : Real.exp (-(Real.exp (-saddle n) * centralAngle n ^ 2 / (π ^ 2 * saddle n ^ 3))) ≤
      Real.exp (-a * tenthRoot n) := by
    have hκ : Real.exp (-saddle n) * centralAngle n ^ 2 / (π ^ 2 * saddle n ^ 3) =
        Real.exp (-saddle n) * (6 * √6 * tenthRoot n / π ^ 3) / π ^ 2 := by
      rw [← centralAngle_sq_div hn]
      field_simp
    have hw := tenthRoot_pos hn
    have he : Real.exp (-π) ≤ Real.exp (-saddle n) := by gcongr
    apply Real.exp_le_exp.2
    rw [hκ, neg_mul, neg_le_neg_iff, ha,
      show Real.exp (-π) * (6 * √6 / π ^ 3) / π ^ 2 * tenthRoot n =
        Real.exp (-π) * (6 * √6 * tenthRoot n / π ^ 3) / π ^ 2 by ring]
    gcongr
  have hexp2 : Real.exp (π * √(2 * n / 3)) =
      Real.exp (n * saddle n) * Real.exp (n * saddle n) := by
    rw [← two_mul_saddleN, ← Real.exp_add, saddleN]
    ring_nf
  have hsq : (n : ℝ) * √(saddle n) = √(π / √6) * tenthRoot n ^ (15 / 2 : ℝ) :=
    natCast_mul_sqrt_saddle hn
  rw [hexp2]
  unfold concentrationBound
  have hsqrt : √(saddle n / (2 * π)) = √(saddle n) / √(2 * π) := Real.sqrt_div' _ (by positivity)
  calc genFun (Real.exp (-saddle n)) *
        Real.exp (-(Real.exp (-saddle n) * centralAngle n ^ 2 / (π ^ 2 * saddle n ^ 3))) *
        Real.exp (n * saddle n) /
        (Real.exp (n * saddle n) * Real.exp (n * saddle n) / (4 * √3 * n))
      ≤ √(saddle n / (2 * π)) * Real.exp (n * saddle n) * G * Real.exp (-a * tenthRoot n) *
          Real.exp (n * saddle n) /
          (Real.exp (n * saddle n) * Real.exp (n * saddle n) / (4 * √3 * n)) := by
        gcongr
    _ = K * (n * √(saddle n) * Real.exp (-a * tenthRoot n)) / √(π / √6) := by
        rw [hK, hsqrt]
        have : 0 < √(π / √6) := by positivity
        field_simp
    _ = K * (tenthRoot n ^ (15 / 2 : ℝ) * Real.exp (-a * tenthRoot n)) := by
        rw [hsq]
        have : 0 < √(π / √6) := by positivity
        field_simp

end Nat.HardyRamanujan
