module

public import IntegerPartitions.Basic
public import IntegerPartitions.HardyRamanujan.Modular
public import IntegerPartitions.HardyRamanujan.Tails
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The Hardy-Ramanujan asymptotic formula

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞` (Hardy and Ramanujan, 1918, formula (1.41)),
proved by the saddle-point method of Flajolet and Sedgewick (*Analytic Combinatorics*,
Section VIII.6, Example VIII.8):

* `HardyRamanujan/GenFun.lean`: Euler's product `P(q) = ∑ p(m) q^m = ∏_{k ≥ 1} (1 - q^k)⁻¹`
  on the unit disc;
* `HardyRamanujan/Modular.lean`: the modular transformation
  `P(e^{-z}) = √(z/2π) exp(π²/(6z) - z/24) P(e^{-4π²/z})`, from Dedekind's eta function;
* `HardyRamanujan/Circle.lean`: Cauchy's coefficient formula on the circle `|q| = e^{-t}`;
* `HardyRamanujan/Central.lean`: the central arc `|θ| ≤ n^{-7/10}`, `t = π/√(6n)`, where the
  integral tends to a Gaussian integral;
* `HardyRamanujan/Tails.lean`: the rest of the circle, where Flajolet and Sedgewick's bound from
  the modular transformation makes the integral negligible.

`HardyRamanujan/Concentration.lean` holds another bound off the central arc, which this proof
does not use.

## Main statements

* `Nat.hasSum_partitionNumber_mul_pow`: the generating function
  `∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹` for `0 ≤ x < 1`.
* `Nat.isEquivalent_tsum_partitionNumber_mul_exp`: its behaviour at `x = e^{-t}`, `t → 0+`:
  `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))`, from the modular transformation of Dedekind's eta
  function.
* `Nat.isEquivalent_partitionNumber`: the Hardy-Ramanujan formula.

## References

* G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math.
  Soc. (2) 17 (1918), 75-115.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6.
-/

@[expose] public section

open Filter Real Asymptotics Topology

namespace Nat

/-- The generating function of the partition numbers on `[0, 1)`:
`∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹` (Euler's product; Flajolet and Sedgewick, (61)). Mathlib's
identity of formal power series (`Nat.Partition.hasProd_powerSeriesMk_card_restricted`),
evaluated at `x` (`Nat.HardyRamanujan.hasProd_inv_one_sub_pow`). -/
theorem hasSum_partitionNumber_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m ↦ (partitionNumber m : ℝ) * x ^ m) (∏' k : ℕ, (1 - x ^ (k + 1))⁻¹) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  rw [(HardyRamanujan.hasProd_genFun hx).tprod_eq]
  exact HardyRamanujan.hasSum_genFun hx

/-- The generating function near `x = 1`: `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))` as
`t → 0+`. By the modular transformation (Flajolet and Sedgewick, (70); Hardy and Ramanujan,
(1.42)), the ratio of the two sides is `e^{-t/24} P(e^{-4π²/t})`, which tends to `1`. This is
Flajolet and Sedgewick's (67) up to `o(1)`. -/
theorem isEquivalent_tsum_partitionNumber_mul_exp :
    (fun t : ℝ ↦ ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t))) ~[𝓝[>] 0]
      fun t ↦ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t / 24)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun t : ℝ ↦ Real.exp (-t / 24) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(4 * π ^ 2 / t))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ 4 * π ^ 2 / t) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp this
  have hE := h1.mul (HardyRamanujan.tendsto_genFun_zero.comp h2)
  rw [mul_one] at hE
  refine isEquivalent_of_tendsto_one (hE.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsum : ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t)) =
      HardyRamanujan.genFun (Real.exp (-t)) := by
    simp only [HardyRamanujan.genFun, ← Real.exp_natCast_mul, mul_neg]
  have hsqrt : 0 < √(t / (2 * π)) := Real.sqrt_pos.2 (by positivity)
  simp only [Pi.div_apply, Function.comp_apply, hsum, HardyRamanujan.genFun_exp_neg_real ht,
    Real.exp_sub]
  field_simp
  rw [mul_right_comm, ← Real.exp_add]
  simp

/-- **The Hardy-Ramanujan formula**: `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`
(Hardy and Ramanujan, (1.41)).

The proof is the saddle-point method of Flajolet and Sedgewick, *Analytic Combinatorics*,
Section VIII.6, Example VIII.8 and Proposition VIII.6. Cauchy's coefficient formula
(`Nat.HardyRamanujan.integral_genFun_mul_exp`) writes `2π p(n)` as the integral of
`P(e^{-(t+iθ)}) e^{n(t+iθ)}` over `|θ| ≤ π`, where `t = π/√(6n)` is the approximate saddle point
of their (65). On the central arc `|θ| ≤ n^{-7/10}` the modular transformation (70) gives the
central approximation: the integral over the arc is `2√π e^{π√(2n/3)}/(4√3 n)` times an integral
in the scaled variable `u = θ √(n/t)` that tends to the Gaussian integral `√π`, by dominated
convergence (`Nat.HardyRamanujan.integral_central`,
`Nat.HardyRamanujan.tendsto_integral_centralIntegrand`): the tails of the Gaussian are completed
back. Off the central arc, Flajolet and Sedgewick's step (ii) bounds the integrand: the modular
transformation (70) relates `P(e^{-z})` to `P(z')`, `z' = e^{-4π²/z}`, and `|P(z')| ≤ P(|z'|)`
(`Nat.HardyRamanujan.norm_circleIntegrand_le_tailBound`), so that the integrand is exponentially
smaller there (`Nat.HardyRamanujan.tendsto_tailBound_div`).

Departure from the source: the circle has radius `e^{-π/√(6n)}`, the saddle point of the main
part `π²/(6t) + nt` of (67), instead of `1 - π/√(6n)`.

Completion of the source: Flajolet and Sedgewick write step (ii) out for `z → -1`, bounding
`P(|z'|)` by (68), and state that the extension to an arbitrary angle presents no major
difficulty. The extension is made at every angle with the upper half of their (63),
`log P(x) ≤ (π²/6) x/(1 - x)`, for `P(|z'|)` (`Nat.HardyRamanujan.norm_genFun_exp_le_modular`):
(68) is an asymptotic as `|z'| → 1`, while near the central arc `|z'|` tends to `0`. -/
theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) := by
  open HardyRamanujan HardyRamanujan.Modular Complex in
  set M : ℕ → ℝ := fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) with hM
  set F : ℕ → ℝ → ℂ := fun n θ ↦
    genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I)) with hF
  set J : ℕ → ℂ := fun n ↦ ∫ u in -centralRange n..centralRange n, centralIntegrand n u with hJ
  set B : ℕ → ℂ := fun n ↦
    (∫ θ in -π..-centralAngle n, F n θ) + ∫ θ in centralAngle n..π, F n θ with hB
  have hM0 {n : ℕ} (hn : 0 < n) : 0 < M n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hM]
    positivity
  have hsplit {n : ℕ} (hn : 0 < n) :
      ((partitionNumber n / M n : ℝ) : ℂ) = J n / √π + B n / (2 * π * M n) := by
    have ht := saddle_pos hn
    have hθπ : centralAngle n ≤ π := (centralAngle_le_saddle hn).trans (saddle_le_pi hn)
    have hq (θ : ℝ) : cexp (-(saddle n + θ * I)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Complex.norm_exp] using ht
    have hcont : Continuous (F n) := by
      simp only [hF]
      exact (continuousOn_genFun_ball.comp_continuous (by fun_prop) hq).mul (by fun_prop)
    have hint : ∫ θ in -π..π, F n θ = 2 * π * partitionNumber n := integral_genFun_mul_exp ht n
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -centralAngle n)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := -centralAngle n)
      (b := centralAngle n) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)] at hint
    have hc : ∫ θ in -centralAngle n..centralAngle n, F n θ = ((2 * √π * M n : ℝ) : ℂ) * J n := by
      rw [← centralScale_mul_sqrt_mul_exp hn]
      exact integral_central hn
    rw [hc] at hint
    have hMn := hM0 hn
    have hsπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hMc : (M n : ℂ) ≠ 0 := by exact_mod_cast hMn.ne'
    change _ = J n / √π + ((∫ θ in -π..-centralAngle n, F n θ) +
      ∫ θ in centralAngle n..π, F n θ) / (2 * π * M n)
    generalize (∫ θ in -π..-centralAngle n, F n θ) = A at hint ⊢
    generalize (∫ θ in centralAngle n..π, F n θ) = C at hint ⊢
    generalize J n = Jn at hint ⊢
    push_cast at hint ⊢
    generalize (M n : ℂ) = Mc at hint hMc ⊢
    field_simp
    linear_combination (-(√π : ℂ)) * hint + 2 * Mc * Jn * hsq
  have h1 : Tendsto (fun n ↦ J n / √π) atTop (𝓝 1) := by
    have hsπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    simpa [div_self hsπ] using tendsto_integral_centralIntegrand.div_const (√π : ℂ)
  have h2 : Tendsto (fun n ↦ B n / (2 * π * M n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_tailBound_div
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hr, hl⟩ := norm_integral_tail_le hn
    have hr' : ‖∫ θ in centralAngle n..π, F n θ‖ ≤ π * tailBound n := hr
    have hl' : ‖∫ θ in -π..-centralAngle n, F n θ‖ ≤ π * tailBound n := hl
    have hMn := hM0 hn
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
    exact this.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ (hsplit hn).symm)
  refine isEquivalent_of_tendsto_one ?_
  have := (Complex.continuous_re.tendsto _).comp h3
  simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at this
  exact this

end Nat
