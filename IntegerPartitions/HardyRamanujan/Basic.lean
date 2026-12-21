module

public import IntegerPartitions.Basic
public import IntegerPartitions.HardyRamanujan.Central
public import IntegerPartitions.HardyRamanujan.Tails
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The Hardy-Ramanujan asymptotic formula

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞` (Hardy and Ramanujan, 1918, formula (1.41)),
proved by the saddle-point method of Flajolet and Sedgewick (*Analytic Combinatorics*,
Section VIII.6, Example VIII.8 and Proposition VIII.6):

* `HardyRamanujan/GenFun.lean`: Euler's product `P(q) = ∑ p(m) q^m = ∏_{k ≥ 1} (1 - q^k)⁻¹`
  on the unit disc;
* `HardyRamanujan/LogGenFun.lean`: `L(t) = log P(e^{-t})`, its Mellin transform
  `Γ(s) ζ(s) ζ(s+1)` by the harmonic sum rule, and the inversion theorem;
* `HardyRamanujan/MellinExpansion.lean`: the expansion (67) of `L(t)` from the poles at
  `s = 1, 0, -1`, on every sector `|arg t| ≤ π/2 - δ`, and its form (68) in `1 - e^{-t}`;
* `HardyRamanujan/Circle.lean`: Cauchy's coefficient formula on the circle `|q| = e^{-t}`;
* `HardyRamanujan/Central.lean`: the circle `|q| = 1 - π/√(6n)` (their (65)) and its central arc
  `|θ| ≤ n^{-7/10}`, where (68) and the expansion of the exponent to second order in the angle
  `θ` reduce the integral to a Gaussian integral in `θ`;
* `HardyRamanujan/Tails.lean`: the rest of the circle, where Flajolet and Sedgewick's bound from
  the modular transformation (`HardyRamanujan/Modular.lean`, their (70)) makes the integral
  negligible.

Other proofs, which the proofs here do not use: `HardyRamanujan/ModularProof.lean`, of the two
asymptotic statements, with the modular transformation in place of (67);
`HardyRamanujan/LogVariable.lean`, of the Hardy-Ramanujan formula, with (67) in the variable
`t = -log q` in place of (68) on the central arc; and `HardyRamanujan/Concentration.lean`, of the
bound off the central arc.

## Main statements

* `Nat.hasSum_partitionNumber_mul_pow`: the generating function
  `∑ p(m) x^m = ∏_{k ≥ 1} (1 - x^k)⁻¹` for `0 ≤ x < 1`.
* `Nat.isEquivalent_tsum_partitionNumber_mul_exp`: its behaviour at `x = e^{-t}`, `t → 0+`:
  `∑ p(m) e^{-mt} ~ √(t/(2π)) exp(π²/(6t))`, Flajolet and Sedgewick's (67) at the leading order.
* `Nat.isEquivalent_partitionNumber`: the Hardy-Ramanujan formula.

## References

* G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math.
  Soc. (2) 17 (1918), 75-115.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6 and Appendix B.7.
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
`t → 0+`. This is Flajolet and Sedgewick's (67) at the leading order: the ratio of the two sides
is `exp(-t/24 + R(t))`, where the remainder `R(t)` of (67) is `O(t²)`
(`Nat.HardyRamanujan.exists_norm_mellinRemainder_le`). -/
theorem isEquivalent_tsum_partitionNumber_mul_exp :
    (fun t : ℝ ↦ ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t))) ~[𝓝[>] 0]
      fun t ↦ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  open HardyRamanujan Complex in
  obtain ⟨C, hC⟩ := exists_norm_mellinRemainder_le
  have hR : Tendsto (fun t : ℝ ↦ mellinRemainder t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun t : ℝ ↦ C * ‖(t : ℂ)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ ‖(t : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
      simpa using (this.pow 2).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hC t (by simpa using ht) (by simpa using ht.le)
  have hE : Tendsto (fun t : ℝ ↦ cexp (-(t : ℂ) / 24 + mellinRemainder t)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ -(t : ℂ) / 24) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_ofReal.neg.div_const 24).tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa using (h0.add hR).cexp
  have hre := (Complex.continuous_re.tendsto _).comp hE
  simp only [Function.comp_def, Complex.one_re] at hre
  refine isEquivalent_of_tendsto_one (hre.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsum : ∑' m : ℕ, (partitionNumber m : ℝ) * Real.exp (-(m * t)) =
      HardyRamanujan.genFun (Real.exp (-t)) := by
    simp only [HardyRamanujan.genFun, ← Real.exp_natCast_mul, mul_neg]
  have hc : ((HardyRamanujan.genFun (Real.exp (-t)) : ℝ) : ℂ) =
      ((√(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) : ℝ) : ℂ) *
        cexp (-(t : ℂ) / 24 + mellinRemainder t) := by
    rw [← genFun_ofReal, ofReal_exp, ofReal_neg, genFun_exp_neg_eq_exp (by simpa using ht)]
    rw [show (π : ℂ) ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24 +
        mellinRemainder t = ((π ^ 2 / (6 * t) : ℝ) : ℂ) +
          (Complex.log t - Complex.log (2 * π)) / 2 + (-(t : ℂ) / 24 + mellinRemainder t) by
        push_cast; ring, Complex.exp_add, Complex.exp_add, HardyRamanujan.cexp_half_log_sub ht,
      ← Complex.ofReal_exp]
    push_cast
    ring
  rw [Pi.div_apply, hsum]
  have hpos : (0 : ℝ) < √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  rw [eq_div_iff hpos.ne']
  have := congrArg Complex.re hc
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  rw [this]
  ring

/-- **The Hardy-Ramanujan formula**: `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`
(Hardy and Ramanujan, (1.41)).

The proof is the saddle-point method of Flajolet and Sedgewick, *Analytic Combinatorics*,
Section VIII.6, Example VIII.8 and Proposition VIII.6. Cauchy's coefficient formula
(`Nat.HardyRamanujan.integral_genFun_mul_exp`) writes `2π p(n)` as the integral of
`P(e^{-(t'+iθ)}) e^{n(t'+iθ)}` over `|θ| ≤ π`, on their circle `|q| = e^{-t'} = 1 - π/√(6n)`
(their (65)); at `-θ` the integrand is `r^{-n} P(re^{iθ}) e^{-inθ}`, `r = 1 - π/√(6n)`, that of
their (22). (i) On the central arc `|θ| ≤ n^{-7/10}`, their expansion (68) of `log P(z)` in
`w = 1 - z` (`Nat.HardyRamanujan.exists_norm_logGenFun_sub_le_one_sub_exp`), obtained from their
(67), proved by Mellin asymptotics on the sector `|arg t| ≤ π/4`, and the expansion of the
exponent to second order in `θ`, with a cubic error (`Nat.HardyRamanujan.norm_mainPart_sub_le`,
`Nat.HardyRamanujan.norm_centralError_le`), give the central approximation: the integral over the
arc is `e^{nt' + N - π²/12} √(t/2π)` times `∫ e^{-βθ²/2} e^{X(θ)} dθ` with `X(θ) → 0` uniformly
(`Nat.HardyRamanujan.integral_central`), the Gaussian integral in their variable `θ` is completed
to `√(2π/β)` (`Nat.HardyRamanujan.tendsto_integral_gaussian_div`), and the prefactor is asymptotic
to the main term (`Nat.HardyRamanujan.tendsto_centralPrefactor_div`): the integral over the arc
is asymptotic to `2π e^{π√(2n/3)}/(4√3 n)` (`Nat.HardyRamanujan.tendsto_integral_central_div`).
(ii) Off the central arc, the modular transformation (70) relates `P(e^{-z})` to `P(z')`,
`z' = e^{-4π²/z}`, and `|P(z')| ≤ P(|z'|)` (`Nat.HardyRamanujan.norm_integral_tail_le`), so that
the integrand is exponentially smaller there (`Nat.HardyRamanujan.tendsto_tailBound_div`).

Completions of the source. Flajolet and Sedgewick state that (67) extends to the sectors
`|arg t| ≤ π/2 - δ` because the Mellin inversion integral and the residue calculations extend
to complex `t`, with a pointer to their Appendix B.7 and to Flajolet, Gourdon and Dumas (1995);
here the inversion integral is taken for complex `t` through the Mellin transform `(1/t)^s L*(s)`
of `x ↦ L(xt)` (`Nat.HardyRamanujan.logGenFun_eq_integral`), and the shift of its line, past the
poles, uses the growth of `L*` along vertical lines, which Appendix B.7 assumes and which is
proved here from the functional equation of `ζ`, the decay of `Γ` and the Phragmén-Lindelöf
principle (`Nat.HardyRamanujan.exists_norm_twiceXiProd_le`). They call the analysis of the
central region "practically isomorphic" to that of `exp(z/(1 - z))` (Example VIII.7) without
writing it out; it is written out with the uniform version of their (25) that their method
requires. Their circle passes near the saddle point, not through it, so that the expansion of the
exponent has a linear term `-iNθ`, `N = π√(n/6)`, which is `O(n^{-1/5})` on the arc. Their display
before Proposition VIII.6 lacks the factor `1/√(2π)` of (68), which the computation keeps. They
write step (ii) out for `z → -1`, bounding `P(|z'|)` by (68), and state that the extension to an
arbitrary angle presents no major difficulty. The extension is made at every angle with the
upper half of their (63), `log P(x) ≤ (π²/6) x/(1 - x)`, for `P(|z'|)`
(`Nat.HardyRamanujan.norm_genFun_exp_le_modular`): (68) is an asymptotic as `|z'| → 1`, while
near the central arc `|z'|` tends to `0`. -/
theorem isEquivalent_partitionNumber :
    (fun m : ℕ ↦ (partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) := by
  open HardyRamanujan Complex in
  set M : ℕ → ℝ := fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) with hM
  set F : ℕ → ℝ → ℂ := fun n θ ↦
    genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I)) with hF
  set A : ℕ → ℂ := fun n ↦ ∫ θ in -centralAngle n..centralAngle n, F n θ with hA
  set B : ℕ → ℂ := fun n ↦
    (∫ θ in -π..-centralAngle n, F n θ) + ∫ θ in centralAngle n..π, F n θ with hB
  have hM0 {n : ℕ} (hn : 0 < n) : 0 < M n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hM]
    positivity
  have hsplit {n : ℕ} (hn : 7 ≤ n) :
      ((partitionNumber n / M n : ℝ) : ℂ) =
        A n / ((2 * π * M n : ℝ) : ℂ) + B n / ((2 * π * M n : ℝ) : ℂ) := by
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
    have hMn := hM0 (show 0 < n by omega)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hMc : (M n : ℂ) ≠ 0 := by exact_mod_cast hMn.ne'
    change _ = (∫ θ in -centralAngle n..centralAngle n, F n θ) / ((2 * π * M n : ℝ) : ℂ) +
      ((∫ θ in -π..-centralAngle n, F n θ) + ∫ θ in centralAngle n..π, F n θ) /
        ((2 * π * M n : ℝ) : ℂ)
    generalize (∫ θ in -π..-centralAngle n, F n θ) = L at hint ⊢
    generalize (∫ θ in -centralAngle n..centralAngle n, F n θ) = C at hint ⊢
    generalize (∫ θ in centralAngle n..π, F n θ) = R at hint ⊢
    push_cast at hint ⊢
    generalize (M n : ℂ) = Mc at hint hMc ⊢
    field_simp
    linear_combination -hint
  have h1 : Tendsto (fun n ↦ A n / ((2 * π * M n : ℝ) : ℂ)) atTop (𝓝 1) :=
    tendsto_integral_central_div
  have h2 : Tendsto (fun n ↦ B n / ((2 * π * M n : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_tailBound_div
    filter_upwards [eventually_ge_atTop 7] with n hn
    obtain ⟨hr, hl⟩ := norm_integral_tail_le hn
    have hr' : ‖∫ θ in centralAngle n..π, F n θ‖ ≤ π * tailBound n := hr
    have hl' : ‖∫ θ in -π..-centralAngle n, F n θ‖ ≤ π * tailBound n := hl
    have hMn := hM0 (show 0 < n by omega)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) hMn]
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

end Nat
