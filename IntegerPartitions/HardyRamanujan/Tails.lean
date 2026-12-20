module

public import IntegerPartitions.HardyRamanujan.Modular
public import IntegerPartitions.HardyRamanujan.Parameters

/-! # The tails of the saddle-point integral for `p(n)`

Flajolet and Sedgewick bound `P` off the central arc by the modular transformation (70) (their
step (ii) of Example VIII.8): at `z = t + iθ`, `Re z = t > 0`,

`P(e^{-z}) = √(z/2π) exp(π²/(6z) - z/24) P(z')`, `z' = e^{-4π²/z}`,

and `|P(z')| ≤ P(|z'|)`, where `|z'| = e^{-A}`, `A = 4π²t/(t² + θ²)`. They write the case
`z → -1` out, bound `P(|z'|)` there by (68), and state that the extension to an arbitrary angle
presents no major difficulty. The extension is made here at every angle with the upper half of
their (63), `log P(x) ≤ (π²/6) x/(1 - x)` (`Nat.HardyRamanujan.genFun_le_exp`), in place of (68),
which is an asymptotic as `|z'| → 1` while `|z'|` tends to `0` near the central arc:
`log P(e^{-A}) ≤ (π²/6)/(e^A - 1) ≤ π²/(6A)`. On a circle `|q| = e^{-t}`, `0 < t ≤ π`, with
`N = π²/(6t)`, `s = t² + θ²` and `0 < θ₀ ≤ min(t, |θ|)`, `|θ| ≤ π`, this gives

`|P(e^{-z}) e^{nz}| ≤ exp(N t²/s + s/(24t) + nt) ≤ exp(N - π²θ₀²/(24t³) + t/12 + nt)`,

the deficit against `e^{N + nt}` being at least `N θ₀²/(2t²)` for `|θ| ≤ t` and `N/2` for
`|θ| ≥ t`. On Flajolet and Sedgewick's circle, `e^{-t'} = 1 - π/√(6n)`, `N₁ = π²/(6t')`, the main
term is `e^{π√(2n/3)}/n` up to a constant, `N₁ + nt'` exceeds `π√(2n/3)` by at most `π²/2`,
`t' ≤ 2π/√(6n)` and `θ₀²/(π/√(6n))³ = 6√6 n^{1/10}/π³` for `θ₀ = n^{-7/10}`: the tails are
`O(n exp(-c n^{1/10}))` times `e^{π√(2n/3)}/n`, negligible against the main term, as Flajolet and
Sedgewick require of the non-central region.

## Main statements

* `Nat.HardyRamanujan.norm_genFun_exp_le_modular`: the bound on `|P|` off the real axis from
  (70).
* `Nat.HardyRamanujan.norm_integral_tail_le_exp`: the two tails on the circle `|q| = e^{-t}`.
* `Nat.HardyRamanujan.norm_integral_tail_le`: on Flajolet and Sedgewick's circle, the two tails
  are at most `π T_n` each.
* `Nat.HardyRamanujan.tendsto_tailBound_div`: `T_n / (e^{π√(2n/3)}/(4√3 n)) → 0`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, (63), (65), (70) and Example VIII.8, (ii).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace Nat.HardyRamanujan

/-- `|√w| = √|w|`. -/
theorem norm_sqrt (w : ℂ) : ‖Complex.sqrt w‖ = √‖w‖ := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, norm_cpow_inv_nat,
    Real.sqrt_eq_rpow]
  norm_num

/-- **Flajolet and Sedgewick's bound off the real axis**, from the modular transformation (70):
at `z = t + iθ`, `t > 0`, with `s = t² + θ²`,
`|P(e^{-z})| ≤ √(√s/(2π)) exp(π²t/(6s) - t/24 + s/(24t))`. By (70),
`P(e^{-z}) = √(z/2π) exp(π²/(6z) - z/24) P(z')` with `|z'| = e^{-A}`, `A = 4π²t/s`; then
`|P(z')| ≤ P(|z'|)`, and the upper half of (63) gives
`log P(e^{-A}) ≤ (π²/6)/(e^A - 1) ≤ π²/(6A) = s/(24t)`. -/
theorem norm_genFun_exp_le_modular {t θ : ℝ} (ht : 0 < t) :
    ‖genFun (cexp (-(t + θ * I)))‖ ≤
      √(√(t ^ 2 + θ ^ 2) / (2 * π)) *
        Real.exp (π ^ 2 * t / (6 * (t ^ 2 + θ ^ 2)) - t / 24 + (t ^ 2 + θ ^ 2) / (24 * t)) := by
  set z : ℂ := t + θ * I with hz
  have hzre : z.re = t := by simp [hz]
  have hzim : z.im = θ := by simp [hz]
  have hs : 0 < t ^ 2 + θ ^ 2 := by positivity
  have hnormsq : normSq z = t ^ 2 + θ ^ 2 := by rw [normSq_apply, hzre, hzim]; ring
  have hnorm : ‖z‖ = √(t ^ 2 + θ ^ 2) := by rw [← hnormsq, Complex.norm_def]
  have hπ := Real.pi_pos
  rw [genFun_exp_neg (by rw [hzre]; exact ht), norm_mul, norm_mul]
  have h1 : ‖Complex.sqrt (z / (2 * π))‖ = √(√(t ^ 2 + θ ^ 2) / (2 * π)) := by
    rw [norm_sqrt, norm_div, hnorm, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hπ.le]
  have hπre : ((π : ℂ) ^ 2).re = π ^ 2 := by rw [← ofReal_pow, ofReal_re]
  have hπim : ((π : ℂ) ^ 2).im = 0 := by rw [← ofReal_pow, ofReal_im]
  have h2 : ‖cexp (π ^ 2 / (6 * z) - z / 24)‖ =
      Real.exp (π ^ 2 * t / (6 * (t ^ 2 + θ ^ 2)) - t / 24) := by
    rw [Complex.norm_exp]
    congr 1
    simp [div_re, normSq_apply, hz, hπre, hπim]
    field_simp
  set A := 4 * π ^ 2 * t / (t ^ 2 + θ ^ 2) with hA
  have hA0 : 0 < A := by positivity
  have h3 : ‖cexp (-(4 * π ^ 2 / z))‖ = Real.exp (-A) := by
    rw [Complex.norm_exp]
    congr 1
    simp [div_re, normSq_apply, hz, hA, hπre, hπim]
    field_simp
  have hx1 : Real.exp (-A) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h4 : ‖genFun (cexp (-(4 * π ^ 2 / z)))‖ ≤ Real.exp ((t ^ 2 + θ ^ 2) / (24 * t)) := by
    refine (norm_genFun_le (by rw [h3]; exact hx1)).trans ?_
    rw [h3]
    refine (genFun_le_exp (Real.exp_pos _).le hx1).trans (Real.exp_le_exp.2 ?_)
    have hle : Real.exp (-A) / (1 - Real.exp (-A)) ≤ 1 / A := by
      rw [div_le_div_iff₀ (by linarith) hA0, one_mul]
      have h := Real.add_one_le_exp A
      have hxe : Real.exp (-A) * Real.exp A = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-A)]
    calc π ^ 2 / 6 * (Real.exp (-A) / (1 - Real.exp (-A))) ≤ π ^ 2 / 6 * (1 / A) := by gcongr
      _ = (t ^ 2 + θ ^ 2) / (24 * t) := by rw [hA]; field_simp; ring
  rw [h1, h2, Real.exp_add, ← mul_assoc]
  gcongr

/-- The exponent of the bound off the central arc: for `θ₀ ≤ |θ| ≤ π`, `0 < θ₀ ≤ t` and
`π² = 6tN`, `π²t/(6s) + s/(24t) + N ≤ 2N - π²θ₀²/(24t³) + t/12`, `s = t² + θ²`. For `|θ| ≤ t`,
`s ≤ 2t²` and `θ² ≥ θ₀²`; for `|θ| ≥ t`, `s ≤ 2θ²` and `s ≤ t² + π²`. -/
theorem exponent_le {t N θ₀ θ : ℝ} (ht : 0 < t) (hN : 0 < N) (hπN : π ^ 2 = 6 * t * N)
    (hθ₀t : θ₀ ≤ t) (hθ₀ : 0 < θ₀) (h1 : θ₀ ≤ |θ|) (h2 : |θ| ≤ π) :
    π ^ 2 * t / (6 * (t ^ 2 + θ ^ 2)) + (t ^ 2 + θ ^ 2) / (24 * t) + N ≤
      2 * N - π ^ 2 * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 := by
  set s := t ^ 2 + θ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hθ0 : θ₀ ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ hθ₀.le h1 2
  have hθπ : θ ^ 2 ≤ π ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) h2 2
  have hθ₀t2 : θ₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hθ₀.le hθ₀t 2
  rw [hπN]
  have key : t * s ^ 2 ≤ 24 * t ^ 2 * N * θ ^ 2 - 6 * s * N * θ₀ ^ 2 + 2 * t ^ 3 * s := by
    rcases le_total (θ ^ 2) (t ^ 2) with hc | hc
    · have hs2 : s ≤ 2 * t ^ 2 := by rw [hs]; linarith
      have k1 : t * s ^ 2 ≤ 2 * t ^ 3 * s := by
        have := mul_le_mul_of_nonneg_left hs2 (mul_pos ht hs0).le
        linarith [show t * s * (2 * t ^ 2) = 2 * t ^ 3 * s by ring,
          show t * s * s = t * s ^ 2 by ring]
      have a1 : 6 * s * N * θ₀ ^ 2 ≤ 6 * (2 * t ^ 2) * N * θ₀ ^ 2 := by gcongr
      have a2 : 6 * (2 * t ^ 2) * N * θ₀ ^ 2 ≤ 6 * (2 * t ^ 2) * N * θ ^ 2 := by gcongr
      have a3 : 0 ≤ t ^ 2 * N * θ ^ 2 := by positivity
      linarith
    · have hs2 : s ≤ 2 * θ ^ 2 := by rw [hs]; linarith
      have hs3 : s ≤ t ^ 2 + 6 * t * N := by rw [hs]; linarith
      have k1 : t * s ^ 2 ≤ t * s * (t ^ 2 + 6 * t * N) := by
        have := mul_le_mul_of_nonneg_left hs3 (mul_pos ht hs0).le; nlinarith
      have k2 : 12 * t ^ 2 * N * s ≤ 24 * t ^ 2 * N * θ ^ 2 := by
        nlinarith [mul_pos (mul_pos ht ht) hN]
      have k3 : 6 * s * N * θ₀ ^ 2 ≤ 6 * s * N * t ^ 2 := by nlinarith [mul_pos hs0 hN]
      nlinarith [mul_pos (pow_pos ht 3) hs0]
  rw [← sub_nonneg]
  have e : 2 * N - 6 * t * N * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 -
      (6 * t * N * t / (6 * s) + s / (24 * t) + N) =
      (24 * t ^ 2 * N * θ ^ 2 - 6 * s * N * θ₀ ^ 2 + 2 * t ^ 3 * s - t * s ^ 2) /
        (24 * t ^ 2 * s) := by
    rw [hs]; field_simp; ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

variable {n : ℕ}

/-- **The bound off the central arc** (Flajolet and Sedgewick, Example VIII.8, (ii)) on the circle
`|q| = e^{-t}`, `0 < t ≤ π`: for `0 < θ₀ ≤ t` and `θ₀ ≤ |θ| ≤ π`,
`|P(e^{-(t+iθ)}) e^{n(t+iθ)}| ≤ exp(π²/(6t) - π²θ₀²/(24t³) + t/12 + nt)`, from
`norm_genFun_exp_le_modular`, with `√(√s/(2π)) ≤ 1` and `e^{-t/24} ≤ 1`, and `exponent_le`. -/
theorem norm_circleIntegrand_le_exp {t θ₀ θ : ℝ} (ht : 0 < t) (htπ : t ≤ π) (hθ₀ : 0 < θ₀)
    (hθ₀t : θ₀ ≤ t) (h1 : θ₀ ≤ |θ|) (h2 : |θ| ≤ π) :
    ‖genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I))‖ ≤
      Real.exp (π ^ 2 / (6 * t) - π ^ 2 * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 + n * t) := by
  have hπ := Real.pi_pos
  rw [norm_mul]
  have hexp : ‖cexp (n * (t + θ * I))‖ = Real.exp (n * t) := by
    rw [norm_exp]
    simp
  rw [hexp]
  set s := t ^ 2 + θ ^ 2 with hs
  have hθπ : θ ^ 2 ≤ π ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) h2 2
  have hsq : √(√s / (2 * π)) ≤ 1 := by
    have hs4 : √s ≤ 2 * π := by
      rw [Real.sqrt_le_left (by positivity)]
      have := pow_le_pow_left₀ ht.le htπ 2
      nlinarith
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).2 hs4)
  have hN : π ^ 2 = 6 * t * (π ^ 2 / (6 * t)) := by field_simp
  have hE := exponent_le ht (by positivity) hN hθ₀t hθ₀ h1 h2
  calc ‖genFun (cexp (-(t + θ * I)))‖ * Real.exp (n * t)
      ≤ (√(√s / (2 * π)) * Real.exp (π ^ 2 * t / (6 * s) - t / 24 + s / (24 * t))) *
          Real.exp (n * t) := by
        gcongr
        exact norm_genFun_exp_le_modular ht
    _ ≤ (1 * Real.exp (π ^ 2 * t / (6 * s) + s / (24 * t))) * Real.exp (n * t) := by
        gcongr
        linarith
    _ = Real.exp (π ^ 2 * t / (6 * s) + s / (24 * t) + n * t) := by
        rw [one_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The two tails `θ₀ ≤ |θ| ≤ π` of the integral over the circle `|q| = e^{-t}` are at most
`π exp(π²/(6t) - π²θ₀²/(24t³) + t/12 + nt)` each. -/
theorem norm_integral_tail_le_exp {t θ₀ : ℝ} (ht : 0 < t) (htπ : t ≤ π) (hθ₀ : 0 < θ₀)
    (hθ₀t : θ₀ ≤ t) :
    ‖∫ θ in θ₀..π, genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I))‖ ≤
        π * Real.exp (π ^ 2 / (6 * t) - π ^ 2 * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 + n * t) ∧
      ‖∫ θ in -π..-θ₀, genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I))‖ ≤
        π * Real.exp (π ^ 2 / (6 * t) - π ^ 2 * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 + n * t) := by
  have hθπ : θ₀ ≤ π := hθ₀t.trans htπ
  set T := Real.exp (π ^ 2 / (6 * t) - π ^ 2 * θ₀ ^ 2 / (24 * t ^ 3) + t / 12 + n * t)
  have hT : 0 ≤ T := (Real.exp_pos _).le
  constructor
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := T)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hθπ] at hθ
      have h0 : 0 ≤ θ := hθ₀.le.trans hθ.1.le
      exact norm_circleIntegrand_le_exp ht htπ hθ₀ hθ₀t (by rw [abs_of_nonneg h0]; exact hθ.1.le)
        (by rw [abs_of_nonneg h0]; exact hθ.2)
    · rw [abs_of_nonneg (by linarith), mul_comm]
      gcongr
      linarith
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := T)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      have h0 : θ ≤ 0 := hθ.2.trans (by linarith)
      exact norm_circleIntegrand_le_exp ht htπ hθ₀ hθ₀t
        (by rw [abs_of_nonpos h0]; linarith [hθ.2]) (by rw [abs_of_nonpos h0]; linarith [hθ.1])
    · rw [abs_of_nonneg (by linarith), mul_comm]
      gcongr
      linarith

/-- The bound `T_n = exp(N₁ - π²θ₀²/(24t'³) + t'/12 + nt')` on the integrand off the central arc
of Flajolet and Sedgewick's circle `|q| = e^{-t'} = 1 - π/√(6n)`, `N₁ = π²/(6t')`. -/
noncomputable def tailBound (n : ℕ) : ℝ :=
  Real.exp (π ^ 2 / (6 * circleExp n) - π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3) +
    circleExp n / 12 + n * circleExp n)

/-- **The tails on Flajolet and Sedgewick's circle** are at most `π T_n` each. -/
theorem norm_integral_tail_le (hn : 7 ≤ n) :
    ‖∫ θ in centralAngle n..π,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I))‖ ≤
        π * tailBound n ∧
      ‖∫ θ in -π..-centralAngle n,
        genFun (cexp (-(circleExp n + θ * I))) * cexp (n * (circleExp n + θ * I))‖ ≤
        π * tailBound n :=
  norm_integral_tail_le_exp (circleExp_pos hn) ((circleExp_le_one hn).trans
    (by linarith [Real.pi_gt_three])) (centralAngle_pos (by omega)) (centralAngle_le_circleExp hn)

/-- **The tails are negligible**: `T_n / (e^{π√(2n/3)}/(4√3 n)) → 0`. The ratio is
`4√3 n e^{N₁ + nt' - 2N} e^{t'/12} exp(-π²θ₀²/(24t'³))`, where `N₁ + nt' - 2N ≤ π² t ≤ π²/2`,
`t' ≤ 2t` and `π²θ₀²/(24t³) = (√6/(4π)) n^{1/10}`. -/
theorem tendsto_tailBound_div :
    Tendsto (fun n ↦ tailBound n / (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n))) atTop
      (𝓝 0) := by
  set a := √6 / (4 * π) / 8 with ha
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by positivity
  set K := 4 * √3 * Real.exp (π ^ 2 / 2 + 1 / 12) with hK
  have hlim : Tendsto (fun n ↦ K * (tenthRoot n ^ (10 : ℝ) * Real.exp (-a * tenthRoot n)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 a ha0).comp
      tendsto_tenthRoot).const_mul K
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold tailBound
    positivity
  filter_upwards [eventually_ge_atTop 7] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := saddle_pos (n := n) (by omega)
  have hth := saddle_le_half hn
  have hc := circleExp_pos hn
  have hc1 := circleExp_le_one hn
  have hc2 : circleExp n ≤ 2 * saddle n := by
    have := circleExp_le hn; nlinarith
  have hw := tenthRoot_pos (n := n) (by omega)
  have hκ : π ^ 2 * centralAngle n ^ 2 / (24 * saddle n ^ 3) = 8 * a * tenthRoot n := by
    have h := centralAngle_sq_div (n := n) (by omega)
    rw [show π ^ 2 * centralAngle n ^ 2 / (24 * saddle n ^ 3) =
      π ^ 2 / 24 * (centralAngle n ^ 2 / saddle n ^ 3) by ring, h, ha]
    field_simp
    ring
  have hX : a * tenthRoot n ≤ π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3) := by
    have h3 : circleExp n ^ 3 ≤ 8 * saddle n ^ 3 := by
      have := pow_le_pow_left₀ hc.le hc2 3; nlinarith
    have h8 : a * tenthRoot n = π ^ 2 * centralAngle n ^ 2 / (24 * (8 * saddle n ^ 3)) := by
      rw [show π ^ 2 * centralAngle n ^ 2 / (24 * (8 * saddle n ^ 3)) =
        π ^ 2 * centralAngle n ^ 2 / (24 * saddle n ^ 3) / 8 by field_simp, hκ]
      ring
    rw [h8]
    gcongr
  have hN := (circleN_add_sub_le hn).2
  have hN' : circleN n + n * circleExp n - 2 * saddleN n ≤ π ^ 2 / 2 := by
    have : π ^ 2 * saddle n ≤ π ^ 2 / 2 := by nlinarith [sq_nonneg π]
    linarith
  have hn10 : tenthRoot n ^ (10 : ℝ) = n := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, tenthRoot_pow_ten]
  have hexp2 : Real.exp (π * √(2 * n / 3)) = Real.exp (2 * saddleN n) := by
    rw [two_mul_saddleN]
  rw [hexp2, hn10]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hkey : tailBound n / (Real.exp (2 * saddleN n) / (4 * √3 * n)) =
      4 * √3 * n * Real.exp ((circleN n + n * circleExp n - 2 * saddleN n) + circleExp n / 12 -
        π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3)) := by
    rw [tailBound, show π ^ 2 / (6 * circleExp n) = circleN n from rfl]
    rw [show circleN n - π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3) + circleExp n / 12 +
        n * circleExp n = 2 * saddleN n + ((circleN n + n * circleExp n - 2 * saddleN n) +
        circleExp n / 12 - π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3)) by ring,
      Real.exp_add]
    field_simp
  rw [hkey]
  calc 4 * √3 * n * Real.exp ((circleN n + n * circleExp n - 2 * saddleN n) + circleExp n / 12 -
        π ^ 2 * centralAngle n ^ 2 / (24 * circleExp n ^ 3))
      ≤ 4 * √3 * n * Real.exp (π ^ 2 / 2 + 1 / 12 + -a * tenthRoot n) := by
        gcongr
        linarith
    _ = K * (n * Real.exp (-a * tenthRoot n)) := by
        rw [hK, Real.exp_add]; ring

end Nat.HardyRamanujan
