module

public import IntegerPartitions.HardyRamanujan.Central

/-! # The tails of the saddle-point integral for `p(n)`

Off the central arc, `n^{-7/10} = θ₀ ≤ |θ| ≤ π`, the bound off the real axis
(`Nat.HardyRamanujan.norm_genFun_exp_le`, `Nat.HardyRamanujan.le_concentration`) gives

`|P(e^{-(t+iθ)}) e^{n(t+iθ)}| ≤ P(e^{-t}) exp(-e^{-t} θ₀²/(π² t³)) e^{nt}`,

and `θ₀²/t³ = 6√6 n^{1/10}/π³`. With the modular transformation on the real axis,
`P(e^{-t}) ≤ √(t/2π) e^{nt} P(e^{-2π})`, the tails are `O(n^{3/4} exp(-c n^{1/10}))` times
`e^{π√(2n/3)}/n`: exponentially small against the main term, as Flajolet and Sedgewick require
of the non-central region (Section VIII.6, (ii); Example VIII.7, (44)).

## Main statements

* `Nat.HardyRamanujan.norm_integral_tail_le`: the two tails are at most `π T_n` each.
* `Nat.HardyRamanujan.tendsto_tailBound_div`: `T_n / (e^{π√(2n/3)}/(4√3 n)) → 0`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6 and Example VIII.7.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace Nat.HardyRamanujan

/-- The bound `T_n = P(e^{-t}) exp(-e^{-t} θ₀²/(π² t³)) e^{nt}` on the integrand off the
central arc. -/
noncomputable def tailBound (n : ℕ) : ℝ :=
  genFun (Real.exp (-saddle n)) *
    Real.exp (-(Real.exp (-saddle n) * centralAngle n ^ 2 / (π ^ 2 * saddle n ^ 3))) *
    Real.exp (n * saddle n)

variable {n : ℕ}

theorem norm_circleIntegrand_le_tailBound (hn : 0 < n) {θ : ℝ} (h1 : centralAngle n ≤ |θ|)
    (h2 : |θ| ≤ π) :
    ‖genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤ tailBound n := by
  have ht := saddle_pos hn
  have hP := genFun_pos (Real.exp_pos (-saddle n)).le (Real.exp_lt_one_iff.2 (by linarith))
  rw [norm_mul, tailBound]
  have hexp : ‖cexp (n * (saddle n + θ * I))‖ = Real.exp (n * saddle n) := by
    rw [norm_exp]
    simp
  rw [hexp]
  refine mul_le_mul_of_nonneg_right ((norm_genFun_exp_le ht θ).trans ?_) (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hP.le
  exact le_concentration ht (centralAngle_pos hn) (centralAngle_le_saddle hn) h1 h2

theorem norm_integral_tail_le (hn : 0 < n) :
    ‖∫ θ in centralAngle n..π,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤ π * tailBound n ∧
      ‖∫ θ in -π..-centralAngle n,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))‖ ≤ π * tailBound n
      := by
  have hθπ : centralAngle n ≤ π := (centralAngle_le_saddle hn).trans (saddle_le_pi hn)
  have hθ0 := centralAngle_pos hn
  have hT : 0 ≤ tailBound n := by
    have := genFun_pos (Real.exp_pos (-saddle n)).le
      (Real.exp_lt_one_iff.2 (by linarith [saddle_pos hn]))
    unfold tailBound
    positivity
  constructor
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := tailBound n)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hθπ] at hθ
      have h0 : 0 ≤ θ := hθ0.le.trans hθ.1.le
      exact norm_circleIntegrand_le_tailBound hn (by rw [abs_of_nonneg h0]; exact hθ.1.le)
        (by rw [abs_of_nonneg h0]; exact hθ.2)
    · rw [abs_of_nonneg (by linarith), mul_comm]
      gcongr
      linarith
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := tailBound n)
      fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      have h0 : θ ≤ 0 := hθ.2.trans (by linarith)
      exact norm_circleIntegrand_le_tailBound hn (by rw [abs_of_nonpos h0]; linarith [hθ.2])
        (by rw [abs_of_nonpos h0]; linarith [hθ.1])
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

/-- `θ₀²/t³ = 6√6 n^{1/10}/π³`. -/
private theorem centralAngle_sq_div (hn : 0 < n) :
    centralAngle n ^ 2 / saddle n ^ 3 = 6 * √6 * tenthRoot n / π ^ 3 := by
  have hw := tenthRoot_pos hn
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [centralAngle_eq_tenthRoot, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have : (0 : ℝ) < √6 := by positivity
  field_simp
  linear_combination h6

/-- **The tails are negligible**: `T_n / (e^{π√(2n/3)}/(4√3 n)) → 0`. -/
theorem tendsto_tailBound_div :
    Tendsto (fun n ↦ tailBound n / (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n))) atTop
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
    unfold tailBound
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
  unfold tailBound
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
