module

public import IntegerPartitions.HardyRamanujan.Circle
public import IntegerPartitions.HardyRamanujan.Modular
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The central arc of the saddle-point integral for `p(n)`

Flajolet and Sedgewick's saddle-point analysis of `p(n)` (Section VIII.6, Example VIII.8)
integrates `P(q) q^{-n-1}` over the circle `|q| = 1 - π/√(6n)` (their (65)). The circle here is
`|q| = e^{-t}`, `t = π/√(6n)`, the saddle point of `π²/(6t) + nt`, which is the main part of
`log P(e^{-t}) + nt` by their (67) (a departure recorded in `Nat.isEquivalent_partitionNumber`).
On the central arc `|θ| ≤ θ₀ = n^{-7/10}` (their choice, as in Example VIII.7), the modular
transformation (70) gives `P(e^{-z})` exactly. With `N = π²/(6t) = nt`, `θ = c u`, `c = t/√N`
and `s = u/√N`, so that `z = t + iθ = t(1 + is)`,

`P(e^{-z}) e^{nz} = √(t/2π) e^{2N} · √(1 + is) exp(-u²/(1 + is)) e^{-z/24} P(e^{-4π²/z})`,

since `π²/(6z) + nz = 2N - u²/(1 + is)`. As `n → ∞` the last factor tends to `e^{-u²}`, and
it is at most a constant times `e^{-u²/2}` on the central range `|u| ≤ U = θ₀/c`, where
`|s| ≤ θ₀/t ≤ 1`. By dominated convergence its integral over the central range tends to
`∫ e^{-u²} du = √π`: the Gaussian approximation of the central integral, with its tails
completed back.

## Main statements

* `Nat.HardyRamanujan.integral_central`: the central integral in the scaled variable.
* `Nat.HardyRamanujan.tendsto_integral_centralIntegrand`: its limit `√π`.
* `Nat.HardyRamanujan.centralScale_mul_sqrt_mul_exp`: the prefactor
  `c √(t/2π) e^{2N} = 2√π e^{π√(2n/3)}/(4√3 n)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8, and Example VIII.7.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan

/-- The saddle point `t = π/√(6n)`: the circle of integration is `|q| = e^{-t}`. -/
noncomputable def saddle (n : ℕ) : ℝ := π / √(6 * n)

/-- `N = nt`, which is `π²/(6t)` (`pi_sq_eq_saddle_mul_saddleN`). -/
noncomputable def saddleN (n : ℕ) : ℝ := n * saddle n

/-- The half-width `θ₀ = n^{-7/10}` of the central arc. -/
noncomputable def centralAngle (n : ℕ) : ℝ := (n : ℝ) ^ (-(7 / 10 : ℝ))

/-- The scale `c = t/√N` of the substitution `θ = c u`. -/
noncomputable def centralScale (n : ℕ) : ℝ := saddle n / √(saddleN n)

/-- The half-width `U = θ₀/c` of the central range in the variable `u`. -/
noncomputable def centralRange (n : ℕ) : ℝ := centralAngle n / centralScale n

/-- The point `z = t(1 + is)`, `s = u/√N`, of the circle at the angle `θ = c u`. -/
noncomputable def centralPoint (n : ℕ) (u : ℝ) : ℂ :=
  saddle n * (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))

/-- The central integrand in the variable `u`:
`√(1 + is) exp(-u²/(1 + is)) e^{-z/24} P(e^{-4π²/z})`, `s = u/√N`, `z = t(1 + is)`. -/
noncomputable def centralIntegrand (n : ℕ) (u : ℝ) : ℂ :=
  Complex.sqrt (1 + I * ((u / √(saddleN n) : ℝ) : ℂ)) *
    cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))) *
    (cexp (-centralPoint n u / 24) * genFun (cexp (-(4 * π ^ 2 / centralPoint n u))))

/-! ### The real parameters -/

section Parameters

variable {n : ℕ}

theorem saddle_pos (hn : 0 < n) : 0 < saddle n := by
  unfold saddle
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem saddle_sq (hn : 0 < n) : saddle n ^ 2 = π ^ 2 / (6 * n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [saddle, div_pow, Real.sq_sqrt (by positivity)]

theorem saddleN_pos (hn : 0 < n) : 0 < saddleN n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos this (saddle_pos hn)

/-- `π² = 6 t N`, that is `π²/(6t) = N = nt`. -/
theorem pi_sq_eq_saddle_mul_saddleN (hn : 0 < n) : π ^ 2 = 6 * saddle n * saddleN n := by
  have h := saddle_sq hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [saddleN]
  field_simp at h
  linarith

theorem saddle_eq (n : ℕ) : saddle n = π / √6 / √n := by
  rw [saddle, Real.sqrt_mul (by norm_num), div_div]

theorem saddleN_eq (n : ℕ) : saddleN n = π / √6 * √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [saddleN]
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [saddleN, saddle_eq]
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  field_simp
  linear_combination -h

theorem centralScale_pos (hn : 0 < n) : 0 < centralScale n :=
  _root_.div_pos (saddle_pos hn) (Real.sqrt_pos.2 (saddleN_pos hn))

theorem centralScale_mul_sqrt (hn : 0 < n) : centralScale n * √(saddleN n) = saddle n :=
  div_mul_cancel₀ _ (Real.sqrt_pos.2 (saddleN_pos hn)).ne'

theorem centralAngle_pos (hn : 0 < n) : 0 < centralAngle n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem centralRange_pos (hn : 0 < n) : 0 < centralRange n :=
  _root_.div_pos (centralAngle_pos hn) (centralScale_pos hn)

theorem centralScale_mul_centralRange (hn : 0 < n) :
    centralScale n * centralRange n = centralAngle n :=
  mul_div_cancel₀ _ (centralScale_pos hn).ne'

/-- `n^{1/10}`, in which the powers of `n` below are polynomial. -/
noncomputable def tenthRoot (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 10)

theorem tenthRoot_pos (hn : 0 < n) : 0 < tenthRoot n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem tenthRoot_nonneg (n : ℕ) : 0 ≤ tenthRoot n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem tenthRoot_pow_ten (n : ℕ) : tenthRoot n ^ 10 = n := by
  rw [tenthRoot, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem one_le_tenthRoot (hn : 0 < n) : 1 ≤ tenthRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem sqrt_natCast_eq_tenthRoot (n : ℕ) : √(n : ℝ) = tenthRoot n ^ 5 := by
  rw [← tenthRoot_pow_ten n, show tenthRoot n ^ 10 = (tenthRoot n ^ 5) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (tenthRoot_nonneg n) 5)]

theorem centralAngle_eq_tenthRoot (n : ℕ) : centralAngle n = (tenthRoot n ^ 7)⁻¹ := by
  rw [centralAngle, tenthRoot, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  norm_num

theorem tendsto_tenthRoot : Tendsto tenthRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- `θ₀ ≤ t`: the central arc lies within `|θ| ≤ t`. -/
theorem centralAngle_le_saddle (hn : 0 < n) : centralAngle n ≤ saddle n := by
  have hw := tenthRoot_pos hn
  have hw1 := one_le_tenthRoot hn
  rw [centralAngle_eq_tenthRoot n, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have h6 : √6 < π := by
    rw [Real.sqrt_lt' Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have h60 : 0 < √6 := by positivity
  rw [div_div, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have : tenthRoot n ^ 5 ≤ tenthRoot n ^ 7 := pow_le_pow_right₀ hw1 (by norm_num)
  nlinarith [pow_pos hw 5]

/-- `θ₀²/t³ = 6√6 n^{1/10}/π³`. -/
theorem centralAngle_sq_div (hn : 0 < n) :
    centralAngle n ^ 2 / saddle n ^ 3 = 6 * √6 * tenthRoot n / π ^ 3 := by
  have hw := tenthRoot_pos hn
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [centralAngle_eq_tenthRoot, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have : (0 : ℝ) < √6 := by positivity
  field_simp
  linear_combination h6

theorem saddle_le_pi (hn : 0 < n) : saddle n ≤ π := by
  rw [saddle]
  have h1 : (1 : ℝ) ≤ √(6 * n) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact _root_.div_le_self Real.pi_pos.le h1

theorem tendsto_saddle : Tendsto saddle atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h.inv_tendsto_atTop.const_mul (π / √6)
  rw [mul_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [saddle_eq, div_eq_mul_inv (π / √6)]
  rfl

theorem tendsto_saddleN : Tendsto saddleN atTop atTop := by
  have h : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact (h.const_mul_atTop (by positivity : (0 : ℝ) < π / √6)).congr fun n ↦ (saddleN_eq n).symm

/-- `U² = √6 n^{1/10}/π`. -/
theorem centralRange_sq (hn : 0 < n) : centralRange n ^ 2 = √6 * tenthRoot n / π := by
  have hw := tenthRoot_pos hn
  have hN := saddleN_pos hn
  rw [centralRange, centralScale, centralAngle_eq_tenthRoot n, div_div_eq_mul_div, div_pow, mul_pow,
    Real.sq_sqrt hN.le, saddleN_eq, saddle_eq, sqrt_natCast_eq_tenthRoot]
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h60 : 0 < √6 := by positivity
  field_simp

theorem tendsto_centralRange : Tendsto centralRange atTop atTop := by
  have h : Tendsto (fun n ↦ √(√6 * tenthRoot n / π)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (((tendsto_tenthRoot).const_mul_atTop (by positivity)).atTop_div_const
      Real.pi_pos)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← centralRange_sq hn, Real.sqrt_sq (centralRange_pos hn).le]

/-- On the central range, `s² = u²/N ≤ θ₀²/t² ≤ 1`. -/
theorem sq_div_saddleN_le_one (hn : 0 < n) {u : ℝ} (hu : |u| ≤ centralRange n) :
    (u / √(saddleN n)) ^ 2 ≤ 1 := by
  have hN := Real.sqrt_pos.2 (saddleN_pos hn)
  have hc := centralScale_pos hn
  rw [div_pow, div_le_one (by positivity), ← sq_abs u]
  have h1 : |u| ^ 2 ≤ centralRange n ^ 2 := by gcongr
  have h2 : centralRange n ≤ √(saddleN n) := by
    rw [centralRange, div_le_iff₀ hc, mul_comm, centralScale_mul_sqrt hn]
    exact centralAngle_le_saddle hn
  nlinarith [centralRange_pos hn]

/-- `2N = π√(2n/3)`. -/
theorem two_mul_saddleN (n : ℕ) : 2 * saddleN n = π * √(2 * n / 3) := by
  rw [saddleN_eq]
  have h2 : √(2 * (n : ℝ) / 3) = √2 / √3 * √n := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h2, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h20 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h20]

/-- `c √(t/2π) e^{2N} = 2√π e^{π√(2n/3)}/(4√3 n)`. -/
theorem centralScale_mul_sqrt_mul_exp (hn : 0 < n) :
    centralScale n * √(saddle n / (2 * π)) * Real.exp (2 * saddleN n) =
      2 * √π * (Real.exp (π * √(2 * n / 3)) / (4 * √3 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := saddle_pos hn
  have hN := saddleN_pos hn
  have hexp := two_mul_saddleN n
  have hlhs : 0 ≤ centralScale n * √(saddle n / (2 * π)) :=
    mul_nonneg (centralScale_pos hn).le (Real.sqrt_nonneg _)
  have hrhs : 0 ≤ 2 * √π / (4 * √3 * n) := by positivity
  have hkey : centralScale n * √(saddle n / (2 * π)) = 2 * √π / (4 * √3 * n) := by
    rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
    congr 1
    have e1 : (centralScale n * √(saddle n / (2 * π))) ^ 2 =
        saddle n ^ 2 / saddleN n * (saddle n / (2 * π)) := by
      rw [mul_pow, centralScale, div_pow, Real.sq_sqrt hN.le, Real.sq_sqrt (by positivity)]
    have e2 : (2 * √π / (4 * √3 * n)) ^ 2 = 4 * π / (48 * n ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [e1, e2, saddleN, saddle_sq hn]
    field_simp
    ring
  rw [hexp, hkey]
  ring

end Parameters

/-! ### The integrand -/

section Integrand

variable {n : ℕ}

/-- `Re(a/(1 + is)) = a/(1 + s²)` for real `a` and `s`. -/
private theorem re_ofReal_div_one_add_I_mul (a s : ℝ) :
    ((a : ℂ) / (1 + I * s)).re = a / (1 + s ^ 2) := by
  rw [div_re, normSq_apply]
  simp
  ring

private theorem centralPoint_ne_zero (hn : 0 < n) (u : ℝ) : centralPoint n u ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (saddle_pos hn).ne') (by simp [Complex.ext_iff])

private theorem centralPoint_re (u : ℝ) : (centralPoint n u).re = saddle n := by
  simp [centralPoint]

/-- `4π²/z = (4π²/t)/(1 + is)`, whose real part is `4π²/(t(1 + s²))`. -/
private theorem re_four_pi_sq_div_centralPoint (u : ℝ) :
    (4 * π ^ 2 / centralPoint n u).re =
      4 * π ^ 2 / saddle n / (1 + (u / √(saddleN n)) ^ 2) := by
  have h : 4 * (π : ℂ) ^ 2 / centralPoint n u =
      ((4 * π ^ 2 / saddle n : ℝ) : ℂ) / (1 + I * ((u / √(saddleN n) : ℝ) : ℂ)) := by
    rw [centralPoint, ← div_div]
    push_cast
    ring
  rw [h, re_ofReal_div_one_add_I_mul]

/-- `π²/(6z) - z/24 + nz = 2N - u²/(1 + iu/S) - z/24` for `z = t(1 + iu/S)`, when `π² = 6tN`,
`N = nt` and `S² = N`. -/
private theorem exponent_identity (t N S u p m : ℂ) (ht : t ≠ 0) (hS : S ≠ 0)
    (hp : p ^ 2 = 6 * t * N) (hNm : N = m * t) (hSN : S ^ 2 = N) (hA : 1 + I * (u / S) ≠ 0) :
    p ^ 2 / (6 * (t * (1 + I * (u / S)))) - t * (1 + I * (u / S)) / 24 +
        m * (t * (1 + I * (u / S))) =
      2 * N + -u ^ 2 / (1 + I * (u / S)) + -(t * (1 + I * (u / S))) / 24 := by
  have hA' : S + I * u ≠ 0 := by
    intro h
    apply hA
    field_simp
    linear_combination h
  field_simp
  ring_nf
  linear_combination 24 * S ^ 2 * hp -
    (288 * S * t * I * u + 144 * S ^ 2 * t + 144 * t * I ^ 2 * u ^ 2) * hNm +
    144 * t * u ^ 2 * N * I_sq + 144 * t * u ^ 2 * hSN

/-- **The central integrand**: at `θ = c u`,
`P(e^{-z}) e^{nz} = √(t/2π) e^{2N} · √(1 + is) exp(-u²/(1 + is)) e^{-z/24} P(e^{-4π²/z})`,
by the modular transformation and `π²/(6z) + nz = 2N - u²/(1 + is)`. -/
theorem genFun_mul_exp_centralScale (hn : 0 < n) (u : ℝ) :
    genFun (cexp (-(saddle n + (centralScale n * u : ℝ) * I))) *
        cexp (n * (saddle n + (centralScale n * u : ℝ) * I)) =
      ((√(saddle n / (2 * π)) * Real.exp (2 * saddleN n) : ℝ) : ℂ) * centralIntegrand n u := by
  have ht := saddle_pos hn
  have hN := saddleN_pos hn
  have hsN := Real.sqrt_pos.2 hN
  have hS : (√(saddleN n) : ℂ) ≠ 0 := by exact_mod_cast hsN.ne'
  have hz : (saddle n : ℂ) + (centralScale n * u : ℝ) * I = centralPoint n u := by
    rw [centralPoint, centralScale]
    push_cast
    field_simp
  have hre : 0 < (centralPoint n u).re := by rw [centralPoint_re]; exact ht
  rw [hz, genFun_exp_neg hre]
  have hsqrt : Complex.sqrt (centralPoint n u / (2 * π)) =
      √(saddle n / (2 * π)) * Complex.sqrt (1 + I * ((u / √(saddleN n) : ℝ) : ℂ)) := by
    have h : centralPoint n u / (2 * π) =
        ((saddle n / (2 * π) : ℝ) : ℂ) * (1 + I * ((u / √(saddleN n) : ℝ) : ℂ)) := by
      rw [centralPoint]
      push_cast
      ring
    rw [h, Complex.sqrt, Complex.sqrt, ofReal_mul_cpow (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    norm_num
  have hexp : cexp (π ^ 2 / (6 * centralPoint n u) - centralPoint n u / 24) *
      cexp (n * centralPoint n u) =
      cexp (2 * saddleN n) * cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))) *
        cexp (-centralPoint n u / 24) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hA : (1 : ℂ) + I * ((u / √(saddleN n) : ℝ) : ℂ) ≠ 0 := by simp [Complex.ext_iff]
    rw [centralPoint]
    push_cast at hA ⊢
    refine exponent_identity _ _ _ _ _ _ (by exact_mod_cast ht.ne') hS
      (by exact_mod_cast pi_sq_eq_saddle_mul_saddleN hn) (by rw [saddleN]; push_cast; ring)
      (by exact_mod_cast Real.sq_sqrt hN.le) hA
  rw [hsqrt, centralIntegrand]
  push_cast at hexp ⊢
  linear_combination (Complex.sqrt (1 + I * ((u : ℂ) / (√(saddleN n) : ℂ))) *
    genFun (cexp (-(4 * π ^ 2 / centralPoint n u))) * (√(saddle n / (2 * π)) : ℂ)) * hexp

end Integrand

/-! ### Dominated convergence -/

section Limit

variable {n : ℕ}

private theorem norm_sqrt_one_add_I_mul_le {s : ℝ} (hs : s ^ 2 ≤ 1) :
    ‖Complex.sqrt (1 + I * s)‖ ≤ 2 := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h : ‖(1 : ℂ) + I * s‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : |s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hs
    linarith
  calc √‖(1 : ℂ) + I * s‖ ≤ √4 := Real.sqrt_le_sqrt h
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem re_neg_sq_div (u s : ℝ) :
    (-(u : ℂ) ^ 2 / (1 + I * s)).re = -u ^ 2 / (1 + s ^ 2) := by
  rw [show -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_div_one_add_I_mul]

private theorem continuous_centralIntegrand (hn : 0 < n) : Continuous (centralIntegrand n) := by
  have ht := saddle_pos hn
  have hA : Continuous fun u : ℝ ↦ (1 : ℂ) + I * ((u / √(saddleN n) : ℝ) : ℂ) := by fun_prop
  have hA0 (u : ℝ) : (1 : ℂ) + I * ((u / √(saddleN n) : ℝ) : ℂ) ≠ 0 := by
    simp [Complex.ext_iff]
  have hz : Continuous (centralPoint n) := by unfold centralPoint; fun_prop
  have hsq : Continuous fun u : ℝ ↦ Complex.sqrt (1 + I * ((u / √(saddleN n) : ℝ) : ℂ)) :=
    continuous_iff_continuousAt.2 fun u ↦
      (continuousAt_sqrt (Or.inl (by simp))).comp hA.continuousAt
  have hq : Continuous fun u ↦ cexp (-(4 * π ^ 2 / centralPoint n u)) :=
    (continuous_const.div hz (centralPoint_ne_zero hn)).neg.cexp
  have hq1 (u : ℝ) : cexp (-(4 * π ^ 2 / centralPoint n u)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_exp, neg_re, re_four_pi_sq_div_centralPoint,
      Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  have hP : Continuous fun u ↦ genFun (cexp (-(4 * π ^ 2 / centralPoint n u))) :=
    continuousOn_genFun_ball.comp_continuous hq hq1
  have hG : Continuous fun u : ℝ ↦
      cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))) :=
    ((continuous_ofReal.pow 2).neg.div hA hA0).cexp
  have hE : Continuous fun u ↦ cexp (-centralPoint n u / 24) := (hz.neg.div_const 24).cexp
  exact (hsq.mul hG).mul (hE.mul hP)

/-- On the central range, `|√(1 + is) exp(-u²/(1 + is)) e^{-z/24} P(e^{-4π²/z})| ≤
2 P(e^{-2π}) e^{-u²/2}`. -/
private theorem norm_centralIntegrand_le (hn : 0 < n) {u : ℝ} (hu : |u| ≤ centralRange n) :
    ‖centralIntegrand n u‖ ≤ 2 * genFun (Real.exp (-(2 * π))) * Real.exp (-(1 / 2) * u ^ 2) := by
  have ht := saddle_pos hn
  have htπ := saddle_le_pi hn
  have hs := sq_div_saddleN_le_one hn hu
  set s := u / √(saddleN n) with hs_def
  have hq : ‖cexp (-(4 * π ^ 2 / centralPoint n u))‖ ≤ Real.exp (-(2 * π)) := by
    rw [norm_exp, neg_re, re_four_pi_sq_div_centralPoint]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    have hπ := Real.pi_pos
    have h1 : 2 * π * (1 + (u / √(saddleN n)) ^ 2) ≤ 4 * π := by nlinarith
    have h2 : 4 * π ≤ 4 * π ^ 2 / saddle n := by
      rw [le_div_iff₀ ht]
      nlinarith
    linarith
  have hq1 : ‖cexp (-(4 * π ^ 2 / centralPoint n u))‖ < 1 :=
    hq.trans_lt (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos]))
  have hP : ‖genFun (cexp (-(4 * π ^ 2 / centralPoint n u)))‖ ≤ genFun (Real.exp (-(2 * π))) :=
    (norm_genFun_le hq1).trans (genFun_le_genFun (norm_nonneg _) hq
      (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])))
  have hE : ‖cexp (-centralPoint n u / 24)‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff]
    have : (-centralPoint n u / 24).re = -saddle n / 24 := by
      rw [div_ofNat_re, neg_re, centralPoint_re]
    rw [this]
    linarith
  have hG : ‖cexp (-(u : ℂ) ^ 2 / (1 + I * s))‖ ≤ Real.exp (-(1 / 2) * u ^ 2) := by
    rw [norm_exp, re_neg_sq_div]
    apply Real.exp_le_exp.2
    have h2 : u ^ 2 / 2 ≤ u ^ 2 / (1 + s ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    rw [neg_div]
    linarith
  unfold centralIntegrand
  rw [← hs_def, norm_mul, norm_mul, norm_mul]
  have h1 := norm_sqrt_one_add_I_mul_le hs
  calc ‖Complex.sqrt (1 + I * s)‖ * ‖cexp (-(u : ℂ) ^ 2 / (1 + I * s))‖ *
        (‖cexp (-centralPoint n u / 24)‖ * ‖genFun (cexp (-(4 * π ^ 2 / centralPoint n u)))‖)
      ≤ 2 * Real.exp (-(1 / 2) * u ^ 2) * (1 * genFun (Real.exp (-(2 * π)))) := by
        gcongr
    _ = _ := by ring

/-- For each `u`, the central integrand tends to `e^{-u²}`. -/
private theorem tendsto_centralIntegrand (u : ℝ) :
    Tendsto (fun n ↦ centralIntegrand n u) atTop (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
  have hs : Tendsto (fun n ↦ u / √(saddleN n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_saddleN)
  have hsc : Tendsto (fun n ↦ ((u / √(saddleN n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp hs
  have hA : Tendsto (fun n ↦ (1 : ℂ) + I * ((u / √(saddleN n) : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hsc)
  have hsq : Tendsto (fun n ↦ Complex.sqrt (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))) atTop
      (𝓝 1) := by
    simpa only [Function.comp_def, Complex.sqrt_one] using
      ((continuousAt_sqrt (Or.inl (by simp))).tendsto).comp hA
  have hG : Tendsto (fun n ↦ cexp (-(u : ℂ) ^ 2 / (1 + I * ((u / √(saddleN n) : ℝ) : ℂ))))
      atTop (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
    have := ((tendsto_const_nhds (x := -(u : ℂ) ^ 2)).div hA one_ne_zero).cexp
    rw [div_one] at this
    exact this
  have hz : Tendsto (fun n ↦ centralPoint n u) atTop (𝓝 0) := by
    simpa only [centralPoint, Function.comp_def, ofReal_zero, zero_mul] using
      ((continuous_ofReal.tendsto 0).comp tendsto_saddle).mul hA
  have hE : Tendsto (fun n ↦ cexp (-centralPoint n u / 24)) atTop (𝓝 1) := by
    simpa only [neg_zero, zero_div, Complex.exp_zero] using (hz.neg.div_const 24).cexp
  have hinv : Tendsto (fun n ↦ 2 * π ^ 2 / saddle n) atTop atTop := by
    have h0 : Tendsto saddle atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_saddle, (eventually_gt_atTop 0).mono
        fun n hn ↦ saddle_pos hn⟩
    simpa [div_eq_mul_inv] using h0.inv_tendsto_nhdsGT_zero.const_mul_atTop
      (by positivity : (0 : ℝ) < 2 * π ^ 2)
  have hq : Tendsto (fun n ↦ cexp (-(4 * π ^ 2 / centralPoint n u))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv)
    filter_upwards [eventually_gt_atTop 0, hs.eventually (Metric.ball_mem_nhds 0 one_pos)]
      with n hn hsn
    rw [dist_zero_right, Real.norm_eq_abs] at hsn
    have hsn' : (u / √(saddleN n)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact hsn.le
    have ht := saddle_pos hn
    rw [norm_exp, neg_re, re_four_pi_sq_div_centralPoint, Function.comp_apply]
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, div_div, div_le_div_iff₀ ht (by positivity)]
    have hπ2 : 0 < π ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsn' (mul_pos hπ2 ht).le]
  have hP := tendsto_genFun_zero.comp hq
  have := (hsq.mul hG).mul (hE.mul hP)
  simpa [centralIntegrand] using this

/-- **The central integral tends to `√π`**: `∫_{-U}^{U} (...) du → ∫ e^{-u²} du`. -/
theorem tendsto_integral_centralIntegrand :
    Tendsto (fun n ↦ ∫ u in -centralRange n..centralRange n, centralIntegrand n u) atTop
      (𝓝 (√π : ℂ)) := by
  have hlim : ∫ u : ℝ, cexp (-(u : ℂ) ^ 2) = (√π : ℂ) := by
    have h : (fun u : ℝ ↦ cexp (-(u : ℂ) ^ 2)) = fun u ↦ ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := by
      ext u; push_cast; ring_nf
    rw [h, integral_complex_ofReal, integral_gaussian, div_one]
  rw [← hlim]
  have hcongr : ∀ᶠ n in atTop, ∫ u in -centralRange n..centralRange n, centralIntegrand n u =
      ∫ u, (Set.Ioc (-centralRange n) (centralRange n)).indicator (centralIntegrand n) u := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [intervalIntegral.integral_of_le (by linarith [centralRange_pos hn]),
      integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ 2 * genFun (Real.exp (-(2 * π))) * Real.exp (-(1 / 2) * u ^ 2)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (continuous_centralIntegrand hn).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc (-centralRange n) (centralRange n)
    · rw [Set.indicator_of_mem hu]
      exact norm_centralIntegrand_le hn (abs_le.2 ⟨hu.1.le, hu.2⟩)
    · rw [Set.indicator_of_notMem hu, norm_zero]
      have := genFun_pos (Real.exp_pos (-(2 * π))).le
        (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos]))
      positivity
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  · refine ae_of_all _ fun u ↦ (tendsto_centralIntegrand u).congr' ?_
    filter_upwards [tendsto_centralRange.eventually_gt_atTop |u|] with n hn
    rw [Set.indicator_of_mem]
    exact ⟨by linarith [neg_abs_le u], (le_abs_self u).trans hn.le⟩

/-- **The central integral** in the variable `u`: with `θ = c u`,
`∫_{-θ₀}^{θ₀} P(e^{-(t+iθ)}) e^{n(t+iθ)} dθ = c √(t/2π) e^{2N} ∫_{-U}^{U} (...) du`. -/
theorem integral_central (hn : 0 < n) :
    ∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I)) =
      ((centralScale n * √(saddle n / (2 * π)) * Real.exp (2 * saddleN n) : ℝ) : ℂ) *
        ∫ u in -centralRange n..centralRange n, centralIntegrand n u := by
  have hc := centralScale_pos hn
  have h := intervalIntegral.integral_comp_mul_left (a := -centralRange n) (b := centralRange n)
    (fun θ : ℝ ↦ genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I))) hc.ne'
  rw [mul_neg, centralScale_mul_centralRange hn] at h
  have h' : ∫ θ in -centralAngle n..centralAngle n,
        genFun (cexp (-(saddle n + θ * I))) * cexp (n * (saddle n + θ * I)) =
      centralScale n • ∫ u in -centralRange n..centralRange n,
        genFun (cexp (-(saddle n + (centralScale n * u : ℝ) * I))) *
          cexp (n * (saddle n + (centralScale n * u : ℝ) * I)) := by
    rw [h, smul_inv_smul₀ hc.ne']
  rw [h']
  simp only [genFun_mul_exp_centralScale hn, intervalIntegral.integral_const_mul]
  rw [Complex.real_smul]
  push_cast
  ring

end Limit

end Nat.HardyRamanujan
