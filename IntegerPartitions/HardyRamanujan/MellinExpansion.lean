module

public import IntegerPartitions.Analysis.MellinBound
public import IntegerPartitions.Analysis.Rectangle
public import IntegerPartitions.HardyRamanujan.LogGenFun
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # The expansion of `log P(e^{-t})` by Mellin asymptotics

Flajolet and Sedgewick's (67),

`L(t) = log P(e^{-t}) = π²/(6t) + ½ log t - log √(2π) - t/24 + O(t²)`,

from the poles of `L*(s) = Γ(s) ζ(s) ζ(s+1)` at `s = 1, 0, -1`, its extension to the sectors
`|arg t| ≤ π/2 - δ`, and their (68), the same expansion in `w = 1 - e^{-t}` (their Example VIII.8
(i), with Appendix B.7 and p. 248).

* The continuation of `L*`. With `Λ` the completed zeta function, `E(s) = s(s-1)Λ(s)` (twice
  Riemann's `ξ`) is entire with `E(1-s) = E(s)`, and `Γ(s) = Γℝ(s) Γℝ(s+1) (2π)^s/2` gives
  `L*(s) = (2π)^s E(s) E(s+1) / (2 (s-1) s² (s+1))`: the right side is meromorphic on `ℂ`, with
  the poles of p. 248, simple at `1` and `-1` and double at `0`.
* Growth on vertical lines (Appendix B.7: the continuation "does not grow too fast along vertical
  lines"): `F(s) = E(s) E(s+1)` is even, and on the line `Re s = 2` it is at most
  `8 (1+|y|)⁶ e^{-π|y|/2}`, by the decay of `Γ`; on `Re s = -2` too, as `F` is even; and inside the
  strip `|Re s| ≤ 2` a constant times this, by the Phragmén-Lindelöf principle applied to
  `F(s) cos(πs/2)/(s+3)⁶`, with the a priori bound from `Λ₀` bounded on vertical strips.
* Residues (the dictionary (48)): for `Re t > 0`, the integral of `t^{-s} L*(s)` around the
  rectangle `[-2, 2] × [-T, T]` is `2πi` times `π²/(6t) + ½ (log t - log 2π) - t/24`, by
  partial fractions and Cauchy's formula on a rectangle. The residue at the double pole `0` comes
  from `F(0) = 1` and `F'(0) = 0` (`F` is even), and those at `±1` from `F(±1) = E(1) E(2) = π/3`.
  As `T → ∞` the horizontal sides vanish, since `|t^{-s}| ≤ |t|^{-Re s} e^{|arg t| |Im s|}` and
  `|arg t| < π/2`.
* The inversion integral on `Re s = 2` (`Nat.HardyRamanujan.logGenFun_eq_integral`), for every `t`
  with `Re t > 0`, is then the sum of the residues and of the integral on `Re s = -2`, which is at
  most `C_δ |t|²` for `|arg t| ≤ π/2 - δ`: the inversion integral and the residue calculation
  extend to the complex `t` of the sector, as Flajolet and Sedgewick state.
* (68) follows from (67) with `w = t - t²/2 + O(t³)`.

## Main statements

* `Nat.HardyRamanujan.Gamma_mul_riemannZeta_mul_riemannZeta`: the continuation of `L*`.
* `Nat.HardyRamanujan.exists_norm_twiceXiProd_le`: the growth of `E(s) E(s+1)` in the strip.
* `Nat.HardyRamanujan.logGenFun_eq_add_integral`: `L(t)` as the residues plus the integral on the
  line `Re s = -2`, for `Re t > 0`.
* `Nat.HardyRamanujan.norm_logGenFun_sub_le`: Flajolet and Sedgewick's (67) on the sector
  `|arg t| ≤ π/2 - δ`, with the error `C_δ |t|²`;
  `Nat.HardyRamanujan.exists_norm_mellinRemainder_le` is the case `|Im t| ≤ Re t`.
* `Nat.HardyRamanujan.exists_norm_logGenFun_sub_le_one_sub_exp`: their (68).

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8 (i), (67), (68), p. 248, and Appendix B.7, (47)-(48).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set
open scoped Real Interval

namespace Nat.HardyRamanujan

/-- `E(s) = s(s-1)Λ(s) = s(s-1)Λ₀(s) + 1`, twice Riemann's `ξ`, from Mathlib's
`completedRiemannZeta₀`; Mathlib has no `ξ`. -/
noncomputable def twiceXi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

/-- `F(s) = E(s) E(s+1)`. -/
noncomputable def twiceXiProd (s : ℂ) : ℂ := twiceXi s * twiceXi (s + 1)

/-- The continuation of `L*(s) = Γ(s) ζ(s) ζ(s+1)`: `(2π)^s F(s) / (2(s-1)s²(s+1))`. -/
noncomputable def mellinLogGenFun (s : ℂ) : ℂ :=
  (2 * π) ^ s * twiceXiProd s / (2 * ((s - 1) * s ^ 2 * (s + 1)))

section Continuation

/-- `E` is entire, by Mathlib's `differentiable_completedZeta₀`. -/
theorem differentiable_twiceXi : Differentiable ℂ twiceXi := by
  unfold twiceXi
  have := differentiable_completedZeta₀
  fun_prop

theorem differentiable_twiceXiProd : Differentiable ℂ twiceXiProd := by
  unfold twiceXiProd
  have := differentiable_twiceXi
  fun_prop

/-- `E(1 - s) = E(s)`, by Mathlib's `completedRiemannZeta₀_one_sub`. -/
theorem twiceXi_one_sub (s : ℂ) : twiceXi (1 - s) = twiceXi s := by
  rw [twiceXi, twiceXi, completedRiemannZeta₀_one_sub]
  ring

@[simp] theorem twiceXi_zero : twiceXi 0 = 1 := by simp [twiceXi]

@[simp] theorem twiceXi_one : twiceXi 1 = 1 := by simp [twiceXi]

/-- `E(s) = s(s-1)Λ(s)` for `s ≠ 0, 1`, by Mathlib's `completedRiemannZeta_eq`. -/
theorem twiceXi_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    twiceXi s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [twiceXi, completedRiemannZeta_eq]
  field_simp
  ring

/-- `E(2) = 2Λ(2) = 2 ζ(2)/π = π/3`, by Mathlib's `riemannZeta_two`. -/
theorem twiceXi_two : twiceXi 2 = π / 3 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hΓ : Gammaℝ 2 = 1 / π := by
    rw [Gammaℝ_def]
    norm_num [cpow_neg_one]
  have hz := riemannZeta_def_of_ne_zero (s := 2) two_ne_zero
  rw [riemannZeta_two, hΓ] at hz
  rw [twiceXi_eq two_ne_zero (by norm_num)]
  field_simp at hz
  linear_combination (-1 / 3 : ℂ) * hz

theorem twiceXiProd_neg (s : ℂ) : twiceXiProd (-s) = twiceXiProd s := by
  rw [twiceXiProd, twiceXiProd, ← twiceXi_one_sub (-s), ← twiceXi_one_sub (-s + 1)]
  ring_nf

@[simp] theorem twiceXiProd_zero : twiceXiProd 0 = 1 := by simp [twiceXiProd]

theorem twiceXiProd_one : twiceXiProd 1 = π / 3 := by
  rw [twiceXiProd, twiceXi_one, one_add_one_eq_two, twiceXi_two, one_mul]

theorem twiceXiProd_neg_one : twiceXiProd (-1) = π / 3 := by
  rw [twiceXiProd_neg, twiceXiProd_one]

/-- `F'(0) = 0`, as `F` is even. -/
theorem deriv_twiceXiProd_zero : deriv twiceXiProd 0 = 0 := by
  have hd := (differentiable_twiceXiProd 0).hasDerivAt
  have hd' : HasDerivAt twiceXiProd (deriv twiceXiProd 0) (-(0 : ℂ)) := by simpa using hd
  have hn : HasDerivAt (fun s ↦ twiceXiProd (-s)) (-deriv twiceXiProd 0) 0 := by
    simpa [Function.comp_def] using hd'.comp (0 : ℂ) (hasDerivAt_neg 0)
  simp_rw [twiceXiProd_neg] at hn
  have := hd.unique hn
  linear_combination this / 2

/-- **The continuation of `L*`**: for `Re s > 1`,
`Γ(s) ζ(s) ζ(s+1) = (2π)^s E(s) E(s+1) / (2(s-1)s²(s+1))`. -/
theorem Gamma_mul_riemannZeta_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Gamma s * riemannZeta s * riemannZeta (s + 1) = mellinLogGenFun s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hs1' : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp at this; linarith
  have hs2 : s + 1 ≠ 1 := fun h ↦ hs0 (by simpa using h)
  have hm1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hR0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hR1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (2 * π : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ by norm_num [Real.pi_ne_zero] at h
  have hC : Gammaℝ s * Gammaℝ (s + 1) = 2 * ((2 * π : ℂ) ^ s)⁻¹ * Gamma s := by
    rw [Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, cpow_neg]
  have hE0 := twiceXi_eq hs0 hs1
  have hE1 := twiceXi_eq hs1' hs2
  have key : Gamma s = Gammaℝ s * Gammaℝ (s + 1) * (2 * π : ℂ) ^ s / 2 := by
    rw [hC]
    field_simp
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero hs1', mellinLogGenFun,
    twiceXiProd, hE0, hE1, key]
  field_simp
  ring

end Continuation

section Growth

/-- `F(s) = 2 (2π)^{-s} (s-1) s² (s+1) Γ(s) ζ(s) ζ(s+1)` for `Re s > 1`. -/
theorem twiceXiProd_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    twiceXiProd s = 2 * (2 * π : ℂ) ^ (-s) * ((s - 1) * s ^ 2 * (s + 1)) *
      (Gamma s * riemannZeta s * riemannZeta (s + 1)) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hs
  have hs1' : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp at this; linarith
  have hπ : (2 * π : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ by norm_num [Real.pi_ne_zero] at h
  rw [Gamma_mul_riemannZeta_mul_riemannZeta hs, mellinLogGenFun, cpow_neg]
  field_simp

/-- From `Complex.norm_le_abs_re_add_abs_im`. -/
private theorem norm_add_mul_I_le (a : ℝ) (y : ℝ) (ha : 0 ≤ a) : ‖(a : ℂ) + y * I‖ ≤ a + |y| := by
  simpa [abs_of_nonneg ha] using norm_le_abs_re_add_abs_im ((a : ℂ) + y * I)

/-- **`F` on the line `Re s = 2`**: `|F(2 + iy)| ≤ 8 (1+|y|)⁶ e^{-π|y|/2}`, by the decay of `Γ`
and `|ζ| ≤ 2` on `Re s ≥ 2`. -/
theorem norm_twiceXiProd_two_add_le (y : ℝ) :
    ‖twiceXiProd (2 + y * I)‖ ≤ 8 * (1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2) := by
  have hs : (1 : ℝ) < ((2 : ℂ) + y * I).re := by norm_num
  rw [twiceXiProd_eq_of_one_lt_re hs]
  have hy := abs_nonneg y
  have h2π : ‖(2 * π : ℂ) ^ (-((2 : ℂ) + y * I))‖ = (2 * π) ^ (-(2 : ℝ)) := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have h2π' : (2 * π) ^ (-(2 : ℝ)) ≤ 1 / 36 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
    have := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hp : ‖((2 : ℂ) + y * I - 1) * (2 + y * I) ^ 2 * (2 + y * I + 1)‖ ≤ 12 * (1 + |y|) ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow]
    have e1 : (2 : ℂ) + y * I - 1 = ((1 : ℝ) : ℂ) + y * I := by push_cast; ring
    have e2 : (2 : ℂ) + y * I = ((2 : ℝ) : ℂ) + y * I := by push_cast; ring
    have e3 : (2 : ℂ) + y * I + 1 = ((3 : ℝ) : ℂ) + y * I := by push_cast; ring
    rw [e1, e3, e2]
    have n1 := norm_add_mul_I_le 1 y zero_le_one
    have n2 := norm_add_mul_I_le 2 y zero_le_two
    have n3 := norm_add_mul_I_le 3 y (by norm_num)
    calc ‖((1 : ℝ) : ℂ) + y * I‖ * ‖((2 : ℝ) : ℂ) + y * I‖ ^ 2 * ‖((3 : ℝ) : ℂ) + y * I‖
        ≤ (1 + |y|) * (2 + |y|) ^ 2 * (3 + |y|) := by gcongr
      _ ≤ (1 + |y|) * (2 * (1 + |y|)) ^ 2 * (3 * (1 + |y|)) := by gcongr <;> linarith
      _ = 12 * (1 + |y|) ^ 4 := by ring
  have hz1 : ‖riemannZeta (2 + y * I)‖ ≤ 2 := norm_riemannZeta_le_two (by simp)
  have hz2 : ‖riemannZeta (2 + y * I + 1)‖ ≤ 2 := norm_riemannZeta_le_two (by norm_num)
  have hG := norm_Gamma_two_add_mul_I_le y
  have hGz : ‖Gamma (2 + y * I) * riemannZeta (2 + y * I) * riemannZeta (2 + y * I + 1)‖ ≤
      3 * (1 + |y|) ^ 2 * Real.exp (-(π * |y|) / 2) * 2 * 2 := by
    rw [norm_mul, norm_mul]
    gcongr
  set P := ((2 : ℂ) + y * I - 1) * (2 + y * I) ^ 2 * (2 + y * I + 1)
  set G := Gamma (2 + y * I) * riemannZeta (2 + y * I) * riemannZeta (2 + y * I + 1)
  rw [norm_mul, norm_mul, norm_mul, h2π, Complex.norm_two]
  calc 2 * (2 * π) ^ (-(2 : ℝ)) * ‖P‖ * ‖G‖
      ≤ 2 * (1 / 36) * (12 * (1 + |y|) ^ 4) *
        (3 * (1 + |y|) ^ 2 * Real.exp (-(π * |y|) / 2) * 2 * 2) := by gcongr
    _ = 8 * (1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2) := by ring

/-- `F` on the line `Re s = -2`, as `F` is even. -/
theorem norm_twiceXiProd_neg_two_add_le (y : ℝ) :
    ‖twiceXiProd (-2 + y * I)‖ ≤ 8 * (1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2) := by
  have h := norm_twiceXiProd_two_add_le (-y)
  rw [abs_neg] at h
  rw [← twiceXiProd_neg]
  convert h using 3
  push_cast
  ring

/-- `|cos w| ≤ e^{|Im w|}`, from `Complex.two_cos` and `Complex.norm_exp_mul_I`; Mathlib has no
bound on `|cos|`. -/
private theorem norm_cos_le (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  have h : cos w = (cexp (w * I) + cexp (-w * I)) / 2 := by
    rw [← two_cos]; ring
  rw [h, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_exp_mul_I, neg_mul, ← neg_mul, norm_exp_mul_I, neg_im, neg_neg]
  have h1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.2 (neg_le_abs _)
  have h2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.2 (le_abs_self _)
  linarith

/-- `sinh |Im w| ≤ |cos w|`, from `Complex.two_cos` and `Complex.norm_exp_mul_I`. -/
private theorem le_norm_cos (w : ℂ) : (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖cos w‖ := by
  have h : cos w = (cexp (w * I) + cexp (-w * I)) / 2 := by
    rw [← two_cos]; ring
  rw [h, norm_div, Complex.norm_two]
  gcongr
  have e1 : ‖cexp (w * I)‖ = Real.exp (-w.im) := norm_exp_mul_I w
  have e2 : ‖cexp (-w * I)‖ = Real.exp w.im := by
    rw [neg_mul, ← neg_mul, norm_exp_mul_I, neg_im, neg_neg]
  rcases le_total 0 w.im with h0 | h0
  · rw [abs_of_nonneg h0, ← e1, ← e2]
    have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (w * I))
    rw [add_sub_cancel_left] at this
    linarith
  · rw [abs_of_nonpos h0, neg_neg, ← e1, ← e2]
    have := norm_sub_le (cexp (w * I) + cexp (-w * I)) (cexp (-w * I))
    rw [add_sub_cancel_right] at this
    linarith

/-- **Growth of `F` in the strip `|Re s| ≤ 2`**: `|F(s)| ≤ C (1+|y|)⁶ e^{-π|y|/2}` for `|y| ≥ 1`,
`y = Im s`, by the Phragmén-Lindelöf principle for `F(s) cos(πs/2)/(s+3)⁶`, which is at most `512`
on the two edges and grows at most like `e^{3|y|}` inside, as `Λ₀` is bounded on the strip. -/
theorem exists_norm_twiceXiProd_le :
    ∃ C, ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖twiceXiProd s‖ ≤ C * (1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2) := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_completedRiemannZeta₀_le (-2) 3
  set M := max M₀ 0
  set Φ : ℂ → ℂ := fun s ↦ twiceXiProd s * cos (π * s / 2) / (s + 3) ^ 6 with hΦ
  have hre3 {s : ℂ} (h : -2 ≤ s.re) : s + 3 ≠ 0 := fun h0 ↦ by
    have := congrArg re h0; simp at this; linarith
  have hnorm3 {s : ℂ} (h : -2 ≤ s.re) : (1 + |s.im|) / 2 ≤ ‖s + 3‖ := by
    have h1 : |(s + 3).re| ≤ ‖s + 3‖ := abs_re_le_norm _
    have h2 : |(s + 3).im| ≤ ‖s + 3‖ := abs_im_le_norm _
    simp only [add_re, add_im, re_ofNat, im_ofNat, add_zero] at h1 h2
    rw [abs_of_pos (by linarith)] at h1
    linarith
  have hcos (s : ℂ) : ‖cos (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
    refine (norm_cos_le _).trans (le_of_eq ?_)
    congr 1
    simp only [div_ofNat_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  -- the edges
  have hedge {s : ℂ} (h : s.re = -2 ∨ s.re = 2) : ‖Φ s‖ ≤ 512 := by
    have hs : -2 ≤ s.re := by rcases h with h | h <;> linarith
    have hF : ‖twiceXiProd s‖ ≤ 8 * (1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2) := by
      rcases h with h | h
      · have e : (-2 : ℂ) + s.im * I = s := by apply Complex.ext <;> simp [h]
        have := norm_twiceXiProd_neg_two_add_le s.im
        rwa [e] at this
      · have e : (2 : ℂ) + s.im * I = s := by apply Complex.ext <;> simp [h]
        have := norm_twiceXiProd_two_add_le s.im
        rwa [e] at this
    have h3 := hnorm3 hs
    have hy := abs_nonneg s.im
    rw [hΦ, norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hre3 hs)) 6)]
    calc ‖twiceXiProd s‖ * ‖cos (π * s / 2)‖
        ≤ 8 * (1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2) *
          Real.exp (π * |s.im| / 2) := by gcongr; exact hcos s
      _ = 8 * (1 + |s.im|) ^ 6 := by
          rw [mul_assoc, ← Real.exp_add, show -(π * |s.im|) / 2 + π * |s.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
      _ = 512 * ((1 + |s.im|) / 2) ^ 6 := by ring
      _ ≤ 512 * ‖s + 3‖ ^ 6 := by gcongr
  -- the a priori bound
  have hM0 : 0 ≤ M := le_max_right _ _
  have hE {s : ℂ} (h1 : -2 ≤ s.re) (h2 : s.re ≤ 3) :
      ‖twiceXi s‖ ≤ (9 * M + 1) * (1 + |s.im|) ^ 2 := by
    have hM : ‖completedRiemannZeta₀ s‖ ≤ M := (hM₀ s h1 h2).trans (le_max_left _ _)
    have hy := abs_nonneg s.im
    have hs : ‖s‖ ≤ 3 * (1 + |s.im|) := by
      refine (norm_le_abs_re_add_abs_im s).trans ?_
      have : |s.re| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hs1 : ‖s - 1‖ ≤ 3 * (1 + |s.im|) := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have : |(s - 1).re| ≤ 3 := by
        simp only [sub_re, one_re]; exact abs_le.2 ⟨by linarith, by linarith⟩
      simp only [sub_im, one_im, sub_zero] at this ⊢
      linarith
    rw [twiceXi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_one]
    calc ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1
        ≤ 3 * (1 + |s.im|) * (3 * (1 + |s.im|)) * M + 1 := by gcongr
      _ ≤ (9 * M + 1) * (1 + |s.im|) ^ 2 := by nlinarith [sq_nonneg (1 + |s.im|)]
  set K := (9 * M + 1) ^ 2 * (24 * Real.exp 1)
  have hapriori {s : ℂ} (h1 : -2 ≤ s.re) (h2 : s.re ≤ 2) :
      ‖Φ s‖ ≤ K * Real.exp (6 * Real.exp (1 / 2 * |s.im|)) := by
    have hy := abs_nonneg s.im
    have hF : ‖twiceXiProd s‖ ≤ (9 * M + 1) ^ 2 * (1 + |s.im|) ^ 4 := by
      rw [twiceXiProd, norm_mul]
      have e1 := hE h1 (by linarith)
      have e2 := hE (s := s + 1) (by simp; linarith) (by simp; linarith)
      simp only [add_im, one_im, add_zero] at e2
      calc ‖twiceXi s‖ * ‖twiceXi (s + 1)‖
          ≤ (9 * M + 1) * (1 + |s.im|) ^ 2 * ((9 * M + 1) * (1 + |s.im|) ^ 2) := by gcongr
        _ = (9 * M + 1) ^ 2 * (1 + |s.im|) ^ 4 := by ring
    have h3 : 1 ≤ ‖s + 3‖ := by
      have := abs_re_le_norm (s + 3)
      simp only [add_re, re_ofNat] at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    have h4 : (1 + |s.im|) ^ 4 ≤ 24 * Real.exp 1 * Real.exp |s.im| := by
      have := Real.pow_div_factorial_le_exp (x := 1 + |s.im|) (by positivity) 4
      rw [Real.exp_add] at this
      norm_num [Nat.factorial] at this
      linarith
    have h5 : |s.im| + π * |s.im| / 2 ≤ 6 * Real.exp (1 / 2 * |s.im|) := by
      have := Real.add_one_le_exp (1 / 2 * |s.im|)
      have hπ := Real.pi_le_four
      nlinarith
    rw [hΦ, norm_div, norm_mul, norm_pow]
    calc ‖twiceXiProd s‖ * ‖cos (π * s / 2)‖ / ‖s + 3‖ ^ 6
        ≤ ‖twiceXiProd s‖ * ‖cos (π * s / 2)‖ :=
          _root_.div_le_self (by positivity) (one_le_pow₀ h3)
      _ ≤ (9 * M + 1) ^ 2 * (24 * Real.exp 1 * Real.exp |s.im|) *
          Real.exp (π * |s.im| / 2) := by
          gcongr
          · exact hF.trans (by gcongr)
          · exact hcos s
      _ = K * Real.exp (|s.im| + π * |s.im| / 2) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (6 * Real.exp (1 / 2 * |s.im|)) := by gcongr
  -- Phragmén-Lindelöf
  have hPL {s : ℂ} (h1 : -2 ≤ s.re) (h2 : s.re ≤ 2) : ‖Φ s‖ ≤ 512 := by
    refine PhragmenLindelof.vertical_strip (a := -2) (b := 2) ?_ ?_
      (fun z hz ↦ hedge (Or.inl hz)) (fun z hz ↦ hedge (Or.inr hz)) h1 h2
    · refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
      have hz' : -2 ≤ z.re := by
        have := closure_minimal (s := re ⁻¹' Ioo (-2 : ℝ) 2) (t := re ⁻¹' Ici (-2 : ℝ))
          (fun w hw ↦ le_of_lt hw.1) (isClosed_Ici.preimage continuous_re) hz
        exact this
      refine DifferentiableAt.differentiableWithinAt ?_
      simp only [hΦ]
      refine ((differentiable_twiceXiProd z).mul ?_).div ?_ (pow_ne_zero 6 (hre3 hz'))
      · fun_prop
      · fun_prop
    · refine ⟨1 / 2, by linarith [Real.pi_gt_three], 6, ?_⟩
      refine Asymptotics.IsBigO.of_bound K ?_
      refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hapriori hz.1.le hz.2.le
  refine ⟨512 * 5 ^ 6 * 4, fun s h1 h2 hy1 ↦ ?_⟩
  have hy := abs_nonneg s.im
  have hc := le_norm_cos (π * s / 2)
  have him : (π * s / 2).im = π * s.im / 2 := by
    simp only [div_ofNat_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hc
  set x := π * |s.im| / 2 with hx
  have hx1 : 1 ≤ x := by
    rw [hx]; nlinarith [Real.pi_gt_three]
  have hex : Real.exp x / 4 ≤ (Real.exp x - Real.exp (-x)) / 2 := by
    have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    nlinarith [Real.exp_pos (-x)]
  have hcos0 : 0 < ‖cos (π * s / 2)‖ := by
    have : 0 < Real.exp x / 4 := by positivity
    linarith
  have hΦs := hPL h1 h2
  have h3 : ‖s + 3‖ ≤ 5 * (1 + |s.im|) := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  have hFeq : twiceXiProd s = Φ s * (s + 3) ^ 6 / cos (π * s / 2) := by
    have hc0 : cos (π * s / 2) ≠ 0 := norm_pos_iff.1 hcos0
    have h30 := hre3 h1
    rw [hΦ]
    field_simp
  have hexp : Real.exp (-(π * |s.im|) / 2) = (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, hx]; ring_nf
  rw [hFeq, norm_div, norm_mul, norm_pow, hexp, div_le_iff₀ hcos0]
  have he : (Real.exp x)⁻¹ * (Real.exp x / 4) = 1 / 4 := by
    field_simp
  calc ‖Φ s‖ * ‖s + 3‖ ^ 6 ≤ 512 * (5 * (1 + |s.im|)) ^ 6 := by gcongr
    _ = 512 * 5 ^ 6 * 4 * (1 + |s.im|) ^ 6 * ((Real.exp x)⁻¹ * (Real.exp x / 4)) := by
        rw [he]; ring
    _ ≤ 512 * 5 ^ 6 * 4 * (1 + |s.im|) ^ 6 * ((Real.exp x)⁻¹ * ‖cos (π * s / 2)‖) := by
        gcongr
        linarith
    _ = _ := by ring

end Growth

section Shift

variable {t : ℂ}

private theorem denom_ne_zero {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ -1) :
    2 * ((s - 1) * s ^ 2 * (s + 1)) ≠ 0 := by
  have h1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2' : s + 1 ≠ 0 := fun h ↦ h2 (eq_neg_of_add_eq_zero_left h)
  simp [h0, h1', h2']

theorem continuousAt_mellinLogGenFun {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ -1) :
    ContinuousAt mellinLogGenFun s := by
  have hπ : (2 * π : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  unfold mellinLogGenFun
  refine ContinuousAt.div ?_ (by fun_prop) (denom_ne_zero h0 h1 h2)
  exact ((continuousAt_const_cpow hπ).mul (differentiable_twiceXiProd s).continuousAt)

/-- On the edges `Re s = ±2`: `|L*(σ + iy)| ≤ (2π)^σ/3 (1+|y|)⁶ e^{-π|y|/2}`. -/
theorem norm_mellinLogGenFun_edge_le {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) (y : ℝ) :
    ‖mellinLogGenFun (σ + y * I)‖ ≤
      (2 * π) ^ σ / 3 * ((1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2)) := by
  have hF : ‖twiceXiProd (σ + y * I)‖ ≤ 8 * (1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2) := by
    rcases hσ with rfl | rfl
    · simpa using norm_twiceXiProd_two_add_le y
    · simpa using norm_twiceXiProd_neg_two_add_le y
  have hD : 24 ≤ ‖2 * (((σ : ℂ) + y * I - 1) * (σ + y * I) ^ 2 * (σ + y * I + 1))‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_two]
    have n1 : |σ - 1| ≤ ‖(σ : ℂ) + y * I - 1‖ := by
      simpa using abs_re_le_norm ((σ : ℂ) + y * I - 1)
    have n2 : |σ| ≤ ‖(σ : ℂ) + y * I‖ := by
      simpa using abs_re_le_norm ((σ : ℂ) + y * I)
    have n3 : |σ + 1| ≤ ‖(σ : ℂ) + y * I + 1‖ := by
      simpa using abs_re_le_norm ((σ : ℂ) + y * I + 1)
    have h12 : 12 = |σ - 1| * |σ| ^ 2 * |σ + 1| := by
      rcases hσ with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
    have : 12 ≤ ‖(σ : ℂ) + y * I - 1‖ * ‖(σ : ℂ) + y * I‖ ^ 2 * ‖(σ : ℂ) + y * I + 1‖ := by
      rw [h12]; gcongr
    linarith
  have hπ : ‖(2 * π : ℂ) ^ ((σ : ℂ) + y * I)‖ = (2 * π) ^ σ := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  rw [mellinLogGenFun, norm_div, norm_mul, hπ, div_le_iff₀ (by linarith)]
  calc (2 * π) ^ σ * ‖twiceXiProd (σ + y * I)‖
      ≤ (2 * π) ^ σ * (8 * (1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2)) := by gcongr
    _ = (2 * π) ^ σ / 3 * ((1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2)) * 24 := by ring
    _ ≤ _ := by gcongr

/-- In the strip `|Re s| ≤ 2`, for `|Im s| ≥ 1`: `|L*(s)| ≤ C (1+|y|)⁶ e^{-π|y|/2}`. -/
theorem exists_norm_mellinLogGenFun_le :
    ∃ C, ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖mellinLogGenFun s‖ ≤ C * ((1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2)) := by
  obtain ⟨C, hC⟩ := exists_norm_twiceXiProd_le
  refine ⟨(2 * π) ^ (2 : ℝ) * C, fun s h1 h2 hy ↦ ?_⟩
  have hF := hC s h1 h2 hy
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans hF
    have : 0 < (1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2) := by positivity
    nlinarith
  have hD : 1 ≤ ‖2 * ((s - 1) * s ^ 2 * (s + 1))‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_two]
    have n1 := abs_im_le_norm (s - 1)
    have n2 := abs_im_le_norm s
    have n3 := abs_im_le_norm (s + 1)
    simp only [sub_im, add_im, one_im, sub_zero, add_zero] at n1 n2 n3
    have : 1 ≤ ‖s - 1‖ * ‖s‖ ^ 2 * ‖s + 1‖ := by
      have h1' := hy.trans n1
      have h2' := hy.trans n2
      have h3' := hy.trans n3
      calc (1 : ℝ) = 1 * 1 ^ 2 * 1 := by norm_num
        _ ≤ ‖s - 1‖ * ‖s‖ ^ 2 * ‖s + 1‖ := by gcongr
    linarith
  have hπ : ‖(2 * π : ℂ) ^ s‖ ≤ (2 * π) ^ (2 : ℝ) := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) h2
  rw [mellinLogGenFun, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  calc ‖(2 * π : ℂ) ^ s‖ * ‖twiceXiProd s‖
      ≤ (2 * π) ^ (2 : ℝ) * (C * (1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2)) := by
        gcongr
    _ = (2 * π) ^ (2 : ℝ) * C * ((1 + |s.im|) ^ 6 * Real.exp (-(π * |s.im|) / 2)) * 1 := by
        ring
    _ ≤ _ := by gcongr

/-- `|(1/t)^{x+iy}| ≤ (|t|² + |t|^{-2}) e^{|arg t| |y|}` for `|x| ≤ 2`, from
`Nat.HardyRamanujan.norm_one_div_cpow` (Mathlib's `Complex.norm_cpow_of_ne_zero`). -/
theorem norm_one_div_cpow_le (ht : 0 < t.re) {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 2) (y : ℝ) :
    ‖(1 / t) ^ ((x : ℂ) + y * I)‖ ≤
      (‖t‖ ^ (2 : ℝ) + ‖t‖ ^ (-(2 : ℝ))) * Real.exp (|arg t| * |y|) := by
  rw [norm_one_div_cpow ht]
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 fun h ↦ by simp [h] at ht
  have hA : ‖t‖ ^ (-x) ≤ ‖t‖ ^ (2 : ℝ) + ‖t‖ ^ (-(2 : ℝ)) := by
    rcases le_total 1 ‖t‖ with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  have hB : Real.exp (arg t * y) ≤ Real.exp (|arg t| * |y|) :=
    Real.exp_le_exp.2 (by rw [← abs_mul]; exact le_abs_self _)
  exact mul_le_mul hA hB (Real.exp_pos _).le (by positivity)

/-- The integrand `t^{-s} L*(s)` on the lines `Re s = ±2`:
`|(1/t)^{σ+iy} L*(σ+iy)| ≤ |t|^{-σ} (2π)^σ/3 (1+|y|)⁶ e^{-(π/2 - |arg t|)|y|}`. -/
theorem norm_integrand_edge_le (ht : 0 < t.re) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) (y : ℝ) :
    ‖(1 / t) ^ ((σ : ℂ) + y * I) * mellinLogGenFun (σ + y * I)‖ ≤
      ‖t‖ ^ (-σ) * ((2 * π) ^ σ / 3) *
        ((1 + |y|) ^ 6 * Real.exp (-((π / 2 - |arg t|) * |y|))) := by
  rw [norm_mul, norm_one_div_cpow ht]
  have hM := norm_mellinLogGenFun_edge_le hσ y
  have he : Real.exp (arg t * y) ≤ Real.exp (|arg t| * |y|) :=
    Real.exp_le_exp.2 (by rw [← abs_mul]; exact le_abs_self _)
  have hexp : Real.exp (|arg t| * |y|) * Real.exp (-(π * |y|) / 2) =
      Real.exp (-((π / 2 - |arg t|) * |y|)) := by rw [← Real.exp_add]; ring_nf
  calc ‖t‖ ^ (-σ) * Real.exp (arg t * y) * ‖mellinLogGenFun (σ + y * I)‖
      ≤ ‖t‖ ^ (-σ) * Real.exp (|arg t| * |y|) *
        ((2 * π) ^ σ / 3 * ((1 + |y|) ^ 6 * Real.exp (-(π * |y|) / 2))) := by gcongr
    _ = _ := by rw [← hexp]; ring

theorem integrable_integrand_edge (ht : 0 < t.re) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) :
    Integrable fun y : ℝ ↦ (1 / t) ^ ((σ : ℂ) + y * I) * mellinLogGenFun (σ + y * I) := by
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  refine Integrable.mono' ((integrable_one_add_abs_pow_mul_exp_neg_mul_abs 6
    (c := π / 2 - |arg t|) (by linarith)).const_mul _) ?_
    (Eventually.of_forall (norm_integrand_edge_le ht hσ))
  refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun y ↦ ?_)
  refine ContinuousAt.mul ?_ ?_
  · exact (continuousAt_const_cpow (one_div_ne_zero fun h ↦ by simp [h] at ht)).comp
      (by fun_prop)
  · have hre : ((σ : ℂ) + y * I).re = σ := by simp
    refine (continuousAt_mellinLogGenFun ?_ ?_ ?_).comp (by fun_prop) <;> intro h <;>
      have := congrArg re h <;> rw [hre] at this <;> rcases hσ with rfl | rfl <;> norm_num at this

/-- The residues of `t^{-s} L*(s)` at `1, 0, -1` (the dictionary (48)): the integral around the
rectangle `[-2, 2] × [-T, T]` is `2πi (π²/(6t) + ½ (log t - log 2π) - t/24)`. Partial fractions:
`t^{-s} L*(s) = H(s) (1/(2(s-1)) - 1/(2(s+1)) - 1/s²)` with `H(s) = t^{-s} (2π)^s F(s)/2`
entire, `H(1)/2 = π²/(6t)`, `H(-1)/2 = t/24`, `H'(0) = (log 2π - log t)/2` (`F'(0) = 0`). -/
theorem rectangleIntegral_mellinLogGenFun (ht : 0 < t.re) {T : ℝ} (hT : 0 < T) :
    rectangleIntegral (fun s ↦ (1 / t) ^ s * mellinLogGenFun s) (-2 - T * I) (2 + T * I) =
      2 * π * I * (π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24) := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have h1t : (1 / t) ≠ 0 := one_div_ne_zero ht0
  have hπ : (2 * π : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  set H : ℂ → ℂ := fun s ↦ (1 / t) ^ s * ((2 * π) ^ s * twiceXiProd s) / 2 with hH
  have hHd : Differentiable ℂ H := by
    have h1 : Differentiable ℂ fun s : ℂ ↦ (1 / t) ^ s :=
      differentiable_id.const_cpow (Or.inl h1t)
    have h2 : Differentiable ℂ fun s : ℂ ↦ (2 * π : ℂ) ^ s :=
      differentiable_id.const_cpow (Or.inl hπ)
    exact ((h1.mul (h2.mul differentiable_twiceXiProd)).div_const 2)
  set z : ℂ := -2 - T * I
  set w : ℂ := 2 + T * I
  have hzre : z.re = -2 := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hR : DifferentiableOn ℂ H (Rectangle z w) := hHd.differentiableOn
  have hborder {s : ℂ} (hs : s ∈ rectangleBorder z w) : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 := by
    have : s.re = -2 ∨ s.re = 2 ∨ s.im = -T ∨ s.im = T := by
      rcases hs.2 with h | h | h | h
      · left; rw [h, hzre]
      · right; left; rw [h, hwre]
      · right; right; left; rw [h, hzim]
      · right; right; right; rw [h, hwim]
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> rcases this with h | h | h | h <;>
      norm_num at h <;> linarith
  -- the partial fractions on the border
  have hcont (a : ℂ) (ha : a = 1 ∨ a = -1) :
      RectangleIntegrable (fun s ↦ H s / (s - a)) z w := by
    refine RectangleIntegrable.of_continuousOn
      (continuousOn_of_forall_continuousAt fun s hs ↦ ?_)
    obtain ⟨_, h1, h2⟩ := hborder hs
    refine (hHd s).continuousAt.div (by fun_prop) (sub_ne_zero.2 ?_)
    rcases ha with rfl | rfl <;> assumption
  have hcont0 : RectangleIntegrable (fun s ↦ H s / (s - 0) ^ 2) z w := by
    refine RectangleIntegrable.of_continuousOn
      (continuousOn_of_forall_continuousAt fun s hs ↦ ?_)
    obtain ⟨h0, _, _⟩ := hborder hs
    exact (hHd s).continuousAt.div (by fun_prop) (by simpa using h0)
  have heq : EqOn (fun s ↦ (1 / t) ^ s * mellinLogGenFun s)
      (((1 / 2 : ℂ) • fun s ↦ H s / (s - 1)) - ((1 / 2 : ℂ) • fun s ↦ H s / (s - -1)) -
        fun s ↦ H s / (s - 0) ^ 2) (rectangleBorder z w) := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := hborder hs
    have h1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
    have h2' : s + 1 ≠ 0 := fun h ↦ h2 (eq_neg_of_add_eq_zero_left h)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hH, mellinLogGenFun, sub_neg_eq_add,
      sub_zero]
    field_simp
    ring
  have hz1 : z.re < (1 : ℂ).re := by rw [hzre]; norm_num
  have hz2 : (1 : ℂ).re < w.re := by rw [hwre]; norm_num
  have hz3 : z.im < (1 : ℂ).im := by rw [hzim]; simpa using hT
  have hz4 : (1 : ℂ).im < w.im := by rw [hwim]; simpa using hT
  rw [rectangleIntegral_congr heq, rectangleIntegral_sub (((hcont 1 (Or.inl rfl)).const_smul _).sub
      ((hcont (-1) (Or.inr rfl)).const_smul _)) hcont0,
    rectangleIntegral_sub ((hcont 1 (Or.inl rfl)).const_smul _)
      ((hcont (-1) (Or.inr rfl)).const_smul _),
    rectangleIntegral_const_smul, rectangleIntegral_const_smul,
    rectangleIntegral_div_sub hR hz1 hz2 hz3 hz4,
    rectangleIntegral_div_sub hR (by rw [hzre]; norm_num) (by rw [hwre]; norm_num)
      (by rw [hzim]; simpa using hT) (by rw [hwim]; simpa using hT),
    rectangleIntegral_div_sub_sq hR (by rw [hzre]; norm_num) (by rw [hwre]; norm_num)
      (by rw [hzim]; simpa using hT) (by rw [hwim]; simpa using hT)]
  -- the values
  have hH1 : H 1 = π ^ 2 / (3 * t) := by
    simp only [hH, cpow_one, twiceXiProd_one]
    field_simp
  have hHm1 : H (-1) = t / 12 := by
    simp only [hH, cpow_neg_one, twiceXiProd_neg_one, one_div]
    field_simp
    ring
  have hlog : Complex.log (1 / t) = -Complex.log t := by
    rw [one_div, log_inv]
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
    intro h; rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  have hHd0 : deriv H 0 = (Complex.log (2 * π) - Complex.log t) / 2 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ (1 / t) ^ s) ((1 / t) ^ (0 : ℂ) * Complex.log (1 / t) * 1)
        0 := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl h1t)
    have h2 : HasDerivAt (fun s : ℂ ↦ (2 * π : ℂ) ^ s)
        ((2 * π : ℂ) ^ (0 : ℂ) * Complex.log (2 * π) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl hπ)
    have h3 := (differentiable_twiceXiProd 0).hasDerivAt
    rw [deriv_twiceXiProd_zero] at h3
    have := ((h1.mul (h2.mul h3)).div_const 2).deriv
    rw [show H = fun x : ℂ ↦ ((fun s : ℂ ↦ (1 / t) ^ s) *
      ((fun s : ℂ ↦ (2 * π : ℂ) ^ s) * twiceXiProd)) x / 2 from rfl, this, hlog]
    simp only [cpow_zero, twiceXiProd_zero, Pi.mul_apply]
    ring
  rw [hH1, hHm1, hHd0]
  ring

end Shift

section Expansion

variable {t : ℂ}

/-- `(1 + T)⁶ e^{-κT} → 0`, from Mathlib's `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`. -/
private theorem tendsto_one_add_pow_mul_exp {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T : ℝ ↦ (1 + T) ^ 6 * Real.exp (-(κ * T))) atTop (𝓝 0) := by
  have hu : Tendsto (fun T : ℝ ↦ κ * (1 + T)) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hκ
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hu).const_mul
    (Real.exp κ / κ ^ 6)
  rw [mul_zero] at h
  refine h.congr fun T ↦ ?_
  simp only [Function.comp_apply]
  rw [mul_pow, show -(κ * (1 + T)) = -κ + -(κ * T) by ring, Real.exp_add, Real.exp_neg κ]
  field_simp

/-- **The shift of the line of integration** (Flajolet and Sedgewick, Appendix B.7, (47)-(48)):
for `Re t > 0`, `L(t) = π²/(6t) + ½ (log t - log 2π) - t/24 + (1/2π) ∫ t^{-s} L*(s) dy` on the
line `s = -2 + iy`. -/
theorem logGenFun_eq_add_integral (ht : 0 < t.re) :
    logGenFun t = π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24 +
      (1 / (2 * π) : ℝ) • ∫ y : ℝ, (1 / t) ^ ((-2 : ℂ) + y * I) *
        mellinLogGenFun ((-2 : ℂ) + y * I) := by
  set f : ℂ → ℂ := fun s ↦ (1 / t) ^ s * mellinLogGenFun s with hf
  set R := π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24 with hR
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  set κ := π / 2 - |arg t| with hκ
  have hκ0 : 0 < κ := by linarith
  -- the rectangle
  have key {T : ℝ} (hT : 0 < T) :
      (∫ x in (-2 : ℝ)..2, f (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in (-2 : ℝ)..2, f (x + T * I)) +
        I • (∫ y in (-T)..T, f (((2 : ℝ) : ℂ) + y * I)) -
        I • (∫ y in (-T)..T, f (((-2 : ℝ) : ℂ) + y * I)) = 2 * π * I * R := by
    have h := rectangleIntegral_mellinLogGenFun ht hT
    have e1 : (-2 - (T : ℂ) * I).re = -2 := by simp
    have e2 : (-2 - (T : ℂ) * I).im = -T := by simp
    have e3 : (2 + (T : ℂ) * I).re = 2 := by simp
    have e4 : (2 + (T : ℂ) * I).im = T := by simp
    unfold rectangleIntegral at h
    rw [e1, e2, e3, e4] at h
    exact h
  -- the vertical sides
  have hint2 : Integrable fun y : ℝ ↦ f (((2 : ℝ) : ℂ) + y * I) :=
    integrable_integrand_edge ht (Or.inl rfl)
  have hintm2 : Integrable fun y : ℝ ↦ f (((-2 : ℝ) : ℂ) + y * I) :=
    integrable_integrand_edge ht (Or.inr rfl)
  have hV2 := intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hVm2 := intervalIntegral_tendsto_integral hintm2 tendsto_neg_atTop_atBot tendsto_id
  -- the horizontal sides
  obtain ⟨C, hC⟩ := exists_norm_mellinLogGenFun_le
  set A := ‖t‖ ^ (2 : ℝ) + ‖t‖ ^ (-(2 : ℝ))
  have hhor {c : ℝ} (hc : 1 ≤ |c|) {x : ℝ} (hx : x ∈ Ι (-2 : ℝ) 2) :
      ‖f (x + c * I)‖ ≤ A * C * ((1 + |c|) ^ 6 * Real.exp (-(κ * |c|))) := by
    rw [uIoc_of_le (by norm_num)] at hx
    have h1 := norm_one_div_cpow_le ht (x := x) (by linarith [hx.1]) hx.2 c
    have h2 := hC (x + c * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
      (by simpa using hc)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h2
    rw [hf, norm_mul]
    have hexp : Real.exp (|arg t| * |c|) * Real.exp (-(π * |c|) / 2) =
        Real.exp (-(κ * |c|)) := by rw [← Real.exp_add, hκ]; ring_nf
    have hC0 : 0 ≤ C * ((1 + |c|) ^ 6 * Real.exp (-(π * |c|) / 2)) := (norm_nonneg _).trans h2
    calc ‖(1 / t) ^ ((x : ℂ) + c * I)‖ * ‖mellinLogGenFun (x + c * I)‖
        ≤ (A * Real.exp (|arg t| * |c|)) * (C * ((1 + |c|) ^ 6 * Real.exp (-(π * |c|) / 2))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = A * C * ((1 + |c|) ^ 6 * (Real.exp (|arg t| * |c|) * Real.exp (-(π * |c|) / 2))) := by
          ring
      _ = A * C * ((1 + |c|) ^ 6 * Real.exp (-(κ * |c|))) := by rw [hexp]
  have hH {c : ℝ → ℝ} (hc : ∀ T, 0 ≤ T → |c T| = T) :
      Tendsto (fun T ↦ ∫ x in (-2 : ℝ)..2, f (x + c T * I)) atTop (𝓝 0) := by
    have hlim := (tendsto_one_add_pow_mul_exp hκ0).const_mul (A * C * 4)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : 0 ≤ T := by linarith
    have hcT : 1 ≤ |c T| := by rw [hc T hT0]; exact hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hhor hcT hx).trans
      (le_of_eq ?_)
    rw [hc T hT0]
    norm_num
    ring
  have hbot := hH (c := fun T ↦ -T) (fun T hT ↦ by simp [abs_of_nonneg hT])
  have htop := hH (c := fun T ↦ T) (fun T hT ↦ abs_of_nonneg hT)
  have hlim := ((hbot.sub htop).add (hV2.const_smul I)).sub (hVm2.const_smul I)
  have hconst : Tendsto (fun T : ℝ ↦
      (∫ x in (-2 : ℝ)..2, f (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in (-2 : ℝ)..2, f (x + T * I)) +
        I • (∫ y in (-T)..T, f (((2 : ℝ) : ℂ) + y * I)) -
        I • (∫ y in (-T)..T, f (((-2 : ℝ) : ℂ) + y * I))) atTop (𝓝 (2 * π * I * R)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun T hT ↦ (key hT).symm)
  have huniq := tendsto_nhds_unique hlim hconst
  simp only [sub_zero, zero_add, smul_eq_mul] at huniq
  have hright : ∫ y : ℝ, f (((2 : ℝ) : ℂ) + y * I) =
      (∫ y : ℝ, f (((-2 : ℝ) : ℂ) + y * I)) + 2 * π * R := by
    linear_combination (-I) * huniq + ((∫ y : ℝ, f (((2 : ℝ) : ℂ) + y * I)) -
      (∫ y : ℝ, f (((-2 : ℝ) : ℂ) + y * I)) - 2 * π * R) * I_sq
  rw [logGenFun_eq_integral ht]
  have hcongr2 : ∫ y : ℝ, (1 / t) ^ ((2 : ℂ) + y * I) *
      (Gamma (2 + y * I) * riemannZeta (2 + y * I) * riemannZeta (2 + y * I + 1)) =
      ∫ y : ℝ, f (((2 : ℝ) : ℂ) + y * I) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hf]
    rw [Gamma_mul_riemannZeta_mul_riemannZeta (by simp)]
    push_cast
    rfl
  have hcongrm2 : ∫ y : ℝ, (1 / t) ^ ((-2 : ℂ) + y * I) * mellinLogGenFun ((-2 : ℂ) + y * I) =
      ∫ y : ℝ, f (((-2 : ℝ) : ℂ) + y * I) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hf]
    push_cast
    rfl
  rw [hcongr2, hcongrm2, hright, Complex.real_smul, Complex.real_smul]
  generalize (∫ y : ℝ, f (((-2 : ℝ) : ℂ) + y * I)) = B
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Flajolet and Sedgewick's (67) on a sector**: for every `δ > 0` there is `C` such that
`|L(t) - (π²/(6t) + ½ log t - log √(2π) - t/24)| ≤ C |t|²` for `Re t > 0` and
`|arg t| ≤ π/2 - δ`. The remainder is the integral on the line `Re s = -2`, where
`|t^{-s}| = |t|² e^{y arg t}` and `|L*(-2+iy)| ≤ (2π)^{-2}/3 (1+|y|)⁶ e^{-π|y|/2}`. -/
theorem norm_logGenFun_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ t : ℂ, 0 < t.re → |arg t| ≤ π / 2 - δ →
      ‖logGenFun t - (π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24)‖ ≤
        C * ‖t‖ ^ 2 := by
  set K := ∫ y : ℝ, (1 + |y|) ^ 6 * Real.exp (-(δ * |y|))
  refine ⟨1 / (2 * π) * ((2 * π) ^ (-2 : ℝ) / 3) * K, fun t ht harg ↦ ?_⟩
  rw [logGenFun_eq_add_integral ht, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (by positivity)]
  have hbound (y : ℝ) : ‖(1 / t) ^ ((-2 : ℂ) + y * I) * mellinLogGenFun ((-2 : ℂ) + y * I)‖ ≤
      ‖t‖ ^ 2 * ((2 * π) ^ (-2 : ℝ) / 3) * ((1 + |y|) ^ 6 * Real.exp (-(δ * |y|))) := by
    have h := norm_integrand_edge_le ht (σ := -2) (Or.inr rfl) y
    push_cast at h
    refine h.trans ?_
    rw [neg_neg, show ‖t‖ ^ (2 : ℝ) = ‖t‖ ^ 2 from Real.rpow_two _]
    gcongr
    nlinarith [abs_nonneg y]
  have hint := (integrable_one_add_abs_pow_mul_exp_neg_mul_abs 6 hδ).const_mul
    (‖t‖ ^ 2 * ((2 * π) ^ (-2 : ℝ) / 3))
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint
    (Eventually.of_forall hbound)) (by positivity)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- The remainder of Flajolet and Sedgewick's (67):
`R(t) = L(t) - (π²/(6t) + ½ (log t - log 2π) - t/24)`. -/
noncomputable def mellinRemainder (t : ℂ) : ℂ :=
  logGenFun t - (π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 - t / 24)

/-- `P(e^{-t}) = exp(π²/(6t) + ½ (log t - log 2π) - t/24 + R(t))` for `Re t > 0`. -/
theorem genFun_exp_neg_eq_exp (ht : 0 < t.re) :
    genFun (cexp (-t)) = cexp (π ^ 2 / (6 * t) + (Complex.log t - Complex.log (2 * π)) / 2 -
      t / 24 + mellinRemainder t) := by
  rw [← exp_logGenFun ht, mellinRemainder]
  ring_nf

theorem continuousAt_mellinRemainder (ht : 0 < t.re) : ContinuousAt mellinRemainder t := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have hL : ContinuousAt logGenFun t :=
    continuousOn_logGenFun.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds ht)
  have hlog : ContinuousAt Complex.log t := continuousAt_clog (Or.inl ht)
  unfold mellinRemainder
  exact hL.sub ((((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
    (mul_ne_zero (by norm_num) ht0)).add ((hlog.sub continuousAt_const).div_const 2)).sub
    (continuousAt_id.div_const 24)))

/-- `|arg z| ≤ π/4` when `|Im z| ≤ Re z`, by `Complex.arg_of_re_nonneg` and
`Real.sin_pi_div_four`. Mathlib has `|arg z| < π/2` for `Re z > 0`
(`Complex.abs_arg_lt_pi_div_two_iff`). -/
theorem abs_arg_le_pi_div_four {z : ℂ} (h : |z.im| ≤ z.re) : |arg z| ≤ π / 4 := by
  have hre : 0 ≤ z.re := (abs_nonneg _).trans h
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [arg_zero, abs_zero]; positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hs : 0 < √2 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : |z.im / ‖z‖| ≤ √2 / 2 := by
    rw [abs_div, abs_norm, div_le_iff₀ hn]
    have him : |z.im| ^ 2 ≤ (√2 / 2 * ‖z‖) ^ 2 := by
      rw [mul_pow, div_pow, hs2, h2, sq_abs]
      have : z.im ^ 2 ≤ z.re ^ 2 := by
        rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 him
  have ha : Real.arcsin (√2 / 2) = π / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [arg_of_re_nonneg hre, abs_le]
  rw [abs_le] at key
  constructor
  · calc -(π / 4) = Real.arcsin (-(√2 / 2)) := by rw [Real.arcsin_neg, ha]
      _ ≤ _ := Real.arcsin_le_arcsin key.1
  · calc Real.arcsin (z.im / ‖z‖) ≤ Real.arcsin (√2 / 2) := Real.arcsin_le_arcsin key.2
      _ = π / 4 := ha

/-- **(67) on the region `|Im t| ≤ Re t`** (the sector `|arg t| ≤ π/4`): `|R(t)| ≤ C |t|²`. -/
theorem exists_norm_mellinRemainder_le :
    ∃ C, ∀ t : ℂ, 0 < t.re → |t.im| ≤ t.re → ‖mellinRemainder t‖ ≤ C * ‖t‖ ^ 2 := by
  obtain ⟨C, hC⟩ := norm_logGenFun_sub_le (δ := π / 4) (by positivity)
  exact ⟨C, fun t ht h ↦ hC t ht (by linarith [abs_arg_le_pi_div_four h])⟩

/-- **Flajolet and Sedgewick's (68)**: with `q = e^{-t}` and `w = 1 - q`,
`log P(q) = L(t) = π²/(6w) + ½ log w - π²/12 - log √(2π) + O(w)` for `|Im t| ≤ Re t` and
`|t| ≤ 1/2`. From (67) with `w = t - t²/2 + O(t³)`: `π²/(6t) - π²/(6w) + π²/12 = O(t)`,
`log w - log t = log(w/t) = O(t)` and `|t| ≤ 2|w|`. -/
theorem exists_norm_logGenFun_sub_le_one_sub_exp :
    ∃ C, ∀ t : ℂ, 0 < t.re → |t.im| ≤ t.re → ‖t‖ ≤ 1 / 2 →
      ‖logGenFun t - (π ^ 2 / (6 * (1 - cexp (-t))) + Complex.log (1 - cexp (-t)) / 2 -
        π ^ 2 / 12 - Complex.log (2 * π) / 2)‖ ≤ C * ‖1 - cexp (-t)‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_mellinRemainder_le
  refine ⟨2 * (π ^ 2 / 3 + 1 + |C₀|), fun t ht hsec ht2 ↦ ?_⟩
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set w := 1 - cexp (-t) with hw
  have ht1 : ‖-t‖ ≤ 1 := by rw [norm_neg]; linarith
  -- `w = t + O(t²)` and `w = t - t²/2 + O(t³)`
  have hF1 : ‖w - t‖ ≤ ‖t‖ ^ 2 := by
    have := norm_exp_sub_one_sub_id_le ht1
    rw [norm_neg] at this
    rw [show w - t = -(cexp (-t) - 1 - -t) by rw [hw]; ring, norm_neg]
    exact this
  have hε := Complex.exp_bound ht1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, norm_neg] at hε
  norm_num at hε
  set ε := cexp (-t) - (1 + -t + t ^ 2 / 2) with hεdef
  have hε' : ‖ε‖ ≤ ‖t‖ ^ 3 * (2 / 9) := hε
  have hwε : w = t - t ^ 2 / 2 - ε := by rw [hw, hεdef]; ring
  have hF3 : ‖t‖ / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le t (t - w)
    rw [sub_sub_cancel, norm_sub_rev] at this
    nlinarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- the main terms
  have hF4 : ‖π ^ 2 / (6 * t) - π ^ 2 / (6 * w) + π ^ 2 / 12‖ ≤ π ^ 2 / 3 * ‖t‖ := by
    have e1 : π ^ 2 / (6 * t) - π ^ 2 / (6 * w) + π ^ 2 / 12 =
        (π ^ 2 / 12 : ℂ) * ((2 * (w - t) + t * w) / (t * w)) := by
      field_simp
      ring
    have e2 : 2 * (w - t) + t * w = -2 * ε - t ^ 3 / 2 - t * ε := by rw [hwε]; ring
    have e : π ^ 2 / (6 * t) - π ^ 2 / (6 * w) + π ^ 2 / 12 =
        (π ^ 2 / 12 : ℂ) * ((-2 * ε - t ^ 3 / 2 - t * ε) / (t * w)) := by rw [e1, e2]
    have hnum : ‖-2 * ε - t ^ 3 / 2 - t * ε‖ ≤ 2 * ‖t‖ ^ 3 := by
      have h1 : ‖-2 * ε - t ^ 3 / 2 - t * ε‖ ≤ ‖-2 * ε‖ + ‖t ^ 3 / 2‖ + ‖t * ε‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      have h2 : ‖-2 * ε‖ = 2 * ‖ε‖ := by rw [norm_mul, norm_neg, Complex.norm_two]
      have h3 : ‖t ^ 3 / 2‖ = ‖t‖ ^ 3 / 2 := by rw [norm_div, norm_pow, Complex.norm_two]
      have h4 : ‖t * ε‖ = ‖t‖ * ‖ε‖ := norm_mul _ _
      rw [h2, h3, h4] at h1
      refine h1.trans ?_
      have : ‖t‖ * ‖ε‖ ≤ ‖t‖ * (‖t‖ ^ 3 * (2 / 9)) := by gcongr
      nlinarith [pow_pos htn 3]
    have hπ : ‖(π : ℂ) ^ 2 / 12‖ = π ^ 2 / 12 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [e, norm_mul, hπ, norm_div, norm_mul]
    have hden : ‖t‖ * (‖t‖ / 2) ≤ ‖t‖ * ‖w‖ := by gcongr
    calc π ^ 2 / 12 * (‖-2 * ε - t ^ 3 / 2 - t * ε‖ / (‖t‖ * ‖w‖))
        ≤ π ^ 2 / 12 * (2 * ‖t‖ ^ 3 / (‖t‖ * (‖t‖ / 2))) := by
          gcongr
      _ = π ^ 2 / 3 * ‖t‖ := by field_simp; ring
  -- the logarithms
  have hF5 : ‖Complex.log w - Complex.log t‖ ≤ 3 / 2 * ‖t‖ := by
    set x := (w - t) / t with hx
    have hx2 : ‖x‖ ≤ 1 / 2 := by
      rw [hx, norm_div, div_le_iff₀ htn]
      nlinarith
    have hwt : w = t * (1 + x) := by rw [hx]; field_simp; ring
    have harg1 := abs_arg_le_pi_div_four hsec
    have h1x : 0 < (1 + x).re := by
      have := abs_re_le_norm x
      simp only [add_re, one_re]
      linarith [abs_le.1 (this.trans hx2)]
    have harg2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1x)
    have hx0 : 1 + x ≠ 0 := fun h ↦ by simp [h] at h1x
    rw [hwt, log_mul ht0 hx0 ⟨by linarith [abs_le.1 harg1, abs_lt.1 harg2, Real.pi_pos],
      by linarith [abs_le.1 harg1, abs_lt.1 harg2, Real.pi_pos]⟩, add_sub_cancel_left]
    refine (norm_log_one_add_half_le_self hx2).trans ?_
    gcongr
    rw [hx, norm_div, div_le_iff₀ htn]
    nlinarith
  have hR := hC₀ t ht hsec
  have hdiff : logGenFun t - (π ^ 2 / (6 * w) + Complex.log w / 2 - π ^ 2 / 12 -
      Complex.log (2 * π) / 2) = (π ^ 2 / (6 * t) - π ^ 2 / (6 * w) + π ^ 2 / 12) -
        (Complex.log w - Complex.log t) / 2 - t / 24 + mellinRemainder t := by
    rw [mellinRemainder]; ring
  rw [hdiff]
  have h24 : ‖t / 24‖ = ‖t‖ / 24 := by rw [norm_div]; norm_num
  have hR' : ‖mellinRemainder t‖ ≤ |C₀| * ‖t‖ := by
    refine hR.trans ?_
    have h1 : C₀ * ‖t‖ ^ 2 ≤ |C₀| * ‖t‖ ^ 2 := by gcongr; exact le_abs_self _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  set X := π ^ 2 / (6 * t) - π ^ 2 / (6 * w) + π ^ 2 / 12
  set Y := (Complex.log w - Complex.log t) / 2
  have hY : ‖Y‖ ≤ 3 / 2 * ‖t‖ / 2 := by
    rw [norm_div, Complex.norm_two]; gcongr
  calc ‖X - Y - t / 24 + mellinRemainder t‖
      ≤ ‖X - Y - t / 24‖ + ‖mellinRemainder t‖ := norm_add_le _ _
    _ ≤ (‖X‖ + ‖Y‖ + ‖t / 24‖) + ‖mellinRemainder t‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ π ^ 2 / 3 * ‖t‖ + 3 / 2 * ‖t‖ / 2 + ‖t‖ / 24 + |C₀| * ‖t‖ := by
        rw [h24]; gcongr
    _ ≤ (π ^ 2 / 3 + 1 + |C₀|) * ‖t‖ := by nlinarith
    _ ≤ (π ^ 2 / 3 + 1 + |C₀|) * (2 * ‖w‖) := by gcongr; linarith
    _ = _ := by ring

end Expansion

end Nat.HardyRamanujan
