module

public import IntegerPartitions.Szekeres.Equation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Szekeres's `g` and `a = log f` and their derivatives

Canfield's Comment 4. For a solution `V` of (1.3) (`Nat.Szekeres.IsSolution`), with `v = V u`,
`E = e^v - 1 - u²/2` and `q = e^v - 1`:

* `g(u) = 2v/u - u log(1 - e^{-v})` (1.2), `g' = -log(1 - e^{-v})`, `g'' = -v/(uE)`,
  `g''' = -3v/(2E²) + e^v v² q/(u²E³)`;
* `f(u) = v/(2^{3/2} π u) (1 - (1 + u²/2) e^{-v})^{-1/2}` (1.1), `a = log f`,
  `a' = u/E - (2 + u²) v q/(4uE²)`, and `a''`;
* (2.1): `e^{-v} + e^{-g'} = 1`, and (2.2): `e^{-v} A1 + e^{-g'} A2 = 0`, with
  `A1 = -uv/4 + u⁴g''/8 + u²a'/2 + u`, `A2 = g''/2 - a'` (3.3).

Canfield's form of `a'` in (3.4) is `(u - v/(2u) - uv/4)/E - (u³v/8 + uv/4)/E²`; it equals the one
above since `q = E + u²/2`. His `a''` is given only in part; here it is written out.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comment 4.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-- Canfield's `g(u) = 2v/u - u log(1 - e^{-v})` (1.2), with `v = V u`. -/
noncomputable def G (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  2 * V u / u - u * Real.log (1 - Real.exp (-V u))

/-- Canfield's `f(u) = v/(2^{3/2} π u) (1 - (1 + u²/2) e^{-v})^{-1/2}` (1.1), with `v = V u`. -/
noncomputable def F (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  V u / (2 ^ (3 / 2 : ℝ) * π * u) * (1 - (1 + u ^ 2 / 2) * Real.exp (-V u)) ^ (-1 / 2 : ℝ)

/-- Canfield's `a(u) = log f(u)` (Comment 2). -/
noncomputable def A (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log (F V u)

/-- `E = e^v - 1 - u²/2`, the denominator in Canfield's (3.4). -/
noncomputable def den (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (V u) - 1 - u ^ 2 / 2

/-- `v' = v (e^v - 1)/(uE)`, Canfield's `v' = v/u + (uv/2)/(e^v - 1 - u²/2)` (3.4) rearranged. -/
noncomputable def vd (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  V u * (Real.exp (V u) - 1) / (u * den V u)

/-- `g' = -log(1 - e^{-v})`. -/
noncomputable def gd1 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (-V u))

/-- `g'' = -v/(uE)`. -/
noncomputable def gd2 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(V u / (u * den V u))

/-- `g''' = -3v/(2E²) + e^v v² (e^v - 1)/(u²E³)`. -/
noncomputable def gd3 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(3 * V u / (2 * den V u ^ 2)) +
    Real.exp (V u) * V u ^ 2 * (Real.exp (V u) - 1) / (u ^ 2 * den V u ^ 3)

/-- `a' = u/E - (2 + u²) v (e^v - 1)/(4uE²)`. -/
noncomputable def ad1 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  u / den V u - (2 + u ^ 2) * V u * (Real.exp (V u) - 1) / (4 * u * den V u ^ 2)

/-- The numerator of `a''`, a polynomial in `u`, `v` and `q = e^v - 1`. -/
def adNum (u v q : ℝ) : ℝ :=
  4 * q ^ 3 * u ^ 2 * v ^ 2 - 24 * q ^ 3 * u ^ 2 * v + 16 * q ^ 3 * u ^ 2 + 8 * q ^ 3 * v ^ 2 +
    2 * q ^ 2 * u ^ 4 * v ^ 2 + 6 * q ^ 2 * u ^ 4 * v - 8 * q ^ 2 * u ^ 4 +
    8 * q ^ 2 * u ^ 2 * v ^ 2 - 36 * q ^ 2 * u ^ 2 * v + 8 * q ^ 2 * v ^ 2 + 3 * q * u ^ 6 * v -
    4 * q * u ^ 6 + 2 * q * u ^ 4 * v ^ 2 + 18 * q * u ^ 4 * v + 4 * q * u ^ 2 * v ^ 2 + 2 * u ^ 8

/-- `a'' = adNum(u, v, e^v - 1)/(16u²E⁴)`. -/
noncomputable def ad2 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  adNum u (V u) (Real.exp (V u) - 1) / (16 * u ^ 2 * den V u ^ 4)

/-- Canfield's `A1 = -uv/4 + u⁴g''/8 + u²a'/2 + u` (3.3). -/
noncomputable def A1 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(u * V u / 4) + u ^ 4 * gd2 V u / 8 + u ^ 2 * ad1 V u / 2 + u

/-- Canfield's `A2 = g''/2 - a'` (3.3). -/
noncomputable def A2 (V : ℝ → ℝ) (u : ℝ) : ℝ :=
  gd2 V u / 2 - ad1 V u

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V) {u : ℝ}
include hV

lemma den_pos (hu : 0 < u) : 0 < den V u := hV.exp_sub_one_sub_pos hu

lemma one_sub_exp_neg_pos (hu : 0 < u) : 0 < 1 - Real.exp (-V u) := by
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hV.pos hu))
  linarith

/-- **Canfield's (2.1)**: `e^{-v} + e^{-g'} = 1`, as `g' = -log(1 - e^{-v})`. -/
lemma exp_neg_gd1 (hu : 0 < u) : Real.exp (-gd1 V u) = 1 - Real.exp (-V u) := by
  rw [gd1, neg_neg, Real.exp_log (hV.one_sub_exp_neg_pos hu)]

lemma hasDerivAt_vd (hu : 0 < u) : HasDerivAt V (vd V u) u := hV.hasDerivAt hu

lemma hasDerivAt_den (hu : 0 < u) :
    HasDerivAt (den V) (Real.exp (V u) * vd V u - u) u := by
  have h := ((hV.hasDerivAt_vd hu).exp.sub_const 1).sub ((hasDerivAt_pow 2 u).div_const 2)
  refine h.congr_deriv ?_
  push_cast
  ring

/-- `g' = -log(1 - e^{-v})` (Comment 4); with (1.3) this is (2.1). -/
lemma hasDerivAt_G (hu : 0 < u) : HasDerivAt (G V) (gd1 V u) u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := hV.one_sub_exp_neg_pos hu
  have h := (((hV.hasDerivAt_vd hu).const_mul 2).div (hasDerivAt_id' u) hu.ne').sub
    ((hasDerivAt_id' u).mul (((hV.hasDerivAt_vd hu).neg.exp.const_sub 1).log h1.ne'))
  refine h.congr_deriv ?_
  simp only [gd1, vd, Pi.neg_apply]
  set L := Real.log (1 - Real.exp (-V u))
  rw [Real.exp_neg] at h1 ⊢
  have hP := Real.exp_pos (V u)
  field_simp
  simp only [den]
  ring

/-- `g'' = -v/(uE)` (Comment 4). -/
lemma hasDerivAt_gd1 (hu : 0 < u) : HasDerivAt (gd1 V) (gd2 V u) u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := hV.one_sub_exp_neg_pos hu
  have h := (((hV.hasDerivAt_vd hu).neg.exp.const_sub 1).log h1.ne').neg
  refine h.congr_deriv ?_
  simp only [gd2, vd, Pi.neg_apply]
  rw [Real.exp_neg] at h1 ⊢
  have hP := Real.exp_pos (V u)
  field_simp

/-- `g''' = -3v/(2E²) + e^v v² (e^v - 1)/(u²E³)` (Canfield's (3.4), rearranged). -/
lemma hasDerivAt_gd2 (hu : 0 < u) : HasDerivAt (gd2 V) (gd3 V u) u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have h := ((hV.hasDerivAt_vd hu).div ((hasDerivAt_id' u).mul (hV.hasDerivAt_den hu))
    (mul_pos hu hE).ne').neg
  refine h.congr_deriv ?_
  simp only [gd3, vd, Pi.mul_apply]
  field_simp
  simp only [den]
  ring

omit hV in
/-- `1 - (1 + u²/2) e^{-v} = e^{-v} E`. -/
lemma one_sub_mul_exp_neg (u : ℝ) :
    1 - (1 + u ^ 2 / 2) * Real.exp (-V u) = Real.exp (-V u) * den V u := by
  rw [den, Real.exp_neg]
  field_simp [(Real.exp_pos (V u)).ne']
  ring

/-- `1 - (1 + u²/2) e^{-v} > 0`, so that `f` is Canfield's (1.1): it is `e^{-v} E` and
`E ≥ u²/2` by Comment 19. -/
lemma one_sub_mul_exp_neg_pos (hu : 0 < u) : 0 < 1 - (1 + u ^ 2 / 2) * Real.exp (-V u) := by
  rw [one_sub_mul_exp_neg]
  exact mul_pos (Real.exp_pos _) (hV.den_pos hu)

lemma F_pos (hu : 0 < u) : 0 < F V u :=
  mul_pos (_root_.div_pos (hV.pos hu) (by positivity))
    (Real.rpow_pos_of_pos (hV.one_sub_mul_exp_neg_pos hu) _)

/-- `a = log v - log u + v/2 - ½ log E - log(2^{3/2} π)`, Canfield's
`a = -log(2^{3/2}π) + log(v/u) - ½ log(1 - e^{-v}(1 + u²/2))` of (3.4). -/
lemma A_eq (hu : 0 < u) :
    A V u = Real.log (V u) - Real.log u + V u / 2 - Real.log (den V u) / 2 -
      Real.log (2 ^ (3 / 2 : ℝ) * π) := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hc : 0 < 2 ^ (3 / 2 : ℝ) * π := by positivity
  rw [A, F, Real.log_mul (_root_.div_pos hv (by positivity)).ne'
      (Real.rpow_pos_of_pos (hV.one_sub_mul_exp_neg_pos hu) _).ne',
    Real.log_div hv.ne' (by positivity), Real.log_mul hc.ne' hu.ne',
    Real.log_rpow (hV.one_sub_mul_exp_neg_pos hu), one_sub_mul_exp_neg,
    Real.log_mul (Real.exp_pos _).ne' hE.ne', Real.log_exp]
  ring

/-- `a' = u/E - (2 + u²) v (e^v - 1)/(4uE²)` (Comment 4). -/
lemma hasDerivAt_A (hu : 0 < u) : HasDerivAt (A V) (ad1 V u) u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have h := ((((hV.hasDerivAt_vd hu).log hv.ne').sub (Real.hasDerivAt_log hu.ne')).add
    ((hV.hasDerivAt_vd hu).div_const 2)).sub
      (((hV.hasDerivAt_den hu).log hE.ne').div_const 2) |>.sub_const
      (Real.log (2 ^ (3 / 2 : ℝ) * π))
  have heq : (fun y ↦ Real.log (V y) - Real.log y + V y / 2 - Real.log (den V y) / 2 -
      Real.log (2 ^ (3 / 2 : ℝ) * π)) =ᶠ[𝓝 u] A V := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    exact (hV.A_eq hy).symm
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [ad1, vd]
  field_simp
  simp only [den]
  ring

/-- `a''` (Comment 4, where Canfield writes only its first term). -/
lemma hasDerivAt_ad1 (hu : 0 < u) : HasDerivAt (ad1 V) (ad2 V u) u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hd := hV.hasDerivAt_vd hu
  have hden := hV.hasDerivAt_den hu
  have hnum := ((((hasDerivAt_id' u).pow 2).const_add 2).mul hd).mul (hd.exp.sub_const 1)
  have hdenom := ((hasDerivAt_id' u).const_mul 4).mul (hden.pow 2)
  have h := ((hasDerivAt_id' u).div hden hE.ne').sub
    (hnum.div hdenom (by simp only [Pi.mul_apply, Pi.pow_apply]; have := hE.ne'; positivity))
  refine h.congr_deriv ?_
  simp only [ad2, adNum, vd, Pi.mul_apply, Pi.pow_apply]
  field_simp
  simp only [den]
  ring

/-- **Canfield's (2.2)**: `e^{-v} A1 + e^{-g'} A2 = 0`, with `e^{-g'} = 1 - e^{-v}` (2.1).
Multiplied by `e^v`, it is `A1 + (e^v - 1) A2 = 0`, rational algebra in `u`, `v`, `e^v`. -/
lemma exp_neg_mul_A1_add (hu : 0 < u) :
    Real.exp (-V u) * A1 V u + (1 - Real.exp (-V u)) * A2 V u = 0 := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  simp only [A1, A2, gd2, ad1]
  rw [Real.exp_neg]
  have hP := Real.exp_pos (V u)
  field_simp
  simp only [den]
  ring

end IsSolution

end Nat.Szekeres
