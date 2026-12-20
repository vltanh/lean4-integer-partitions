module

public import IntegerPartitions.HardyRamanujan.GenFun
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-! # The modular transformation of the generating function of the partition numbers

For `Re z > 0`,

`P(e^{-z}) = √(z/2π) exp(π²/(6z) - z/24) P(e^{-4π²/z})`,

where `P(q) = ∑ p(m) q^m`. This is Flajolet and Sedgewick's (70),
`P(e^{-2πτ}) = √τ exp((π/12)(1/τ - τ)) P(e^{-2π/τ})`, in the variable `z = 2πτ`, and Hardy and
Ramanujan's (1.42). Since `η(τ) = e^{2πiτ/24} ∏ (1 - e^{2πiτ(n+1)}) = e^{-z/24} / P(e^{-z})` at
`τ = iz/(2π)`, it is the transformation `η(-1/τ) = (√i)⁻¹ √τ η(τ)` of Dedekind's eta function
(Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`, Flajolet and Sedgewick's Note VIII.20).

## Main statements

* `Nat.HardyRamanujan.genFun_exp_neg`: the transformation for `Re z > 0`.
* `Nat.HardyRamanujan.genFun_exp_neg_real`: its real form for `t > 0`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, (70) and Note VIII.20.
* G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math.
  Soc. (2) 17 (1918), 75-115, (1.42)-(1.43).
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace Nat.HardyRamanujan

theorem norm_exp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖cexp (-z)‖ < 1 := by
  rw [norm_exp, neg_re, Real.exp_lt_one_iff]
  linarith


/-- `η(iz/(2π)) = e^{-z/24} / P(e^{-z})`. -/
private theorem eta_I_mul (z : ℂ) (hz : 0 < z.re) :
    η (I * (z / (2 * π))) = cexp (-z / 24) * (genFun (cexp (-z)))⁻¹ := by
  have hq := norm_exp_neg_lt_one hz
  have h1 (n : ℕ) : eta_q n (I * (z / (2 * π))) = cexp (-z) ^ (n + 1) := by
    rw [eta_q_eq_pow]
    congr 2
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [ModularForm.eta]
  simp_rw [h1]
  rw [eq_inv_of_mul_eq_one_right (genFun_mul_tprod hq)]
  congr 1
  simp only [Function.Periodic.qParam]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  push_cast
  ring

/-- `√(iv) = √i √v` for `Re v > 0`. -/
private theorem sqrt_I_mul {v : ℂ} (hv : 0 < v.re) :
    Complex.sqrt (I * v) = Complex.sqrt I * Complex.sqrt v := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  rw [sqrt_eq_exp (mul_ne_zero I_ne_zero hv0), sqrt_eq_exp I_ne_zero, sqrt_eq_exp hv0,
    ← Complex.exp_add, log_mul I_ne_zero hv0]
  · ring_nf
  · have h := abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
    rw [arg_I]
    constructor <;> linarith [abs_lt.1 h]

/-- **The modular transformation** of `P(q) = ∑ p(m) q^m`: for `Re z > 0`,
`P(e^{-z}) = √(z/2π) exp(π²/(6z) - z/24) P(e^{-4π²/z})`. -/
theorem genFun_exp_neg {z : ℂ} (hz : 0 < z.re) :
    genFun (cexp (-z)) = Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * z) - z / 24) *
      genFun (cexp (-(4 * π ^ 2 / z))) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hv : 0 < (z / (2 * π)).re := by
    have h2 : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [h2, div_ofReal_re]
    exact _root_.div_pos hz (by positivity)
  have hw : 0 < (4 * π ^ 2 / z).re := by
    have h4 : (4 * (π : ℂ) ^ 2) = ((4 * π ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h4, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact _root_.div_pos (mul_pos (by positivity) hz) (normSq_pos.2 hz0)
  have hτ : I * (z / (2 * π)) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [mul_comm] using hv
  have htr := eta_comp_eq_csqrt_I_inv hτ
  have hinv : -1 / (I * (z / (2 * π))) = I * (4 * π ^ 2 / z / (2 * π)) := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp only [Function.comp_apply, hinv, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at htr
  rw [eta_I_mul z hz, eta_I_mul _ hw, sqrt_I_mul hv] at htr
  have hG := (genFun_mul_tprod (norm_exp_neg_lt_one hz))
  have hG' := (genFun_mul_tprod (norm_exp_neg_lt_one hw))
  have hG0 : genFun (cexp (-z)) ≠ 0 := left_ne_zero_of_mul_eq_one hG
  have hG'0 : genFun (cexp (-(4 * π ^ 2 / z))) ≠ 0 := left_ne_zero_of_mul_eq_one hG'
  have hI : Complex.sqrt I ≠ 0 := by
    rw [sqrt_eq_exp I_ne_zero]; exact Complex.exp_ne_zero _
  have hexp : cexp (π ^ 2 / (6 * z) - z / 24) =
      cexp (-z / 24) * (cexp (-(4 * π ^ 2 / z) / 24))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  field_simp at htr ⊢
  linear_combination htr

/-- The modular transformation on the real axis: for `t > 0`,
`P(e^{-t}) = √(t/2π) exp(π²/(6t) - t/24) P(e^{-4π²/t})`. -/
theorem genFun_exp_neg_real {t : ℝ} (ht : 0 < t) :
    genFun (Real.exp (-t)) = √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t) - t / 24) *
      genFun (Real.exp (-(4 * π ^ 2 / t))) := by
  have h := genFun_exp_neg (z := (t : ℂ)) (by simpa using ht)
  have hs : Complex.sqrt ((t : ℂ) / (2 * π)) = ((√(t / (2 * π)) : ℝ) : ℂ) := by
    have h2 : (t : ℂ) / (2 * π) = ((t / (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.sqrt_of_nonneg (by exact_mod_cast (by positivity : 0 ≤ t / (2 * π))),
      ofReal_re]
  apply Complex.ofReal_injective
  rw [ofReal_mul, ofReal_mul, ← genFun_ofReal, ← genFun_ofReal, ← hs]
  push_cast
  exact h

end Nat.HardyRamanujan
