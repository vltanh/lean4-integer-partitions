module

public import IntegerPartitions.HardyRamanujan.GenFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The partition numbers as an integral over a circle

* `Nat.HardyRamanujan.integral_genFun_mul_exp`: Cauchy's coefficient formula on the circle
  `|q| = e^{-t}`, `∫_{-π}^{π} P(e^{-(t+iθ)}) e^{n(t+iθ)} dθ = 2π p(n)`, where
  `P(q) = ∑ p(m) q^m`, by termwise integration of the series.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6.
-/

@[expose] public section

open Complex Filter Topology Finset MeasureTheory
open scoped Real

namespace Nat.HardyRamanujan

/-- `∫_{-π}^{π} e^{ikθ} dθ` is `2π` for `k = 0` and `0` otherwise. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in -π..π, cexp (k * θ * I) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · simp [hk]
    ring
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have h := intervalIntegral.integral_comp_mul_left (a := -π) (b := π)
      (fun x : ℝ ↦ cexp (x * I)) hk'
    simp only [ofReal_mul, ofReal_intCast] at h
    rw [h, mul_neg, integral_exp_mul_I_eq_sin, Real.sin_int_mul_pi]
    simp

/-- **Cauchy's coefficient formula** on the circle `|q| = e^{-t}`:
`∫_{-π}^{π} P(e^{-(t+iθ)}) e^{n(t+iθ)} dθ = 2π p(n)`. -/
theorem integral_genFun_mul_exp {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ θ in -π..π, genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I)) =
      2 * π * partitionNumber n := by
  have hq (θ : ℝ) : ‖cexp (-(t + θ * I))‖ < 1 := by simpa [Complex.norm_exp] using ht
  set F : ℕ → ℝ → ℂ := fun m θ ↦
    (partitionNumber m : ℂ) * cexp (-(t + θ * I)) ^ m * cexp (n * (t + θ * I)) with hF
  have hF' (m : ℕ) (θ : ℝ) : F m θ = (partitionNumber m : ℂ) * cexp (((n : ℤ) - m : ℤ) * t) *
      cexp (((n : ℤ) - m : ℤ) * θ * I) := by
    simp only [hF, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint (m : ℕ) :
      ∫ θ in -π..π, F m θ = if m = n then (2 * π * partitionNumber n : ℂ) else 0 := by
    simp_rw [hF']
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    split_ifs with h1 h2 h2
    · subst h2; simp; ring
    · omega
    · omega
    · simp
  have hsum : HasSum (fun m ↦ ∫ θ in -π..π, F m θ) (2 * π * partitionNumber n) := by
    simp_rw [hint]
    exact hasSum_ite_eq n (2 * π * partitionNumber n : ℂ)
  have hbound (m : ℕ) (θ : ℝ) :
      ‖F m θ‖ = partitionNumber m * Real.exp (-t) ^ m * Real.exp (n * t) := by
    simp only [hF, norm_mul, norm_pow, Complex.norm_natCast, norm_exp]
    simp
  have hsummable : Summable fun m ↦ (partitionNumber m : ℝ) * Real.exp (-t) ^ m *
      Real.exp (n * t) :=
    (summable_partitionNumber_mul_pow_real (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_right _
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ ↦ genFun (cexp (-(t + θ * I))) * cexp (n * (t + θ * I)))
    (fun m θ ↦ (partitionNumber m : ℝ) * Real.exp (-t) ^ m * Real.exp (n * t))
    (fun m ↦ (by simp only [hF]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun θ _ ↦ (hbound m θ).le)
    (ae_of_all _ fun θ _ ↦ hsummable) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hasSum_genFun (hq θ)).mul_right _)
  exact h.unique hsum

end Nat.HardyRamanujan
