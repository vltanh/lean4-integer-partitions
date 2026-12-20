module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The real dilogarithm

`Real.dilog z = Li₂(z) = -∫₀^z log(1 - t)/t dt`.

For `z ≤ 1` this is the dilogarithm, `∑_{k ≥ 1} z^k/k²` on `[-1, 1]`. For `z > 1`, Mathlib's
`Real.log` is `log |1 - t|`, and the integral is the real part of the complex dilogarithm. The
integrand at `t = 0` is `Real.log 1 / 0 = 0`, which does not change the integral.

## Main statements

* `Real.hasSum_dilog`: the series `∑_{k ≥ 1} z^k/k²` on `[-1, 1]`.
* `Real.dilog_one`: `Li₂(1) = π²/6`.
* `Real.dilog_one_sub_exp_neg`: `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`.
* `Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`: Landen's identity at `z = 1 - e^v`,
  `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`.
-/

@[expose] public section

namespace Real

/-- The real dilogarithm `Li₂(z) = -∫₀^z log(1 - t)/t dt`. -/
noncomputable def dilog (z : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..z, Real.log (1 - t) / t

/-- `Li₂(z) = ∑_{k ≥ 1} z^k/k²` for `|z| ≤ 1`. -/
theorem hasSum_dilog {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2) (dilog z) := by
  sorry

/-- `Li₂(1) = π²/6`. -/
theorem dilog_one : dilog 1 = π ^ 2 / 6 := by
  sorry

/-- `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`, by the substitution `t ↦ 1 - e^{-t}`. -/
theorem dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp (-v)) = ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) := by
  sorry

/-- Landen's identity at `z = 1 - e^v`: `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`. -/
theorem dilog_one_sub_exp_add_dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp v) + dilog (1 - Real.exp (-v)) = -v ^ 2 / 2 := by
  sorry

end Real
