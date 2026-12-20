module

public import IntegerPartitions.Analysis.Gamma
public import IntegerPartitions.Analysis.MellinBound
public import IntegerPartitions.HardyRamanujan.GenFun
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The logarithm of the generating function and its Mellin transform

Flajolet and Sedgewick's step (i) of Example VIII.8 starts from

`L(t) = log P(e^{-t}) = ∑_{m ≥ 1} e^{-mt}/(m(1 - e^{-mt})) = ∑_{m, k ≥ 1} e^{-mkt}/m`,

a harmonic sum (their Appendix B.7, (45)) with base function `e^{-x}/(1 - e^{-x})`, amplitudes `1/m`
and frequencies `m`. By the harmonic sum rule and the Mellin pair `e^{-x} ↦ Γ(s)` (their (46),
summed over `k`), its Mellin transform on the fundamental strip `Re s > 1` is

`L*(s) = Γ(s) ζ(s) ζ(s+1)`,

and the inversion theorem (their (47)) recovers `L` from `L*` on the line `Re s = 2`.

The analysis of the central region uses `L(t)` for complex `t` in a sector `|arg t| < π/2`.
For `Re t > 0` the function `x ↦ L(xt)` of a real `x > 0` is the harmonic sum of the base
functions `e^{-xt}` of Mellin transform `(1/t)^s Γ(s)`
(`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`, the scaling rule of B.7 with the complex
factor `t`), so its Mellin transform is `(1/t)^s L*(s)`, and the inversion theorem at `x = 1` gives
`L(t) = (1/2π) ∫ (1/t)^{2+iy} L*(2+iy) dy`.

## Main statements

* `Nat.HardyRamanujan.logGenFun`: `L(t)`, with its double series
  (`Nat.HardyRamanujan.hasSum_logGenFunTerm`), its continuity on `Re t > 0` and
  `exp L(t) = P(e^{-t})` (`Nat.HardyRamanujan.exp_logGenFun`, Flajolet and Sedgewick's (62)).
* `Nat.HardyRamanujan.hasMellin_logGenFun`: the Mellin transform of `x ↦ L(xt)` is
  `(1/t)^s Γ(s) ζ(s) ζ(s+1)` for `Re s > 1`.
* `Nat.HardyRamanujan.logGenFun_eq_integral`: the inversion on the line `Re s = 2`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, Example VIII.8 (i), and Appendix B.7, (44)-(47).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set
open scoped Real

namespace Nat.HardyRamanujan

/-- Flajolet and Sedgewick's `L(t) = log P(e^{-t}) = ∑_{m ≥ 1} e^{-mt}/(m(1 - e^{-mt}))`, for
`Re t > 0`. -/
noncomputable def logGenFun (t : ℂ) : ℂ :=
  ∑' m : ℕ, cexp (-((m + 1) * t)) / ((m + 1) * (1 - cexp (-((m + 1) * t))))

/-- The terms `e^{-mkt}/m` (`m, k ≥ 1`) of the double series of `L(t)`. -/
noncomputable def logGenFunTerm (t : ℂ) (p : ℕ × ℕ) : ℂ :=
  cexp (-((p.1 + 1) * (p.2 + 1) * t)) / (p.1 + 1)

section Series

variable {t : ℂ}

theorem norm_logGenFunTerm (t : ℂ) (p : ℕ × ℕ) :
    ‖logGenFunTerm t p‖ = Real.exp (-((p.1 + 1) * (p.2 + 1) * t.re)) / (p.1 + 1) := by
  rw [logGenFunTerm, norm_div, norm_exp]
  congr 1
  · simp
  · exact_mod_cast Complex.norm_natCast (p.1 + 1)

/-- `|e^{-mkt}/m| ≤ r^{m+k-1}` with `r = e^{-Re t}`, as `mk ≥ m + k - 1`. -/
theorem norm_logGenFunTerm_le (ht : 0 ≤ t.re) (p : ℕ × ℕ) :
    ‖logGenFunTerm t p‖ ≤ Real.exp (-t.re) ^ p.1 * Real.exp (-t.re) ^ p.2 * Real.exp (-t.re) := by
  rw [norm_logGenFunTerm, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
    ← Real.exp_add]
  have h1 : (1 : ℝ) ≤ p.1 + 1 := by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]
  refine (_root_.div_le_self (Real.exp_pos _).le h1).trans (Real.exp_le_exp.2 ?_)
  have h2 : (0 : ℝ) ≤ p.1 * p.2 := by positivity
  nlinarith

theorem summable_norm_logGenFunTerm (ht : 0 < t.re) :
    Summable fun p ↦ ‖logGenFunTerm t p‖ := by
  have hr : Real.exp (-t.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-t.re)).le hr
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_logGenFunTerm_le ht.le)
    ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_right _)

/-- The inner sums of the double series: `∑_{k ≥ 1} e^{-mkt}/m = e^{-mt}/(m(1 - e^{-mt}))`. -/
theorem hasSum_logGenFunTerm_fiber (ht : 0 < t.re) (m : ℕ) :
    HasSum (fun k ↦ logGenFunTerm t (m, k))
      (cexp (-((m + 1) * t)) / ((m + 1) * (1 - cexp (-((m + 1) * t))))) := by
  set q := cexp (-((m + 1) * t)) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp, Real.exp_lt_one_iff]
    have : 0 < ((m : ℂ) + 1).re * t.re := by
      have : ((m : ℂ) + 1).re = m + 1 := by simp
      rw [this]; positivity
    simpa [mul_re] using this
  have h := ((hasSum_geometric_of_norm_lt_one hq1).mul_left q).div_const ((m : ℂ) + 1)
  have hq0 : 1 - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    simp [← h0] at hq1
  convert h using 1
  · ext k
    rw [show q * q ^ k = q ^ (k + 1) by ring, hq, ← Complex.exp_natCast_mul, logGenFunTerm]
    congr 2
    push_cast
    ring
  · field_simp

/-- **The double series**: `L(t) = ∑_{m, k ≥ 1} e^{-mkt}/m` for `Re t > 0`. -/
theorem hasSum_logGenFunTerm (ht : 0 < t.re) : HasSum (logGenFunTerm t) (logGenFun t) := by
  have hs := (summable_norm_logGenFunTerm ht).of_norm
  have h := hs.hasSum.prod_fiberwise (hasSum_logGenFunTerm_fiber ht)
  rw [logGenFun, h.tsum_eq]
  exact hs.hasSum

theorem continuousOn_logGenFun : ContinuousOn logGenFun {t | 0 < t.re} := by
  intro t₀ (ht₀ : 0 < t₀.re)
  set ε := t₀.re / 2 with hεdef
  have hε : 0 < ε := by positivity
  set V : Set ℂ := {t | ε < t.re}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_re
  have h₀ : t₀ ∈ V := show ε < t₀.re by linarith
  have hr : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-ε)).le hr
  have hcont : ContinuousOn (fun t ↦ ∑' p, logGenFunTerm t p) V := by
    refine continuousOn_tsum (fun p ↦ by unfold logGenFunTerm; fun_prop)
      ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_right
        (Real.exp (-ε))) fun p t (ht : ε < t.re) ↦ ?_
    refine (norm_logGenFunTerm_le (by linarith) p).trans ?_
    have : Real.exp (-t.re) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by linarith)
    gcongr
  refine ((hcont.continuousAt (hV.mem_nhds h₀)).congr ?_).continuousWithinAt
  filter_upwards [hV.mem_nhds h₀] with t (ht : ε < t.re)
  exact (hasSum_logGenFunTerm (by linarith)).tsum_eq

/-- **`exp L(t) = P(e^{-t})`** for `Re t > 0` (Flajolet and Sedgewick, (62)): by the series of
`-log(1 - q^k)`, `log P(q) = ∑_k ∑_j q^{kj}/j`, which is the double series of `L` summed in the
other order. -/
theorem exp_logGenFun (ht : 0 < t.re) : cexp (logGenFun t) = genFun (cexp (-t)) := by
  set q := cexp (-t) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp, Real.exp_lt_one_iff]
    simpa using ht
  have hqk (k : ℕ) : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq1 (Nat.succ_ne_zero k)
  have hswap : HasSum (logGenFunTerm t ∘ Prod.swap) (logGenFun t) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hasSum_logGenFunTerm ht)
  have hfib (k : ℕ) : HasSum (fun j ↦ (logGenFunTerm t ∘ Prod.swap) (k, j))
      (-Complex.log (1 - q ^ (k + 1))) := by
    convert hasSum_taylorSeries_neg_log' (hqk k) using 1
    ext j
    simp only [Function.comp_apply, Prod.swap_prod_mk, logGenFunTerm, hq,
      ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hlog := hswap.prod_fiberwise hfib
  have hprod := hlog.cexp
  have hfun : (cexp ∘ fun k : ℕ ↦ -Complex.log (1 - q ^ (k + 1))) =
      fun k ↦ (1 - q ^ (k + 1))⁻¹ := by
    ext k
    have h0 : 1 - q ^ (k + 1) ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      have := hqk k
      rw [← h0, norm_one] at this
      exact lt_irrefl _ this
    simp [Complex.exp_neg, Complex.exp_log h0]
  rw [hfun] at hprod
  exact hprod.unique (hasProd_genFun hq1)

end Series

section Mellin

variable {t : ℂ}

/-- `(1/(mkt))^s/m = (1/t)^s m^{-(s+1)} k^{-s}` (`m, k ≥ 1`). -/
private theorem cpow_aux (m k : ℕ) (s t : ℂ) :
    (1 / ((((m + 1) * (k + 1) : ℕ) : ℂ) * t)) ^ s / ((m : ℂ) + 1) =
      (1 / t) ^ s * (1 / ((m : ℂ) + 1) ^ (s + 1) * (1 / ((k : ℂ) + 1) ^ s)) := by
  have hN : (0 : ℝ) ≤ 1 / (((m + 1) * (k + 1) : ℕ) : ℝ) := by positivity
  have h1 : 1 / ((((m + 1) * (k + 1) : ℕ) : ℂ) * t) =
      ((1 / (((m + 1) * (k + 1) : ℕ) : ℝ) : ℝ) : ℂ) * (1 / t) := by
    push_cast
    field_simp
  have hm0 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hk0 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h2 : (((1 / (((m + 1) * (k + 1) : ℕ) : ℝ) : ℝ) : ℂ)) ^ s =
      1 / (((m : ℂ) + 1) ^ s * ((k : ℂ) + 1) ^ s) := by
    rw [ofReal_div, ofReal_one, one_div, inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm), one_div]
    congr 1
    rw [ofReal_natCast, Nat.cast_mul, natCast_mul_cpow]
    push_cast
    rfl
  have h3 : ((m : ℂ) + 1) ^ (s + 1) = ((m : ℂ) + 1) ^ s * ((m : ℂ) + 1) := by
    rw [cpow_add _ _ hm0, cpow_one]
  rw [h1, ofReal_mul_cpow hN, h2, h3]
  field_simp

/-- The real form of `cpow_aux`. -/
private theorem rpow_aux (m k : ℕ) (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    (1 / ((((m + 1) * (k + 1) : ℕ) : ℝ) * c)) ^ σ / ((m : ℝ) + 1) =
      (1 / c) ^ σ * (1 / ((m : ℝ) + 1) ^ (σ + 1) * (1 / ((k : ℝ) + 1) ^ σ)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hk : (0 : ℝ) < k + 1 := by positivity
  push_cast
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, Real.mul_rpow (by positivity) hc.le,
    Real.mul_rpow hm.le hk.le, Real.div_rpow zero_le_one hc.le, Real.one_rpow, Real.rpow_add hm,
    Real.rpow_one]
  field_simp

/-- From `Complex.norm_natCast_cpow_of_pos`. -/
private theorem norm_one_div_natCast_add_one_cpow (n : ℕ) (w : ℂ) :
    ‖1 / ((n : ℂ) + 1) ^ w‖ = 1 / ((n : ℝ) + 1) ^ w.re := by
  rw [norm_div, norm_one, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
    norm_natCast_cpow_of_pos n.succ_pos]
  push_cast
  rfl

/-- The series of `ζ(w)` and its absolute convergence, from Mathlib's
`zeta_eq_tsum_one_div_nat_add_one_cpow` and `Complex.summable_one_div_nat_cpow`. -/
private theorem hasSum_zeta {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ w) (riemannZeta w) ∧
      Summable fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ w‖ := by
  have hs : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ w := by
    exact_mod_cast (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hw)
  exact ⟨zeta_eq_tsum_one_div_nat_add_one_cpow hw ▸ hs.hasSum, hs.norm⟩

/-- **The harmonic sum rule** (Flajolet and Sedgewick, Appendix B.7, (45) and (46)): for
`Re t > 0` and `Re s > 1`, the Mellin transform of `x ↦ L(xt)` is `(1/t)^s Γ(s) ζ(s) ζ(s+1)`.
Termwise, `∫₀^∞ x^{s-1} e^{-mkxt}/m dx = (1/(mkt))^s Γ(s)/m`
(`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`), summed over `m, k ≥ 1`. -/
theorem hasMellin_logGenFun (ht : 0 < t.re) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x : ℝ ↦ logGenFun (x * t)) s
      ((1 / t) ^ s * (Gamma s * riemannZeta s * riemannZeta (s + 1))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set F : ℕ × ℕ → ℝ → ℂ := fun p x ↦ (x : ℂ) ^ (s - 1) • logGenFunTerm (x * t) p with hF
  set A : ℕ → ℂ := fun m ↦ 1 / ((m : ℂ) + 1) ^ (s + 1)
  set B : ℕ → ℂ := fun k ↦ 1 / ((k : ℂ) + 1) ^ s
  have hs0 : 0 < s.re := by linarith
  have hb (p : ℕ × ℕ) : 0 < ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * t).re := by
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    positivity
  have hterm (p : ℕ × ℕ) (x : ℝ) : F p x = (x : ℂ) ^ (s - 1) *
      cexp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * t * x)) / ((p.1 : ℂ) + 1) := by
    simp only [hF, logGenFunTerm, smul_eq_mul]
    push_cast
    ring_nf
  have hnormF (p : ℕ × ℕ) {x : ℝ} (hx : 0 < x) : ‖F p x‖ = x ^ (s.re - 1) *
      Real.exp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t.re * x)) / ((p.1 : ℝ) + 1) := by
    rw [hterm, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]
    congr 1
    · simp
    · exact_mod_cast Complex.norm_natCast (p.1 + 1)
  have hcont (p : ℕ × ℕ) : ContinuousOn (F p) (Ioi 0) := by
    intro x (hx : 0 < x)
    simp only [hF, logGenFunTerm]
    exact ((continuousAt_ofReal_cpow_const x _ (Or.inr hx.ne')).smul
      (by fun_prop)).continuousWithinAt
  have hint (p : ℕ × ℕ) : Integrable (F p) μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 1)
      (b := (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t.re) (by linarith) (zero_lt_one' ℝ)
      (by positivity)
    refine Integrable.mono' (h.div_const ((p.1 : ℝ) + 1))
      ((hcont p).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) ↦ ?_)
    rw [hnormF p hx, Real.rpow_one]
    ring_nf
    rfl
  have hnorm (p : ℕ × ℕ) : ∫ x, ‖F p x‖ ∂μ =
      Real.Gamma s.re * (1 / t.re) ^ s.re * (‖A p.1‖ * ‖B p.2‖) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) ↦ hnormF p hx),
      integral_div]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs0
      (r := (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t.re) (by positivity)
    rw [h, mul_div_right_comm, rpow_aux _ _ _ ht]
    simp only [A, B, norm_one_div_natCast_add_one_cpow, add_re, one_re]
    ring
  have hAB : HasSum (fun p : ℕ × ℕ ↦ A p.1 * B p.2) (riemannZeta (s + 1) * riemannZeta s) := by
    have hA := hasSum_zeta (w := s + 1) (by simp; linarith)
    have hB := hasSum_zeta (w := s) hs
    exact hA.1.mul hB.1 (summable_mul_of_summable_norm hA.2 hB.2)
  have hsum : Summable fun p ↦ ∫ x, ‖F p x‖ ∂μ := by
    simp_rw [hnorm]
    have hA := (hasSum_zeta (w := s + 1) (by simp; linarith)).2
    have hB := (hasSum_zeta (w := s) hs).2
    exact (hA.mul_of_nonneg hB (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).mul_left _
  have hval (p : ℕ × ℕ) : ∫ x, F p x ∂μ = Gamma s * (1 / t) ^ s * (A p.1 * B p.2) := by
    simp_rw [hterm]
    rw [integral_div, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs0 (hb p), mul_comm _ (Gamma s),
      mul_div_assoc, cpow_aux]
    simp only [A, B]
    ring
  have heq : ∀ x ∈ Ioi (0 : ℝ), ∑' p, F p x = (x : ℂ) ^ (s - 1) • logGenFun (x * t) := by
    intro x (hx : 0 < x)
    have hxt : 0 < ((x : ℂ) * t).re := by simpa using mul_pos hx ht
    exact ((hasSum_logGenFunTerm hxt).const_smul _).tsum_eq
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' p, F p x) μ := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ (heq x hx).symm))
    intro x (hx : 0 < x)
    refine ((continuousAt_ofReal_cpow_const x _ (Or.inr hx.ne')).smul ?_).continuousWithinAt
    have hxt : 0 < ((x : ℂ) * t).re := by simpa using mul_pos hx ht
    exact ContinuousAt.comp (g := logGenFun) (f := fun x : ℝ ↦ (x : ℂ) * t)
      (continuousOn_logGenFun.continuousAt ((isOpen_lt continuous_const
        continuous_re).mem_nhds hxt)) (by fun_prop)
  have hI := integrable_tsum_of_summable_integral_norm hint hsum hmeas
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  refine ⟨?_, ?_⟩
  · exact (hI.congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ heq)) :)
  · rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi heq]
    refine hS.unique ?_
    simp_rw [hval]
    convert hAB.mul_left (Gamma s * (1 / t) ^ s) using 1
    ring

/-- `|ζ(w)| ≤ 2` for `Re w ≥ 2`: `|ζ(w)| ≤ ∑ n^{-2} = π²/6`, from the series
`zeta_eq_tsum_one_div_nat_add_one_cpow` and `hasSum_zeta_two`. Mathlib has no bound on `|ζ|`. -/
theorem norm_riemannZeta_le_two {w : ℂ} (hw : 2 ≤ w.re) : ‖riemannZeta w‖ ≤ 2 := by
  have h1 := hasSum_zeta (w := w) (by linarith)
  have h2 := hasSum_zeta (w := 2) (by norm_num)
  have h2' : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 : ℝ)) (π ^ 2 / 6) := by
    have h0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    rw [h0, sub_zero] at this
    convert this using 2 with n
    rw [Real.rpow_two]
    push_cast
    rfl
  rw [← h1.1.tsum_eq]
  refine (norm_tsum_le_tsum_norm h1.2).trans ?_
  refine (Summable.tsum_le_tsum (fun n ↦ ?_) h1.2 h2'.summable).trans ?_
  · rw [norm_one_div_natCast_add_one_cpow]
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn hw)
  · rw [h2'.tsum_eq]
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]

/-- `|(1/t)^{σ+iy}| = |t|^{-σ} e^{y arg t}` for `Re t > 0`, from Mathlib's
`Complex.norm_cpow_of_ne_zero` and `Complex.arg_inv`. -/
theorem norm_one_div_cpow (ht : 0 < t.re) (σ y : ℝ) :
    ‖(1 / t) ^ ((σ : ℂ) + y * I)‖ = ‖t‖ ^ (-σ) * Real.exp (arg t * y) := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have harg : arg t ≠ π := by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
    intro h; rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  rw [norm_cpow_of_ne_zero (one_div_ne_zero ht0), one_div, arg_inv, norm_inv,
    Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  simp [harg, div_eq_mul_inv, ← Real.exp_neg]

/-- On the line `Re s = 2`:
`|(1/t)^s Γ(s) ζ(s) ζ(s+1)| ≤ 12 |t|^{-2} (1+|y|)² e^{-(π/2 - |arg t|)|y|}`. -/
theorem norm_mellin_logGenFun_two_le (ht : 0 < t.re) (y : ℝ) :
    ‖(1 / t) ^ ((2 : ℂ) + y * I) * (Gamma (2 + y * I) * riemannZeta (2 + y * I) *
        riemannZeta (2 + y * I + 1))‖ ≤
      12 * ‖t‖ ^ (-(2 : ℝ)) * ((1 + |y|) ^ 2 * Real.exp (-((π / 2 - |arg t|) * |y|))) := by
  have h1 := norm_one_div_cpow ht 2 y
  push_cast at h1
  rw [norm_mul, norm_mul, norm_mul, h1]
  have hz1 : ‖riemannZeta (2 + y * I)‖ ≤ 2 := norm_riemannZeta_le_two (by simp)
  have hz2 : ‖riemannZeta (2 + y * I + 1)‖ ≤ 2 := norm_riemannZeta_le_two (by norm_num)
  have hG := norm_Gamma_two_add_mul_I_le y
  have he : Real.exp (arg t * y) ≤ Real.exp (|arg t| * |y|) :=
    Real.exp_le_exp.2 (by rw [← abs_mul]; exact le_abs_self _)
  have hexp : Real.exp (|arg t| * |y|) * Real.exp (-(π * |y|) / 2) =
      Real.exp (-((π / 2 - |arg t|) * |y|)) := by rw [← Real.exp_add]; ring_nf
  calc ‖t‖ ^ (-(2 : ℝ)) * Real.exp (arg t * y) *
        (‖Gamma (2 + y * I)‖ * ‖riemannZeta (2 + y * I)‖ * ‖riemannZeta (2 + y * I + 1)‖)
      ≤ ‖t‖ ^ (-(2 : ℝ)) * Real.exp (|arg t| * |y|) *
        (3 * (1 + |y|) ^ 2 * Real.exp (-(π * |y|) / 2) * 2 * 2) := by gcongr
    _ = _ := by rw [← hexp]; ring

/-- **The inversion theorem** (Flajolet and Sedgewick, Appendix B.7, (47)) for `L`: for
`Re t > 0`, `L(t) = (1/2π) ∫ (1/t)^{2+iy} Γ(2+iy) ζ(2+iy) ζ(3+iy) dy`, from Mathlib's
`mellinInv_mellin_eq` at `x = 1` for the function `x ↦ L(xt)`. -/
theorem logGenFun_eq_integral (ht : 0 < t.re) :
    logGenFun t = (1 / (2 * π) : ℝ) • ∫ y : ℝ, (1 / t) ^ ((2 : ℂ) + y * I) *
      (Gamma (2 + y * I) * riemannZeta (2 + y * I) * riemannZeta (2 + y * I + 1)) := by
  set g : ℝ → ℂ := fun x ↦ logGenFun (x * t) with hg
  have hM (y : ℝ) : mellin g ((2 : ℝ) + y * I) = (1 / t) ^ ((2 : ℂ) + y * I) *
      (Gamma (2 + y * I) * riemannZeta (2 + y * I) * riemannZeta (2 + y * I + 1)) := by
    have := (hasMellin_logGenFun ht (s := (2 : ℝ) + y * I) (by simp)).2
    push_cast at this ⊢
    exact this
  have hconv : MellinConvergent g (2 : ℝ) :=
    (hasMellin_logGenFun ht (s := (2 : ℝ)) (by simp)).1
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  have hint : VerticalIntegrable (mellin g) 2 := by
    unfold VerticalIntegrable
    simp_rw [hM]
    refine Integrable.mono' (((integrable_one_add_abs_pow_mul_exp_neg_mul_abs 2
      (c := π / 2 - |arg t|) (by linarith)).const_mul (12 * ‖t‖ ^ (-(2 : ℝ))))) ?_
      (Eventually.of_forall (norm_mellin_logGenFun_two_le ht))
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun y ↦ ?_)
    have hs : (2 : ℂ) + y * I ∈ {s : ℂ | 0 < s.re} := by simp
    refine ContinuousAt.mul ?_ (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
    · exact (continuousAt_const_cpow (one_div_ne_zero fun h ↦ by simp [h] at ht)).comp
        (by fun_prop)
    · refine (differentiableAt_Gamma _ fun m h ↦ ?_).continuousAt.comp (by fun_prop)
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · refine (differentiableAt_riemannZeta fun h ↦ ?_).continuousAt.comp (by fun_prop)
      have := congrArg re h
      simp at this
    · refine (differentiableAt_riemannZeta fun h ↦ ?_).continuousAt.comp (by fun_prop)
      have := congrArg re h
      simp at this
  have hcont : ContinuousAt g 1 := by
    have h1 : (0 : ℝ) < ((1 : ℝ) * t).re := by simpa using ht
    exact ContinuousAt.comp (g := logGenFun) (f := fun x : ℝ ↦ (x : ℂ) * t)
      (continuousOn_logGenFun.continuousAt ((isOpen_lt continuous_const
        continuous_re).mem_nhds (by simpa using ht))) (by fun_prop)
  have h := mellinInv_mellin_eq 2 g one_pos hconv hint hcont
  simp only [hg, ofReal_one, one_mul] at h
  rw [← h, mellinInv]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [ofReal_one, one_cpow, one_smul]
  exact hM y

end Mellin

end Nat.HardyRamanujan
