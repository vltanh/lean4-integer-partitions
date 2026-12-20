module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Mellin transforms are bounded on vertical strips

* `norm_mellin_le_of_re_mem_Icc`: if the Mellin transform of `f` converges at `a` and at `b`, it is
  bounded on the strip `a ≤ Re s ≤ b`, by the sum of the integrals of `|t^{a-1} f(t)|` and
  `|t^{b-1} f(t)|`. Mathlib has the convergence on the strip and the holomorphy
  (`mellinConvergent_of_isBigO_rpow`, `mellin_differentiableAt_of_isBigO_rpow`), and no bound.
* `MeasureTheory.integrable_tsum_of_summable_integral_norm`: a series of integrable functions
  whose integrals of norms are summable is integrable (Mathlib's
  `MeasureTheory.hasSum_integral_of_summable_integral_norm` computes its integral, and Mathlib has
  no integrability lemma for it).
* `exists_norm_completedRiemannZeta₀_le`: the entire function `Λ₀` that differs from the completed
  zeta function `Λ(s) = π^{-s/2} Γ(s/2) ζ(s)` by `-1/s - 1/(1 - s)` is bounded on every vertical
  strip, being half the Mellin transform at `s/2` of a function that decays rapidly at `0` and at
  `∞` (Mathlib's `WeakFEPair.Λ₀`). This is the a priori bound with which the Phragmén-Lindelöf
  principle bounds `Λ` inside a strip from its bounds on the edges.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal

/-- **A series of integrable functions** whose integrals of norms are summable is integrable,
when it is measurable. It extends `MeasureTheory.hasSum_integral_of_summable_integral_norm`, which
computes the integral; the bound is `MeasureTheory.lintegral_tsum` and
`MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm`. -/
theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α E ι : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [Countable ι] {F : ι → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ)
    (hmeas : AEStronglyMeasurable (fun a ↦ ∑' i, F i a) μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  refine ⟨hmeas, ?_⟩
  calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
        lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm
    _ = ENNReal.ofReal (∑' i, ∫ a, ‖F i a‖ ∂μ) := by
        rw [lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm,
          ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun a ↦ norm_nonneg _) hF_sum]
        simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hF_int _)]
    _ < ∞ := ENNReal.ofReal_lt_top

/-- **A Mellin transform is bounded on vertical strips** inside its domain of convergence:
for `a ≤ Re s ≤ b`, `|M f (s)| ≤ ∫ |t^{a-1} f(t)| dt + ∫ |t^{b-1} f(t)| dt`. Mathlib bounds
`t^{σ-1}` by `t^{a-1} + t^{b-1}` in the same way inside the proof of
`mellin_hasDerivAt_of_isBigO_rpow`, and has no bound on `mellin f`. -/
theorem norm_mellin_le_of_re_mem_Icc {f : ℝ → ℂ} {a b : ℝ} (ha : MellinConvergent f a)
    (hb : MellinConvergent f b) {s : ℂ} (hs1 : a ≤ s.re) (hs2 : s.re ≤ b) :
    ‖mellin f s‖ ≤ (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖) +
      ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖ := by
  rw [← integral_add ha.norm hb.norm]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun t ↦ norm_nonneg _) (ha.norm.add hb.norm) ?_)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re]
  rw [← add_mul]
  gcongr
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))

/-- **`Λ₀` is bounded on vertical strips**: for `a ≤ b` there is `C` with `|Λ₀(s)| ≤ C` for
`a ≤ Re s ≤ b`. Mathlib has `Λ₀` entire (`differentiable_completedZeta₀`), as the Mellin transform
of `HurwitzZeta.hurwitzEvenFEPair 0`, and no bound on it. -/
theorem exists_norm_completedRiemannZeta₀_le (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C := by
  set P := HurwitzZeta.hurwitzEvenFEPair 0
  have hconv (s : ℂ) : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine ⟨((∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖) +
    ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (((b / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖) / 2, fun s h1 h2 ↦ ?_⟩
  have h : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
  rw [h, norm_div, Complex.norm_two]
  gcongr
  refine norm_mellin_le_of_re_mem_Icc (hconv _) (hconv _) ?_ ?_ <;>
    simp only [Complex.div_ofNat_re] <;> linarith
