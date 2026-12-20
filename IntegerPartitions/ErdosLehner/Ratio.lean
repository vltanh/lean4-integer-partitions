module

public import IntegerPartitions.HardyRamanujan.Basic
public import IntegerPartitions.UpperBound.Basic

/-! # The ratio `p(m - a)/p(m)`

Erdős and Lehner (§2) estimate the terms `p(n - (k + r))/p(n)` of their sieve sums with the
Hardy-Ramanujan formula `p(m) ~ e^{C√m}/(4√3 m)`, `C = π √(2/3)` (their (1.1)), and the
expansion `√(n - a) ≈ √n - a/(2√n)`. This module states both uses:

* `Nat.LimitLaw.tendsto_ratio_mul_exp`: `p(m - a)/p(m) ~ e^{-Ca/(2√m)}` along any `a = a(m)`
  with `a²/m^{3/2} → 0`. The error of the expansion is
  `0 ≥ √(m - a) - √m + a/(2√m) ≥ -a²/(2 m^{3/2})`, and the other factors are `m/(m - a) → 1`
  and the ratios of `p` to the Hardy-Ramanujan formula at `m - a` and at `m`.
* `Nat.LimitLaw.exists_ratio_bound`: the same, uniformly in `a ≤ A(m)` for an `A(m)` with
  `A(m)²/m^{3/2} → 0`, by applying the first statement to the worst `a ≤ A(m)`.
* `Nat.LimitLaw.exists_ratio_le`: the crude bound `p(m - a)/p(m) ≤ K m e^{-Ca/(2√m)}` for all
  `a ≤ m` once `m` is large, by which Erdős and Lehner bound the terms past their cutoff (their
  `Σ₂`). It comes, as theirs does, from (1.1) for every term: the ratio of `p(j)` to the
  Hardy-Ramanujan formula converges, hence is bounded over all `j ≥ 1`; with
  `√(m - a) - √m ≤ -a/(2√m)`.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, §2.
-/

@[expose] public section

open Filter Real Topology Asymptotics Finset

namespace Nat.LimitLaw

/-- The constant `C = π √(2/3)` of the Hardy-Ramanujan formula `p(m) ~ e^{C√m}/(4√3 m)`. -/
noncomputable def C : ℝ := π * √(2 / 3)

theorem C_pos : 0 < C := mul_pos pi_pos (Real.sqrt_pos.2 (by norm_num))

theorem pi_mul_sqrt (x : ℝ) : π * √(2 * x / 3) = C * √x := by
  rw [C, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  ring_nf

/-- The Hardy-Ramanujan approximation `e^{C√j}/(4√3 j)` of `p(j)`. -/
noncomputable def hrMain (j : ℕ) : ℝ := Real.exp (C * √j) / (4 * √3 * j)

theorem hrMain_pos {j : ℕ} (hj : 0 < j) : 0 < hrMain j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  unfold hrMain
  positivity

/-- The Hardy-Ramanujan formula as `p(j)/(e^{C√j}/(4√3 j)) → 1`. -/
theorem tendsto_partitionNumber_div_hrMain :
    Tendsto (fun j : ℕ ↦ (partitionNumber j : ℝ) / hrMain j) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun j hj ↦
    (hrMain_pos hj).ne')).1 (isEquivalent_partitionNumber.congr_right
      (Eventually.of_forall fun j ↦ by simp only [hrMain, pi_mul_sqrt]))
  exact h

/-- The expansion of `√(m - a)` to first order: with `s = √m > 0`, `t = √(m - a) ≥ 0`,
`t - s + a/(2s)` lies between `-a²/(2s³)` and `0`. -/
theorem sqrt_expansion {s t a : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ha : a = s ^ 2 - t ^ 2) :
    -(a ^ 2 / (2 * s * s ^ 2)) ≤ t - s + a / (2 * s) ∧ t - s + a / (2 * s) ≤ 0 := by
  subst ha
  constructor
  · have h : t - s + (s ^ 2 - t ^ 2) / (2 * s) - -((s ^ 2 - t ^ 2) ^ 2 / (2 * s * s ^ 2)) =
        t * (s - t) ^ 2 * (2 * s + t) / (2 * s * s ^ 2) := by
      field_simp
      ring
    have h0 : 0 ≤ t * (s - t) ^ 2 * (2 * s + t) / (2 * s * s ^ 2) := by positivity
    linarith
  · have h : t - s + (s ^ 2 - t ^ 2) / (2 * s) = -((s - t) ^ 2) / (2 * s) := by
      field_simp
      ring
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- `p(m - a)/p(m) · e^{Ca/(2√m)} → 1` along any `a = a(m)` with `a²/m^{3/2} → 0`: the ratio of
the Hardy-Ramanujan approximations is `(m/(m - a)) e^{C(√(m-a) - √m)}`, and
`C(√(m-a) - √m) + Ca/(2√m) → 0` by `sqrt_expansion`. -/
theorem tendsto_ratio_mul_exp {a : ℕ → ℕ}
    (ha : Tendsto (fun m : ℕ ↦ (a m : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (partitionNumber (m - a m) : ℝ) / partitionNumber m *
      Real.exp (C * a m / (2 * √m))) atTop (𝓝 1) := by
  have hm : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
  -- `a/m → 0`
  have h1 : Tendsto (fun m : ℕ ↦ (a m : ℝ) / m) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsq : Tendsto (fun m : ℕ ↦ ((a m : ℝ) / m) ^ 2) atTop (𝓝 0) := by
      have := ha.mul hinv
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [hm] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hs : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm'.le
      have hs0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm'
      field_simp
      rw [hs]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    refine this.congr fun m ↦ ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (by positivity)
  -- eventually `2 a ≤ m`
  have h2 : ∀ᶠ m : ℕ in atTop, 2 * a m ≤ m := by
    filter_upwards [hm, h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hlt
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_lt_iff₀ hm'] at hlt
    have : (2 * a m : ℝ) ≤ m := by linarith
    exact_mod_cast this
  -- `m - a → ∞`
  have h3 : Tendsto (fun m ↦ m - a m) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [h2, eventually_ge_atTop (2 * b)] with m h2 hb
    omega
  have hu1 := tendsto_partitionNumber_div_hrMain.comp h3
  have hu0 := tendsto_partitionNumber_div_hrMain
  -- `m/(m - a) → 1`
  have h4 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m - a m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ ↦ (1 - (a m : ℝ) / m)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).inv₀
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
    refine this.congr' ?_
    filter_upwards [hm, h2] with m hm h2
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2' : (2 * a m : ℝ) ≤ m := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega)]
    field_simp
  -- the error of the expansion
  set E : ℕ → ℝ := fun m ↦ C * (√((m - a m : ℕ) : ℝ) - √m) + C * a m / (2 * √m) with hE
  have h5 : Tendsto E atTop (𝓝 0) := by
    have hlow : Tendsto (fun m : ℕ ↦ -(C / 2) * ((a m : ℝ) ^ 2 / (m * √m))) atTop (𝓝 0) := by
      simpa using ha.const_mul (-(C / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hm, h2] with m hm h2
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hs := Real.sqrt_pos.2 hm'
      have hsq := Real.sq_sqrt hm'.le
      have hb := (sqrt_expansion (a := (a m : ℝ)) hs (Real.sqrt_nonneg ((m - a m : ℕ) : ℝ))
        (by rw [hsq, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega)]; ring)).1
      have : (a m : ℝ) ^ 2 / (2 * √m * √m ^ 2) = (1 / 2) * ((a m : ℝ) ^ 2 / (m * √m)) := by
        rw [hsq]
        field_simp
      rw [this] at hb
      simp only [hE]
      have hC := mul_le_mul_of_nonneg_left hb C_pos.le
      have e1 : C * (√((m - a m : ℕ) : ℝ) - √m + a m / (2 * √m)) =
          C * (√((m - a m : ℕ) : ℝ) - √m) + C * a m / (2 * √m) := by ring
      have e2 : C * -(1 / 2 * ((a m : ℝ) ^ 2 / (m * √m))) =
          -(C / 2) * ((a m : ℝ) ^ 2 / (m * √m)) := by ring
      linarith
    · filter_upwards [hm, h2] with m hm h2
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hs := Real.sqrt_pos.2 hm'
      have hsq := Real.sq_sqrt hm'.le
      have hb := (sqrt_expansion (a := (a m : ℝ)) hs (Real.sqrt_nonneg ((m - a m : ℕ) : ℝ))
        (by rw [hsq, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega)]; ring)).2
      simp only [hE]
      have hC := C_pos
      have : C * (√((m - a m : ℕ) : ℝ) - √m) + C * a m / (2 * √m) =
          C * (√((m - a m : ℕ) : ℝ) - √m + a m / (2 * √m)) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hC.le hb
  have h6 := ((hu1.div hu0 one_ne_zero).mul h4).mul ((Real.continuous_exp.tendsto 0).comp h5)
  simp only [div_one, one_mul, Real.exp_zero] at h6
  refine h6.congr' ?_
  filter_upwards [hm, h2] with m hm h2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hma : 0 < m - a m := by omega
  have hma' : (0 : ℝ) < ((m - a m : ℕ) : ℝ) := by exact_mod_cast hma
  have hp0 : (0 : ℝ) < partitionNumber m := by exact_mod_cast partitionNumber_pos m
  have hp1 : (0 : ℝ) < partitionNumber (m - a m) := by exact_mod_cast partitionNumber_pos _
  simp only [hE, hrMain, Pi.div_apply, Function.comp_apply, Real.exp_add, mul_sub,
    Real.exp_sub]
  have h3' : (0 : ℝ) < √3 := by positivity
  field_simp

/-- **The uniform ratio estimate**: if `A(m)²/m^{3/2} → 0`, then
`|p(m - a)/p(m) · e^{Ca/(2√m)} - 1| ≤ η(m)` for all `a ≤ A(m)`, with `η(m) → 0`: take for `η(m)`
the value at the worst `a ≤ A(m)`, which tends to `0` by `tendsto_ratio_mul_exp`. -/
theorem exists_ratio_bound {A : ℕ → ℕ}
    (hA : Tendsto (fun m : ℕ ↦ (A m : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ m, ∀ a ≤ A m,
      |(partitionNumber (m - a) : ℝ) / partitionNumber m * Real.exp (C * a / (2 * √m)) - 1| ≤
        η m := by
  set F : ℕ → ℕ → ℝ := fun m a ↦
    |(partitionNumber (m - a) : ℝ) / partitionNumber m * Real.exp (C * a / (2 * √m)) - 1|
  have hex : ∀ m, ∃ a ∈ range (A m + 1), ∀ b ∈ range (A m + 1), F m b ≤ F m a :=
    fun m ↦ exists_max_image _ _ ⟨0, mem_range.2 (Nat.succ_pos _)⟩
  choose a' ha' hmax using hex
  refine ⟨fun m ↦ F m (a' m), ?_, fun m a ha ↦ hmax m a (mem_range.2 (Nat.lt_succ_of_le ha))⟩
  have ha'A : ∀ m, a' m ≤ A m := fun m ↦ Nat.lt_succ_iff.1 (mem_range.1 (ha' m))
  have hlim : Tendsto (fun m : ℕ ↦ (a' m : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun m ↦ ?_)
      (fun m ↦ ?_)
    · positivity
    · dsimp only
      gcongr
      exact ha'A m
  have := ((tendsto_ratio_mul_exp hlim).sub_const 1).abs
  simpa [F] using this

/-- **The crude ratio bound**: there is `K ≥ 0` such that, once `m` is large,
`p(m - a)/p(m) ≤ K m e^{-Ca/(2√m)}` for all `a ≤ m`. Erdős and Lehner bound their `Σ₂` in this
way, `Σ₂ < n ∑ exp(-½ C n^{-½}(k + r))`, from (1.1) for every term, and so does the proof: the
ratio `p(j)/(e^{C√j}/(4√3 j))` converges (`Nat.LimitLaw.tendsto_partitionNumber_div_hrMain`),
hence is at most some `B` for every `j`, so that `p(j) ≤ (B/(4√3)) e^{C√j}` for `j ≥ 1`, while
`p(0) = 1`; for large `m`, `p(m) ≥ e^{C√m}/(8√3 m)`; and `√(m - a) - √m ≤ -a/(2√m)`. -/
theorem exists_ratio_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ a ≤ m,
    (partitionNumber (m - a) : ℝ) / partitionNumber m ≤
      K * m * Real.exp (-(C * a / (2 * √m))) := by
  obtain ⟨B, hB⟩ := tendsto_partitionNumber_div_hrMain.bddAbove_range
  have hB' : ∀ j, (partitionNumber j : ℝ) / hrMain j ≤ B := fun j ↦ hB ⟨j, rfl⟩
  have hB0 : 0 ≤ B := (div_nonneg (Nat.cast_nonneg _) (hrMain_pos one_pos).le).trans (hB' 1)
  set D := max 1 (B / (4 * √3)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have h3' : (0 : ℝ) < √3 := by positivity
  -- `p(j) ≤ D e^{C√j}` for every `j`, from (1.1)
  have hpj : ∀ j : ℕ, (partitionNumber j : ℝ) ≤ D * Real.exp (C * √j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [partitionNumber_zero] using hD1
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hM := hrMain_pos hj
      have h1 := hB' j
      rw [div_le_iff₀ hM] at h1
      have hE := Real.exp_pos (C * √j)
      calc (partitionNumber j : ℝ) ≤ B * hrMain j := h1
        _ = B / (4 * √3) * Real.exp (C * √j) / j := by
            simp only [hrMain]
            field_simp
        _ ≤ B / (4 * √3) * Real.exp (C * √j) := _root_.div_le_self (by positivity) hj'
        _ ≤ D * Real.exp (C * √j) := by gcongr; exact le_max_right _ _
  refine ⟨8 * √3 * D, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_partitionNumber_div_hrMain.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with m hm hhalf a ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : (0 : ℝ) < partitionNumber m := by exact_mod_cast partitionNumber_pos m
  have hM := hrMain_pos hm
  -- `p(m) ≥ e^{C√m}/(8√3 m)`
  have hlow : Real.exp (C * √m) / (8 * √3 * m) ≤ partitionNumber m := by
    rw [lt_div_iff₀ hM] at hhalf
    have : Real.exp (C * √m) / (8 * √3 * m) = 1 / 2 * hrMain m := by
      simp only [hrMain]
      field_simp
      ring
    linarith
  have hs := Real.sqrt_pos.2 hm'
  have hsq := Real.sq_sqrt hm'.le
  have hb := (sqrt_expansion (a := (a : ℝ)) hs (Real.sqrt_nonneg ((m - a : ℕ) : ℝ))
    (by rw [hsq, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub ha]; ring)).2
  have hexp : Real.exp (C * √((m - a : ℕ) : ℝ)) ≤
      Real.exp (C * √m) * Real.exp (-(C * a / (2 * √m))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hC := C_pos
    have := mul_le_mul_of_nonneg_left hb hC.le
    have e : C * (√((m - a : ℕ) : ℝ) - √m + a / (2 * √m)) =
        C * √((m - a : ℕ) : ℝ) - (C * √m + -(C * a / (2 * √m))) := by ring
    linarith
  have hE0 := Real.exp_pos (C * √m)
  have hD0 : 0 < D := one_pos.trans_le hD1
  rw [div_le_iff₀ hp0]
  calc (partitionNumber (m - a) : ℝ)
      ≤ D * (Real.exp (C * √m) * Real.exp (-(C * a / (2 * √m)))) :=
        (hpj (m - a)).trans (mul_le_mul_of_nonneg_left hexp hD0.le)
    _ = 8 * √3 * D * m * Real.exp (-(C * a / (2 * √m))) *
          (Real.exp (C * √m) / (8 * √3 * m)) := by
        field_simp
    _ ≤ 8 * √3 * D * m * Real.exp (-(C * a / (2 * √m))) * partitionNumber m :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

end Nat.LimitLaw
