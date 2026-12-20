module

public import IntegerPartitions.ErdosLehner.Ratio
public import IntegerPartitions.ErdosLehner.Sieve

/-! # The sieve sums of Erdős and Lehner

With `C = π √(2/3)` and `k = k(m)` such that `(k - C⁻¹ √m log m)/√m → x`, the sieve sums
`S_r = S'_r / p(m)`, `S'_r = ∑_{T ⊆ (k, m], #T = r} #{π ⊢ m | T ⊆ π}`, satisfy

`S_r → λ^r / r!`, `λ = (2/C) e^{-Cx/2}`

(Erdős and Lehner, (2.3)-(2.5)). Erdős and Lehner write out `S₁` and `S₂` and obtain the other
`S_r` "similarly"; their argument, for every `r`, reads as follows. By
`Nat.LimitLaw.sum_injective_eq_factorial_smul`, `r! S_r` is the sum over the ordered `r`-tuples
`(t_1, …, t_r)` of distinct parts in `(k, m]` of `p(m - ∑ t_i)/p(m)` (zero when `∑ t_i > m`). With
`c = C/(2√m)` and `y_t = e^{-ct}`:

* on the tuples with every `t_i ≤ k + R`, `R = ⌈√m log² m⌉`, the term is `∏ y_{t_i}` up to a
  factor `1 + o(1)` (`Nat.LimitLaw.exists_ratio_bound`), and the sum of `∏ y_{t_i}` over all these
  tuples is `(∑_{k < t ≤ k+R} y_t)^r`, a power of a geometric sum, which tends to `λ^r`: this is
  their `Σ₁`;
* the tuples with some `t_i > k + R` contribute at most
  `8√3 m ((∑_{k < t ≤ m} y_t)^r - (∑_{k < t ≤ k+R} y_t)^r) = O(m² e^{-(C/2) log² m}) → 0`, by the
  crude bound `Nat.LimitLaw.eventually_ratio_le`: this is their `Σ₂`;
* the tuples with a repeated entry, which the sum over all tuples counts and `r! S_r` does not,
  weigh at most `r² e^{-ck} (∑ y_t)^{r-1} → 0` (`Nat.LimitLaw.sum_not_injective_le`): these are
  their diagonal terms `Σ₃`, `Σ₄`.

Departure from the source: Erdős and Lehner cut at `r ≤ n^{3/4}`, where the expansion
`√(n - k - r) ≈ √n - (k + r)/(2√n)` has an error `O((k + r)²/n^{3/2})` that is not `o(1)`. The cut
is at `R = ⌈√m log² m⌉` instead, where the error is `O(log⁴ m/√m)` and the tail past `R` is still
negligible.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, §2.
-/

@[expose] public section

open Filter Real Topology Finset Function

namespace Nat.LimitLaw

/-! ### Finite bounds -/

theorem pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (r : ℕ) :
    a ^ r - b ^ r ≤ r * a ^ (r - 1) * (a - b) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab)
  calc ∑ i ∈ range r, a ^ i * b ^ (r - 1 - i)
      ≤ ∑ i ∈ range r, a ^ (r - 1) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi := mem_range.1 hi
        calc a ^ i * b ^ (r - 1 - i) ≤ a ^ i * a ^ (r - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab _) (pow_nonneg (hb.trans hab) _)
          _ = a ^ (r - 1) := by rw [← pow_add]; congr 1; omega
    _ = r * a ^ (r - 1) := by simp

/-- The upper bound on a sum over the injective tuples: weights at most `a ∏ y` on the tuples in
`G`, at most `b ∏ y` on the others. -/
theorem sum_injective_le (X G : Finset ℕ) (hGX : G ⊆ X) (r : ℕ) (w y : ℕ → ℝ)
    (hy : ∀ j ∈ X, 0 ≤ y j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hwG : ∀ f ∈ Fintype.piFinset (fun _ : Fin r ↦ G), Injective f →
      w (∑ i, f i) ≤ a * ∏ i, y (f i))
    (hwX : ∀ f ∈ Fintype.piFinset (fun _ : Fin r ↦ X), Injective f →
      w (∑ i, f i) ≤ b * ∏ i, y (f i)) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ X) with Injective f, w (∑ i, f i) ≤
      a * (∑ j ∈ G, y j) ^ r + b * ((∑ j ∈ X, y j) ^ r - (∑ j ∈ G, y j) ^ r) := by
  set XX := Fintype.piFinset (fun _ : Fin r ↦ X)
  set GG := Fintype.piFinset (fun _ : Fin r ↦ G)
  have hGG : GG ⊆ XX := Fintype.piFinset_subset _ _ fun _ ↦ hGX
  have hP : ∀ f ∈ XX, 0 ≤ ∏ i, y (f i) :=
    fun f hf ↦ prod_nonneg fun i _ ↦ hy _ (Fintype.mem_piFinset.1 hf i)
  set B : (Fin r → ℕ) → ℝ := fun f ↦ if f ∈ GG then a * ∏ i, y (f i) else b * ∏ i, y (f i)
  have hB : ∀ f ∈ XX, 0 ≤ B f := fun f hf ↦ by
    simp only [B]
    split_ifs
    · exact mul_nonneg ha (hP f hf)
    · exact mul_nonneg hb (hP f hf)
  have hsplit : ∑ f ∈ XX, B f = a * ∑ f ∈ GG, ∏ i, y (f i) +
      b * (∑ f ∈ XX, ∏ i, y (f i) - ∑ f ∈ GG, ∏ i, y (f i)) := by
    rw [← sum_sdiff hGG, ← sum_sdiff hGG (f := fun f ↦ ∏ i, y (f i)), add_sub_cancel_right,
      mul_sum, mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun f hf ↦ by simp [B, hf]
    · exact sum_congr rfl fun f hf ↦ by simp [B, (mem_sdiff.1 hf).2]
  calc ∑ f ∈ XX with Injective f, w (∑ i, f i)
      ≤ ∑ f ∈ XX with Injective f, B f := by
        refine sum_le_sum fun f hf ↦ ?_
        obtain ⟨hf, hinj⟩ := mem_filter.1 hf
        simp only [B]
        split_ifs with hG
        · exact hwG f hG hinj
        · exact hwX f hf hinj
    _ ≤ ∑ f ∈ XX, B f := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ ↦ hB f hf
    _ = _ := by rw [hsplit, ← sum_pow', ← sum_pow']

/-- The lower bound on a sum over the injective tuples: nonnegative weights, at least `a ∏ y` on
the tuples in `G`, less the tuples with a repeated entry. -/
theorem le_sum_injective (X G : Finset ℕ) (hGX : G ⊆ X) (r : ℕ) (w y : ℕ → ℝ)
    (hy : ∀ j ∈ G, 0 ≤ y j) {a ymax : ℝ} (ha : 0 ≤ a) (hymax0 : 0 ≤ ymax)
    (hymax : ∀ j ∈ G, y j ≤ ymax)
    (hw0 : ∀ f ∈ Fintype.piFinset (fun _ : Fin r ↦ X), Injective f → 0 ≤ w (∑ i, f i))
    (hwG : ∀ f ∈ Fintype.piFinset (fun _ : Fin r ↦ G), Injective f →
      a * ∏ i, y (f i) ≤ w (∑ i, f i)) :
    a * ((∑ j ∈ G, y j) ^ r - r ^ 2 * ymax * (∑ j ∈ G, y j) ^ (r - 1)) ≤
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ X) with Injective f, w (∑ i, f i) := by
  set XX := Fintype.piFinset (fun _ : Fin r ↦ X)
  set GG := Fintype.piFinset (fun _ : Fin r ↦ G)
  have hGG : GG ⊆ XX := Fintype.piFinset_subset _ _ fun _ ↦ hGX
  have hdiag := sum_not_injective_le G hy hymax0 hymax r
  have hsum := sum_filter_add_sum_filter_not GG (fun f ↦ Injective f) (fun f ↦ ∏ i, y (f i))
  have hpow : (∑ j ∈ G, y j) ^ r = ∑ f ∈ GG, ∏ i, y (f i) := sum_pow' _ _ _
  rw [hpow]
  calc a * (∑ f ∈ GG, ∏ i, y (f i) - r ^ 2 * ymax * (∑ j ∈ G, y j) ^ (r - 1))
      ≤ a * ∑ f ∈ GG with Injective f, ∏ i, y (f i) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
    _ = ∑ f ∈ GG with Injective f, a * ∏ i, y (f i) := mul_sum _ _ _
    _ ≤ ∑ f ∈ GG with Injective f, w (∑ i, f i) := by
        refine sum_le_sum fun f hf ↦ ?_
        obtain ⟨hf, hinj⟩ := mem_filter.1 hf
        exact hwG f hf hinj
    _ ≤ ∑ f ∈ XX with Injective f, w (∑ i, f i) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hGG) fun f hf _ ↦ ?_
        obtain ⟨hf, hinj⟩ := mem_filter.1 hf
        exact hw0 f hf hinj

/-! ### The sieve sums as sums over tuples -/

/-- The term `p(m - a)/p(m)` of the sieve sums, `0` when `a > m`. -/
noncomputable def sieveTerm (m a : ℕ) : ℝ :=
  if a ≤ m then (partitionNumber (m - a) : ℝ) / partitionNumber m else 0

theorem sieveTerm_nonneg (m a : ℕ) : 0 ≤ sieveTerm m a := by
  unfold sieveTerm
  split_ifs <;> positivity

/-- `r! S'_r / p(m)` is the sum over the ordered `r`-tuples of distinct parts in `(k, m]` of
`p(m - ∑ t_i)/p(m)`. -/
theorem factorial_mul_sieveSum_div (m k r : ℕ) :
    (r ! : ℝ) * ((sieveSum m k r : ℝ) / partitionNumber m) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Ioc k m) with Injective f,
        sieveTerm m (∑ i, f i) := by
  have h := sum_injective_eq_factorial_smul (Ioc k m)
    (fun T ↦ (sieveCount m T : ℝ) / partitionNumber m) r
  have e : (sieveSum m k r : ℝ) / partitionNumber m =
      ∑ T ∈ (Ioc k m).powersetCard r, (sieveCount m T : ℝ) / partitionNumber m := by
    rw [sieveSum, Nat.cast_sum, sum_div]
  rw [e, ← nsmul_eq_mul, ← h]
  refine sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hf, hinj⟩ := mem_filter.1 hf
  have hsum : ∑ t ∈ univ.image f, t = ∑ i, f i := sum_image fun i _ j _ hij ↦ hinj hij
  have hpos : ∀ t ∈ univ.image f, 0 < t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    exact Nat.zero_lt_of_lt (mem_Ioc.1 (Fintype.mem_piFinset.1 hf i)).1
  unfold sieveTerm
  split_ifs with hle
  · rw [sieveCount_eq hpos (hsum ▸ hle), hsum]
  · rw [sieveCount_eq_zero (by omega), Nat.cast_zero, zero_div]

/-! ### Limits -/

section Limits

variable {k : ℕ → ℕ} {x : ℝ}

theorem one_le_C : 1 ≤ C := by
  have h1 : (1 / 2 : ℝ) ≤ √(2 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := Real.pi_gt_three
  unfold C
  nlinarith

/-- The cutoff `R = ⌈√m log² m⌉`. -/
noncomputable def cutoff (m : ℕ) : ℕ := ⌈√m * Real.log m ^ 2⌉₊

/-- `√m e^{-Ck/(2√m)} → e^{-Cx/2}`: the hypothesis on `k` says `Ck/(2√m) = ½ log m + (C/2) h(m)`
with `h(m) → x`. -/
theorem tendsto_sqrt_mul_exp
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - C⁻¹ * √m * Real.log m) / √m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ ↦ √m * Real.exp (-(C * k m / (2 * √m)))) atTop
      (𝓝 (Real.exp (-C * x / 2))) := by
  have h := (Real.continuous_exp.tendsto _).comp (hk.const_mul (-(C / 2)))
  rw [show -(C / 2) * x = -C * x / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have hC := C_pos
  have hsqrt : √(m : ℝ) = Real.exp (Real.log m / 2) := by
    rw [Real.exp_half, Real.exp_log hm']
  simp only [Function.comp_apply]
  conv_rhs => rw [hsqrt]
  rw [← Real.exp_add]
  congr 1
  rw [← hsqrt]
  field_simp
  ring

theorem tendsto_exp_neg_k
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - C⁻¹ * √m * Real.log m) / √m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ ↦ Real.exp (-(C * k m / (2 * √m)))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_sqrt_mul_exp hk).mul hinv
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  field_simp

/-- `√m (e^{C/(2√m)} - 1) → C/2`, from `t ≤ e^t - 1 ≤ t e^t`. -/
theorem tendsto_sqrt_mul_exp_sub_one :
    Tendsto (fun m : ℕ ↦ √m * (Real.exp (C / (2 * √m)) - 1)) atTop (𝓝 (C / 2)) := by
  have hc : Tendsto (fun m : ℕ ↦ C / (2 * √m)) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ ↦ 2 * √(m : ℝ)) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    exact this.const_div_atTop C
  have hup : Tendsto (fun m : ℕ ↦ C / 2 * Real.exp (C / (2 * √m))) atTop (𝓝 (C / 2)) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hc).const_mul (C / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have h := Real.add_one_le_exp (C / (2 * √m))
    calc C / 2 = √m * (C / (2 * √m)) := by field_simp
      _ ≤ √m * (Real.exp (C / (2 * √m)) - 1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    set t := C / (2 * √m)
    have h := Real.add_one_le_exp (-t)
    have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
    have het := Real.exp_pos t
    have h2 : Real.exp t - 1 ≤ t * Real.exp t := by nlinarith
    calc √m * (Real.exp t - 1) ≤ √m * (t * Real.exp t) := mul_le_mul_of_nonneg_left h2 hs.le
      _ = C / 2 * Real.exp t := by simp only [t]; field_simp

/-- `m² e^{-CR/(2√m)} → 0`: `CR/(2√m) ≥ (C/2) log² m`. -/
theorem tendsto_sq_mul_exp_cutoff :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.exp (-(C * cutoff m / (2 * √m)))) atTop (𝓝 0) := by
  have hL : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun m : ℕ ↦ 2 * Real.log m - C / 2 * Real.log m ^ 2) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp hL)
    filter_upwards [hL.eventually (eventually_ge_atTop (6 / C))] with m hm
    have hC := C_pos
    have h6 : 6 ≤ C * Real.log m := by rwa [div_le_iff₀ hC, mul_comm] at hm
    have hl0 : 0 ≤ Real.log m := le_trans (by positivity) hm
    simp only [Function.comp_apply]
    nlinarith
  have hlim := Real.tendsto_exp_atBot.comp hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have hC := C_pos
  have hR : √m * Real.log m ^ 2 ≤ cutoff m := Nat.le_ceil _
  have hm2 : (m : ℝ) ^ 2 = Real.exp (2 * Real.log m) := by
    rw [two_mul, Real.exp_add, Real.exp_log hm', sq]
  simp only [Function.comp_apply]
  rw [hm2, ← Real.exp_add, Real.exp_le_exp]
  have : C / 2 * Real.log m ^ 2 ≤ C * cutoff m / (2 * √m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hR hC.le]
  linarith

/-- `(log m)⁴/√m → 0`. -/
theorem tendsto_log_pow_four_div_sqrt :
    Tendsto (fun m : ℕ ↦ Real.log m ^ 4 / √m) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ ↦ √(m : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp hs).const_mul 16
  rw [mul_zero] at h
  refine h.congr fun m ↦ ?_
  simp only [Function.comp_apply, one_mul, add_zero]
  rw [Real.log_sqrt (Nat.cast_nonneg m)]
  ring

/-- `(k + R)²/m^{3/2} → 0`: `k + R = O(√m log² m)`. -/
theorem tendsto_add_cutoff_sq_div
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - C⁻¹ * √m * Real.log m) / √m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ ↦ ((k m + cutoff m : ℕ) : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0) := by
  set D := |x| + 4
  have hlim := tendsto_log_pow_four_div_sqrt.const_mul (D ^ 2)
  rw [mul_zero] at hlim
  have hL : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_ge_atTop 1),
    hk.eventually (gt_mem_nhds (lt_add_one x))] with m hm hL1 hkx
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set s := √(m : ℝ) with hs_def
  set L := Real.log m
  have hs : 0 < s := Real.sqrt_pos.2 hm'
  have hs1 : 1 ≤ s := by
    rw [hs_def, Real.le_sqrt (by norm_num) hm'.le, one_pow]
    exact_mod_cast hm
  have hss : s * s = m := Real.mul_self_sqrt hm'.le
  have hCinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_C
  have hCinv0 : 0 ≤ C⁻¹ := inv_nonneg.2 C_pos.le
  have hkle : (k m : ℝ) ≤ s * (x + 1 + L) := by
    rw [div_lt_iff₀ hs] at hkx
    have : C⁻¹ * s * L ≤ s * L := by
      have := mul_le_mul_of_nonneg_right hCinv (mul_nonneg hs.le (by linarith : (0 : ℝ) ≤ L))
      linarith [this]
    nlinarith
  have hR : (cutoff m : ℝ) ≤ s * L ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hx : x ≤ |x| := le_abs_self x
  have hsum : ((k m + cutoff m : ℕ) : ℝ) ≤ s * (D * L ^ 2) := by
    push_cast
    have hLL : L ≤ L ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hxL : |x| + 2 ≤ (|x| + 2) * L ^ 2 := by nlinarith [abs_nonneg x]
    nlinarith
  have h0 : (0 : ℝ) ≤ ((k m + cutoff m : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  calc ((k m + cutoff m : ℕ) : ℝ) ^ 2 ≤ (s * (D * L ^ 2)) ^ 2 := pow_le_pow_left₀ h0 hsum 2
    _ = D ^ 2 * (L ^ 4 / s) * (m * s) := by
        field_simp
        rw [← hss]
        ring

/-- The geometric sum `∑_{k < j ≤ k+R} e^{-cj} = e^{-ck}(1 - e^{-cR})/(e^c - 1)`. -/
theorem sum_Ioc_exp (k R : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ j ∈ Ioc k (k + R), Real.exp (-(c * j)) =
      Real.exp (-(c * k)) * (1 - Real.exp (-(c * R))) / (Real.exp c - 1) := by
  set q := Real.exp (-c) with hq_def
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  have hpow : ∀ n : ℕ, Real.exp (-(c * n)) = q ^ n := fun n ↦ by
    rw [hq_def, ← Real.exp_natCast_mul]
    ring_nf
  have hexp : Real.exp c = q⁻¹ := by rw [hq_def, Real.exp_neg, inv_inv]
  have hIoc : Ioc k (k + R) = Ico (k + 1) (k + R + 1) := by
    ext j
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hIoc, sum_Ico_eq_sum_range, show k + R + 1 - (k + 1) = R by omega]
  simp_rw [hpow, pow_add]
  rw [← mul_sum, geom_sum_eq hq1.ne, hexp]
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- The product of the weights `e^{-Ct/(2√m)}` of a tuple is the weight of its sum. -/
theorem prod_exp (m r : ℕ) (f : Fin r → ℕ) :
    ∏ i, Real.exp (-(C * (f i : ℝ) / (2 * √m))) =
      Real.exp (-(C * ((∑ i, f i : ℕ) : ℝ) / (2 * √m))) := by
  rw [← Real.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_div, ← sum_neg_distrib]

/-- Eventually `a(m) ≤ m` when `a(m)²/m^{3/2} → 0`. -/
theorem eventually_le_of_tendsto {a : ℕ → ℕ}
    (ha : Tendsto (fun m : ℕ ↦ (a m : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, a m ≤ m := by
  filter_upwards [eventually_gt_atTop 0, ha.eventually (gt_mem_nhds one_pos)] with m hm h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : √(m : ℝ) ≤ m := Real.sqrt_le_iff.2 ⟨hm'.le, by nlinarith⟩
  rw [div_lt_one (by positivity)] at h1
  have h2 : (a m : ℝ) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
  exact_mod_cast (lt_of_pow_lt_pow_left₀ 2 hm'.le h2).le

/-- **The limits of the sieve sums** (Erdős and Lehner, (2.3)-(2.5)): if
`(k - C⁻¹ √m log m)/√m → x`, then `S'_r / p(m) → λ^r / r!` with `λ = (2/C) e^{-Cx/2}`. The
argument is the one of the module docstring: `r! S'_r / p(m)` lies between
`(1 - η) ((∑_G y)^r - r² e^{-ck} (∑_G y)^{r-1})` and
`(1 + η) (∑_G y)^r + 8√3 m ((∑_X y)^r - (∑_G y)^r)`, `G = (k, k + R]`, `X = (k, m]`, `η → 0`.

Departure from the source: the cut is at `R = ⌈√m log² m⌉`, not at `n^{3/4}` (module docstring). -/
theorem tendsto_sieveSum_div
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - C⁻¹ * √m * Real.log m) / √m) atTop (𝓝 x)) (r : ℕ) :
    Tendsto (fun m : ℕ ↦ (sieveSum m (k m) r : ℝ) / partitionNumber m) atTop
      (𝓝 ((2 / C * Real.exp (-C * x / 2)) ^ r / r !)) := by
  set lam := 2 / C * Real.exp (-C * x / 2) with hlam
  set R := cutoff
  set y : ℕ → ℕ → ℝ := fun m j ↦ Real.exp (-(C * j / (2 * √m))) with hy_def
  set SG : ℕ → ℝ := fun m ↦ ∑ j ∈ Ioc (k m) (k m + R m), y m j with hSG_def
  set SX : ℕ → ℝ := fun m ↦ ∑ j ∈ Ioc (k m) m, y m j with hSX_def
  set ym : ℕ → ℝ := fun m ↦ Real.exp (-(C * k m / (2 * √m))) with hym_def
  have hC := C_pos
  -- the cutoff and the uniform ratio estimate below it
  have hB := tendsto_add_cutoff_sq_div hk
  have hA : Tendsto (fun m : ℕ ↦ ((r * (k m + R m) : ℕ) : ℝ) ^ 2 / (m * √m)) atTop (𝓝 0) := by
    have := hB.const_mul ((r : ℝ) ^ 2)
    rw [mul_zero] at this
    refine this.congr fun m ↦ ?_
    push_cast
    ring
  obtain ⟨η, hη, hηb⟩ := exists_ratio_bound hA
  have hη0 : ∀ m, 0 ≤ η m := fun m ↦ (abs_nonneg _).trans (hηb m 0 (Nat.zero_le _))
  -- `e^{-cR} → 0`
  have hR0 : Tendsto (fun m : ℕ ↦ Real.exp (-(C / (2 * √m) * R m))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_sq_mul_exp_cutoff
      (Eventually.of_forall fun m ↦ (Real.exp_pos _).le) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    rw [show C / (2 * √m) * R m = C * R m / (2 * √m) by ring]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hm1
  -- `Σ₁`: the geometric sum below the cutoff tends to `λ`
  have hSG : Tendsto SG atTop (𝓝 lam) := by
    have h := ((tendsto_sqrt_mul_exp hk).mul (tendsto_sqrt_mul_exp_sub_one.inv₀
      (by positivity : C / 2 ≠ 0))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hR0)
    have hv : Real.exp (-C * x / 2) * (C / 2)⁻¹ * (1 - 0) = lam := by
      rw [hlam, sub_zero]
      field_simp
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    set c := C / (2 * √m) with hc_def
    have hc : 0 < c := by positivity
    have hyc : ∀ j : ℕ, y m j = Real.exp (-(c * j)) := fun j ↦ by
      simp only [hy_def, hc_def]
      congr 1
      ring
    have hk' : Real.exp (-(C * k m / (2 * √m))) = Real.exp (-(c * k m)) := by
      congr 1
      simp only [hc_def]
      ring
    have hec : 0 < Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    simp only [hSG_def, hyc]
    rw [sum_Ioc_exp _ _ hc, hk']
    field_simp
  -- `Σ₂`: the terms past the cutoff
  have hBm := eventually_le_of_tendsto hB
  have htail : ∀ᶠ m in atTop, 0 ≤ SX m - SG m ∧
      (m : ℝ) * (SX m - SG m) ≤ (m : ℝ) ^ 2 * Real.exp (-(C * R m / (2 * √m))) := by
    filter_upwards [eventually_gt_atTop 0, hBm] with m hm hBm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hGX : Ioc (k m) (k m + R m) ⊆ Ioc (k m) m := Ioc_subset_Ioc_right hBm
    have hdiff : SX m - SG m = ∑ j ∈ Ioc (k m) m \ Ioc (k m) (k m + R m), y m j := by
      simp only [hSX_def, hSG_def]
      rw [← sum_sdiff hGX]
      ring
    have hbound : ∑ j ∈ Ioc (k m) m \ Ioc (k m) (k m + R m), y m j ≤
        m * Real.exp (-(C * R m / (2 * √m))) := by
      calc ∑ j ∈ Ioc (k m) m \ Ioc (k m) (k m + R m), y m j
          ≤ ∑ j ∈ Ioc (k m) m \ Ioc (k m) (k m + R m), Real.exp (-(C * R m / (2 * √m))) := by
            refine sum_le_sum fun j hj ↦ ?_
            obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
            have hjR : R m ≤ j := by
              simp only [mem_Ioc] at hj1 hj2
              omega
            have hjR' : (R m : ℝ) ≤ j := by exact_mod_cast hjR
            simp only [hy_def]
            rw [Real.exp_le_exp, neg_le_neg_iff]
            gcongr
        _ = #(Ioc (k m) m \ Ioc (k m) (k m + R m)) * Real.exp (-(C * R m / (2 * √m))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ m * Real.exp (-(C * R m / (2 * √m))) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have : #(Ioc (k m) m \ Ioc (k m) (k m + R m)) ≤ m :=
              (card_le_card sdiff_subset).trans (by rw [Nat.card_Ioc]; omega)
            exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      exact sum_nonneg fun j _ ↦ (Real.exp_pos _).le
    · rw [hdiff, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  have hmtail : Tendsto (fun m : ℕ ↦ (m : ℝ) * (SX m - SG m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_sq_mul_exp_cutoff
      (htail.mono fun m h ↦ mul_nonneg (Nat.cast_nonneg _) h.1) (htail.mono fun m h ↦ h.2)
  have htail0 : Tendsto (fun m : ℕ ↦ SX m - SG m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmtail
      (htail.mono fun m h ↦ h.1) ?_
    filter_upwards [htail, eventually_gt_atTop 0] with m h hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact le_mul_of_one_le_left h.1 hm1
  have hSX : Tendsto SX atTop (𝓝 lam) := by
    have := hSG.add htail0
    rw [add_zero] at this
    exact this.congr fun m ↦ by ring
  -- the diagonal weight
  have hym := tendsto_exp_neg_k hk
  -- the limits of the two bounds
  set Lo : ℕ → ℝ := fun m ↦ (1 - η m) * (SG m ^ r - r ^ 2 * ym m * SG m ^ (r - 1)) with hLo_def
  set Up : ℕ → ℝ := fun m ↦
    (1 + η m) * SG m ^ r + 8 * √3 * m * (SX m ^ r - SG m ^ r) with hUp_def
  have hLo : Tendsto Lo atTop (𝓝 (lam ^ r)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hη).mul ((hSG.pow r).sub
      (((tendsto_const_nhds (x := ((r : ℝ) ^ 2))).mul hym).mul (hSG.pow (r - 1))))
    simpa only [sub_zero, mul_zero, zero_mul, one_mul] using this
  have h8 : Tendsto (fun m : ℕ ↦ 8 * √3 * m * (SX m ^ r - SG m ^ r)) atTop (𝓝 0) := by
    have hlim := ((hSX.pow (r - 1)).const_mul (8 * √3 * r)).mul hmtail
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [htail] with m h
      have hSG0 : 0 ≤ SG m := sum_nonneg fun j _ ↦ (Real.exp_pos _).le
      have := pow_le_pow_left₀ hSG0 (by linarith [h.1] : SG m ≤ SX m) r
      have : 0 ≤ SX m ^ r - SG m ^ r := by linarith
      positivity
    · filter_upwards [htail] with m h
      have hSG0 : 0 ≤ SG m := sum_nonneg fun j _ ↦ (Real.exp_pos _).le
      have hle := pow_sub_pow_le hSG0 (by linarith [h.1] : SG m ≤ SX m) r
      have h83 : (0 : ℝ) ≤ 8 * √3 * m := by positivity
      calc 8 * √3 * m * (SX m ^ r - SG m ^ r)
          ≤ 8 * √3 * m * (r * SX m ^ (r - 1) * (SX m - SG m)) :=
            mul_le_mul_of_nonneg_left hle h83
        _ = 8 * √3 * r * SX m ^ (r - 1) * (m * (SX m - SG m)) := by ring
  have hUp : Tendsto Up atTop (𝓝 (lam ^ r)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).add hη).mul (hSG.pow r)).add h8
    simpa only [add_zero, one_mul] using this
  -- the sandwich
  have hsand : ∀ᶠ m in atTop,
      Lo m ≤ (r ! : ℝ) * ((sieveSum m (k m) r : ℝ) / partitionNumber m) ∧
        (r ! : ℝ) * ((sieveSum m (k m) r : ℝ) / partitionNumber m) ≤ Up m := by
    filter_upwards [eventually_gt_atTop 0, hBm, eventually_le_of_tendsto hA,
      hη.eventually (gt_mem_nhds one_pos), eventually_ratio_le] with m hm hBm hAm hη1 hcrude
    rw [factorial_mul_sieveSum_div]
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hGX : Ioc (k m) (k m + R m) ⊆ Ioc (k m) m := Ioc_subset_Ioc_right hBm
    have hsumG : ∀ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Ioc (k m) (k m + R m)),
        ∑ i, f i ≤ r * (k m + R m) := by
      intro f hf
      calc ∑ i, f i ≤ ∑ _i : Fin r, (k m + R m) :=
            sum_le_sum fun i _ ↦ (mem_Ioc.1 (Fintype.mem_piFinset.1 hf i)).2
        _ = r * (k m + R m) := by simp
    have hratio : ∀ a ≤ r * (k m + R m),
        |sieveTerm m a - Real.exp (-(C * a / (2 * √m)))| ≤
          η m * Real.exp (-(C * a / (2 * √m))) := by
      intro a ha
      have ham : a ≤ m := ha.trans hAm
      have h := hηb m a ha
      have he : Real.exp (-(C * a / (2 * √m))) * Real.exp (C * a / (2 * √m)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [sieveTerm, ham, ↓reduceIte]
      calc |(partitionNumber (m - a) : ℝ) / partitionNumber m - Real.exp (-(C * a / (2 * √m)))|
          = |((partitionNumber (m - a) : ℝ) / partitionNumber m *
              Real.exp (C * a / (2 * √m)) - 1) * Real.exp (-(C * a / (2 * √m)))| := by
            congr 1
            linear_combination (-(partitionNumber (m - a) : ℝ) / partitionNumber m) * he
        _ = |(partitionNumber (m - a) : ℝ) / partitionNumber m *
              Real.exp (C * a / (2 * √m)) - 1| * Real.exp (-(C * a / (2 * √m))) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ η m * Real.exp (-(C * a / (2 * √m))) :=
            mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    refine ⟨?_, ?_⟩
    · refine le_sum_injective _ _ hGX r (sieveTerm m) (y m) (fun j _ ↦ (Real.exp_pos _).le)
        (by linarith) (Real.exp_pos _).le (fun j hj ↦ ?_)
        (fun f _ _ ↦ sieveTerm_nonneg m _) (fun f hf _ ↦ ?_)
      · have hj := (mem_Ioc.1 hj).1
        have hj' : (k m : ℝ) ≤ j := by exact_mod_cast hj.le
        simp only [hy_def, hym_def]
        rw [Real.exp_le_exp, neg_le_neg_iff]
        gcongr
      · rw [prod_exp]
        have := abs_le.1 (hratio _ (hsumG f hf))
        linarith [this.1]
    · refine sum_injective_le _ _ hGX r (sieveTerm m) (y m) (fun j _ ↦ (Real.exp_pos _).le)
        (by linarith [hη0 m]) (by positivity) (fun f hf _ ↦ ?_) (fun f _ _ ↦ ?_)
      · rw [prod_exp]
        have := abs_le.1 (hratio _ (hsumG f hf))
        linarith [this.2]
      · rw [prod_exp]
        unfold sieveTerm
        split_ifs with ha
        · exact hcrude _ ha
        · positivity
  have hmain : Tendsto (fun m : ℕ ↦ (r ! : ℝ) * ((sieveSum m (k m) r : ℝ) / partitionNumber m))
      atTop (𝓝 (lam ^ r)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hUp (hsand.mono fun m h ↦ h.1)
      (hsand.mono fun m h ↦ h.2)
  have hfac : (r ! : ℝ) ≠ 0 := by positivity
  refine (hmain.div_const (r ! : ℝ)).congr fun m ↦ ?_
  field_simp

end Limits

end Nat.LimitLaw
