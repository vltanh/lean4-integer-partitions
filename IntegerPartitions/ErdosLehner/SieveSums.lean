module

public import IntegerPartitions.ErdosLehner.Ratio
public import IntegerPartitions.ErdosLehner.Sieve

/-! # The sieve sums of Erdős and Lehner

With `C = π √(2/3)` and `k = k(m)` such that `(k - C⁻¹ √m log m)/√m → x`, the sieve sums
`S_r = S'_r / p(m)`, `S'_r = ∑_{T ⊆ (k, m], #T = r} #{π ⊢ m | T ⊆ π}`, satisfy

`S_r → λ^r / r!`, `λ = (2/C) e^{-Cx/2}`

(Erdős and Lehner, (2.3)-(2.5)). The proof is theirs, for every `r` at once. By
`Nat.LimitLaw.sum_injective_eq_factorial_smul`, `r! S_r` is the sum over the ordered `r`-tuples
`(t_1, …, t_r)` of distinct parts in `(k, m]` of `p(m - ∑ t_i)/p(m)` (zero when `∑ t_i > m`). With
`c = C/(2√m)` and `y_t = e^{-ct}`:

* on the tuples with every `t_i ≤ k + R`, `R = ⌈√m log² m⌉`, the term is `∏ y_{t_i}` up to a
  factor `1 + o(1)` (`Nat.LimitLaw.exists_ratio_bound`), and the sum of `∏ y_{t_i}` over all these
  tuples is `(∑_{k < t ≤ k+R} y_t)^r`, a power of a geometric sum, which tends to `λ^r`: this is
  their `Σ₁`;
* the tuples with some `t_i > k + R` contribute at most `8√3 m` times
  `(∑_{k < t ≤ m} y_t)^r - (∑_{k < t ≤ k+R} y_t)^r = O(m · m e^{-(C/2) log² m}) → 0`, by the crude
  bound `Nat.LimitLaw.eventually_ratio_le`: this is their `Σ₂`;
* the tuples with a repeated entry, which the sum over all tuples counts and `r! S_r` does not,
  weigh at most `r² e^{-ck} (∑ y_t)^{r-1} → 0` (`Nat.LimitLaw.sum_not_injective_le`): these are
  their diagonal terms `Σ₃`, `Σ₄`.

Departure from the source: Erdős and Lehner cut at `r ≤ n^{3/4}`, where the expansion
`√(n - k - r) ≈ √n - (k + r)/(2√n)` has an error `O((k + r)²/n^{3/2})` that is not `o(1)`. The cut
here is at `R = ⌈√m log² m⌉`, where the error is `O(log⁴ m/√m)`, and the tail past `R` is still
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
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ Ioc k m) with Injective f, sieveTerm m (∑ i, f i) := by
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

end Limits

end Nat.LimitLaw
