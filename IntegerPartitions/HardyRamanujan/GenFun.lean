module

public import IntegerPartitions.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Euler's product for the generating function of the partition numbers

For `‖q‖ < 1` in `ℝ` or `ℂ`,

`∑ p(m) q^m = ∏_{k ≥ 1} (1 - q^k)⁻¹`.

Mathlib proves the identity for formal power series
(`Nat.Partition.hasProd_powerSeriesMk_card_restricted`). The partial products
`∏_{k ≤ K} ∑_j X^{kj}` have natural coefficients that increase with `K` and are eventually
`p(m)`; evaluated at `q` they are `∏_{k ≤ K} (1 - q^k)⁻¹` (Cauchy products of absolutely convergent
series), and Tannery's theorem passes to the limit.

## Main statements

* `Nat.HardyRamanujan.summable_partitionNumber_mul_pow`: `∑ p(m) ‖q‖^m < ∞` for `‖q‖ < 1`.
* `Nat.HardyRamanujan.hasProd_inv_one_sub_pow`: Euler's product.
* `Nat.HardyRamanujan.genFun`: `P(q) = ∑ p(m) q^m`, with its positivity and monotonicity on
  `[0, 1)`, the bound `|P(q)| ≤ P(|q|)`, its continuity on the open disc and `P(q) → 1` as
  `q → 0`.
-/

@[expose] public section

open Filter Topology Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.HardyRamanujan

/-- `p(0) = 1`: the empty partition. -/
private theorem partitionNumber_zero : partitionNumber 0 = 1 :=
  Fintype.card_unique

private theorem card_restricted_true (n : ℕ) :
    #(Nat.Partition.restricted n fun _ ↦ True) = partitionNumber n := by
  simp [Nat.Partition.restricted, partitionNumber]

/-- The factor `∑_j X^{(i+1) j} = (1 - X^{i+1})⁻¹` of Euler's product, over `ℕ`. -/
private noncomputable def factor (i : ℕ) : ℕ⟦X⟧ := ∑' j : ℕ, X ^ ((i + 1) * j)

private theorem coeff_factor (i m : ℕ) :
    coeff m (factor i) = if (i + 1) ∣ m then 1 else 0 := by
  have hs : Summable fun j : ℕ ↦ (X : ℕ⟦X⟧) ^ ((i + 1) * j) := by
    simp_rw [pow_mul]
    exact summable_pow_of_constantCoeff_eq_zero (by simp)
  have h1 := hs.hasSum.map (coeff (R := ℕ) m) (continuous_coeff ℕ m)
  have h2 : HasSum (fun j : ℕ ↦ coeff m ((X : ℕ⟦X⟧) ^ ((i + 1) * j)))
      (if (i + 1) ∣ m then 1 else 0) := by
    simp only [coeff_X_pow]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      convert hasSum_ite_eq j (1 : ℕ) using 2 with k
      simp [Nat.mul_left_cancel_iff (Nat.succ_pos i), eq_comm]
    · convert hasSum_zero with k
      exact ite_eq_right_iff.2 fun hk ↦ absurd (hk ▸ dvd_mul_right _ _) h
  exact h1.unique h2

/-- The partial products of Euler's product. -/
private noncomputable def partialProd (K : ℕ) : ℕ⟦X⟧ := ∏ i ∈ range K, factor i

private theorem coeff_partialProd_mono (m K : ℕ) :
    coeff m (partialProd K) ≤ coeff m (partialProd (K + 1)) := by
  simp only [partialProd]
  rw [prod_range_succ, coeff_mul]
  calc coeff m (∏ i ∈ range K, factor i)
      = coeff m (∏ i ∈ range K, factor i) * coeff 0 (factor K) := by simp [coeff_factor]
    _ ≤ ∑ p ∈ antidiagonal m, coeff p.1 (∏ i ∈ range K, factor i) * coeff p.2 (factor K) :=
        single_le_sum (f := fun p : ℕ × ℕ ↦ coeff p.1 (∏ i ∈ range K, factor i) *
          coeff p.2 (factor K)) (a := (m, 0)) (fun _ _ ↦ Nat.zero_le _)
          (mem_antidiagonal.2 (add_zero m))

private theorem eventually_coeff_partialProd (m : ℕ) :
    ∀ᶠ K in atTop, coeff m (partialProd K) = partitionNumber m := by
  have h := (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℕ fun _ ↦ True).tendsto_prod_nat
  have h2 := ((continuous_coeff ℕ m).tendsto _).comp h
  simp only [coeff_mk, card_restricted_true, nhds_discrete, tendsto_pure] at h2
  filter_upwards [h2] with K hK
  simpa [partialProd, factor] using hK

private theorem coeff_partialProd_le (m K : ℕ) : coeff m (partialProd K) ≤ partitionNumber m := by
  obtain ⟨K', hK'⟩ := (eventually_coeff_partialProd m).exists_forall_of_atTop
  have hmono : Monotone fun K ↦ coeff m (partialProd K) :=
    monotone_nat_of_le_succ (coeff_partialProd_mono m)
  calc coeff m (partialProd K) ≤ coeff m (partialProd (max K K')) := hmono (le_max_left _ _)
    _ = partitionNumber m := hK' _ (le_max_right _ _)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A power series with natural coefficients converges absolutely at `q`, with the given sum. -/
private def EvalAt (A : ℕ⟦X⟧) (q : 𝕜) (a : 𝕜) : Prop :=
  Summable (fun m ↦ ((coeff m A : ℕ) : ℝ) * ‖q‖ ^ m) ∧
    HasSum (fun m ↦ ((coeff m A : ℕ) : 𝕜) * q ^ m) a

private theorem hasSum_factor {R : Type*} [RCLike R] (i : ℕ) {q : R} (hq : ‖q ^ (i + 1)‖ < 1) :
    HasSum (fun m ↦ ((coeff m (factor i) : ℕ) : R) * q ^ m) (1 - q ^ (i + 1))⁻¹ := by
  have hinj : Function.Injective fun j : ℕ ↦ (i + 1) * j :=
    fun a b h ↦ Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).1 ?_
  · rw [coeff_factor]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      exact absurd ⟨j, hj.symm⟩ hm
    · simp
  · simp only [Function.comp_def, coeff_factor, dvd_mul_right, ite_true, Nat.cast_one, one_mul,
      pow_mul]
    exact hasSum_geometric_of_norm_lt_one hq

private theorem evalAt_factor {q : 𝕜} (hq : ‖q‖ < 1) (i : ℕ) :
    EvalAt (factor i) q (1 - q ^ (i + 1))⁻¹ := by
  have hq' : ‖q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero i)
  refine ⟨(hasSum_factor (R := ℝ) i ?_).summable, hasSum_factor i ?_⟩
  · rwa [norm_pow, norm_norm]
  · rwa [norm_pow]

private theorem coeff_mul_mul_pow {R : Type*} [CommSemiring R] (A B : ℕ⟦X⟧) (x : R) (m : ℕ) :
    ((coeff m (A * B) : ℕ) : R) * x ^ m =
      ∑ p ∈ antidiagonal m,
        (((coeff p.1 A : ℕ) : R) * x ^ p.1) * (((coeff p.2 B : ℕ) : R) * x ^ p.2) := by
  rw [coeff_mul, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rw [← hp, pow_add]
  push_cast
  ring

private theorem EvalAt.mul {A B : ℕ⟦X⟧} {q a b : 𝕜} (hA : EvalAt A q a) (hB : EvalAt B q b) :
    EvalAt (A * B) q (a * b) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  have hnA : Summable fun m ↦ ‖((coeff m A : ℕ) : 𝕜) * q ^ m‖ := by
    simpa only [norm_mul, norm_pow, RCLike.norm_natCast] using hA1
  have hnB : Summable fun m ↦ ‖((coeff m B : ℕ) : 𝕜) * q ^ m‖ := by
    simpa only [norm_mul, norm_pow, RCLike.norm_natCast] using hB1
  have hrA : Summable fun m ↦ ‖((coeff m A : ℕ) : ℝ) * ‖q‖ ^ m‖ := by
    simpa only [norm_mul, norm_pow, RCLike.norm_natCast, norm_norm] using hA1
  have hrB : Summable fun m ↦ ‖((coeff m B : ℕ) : ℝ) * ‖q‖ ^ m‖ := by
    simpa only [norm_mul, norm_pow, RCLike.norm_natCast, norm_norm] using hB1
  refine ⟨?_, ?_⟩
  · simp_rw [coeff_mul_mul_pow]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hrA hrB).of_norm
  · simp_rw [coeff_mul_mul_pow]
    rw [← hA2.tsum_eq, ← hB2.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnA hnB]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hnA hnB).of_norm.hasSum

private theorem evalAt_partialProd {q : 𝕜} (hq : ‖q‖ < 1) (K : ℕ) :
    EvalAt (partialProd K) q (∏ i ∈ range K, (1 - q ^ (i + 1))⁻¹) := by
  induction K with
  | zero =>
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      rw [mem_singleton] at hm
      simp [partialProd, coeff_one, hm]
    · simp only [partialProd, range_zero, prod_empty]
      convert hasSum_ite_eq 0 (1 : 𝕜) using 2 with m
      rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_one, *]
  | succ K ih =>
    rw [partialProd, prod_range_succ, prod_range_succ]
    exact ih.mul (evalAt_factor hq K)

/-- `∏_{k ≤ K} (1 - x^k)⁻¹ ≤ exp(x/(1 - x)²)` for `0 ≤ x < 1`. -/
private theorem prod_inv_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∏ i ∈ range K, (1 - x ^ (i + 1))⁻¹ ≤ Real.exp (x / (1 - x) ^ 2) := by
  have h1x : 0 < 1 - x := by linarith
  have hfac (i : ℕ) : (1 - x ^ (i + 1))⁻¹ ≤ Real.exp (x ^ (i + 1) / (1 - x)) := by
    have hxi : x ^ (i + 1) ≤ x := pow_le_of_le_one hx0 hx1.le (Nat.succ_ne_zero i)
    have hpos : 0 < 1 - x ^ (i + 1) := by linarith
    calc (1 - x ^ (i + 1))⁻¹ = x ^ (i + 1) / (1 - x ^ (i + 1)) + 1 := by field_simp; ring
      _ ≤ Real.exp (x ^ (i + 1) / (1 - x ^ (i + 1))) := Real.add_one_le_exp _
      _ ≤ Real.exp (x ^ (i + 1) / (1 - x)) := by
        gcongr
  calc ∏ i ∈ range K, (1 - x ^ (i + 1))⁻¹ ≤ ∏ i ∈ range K, Real.exp (x ^ (i + 1) / (1 - x)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.2 (by
          have : x ^ (i + 1) ≤ x := pow_le_of_le_one hx0 hx1.le (Nat.succ_ne_zero i)
          linarith)) fun i _ ↦ hfac i
    _ = Real.exp (∑ i ∈ range K, x ^ (i + 1) / (1 - x)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (x / (1 - x) ^ 2) := by
        gcongr
        rw [← Finset.sum_div, pow_two, ← div_div]
        gcongr
        calc ∑ i ∈ range K, x ^ (i + 1) = x * ∑ i ∈ range K, x ^ i := by
              rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
          _ ≤ x * (1 - x)⁻¹ := by
              gcongr
              exact sum_le_hasSum _ (fun i _ ↦ by positivity) (hasSum_geometric_of_lt_one hx0 hx1)
          _ = x / (1 - x) := rfl

/-- `∑ p(m) x^m` converges for `0 ≤ x < 1`. -/
theorem summable_partitionNumber_mul_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun m ↦ (partitionNumber m : ℝ) * x ^ m := by
  refine summable_of_sum_range_le (c := Real.exp (x / (1 - x) ^ 2))
    (fun m ↦ by positivity) fun M ↦ ?_
  obtain ⟨K, hK⟩ := ((Finset.range M).eventually_all.2
    fun m _ ↦ eventually_coeff_partialProd m).exists
  have hev := evalAt_partialProd (𝕜 := ℝ) (q := x) (by rwa [Real.norm_of_nonneg hx0]) K
  calc ∑ m ∈ range M, (partitionNumber m : ℝ) * x ^ m
      = ∑ m ∈ range M, ((coeff m (partialProd K) : ℕ) : ℝ) * x ^ m :=
        sum_congr rfl fun m hm ↦ by rw [hK m hm]
    _ ≤ ∏ i ∈ range K, (1 - x ^ (i + 1))⁻¹ :=
        sum_le_hasSum _ (fun m _ ↦ by positivity) hev.2
    _ ≤ _ := prod_inv_one_sub_pow_le hx0 hx1 K

/-- `∑ p(m) ‖q‖^m` converges for `‖q‖ < 1`. -/
theorem summable_partitionNumber_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m ↦ (partitionNumber m : ℝ) * ‖q‖ ^ m :=
  summable_partitionNumber_mul_pow_real (norm_nonneg q) hq

/-- **Euler's product**: `∏_{k ≥ 1} (1 - q^k)⁻¹ = ∑ p(m) q^m` for `‖q‖ < 1`. -/
theorem hasProd_inv_one_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k ↦ (1 - q ^ (k + 1))⁻¹) (∑' m, (partitionNumber m : 𝕜) * q ^ m) := by
  have hmult : Multipliable fun k ↦ (1 - q ^ (k + 1))⁻¹ := by
    have hsum : Summable fun k : ℕ ↦ ‖(1 - q ^ (k + 1))⁻¹ - 1‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / (1 - ‖q‖)))
      have hne : 1 - q ^ (k + 1) ≠ 0 := by
        intro h
        have : ‖q ^ (k + 1)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
        rw [norm_pow] at this
        have := pow_lt_one₀ (norm_nonneg q) hq (by omega : k + 1 ≠ 0)
        linarith
      have hlow : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by
        have h1 := norm_sub_norm_le (1 : 𝕜) (q ^ (k + 1))
        have h2 : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hq.le (Nat.succ_ne_zero k)
        rw [norm_one] at h1
        linarith
      have h1q : 0 < 1 - ‖q‖ := by linarith
      have heq : (1 - q ^ (k + 1))⁻¹ - 1 = q ^ (k + 1) / (1 - q ^ (k + 1)) := by
        field_simp; ring
      rw [heq, norm_div, norm_pow, div_le_iff₀ (h1q.trans_le hlow), pow_succ]
      calc ‖q‖ ^ k * ‖q‖ = ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k * (1 - ‖q‖) := by field_simp
        _ ≤ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k * ‖1 - q ^ (k + 1)‖ := by gcongr
    simpa using multipliable_one_add_of_summable hsum
  rw [hmult.hasProd_iff_tendsto_nat]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun K m ↦ ((coeff m (partialProd K) : ℕ) : 𝕜) * q ^ m)
    (g := fun m ↦ (partitionNumber m : 𝕜) * q ^ m)
    (bound := fun m ↦ (partitionNumber m : ℝ) * ‖q‖ ^ m)
    (summable_partitionNumber_mul_pow hq)
    (fun m ↦ tendsto_const_nhds.congr' ((eventually_coeff_partialProd m).mono fun K hK ↦ by
      simp only [hK]))
    (Eventually.of_forall fun K m ↦ by
      rw [norm_mul, norm_pow, RCLike.norm_natCast]
      gcongr
      exact_mod_cast coeff_partialProd_le m K)
  exact h.congr fun K ↦ (evalAt_partialProd hq K).2.tsum_eq

/-- The generating function `P(q) = ∑ p(m) q^m` of the partition numbers, on the unit disc of
`ℝ` or `ℂ`. -/
noncomputable def genFun (q : 𝕜) : 𝕜 := ∑' m, (partitionNumber m : 𝕜) * q ^ m

theorem summable_genFun {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m ↦ (partitionNumber m : 𝕜) * q ^ m :=
  Summable.of_norm (by
    simpa only [norm_mul, norm_pow, RCLike.norm_natCast] using summable_partitionNumber_mul_pow hq)

theorem hasSum_genFun {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m ↦ (partitionNumber m : 𝕜) * q ^ m) (genFun q) :=
  (summable_genFun hq).hasSum

theorem hasProd_genFun {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k ↦ (1 - q ^ (k + 1))⁻¹) (genFun q) :=
  hasProd_inv_one_sub_pow hq

theorem genFun_mul_tprod {q : 𝕜} (hq : ‖q‖ < 1) : genFun q * ∏' k, (1 - q ^ (k + 1)) = 1 := by
  have hs : Summable fun k : ℕ ↦ ‖-q ^ (k + 1)‖ := by
    simpa only [norm_neg, norm_pow, pow_succ, norm_mul] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖
  have hne1 (k : ℕ) : 1 + -q ^ (k + 1) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    intro h
    have h' : ‖q‖ ^ (k + 1) = 1 := by rw [← norm_pow, ← h, norm_one]
    have := pow_lt_one₀ (norm_nonneg q) hq (by omega : k + 1 ≠ 0)
    linarith
  have hne : ∏' k, (1 - q ^ (k + 1)) ≠ 0 := by
    simpa only [← sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne1 hs
  have hm : Multipliable fun k ↦ 1 - q ^ (k + 1) := by
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hs
  rw [← (hm.hasProd.inv₀ hne).unique (hasProd_genFun hq), inv_mul_cancel₀ hne]

theorem genFun_zero : genFun (0 : 𝕜) = 1 := by
  rw [genFun, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
  simp [partitionNumber_zero]

theorem norm_genFun_le {q : 𝕜} (hq : ‖q‖ < 1) : ‖genFun q‖ ≤ genFun (‖q‖ : ℝ) := by
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [norm_mul, norm_pow, RCLike.norm_natCast] using summable_partitionNumber_mul_pow hq
  · simp only [norm_mul, norm_pow, RCLike.norm_natCast, genFun]

theorem genFun_le_genFun {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    genFun x ≤ genFun y :=
  (summable_partitionNumber_mul_pow_real hx (hxy.trans_lt hy)).tsum_le_tsum
    (fun m ↦ by gcongr) (summable_partitionNumber_mul_pow_real (hx.trans hxy) hy)

theorem one_le_genFun {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : 1 ≤ genFun x := by
  have := (summable_partitionNumber_mul_pow_real hx hx1).le_tsum 0 fun m _ ↦ by positivity
  simpa [partitionNumber_zero, genFun] using this

theorem genFun_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : 0 < genFun x :=
  one_pos.trans_le (one_le_genFun hx hx1)

theorem genFun_ofReal (x : ℝ) : genFun (x : ℂ) = ((genFun x : ℝ) : ℂ) := by
  simp only [genFun, Complex.ofReal_tsum]
  push_cast
  rfl

theorem continuousOn_genFun {ρ : ℝ} (hρ : ρ < 1) :
    ContinuousOn (genFun (𝕜 := 𝕜)) (Metric.closedBall 0 ρ) := by
  rcases lt_or_ge ρ 0 with h | h
  · simp [Metric.closedBall_eq_empty.2 h]
  refine continuousOn_tsum (fun m ↦ by fun_prop) (summable_partitionNumber_mul_pow_real h hρ)
    fun m q hq ↦ ?_
  rw [norm_mul, norm_pow, RCLike.norm_natCast]
  gcongr
  simpa using hq

theorem continuousOn_genFun_ball : ContinuousOn (genFun (𝕜 := 𝕜)) (Metric.ball 0 1) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hρ : (1 + ‖q‖) / 2 < 1 := by linarith
  have hmem : Metric.closedBall (0 : 𝕜) ((1 + ‖q‖) / 2) ∈ 𝓝 q :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; linarith)) Metric.ball_subset_closedBall
  exact ((continuousOn_genFun hρ).continuousAt hmem).continuousWithinAt

theorem tendsto_genFun_zero : Tendsto (genFun (𝕜 := 𝕜)) (𝓝 0) (𝓝 1) := by
  have := ((continuousOn_genFun (𝕜 := 𝕜) (ρ := 1 / 2) (by norm_num)).continuousAt
    (Metric.closedBall_mem_nhds 0 (by norm_num))).tendsto
  rwa [genFun_zero] at this

end Nat.HardyRamanujan
