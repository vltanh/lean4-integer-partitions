module

public import IntegerPartitions.Szekeres.Taylor
public import IntegerPartitions.Szekeres.Compositions
public import IntegerPartitions.Szekeres.Reversion
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Few parts: the base case of the induction (Canfield's Steps 5, 7, 8)

For `n⁴ ≤ m`, `q(m, n) = (1/2πm) exp(n log(me²/n²) + O(n³/m + 1/n))` (Step 5, after Erdős and
Lehner, from Comment 5's count of compositions), and the approximation
`Φ(m, n) = m⁻¹ exp(√m g(u) + a(u))` has the same form with error `O(n³/m)` (Step 7, from
`g = 2u - 2u log u + O(u³)` and `a = -log 2π + O(u⁴)`). Hence
`log(q/Φ) = O(n³/m + 1/n)` (Step 8).

Departure from the source: Canfield states Steps 5 and 8 for `k = O(n^{1/3})` (in his notation,
`k` parts of `n`). Comment 5's lower bound, `C(n - 1, k - 1)(1 - C(k, 2)(k - 1)/(n - 1))` for `k!`
times the partitions into distinct parts, is vacuous unless `k³/n` is small, so his argument gives
`exp{O(k³/n)}` only for `k³/n` below a constant, not for `k ≤ c n^{1/3}` with a large `c` (Erdős
and Lehner, whom Step 5 follows, treat `k = o(n^{1/3})`). Step 5 is proved for `2n³ ≤ m`
(`Nat.Szekeres.abs_log_factorial_mul_sub_le`) and Step 8 for `n⁴ ≤ m`
(`Nat.Szekeres.IsSolution.base_case`): the range `n ≤ m^{δ2}`, `δ2 = 1/4`, on which Step 10 uses
the base case.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 5, 7, 8 and Comment 5.
* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-- **Stirling's formula with Robbins' bound**: `log n! ≤ n log n - n + ½ log(2πn) + 1/(12n)` for
`n ≥ 1`. Summing Robbins' `log s(k) - log s(k + 1) ≤ 1/(12k(k + 1))` for the Stirling sequence
`s(k) = k!/(√(2k)(k/e)^k)` from `k = n` on telescopes to `1/(12n)`, and `s(k) → √π`. -/
lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ n * Real.log n - n + Real.log (2 * π * n) / 2 + 1 / (12 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htel : ∀ k : ℕ, Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (k + n)) ≤
      1 / (12 * n) - 1 / (12 * ((k : ℝ) + n)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Stirling.log_stirlingSeq_sdiff_le (k + n)
      rw [show k + n + 1 = k + 1 + n by ring] at h
      have hk : (0 : ℝ) < (k : ℝ) + n := by positivity
      have e : 1 / (12 * ((k : ℝ) + n)) - 1 / (12 * ((k : ℝ) + n) * ((k : ℝ) + n + 1)) =
          1 / (12 * (((k + 1 : ℕ) : ℝ) + n)) := by
        push_cast; field_simp; ring
      push_cast at h e ⊢
      linarith
  have hlim : Tendsto (fun k ↦ Real.log (Stirling.stirlingSeq (k + n))) atTop
      (𝓝 (Real.log √π)) :=
    ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))
  have hle : Real.log (Stirling.stirlingSeq n) - 1 / (12 * n) ≤ Real.log √π := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have := htel k
    have : 0 ≤ 1 / (12 * ((k : ℝ) + n)) := by positivity
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hs : Real.log (Stirling.stirlingSeq n) =
      Real.log (n ! : ℝ) - (Real.log (2 * n) / 2 + n * (Real.log n - 1)) := by
    rw [Stirling.stirlingSeq, Real.log_div hfac.ne' (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_sqrt (by positivity), Real.log_pow, Real.log_div hn0.ne'
      (Real.exp_pos 1).ne', Real.log_exp]
  rw [hs, Real.log_sqrt Real.pi_pos.le] at hle
  have e : Real.log (2 * π * n) = Real.log (2 * n) + Real.log π := by
    rw [show (2 : ℝ) * π * n = 2 * n * π by ring, Real.log_mul (by positivity) Real.pi_pos.ne']
  rw [e]
  linarith

/-- Stirling's formula: `|log n! - (n log n - n + ½ log(2πn))| ≤ 1/(12n)` for `n ≥ 1` (lower
bound: Mathlib's `Stirling.le_log_factorial_stirling`; upper bound: `log_factorial_le`). -/
lemma abs_log_factorial_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (n ! : ℝ) - (n * Real.log n - n + Real.log (2 * π * n) / 2)| ≤ 1 / (12 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hhi := log_factorial_le hn
  have e : Real.log (2 * π * n) = Real.log (2 * π) + Real.log n :=
    Real.log_mul (by positivity) hn0.ne'
  have hpos : 0 ≤ 1 / (12 * (n : ℝ)) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **Canfield's Step 5, first equality**, in the form used here: with
`L = log n - log n! + (n - 1) log m`, `|log(n! q(m, n)) - L| ≤ 2n³/m` for `2n³ ≤ m`. From
Comment 5, `C(M - 1, n - 1)(1 - n³/(M - 1)) ≤ n! q(m, n) ≤ C(M - 1, n - 1)` with
`M = m + C(n+1, 2)`, and `m^{n-1}/(n - 1)! ≤ C(M - 1, n - 1) ≤ (m + n²)^{n-1}/(n - 1)!`.

Departure from the source: Canfield claims Step 5 for `n = O(m^{1/3})`; the lower bound of
Comment 5 is vacuous unless `n³/m` is small, so the range is `2n³ ≤ m` (see the module
docstring). -/
lemma abs_log_factorial_mul_sub_le {m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h3 : 2 * n ^ 3 ≤ m) :
    |Real.log (n ! * partitionNumberAtMost m n) -
      (Real.log n - Real.log (n ! : ℝ) + (n - 1) * Real.log m)| ≤ 2 * n ^ 3 / m := by
  obtain ⟨hlo, hhi⟩ := partitionNumberAtMost_bounds m n hn
  set S := m + n.choose 2 with hS
  set C := ((S + n - 1).choose (n - 1) : ℝ) with hC
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h3' : 2 * (n : ℝ) ^ 3 ≤ m := by exact_mod_cast h3
  -- the binomial coefficient
  have hb1 := Nat.pow_le_choose (α := ℝ) (n - 1) (S + n - 1)
  have hb2 := Nat.choose_le_pow_div (α := ℝ) (n - 1) (S + n - 1)
  rw [← hC] at hb1 hb2
  rw [show S + n - 1 + 1 - (n - 1) = S + 1 by omega] at hb1
  have hfac : (n ! : ℝ) = n * ((n - 1) ! : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0)]; push_cast; ring
  have hf0 : (0 : ℝ) < ((n - 1) ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hS1 : (m : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by
    push_cast [hS]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (n.choose 2 : ℕ))]
  have hS2 : ((S + n - 1 : ℕ) : ℝ) ≤ m + n ^ 2 := by
    have hc2 : n.choose 2 + n - 1 ≤ n ^ 2 := by
      have h1 : n.choose 2 ≤ n * (n - 1) := by rw [Nat.choose_two_right]; exact Nat.div_le_self _ _
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show (k + 1).choose 2 + (k + 1) - 1 = (k + 1).choose 2 + k by omega]
      simp only [Nat.add_sub_cancel] at h1
      nlinarith
    have : S + n - 1 ≤ m + n ^ 2 := by omega
    exact_mod_cast this
  have hlowC : (m : ℝ) ^ (n - 1) / ((n - 1) ! : ℝ) ≤ C :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm0.le hS1 _) hf0.le).trans hb1
  have hCpos : 0 < C := lt_of_lt_of_le (_root_.div_pos (pow_pos hm0 _) hf0) hlowC
  set L := Real.log n - Real.log (n ! : ℝ) + (n - 1) * Real.log m with hL
  have hlogf : Real.log (n ! : ℝ) = Real.log n + Real.log ((n - 1) ! : ℝ) := by
    rw [hfac, Real.log_mul hn0.ne' hf0.ne']
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [hn]; ring
  have hlogC1 : L ≤ Real.log C := by
    have h := Real.log_le_log (_root_.div_pos (pow_pos hm0 _) hf0) hlowC
    rw [Real.log_div (by positivity) hf0.ne', Real.log_pow, hcast] at h
    rw [hL, hlogf]; linarith
  have hlogC2 : Real.log C ≤ L + n ^ 3 / m := by
    have : C ≤ ((m : ℝ) + n ^ 2) ^ (n - 1) / ((n - 1) ! : ℝ) :=
      hb2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS2 _) hf0.le)
    have h := Real.log_le_log hCpos this
    rw [Real.log_div (by positivity) hf0.ne', Real.log_pow, hcast] at h
    have hl : Real.log ((m : ℝ) + n ^ 2) ≤ Real.log m + n ^ 2 / m := by
      have e : (m : ℝ) + n ^ 2 = m * (1 + n ^ 2 / m) := by field_simp
      rw [e, Real.log_mul hm0.ne' (by positivity)]
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + n ^ 2 / m)
      linarith
    have hn1 : (0 : ℝ) ≤ n - 1 := by linarith
    have h2 : ((n : ℝ) - 1) * (n ^ 2 / m) ≤ n ^ 3 / m := by
      rw [← mul_div_assoc]; gcongr; nlinarith
    rw [hL, hlogf]
    nlinarith [mul_le_mul_of_nonneg_left hl hn1]
  have hq : (0 : ℝ) < n ! * partitionNumberAtMost m n := by
    have := partitionNumberAtMost_pos (m := m) hn
    have : (0 : ℝ) < partitionNumberAtMost m n := by exact_mod_cast this
    have : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    positivity
  -- `log(1 - x) ≥ -2x` for `x = n³/(M - 1) ≤ 1/2`
  have hden : (m : ℝ) ≤ (m : ℝ) + ((n.choose 2 : ℕ) : ℝ) + n - 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (n.choose 2 : ℕ))]
  set x := (n : ℝ) ^ 3 / ((m : ℝ) + ((n.choose 2 : ℕ) : ℝ) + n - 1)
  have hx : x ≤ n ^ 3 / m := div_le_div_of_nonneg_left (by positivity) hm0 hden
  have hx2 : (n : ℝ) ^ 3 / m ≤ 1 / 2 := by rw [div_le_iff₀ hm0]; linarith
  have hx0 : 0 ≤ x := by
    apply div_nonneg (by positivity); linarith
  have hx1 : x ≤ 1 / 2 := hx.trans hx2
  have hlog1 : -(2 * x) ≤ Real.log (1 - x) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith)
    have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1)]
    linarith
  have hlow : L - 2 * n ^ 3 / m ≤ Real.log (n ! * partitionNumberAtMost m n) := by
    have h1x : 0 < 1 - x := by linarith
    have h := Real.log_le_log (mul_pos hCpos h1x) hlo
    rw [Real.log_mul hCpos.ne' h1x.ne'] at h
    have e : 2 * (n : ℝ) ^ 3 / m = 2 * ((n : ℝ) ^ 3 / m) := by ring
    linarith
  have hup : Real.log (n ! * partitionNumberAtMost m n) ≤ L + n ^ 3 / m :=
    (Real.log_le_log hq hhi).trans hlogC2
  have hpos3 : 0 ≤ (n : ℝ) ^ 3 / m := by positivity
  have e : 2 * (n : ℝ) ^ 3 / m = 2 * ((n : ℝ) ^ 3 / m) := by ring
  rw [abs_le]; constructor <;> linarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's Step 7**: for `u = n/√m ≤ 1/4` with `n⁴ ≤ m` and `|a(u) + log 2π| ≤ K u⁴`,
`log Φ(m, n) = -log 2π - log m + 2n - 2n log n + n log m + O(n³/m)`, that is,
`m⁻¹ exp(√m g(u) + a(u)) = (1/2πm) exp(n log(me²/n²) + O(n³/m))`, from
`g = 2u - 2u log u + O(u³)` and `a = -log 2π + O(u⁴)` (3.6). -/
lemma abs_log_approx_sub_le {m n : ℕ} {K : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hu : (n : ℝ) / √(m : ℝ) ≤ 1 / 4) (h4 : (n : ℝ) ^ 4 ≤ m) (hK : 0 ≤ K)
    (hA : |A V (n / √(m : ℝ)) + Real.log (2 * π)| ≤ K * ((n : ℝ) / √(m : ℝ)) ^ 4) :
    |Real.log (approx V m n) - (-Real.log (2 * π) - Real.log m + 2 * n - 2 * n * Real.log n +
      n * Real.log m)| ≤ (5 + K) * n ^ 3 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsm := Real.sqrt_pos.2 hm0
  set u := (n : ℝ) / √(m : ℝ) with hudef
  have hu0 : 0 < u := by positivity
  have hG := hV.abs_G_sub_le hu0 (by linarith)
  have hF := hV.F_pos hu0
  have hlog : Real.log (approx V m n) = A V u - Real.log m + √(m : ℝ) * G V u := by
    rw [approx, ← hudef, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hF.ne' hm0.ne', A]
  have hss : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm0.le
  have hlogu : Real.log u = Real.log n - Real.log m / 2 := by
    rw [hudef, Real.log_div hn0.ne' hsm.ne', Real.log_sqrt hm0.le]
  have hsu : √(m : ℝ) * u = n := by rw [hudef]; field_simp
  have hu3 : √(m : ℝ) * u ^ 3 = n ^ 3 / m := by
    rw [hudef, div_pow, show √(m : ℝ) ^ 3 = √(m : ℝ) ^ 2 * √(m : ℝ) by ring,
      Real.sq_sqrt hm0.le]
    field_simp
  have hu2 : u ^ 2 = n ^ 2 / m := by rw [hudef, div_pow, Real.sq_sqrt hm0.le]
  have hmain :
      √(m : ℝ) * (2 * u - 2 * u * Real.log u) = 2 * n - 2 * n * Real.log n + n * Real.log m := by
    rw [hlogu, show √(m : ℝ) * (2 * u - 2 * u * (Real.log n - Real.log m / 2)) =
      (√(m : ℝ) * u) * (2 - 2 * Real.log n + Real.log m) by ring, hsu]
    ring
  have h1 : |√(m : ℝ) * G V u - (2 * n - 2 * n * Real.log n + n * Real.log m)| ≤ 5 * n ^ 3 / m := by
    rw [← hmain, ← mul_sub, abs_mul, abs_of_pos hsm]
    calc √(m : ℝ) * |G V u - (2 * u - 2 * u * Real.log u)| ≤ √(m : ℝ) * (5 * u ^ 3) := by gcongr
      _ = 5 * n ^ 3 / m := by
        rw [show √(m : ℝ) * (5 * u ^ 3) = 5 * (√(m : ℝ) * u ^ 3) by ring, hu3]; ring
  have h2 : K * u ^ 4 ≤ K * n ^ 3 / m := by
    have hnm : (n : ℝ) ≤ m := (le_self_pow₀ hn' (by norm_num : 4 ≠ 0)).trans h4
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, mul_div_assoc]
    gcongr
    rw [div_pow, div_le_div_iff₀ (by positivity) hm0]
    nlinarith [mul_le_mul_of_nonneg_left hnm (by positivity : (0 : ℝ) ≤ n ^ 3 * m)]
  rw [hlog]
  have e : A V u - Real.log m + √(m : ℝ) * G V u -
      (-Real.log (2 * π) - Real.log m + 2 * n - 2 * n * Real.log n + n * Real.log m) =
      (A V u + Real.log (2 * π)) +
        (√(m : ℝ) * G V u - (2 * n - 2 * n * Real.log n + n * Real.log m)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have e2 : (5 + K) * (n : ℝ) ^ 3 / m = K * n ^ 3 / m + 5 * n ^ 3 / m := by ring
  rw [e2]
  exact _root_.add_le_add (hA.trans h2) h1

/-- **Canfield's Step 8**: `log(q(m, n)/Φ(m, n)) = O(n³/m + 1/n)` for `1 ≤ n` with `n⁴ ≤ m`.
By Step 5, `log q = log n + (n - 1) log m - 2 log n! + O(n³/m)`, and by Stirling's formula
`2 log n! = 2n log n - 2n + log(2πn) + O(1/n)`, so
`log q = -log 2π - log m + n log(me²/n²) + O(n³/m + 1/n)`, which is Step 7's `log Φ` up to
`O(n³/m)`.

Departure from the source: Canfield claims Step 8 for `n = O(m^{1/3})`; it is proved for
`n⁴ ≤ m`, the range on which Step 10 uses it, since Comment 5's argument does not reach
`n³/m` large (see the module docstring). -/
theorem base_case : ∃ K : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 4 ≤ m →
    |Real.log (partitionNumberAtMost m n / approx V m n)| ≤ K * ((n : ℝ) ^ 3 / m + 1 / n) := by
  obtain ⟨η, hη, Ka, hKa⟩ := hV.reversion_estimates
  obtain ⟨Mη, hMη⟩ := exists_nat_gt (1 / η ^ 4)
  refine ⟨8 + |Ka|, max 256 Mη, fun m n hm hn h4 ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm' : (256 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmη : 1 / η ^ 4 < m := hMη.trans_le (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm0 : (0 : ℝ) < m := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- `u ≤ 1/4` and `2n³ ≤ m`
  have hn2 : (n : ℝ) ^ 2 ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by positivity) hm0.le]; nlinarith
  have hs16 : (16 : ℝ) ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm0.le]; linarith
  have hu : (n : ℝ) / √(m : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.mul_self_sqrt hm0.le]
  have h3 : 2 * n ^ 3 ≤ m := by
    have : 2 * (n : ℝ) ^ 3 ≤ m := by
      rcases le_or_gt n 1 with h | h
      · have : n = 1 := by omega
        subst this
        have : (2 : ℝ) ≤ m := by linarith
        simpa using this
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [pow_pos hn0 3]
    exact_mod_cast this
  have hq : (0 : ℝ) < partitionNumberAtMost m n := by exact_mod_cast partitionNumberAtMost_pos hn
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hS5 := abs_log_factorial_mul_sub_le hn hm1 h3
  have hSt := abs_log_factorial_sub_le hn
  -- `u < η`, where Canfield's (3.6) holds
  have hsm := Real.sqrt_pos.2 hm0
  have hu2m : ((n : ℝ) / √(m : ℝ)) ^ 2 ≤ 1 / √(m : ℝ) := by
    rw [div_pow, Real.sq_sqrt hm0.le, div_le_div_iff₀ hm0 hsm]
    nlinarith [Real.mul_self_sqrt hm0.le]
  have hsη : 1 / √(m : ℝ) < η ^ 2 := by
    rw [div_lt_iff₀ hsm]
    have : 1 / η ^ 2 < √(m : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      calc (1 / η ^ 2) ^ 2 = 1 / η ^ 4 := by ring
        _ < (m : ℝ) := hmη
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have huη : (n : ℝ) / √(m : ℝ) < η := by
    have h := hu2m.trans_lt hsη
    exact (pow_lt_pow_iff_left₀ (by positivity) hη.le two_ne_zero).1 h
  have hA := (hKa _ (by positivity) huη).1
  have hS7 := hV.abs_log_approx_sub_le hn hm1 hu h4 (abs_nonneg Ka)
    (hA.trans (mul_le_mul_of_nonneg_right (le_abs_self Ka) (by positivity)))
  rw [Real.log_mul hfac.ne' hq.ne'] at hS5
  rw [Real.log_div hq.ne' (hV.approx_pos hm1 hn).ne']
  have e : Real.log (2 * π * n) = Real.log (2 * π) + Real.log n :=
    Real.log_mul (by positivity) hn0.ne'
  rw [e] at hSt
  have hb1 : 0 ≤ (n : ℝ) ^ 3 / m := by positivity
  have hb2 : 1 / (12 * (n : ℝ)) = 1 / 12 * (1 / n) := by field_simp
  have hb3 : 0 ≤ 1 / (n : ℝ) := by positivity
  have e2 : 2 * (n : ℝ) ^ 3 / m = 2 * ((n : ℝ) ^ 3 / m) := by ring
  have e3 : (5 + |Ka|) * (n : ℝ) ^ 3 / m = (5 + |Ka|) * ((n : ℝ) ^ 3 / m) := by ring
  rw [e2] at hS5
  rw [e3] at hS7
  rw [hb2] at hSt
  rw [abs_le] at hS5 hSt hS7 ⊢
  constructor <;> nlinarith [hS5.1, hS5.2, hSt.1, hSt.2, hS7.1, hS7.2,
    mul_nonneg (abs_nonneg Ka) hb1, mul_nonneg (abs_nonneg Ka) hb3]

end IsSolution

end Nat.Szekeres
