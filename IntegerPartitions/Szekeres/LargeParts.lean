module

public import IntegerPartitions.Szekeres.Taylor

/-! # Very many parts (Canfield's Step 21 and its Lemma)

For `n ≥ k1 = ⌊25 √m log m⌋`, the relative error `b(m, n)` hardly differs from `b(m, k1)`:
Canfield's Lemma in Comments 21-22 compares
(i) `g(u) - g(u1) = O(m⁻²⁵)`, (ii) `a(u) - a(u1) = O(m⁻²⁴)` (from `g' = O(e^{-v})`,
`a' = O(u² e^{-v})` and `v/u → π/√6 > 1`), and (iii) `q(m, n) - q(m, k1) ≤ q(m, m) - q(m, k1) =
∑_{k1 < k ≤ m} q(m - k, k) ≤ (m - k1) p(m - k1)`, with `p(ν) ≤ c2 C ν^{α-β-1} e^{c3 √ν}` from the
bound on `b(ν, ν)`.

Canfield states (iii) as `q(m, n)/q(m, k1) = 1 + O(C m⁻²⁴)`, dividing by
`q(m, k1) = m⁻¹ exp(√m g(u1) + O(1))`; this needs `1 + b(m, k1)` bounded below, which the
induction provides only for `m` beyond a bound depending on `C`. Here (iii) is used in the additive
form `|q(m, n) - q(m, k1)|/Φ(m, n) = O(C m⁻²⁹)`, which needs no lower bound for `q(m, k1)`, and the
Lemma reads `|b(m, n) - b(m, k1)| ≤ K (C + |b(m, k1)|) m⁻²⁴`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comments 21-22.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-- Canfield's `k1 = ⌊25 √m log m⌋` (Comments 21-22). -/
noncomputable def k1 (m : ℕ) : ℕ := ⌊25 * √(m : ℝ) * Real.log m⌋₊

lemma le_k1_iff {m n : ℕ} : n ≤ k1 m ↔ (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m := by
  have h : 0 ≤ 25 * √(m : ℝ) * Real.log m := by
    have := Real.log_natCast_nonneg m; positivity
  exact Nat.le_floor_iff h

lemma k1_le (m : ℕ) : (k1 m : ℝ) ≤ 25 * √(m : ℝ) * Real.log m := le_k1_iff.1 le_rfl

/-- `√m ≤ m^{1/4} · m^{1/4}` and `log m ≤ 4 m^{1/4}`: so `50 √m log m ≤ m` once `m ≥ 200⁴`. -/
lemma two_mul_k1_le {m : ℕ} (hm : 200 ^ 4 ≤ m) : 2 * k1 m ≤ m := by
  have hm' : (200 : ℝ) ^ 4 ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith [show (0 : ℝ) < 200 ^ 4 by norm_num]
  have hlog := Real.log_le_rpow_div hm0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hq : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = √(m : ℝ) := by
    rw [← Real.rpow_add hm0, Real.sqrt_eq_rpow]; norm_num
  have h200 : (200 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by norm_num) hm' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
  have hsq : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm0.le
  have h1 : 50 * √(m : ℝ) * Real.log m ≤ m := by
    have hq4 : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have : Real.log m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_div_eq_mul_div, div_one] at hlog; linarith
    have hs : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
    calc 50 * √(m : ℝ) * Real.log m ≤ 50 * √(m : ℝ) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = √(m : ℝ) * (200 * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ √(m : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = m := by rw [hq, hsq]
  have h2 := k1_le m
  have : ((2 * k1 m : ℕ) : ℝ) ≤ m := by push_cast; linarith
  exact_mod_cast this

lemma one_le_k1 {m : ℕ} (hm : 3 ≤ m) : 1 ≤ k1 m := by
  rw [le_k1_iff]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have h2 : 1 / 25 ≤ Real.log m := by
    have := Real.add_one_le_exp (1 / 25 : ℝ)
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h3 : Real.exp (1 / 25) ≤ 2 := by
      have := Real.exp_bound' (x := 1 / 25) (by norm_num) (by norm_num) (n := 1) (by norm_num)
      norm_num at this ⊢
      linarith
    linarith
  push_cast
  nlinarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's Lemma** (Comments 21-22), in additive form: for `0 ≤ γ = α - β ≤ 1`, uniformly
for `C ≥ 1`, if `|b(ν, ν)| ≤ C ν^γ` at `ν = m - k1`, then
`|b(m, n) - b(m, k1)| ≤ K (C + |b(m, k1)|)/m²⁴` for all `n ≥ k1`. -/
theorem abs_err_sub_err_k1_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ K : ℝ, ∃ M : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ m : ℕ, M ≤ m →
      |err V (m - k1 m) (m - k1 m)| ≤ C * ((m - k1 m : ℕ) : ℝ) ^ γ →
      ∀ n : ℕ, k1 m ≤ n →
        |err V m n - err V m (k1 m)| ≤ K * (C + |err V m (k1 m)|) / (m : ℝ) ^ 24 := by
  sorry


end IsSolution

end Nat.Szekeres
