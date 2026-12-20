module

public import IntegerPartitions.Szekeres.Induction
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Szekeres's formula for a solution of Canfield's equation (1.3)

From the bound `|b(m, n)| ≤ C min(n, k1 + 1)^α/m^β` of Step 22 with `α = 1/3 + ε`, `β = 1/3`,
`δ1 = β/(1 + α)`, and from Step 8 for `n ≤ m^{1/4}`:

* `Nat.Szekeres.IsSolution.szekeres`: `q(m, n) = f(u)/m · exp(√m g(u) + E)` with
  `|E| = O(m^{-1/6+ε})` for `n ≥ m^{1/6}` (Canfield's Theorem);
* `Nat.Szekeres.IsSolution.szekeres_of_one_le`: the same with `|E| = O(m^{-1/6+ε} + 1/n)` for
  `n ≥ 1` (Canfield's Remark after the Theorem);
* `Nat.Szekeres.IsSolution.isEquivalent`: `q(m, n(m)) ~ f(u)/m · exp(√m g(u))` along any
  `n(m) ≥ m^{1/6}`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Theorem and Step 22.
-/

@[expose] public section

open Filter Real Set Topology Asymptotics

namespace Nat.Szekeres

/-- `|log(1 + x)| ≤ 2|x|` for `|x| ≤ 1/2`, from `x/(1 + x) ≤ log(1 + x) ≤ x`. -/
lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx' := abs_le.1 hx
  have h1 : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1; linarith
  have hlo : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [e] at hlo
  rw [abs_le]
  constructor
  · have : -(2 * |x|) ≤ x / (1 + x) := by
      rw [le_div_iff₀ h1]
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    linarith
  · linarith [le_abs_self x, abs_nonneg x]

/-- `n³/m ≤ m^{-1/4}` for `n⁴ ≤ m`. -/
lemma pow_three_div_le_rpow {m n : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n) (h4 : n ^ 4 ≤ m) :
    n ^ 3 / m ≤ m ^ (-1 / 4 : ℝ) := by
  have hm0 : 0 < m := by linarith
  have h3 : n ^ 3 ≤ m ^ (3 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hn, show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast] at this
  calc n ^ 3 / m ≤ m ^ (3 / 4 : ℝ) / m := by gcongr
    _ = m ^ (-1 / 4 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm0]; norm_num

/-- `1/n ≤ m^{-1/6}` for `n ≥ m^{1/6}`. -/
lemma one_div_le_rpow_neg {m n : ℝ} (hm : 0 < m) (hn : m ^ (1 / 6 : ℝ) ≤ n) :
    1 / n ≤ m ^ (-1 / 6 : ℝ) := by
  have h0 : 0 < m ^ (1 / 6 : ℝ) := by positivity
  rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num, Real.rpow_neg hm.le, ← one_div]
  exact one_div_le_one_div_of_le h0 hn

/-- `(k1(m) + 1)^α ≤ D m^{α/2 + η}` for `0 < α ≤ 1`, `η > 0`, `m ≥ 3`, with
`D = 26 (α/η + 1)`: `k1 + 1 ≤ 26 √m log m` and `log m ≤ (α/η) m^{η/α}`. -/
lemma k1_add_one_rpow_le {α η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : 0 < η) {m : ℕ}
    (hm : 3 ≤ m) : ((k1 m : ℝ) + 1) ^ α ≤ 26 * (α / η + 1) * (m : ℝ) ^ (α / 2 + η) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsq : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hlog1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hk : (k1 m : ℝ) + 1 ≤ 26 * √(m : ℝ) * Real.log m := by
    have := k1_le m; nlinarith
  have hlog : Real.log m ≤ α / η * (m : ℝ) ^ (η / α) := by
    have := Real.log_le_rpow_div hm0.le (by positivity : 0 < η / α)
    calc Real.log m ≤ (m : ℝ) ^ (η / α) / (η / α) := this
      _ = α / η * (m : ℝ) ^ (η / α) := by field_simp
  have hY : (k1 m : ℝ) + 1 ≤ 26 * (α / η) * (m : ℝ) ^ (1 / 2 + η / α) := by
    rw [Real.rpow_add hm0, ← Real.sqrt_eq_rpow]
    calc (k1 m : ℝ) + 1 ≤ 26 * √(m : ℝ) * Real.log m := hk
      _ ≤ 26 * √(m : ℝ) * (α / η * (m : ℝ) ^ (η / α)) := by gcongr
      _ = 26 * (α / η) * (√(m : ℝ) * (m : ℝ) ^ (η / α)) := by ring
  have hpow : (26 * (α / η)) ^ α ≤ 26 * (α / η + 1) := by
    rcases le_total (26 * (α / η)) 1 with h | h
    · have := Real.rpow_le_one (by positivity) h hα0.le
      nlinarith [show 0 ≤ α / η by positivity]
    · have := Real.rpow_le_rpow_of_exponent_le h hα1
      rw [Real.rpow_one] at this; linarith
  calc ((k1 m : ℝ) + 1) ^ α ≤ (26 * (α / η) * (m : ℝ) ^ (1 / 2 + η / α)) ^ α :=
        Real.rpow_le_rpow (by positivity) hY hα0.le
    _ = (26 * (α / η)) ^ α * (m : ℝ) ^ (α / 2 + η) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le]
        congr 2; field_simp
    _ ≤ 26 * (α / η + 1) * (m : ℝ) ^ (α / 2 + η) := by gcongr

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- `q = Φ e^E` with `E = log(q/Φ)`, in the form of the statement:
`q(m, n) = f(u)/m · exp(√m g(u) + E)`. -/
lemma eq_mul_exp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (partitionNumberAtMost m n : ℝ) = F V (n / √(m : ℝ)) / m *
      Real.exp (√(m : ℝ) * G V (n / √(m : ℝ)) +
        Real.log (partitionNumberAtMost m n / approx V m n)) := by
  have hq : (0 : ℝ) < partitionNumberAtMost m n := by exact_mod_cast partitionNumberAtMost_pos hn
  have hΦ := hV.approx_pos hm hn
  rw [Real.exp_add, Real.exp_log (_root_.div_pos hq hΦ), ← mul_assoc]
  change _ = approx V m n * _
  field_simp

/-- **Szekeres's formula** (Canfield's Theorem) for a solution `V` of (1.3): for `ε > 0`,
uniformly for `n ≥ m^{1/6}`, `q(m, n) = f(u)/m · exp(√m g(u) + E)` with `|E| ≤ C m^{-1/6+ε}`.
For `n ≤ m^{1/4}` this is Step 8; for larger `n` it is Step 22 with `ε' = min ε (1/12)`,
`α = 1/3 + ε'`, `β = 1/3`, `δ1 = β/(1 + α)` and `E = log(1 + b)`. -/
theorem szekeres {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (partitionNumberAtMost m n : ℝ) =
          F V (n / √(m : ℝ)) / m * Real.exp (√(m : ℝ) * G V (n / √(m : ℝ)) + E) := by
  set ε' := min ε (1 / 12) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 12 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set α := 1 / 3 + ε' with hα
  set δ1 := 1 / (4 + 3 * ε') with hδ1
  have hδ10 : 0 < δ1 := by positivity
  have hδ14 : δ1 < 1 / 4 := by
    rw [hδ1, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h10 : (1 / 3 : ℝ) ≤ (1 + α) * δ1 := by
    rw [hδ1, hα, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨C, M, hmain⟩ := hV.main_bound (α := α) (β := 1 / 3) (δ1 := δ1) (by linarith)
    (by norm_num) (by linarith) hδ10 hδ14 h10 (by linarith) (by linarith)
  obtain ⟨K, Mb, hbase⟩ := hV.base_case
  set D := 26 * (α / (ε' / 2) + 1) with hD
  have hD0 : 0 < D := by positivity
  set C' := |C| * D with hC'
  -- `C' m^{-1/6 + ε'} ≤ 1/2` for large `m`
  obtain ⟨Ms, hMs⟩ := exists_nat_ge ((2 * C' + 1) ^ (12 : ℝ))
  refine ⟨max (2 * |K|) (2 * C'), max (max M Mb) (max Ms 3), fun m n hm hn ↦ ?_⟩
  have hmM : M ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmMb : Mb ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmMs : Ms ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3 : 3 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := (Real.one_le_rpow hm1 (by norm_num)).trans hn
    exact_mod_cast this
  have hexp : (m : ℝ) ^ (-1 / 6 + ε') ≤ (m : ℝ) ^ (-1 / 6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  refine ⟨Real.log (partitionNumberAtMost m n / approx V m n), ?_,
    hV.eq_mul_exp (by omega) hn1⟩
  rcases le_or_gt ((n : ℝ) ^ 4) m with h4 | h4
  · -- Step 8
    have hb := hbase m n hmMb hn1 h4
    have k1 := pow_three_div_le_rpow hm1 (Nat.cast_nonneg n) h4
    have k2 := one_div_le_rpow_neg hm0 hn
    have k3 : (m : ℝ) ^ (-1 / 4 : ℝ) ≤ (m : ℝ) ^ (-1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have k4 : (m : ℝ) ^ (-1 / 6 : ℝ) ≤ (m : ℝ) ^ (-1 / 6 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hx0 : 0 ≤ (n : ℝ) ^ 3 / m + 1 / n := by positivity
    calc _ ≤ K * ((n : ℝ) ^ 3 / m + 1 / n) := hb
      _ ≤ |K| * ((n : ℝ) ^ 3 / m + 1 / n) := mul_le_mul_of_nonneg_right (le_abs_self K) hx0
      _ ≤ |K| * (2 * (m : ℝ) ^ (-1 / 6 + ε)) := by gcongr; linarith
      _ = 2 * |K| * (m : ℝ) ^ (-1 / 6 + ε) := by ring
      _ ≤ max (2 * |K|) (2 * C') * (m : ℝ) ^ (-1 / 6 + ε) := by gcongr; exact le_max_left _ _
  · -- Step 22
    have hn14 : (m : ℝ) ^ (1 / 4 : ℝ) < n := by
      by_contra h
      have h' : (n : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := not_lt.1 h
      have : (n : ℝ) ^ 4 ≤ ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h' 4
      rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hm0.le] at this
      norm_num at this
      linarith
    have hnδ : (m : ℝ) ^ δ1 ≤ n :=
      (Real.rpow_le_rpow_of_exponent_le hm1 hδ14.le).trans hn14.le
    have hb := hmain m n hmM hnδ
    have hk := k1_add_one_rpow_le (α := α) (η := ε' / 2) (by positivity) (by linarith)
      (by positivity) hm3
    have hmin : min (n : ℝ) (k1 m + 1) ^ α ≤ ((k1 m : ℝ) + 1) ^ α :=
      Real.rpow_le_rpow (le_min (by positivity) (by positivity)) (min_le_right _ _) (by positivity)
    have hpow : (m : ℝ) ^ (α / 2 + ε' / 2) / (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (-1 / 6 + ε') := by
      rw [← Real.rpow_sub hm0, hα]; ring_nf
    have hb' : |err V m n| ≤ C' * (m : ℝ) ^ (-1 / 6 + ε') := by
      calc |err V m n| ≤ C * min (n : ℝ) (k1 m + 1) ^ α / (m : ℝ) ^ (1 / 3 : ℝ) := hb
        _ ≤ |C| * min (n : ℝ) (k1 m + 1) ^ α / (m : ℝ) ^ (1 / 3 : ℝ) := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * (D * (m : ℝ) ^ (α / 2 + ε' / 2)) / (m : ℝ) ^ (1 / 3 : ℝ) := by
            gcongr; exact hmin.trans hk
        _ = C' * (m : ℝ) ^ (-1 / 6 + ε') := by rw [hC', ← hpow]; ring
    have hsmall : C' * (m : ℝ) ^ (-1 / 6 + ε') ≤ 1 / 2 := by
      have h12 : (m : ℝ) ^ (-1 / 6 + ε') ≤ (m : ℝ) ^ (-1 / 12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      have hMs' : (2 * C' + 1) ^ (12 : ℝ) ≤ m := hMs.trans (by exact_mod_cast hmMs)
      have h2 : 2 * C' + 1 ≤ (m : ℝ) ^ (1 / 12 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hMs' (by norm_num : (0 : ℝ) ≤ 1 / 12)
        rwa [← Real.rpow_mul (by positivity), show (12 : ℝ) * (1 / 12) = 1 by norm_num,
          Real.rpow_one] at this
      have h3 : (m : ℝ) ^ (-1 / 12 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ) = 1 := by
        rw [← Real.rpow_add hm0]; norm_num
      have h4 : 0 ≤ (m : ℝ) ^ (-1 / 12 : ℝ) := by positivity
      have hC'0 : 0 ≤ C' := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h12 hC'0]
    have hlog : Real.log (partitionNumberAtMost m n / approx V m n) = Real.log (1 + err V m n) := by
      rw [err, add_sub_cancel]
    rw [hlog]
    calc |Real.log (1 + err V m n)| ≤ 2 * |err V m n| := abs_log_one_add_le (hb'.trans hsmall)
      _ ≤ 2 * C' * (m : ℝ) ^ (-1 / 6 + ε') := by linarith
      _ ≤ 2 * C' * (m : ℝ) ^ (-1 / 6 + ε) := by gcongr
      _ ≤ max (2 * |K|) (2 * C') * (m : ℝ) ^ (-1 / 6 + ε) := by gcongr; exact le_max_right _ _

/-- **Canfield's Remark after the Theorem** for a solution `V` of (1.3): uniformly for `n ≥ 1`,
`q(m, n) = f(u)/m · exp(√m g(u) + E)` with `|E| ≤ C (m^{-1/6+ε} + 1/n)`: for `n ≥ m^{1/6}` this
is `szekeres`, and for `n < m^{1/6}` Step 8 gives `|E| = O(n³/m + 1/n)` with
`n³/m ≤ m^{-1/2}`. -/
theorem szekeres_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n →
      ∃ E : ℝ, |E| ≤ C * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) ∧
        (partitionNumberAtMost m n : ℝ) =
          F V (n / √(m : ℝ)) / m * Real.exp (√(m : ℝ) * G V (n / √(m : ℝ)) + E) := by
  obtain ⟨C, M, h⟩ := hV.szekeres hε
  obtain ⟨K, Mb, hbase⟩ := hV.base_case
  refine ⟨max |C| |K|, max (max M Mb) 1, fun m n hm hn ↦ ?_⟩
  have hmM : M ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmMb : Mb ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm1' : 1 ≤ m := (le_max_right _ _).trans hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1'
  have hm0 : (0 : ℝ) < m := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ (m : ℝ) ^ (-1 / 6 + ε) := by positivity
  have hpos' : 0 ≤ 1 / (n : ℝ) := by positivity
  rcases le_or_gt ((m : ℝ) ^ (1 / 6 : ℝ)) n with h6 | h6
  · obtain ⟨E, hE, heq⟩ := h m n hmM h6
    refine ⟨E, hE.trans ?_, heq⟩
    calc C * (m : ℝ) ^ (-1 / 6 + ε) ≤ |C| * (m : ℝ) ^ (-1 / 6 + ε) := by
          gcongr; exact le_abs_self C
      _ ≤ max |C| |K| * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) := by
          gcongr
          · exact le_max_left _ _
          · linarith
  · refine ⟨Real.log (partitionNumberAtMost m n / approx V m n), ?_, hV.eq_mul_exp hm1' hn⟩
    have h6' : (n : ℝ) ≤ (m : ℝ) ^ (1 / 6 : ℝ) := h6.le
    have hp : ∀ k : ℕ, (n : ℝ) ^ k ≤ (m : ℝ) ^ ((k : ℝ) / 6) := fun k ↦ by
      calc (n : ℝ) ^ k ≤ ((m : ℝ) ^ (1 / 6 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h6' k
        _ = (m : ℝ) ^ ((k : ℝ) / 6) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; ring_nf
    have h4 : (n : ℝ) ^ 4 ≤ m := by
      refine (hp 4).trans ?_
      calc (m : ℝ) ^ (((4 : ℕ) : ℝ) / 6) ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        _ = m := Real.rpow_one _
    have hb := hbase m n hmMb hn h4
    have h3 : (n : ℝ) ^ 3 / m ≤ (m : ℝ) ^ (-1 / 6 + ε) := by
      calc (n : ℝ) ^ 3 / m ≤ (m : ℝ) ^ (((3 : ℕ) : ℝ) / 6) / m := by gcongr; exact hp 3
        _ = (m : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm0]; norm_num
        _ ≤ (m : ℝ) ^ (-1 / 6 + ε) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hx0 : 0 ≤ (n : ℝ) ^ 3 / m + 1 / n := by positivity
    calc _ ≤ K * ((n : ℝ) ^ 3 / m + 1 / n) := hb
      _ ≤ |K| * ((n : ℝ) ^ 3 / m + 1 / n) := mul_le_mul_of_nonneg_right (le_abs_self K) hx0
      _ ≤ max |C| |K| * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) := by
          gcongr
          · exact le_max_right _ _

/-- **Szekeres's formula as an asymptotic equivalence** for a solution `V` of (1.3): along any
`n(m) ≥ m^{1/6}`, `q(m, n(m)) ~ f(u)/m · exp(√m g(u))`, as the error term of `szekeres` (with
`ε = 1/12`) tends to `0`. -/
theorem isEquivalent {k : ℕ → ℕ} (hk : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 6 : ℝ) ≤ k m) :
    (fun m : ℕ ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m : ℕ ↦ F V (k m / √(m : ℝ)) / m * Real.exp (√(m : ℝ) * G V (k m / √(m : ℝ))) := by
  obtain ⟨C, M, h⟩ := hV.szekeres (ε := 1 / 12) (by norm_num)
  refine isEquivalent_of_tendsto_one ?_
  have hdec : Tendsto (fun m : ℕ ↦ |C| * (m : ℝ) ^ (-1 / 12 : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop).const_mul |C|
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun m ↦ ?_)
    simp only [Function.comp]; norm_num
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ k m ∧
      |Real.log (partitionNumberAtMost m (k m) / approx V m (k m))| ≤
        |C| * (m : ℝ) ^ (-1 / 12 : ℝ) := by
    filter_upwards [hk, eventually_ge_atTop (max M 1)] with m hkm hmM
    have hm1 : 1 ≤ m := (le_max_right _ _).trans hmM
    have hk1 : 1 ≤ k m := by
      have : (1 : ℝ) ≤ k m :=
        (Real.one_le_rpow (by exact_mod_cast hm1) (by norm_num)).trans hkm
      exact_mod_cast this
    obtain ⟨E, hE, heq⟩ := h m (k m) ((le_max_left _ _).trans hmM) hkm
    refine ⟨hm1, hk1, ?_⟩
    have hΦ := hV.approx_pos hm1 hk1
    have hlog : Real.log (partitionNumberAtMost m (k m) / approx V m (k m)) = E := by
      rw [heq, Real.exp_add, ← mul_assoc]
      change Real.log (approx V m (k m) * Real.exp E / approx V m (k m)) = E
      rw [mul_div_cancel_left₀ _ hΦ.ne', Real.log_exp]
    rw [hlog]
    refine hE.trans ?_
    rw [show (-1 / 6 + 1 / 12 : ℝ) = -1 / 12 by norm_num]
    gcongr
    exact le_abs_self C
  have hlog : Tendsto (fun m : ℕ ↦
      Real.log (partitionNumberAtMost m (k m) / approx V m (k m))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [hev] with m hm
    rw [Real.norm_eq_abs]; exact hm.2.2
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [hev] with m hm
  have hq : (0 : ℝ) < partitionNumberAtMost m (k m) := by
    exact_mod_cast partitionNumberAtMost_pos hm.2.1
  simp only [Function.comp, Pi.div_apply]
  rw [Real.exp_log (_root_.div_pos hq (hV.approx_pos hm.1 hm.2.1))]
  rfl

end IsSolution

end Nat.Szekeres
