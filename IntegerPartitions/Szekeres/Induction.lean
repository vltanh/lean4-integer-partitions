module

public import IntegerPartitions.Szekeres.BaseCase
public import IntegerPartitions.Szekeres.LargeParts
import IntegerPartitions.Recurrence.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The induction on the relative error (Canfield's Steps 9, 10, 15, 16, 19, 20, 22)

Canfield bounds the relative error `b(m, n) = q(m, n)/Φ(m, n) - 1` by `C n^α/m^β` (Step 9) by
induction: on an initial segment `m^{δ1} ≤ n ≤ m^{δ2}` from the base case (Step 10); for
`m^{δ2} < n ≤ 25 √m log m` from the recursion of Step 11 and the product expansion of Steps 14 and
18, using the lower bounds of the crucial difference `α e^{-g'}/n - β e^{-v} n/m` for small
`u ≤ ε0` (Step 15) and large `u ≥ ε0` (Step 19); and for `n > 25 √m log m` by his Lemma (Step 21).
With `α = 1/3 + ε`, `β = 1/3`, `δ2 = 1/4` and `δ1 = β/(1 + α)` (Step 22) this gives
`b(m, n) = O(m^{-1/6+ε})` for `n ≥ m^{1/6}`.

## Main statements

* `Nat.Szekeres.IsSolution.initial_segment`: Steps 9 and 10.
* `Nat.Szekeres.IsSolution.crucial_small`, `Nat.Szekeres.IsSolution.crucial_large`: Steps 15
  and 19.
* `Nat.Szekeres.IsSolution.inductive_step`: Steps 16 and 20.
* `Nat.Szekeres.IsSolution.szekeres`: Step 22, Szekeres's formula for a solution of (1.3).

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 9-22.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

lemma partitionNumberAtMost_pos {m n : ℕ} (hn : 1 ≤ n) : 0 < partitionNumberAtMost m n := by
  rw [partitionNumberAtMost, Finset.card_pos]
  refine ⟨Partition.indiscrete m, Partition.mem_atMostParts.2 ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · exact (Partition.card_parts_le _).trans (Nat.zero_le _)
  · rw [Partition.indiscrete_parts hm]; simpa using hn

/-- `|e^x - 1| ≤ |x| e^{|x|}`. -/
lemma abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h := Real.add_one_le_exp x
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- `n³/m ≤ n^α/m^β` when `n⁴ ≤ m` and `(3 - α)/4 ≤ 1 - β` (Canfield's Step 10,
`(3 - α) δ2 ≤ 1 - β` with `δ2 = 1/4`). -/
lemma pow_three_div_le {m n α β : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h4 : n ^ 4 ≤ m) (hα3 : α ≤ 3)
    (h2 : (3 - α) / 4 ≤ 1 - β) : n ^ 3 / m ≤ n ^ α / m ^ β := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hn14 : n ≤ m ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h
  have h3 : n ^ (3 - α) ≤ m ^ (1 - β) := by
    calc n ^ (3 - α) ≤ (m ^ (1 / 4 : ℝ)) ^ (3 - α) :=
          Real.rpow_le_rpow hn0.le hn14 (by linarith)
      _ = m ^ ((3 - α) / 4) := by rw [← Real.rpow_mul hm0.le]; ring_nf
      _ ≤ m ^ (1 - β) := Real.rpow_le_rpow_of_exponent_le hm h2
  have e1 : n ^ 3 = n ^ (3 - α) * n ^ α := by
    rw [← Real.rpow_add hn0, sub_add_cancel, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have e2 : m = m ^ (1 - β) * m ^ β := by
    rw [← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one]
  rw [e1, div_le_div_iff₀ hm0 (by positivity)]
  conv_rhs => rw [e2]
  have : 0 < n ^ α := by positivity
  have : 0 < m ^ β := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ n ^ α * m ^ β)]

/-- `1/n ≤ n^α/m^β` when `m^δ ≤ n` and `β ≤ (1 + α) δ` (Canfield's Step 10). -/
lemma one_div_le_rpow {m n α β δ : ℝ} (hm : 1 ≤ m) (hn : 0 < n) (hδ : m ^ δ ≤ n)
    (hα : 0 ≤ 1 + α) (h1 : β ≤ (1 + α) * δ) : 1 / n ≤ n ^ α / m ^ β := by
  have hm0 : 0 < m := by linarith
  have h : m ^ β ≤ n ^ (1 + α) := by
    calc m ^ β ≤ m ^ ((1 + α) * δ) := Real.rpow_le_rpow_of_exponent_le hm h1
      _ = (m ^ δ) ^ (1 + α) := by rw [← Real.rpow_mul hm0.le]; ring_nf
      _ ≤ n ^ (1 + α) := Real.rpow_le_rpow (by positivity) hδ hα
  rw [Real.rpow_add hn, Real.rpow_one] at h
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith

/-- The inequality behind Canfield's Steps 16 and 20: from the recursion
`1 + b = T1(1 + b1) + T2(1 + b2)` with `T1, T2 ≥ 0`, `|b1| ≤ C X P1`, `|b2| ≤ C X P2`,
`|T1 + T2 - 1| ≤ K/m` and `T1 P1 + T2 P2 ≤ 1 - Δ + K/m`, the bound `|b| ≤ C X` follows once
`K/m + C X (K/m - Δ) ≤ 0`. -/
lemma abs_le_of_recursion {b b1 b2 T1 T2 P1 P2 X C K Δ m : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hrec : 1 + b = T1 * (1 + b1) + T2 * (1 + b2)) (hb1 : |b1| ≤ C * X * P1)
    (hb2 : |b2| ≤ C * X * P2) (hsum : |T1 + T2 - 1| ≤ K / m)
    (hprod : T1 * P1 + T2 * P2 ≤ 1 - Δ + K / m) (hC : 0 ≤ C * X)
    (hkey : K / m + C * X * (K / m - Δ) ≤ 0) : |b| ≤ C * X := by
  have hb : b = (T1 + T2 - 1) + T1 * b1 + T2 * b2 := by linarith
  rw [hb]
  have h1 : |T1 * b1| ≤ T1 * (C * X * P1) := by
    rw [abs_mul, abs_of_nonneg hT1]; exact mul_le_mul_of_nonneg_left hb1 hT1
  have h2 : |T2 * b2| ≤ T2 * (C * X * P2) := by
    rw [abs_mul, abs_of_nonneg hT2]; exact mul_le_mul_of_nonneg_left hb2 hT2
  have h3 : C * X * (T1 * P1 + T2 * P2) ≤ C * X * (1 - Δ + K / m) :=
    mul_le_mul_of_nonneg_left hprod hC
  calc |(T1 + T2 - 1) + T1 * b1 + T2 * b2| ≤ |T1 + T2 - 1| + |T1 * b1| + |T2 * b2| :=
        abs_add_three _ _ _
    _ ≤ K / m + T1 * (C * X * P1) + T2 * (C * X * P2) := by linarith
    _ ≤ C * X := by nlinarith

/-- The growth condition of Canfield's Step 20: if `(1 - α)/2 < 1 - β` and `0 ≤ α ≤ 1`, then
`D n^{1-α} m^β ≤ m` for `n ≤ 25 √m log m` and `m` large, as
`n^{1-α} ≤ (25 √m log m)^{1-α} = O(m^{(1-α)/2 + γ/2})` with `γ = 1 - β - (1 - α)/2 > 0`. -/
lemma step20_growth {α β D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h20 : (1 - α) / 2 < 1 - β)
    (hD : 0 ≤ D) : ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m →
      D * (n : ℝ) ^ (1 - α) * (m : ℝ) ^ β ≤ m := by
  set γ := 1 - β - (1 - α) / 2 with hγ
  have hγ0 : 0 < γ := by linarith
  set L := 1 + 50 / γ with hL
  obtain ⟨M, hM⟩ := exists_nat_ge ((D * L + 1) ^ (2 / γ))
  refine ⟨max M 1, fun m n hm hn ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hMm : (D * L + 1) ^ (2 / γ) ≤ m := hM.trans (by exact_mod_cast le_of_max_le_left hm)
  have hlog : Real.log m ≤ 2 / γ * (m : ℝ) ^ (γ / 2) := by
    have := Real.log_le_rpow_div hm0.le (by positivity : 0 < γ / 2)
    calc Real.log m ≤ (m : ℝ) ^ (γ / 2) / (γ / 2) := this
      _ = 2 / γ * (m : ℝ) ^ (γ / 2) := by field_simp
  have hY : (n : ℝ) ≤ 50 / γ * (m : ℝ) ^ (1 / 2 + γ / 2) := by
    rw [Real.rpow_add hm0]
    calc (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m := hn
      _ ≤ 25 * (m : ℝ) ^ (1 / 2 : ℝ) * (2 / γ * (m : ℝ) ^ (γ / 2)) := by
          rw [Real.sqrt_eq_rpow]; gcongr
      _ = 50 / γ * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (γ / 2)) := by field_simp; ring
  have h1α : 0 ≤ 1 - α := by linarith
  have hx : (50 / γ) ^ (1 - α) ≤ L := by
    rcases le_total (50 / γ) 1 with h | h
    · have := Real.rpow_le_one (by positivity) h h1α
      rw [hL]; linarith [show 0 ≤ 50 / γ by positivity]
    · have := Real.rpow_le_rpow_of_exponent_le h (show 1 - α ≤ 1 by linarith)
      rw [Real.rpow_one] at this; rw [hL]; linarith
  have hpow : (n : ℝ) ^ (1 - α) ≤ L * (m : ℝ) ^ ((1 - α) / 2 + γ / 2) := by
    calc (n : ℝ) ^ (1 - α) ≤ (50 / γ * (m : ℝ) ^ (1 / 2 + γ / 2)) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) hY h1α
      _ = (50 / γ) ^ (1 - α) * (m : ℝ) ^ ((1 / 2 + γ / 2) * (1 - α)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le]
      _ ≤ L * (m : ℝ) ^ ((1 - α) / 2 + γ / 2) :=
          mul_le_mul hx (Real.rpow_le_rpow_of_exponent_le hm1 (by nlinarith)) (by positivity)
            (by positivity)
  have hexp : (1 - α) / 2 + γ / 2 + β = 1 - γ / 2 := by rw [hγ]; ring
  have hDL : D * L + 1 ≤ (m : ℝ) ^ (γ / 2) := by
    have := Real.rpow_le_rpow (by positivity) hMm (by positivity : 0 ≤ γ / 2)
    rwa [← Real.rpow_mul (by positivity), show 2 / γ * (γ / 2) = 1 by field_simp,
      Real.rpow_one] at this
  have hL0 : 0 ≤ L := by positivity
  calc D * (n : ℝ) ^ (1 - α) * (m : ℝ) ^ β ≤
        D * (L * (m : ℝ) ^ ((1 - α) / 2 + γ / 2)) * (m : ℝ) ^ β := by gcongr
    _ = D * L * (m : ℝ) ^ ((1 - α) / 2 + γ / 2 + β) := by
        rw [Real.rpow_add hm0 ((1 - α) / 2 + γ / 2) β]; ring
    _ = D * L * (m : ℝ) ^ (1 - γ / 2) := by rw [hexp]
    _ ≤ (m : ℝ) ^ (γ / 2) * (m : ℝ) ^ (1 - γ / 2) := by gcongr; linarith
    _ = m := by rw [← Real.rpow_add hm0]; norm_num

/-- `m^{1/4} ≥ R` once `m ≥ R⁴`. -/
lemma le_rpow_quarter {R : ℝ} {m : ℕ} (hR : 0 ≤ R) (hm : R ^ 4 ≤ m) : R ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
  have := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hR, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
    Real.rpow_one] at this

/-- The closing inequality of Canfield's Step 16 (small `u`): with `Δ ≥ ((α - β)/2) n/m`,
`n ≥ 4K/(α - β)`, `C ≥ 4K/(α - β)` and `n^α/m^β ≥ 1/n` (that is, `β ≤ (1 + α) δ2`),
`K/m + C X (K/m - Δ) ≤ 0`. -/
lemma key_small {K a C X n m Δ : ℝ} (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (hK : 0 ≤ K)
    (hCK : 4 * K / a ≤ C) (hnK : 4 * K / a ≤ n) (hXn : 1 / n ≤ X) (hΔ : a / 2 * (n / m) ≤ Δ) :
    K / m + C * X * (K / m - Δ) ≤ 0 := by
  have hX0 : 0 ≤ X := (by positivity : (0 : ℝ) ≤ 1 / n).trans hXn
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * K / a).trans hCK
  have h1 : K / m ≤ a / 4 * (n / m) := by
    rw [div_le_iff₀ ha] at hnK
    rw [show a / 4 * (n / m) = (n * a / 4) / m by ring]
    gcongr
    linarith
  have h2 : K / m - Δ ≤ -(a / 4 * (n / m)) := by linarith
  have h3 : K / m ≤ C * X * (a / 4 * (n / m)) := by
    calc K / m = 4 * K / a * (1 / n) * (a / 4 * (n / m)) := by field_simp
      _ ≤ C * X * (a / 4 * (n / m)) := by gcongr
  have h4 : C * X * (K / m - Δ) ≤ C * X * -(a / 4 * (n / m)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hX0)
  linarith

/-- The closing inequality of Canfield's Step 20 (large `u`): with `Δ ≥ (α - β) c1/n`,
`K/m ≤ (α - β) c1/(2n)`, `K/m ≤ X (α - β) c1/(2n)` and `C ≥ 1`,
`K/m + C X (K/m - Δ) ≤ 0`. -/
lemma key_large {K b C X n m Δ : ℝ} (hn : 0 < n) (hb : 0 < b) (hC : 1 ≤ C) (hX0 : 0 ≤ X)
    (h1 : K / m ≤ b / (2 * n)) (h2 : K / m ≤ X * (b / (2 * n))) (hΔ : b / n ≤ Δ) :
    K / m + C * X * (K / m - Δ) ≤ 0 := by
  have h3 : K / m - Δ ≤ -(b / (2 * n)) := by
    have : b / n = 2 * (b / (2 * n)) := by field_simp
    linarith
  have h4 : C * X * (K / m - Δ) ≤ C * X * -(b / (2 * n)) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) hX0)
  have h5 : X * (b / (2 * n)) ≤ C * X * (b / (2 * n)) := by
    have : 0 ≤ X * (b / (2 * n)) := by positivity
    nlinarith
  linarith

/-- From the growth condition of Step 20, `D n^{1-α} m^β ≤ m` with `D = 2K/b`, to
`K/m ≤ (n^α/m^β) b/(2n)`. -/
lemma le_of_growth {K b n m α β : ℝ} (hn : 0 < n) (hm : 0 < m) (hb : 0 < b)
    (h : 2 * K / b * n ^ (1 - α) * m ^ β ≤ m) : K / m ≤ n ^ α / m ^ β * (b / (2 * n)) := by
  have hnα : 0 < n ^ α := by positivity
  have hmβ : 0 < m ^ β := by positivity
  have e : n = n ^ (1 - α) * n ^ α := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  rw [div_le_iff₀ hm]
  have h' : 2 * K * n ^ (1 - α) * m ^ β ≤ b * m := by
    have := mul_le_mul_of_nonneg_left h hb.le
    calc 2 * K * n ^ (1 - α) * m ^ β = b * (2 * K / b * n ^ (1 - α) * m ^ β) := by field_simp
      _ ≤ b * m := this
  have e3 : b / (2 * n) = b / (2 * (n ^ (1 - α) * n ^ α)) := by rw [← e]
  have e2 : n ^ α / m ^ β * (b / (2 * n)) * m = b * m / (2 * n ^ (1 - α) * m ^ β) := by
    rw [e3]
    field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith


namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

lemma err_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    err V m n = Real.exp (Real.log (partitionNumberAtMost m n / approx V m n)) - 1 := by
  rw [Real.exp_log (_root_.div_pos (by exact_mod_cast partitionNumberAtMost_pos hn)
    (hV.approx_pos hm hn))]
  rfl

/-- **Canfield's Steps 9 and 10**: on the initial segment `m^{δ1} ≤ n ≤ m^{1/4}`,
`|b(m, n)| ≤ C n^α/m^β`, from Step 8's `b = O(n³/m + 1/n)` when `β ≤ (1 + α) δ1` and
`(3 - α)/4 ≤ 1 - β`. -/
theorem initial_segment {α β δ1 : ℝ} (hα0 : 0 ≤ α) (hα3 : α ≤ 3) (hδ1 : 0 ≤ δ1)
    (h1 : β ≤ (1 + α) * δ1) (h2 : (3 - α) / 4 ≤ 1 - β) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ δ1 ≤ n → (n : ℝ) ^ 4 ≤ m →
      |err V m n| ≤ C * (n : ℝ) ^ α / (m : ℝ) ^ β := by
  obtain ⟨K, M, hK⟩ := hV.base_case
  refine ⟨2 * |K| * Real.exp (2 * |K|), max M 1, fun m n hm hδ h4 ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := (Real.one_le_rpow hm' hδ1).trans hδ
    exact_mod_cast this
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hE := hK m n (le_of_max_le_left hm) hn1 h4
  set E := Real.log (partitionNumberAtMost m n / approx V m n)
  have hx0 : 0 ≤ (n : ℝ) ^ 3 / m + 1 / n := by positivity
  have hE' : |E| ≤ |K| * ((n : ℝ) ^ 3 / m + 1 / n) :=
    hE.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hx0)
  have hx2 : (n : ℝ) ^ 3 / m + 1 / n ≤ 2 := by
    have : (n : ℝ) ^ 3 / m ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith [pow_le_pow_right₀ hn' (show 3 ≤ 4 by norm_num)]
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
    linarith
  have hE2 : |E| ≤ 2 * |K| := by nlinarith [abs_nonneg K]
  have hrp := pow_three_div_le hn' hm' h4 hα3 h2
  have hrq := one_div_le_rpow hm' (by linarith) hδ (by linarith) h1
  rw [hV.err_eq hm1 hn1]
  calc |Real.exp E - 1| ≤ |E| * Real.exp |E| := abs_exp_sub_one_le_mul_exp E
    _ ≤ (|K| * ((n : ℝ) ^ 3 / m + 1 / n)) * Real.exp (2 * |K|) := by gcongr
    _ ≤ (|K| * (2 * ((n : ℝ) ^ α / (m : ℝ) ^ β))) * Real.exp (2 * |K|) := by gcongr; linarith
    _ = 2 * |K| * Real.exp (2 * |K|) * (n : ℝ) ^ α / (m : ℝ) ^ β := by ring

/-- **Canfield's Step 15**: for `u > 0` with `4 α u² ≤ α - β` (this defines `ε0`),
`α e^{-g'}/u - β e^{-v} u ≥ ((α - β)/2) u`, from `e^{-g'} = 1 - e^{-v} ≥ u² - 2u⁴` and
`e^{-v} ≤ 1` (Comment 15). Multiplied by `1/√m`, this is
`α e^{-g'}/n - β e^{-v} n/m ≥ ((α - β)/2) u/√m`. -/
lemma crucial_small {α β u : ℝ} (hβ0 : 0 ≤ β) (hu : 0 < u) (hu2 : 4 * α * u ^ 2 ≤ α - β)
    (hα0 : 0 ≤ α) :
    (α - β) / 2 * u ≤ α * (1 - Real.exp (-V u)) / u - β * Real.exp (-V u) * u := by
  have hv := hV.pos hu
  have hlo := hV.sq_sub_le hu
  have hhi := hV.le_sq hu
  have e2 := exp_neg_le_quadratic hv.le
  have he1 : Real.exp (-V u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hv.le)
  have hv2 : V u ^ 2 ≤ u ^ 4 := by nlinarith
  have h1e : u ^ 2 - 2 * u ^ 4 ≤ 1 - Real.exp (-V u) := by nlinarith
  have k1 : α * (u - 2 * u ^ 3) ≤ α * (1 - Real.exp (-V u)) / u := by
    rw [le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left h1e hα0]
  have k2 : β * Real.exp (-V u) * u ≤ β * u := by
    have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hβ0 hu.le); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu2 hu.le]

/-- **Canfield's Step 19**: `α e^{-g'}/u - β e^{-v} u ≥ (α - β) e^{-g'}/u` for all `u > 0`,
from `e^v - 1 ≥ u²` (Comment 19, `t/(e^t - 1)` decreasing), so that `e^{-v} u² ≤ 1 - e^{-v}`.
Multiplied by `1/√m`, this is `α e^{-g'}/n - β e^{-v} n/m ≥ (α - β)(1 - e^{-v})/n`. -/
lemma crucial_large {α β u : ℝ} (hβ0 : 0 ≤ β) (hu : 0 < u) :
    (α - β) * (1 - Real.exp (-V u)) / u ≤
      α * (1 - Real.exp (-V u)) / u - β * Real.exp (-V u) * u := by
  have h := hV.sq_le_exp_sub_one hu
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos (-V u)
  have k : Real.exp (-V u) * u ^ 2 ≤ 1 - Real.exp (-V u) := by nlinarith
  have k2 : β * Real.exp (-V u) * u ≤ β * (1 - Real.exp (-V u)) / u := by
    rw [le_div_iff₀ hu]; nlinarith [mul_le_mul_of_nonneg_left k hβ0]
  have e : (α - β) * (1 - Real.exp (-V u)) / u =
      α * (1 - Real.exp (-V u)) / u - β * (1 - Real.exp (-V u)) / u := by ring
  linarith

/-- `1 - e^{-v} ≥ c/(1 + c)` when `u² ≥ c ≥ 0`, as `e^v ≥ 1 + u²`: the constant `c1` of
Canfield's Step 19 for `u ≥ ε0`. -/
lemma le_one_sub_exp_neg {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) (hcu : c ≤ u ^ 2) :
    c / (1 + c) ≤ 1 - Real.exp (-V u) := by
  have h := hV.sq_le_exp_sub_one hu
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos (-V u)
  rw [div_le_iff₀ (by linarith)]
  nlinarith


end IsSolution

/-- `n^α/(m - n)^β = (n^α/m^β)(m/(m - n))^β`: the form of the hypothesis on `b(m - n, n)` used
in Canfield's Step 12. -/
lemma rpow_div_sub_eq {m n α β : ℝ} (hn : 0 < n) (hnm : n < m) :
    n ^ α / (m - n) ^ β = n ^ α / m ^ β * (m / (m - n)) ^ β := by
  have hm : 0 < m := hn.trans hnm
  rw [Real.div_rpow hm.le (by linarith)]
  have : 0 < (m - n) ^ β := Real.rpow_pos_of_pos (by linarith) β
  have : 0 < m ^ β := Real.rpow_pos_of_pos hm β
  field_simp

/-- `(n - 1)^α/m^β = (n^α/m^β)((n - 1)/n)^α`: the form of the hypothesis on `b(m, n - 1)` used in
Canfield's Step 12. -/
lemma sub_one_rpow_div_eq {m n α β : ℝ} (hn : 1 ≤ n) :
    (n - 1) ^ α / m ^ β = n ^ α / m ^ β * ((n - 1) / n) ^ α := by
  rw [Real.div_rpow (by linarith) (by linarith)]
  have : 0 < n ^ α := Real.rpow_pos_of_pos (by linarith) α
  field_simp

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- The closing inequality of Canfield's Steps 16 and 20, with the case split on `u = n/√m` at
`4αu² = α - β` (the threshold `ε0` of Step 15): for small `u` the crucial difference is at least
`((α - β)/2) n/m` (Step 15) and `key_small` applies; for large `u` it is at least
`(α - β) c1/n` with `c1 = e0/(1 + e0)` (Step 19) and `key_large` applies, with the growth
conditions `hg1`, `hg2` of Step 20. -/
lemma key_ineq {α β Kp C e0 c1 : ℝ} {m n : ℕ} (hα0 : 0 < α) (hβ0 : 0 ≤ β) (hβα : β < α)
    (h16 : β ≤ (1 + α) * (1 / 4)) (hKp0 : 0 ≤ Kp) (hC1 : 1 ≤ C) (hCK : 4 * Kp / (α - β) ≤ C)
    (he0 : e0 = (α - β) / (4 * α)) (hc1 : c1 = e0 / (1 + e0)) (hm1 : 1 ≤ m) (hn : 1 ≤ n)
    (hn14 : (m : ℝ) ^ (1 / 4 : ℝ) ≤ n) (hnKa : 4 * Kp / (α - β) ≤ n)
    (hg2 : 2 * Kp / ((α - β) * c1) * n ≤ m)
    (hg1 : 2 * Kp / ((α - β) * c1) * (n : ℝ) ^ (1 - α) * (m : ℝ) ^ β ≤ m) :
    Kp / m + C * ((n : ℝ) ^ α / (m : ℝ) ^ β) * (Kp / m -
      (α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n -
        β * Real.exp (-V (n / √(m : ℝ))) * (n / m))) ≤ 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsm := Real.sqrt_pos.2 hm'
  have ha0 : 0 < α - β := by linarith
  have he0p : 0 < e0 := by rw [he0]; positivity
  have hc1p : 0 < c1 := by rw [hc1]; positivity
  set e := Real.exp (-V (n / √(m : ℝ))) with he
  set u := (n : ℝ) / √(m : ℝ) with hu
  have hu0 : 0 < u := by positivity
  set Δ := α * (1 - e) / n - β * e * (n / m) with hΔdef
  have hΔu : Δ = 1 / √(m : ℝ) * (α * (1 - e) / u - β * e * u) := by
    rw [hΔdef, hu]
    field_simp
    rw [Real.sq_sqrt hm'.le]
    ring
  have hnm_u : (n : ℝ) / m = 1 / √(m : ℝ) * u := by
    rw [hu]; field_simp; rw [Real.sq_sqrt hm'.le]
  have h1n_u : 1 / (n : ℝ) = 1 / √(m : ℝ) / u := by rw [hu]; field_simp
  rcases le_or_gt (4 * α * u ^ 2) (α - β) with hsmall | hlarge
  · have hcs := hV.crucial_small hβ0 hu0 hsmall hα0.le
    have hΔ' : (α - β) / 2 * (n / m) ≤ Δ := by
      rw [hΔu, hnm_u]
      have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / √(m : ℝ))
      linarith
    have hXn : 1 / (n : ℝ) ≤ (n : ℝ) ^ α / (m : ℝ) ^ β :=
      one_div_le_rpow (by exact_mod_cast hm1) hn' hn14 (by linarith) h16
    exact key_small hn' hm' ha0 hKp0 hCK hnKa hXn hΔ'
  · have hcl := hV.crucial_large (α := α) hβ0 hu0
    have he0u : e0 ≤ u ^ 2 := by
      rw [he0, div_le_iff₀ (by positivity)]; linarith
    have h1e := hV.le_one_sub_exp_neg hu0 he0p.le he0u
    rw [← hc1] at h1e
    have hΔ' : (α - β) * c1 / n ≤ Δ := by
      have k : (α - β) * c1 / u ≤ α * (1 - e) / u - β * e * u := by
        refine le_trans ?_ hcl
        rw [div_le_div_iff_of_pos_right hu0]
        exact mul_le_mul_of_nonneg_left h1e ha0.le
      have := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ 1 / √(m : ℝ))
      rw [hΔu]
      calc (α - β) * c1 / n = (α - β) * c1 * (1 / n) := by ring
        _ = 1 / √(m : ℝ) * ((α - β) * c1 / u) := by rw [h1n_u]; ring
        _ ≤ _ := this
    have k1 : Kp / m ≤ (α - β) * c1 / (2 * n) := by
      rw [div_le_div_iff₀ hm' (by positivity)]
      have : 2 * Kp / ((α - β) * c1) * n * ((α - β) * c1) = 2 * Kp * n := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hg2 (by positivity : (0 : ℝ) ≤ (α - β) * c1)]
    have k2 : Kp / m ≤ (n : ℝ) ^ α / (m : ℝ) ^ β * ((α - β) * c1 / (2 * n)) :=
      le_of_growth hn' hm' (by positivity) hg1
    exact key_large hn' (by positivity) hC1 (by positivity) k1 k2 hΔ'

/-- **Canfield's Steps 16 and 20**, the inductive step: for `m^{1/4} < n ≤ 25 √m log m` and
`m` large, if `|b(m - n, n)| ≤ C n^α/(m - n)^β` and `|b(m, n - 1)| ≤ C (n - 1)^α/m^β`, then
`|b(m, n)| ≤ C n^α/m^β`, for `C` large. The conditions are Canfield's: `β ≤ (1 + α) δ2`
(here `δ2 = 1/4`) and `α > β` for Step 16, `(1 - α)/2 < 1 - β` for Step 20. The recursion of
Step 11 and the product expansion of Steps 14 and 18 bound `|b(m, n)|` by
`K/m + C (n^α/m^β)(1 - Δ + K/m)`, with `Δ` the crucial difference (`key_ineq`). -/
theorem inductive_step {α β : ℝ} (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβα : β < α)
    (h16 : β ≤ (1 + α) * (1 / 4)) (h20 : (1 - α) / 2 < 1 - β) :
    ∃ C₀ : ℝ, ∃ M : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 4 : ℝ) < n →
      (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m →
      |err V (m - n) n| ≤ C * (n : ℝ) ^ α / ((m - n : ℕ) : ℝ) ^ β →
      |err V m (n - 1)| ≤ C * ((n - 1 : ℕ) : ℝ) ^ α / (m : ℝ) ^ β →
      |err V m n| ≤ C * (n : ℝ) ^ α / (m : ℝ) ^ β := by
  obtain ⟨K, N, hT⟩ := hV.T_expansion
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  have hKp0 : 0 ≤ |K| := abs_nonneg K
  have ha0 : 0 < α - β := by linarith
  have he0 : 0 < (α - β) / (4 * α) := by positivity
  have hc1 : 0 < (α - β) / (4 * α) / (1 + (α - β) / (4 * α)) := by positivity
  obtain ⟨M1, hM1⟩ := step20_growth (α := α) (β := β)
    (D := 2 * |K| / ((α - β) * ((α - β) / (4 * α) / (1 + (α - β) / (4 * α))))) hα0.le hα1
    h20 (by positivity)
  obtain ⟨M2, hM2⟩ := step20_growth (α := 0) (β := 0)
    (D := 2 * |K| / ((α - β) * ((α - β) / (4 * α) / (1 + (α - β) / (4 * α))))) le_rfl
    zero_le_one (by norm_num) (by positivity)
  have hR0 : 0 ≤ (N : ℝ) + 4 * |K| / (α - β) + 2 := by positivity
  obtain ⟨M3, hM3⟩ := exists_nat_ge (((N : ℝ) + 4 * |K| / (α - β) + 2) ^ 4)
  refine ⟨max 1 (4 * |K| / (α - β)), max (max M1 M2) (max M3 (200 ^ 4)),
    fun C hC m n hm hn14 hn hb1 hb2 ↦ ?_⟩
  have hmM1 : M1 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmM2 : M2 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmM3 : M3 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm200 : 200 ^ 4 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hR := le_rpow_quarter hR0 (hM3.trans (by exact_mod_cast hmM3))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKa0 : 0 ≤ 4 * |K| / (α - β) := by positivity
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  have hnN : N ≤ n := by
    have : (N : ℝ) < n := by linarith
    exact_mod_cast this.le
  have h2k1 := two_mul_k1_le hm200
  have hnk1 : n ≤ k1 m := le_k1_iff.2 hn
  have hnm : n < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hrec := hV.one_add_err_eq hn2 hnm
  have hT1 : 0 < T1 V m n :=
    _root_.div_pos (hV.approx_pos (by omega) (by omega)) (hV.approx_pos hm1 (by omega))
  have hT2 : 0 < T2 V m n :=
    _root_.div_pos (hV.approx_pos hm1 (by omega)) (hV.approx_pos hm1 (by omega))
  have h00 := hT m n hnN hn 0 0 le_rfl zero_le_one le_rfl zero_le_one
  simp only [Real.rpow_zero, mul_one, zero_mul, sub_zero, add_zero, zero_div] at h00
  have hαβ := hT m n hnN hn α β hα0.le hα1 hβ0 (by linarith)
  have hKm : K / m ≤ |K| / m := div_le_div_of_nonneg_right (le_abs_self K) hm'.le
  have hcast1 : ((m - n : ℕ) : ℝ) = m - n := by push_cast [hnm.le]; ring
  have hcast2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [show 1 ≤ n by omega]; ring
  rw [hcast1, mul_div_assoc, rpow_div_sub_eq (by linarith) hnm', ← mul_assoc] at hb1
  rw [hcast2, mul_div_assoc, sub_one_rpow_div_eq hn', ← mul_assoc] at hb2
  have hkey := hV.key_ineq hα0 hβ0 hβα h16 hKp0 (le_of_max_le_left hC) (le_of_max_le_right hC)
    rfl rfl hm1 (by omega) hn14.le (by linarith) (by simpa using hM2 m n hmM2 hn)
    (hM1 m n hmM1 hn)
  have hfin := abs_le_of_recursion hT1.le hT2.le hrec hb1 hb2 (h00.trans hKm)
    (by linarith [(abs_le.1 hαβ).2]) (mul_nonneg (by linarith [le_of_max_le_left hC])
      (by positivity)) hkey
  rwa [mul_div_assoc]

end IsSolution


/-- `(x + 1)^α - x^α ≥ α/(x + 1)` for `x ≥ 0` and `0 ≤ α ≤ 1`, by Bernoulli's inequality
`(1 - 1/(x + 1))^α ≤ 1 - α/(x + 1)`. -/
lemma div_add_one_le_rpow_sub {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α / (x + 1) ≤ (x + 1) ^ α - x ^ α := by
  have hx1 : 0 < x + 1 := by linarith
  have hs : -1 ≤ -(1 / (x + 1)) := by
    rw [neg_le_neg_iff, div_le_one hx1]; linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα0 hα1
  have e : 1 + -(1 / (x + 1)) = x / (x + 1) := by field_simp; ring
  rw [e, Real.div_rpow hx hx1.le] at hb
  have hpos : 0 < (x + 1) ^ α := by positivity
  have h1 : 1 ≤ (x + 1) ^ α := Real.one_le_rpow (by linarith) hα0
  rw [div_le_iff₀ hpos] at hb
  have h2 : α / (x + 1) ≤ α * (x + 1) ^ α / (x + 1) := by
    gcongr; nlinarith
  have e2 : (1 + α * -(1 / (x + 1))) * (x + 1) ^ α = (x + 1) ^ α - α * (x + 1) ^ α / (x + 1) := by
    field_simp; ring
  linarith

/-- The last step of Canfield's Step 21: if `|b0| ≤ C k^α/m^β` and
`|b - b0| ≤ K (C + |b0|)/m²⁴` with `2K ≤ α m²¹`, `k + 1 ≤ m`, then `|b| ≤ C (k + 1)^α/m^β`. -/
lemma abs_le_tail {α β C K b0 b m k : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hC : 0 ≤ C) (hk : 0 ≤ k) (hkm : k + 1 ≤ m) (hK : 0 ≤ K)
    (hmK : 2 * K ≤ α * m ^ 21) (hb0 : |b0| ≤ C * k ^ α / m ^ β)
    (hb : |b - b0| ≤ K * (C + |b0|) / m ^ 24) : |b| ≤ C * (k + 1) ^ α / m ^ β := by
  have hm : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hmβ1 : 1 ≤ m ^ β := Real.one_le_rpow hm hβ0
  have hmβ : m ^ β ≤ m := by
    calc m ^ β ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hβ1
      _ = m := Real.rpow_one m
  have hkα : k ^ α ≤ m := by
    calc k ^ α ≤ (k + 1) ^ α := Real.rpow_le_rpow hk (by linarith) hα0
      _ ≤ (k + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα1
      _ = k + 1 := Real.rpow_one _
      _ ≤ m := hkm
  have hX : k ^ α / m ^ β ≤ m := (_root_.div_le_self (by positivity) hmβ1).trans hkα
  have hinc := div_add_one_le_rpow_sub hk hα0 hα1
  have hinc' : α / m ^ 2 ≤ ((k + 1) ^ α - k ^ α) / m ^ β := by
    calc α / m ^ 2 = α / m / m := by ring
      _ ≤ α / (k + 1) / m ^ β := by gcongr
      _ ≤ ((k + 1) ^ α - k ^ α) / m ^ β := by gcongr
  have h1 : |b| ≤ |b0| + K * (C + |b0|) / m ^ 24 := by
    have := abs_sub_abs_le_abs_sub b b0; linarith
  have h2 : K * (C + |b0|) / m ^ 24 ≤ C * (2 * K * m / m ^ 24) := by
    have : C + |b0| ≤ C * (2 * m) := by
      have h1 : |b0| ≤ C * m :=
        hb0.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hX hC)
      have h2 : C ≤ C * m := le_mul_of_one_le_right hC hm
      linarith
    calc K * (C + |b0|) / m ^ 24 ≤ K * (C * (2 * m)) / m ^ 24 := by gcongr
      _ = C * (2 * K * m / m ^ 24) := by ring
  have h3 : 2 * K * m / m ^ 24 ≤ α / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * K * m * m ^ 2 ≤ α * m ^ 21 * m * m ^ 2 := by gcongr
      _ = α * m ^ 24 := by ring
  have h4 : C * (2 * K * m / m ^ 24) ≤ C * (((k + 1) ^ α - k ^ α) / m ^ β) :=
    mul_le_mul_of_nonneg_left (h3.trans hinc') hC
  have e : C * (k + 1) ^ α / m ^ β = C * k ^ α / m ^ β + C * (((k + 1) ^ α - k ^ α) / m ^ β) := by
    ring
  rw [e]
  linarith

/-- `m^δ ≤ k1(m)` for `m ≥ 3` and `δ ≤ 1/2`: `k1 ≥ 25 √m log m - 1 ≥ √m`, as `log 3 > 1`. -/
lemma rpow_le_k1 {m : ℕ} {δ : ℝ} (hm : 3 ≤ m) (hδ : δ ≤ 1 / 2) : (m : ℝ) ^ δ ≤ k1 m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hlog : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hfl : 25 * √(m : ℝ) * Real.log m - 1 < k1 m := by
    have := Nat.lt_floor_add_one (25 * √(m : ℝ) * Real.log m)
    rw [k1]; linarith
  calc (m : ℝ) ^ δ ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ
    _ = √(m : ℝ) := (Real.sqrt_eq_rpow _).symm
    _ ≤ 25 * √(m : ℝ) * Real.log m - 1 := by nlinarith
    _ ≤ k1 m := hfl.le

/-- The induction on `n` inside one level `m` of Canfield's Step 22, for `m^{δ1} ≤ n ≤ k1(m)`:
the initial segment (`hseg`, Step 10) for `n ≤ m^{1/4}`, and the inductive step (`hind`,
Steps 16 and 20) above it, from the bound at level `m - n` (`ih`) and at `n - 1`. -/
lemma inner_bound {V : ℝ → ℝ} {α β δ1 C C10 : ℝ} {M0 N1 m : ℕ} (hα0 : 0 ≤ α) (hδ1 : 0 < δ1)
    (hC0 : 0 ≤ C) (hC10 : C10 ≤ C) (hM0 : M0 ≤ m) (hN1 : 2 * M0 ≤ N1) (hm200 : 200 ^ 4 ≤ m)
    (hq : (m : ℝ) ^ δ1 + 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ))
    (hseg : ∀ n : ℕ, (m : ℝ) ^ δ1 ≤ n → (n : ℝ) ^ 4 ≤ m →
      |err V m n| ≤ C10 * (n : ℝ) ^ α / (m : ℝ) ^ β)
    (hind : ∀ n : ℕ, (m : ℝ) ^ (1 / 4 : ℝ) < n → (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m →
      |err V (m - n) n| ≤ C * (n : ℝ) ^ α / ((m - n : ℕ) : ℝ) ^ β →
      |err V m (n - 1)| ≤ C * ((n - 1 : ℕ) : ℝ) ^ α / (m : ℝ) ^ β →
      |err V m n| ≤ C * (n : ℝ) ^ α / (m : ℝ) ^ β)
    (ih : ∀ ν < m, 1 ≤ ν → ∀ n : ℕ, (ν : ℝ) ^ δ1 ≤ n → (M0 ≤ ν ∨ n ≤ N1) →
      |err V ν n| ≤ C * min (n : ℝ) (k1 ν + 1) ^ α / (ν : ℝ) ^ β) :
    ∀ n : ℕ, n ≤ k1 m → (m : ℝ) ^ δ1 ≤ n → |err V m n| ≤ C * (n : ℝ) ^ α / (m : ℝ) ^ β := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h2k1 := two_mul_k1_le hm200
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro hnk hnδ
  have hmδ1 : 1 ≤ (m : ℝ) ^ δ1 := Real.one_le_rpow hm' hδ1.le
  by_cases hsmall : (n : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)
  · have h4 : (n : ℝ) ^ 4 ≤ m := by
      have e : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc (n : ℝ) ^ 4 ≤ ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hsmall 4
        _ = m := e
    refine (hseg n hnδ h4).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC10 (by positivity)
  · replace hsmall := not_le.1 hsmall
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := hmδ1.trans hnδ
      exact_mod_cast this
    have hnm : n < m := by omega
    refine hind n hsmall (le_k1_iff.1 hnk) ?_ ?_
    · have hmn1 : 1 ≤ m - n := by omega
      have hδmn : ((m - n : ℕ) : ℝ) ^ δ1 ≤ n := by
        have : ((m - n : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m n
        calc ((m - n : ℕ) : ℝ) ^ δ1 ≤ (m : ℝ) ^ δ1 := Real.rpow_le_rpow (by positivity) this hδ1.le
          _ ≤ n := hnδ
      have hor : M0 ≤ m - n ∨ n ≤ N1 := by
        rcases le_or_gt M0 (m - n) with h | h
        · exact Or.inl h
        · right; omega
      have h := ih (m - n) (by omega) hmn1 n hδmn hor
      refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_trans zero_le_one (le_min (by exact_mod_cast hn1)
          (by linarith [(Nat.cast_nonneg (k1 (m - n)) : (0 : ℝ) ≤ _)]))) (min_le_left _ _) hα0) hC0)
        (by positivity))
    · have hnδ' : (m : ℝ) ^ δ1 ≤ ((n - 1 : ℕ) : ℝ) := by
        have : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [hn1]; ring
        rw [this]; linarith
      exact ihn (n - 1) (by omega) (by omega) hnδ'

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's Step 22** (with Comments 21-22): for `α ≤ 1`, `0 ≤ β < α`,
`0 < δ1 < δ2 = 1/4` and Canfield's conditions `β ≤ (1 + α) δ1`, `(3 - α) δ2 ≤ 1 - β` (Step 10),
`(1 - α)/2 < 1 - β` (Step 20), there is `C` with
`|b(m, n)| ≤ C min(n, k1 + 1)^α/m^β` for all `n ≥ m^{δ1}` and `m` large. The proof is a strong
induction on `m`: the levels `m < M0` are finitely many (and only `n ≤ 2M0` is used there); at a
level `m ≥ M0`, `inner_bound` gives `n ≤ k1`, and the Lemma of Step 21
(`abs_err_sub_err_k1_le`) with `abs_le_tail` gives `n > k1`, using the bound at
`(m - k1, m - k1)`. -/
theorem main_bound {α β δ1 : ℝ} (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβα : β < α) (hδ1 : 0 < δ1)
    (hδ14 : δ1 < 1 / 4) (h10 : β ≤ (1 + α) * δ1) (h10' : (3 - α) / 4 ≤ 1 - β)
    (h20 : (1 - α) / 2 < 1 - β) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ δ1 ≤ n →
      |err V m n| ≤ C * min (n : ℝ) (k1 m + 1) ^ α / (m : ℝ) ^ β := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  have hβ1 : β ≤ 1 := by linarith
  have h16 : β ≤ (1 + α) * (1 / 4) := h10.trans (by gcongr)
  obtain ⟨C10, M10, hseg⟩ := hV.initial_segment (α := α) (β := β) (δ1 := δ1) hα0.le
    (by linarith) hδ1.le h10 h10'
  obtain ⟨C16, M16, hind⟩ := hV.inductive_step hα1 hβ0 hβα h16 h20
  obtain ⟨K21, M21, hlem⟩ := hV.abs_err_sub_err_k1_le (γ := α - β) (by linarith) (by linarith)
  -- `m^{1/4} ≥ m^{δ1} + 1` once `m^{1/4 - δ1} ≥ 2`
  obtain ⟨Mq, hMq⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / (1 / 4 - δ1)))
  -- `2 |K21| ≤ α m²¹`
  obtain ⟨MK, hMK⟩ := exists_nat_ge (2 * |K21| / α)
  set M0 := max (max (max M10 M16) (max M21 Mq)) (max MK (200 ^ 4)) with hM0def
  set N1 := 2 * M0
  set C0 := ∑ ν ∈ Finset.range M0, ∑ k ∈ Finset.range (N1 + 1), |err V ν k| * (ν : ℝ) ^ β
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  set C := max (max C10 C16) (max C0 1)
  have hCC10 : C10 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCC16 : C16 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCC0 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have claim : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, (m : ℝ) ^ δ1 ≤ n → (M0 ≤ m ∨ n ≤ N1) →
      |err V m n| ≤ C * min (n : ℝ) (k1 m + 1) ^ α / (m : ℝ) ^ β := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm1 n hn hor
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmδ1 : 1 ≤ (m : ℝ) ^ δ1 := Real.one_le_rpow hm' hδ1.le
    have hn1 : (1 : ℝ) ≤ n := hmδ1.trans hn
    have hmin : 1 ≤ min (n : ℝ) (k1 m + 1) :=
      le_min hn1 (by linarith [(Nat.cast_nonneg (k1 m) : (0 : ℝ) ≤ k1 m)])
    have hminα : 1 ≤ min (n : ℝ) (k1 m + 1) ^ α := Real.one_le_rpow hmin hα0.le
    rcases lt_or_ge m M0 with hmM | hmM
    · -- the finitely many levels below `M0`
      have hnN : n ≤ N1 := hor.resolve_left (by omega)
      have hterm : |err V m n| * (m : ℝ) ^ β ≤ C0 := by
        have h1 : |err V m n| * (m : ℝ) ^ β ≤
            ∑ k ∈ Finset.range (N1 + 1), |err V m k| * (m : ℝ) ^ β :=
          Finset.single_le_sum (f := fun k ↦ |err V m k| * (m : ℝ) ^ β)
            (fun _ _ ↦ by positivity) (Finset.mem_range.2 (by omega))
        refine h1.trans ?_
        exact Finset.single_le_sum
          (f := fun ν ↦ ∑ k ∈ Finset.range (N1 + 1), |err V ν k| * (ν : ℝ) ^ β)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_range.2 hmM)
      have hmβ : 0 < (m : ℝ) ^ β := by positivity
      rw [le_div_iff₀ hmβ]
      calc |err V m n| * (m : ℝ) ^ β ≤ C0 := hterm
        _ ≤ C * 1 := by linarith
        _ ≤ C * min (n : ℝ) (k1 m + 1) ^ α := by gcongr
    · -- a level `m ≥ M0`
      have hmM10 : M10 ≤ m := le_trans (by simp [hM0def]) hmM
      have hmM16 : M16 ≤ m := le_trans (by simp [hM0def]) hmM
      have hmM21 : M21 ≤ m := le_trans (by simp [hM0def]) hmM
      have hmMq : Mq ≤ m := le_trans (by simp [hM0def]) hmM
      have hmMK : MK ≤ m := le_trans (by simp [hM0def]) hmM
      have hm200 : 200 ^ 4 ≤ m := le_trans (by simp [hM0def]) hmM
      have h2k1 := two_mul_k1_le hm200
      have hk1 := one_le_k1 (m := m) (by omega)
      have hq : (m : ℝ) ^ δ1 + 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 4 - δ1) := by
          have := Real.rpow_le_rpow (by positivity) (hMq.trans (Nat.cast_le.2 hmMq))
            (by linarith : (0 : ℝ) ≤ 1 / 4 - δ1)
          have hd : (1 / 4 - δ1) ≠ 0 := (sub_pos.2 hδ14).ne'
          rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hd, Real.rpow_one] at this
        have e : (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ δ1 * (m : ℝ) ^ (1 / 4 - δ1) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        rw [e]; nlinarith
      have inner := inner_bound (V := V) hα0.le hδ1 (by linarith) hCC10 hmM le_rfl hm200 hq
        (fun n h1 h2 ↦ hseg m n hmM10 h1 h2) (fun n h1 h2 h3 h4 ↦ hind C hCC16 m n hmM16 h1 h2 h3 h4)
        (fun ν hν h1 n h2 h3 ↦ ih ν hν h1 n h2 h3)
      have hk1n : n ≤ k1 m ∨ k1 m < n := le_or_gt n (k1 m)
      rcases hk1n with hnk | hnk
      · rw [min_eq_left (by exact_mod_cast hnk.trans (Nat.le_succ _) : (n : ℝ) ≤ k1 m + 1)]
        exact inner n hnk hn
      · -- the tail `n > k1`: Canfield's Step 21
        set ν := m - k1 m with hν
        have hν1 : 1 ≤ ν := by omega
        have hνm : ν < m := by omega
        have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
        have hνδ : (ν : ℝ) ^ δ1 ≤ ν := by
          calc (ν : ℝ) ^ δ1 ≤ (ν : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hν' (by linarith)
            _ = ν := Real.rpow_one _
        have hνor : M0 ≤ ν ∨ ν ≤ N1 := by
          rcases le_or_gt M0 ν with h | h
          · exact Or.inl h
          · right; omega
        have hbν := ih ν hνm hν1 ν hνδ hνor
        have hbν' : |err V ν ν| ≤ C * (ν : ℝ) ^ (α - β) := by
          refine hbν.trans ?_
          rw [Real.rpow_sub (by linarith), ← mul_div_assoc]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_trans zero_le_one (le_min hν'
              (by linarith [(Nat.cast_nonneg (k1 ν) : (0 : ℝ) ≤ _)]))) (min_le_left _ _) hα0.le)
            (by linarith)) (by positivity)
        have hk1m := inner (k1 m) le_rfl (rpow_le_k1 (by omega) (by linarith))
        have hL := hlem C hC1 m hmM21 hbν' n hnk.le
        have hK21 : 0 ≤ |K21| := abs_nonneg _
        have hL' : |err V m n - err V m (k1 m)| ≤ |K21| * (C + |err V m (k1 m)|) / (m : ℝ) ^ 24 :=
          hL.trans (by gcongr; exact le_abs_self _)
        have hmK : 2 * |K21| ≤ α * (m : ℝ) ^ 21 := by
          have h1 : 2 * |K21| / α ≤ m := hMK.trans (by exact_mod_cast hmMK)
          rw [div_le_iff₀ hα0] at h1
          have : (m : ℝ) ≤ (m : ℝ) ^ 21 := by
            calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (m : ℝ) ^ 21 := pow_le_pow_right₀ hm' (by norm_num)
          nlinarith
        have hkm : (k1 m : ℝ) + 1 ≤ m := by
          have : k1 m + 1 ≤ m := by omega
          exact_mod_cast this
        rw [min_eq_right (by exact_mod_cast hnk : (k1 m : ℝ) + 1 ≤ n)]
        exact abs_le_tail hα0.le hα1 hβ0 hβ1 (by linarith) (Nat.cast_nonneg _) hkm hK21 hmK hk1m hL'
  have hM01 : 1 ≤ M0 := le_trans (by norm_num) (le_max_of_le_right (le_max_right MK (200 ^ 4)))
  exact ⟨C, M0, fun m n hm hn ↦ claim m (by omega) n hn (Or.inl hm)⟩

end IsSolution

end Nat.Szekeres
