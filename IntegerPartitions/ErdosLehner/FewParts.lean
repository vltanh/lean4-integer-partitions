module

public import IntegerPartitions.ErdosLehner.MergeParts
public import IntegerPartitions.ErdosLehner.SplitParts
public import IntegerPartitions.Recurrence.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Erdős-Lehner: partitions into few parts

`q(m, n) ~ C(m-1, n-1)/n!` uniformly for `n = o(m^(1/3))` (Erdős and Lehner, 1941, Theorem 4.1):
for every `ε > 0` the ratio stays within `ε` of `1` once `m` is large and `n³/m` is small. The
binomial coefficient `C(m-1, n-1)` counts the compositions of `m` into `n` positive parts, and
`n!` the orders of `n` distinct parts.

The proof is that of Erdős and Lehner. By Lemma 4.2 (`Nat.FewParts.mul_partitionNumberAtMost_le`),
the partitions into fewer than `n` parts are few (Corollary 4.3: they number `q(m, n - 1)`, at
most `∑_{t ≥ 1} p_{n-t}(m)`, whose terms the `t`-fold application of Lemma 4.2 bounds by
`(4n²/m)^t q(m, n)`); by Lemma 4.4 (`Nat.FewParts.card_repeatedParts_le`), so are the partitions
into `n` parts not all distinct; a partition into `n` distinct parts gives `n!` compositions, and
by Lemma 4.5 (`Nat.FewParts.card_compositions`) there are `C(m-1, n-1)` compositions, of which few
have a repeated part (the count of Canfield 1997, Comment 5,
`Nat.FewParts.card_not_injective_compositions_le`).
With `x = n³/m`, this gives `(1 - x) C(m-1, n-1)/n! ≤ q(m, n) ≤ C(m-1, n-1)/n! / (1 - 40x)` for
`72 n³ ≤ m`.

## Main statements

* `Nat.erdosLehner_fewParts`: the uniform form.
* `Nat.isEquivalent_partitionNumberAtMost_choose`: `q(m, n(m)) ~ C(m-1, n(m)-1)/n(m)!` along any
  `n(m) ≥ 1` with `n(m) = o(m^(1/3))`.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Theorem 4.1.
* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comment 5.
-/

@[expose] public section

open Filter Asymptotics Finset

namespace Nat

namespace FewParts

/-- A partition into at most `k` parts has at most `k - 1` parts, or exactly `k` distinct parts,
or exactly `k` parts not all distinct. -/
private theorem partitionNumberAtMost_eq_add {m k : ℕ} (hk : 1 ≤ k) :
    partitionNumberAtMost m k =
      partitionNumberAtMost m (k - 1) + #(distinctParts m k) + #(repeatedParts m k) := by
  classical
  rw [partitionNumberAtMost, partitionNumberAtMost,
    ← card_filter_add_card_filter_not (s := Partition.atMostParts m k)
      (fun p ↦ p.parts.card ≤ k - 1)]
  have h1 : {p ∈ Partition.atMostParts m k | p.parts.card ≤ k - 1} =
      Partition.atMostParts m (k - 1) := by
    ext p
    simp only [mem_filter, Partition.mem_atMostParts]
    omega
  have h2 : {p ∈ Partition.atMostParts m k | ¬ p.parts.card ≤ k - 1} =
      ({p : m.Partition | p.parts.card = k} : Finset m.Partition) := by
    ext p
    simp only [mem_filter, Partition.mem_atMostParts, mem_univ, true_and]
    omega
  set S := ({p : m.Partition | p.parts.card = k} : Finset m.Partition)
  have hD : {p ∈ S | p.parts.Nodup} = distinctParts m k := by
    ext p
    simp [S, distinctParts]
  have hN : {p ∈ S | ¬ p.parts.Nodup} = repeatedParts m k := by
    ext p
    simp [S, repeatedParts]
  have := card_filter_add_card_filter_not (s := S) (fun p ↦ p.parts.Nodup)
  rw [hD, hN] at this
  rw [h1, h2, ← this, add_assoc]

/-- The compositions of `m` into `k` parts: `k!` for each partition into `k` distinct parts, and
those with a repeated part. -/
private theorem choose_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m - 1).choose (k - 1) = k ! * #(distinctParts m k) +
      #{c ∈ compositions (Fin k) m | ¬ Function.Injective c} := by
  rw [← card_injective_compositions, ← card_compositions_fin hm hk,
    card_filter_add_card_filter_not]

/-- The compositions with a repeated part are at most a fraction `k³/m` of all of them:
`C(k, 2) C(m-2, k-2) = C(k, 2) (k-1)/(m-1) C(m-1, k-1) ≤ (k³/m) C(m-1, k-1)`. -/
private theorem card_not_injective_mul_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    #{c ∈ compositions (Fin k) m | ¬ Function.Injective c} * m ≤
      k ^ 3 * (m - 1).choose (k - 1) := by
  classical
  rcases hk.eq_or_lt with rfl | hk2
  · have : {c ∈ compositions (Fin 1) m | ¬ Function.Injective c} = ∅ := by
      rw [filter_eq_empty_iff]
      intro c _ h
      exact h fun i j _ ↦ Subsingleton.elim i j
    simp [this]
  · have hR := card_not_injective_compositions_le (m := m) hk2
    have hc : (m - 1) * (m - 2).choose (k - 2) = (m - 1).choose (k - 1) * (k - 1) := by
      have := Nat.add_one_mul_choose_eq (m - 2) (k - 2)
      rwa [show m - 2 + 1 = m - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hk3 : k * (k - 1) * (k - 1) ≤ k ^ 3 :=
      calc k * (k - 1) * (k - 1) ≤ k * k * k :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
        _ = k ^ 3 := by ring
    set R := #{c ∈ compositions (Fin k) m | ¬ Function.Injective c}
    calc R * m ≤ R * (2 * (m - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * R * (m - 1) := by ring
      _ ≤ 2 * (k.choose 2 * (m - 2).choose (k - 2)) * (m - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
      _ = 2 * k.choose 2 * ((m - 1) * (m - 2).choose (k - 2)) := by ring
      _ = k * (k - 1) * (k - 1) * (m - 1).choose (k - 1) := by rw [h2, hc]; ring
      _ ≤ k ^ 3 * (m - 1).choose (k - 1) := Nat.mul_le_mul_right _ hk3

/-- **Erdős-Lehner, Lemma 4.2 applied `t` times**: `m^t q(m, k - t) ≤ (4k²)^t q(m, k)` for
`t ≤ k`, `1 ≤ m` and `4k³ ≤ m`. -/
private theorem pow_mul_partitionNumberAtMost_sub_le {m k : ℕ} (hm : 1 ≤ m)
    (hkm : 4 * k ^ 3 ≤ m) : ∀ t ≤ k,
      m ^ t * partitionNumberAtMost m (k - t) ≤ (4 * k ^ 2) ^ t * partitionNumberAtMost m k := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    rw [show k - t = k - (t + 1) + 1 by omega] at ih
    set j := k - (t + 1)
    have step : m * partitionNumberAtMost m j ≤ 4 * k ^ 2 * partitionNumberAtMost m (j + 1) := by
      rcases Nat.eq_zero_or_pos j with h0 | hj1
      · rw [h0, partitionNumberAtMost_zero_right hm]
        simp
      · have hj3 : 4 * j ^ 3 ≤ m :=
          le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : j ≤ k) 3)) hkm
        refine (mul_partitionNumberAtMost_le hj1 hj3).trans (Nat.mul_le_mul_right _ ?_)
        have : (j + 1) * j ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
        calc 4 * (j + 1) * j = 4 * ((j + 1) * j) := by ring
          _ ≤ 4 * (k * k) := Nat.mul_le_mul_left _ this
          _ = 4 * k ^ 2 := by ring
    calc m ^ (t + 1) * partitionNumberAtMost m j = m ^ t * (m * partitionNumberAtMost m j) := by
          ring
      _ ≤ m ^ t * (4 * k ^ 2 * partitionNumberAtMost m (j + 1)) := Nat.mul_le_mul_left _ step
      _ = 4 * k ^ 2 * (m ^ t * partitionNumberAtMost m (j + 1)) := by ring
      _ ≤ 4 * k ^ 2 * ((4 * k ^ 2) ^ t * partitionNumberAtMost m k) := Nat.mul_le_mul_left _ ih
      _ = (4 * k ^ 2) ^ (t + 1) * partitionNumberAtMost m k := by ring

/-- **Erdős-Lehner, Corollary 4.3**: the partitions into fewer than `k` parts are few when `k³/m` is
small. They number `q(m, k - 1)`, the term `t = 1` of the source's sum `∑_{t=1}^{k-1} p_{k-t}(m)`;
the `t`-fold application of Lemma 4.2 (`pow_mul_partitionNumberAtMost_sub_le`) bounds its terms by
`(4k²/m)^t q(m, k)`, and the geometric series gives `q(m, k - 1) ≤ 8 (k²/m) q(m, k)` for
`8k³ ≤ m`. -/
private theorem partitionNumberAtMost_sub_one_le_real {m k : ℕ} (hk : 1 ≤ k)
    (hkm : 8 * k ^ 3 ≤ m) :
    (partitionNumberAtMost m (k - 1) : ℝ) ≤ 8 * ((k : ℝ) ^ 2 / m) * partitionNumberAtMost m k := by
  have hm1 : 1 ≤ m := le_trans (by have := Nat.one_le_pow 3 k hk; omega) hkm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set Q := (partitionNumberAtMost m k : ℝ)
  set y := 4 * ((k : ℝ) ^ 2 / m) with hy_def
  have hy0 : 0 ≤ y := by positivity
  have hy : y ≤ 1 / 2 := by
    have h8 : (8 * k ^ 3 : ℝ) ≤ m := by exact_mod_cast hkm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    rw [hy_def, mul_div_assoc', div_le_iff₀ hmpos]
    linarith
  have hsum : (partitionNumberAtMost m (k - 1) : ℝ) ≤
      ∑ t ∈ Icc 1 (k - 1), (partitionNumberAtMost m (k - t) : ℝ) := by
    rcases hk.eq_or_lt with rfl | hk2
    · simp [partitionNumberAtMost_zero_right hm1]
    · exact single_le_sum (f := fun t ↦ (partitionNumberAtMost m (k - t) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (mem_Icc.2 ⟨le_rfl, by omega⟩)
  have hterm : ∀ t ∈ Icc 1 (k - 1), (partitionNumberAtMost m (k - t) : ℝ) ≤ y ^ t * Q := by
    intro t ht
    rw [mem_Icc] at ht
    have h := pow_mul_partitionNumberAtMost_sub_le (m := m) (k := k) hm1 (by omega) t (by omega)
    have h' : (m : ℝ) ^ t * (partitionNumberAtMost m (k - t) : ℝ) ≤
        (4 * (k : ℝ) ^ 2) ^ t * Q := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this
      exact this
    have hmt : (0 : ℝ) < (m : ℝ) ^ t := by positivity
    have e : y ^ t * Q = (4 * (k : ℝ) ^ 2) ^ t * Q / (m : ℝ) ^ t := by
      rw [hy_def, mul_div_assoc', div_pow]; ring
    rw [e, le_div_iff₀ hmt, mul_comm]
    exact h'
  have hgeom : ∑ t ∈ Icc 1 (k - 1), y ^ t ≤ 2 * y := by
    have : Icc 1 (k - 1) = Ico 1 k := by
      ext t
      simp only [mem_Icc, mem_Ico]
      omega
    rw [this]
    refine (geom_sum_Ico_le_of_lt_one hy0 (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith
  calc (partitionNumberAtMost m (k - 1) : ℝ)
      ≤ ∑ t ∈ Icc 1 (k - 1), (partitionNumberAtMost m (k - t) : ℝ) := hsum
    _ ≤ ∑ t ∈ Icc 1 (k - 1), y ^ t * Q := sum_le_sum hterm
    _ = (∑ t ∈ Icc 1 (k - 1), y ^ t) * Q := by rw [sum_mul]
    _ ≤ 2 * y * Q := mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg _)
    _ = 8 * ((k : ℝ) ^ 2 / m) * Q := by rw [hy_def]; ring

/-- **Lemma 4.4 with Lemma 4.2**: the partitions into exactly `k` parts not all distinct number at
most `∑_{t ≥ 1} (16k³/m)^t q(m, k) ≤ 32 (k³/m) q(m, k)` when `72 k³ ≤ m`. -/
private theorem card_repeatedParts_le_real {m k : ℕ} (hk : 1 ≤ k) (hkm : 72 * k ^ 3 ≤ m) :
    (#(repeatedParts m k) : ℝ) ≤ 32 * ((k : ℝ) ^ 3 / m) * partitionNumberAtMost m k := by
  have hm1 : 1 ≤ m := le_trans (by have := Nat.one_le_pow 3 k hk; omega) hkm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set Q := (partitionNumberAtMost m k : ℝ)
  set y := 16 * ((k : ℝ) ^ 3 / m) with hy_def
  have hy0 : 0 ≤ y := by positivity
  have hy : y ≤ 1 / 2 := by
    rw [hy_def, mul_div_assoc', div_le_iff₀ hmpos]
    have : (72 * k ^ 3 : ℝ) ≤ m := by exact_mod_cast hkm
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 3]
  have hterm : ∀ t ∈ Icc 1 (k - 1),
      ((4 ^ t * k ^ t * partitionNumberAtMost m (k - t) : ℕ) : ℝ) ≤ y ^ t * Q := by
    intro t ht
    rw [mem_Icc] at ht
    have h := pow_mul_partitionNumberAtMost_sub_le (m := m) (k := k) hm1 (by omega) t (by omega)
    have h' : ((m : ℝ) ^ t * (partitionNumberAtMost m (k - t) : ℝ)) ≤
        (4 * (k : ℝ) ^ 2) ^ t * Q := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this
      exact this
    have hmt : (0 : ℝ) < (m : ℝ) ^ t := by positivity
    have hq : (partitionNumberAtMost m (k - t) : ℝ) ≤ (4 * (k : ℝ) ^ 2) ^ t * Q / (m : ℝ) ^ t := by
      rw [le_div_iff₀ hmt, mul_comm]; exact h'
    push_cast
    calc (4 : ℝ) ^ t * (k : ℝ) ^ t * (partitionNumberAtMost m (k - t) : ℝ)
        ≤ (4 : ℝ) ^ t * (k : ℝ) ^ t * ((4 * (k : ℝ) ^ 2) ^ t * Q / (m : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = y ^ t * Q := by
          have e1 : (4 : ℝ) ^ t * (k : ℝ) ^ t * (4 * (k : ℝ) ^ 2) ^ t = (16 * (k : ℝ) ^ 3) ^ t := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            ring
          rw [hy_def, show (16 : ℝ) * ((k : ℝ) ^ 3 / m) = 16 * (k : ℝ) ^ 3 / m by ring, div_pow,
            ← e1]
          ring
  have hgeom : ∑ t ∈ Icc 1 (k - 1), y ^ t ≤ 2 * y := by
    have : Icc 1 (k - 1) = Ico 1 k := by
      ext t
      simp only [mem_Icc, mem_Ico]
      omega
    rw [this]
    refine (geom_sum_Ico_le_of_lt_one hy0 (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  calc (#(repeatedParts m k) : ℝ)
      ≤ ((∑ t ∈ Icc 1 (k - 1), 4 ^ t * k ^ t * partitionNumberAtMost m (k - t) : ℕ) : ℝ) := by
        exact_mod_cast card_repeatedParts_le m k
    _ ≤ ∑ t ∈ Icc 1 (k - 1), y ^ t * Q := by
        rw [Nat.cast_sum]
        exact sum_le_sum hterm
    _ = (∑ t ∈ Icc 1 (k - 1), y ^ t) * Q := by rw [sum_mul]
    _ ≤ 2 * y * Q := mul_le_mul_of_nonneg_right hgeom hQ0
    _ = 32 * ((k : ℝ) ^ 3 / m) * Q := by rw [hy_def]; ring

/-- **The two bounds of the proof of Theorem 4.1**: for `1 ≤ k` and `72 k³ ≤ m`, with
`x = k³/m`, `(1 - x) C(m-1, k-1)/k! ≤ q(m, k)` and `(1 - 40x) q(m, k) ≤ C(m-1, k-1)/k!`. -/
private theorem bounds {m k : ℕ} (hk : 1 ≤ k) (hkm : 72 * k ^ 3 ≤ m) :
    ((m - 1).choose (k - 1) / (k ! : ℝ)) * (1 - (k : ℝ) ^ 3 / m) ≤ partitionNumberAtMost m k ∧
      (partitionNumberAtMost m k : ℝ) * (1 - 40 * ((k : ℝ) ^ 3 / m)) ≤
        (m - 1).choose (k - 1) / (k ! : ℝ) := by
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  set Q := (partitionNumberAtMost m k : ℝ) with hQ_def
  set C := ((m - 1).choose (k - 1) : ℝ) with hC_def
  set D := (#(distinctParts m k) : ℝ) with hD_def
  set R := (#{c ∈ compositions (Fin k) m | ¬ Function.Injective c} : ℝ) with hR_def
  set N := (#(repeatedParts m k) : ℝ) with hN_def
  set Q' := (partitionNumberAtMost m (k - 1) : ℝ) with hQ'_def
  set x := (k : ℝ) ^ 3 / m with hx_def
  have hQ : Q = Q' + D + N := by
    rw [hQ_def, hQ'_def, hD_def, hN_def]
    exact_mod_cast partitionNumberAtMost_eq_add hk
  have hC : C = k ! * D + R := by
    rw [hC_def, hD_def, hR_def]
    exact_mod_cast choose_eq (by omega) hk
  have hR : R * m ≤ (k : ℝ) ^ 3 * C := by
    rw [hR_def, hC_def]
    exact_mod_cast card_not_injective_mul_le hm2 hk
  have hcor : Q' ≤ 8 * ((k : ℝ) ^ 2 / m) * Q :=
    partitionNumberAtMost_sub_one_le_real hk (by omega)
  have hN : N ≤ 32 * x * Q := card_repeatedParts_le_real hk hkm
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hQ'0 : 0 ≤ Q' := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by positivity
  have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg (k : ℝ)]
  constructor
  · -- `k! D = C - R ≥ (1 - x) C`
    have hRx : R ≤ x * C := by
      rw [hx_def, div_mul_eq_mul_div, le_div_iff₀ hmpos]
      exact hR
    have hDQ : D ≤ Q := by rw [hQ]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac]
    calc C * (1 - x) = C - x * C := by ring
      _ ≤ C - R := by linarith
      _ = k ! * D := by rw [hC]; ring
      _ ≤ Q * k ! := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hDQ hfac.le
  · -- `Q = Q' + D + N ≤ 8 (k²/m) Q + C/k! + 32 x Q`
    have hQ'x : Q' ≤ 8 * x * Q := by
      refine hcor.trans (mul_le_mul_of_nonneg_right ?_ hQ0)
      rw [hx_def]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk2 hmpos.le) (by norm_num)
    have hDC : D ≤ C / k ! := by
      rw [le_div_iff₀ hfac, hC]
      nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ R)]
    nlinarith

end FewParts

open FewParts

/-- **Erdős-Lehner, Theorem 4.1**: `q(m, n) ~ C(m-1, n-1)/n!` uniformly for `n = o(m^(1/3))`. For
every `ε > 0` there are `δ > 0` and `M` such that `q(m, n) / (C(m-1, n-1)/n!)` is within `ε` of
`1` for all `m ≥ M` and `1 ≤ n` with `n³ ≤ δ m`: the uniformity "for `k = o(n^(1/3))`" of the
main text (p. 341). Footnote 6 states it with the same `ε` bounding both `k³/n` and the ratio's
distance to `1`; read literally, that is false for large `ε` (the ratio tends to `e^(c/4)` when
`k³/n → c`, by Szekeres's expansion of `q(m, n)` (1953), which the library does not prove), so the
bound on `n³/m` has its own `δ`. -/
theorem erdosLehner_fewParts {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 3 ≤ δ * m →
      |(partitionNumberAtMost m n : ℝ) / ((m - 1).choose (n - 1) / (n ! : ℝ)) - 1| ≤ ε := by
  refine ⟨min (1 / 80) (ε / 80), by positivity, 0, fun m n _ hn hnm ↦ ?_⟩
  have hδ1 : min (1 / 80) (ε / 80) ≤ 1 / 80 := min_le_left _ _
  have hδ2 : min (1 / 80) (ε / 80) ≤ ε / 80 := min_le_right _ _
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 n hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h72r : 72 * (n : ℝ) ^ 3 ≤ m := by nlinarith
  have hmpos : (0 : ℝ) < m := by linarith
  have h72 : 72 * n ^ 3 ≤ m := by exact_mod_cast h72r
  have hnm' : n - 1 ≤ m - 1 := by
    have : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    omega
  obtain ⟨hlow, hup⟩ := bounds hn h72
  set A := ((m - 1).choose (n - 1) : ℝ) / (n ! : ℝ) with hA_def
  set Q := (partitionNumberAtMost m n : ℝ)
  set x := (n : ℝ) ^ 3 / m with hx_def
  have hA : 0 < A := by
    rw [hA_def]
    exact _root_.div_pos (Nat.cast_pos.2 (Nat.choose_pos hnm')) (by positivity)
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ min (1 / 80) (ε / 80) := by rw [hx_def, div_le_iff₀ hmpos]; exact hnm
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  rw [abs_sub_le_iff]
  constructor
  · -- `Q ≤ (1 + ε) A`, from `(1 - 40x) Q ≤ A`
    rw [sub_le_iff_le_add, div_le_iff₀ hA]
    have hQ2 : Q ≤ 2 * A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hQ2 (by linarith : (0 : ℝ) ≤ 40 * x)]
  · -- `(1 - ε) A ≤ Q`, from `(1 - x) A ≤ Q`
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hA]
    nlinarith

/-- `q(m, n(m)) ~ C(m-1, n(m)-1)/n(m)!` along any `n(m) ≥ 1` with `n(m) = o(m^(1/3))`. -/
theorem isEquivalent_partitionNumberAtMost_choose {k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m)
    (hk : (fun m ↦ (k m : ℝ)) =o[atTop] fun m ↦ (m : ℝ) ^ (1 / 3 : ℝ)) :
    (fun m ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m ↦ ((m - 1).choose (k m - 1) : ℝ) / (k m)! := by
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, M, h⟩ := erdosLehner_fewParts (half_pos hε)
  have hc : 0 < δ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
  filter_upwards [hk.def hc, eventually_ge_atTop M] with m hm hMm
  have hcube : (k m : ℝ) ^ 3 ≤ δ * m := by
    have h0 : (0 : ℝ) ≤ k m := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg hm0 _)] at hm
    calc (k m : ℝ) ^ 3 ≤ (δ ^ (1 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ h0 hm 3
      _ = δ * m := by
          have e : ∀ a : ℝ, 0 ≤ a → (a ^ (1 / 3 : ℝ)) ^ 3 = a := fun a ha ↦ by
            rw [one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_inv_natCast_pow ha (by norm_num)]
          rw [mul_pow, e δ hδ.le, e m hm0]
  rw [Real.dist_eq, Pi.div_apply]
  exact (h m (k m) hMm (hk1 m) hcube).trans_lt (half_lt_self hε)

end Nat
