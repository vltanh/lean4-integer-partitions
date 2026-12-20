module

public import IntegerPartitions.Szekeres.Taylor
import IntegerPartitions.Recurrence.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Very many parts (Canfield's Step 21 and its Lemma)

For `n ≥ k1 = ⌊25 √m log m⌋`, the relative error `b(m, n)` hardly differs from `b(m, k1)`:
Canfield's Lemma in Comments 21-22 compares
(i) `g(u) - g(u1) = O(m⁻²⁵)`, (ii) `a(u) - a(u1) = O(m⁻²⁴)` (from `g' = O(e^{-v})`,
`a' = O(u² e^{-v})` and `v/u → π/√6 > 1`), and (iii) `q(m, n) - q(m, k1) ≤ q(m, m) - q(m, k1) =
∑_{k1 < k ≤ m} q(m - k, k) ≤ (m - k1) p(m - k1)`, with `p(ν) ≤ c2 C ν^{α-β-1} e^{c3 √ν}` from the
bound on `b(ν, ν)`.

Canfield states (iii) as `q(m, n)/q(m, k1) = 1 + O(C m⁻²⁴)`, dividing by
`q(m, k1) = m⁻¹ exp(√m g(u1) + O(1))`; this needs `1 + b(m, k1)` bounded below, which the
induction provides only for `m` beyond a bound depending on `C`. Departure from the source: (iii)
is used in the additive form `|q(m, n) - q(m, k1)|/Φ(m, n) = O(C m⁻²⁹)`, which needs no lower
bound for `q(m, k1)`, and the Lemma reads `|b(m, n) - b(m, k1)| ≤ K (C + |b(m, k1)|) m⁻²⁴`.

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

/-- `p(m) ≤ p(m + 1)`: adding a part `1` is injective. -/
lemma partitionNumber_le_succ (m : ℕ) : partitionNumber m ≤ partitionNumber (m + 1) := by
  refine Fintype.card_le_of_injective (fun p ↦ ⟨1 ::ₘ p.parts, fun {i} hi ↦ ?_, ?_⟩) ?_
  · rw [Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · exact one_pos
    · exact p.parts_pos hi
  · rw [Multiset.sum_cons, p.parts_sum, add_comm]
  · intro p q h
    ext1
    exact (Multiset.cons_inj_right 1).1 (congrArg Partition.parts h)

lemma partitionNumber_mono : Monotone partitionNumber :=
  monotone_nat_of_le_succ partitionNumber_le_succ

/-- The telescoped recursion of Comments 21-22: for `K ≤ j ≤ m`,
`q(m, j) ≤ q(m, K) + (j - K) p(m - K)`, as `q(m, k) - q(m, k - 1) = q(m - k, k) ≤ p(m - k)`. -/
lemma partitionNumberAtMost_le_add {m K j : ℕ} (hKj : K ≤ j) (hjm : j ≤ m) :
    partitionNumberAtMost m j ≤
      partitionNumberAtMost m K + (j - K) * partitionNumber (m - K) := by
  induction j, hKj using Nat.le_induction with
  | base => simp
  | succ j hKj ih =>
    have h := partitionNumberAtMost_eq_add (m := m) (n := j + 1) (by omega) hjm
    have h1 : partitionNumberAtMost (m - (j + 1)) (j + 1) ≤ partitionNumber (m - K) :=
      (partitionNumberAtMost_le_partitionNumber _ _).trans (partitionNumber_mono (by omega))
    have h2 := ih (by omega)
    rw [h, show j + 1 - 1 = j by omega]
    have : (j + 1 - K) * partitionNumber (m - K) =
        (j - K) * partitionNumber (m - K) + partitionNumber (m - K) := by
      rw [show j + 1 - K = (j - K) + 1 by omega, add_mul, one_mul]
    omega

/-- `0 ≤ q(m, n) - q(m, K) ≤ m p(m - K)` for `1 ≤ K ≤ n` and `K ≤ m` (Canfield's (iii), first
part: `P(n, n) - P(n, k1) = ∑_{n ≥ k > k1} P(n - k, k) < (n - k1) p(n - k1)`). -/
lemma partitionNumberAtMost_sub_le {m K n : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) (hKm : K ≤ m) :
    0 ≤ (partitionNumberAtMost m n : ℝ) - partitionNumberAtMost m K ∧
      (partitionNumberAtMost m n : ℝ) - partitionNumberAtMost m K ≤
        m * partitionNumber (m - K) := by
  constructor
  · have := partitionNumberAtMost_mono_right m hKn
    have : (partitionNumberAtMost m K : ℝ) ≤ partitionNumberAtMost m n := by exact_mod_cast this
    linarith
  · have hle : partitionNumberAtMost m n ≤ partitionNumberAtMost m (min n m) := by
      rcases le_total n m with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, partitionNumberAtMost_of_le h, partitionNumberAtMost_self]
    have h2 := partitionNumberAtMost_le_add (m := m) (K := K) (j := min n m)
      (le_min hKn hKm) (min_le_right _ _)
    have h3 : (min n m - K) * partitionNumber (m - K) ≤ m * partitionNumber (m - K) :=
      Nat.mul_le_mul_right _ (by omega)
    have : partitionNumberAtMost m n ≤ partitionNumberAtMost m K + m * partitionNumber (m - K) := by
      omega
    have : (partitionNumberAtMost m n : ℝ) ≤
        partitionNumberAtMost m K + m * partitionNumber (m - K) := by
      exact_mod_cast this
    linarith

/-- A derivative bounded by `c e^{-λt}` on `[a, ∞)` gives `|f(y) - f(x)| ≤ (c/λ) e^{-λx}` for
`a ≤ x ≤ y`: `f ± (c/λ) e^{-λt}` are monotone. -/
lemma abs_sub_le_of_deriv_le_exp {f f' : ℝ → ℝ} {a c l : ℝ} (hl : 0 < l)
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hb : ∀ t, a ≤ t → |f' t| ≤ c * Real.exp (-(l * t))) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    |f y - f x| ≤ c / l * Real.exp (-(l * x)) := by
  have hc : 0 ≤ c := by
    have := (abs_nonneg _).trans (hb a le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have he : ∀ t, HasDerivAt (fun t ↦ c / l * Real.exp (-(l * t)))
      (-(c * Real.exp (-(l * t)))) t := fun t ↦ by
    have := ((((hasDerivAt_id' t).const_mul l).neg).exp).const_mul (c / l)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
  have hanti : AntitoneOn (fun t ↦ f t + c / l * Real.exp (-(l * t))) (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun t ht ↦ ((hf t ht).add (he t)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ ((hf t (le_of_lt ht)).add (he t)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun t ↦ f t + c / l * Real.exp (-(l * t)))
          (f' t + -(c * Real.exp (-(l * t)))) t := (hf t (le_of_lt ht)).add (he t)
      rw [hd.deriv]
      have := (abs_le.1 (hb t (le_of_lt ht))).2
      linarith
  have hmono : MonotoneOn (fun t ↦ f t - c / l * Real.exp (-(l * t))) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun t ht ↦ ((hf t ht).sub (he t)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ ((hf t (le_of_lt ht)).sub (he t)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun t ↦ f t - c / l * Real.exp (-(l * t)))
          (f' t - -(c * Real.exp (-(l * t)))) t := (hf t (le_of_lt ht)).sub (he t)
      rw [hd.deriv]
      have := (abs_le.1 (hb t (le_of_lt ht))).1
      linarith
  have h1 := hanti (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hxy)) hxy
  have h2 := hmono (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hxy)) hxy
  simp only at h1 h2
  have hy0 : 0 ≤ c / l * Real.exp (-(l * y)) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The exponent in Canfield's (iii): with `c3 > 5/2`, `u1 ≥ 25 log m - 1 ≥ 0`,
`√ν ≤ √m - u1/2` and `c3 - g(u1) ≤ 2e/m²⁵`, `c3 √ν - √m g(u1) ≤ 8 - 31 log m`. -/
lemma exponent_le {c g u1 ν m : ℝ} (hc : 5 / 2 < c) (hm : 1 ≤ m) (hu1 : 25 * Real.log m - 1 ≤ u1)
    (hu10 : 0 ≤ u1) (hν : √ν ≤ √m - u1 / 2) (hg : c - g ≤ 2 * Real.exp 1 / m ^ 25) :
    c * √ν - √m * g ≤ 8 - 31 * Real.log m := by
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm
  have hsm : √m ≤ m ^ 25 := by
    calc √m = √m * 1 := (mul_one _).symm
      _ ≤ √m * √m := by gcongr; exact Real.one_le_sqrt.2 hm
      _ = m := Real.mul_self_sqrt (by linarith)
      _ = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 25 := pow_le_pow_right₀ hm (by norm_num)
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h1 : √m * (c - g) ≤ 6 := by
    have hm25 : 0 < m ^ 25 := by positivity
    calc √m * (c - g) ≤ √m * (2 * Real.exp 1 / m ^ 25) := by gcongr
      _ = 2 * Real.exp 1 * (√m / m ^ 25) := by ring
      _ ≤ 2 * Real.exp 1 * 1 := by gcongr; exact (div_le_one hm25).2 hsm
      _ ≤ 6 := by linarith
  have h2 : c * √ν ≤ c * √m - c * u1 / 2 := by
    have := mul_le_mul_of_nonneg_left hν (by linarith : (0 : ℝ) ≤ c); linarith
  have h3 : c * u1 / 2 ≥ 5 / 4 * u1 := by nlinarith
  nlinarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's (i) and (ii)**: for `U ≤ x ≤ y`, `|g(y) - g(x)| ≤ 2e^{-x}` and
`|a(y) - a(x)| ≤ 510 e^{-x}`, from `g' ≤ 2e^{-v}`, `|a'| ≤ 10 (1 + u²) e^{-v}` (3.8) and
`v ≥ 6u/5` for large `u` (from (3.7), `π/√6 > 6/5 > 1`). -/
lemma decay : ∃ U : ℝ, 1 ≤ U ∧ ∀ x y : ℝ, U ≤ x → x ≤ y →
    |G V y - G V x| ≤ 2 * Real.exp (-x) ∧ |A V y - A V x| ≤ 510 * Real.exp (-x) := by
  obtain ⟨U0, hU0⟩ := eventually_atTop.1 hV.eventually_mul_le
  refine ⟨max U0 1, le_max_right _ _, fun x y hx hxy ↦ ⟨?_, ?_⟩⟩
  · have hb : ∀ t, max U0 1 ≤ t → |gd1 V t| ≤ 2 * Real.exp (-(6 / 5 * t)) := fun t ht ↦ by
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have hvt := hU0 t ((le_max_left _ _).trans ht)
      rw [abs_of_nonneg (hV.gd1_nonneg (by linarith))]
      refine (gd1_le (by linarith)).trans ?_
      gcongr
    have h := abs_sub_le_of_deriv_le_exp (f := G V) (f' := gd1 V) (by norm_num : (0 : ℝ) < 6 / 5)
      (fun t ht ↦ hV.hasDerivAt_G (by linarith [le_max_right U0 1])) hb hx hxy
    refine h.trans ?_
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have : Real.exp (-(6 / 5 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.exp_pos (-(6 / 5 * x))]
  · have hb : ∀ t, max U0 1 ≤ t → |ad1 V t| ≤ 510 * Real.exp (-(1 * t)) := fun t ht ↦ by
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have hvt := hU0 t ((le_max_left _ _).trans ht)
      have h1 := hV.abs_ad1_le_exp ht1
      have h2 : Real.exp (-V t) ≤ Real.exp (-(6 / 5 * t)) := Real.exp_le_exp.2 (by linarith)
      have h3 : 1 + t ^ 2 ≤ 51 * Real.exp (t / 5) := by
        have := Real.pow_div_factorial_le_exp (t / 5) (by linarith) 2
        have h1e : 1 ≤ Real.exp (t / 5) := Real.one_le_exp (by linarith)
        norm_num [Nat.factorial] at this
        nlinarith
      have h4 : Real.exp (t / 5) * Real.exp (-(6 / 5 * t)) = Real.exp (-(1 * t)) := by
        rw [← Real.exp_add]; ring_nf
      calc |ad1 V t| ≤ 10 * (1 + t ^ 2) * Real.exp (-V t) := h1
        _ ≤ 10 * (51 * Real.exp (t / 5)) * Real.exp (-(6 / 5 * t)) := by gcongr
        _ = 510 * Real.exp (-(1 * t)) := by rw [← h4]; ring
    have h := abs_sub_le_of_deriv_le_exp (f := A V) (f' := ad1 V) (c := 510) (l := 1) one_pos
      (fun t ht ↦ hV.hasDerivAt_A (by linarith [le_max_right U0 1])) hb hx hxy
    simpa using h

/-- `p(ν) ≤ 2 C ν e^{c3 √ν}` from `|b(ν, ν)| ≤ C ν^γ`, `γ ≤ 1`, `C ≥ 1` (Canfield's
`p(ν) < c2 C ν^{α-β-1} e^{c3 √ν}`, with `f ≤ 1` on `[1, ∞)` and `g ≤ c3`). -/
lemma partitionNumber_le {C γ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hγ1 : γ ≤ 1) (hC : 1 ≤ C)
    (hb : |err V ν ν| ≤ C * (ν : ℝ) ^ γ) :
    (partitionNumber ν : ℝ) ≤ 2 * C * ν * Real.exp (c3 * √(ν : ℝ)) := by
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hν0 : (0 : ℝ) < ν := by linarith
  have hΦ := hV.approx_pos hν hν
  have hq : (partitionNumber ν : ℝ) = approx V ν ν * (1 + err V ν ν) := by
    rw [← partitionNumberAtMost_self, err]; field_simp; ring
  have hs : (ν : ℝ) / √(ν : ℝ) = √(ν : ℝ) := Real.div_sqrt
  have hs1 : 1 ≤ √(ν : ℝ) := Real.one_le_sqrt.2 hν'
  have hF := hV.F_le hs1
  have hF0 := hV.F_pos (by linarith : (0 : ℝ) < √(ν : ℝ))
  have hG := hV.G_le_c3 (by linarith : (0 : ℝ) < √(ν : ℝ))
  have hΦle : approx V ν ν ≤ Real.exp (c3 * √(ν : ℝ)) := by
    rw [approx, hs]
    have h1 : F V √(ν : ℝ) / ν ≤ 1 := by rw [div_le_one hν0]; linarith
    have h2 : Real.exp (√(ν : ℝ) * G V √(ν : ℝ)) ≤ Real.exp (c3 * √(ν : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg (ν : ℝ))
      linarith [mul_comm (√(ν : ℝ)) c3]
    calc F V √(ν : ℝ) / ν * Real.exp (√(ν : ℝ) * G V √(ν : ℝ)) ≤
          1 * Real.exp (c3 * √(ν : ℝ)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = Real.exp (c3 * √(ν : ℝ)) := one_mul _
  have hνγ : (ν : ℝ) ^ γ ≤ ν := by
    calc (ν : ℝ) ^ γ ≤ (ν : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν' hγ1
      _ = ν := Real.rpow_one _
  have h1b : 1 + err V ν ν ≤ 2 * C * ν := by
    have := (abs_le.1 hb).2
    nlinarith
  have h1b0 : 0 ≤ 1 + err V ν ν := by
    have : (0 : ℝ) ≤ partitionNumber ν := Nat.cast_nonneg _
    rw [hq] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hΦ
  rw [hq]
  calc approx V ν ν * (1 + err V ν ν) ≤ Real.exp (c3 * √(ν : ℝ)) * (2 * C * ν) :=
        mul_le_mul hΦle h1b h1b0 (Real.exp_pos _).le
    _ = 2 * C * ν * Real.exp (c3 * √(ν : ℝ)) := by ring

/-- `Φ(m, k)/Φ(m, n) = exp(a(u1) - a(u) + √m (g(u1) - g(u)))`, as `f = e^a`. -/
lemma approx_div_approx {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    approx V m k / approx V m n = Real.exp ((A V (k / √(m : ℝ)) - A V (n / √(m : ℝ))) +
      √(m : ℝ) * (G V (k / √(m : ℝ)) - G V (n / √(m : ℝ)))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < (n : ℝ) / √(m : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hu1 : 0 < (k : ℝ) / √(m : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  rw [Real.exp_add, Real.exp_sub, A, A, Real.exp_log (hV.F_pos hu1), Real.exp_log (hV.F_pos hu),
    mul_sub, Real.exp_sub]
  simp only [approx]
  have := hV.F_pos hu
  field_simp

end IsSolution


/-- The first term of Canfield's (iii) in additive form: if `D ≤ m p`, `p ≤ 2Cm e_ν`,
`Φ ≥ (kf/m) e_g > 0` and `e_ν/e_g ≤ e⁸/m³¹`, then `D/Φ ≤ (2e⁸/kf) C/m²⁴`. -/
lemma first_term_le {D Φ p kf C m eν eg : ℝ} (hm : 1 ≤ m) (hkf : 0 < kf) (hC : 0 ≤ C)
    (heν : 0 < eν) (heg : 0 < eg) (hD : D ≤ m * p) (hp : p ≤ 2 * C * m * eν)
    (hΦ : kf / m * eg ≤ Φ) (hexp : eν / eg ≤ Real.exp 8 / m ^ 31) :
    D / Φ ≤ 2 * Real.exp 8 / kf * C / m ^ 24 := by
  have hm0 : 0 < m := by linarith
  have hΦ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ
  have h1 : D ≤ m * (2 * C * m * eν) := hD.trans (mul_le_mul_of_nonneg_left hp hm0.le)
  calc D / Φ ≤ m * (2 * C * m * eν) / (kf / m * eg) :=
        div_le_div₀ (by positivity) h1 (by positivity) hΦ
    _ = 2 * C * m ^ 3 / kf * (eν / eg) := by field_simp
    _ ≤ 2 * C * m ^ 3 / kf * (Real.exp 8 / m ^ 31) := by gcongr
    _ = 2 * Real.exp 8 / kf * C / m ^ 24 / m ^ 4 := by field_simp
    _ ≤ 2 * Real.exp 8 / kf * C / m ^ 24 :=
        _root_.div_le_self (by positivity) (one_le_pow₀ hm)

/-- The exponent of the second term of Canfield's (iii): if `|a| ≤ 510 e`, `|g| ≤ 2e` with
`0 ≤ e ≤ 3/m²⁵`, then `|a + √m g| ≤ 1600/m²⁴`. -/
lemma abs_add_sqrt_mul_le {a g e m : ℝ} (hm : 1 ≤ m) (he0 : 0 ≤ e) (he : e ≤ 3 / m ^ 25)
    (ha : |a| ≤ 510 * e) (hg : |g| ≤ 2 * e) : |a + √m * g| ≤ 1600 / m ^ 24 := by
  have hm0 : 0 < m := by linarith
  have hsm0 : 0 ≤ √m := Real.sqrt_nonneg m
  have h2 : √m ≤ m := by
    calc √m = √m * 1 := (mul_one _).symm
      _ ≤ √m * √m := by gcongr; exact Real.one_le_sqrt.2 hm
      _ = m := Real.mul_self_sqrt hm0.le
  have h1 : |a + √m * g| ≤ 510 * e + √m * (2 * e) := by
    refine (abs_add_le _ _).trans (_root_.add_le_add ha ?_)
    rw [abs_mul, abs_of_nonneg hsm0]; exact mul_le_mul_of_nonneg_left hg hsm0
  have h3 : 510 * e + √m * (2 * e) ≤ 512 * m * e := by nlinarith
  have h4 : 512 * m * e ≤ 512 * m * (3 / m ^ 25) := by gcongr
  have h5 : 512 * m * (3 / m ^ 25) ≤ 1600 / m ^ 24 := by
    rw [show 512 * m * (3 / m ^ 25) = 1536 / m ^ 24 by field_simp; norm_num]
    gcongr; norm_num
  linarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- `b(m, n) - b(m, k) = (q(m, n) - q(m, k))/Φ(m, n) + (1 + b(m, k))(Φ(m, k)/Φ(m, n) - 1)`. -/
lemma err_sub_err_eq {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    err V m n - err V m k =
      ((partitionNumberAtMost m n : ℝ) - partitionNumberAtMost m k) / approx V m n +
        (1 + err V m k) * (approx V m k / approx V m n - 1) := by
  have hΦn := hV.approx_pos hm hn
  have hΦk := hV.approx_pos hm hk
  simp only [err]
  field_simp
  ring

end IsSolution


/-- Facts about `u1 = k1/√m` for `m ≥ 200⁴`: `25 log m - 1 ≤ u1 ≤ √m/2`,
`√(m - k1) ≤ √m - u1/2` and `e^{-u1} ≤ e/m²⁵`. -/
lemma k1_div_sqrt_facts {m : ℕ} (hm : 200 ^ 4 ≤ m) :
    25 * Real.log m - 1 ≤ (k1 m : ℝ) / √(m : ℝ) ∧ (k1 m : ℝ) / √(m : ℝ) ≤ √(m : ℝ) / 2 ∧
      √((m : ℝ) - k1 m) ≤ √(m : ℝ) - (k1 m : ℝ) / √(m : ℝ) / 2 ∧
      Real.exp (-((k1 m : ℝ) / √(m : ℝ))) ≤ Real.exp 1 / (m : ℝ) ^ 25 := by
  have h2K1 : 2 * k1 m ≤ m := two_mul_k1_le hm
  have hm' : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := le_trans (by norm_num) hm
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hsm : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have hsm0 : 0 < √(m : ℝ) := by linarith
  have hss := Real.mul_self_sqrt hm0.le
  have hK1lo : 25 * √(m : ℝ) * Real.log m - 1 < k1 m := by
    have := Nat.lt_floor_add_one (25 * √(m : ℝ) * Real.log m); rw [k1]; linarith
  have hlo : 25 * Real.log m - 1 ≤ (k1 m : ℝ) / √(m : ℝ) := by
    rw [le_div_iff₀ hsm0]; nlinarith
  have hhalf : (k1 m : ℝ) / √(m : ℝ) ≤ √(m : ℝ) / 2 := by
    have : (2 * k1 m : ℝ) ≤ m := by exact_mod_cast h2K1
    rw [div_le_iff₀ hsm0]; nlinarith
  refine ⟨hlo, hhalf, ?_, ?_⟩
  · rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hK : (k1 m : ℝ) = (k1 m : ℝ) / √(m : ℝ) * √(m : ℝ) := by field_simp
    nlinarith [sq_nonneg ((k1 m : ℝ) / √(m : ℝ))]
  · have h25 : Real.exp (25 * Real.log m) = (m : ℝ) ^ 25 := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hm0]
    calc Real.exp (-((k1 m : ℝ) / √(m : ℝ))) ≤ Real.exp (1 - 25 * Real.log m) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 / (m : ℝ) ^ 25 := by rw [Real.exp_sub, h25]

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- `Φ(m, n) ≥ (kf/m) e^{√m g(u1)}` for `n ≥ k` with `u1 = k/√m ≥ 1`, `kf = log 2/(2^{3/2} π)`:
`f ≥ kf` on `[1, ∞)` and `g` increases. -/
lemma approx_ge {m n k : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) (hu1 : 1 ≤ (k : ℝ) / √(m : ℝ)) :
    Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) / m * Real.exp (√(m : ℝ) * G V (k / √(m : ℝ))) ≤
      approx V m n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hu : (k : ℝ) / √(m : ℝ) ≤ (n : ℝ) / √(m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkn) hsm0.le
  have hF := hV.le_F (hu1.trans hu)
  have hG := hV.monotoneOn_G (by simp only [mem_Ioi]; linarith) (by simp only [mem_Ioi]; linarith)
    hu
  have h1 : Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) / m ≤ F V ((n : ℝ) / √(m : ℝ)) / m :=
    div_le_div_of_nonneg_right hF hm0.le
  have h2 : Real.exp (√(m : ℝ) * G V ((k : ℝ) / √(m : ℝ))) ≤
      Real.exp (√(m : ℝ) * G V ((n : ℝ) / √(m : ℝ))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hG hsm0.le)
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (_root_.div_pos (hV.F_pos (by linarith)) hm0).le

end IsSolution

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- The last step of Canfield's Lemma in additive form: from
`b(m, n) - b(m, k) = (q(m, n) - q(m, k))/Φ(m, n) + (1 + b(m, k))(Φ(m, k)/Φ(m, n) - 1)` and bounds
on its terms. -/
lemma combine_le {m n k : ℕ} {C K : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hK : 0 ≤ K)
    (hq0 : 0 ≤ (partitionNumberAtMost m n : ℝ) - partitionNumberAtMost m k)
    (hfirst : ((partitionNumberAtMost m n : ℝ) - partitionNumberAtMost m k) / approx V m n ≤
      K * C / (m : ℝ) ^ 24)
    (hsecond : |approx V m k / approx V m n - 1| ≤ 3200 / (m : ℝ) ^ 24) :
    |err V m n - err V m k| ≤ (K + 3200) * (C + |err V m k|) / (m : ℝ) ^ 24 := by
  rw [hV.err_sub_err_eq hm hn hk]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg hq0 (hV.approx_pos hm hn).le)]
  have h1e : |1 + err V m k| ≤ 1 + |err V m k| := by
    have := abs_add_le 1 (err V m k); rwa [abs_one] at this
  have hab : 0 ≤ |err V m k| := abs_nonneg _
  have hm24 : 0 < (m : ℝ) ^ 24 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have h2 := mul_le_mul h1e hsecond (abs_nonneg _) (by positivity)
  have e : K * C / (m : ℝ) ^ 24 + (1 + |err V m k|) * (3200 / (m : ℝ) ^ 24) =
      (K * C + 3200 * (1 + |err V m k|)) / (m : ℝ) ^ 24 := by ring
  calc _ ≤ K * C / (m : ℝ) ^ 24 + (1 + |err V m k|) * (3200 / (m : ℝ) ^ 24) :=
        _root_.add_le_add hfirst h2
    _ ≤ _ := by
        rw [e]
        gcongr
        nlinarith

end IsSolution

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's Lemma** (Comments 21-22), in additive form: for `γ = α - β ≤ 1`, uniformly
for `C ≥ 1`, if `|b(ν, ν)| ≤ C ν^γ` at `ν = m - k1`, then
`|b(m, n) - b(m, k1)| ≤ K (C + |b(m, k1)|)/m²⁴` for all `n ≥ k1`. -/
theorem abs_err_sub_err_k1_le {γ : ℝ} (hγ1 : γ ≤ 1) :
    ∃ K : ℝ, ∃ M : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ m : ℕ, M ≤ m →
      |err V (m - k1 m) (m - k1 m)| ≤ C * ((m - k1 m : ℕ) : ℝ) ^ γ →
      ∀ n : ℕ, k1 m ≤ n →
        |err V m n - err V m (k1 m)| ≤ K * (C + |err V m (k1 m)|) / (m : ℝ) ^ 24 := by
  obtain ⟨U, hU1, hdec⟩ := hV.decay
  have hkf0 : 0 < Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) :=
    _root_.div_pos (Real.log_pos one_lt_two) (by positivity)
  obtain ⟨ML, hML⟩ := exists_nat_ge (Real.exp ((U + 1) / 25))
  refine ⟨2 * Real.exp 8 / (Real.log 2 / (2 ^ (3 / 2 : ℝ) * π)) + 3200, max ML (200 ^ 4),
    fun C hC m hm hb n hn ↦ ?_⟩
  have hmML : ML ≤ m := (le_max_left _ _).trans hm
  have hm200 : 200 ^ 4 ≤ m := (le_max_right _ _).trans hm
  have hK1 : 1 ≤ k1 m := one_le_k1 (by omega)
  have h2K1 : 2 * k1 m ≤ m := two_mul_k1_le hm200
  have hm1 : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogm : (U + 1) / 25 ≤ Real.log m := by
    have h := Real.log_le_log (Real.exp_pos _) (hML.trans (Nat.cast_le.2 hmML))
    rwa [Real.log_exp] at h
  obtain ⟨hu1lo, -, hsqν, hexpu1⟩ := k1_div_sqrt_facts hm200
  have hsm0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hu1U : U ≤ (k1 m : ℝ) / √(m : ℝ) := by linarith
  have hu1u : (k1 m : ℝ) / √(m : ℝ) ≤ (n : ℝ) / √(m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) hsm0.le
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  obtain ⟨dG, dA⟩ := hdec _ _ hu1U hu1u
  have hc3 : c3 - G V ((k1 m : ℝ) / √(m : ℝ)) ≤ 2 * Real.exp (-((k1 m : ℝ) / √(m : ℝ))) := by
    refine le_of_tendsto (hV.tendsto_G.sub_const _) ?_
    filter_upwards [eventually_ge_atTop ((k1 m : ℝ) / √(m : ℝ))] with y hy
    exact (le_abs_self _).trans (hdec _ y hu1U hy).1
  -- (iii): `q(m, n) - q(m, k1) ≤ m p(m - k1)` and `p(ν) ≤ 2 C ν e^{c3 √ν}`
  have hKm : k1 m ≤ m := by omega
  obtain ⟨hq0, hq1⟩ := partitionNumberAtMost_sub_le hK1 hn hKm
  have hν1 : 1 ≤ m - k1 m := by omega
  have hνreal : ((m - k1 m : ℕ) : ℝ) = m - k1 m := by push_cast [hKm]; ring
  have hp := hV.partitionNumber_le hν1 hγ1 hC hb
  rw [hνreal] at hp
  have hp' : (partitionNumber (m - k1 m) : ℝ) ≤
      2 * C * m * Real.exp (c3 * √((m : ℝ) - k1 m)) := by
    refine hp.trans ?_
    have : 0 ≤ 2 * C * Real.exp (c3 * √((m : ℝ) - k1 m)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    nlinarith [(Nat.cast_nonneg (k1 m) : (0 : ℝ) ≤ k1 m)]
  have hn1 : 1 ≤ n := hK1.trans hn
  have hΦn := hV.approx_ge hm1 hn (hU1.trans hu1U)
  have h2e : 2 * Real.exp (-((k1 m : ℝ) / √(m : ℝ))) ≤ 2 * Real.exp 1 / (m : ℝ) ^ 25 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hexpu1 (by norm_num)
  have hexpo := exponent_le five_halves_lt_c3 hm' hu1lo (by linarith) hsqν (hc3.trans h2e)
  have hexp8 : Real.exp (c3 * √((m : ℝ) - k1 m)) /
      Real.exp (√(m : ℝ) * G V ((k1 m : ℝ) / √(m : ℝ))) ≤ Real.exp 8 / (m : ℝ) ^ 31 := by
    rw [← Real.exp_sub]
    calc _ ≤ Real.exp (8 - 31 * Real.log m) := Real.exp_le_exp.2 hexpo
      _ = Real.exp 8 / (m : ℝ) ^ 31 := by
          rw [Real.exp_sub, show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
            Real.exp_log hm0]
  have hfirst := first_term_le hm' hkf0 (by linarith) (Real.exp_pos _) (Real.exp_pos _) hq1
    hp' hΦn hexp8
  -- the second term: `Φ(m, k1)/Φ(m, n) = e^x` with `x = O(m⁻²⁴)`
  have hxb := abs_add_sqrt_mul_le hm' (Real.exp_pos _).le (hexpu1.trans (by gcongr))
    (by rw [abs_sub_comm]; exact dA) (by rw [abs_sub_comm]; exact dG)
  have hx1 := hxb.trans (by
    rw [div_le_one (by positivity)]
    calc (1600 : ℝ) ≤ (200 ^ 4 : ℝ) := by norm_num
      _ ≤ (m : ℝ) := by exact_mod_cast hm200
      _ = (m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m : ℝ) ^ 24 := pow_le_pow_right₀ hm' (by norm_num))
  have hsecond : |approx V m (k1 m) / approx V m n - 1| ≤ 3200 / (m : ℝ) ^ 24 := by
    rw [hV.approx_div_approx hm1 hn1 hK1]
    refine (Real.abs_exp_sub_one_le hx1).trans ?_
    have e2 : 3200 / (m : ℝ) ^ 24 = 2 * (1600 / (m : ℝ) ^ 24) := by ring
    linarith
  exact hV.combine_le hm1 hn1 hK1 hC (by positivity) hq0 hfirst hsecond

end IsSolution

end Nat.Szekeres
