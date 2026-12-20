module

public import IntegerPartitions.Szekeres.Reversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Canfield's Comments 13 and 17: the expansions of `T1` and `T2` for small and large `u`

Canfield fills the ellipses of his expansions (3.1) and (3.2) of `T1` and `T2` by Taylor's formula
with remainder, separately for small `u ≤ ε0` (Comment 13, with the estimates (3.6) of Comment 7)
and for large `u ≥ ε0` (Comment 17, with the estimates (3.8)), where `ε0` is the threshold of
Step 15, and multiplies the results out with Step 12 in Steps 14 and 18. This module follows that
division: Taylor's formula with remainder is applied in the generic form of
`Nat.Szekeres.IsSolution.abs_L1_sub_le` and `Nat.Szekeres.IsSolution.abs_L2_sub_le`, with the
bounds that each comment uses, and the constants of each side depend on `ε0`, as Canfield's
big-oh terms are uniform for `u ≤ ε0` and for `u ≥ ε0`.

* (3.6): `g'' = -2/u + O(u)` and `g''' = 2/u² + O(1)`, from (3.4) and Comment 7's
  `v = u² - u⁴/4 + O(u⁶)` (`Nat.Szekeres.IsSolution.abs_gd2_add_le`,
  `Nat.Szekeres.IsSolution.abs_gd3_sub_le`); `a' = O(u³)` and `a'' = O(u²)`, from the Reversion
  Theorem near `u = 0` (`Nat.Szekeres.IsSolution.reversion_estimates`) and, for `u` bounded away
  from `0`, from `|a'| ≤ 4/u + 2` and `|a''| ≤ 306(1 + 1/u²)`
  (`Nat.Szekeres.IsSolution.abs_ad_le_small`).
* (3.8), for `u ≥ ε0`: `g'', g''' = O(e^{-v})` and `a', a'' = O(u² e^{-v})`, from (3.4) with
  `v/u ≤ π/√6` and `e^v - 1 - u²/2 ≥ c e^v`, `c = (1 - e^{-v(ε0)})/2`
  (`Nat.Szekeres.IsSolution.exists_mul_exp_le_den`).
* Comment 13, for `u ≤ ε0`: `log T1 = -v + A1/√m + O(u²/m)` and
  `log T2 = -g' + A2/√m + O(u^{-2}/m)` (`Nat.Szekeres.IsSolution.comment13`).
* Comment 17, for `u ≥ ε0`: `log T1 = -v + A1/√m + O(u⁴/m)` and
  `log T2 = -g' + A2/√m + O(u² e^{-v}/m)` (`Nat.Szekeres.IsSolution.comment17`).
* Steps 14 and 18: the product expansion
  `T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`, with
  `A1 = O(u)`, `A2 = O(1/u)` and `e^{-g'} = O(u²)` for `u ≤ ε0` (Step 14), and `A1 = O(u²)`,
  `A2 = O(u² e^{-v})` for `u ≥ ε0` (Step 18) (`Nat.Szekeres.IsSolution.T_expansion`).

Departure from the source: Canfield's Step 18 writes the error `O(u e^{-v}/m)`, but its term
`e^{-g'} O(n⁻²)` is `α(α - 1) e^{-g'}/(2u² m)` to leading order, of order `1/m` for bounded
`u ≥ ε0`, so the error for large `u` is `O(1/m)`, as for small `u`. Step 20's condition
`(1 - α)/2 < 1 - β`, which Canfield derives with his printed error, suffices with this one.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comments 7, 13, 14, 17, 18.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres.IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V) {u : ℝ}
include hV

/-! ### Canfield's (3.6) for `a'` and `a''` -/

/-- **Canfield's (3.6) for `a'` and `a''`** (Comment 7): there is `K ≥ 0` with
`|a'(u)| ≤ K u³` and `|a''(u)| ≤ K u²` for every `u > 0`. Near `u = 0` this is the Reversion
Theorem (`reversion_estimates`); for `u ≥ η > 0`, `|a'| ≤ 4/η + 2` and `|a''| ≤ 306(1 + 1/η²)`
are at most a constant times `u³` and `u²`. -/
theorem abs_ad_le_small : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 < u →
    |ad1 V u| ≤ K * u ^ 3 ∧ |ad2 V u| ≤ K * u ^ 2 := by
  obtain ⟨η, hη, Ka, hKa⟩ := hV.reversion_estimates
  set c1 := (4 / η + 2) / η ^ 3
  set c2 := 306 * (1 + 1 / η ^ 2) / η ^ 2
  refine ⟨max (max Ka 0) (c1 + c2), by positivity, fun u hu ↦ ?_⟩
  have hK1 : Ka ≤ max (max Ka 0) (c1 + c2) := (le_max_left _ _).trans (le_max_left _ _)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hK2 : c1 + c2 ≤ max (max Ka 0) (c1 + c2) := le_max_right _ _
  rcases lt_or_ge u η with h | h
  · obtain ⟨-, h1, h2⟩ := hKa u hu h
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · have hu3 : η ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hη.le h 3
    have hu2 : η ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hη.le h 2
    constructor
    · calc |ad1 V u| ≤ 4 / u + 2 := hV.abs_ad1_le hu
        _ ≤ 4 / η + 2 := by gcongr
        _ = c1 * η ^ 3 := by simp only [c1]; field_simp
        _ ≤ c1 * u ^ 3 := by gcongr
        _ ≤ max (max Ka 0) (c1 + c2) * u ^ 3 := by gcongr; linarith
    · calc |ad2 V u| ≤ 306 * (1 + 1 / u ^ 2) := hV.abs_ad2_le hu
        _ ≤ 306 * (1 + 1 / η ^ 2) := by gcongr
        _ = c2 * η ^ 2 := by simp only [c2]; field_simp
        _ ≤ c2 * u ^ 2 := by gcongr
        _ ≤ max (max Ka 0) (c1 + c2) * u ^ 2 := by gcongr; linarith

/-! ### Canfield's (3.6) for `g''` and `g'''` -/

/-- The expansions of `v`, `e^v - 1` and `E = e^v - 1 - u²/2` behind (3.6) for `g''` and `g'''`:
for `0 < u ≤ 1`, `a = v - u²` and `c = (e^v - 1) - u²` are at most `2u⁴` in absolute value
(Comment 7's `v = u² - u⁴/4 + O(u⁶)`, and `|e^v - 1 - v| ≤ v²`). -/
lemma abs_V_sub_sq_le (hu : 0 < u) (hu1 : u ≤ 1) :
    |V u - u ^ 2| ≤ 2 * u ^ 4 ∧ |Real.exp (V u) - 1 - u ^ 2| ≤ 2 * u ^ 4 := by
  have h := hV.abs_sub_sq_add_le hu hu1
  have hvu := hV.le_sq hu
  have hv := hV.pos hu
  have hu6 : u ^ 6 ≤ u ^ 4 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have ha : |V u - u ^ 2| ≤ 2 * u ^ 4 := by
    rw [abs_le] at h ⊢; constructor <;> linarith
  refine ⟨ha, ?_⟩
  have hv1 : |V u| ≤ 1 := by rw [abs_of_pos hv]; nlinarith
  have hb := Real.abs_exp_sub_one_sub_id_le hv1
  have hv2 : V u ^ 2 ≤ u ^ 4 := by
    have := pow_le_pow_left₀ hv.le hvu 2; rwa [← pow_mul] at this
  have hb0 : 0 ≤ Real.exp (V u) - 1 - V u := by linarith [Real.add_one_le_exp (V u)]
  rw [abs_of_nonneg hb0] at hb
  rw [abs_le] at ha ⊢
  constructor <;> linarith

omit hV in
/-- The algebra of (3.6) for `g''`: with `E = P/2 + c ≥ P/2`, `P = u²`, `|a|, |c| ≤ 2P²`,
`|(2c - a)/(uE)| ≤ 12u`. -/
lemma abs_gd2_core {u a c E : ℝ} (hu : 0 < u) (ha : |a| ≤ 2 * (u ^ 2) ^ 2)
    (hc : |c| ≤ 2 * (u ^ 2) ^ 2) (hE : u ^ 2 / 2 ≤ E) :
    |(2 * c - a) / (u * E)| ≤ 12 * u := by
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  rw [abs_div, abs_of_pos (mul_pos hu hE0), div_le_iff₀ (mul_pos hu hE0)]
  have h1 : |2 * c - a| ≤ 6 * (u ^ 2) ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  calc _ ≤ 6 * (u ^ 2) ^ 2 := h1
    _ = 12 * u * (u * (u ^ 2 / 2)) := by ring
    _ ≤ 12 * u * (u * E) := by gcongr

omit hV in
/-- The algebra of (3.6) for `g'''`: with `v = P + a`, `q = P + c`, `E = P/2 + c ≥ P/2`, `P ≤ 1`,
`|a|, |c| ≤ 2P²`, `0 ≤ v ≤ P`, `0 ≤ q ≤ 2P`:
`|(1 + q) v² q/(P E³) - 3v/(2E²) - 2/P| ≤ 1356`. -/
lemma abs_gd3_core {P a c E : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1) (ha : |a| ≤ 2 * P ^ 2)
    (hc : |c| ≤ 2 * P ^ 2) (hv0 : 0 ≤ P + a) (hva : P + a ≤ P) (hq0 : 0 ≤ P + c)
    (hqc : P + c ≤ 2 * P) (hEdef : E = P / 2 + c) (hE : P / 2 ≤ E) :
    |(1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) -
      3 * (P + a) / (2 * E ^ 2) - 2 / P| ≤ 1356 := by
  have hE0 : 0 < E := lt_of_lt_of_le (half_pos hP0) hE
  have hD2 : 0 < 2 * E ^ 2 * P := by positivity
  have hD3 : 0 < P * E ^ 3 := by positivity
  have hP2 : P ^ 2 ≤ P := by nlinarith
  -- the term `3v/(2E²)`
  have t2 : |3 * (P + a) / (2 * E ^ 2) - 6 / P| ≤ 156 := by
    have e : 3 * (P + a) / (2 * E ^ 2) - 6 / P =
        (3 * P * a - 12 * P * c - 12 * c ^ 2) / (2 * E ^ 2 * P) := by
      rw [div_sub_div _ _ (by positivity) hP0.ne', div_eq_div_iff (by positivity) hD2.ne',
        hEdef]
      ring
    rw [e, abs_div, abs_of_pos hD2, div_le_iff₀ hD2]
    have k1 : |3 * P * a| ≤ 6 * P ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * P)]
      calc 3 * P * |a| ≤ 3 * P * (2 * P ^ 2) := by gcongr
        _ = 6 * P ^ 3 := by ring
    have k2 : |12 * P * c| ≤ 24 * P ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 * P)]
      calc 12 * P * |c| ≤ 12 * P * (2 * P ^ 2) := by gcongr
        _ = 24 * P ^ 3 := by ring
    have k3 : |12 * c ^ 2| ≤ 48 * P ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      calc 12 * |c| ^ 2 ≤ 12 * (2 * P ^ 2) ^ 2 := by gcongr
        _ = 48 * P ^ 3 * P := by ring
        _ ≤ 48 * P ^ 3 * 1 := by gcongr
        _ = 48 * P ^ 3 := by ring
    have n1 : |3 * P * a - 12 * P * c - 12 * c ^ 2| ≤ 78 * P ^ 3 :=
      calc _ ≤ |3 * P * a - 12 * P * c| + |12 * c ^ 2| := abs_sub _ _
        _ ≤ |3 * P * a| + |12 * P * c| + |12 * c ^ 2| := by gcongr; exact abs_sub _ _
        _ ≤ 78 * P ^ 3 := by linarith
    calc _ ≤ 78 * P ^ 3 := n1
      _ = 156 * (2 * (P / 2) ^ 2 * P) := by ring
      _ ≤ 156 * (2 * E ^ 2 * P) := by gcongr
  -- the term `e^v v² q/(u²E³)`
  have t1 : |(1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) - 8 / P| ≤ 1200 := by
    have e : (1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) - 8 / P =
        ((2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c - 12 * P * c ^ 2 +
          a ^ 2 * c - 8 * c ^ 3) + (P + c) ^ 2 * (P + a) ^ 2) / (P * E ^ 3) := by
      rw [div_sub_div _ _ hD3.ne' hP0.ne', div_eq_div_iff (by positivity) hD3.ne', hEdef]
      ring
    rw [e, abs_div, abs_of_pos hD3, div_le_iff₀ hD3]
    have hac : |a| * |c| ≤ 4 * P ^ 4 := by
      calc |a| * |c| ≤ (2 * P ^ 2) * (2 * P ^ 2) :=
            mul_le_mul ha hc (abs_nonneg _) (by positivity)
        _ = 4 * P ^ 4 := by ring
    have hP4 : P ^ 5 ≤ P ^ 4 := pow_le_pow_of_le_one hP0.le hP1 (by norm_num)
    have hP6 : P ^ 6 ≤ P ^ 4 := pow_le_pow_of_le_one hP0.le hP1 (by norm_num)
    have k1 : |2 * P ^ 2 * a| ≤ 4 * P ^ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * P ^ 2)]
      calc 2 * P ^ 2 * |a| ≤ 2 * P ^ 2 * (2 * P ^ 2) := by gcongr
        _ = 4 * P ^ 4 := by ring
    have k2 : |5 * P ^ 2 * c| ≤ 10 * P ^ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * P ^ 2)]
      calc 5 * P ^ 2 * |c| ≤ 5 * P ^ 2 * (2 * P ^ 2) := by gcongr
        _ = 10 * P ^ 4 := by ring
    have k3 : |P * a ^ 2| ≤ 4 * P ^ 4 := by
      rw [abs_mul, abs_pow, abs_of_pos hP0]
      calc P * |a| ^ 2 ≤ P * (2 * P ^ 2) ^ 2 := by gcongr
        _ = 4 * P ^ 5 := by ring
        _ ≤ 4 * P ^ 4 := by gcongr
    have k4 : |2 * P * a * c| ≤ 8 * P ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * P)]
      calc 2 * P * |a| * |c| = 2 * P * (|a| * |c|) := by ring
        _ ≤ 2 * P * (4 * P ^ 4) := by gcongr
        _ = 8 * P ^ 5 := by ring
        _ ≤ 8 * P ^ 4 := by gcongr
    have k5 : |12 * P * c ^ 2| ≤ 48 * P ^ 4 := by
      rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 12 * P)]
      calc 12 * P * |c| ^ 2 ≤ 12 * P * (2 * P ^ 2) ^ 2 := by gcongr
        _ = 48 * P ^ 5 := by ring
        _ ≤ 48 * P ^ 4 := by gcongr
    have k6 : |a ^ 2 * c| ≤ 8 * P ^ 4 := by
      rw [abs_mul, abs_pow]
      calc |a| ^ 2 * |c| ≤ (2 * P ^ 2) ^ 2 * (2 * P ^ 2) := by gcongr
        _ = 8 * P ^ 6 := by ring
        _ ≤ 8 * P ^ 4 := by gcongr
    have k7 : |8 * c ^ 3| ≤ 64 * P ^ 4 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      calc 8 * |c| ^ 3 ≤ 8 * (2 * P ^ 2) ^ 3 := by gcongr
        _ = 64 * P ^ 6 := by ring
        _ ≤ 64 * P ^ 4 := by gcongr
    have n1 : |2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c - 12 * P * c ^ 2 +
        a ^ 2 * c - 8 * c ^ 3| ≤ 146 * P ^ 4 := by
      have t := abs_sub (2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c -
        12 * P * c ^ 2 + a ^ 2 * c) (8 * c ^ 3)
      have t' := abs_add_le (2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c -
        12 * P * c ^ 2) (a ^ 2 * c)
      have t'' := abs_sub (2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c)
        (12 * P * c ^ 2)
      have t3 := abs_add_le (2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2) (2 * P * a * c)
      have t4 := abs_add_le (2 * P ^ 2 * a - 5 * P ^ 2 * c) (P * a ^ 2)
      have t5 := abs_sub (2 * P ^ 2 * a) (5 * P ^ 2 * c)
      linarith
    have n2 : (P + c) ^ 2 * (P + a) ^ 2 ≤ 4 * P ^ 4 := by
      calc (P + c) ^ 2 * (P + a) ^ 2 ≤ (2 * P) ^ 2 * P ^ 2 := by gcongr
        _ = 4 * P ^ 4 := by ring
    have n3 : 0 ≤ (P + c) ^ 2 * (P + a) ^ 2 := by positivity
    calc _ ≤ |2 * P ^ 2 * a - 5 * P ^ 2 * c + P * a ^ 2 + 2 * P * a * c - 12 * P * c ^ 2 +
          a ^ 2 * c - 8 * c ^ 3| + |(P + c) ^ 2 * (P + a) ^ 2| := abs_add_le _ _
      _ ≤ 150 * P ^ 4 := by rw [abs_of_nonneg n3]; linarith
      _ = 1200 * (P * (P / 2) ^ 3) := by ring
      _ ≤ 1200 * (P * E ^ 3) := by gcongr
  have hg : (1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) -
      3 * (P + a) / (2 * E ^ 2) - 2 / P =
      ((1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) - 8 / P) -
        (3 * (P + a) / (2 * E ^ 2) - 6 / P) := by ring
  rw [hg]
  calc _ ≤ |(1 + (P + c)) * (P + a) ^ 2 * (P + c) / (P * E ^ 3) - 8 / P| +
        |3 * (P + a) / (2 * E ^ 2) - 6 / P| := abs_sub _ _
    _ ≤ 1356 := by linarith

/-- **Canfield's (3.6) for `g''`** (Comment 7): `|g'' + 2/u| ≤ 12u` for `u > 0`. For
`u ≤ 1`, `g'' + 2/u = (2E - v)/(uE) = (2c - a)/(uE)` with `a = v - u²`, `c = (e^v - 1) - u²`,
`|a|, |c| ≤ 2u⁴` (`abs_V_sub_sq_le`) and `E ≥ u²/2`; for `u ≥ 1`, `|g''| ≤ 2/u`. -/
lemma abs_gd2_add_le (hu : 0 < u) : |gd2 V u + 2 / u| ≤ 12 * u := by
  rcases le_total u 1 with hu1 | hu1
  · obtain ⟨ha, hc⟩ := hV.abs_V_sub_sq_le hu hu1
    have hE := hV.den_pos hu
    have e : gd2 V u + 2 / u =
        (2 * (Real.exp (V u) - 1 - u ^ 2) - (V u - u ^ 2)) / (u * den V u) := by
      have e1 : 2 * (Real.exp (V u) - 1 - u ^ 2) - (V u - u ^ 2) = 2 * den V u - V u := by
        simp only [den]; ring
      rw [e1, gd2]
      field_simp
      ring
    rw [e]
    have h4 : (u ^ 2) ^ 2 = u ^ 4 := by ring
    exact abs_gd2_core hu (by rw [h4]; exact ha) (by rw [h4]; exact hc) (hV.sq_half_le_den hu)
  · have h := hV.abs_gd2_le hu
    calc |gd2 V u + 2 / u| ≤ |gd2 V u| + |2 / u| := abs_add_le _ _
      _ ≤ 2 / u + 2 / u := by rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / u)]; linarith
      _ = 4 / u := by ring
      _ ≤ 4 := _root_.div_le_self (by norm_num) hu1
      _ ≤ 12 * u := by linarith

/-- **Canfield's (3.6) for `g'''`** (Comment 7): `|g''' - 2/u²| ≤ 1356` for `u > 0`. For
`u ≤ 1` this is `abs_gd3_core` at `P = u²`, `a = v - u²`, `c = (e^v - 1) - u²`, `E = e^v - 1 - u²/2`
(`abs_V_sub_sq_le`, `v ≤ u²`, `e^v - 1 ≤ v + v²`); for `u ≥ 1`, `|g'''| ≤ 14/u²`. -/
lemma abs_gd3_sub_le (hu : 0 < u) : |gd3 V u - 2 / u ^ 2| ≤ 1356 := by
  rcases le_total u 1 with hu1 | hu1
  · obtain ⟨ha, hc⟩ := hV.abs_V_sub_sq_le hu hu1
    have hv := hV.pos hu
    have hvu := hV.le_sq hu
    have hP1 : u ^ 2 ≤ 1 := by nlinarith
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [h4] at ha hc
    have hq0 : 0 ≤ Real.exp (V u) - 1 := by linarith [Real.one_lt_exp_iff.2 hv]
    have hqc : Real.exp (V u) - 1 ≤ 2 * u ^ 2 := by
      have hb := Real.abs_exp_sub_one_sub_id_le (x := V u) (by rw [abs_of_pos hv]; nlinarith)
      have hv2 : V u ^ 2 ≤ u ^ 2 := by nlinarith
      linarith [(abs_le.1 hb).2]
    have h := abs_gd3_core (P := u ^ 2) (a := V u - u ^ 2) (c := Real.exp (V u) - 1 - u ^ 2)
      (E := den V u) (by positivity) hP1 ha hc (by linarith) (by linarith) (by linarith)
      (by linarith) (by simp only [den]; ring) (hV.sq_half_le_den hu)
    have e : gd3 V u - 2 / u ^ 2 =
        (1 + (u ^ 2 + (Real.exp (V u) - 1 - u ^ 2))) * (u ^ 2 + (V u - u ^ 2)) ^ 2 *
          (u ^ 2 + (Real.exp (V u) - 1 - u ^ 2)) / (u ^ 2 * den V u ^ 3) -
          3 * (u ^ 2 + (V u - u ^ 2)) / (2 * den V u ^ 2) - 2 / u ^ 2 := by
      rw [gd3]; ring
    rw [e]
    exact h
  · have h := hV.abs_gd3_le hu
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h14 : 14 / u ^ 2 ≤ 14 := _root_.div_le_self (by norm_num) hu2
    have h2 : 2 / u ^ 2 ≤ 2 := _root_.div_le_self (by norm_num) hu2
    calc |gd3 V u - 2 / u ^ 2| ≤ |gd3 V u| + |2 / u ^ 2| := abs_sub _ _
      _ ≤ 14 + 2 := by rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / u ^ 2)]; linarith
      _ ≤ 1356 := by norm_num

/-! ### Canfield's (3.8) -/

/-- `v/u ≤ 2`, from `v ≤ (π/√6) u`. -/
lemma div_le_two (hu : 0 < u) : V u / u ≤ 2 := by
  rw [div_le_iff₀ hu]
  nlinarith [hV.le_mul hu, pi_div_sqrt_six_le_two]

/-- `e^{-v(t)} ≤ e^{-v(u)}` for `0 < u ≤ t`, as `v` increases. -/
lemma exp_neg_le_of_le {t : ℝ} (hu : 0 < u) (hut : u ≤ t) :
    Real.exp (-V t) ≤ Real.exp (-V u) :=
  Real.exp_le_exp.2 (neg_le_neg (hV.strictMonoOn.monotoneOn hu (hu.trans_le hut) hut))

/-- The lower bound behind (3.8): for `ε0 > 0` and `u ≥ ε0`, `e^v - 1 - u²/2 ≥ c e^v` with
`c = (1 - e^{-v(ε0)})/2 > 0`, from `E ≥ (e^v - 1)/2` (Comment 19's `e^v - 1 ≥ u²`) and
`v ≥ v(ε0)`. Canfield: for `u ≥ ε0` the ratio `v/u` is confined to an interval `[η, M]` with
`0 < η`, and this with (1.2) and (3.4) gives (3.8). -/
lemma exists_mul_exp_le_den {ε0 : ℝ} (hε : 0 < ε0) :
    ∃ c, 0 < c ∧ ∀ u, ε0 ≤ u → c * Real.exp (V u) ≤ den V u := by
  refine ⟨(1 - Real.exp (-V ε0)) / 2, by linarith [hV.one_sub_exp_neg_pos hε], fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have h1 := hV.half_le_den hu0
  have h2 := hV.exp_neg_le_of_le hε hu
  have hX := Real.exp_pos (V u)
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right h2 hX.le]

/-- **Canfield's (3.8) for `g''`**: for `ε0 > 0` there is `K` with `|g''| ≤ K e^{-v}` for
`u ≥ ε0`: `|g''| = (v/u)/E ≤ 2/E` and `E ≥ c e^v` (`exists_mul_exp_le_den`). -/
lemma abs_gd2_le_exp {ε0 : ℝ} (hε : 0 < ε0) :
    ∃ K, 0 ≤ K ∧ ∀ u, ε0 ≤ u → |gd2 V u| ≤ K * Real.exp (-V u) := by
  obtain ⟨c, hc, hcE⟩ := hV.exists_mul_exp_le_den hε
  refine ⟨2 / c, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hE := hV.den_pos hu0
  have hcu := hcE u hu
  have hv := hV.pos hu0
  have hvu := hV.div_le_two hu0
  have hX := Real.exp_pos (V u)
  rw [gd2, abs_neg, abs_of_pos (_root_.div_pos hv (mul_pos hu0 hE)),
    show V u / (u * den V u) = V u / u / den V u by field_simp, div_le_iff₀ hE, Real.exp_neg]
  calc V u / u ≤ 2 := hvu
    _ = 2 / c * (Real.exp (V u))⁻¹ * (c * Real.exp (V u)) := by field_simp
    _ ≤ 2 / c * (Real.exp (V u))⁻¹ * den V u := by gcongr

/-- **Canfield's (3.8) for `g'''`**: for `ε0 > 0` there is `K` with `|g'''| ≤ K e^{-v}` for
`u ≥ ε0`: with `E ≥ c e^v` (`exists_mul_exp_le_den`) and `v/u ≤ 2`,
`e^v v² (e^v - 1)/(u²E³) ≤ 4 e^{2v}/E³ ≤ (4/c³) e^{-v}` and `3v/(2E²) ≤ (2/c²) e^{-v}`. -/
lemma abs_gd3_le_exp {ε0 : ℝ} (hε : 0 < ε0) :
    ∃ K, 0 ≤ K ∧ ∀ u, ε0 ≤ u → |gd3 V u| ≤ K * Real.exp (-V u) := by
  obtain ⟨c, hc, hcE⟩ := hV.exists_mul_exp_le_den hε
  refine ⟨4 / c ^ 3 + 2 / c ^ 2, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hE := hV.den_pos hu0
  have hcu := hcE u hu
  have hv := hV.pos hu0
  have hvu := hV.div_le_two hu0
  have hX := Real.exp_pos (V u)
  have hvX : V u ≤ Real.exp (V u) := by linarith [Real.add_one_le_exp (V u)]
  have hq0 : 0 ≤ Real.exp (V u) - 1 := by linarith [Real.one_lt_exp_iff.2 hv]
  have hvu2 : V u ^ 2 ≤ 4 * u ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hvu hu0.le
    rw [div_mul_cancel₀ _ hu0.ne'] at h
    nlinarith
  rw [gd3, Real.exp_neg]
  set X := Real.exp (V u) with hXdef
  set E := den V u with hEdef
  have t1 : X * V u ^ 2 * (X - 1) / (u ^ 2 * E ^ 3) ≤ 4 / c ^ 3 * X⁻¹ := by
    have hE3 : (c * X) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by positivity) hcu 3
    rw [div_le_iff₀ (by positivity)]
    calc X * V u ^ 2 * (X - 1) ≤ X * (4 * u ^ 2) * X := by gcongr; linarith
      _ = 4 / c ^ 3 * X⁻¹ * (u ^ 2 * (c * X) ^ 3) := by field_simp
      _ ≤ 4 / c ^ 3 * X⁻¹ * (u ^ 2 * E ^ 3) := by gcongr
  have t2 : 3 * V u / (2 * E ^ 2) ≤ 2 / c ^ 2 * X⁻¹ := by
    have hE2 : (c * X) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hcu 2
    rw [div_le_iff₀ (by positivity)]
    calc 3 * V u ≤ 4 * X := by linarith
      _ = 2 / c ^ 2 * X⁻¹ * (2 * (c * X) ^ 2) := by field_simp; ring
      _ ≤ 2 / c ^ 2 * X⁻¹ * (2 * E ^ 2) := by gcongr
  have t1' : 0 ≤ X * V u ^ 2 * (X - 1) / (u ^ 2 * E ^ 3) := by positivity
  have t2' : 0 ≤ 3 * V u / (2 * E ^ 2) := by positivity
  have hsum : (4 / c ^ 3 + 2 / c ^ 2) * X⁻¹ = 4 / c ^ 3 * X⁻¹ + 2 / c ^ 2 * X⁻¹ := by ring
  rw [hsum, abs_le]
  constructor <;> linarith

/-- **Canfield's (3.8) for `a'`**: for `ε0 > 0` there is `K` with `|a'| ≤ K u² e^{-v}` for
`u ≥ ε0`. In `a' = u/E - (2 + u²) v (e^v - 1)/(4uE²)`, `u/E ≤ u/(c e^v)` and, with
`e^v - 1 ≤ 2E` and `v/u ≤ 2`, the second term is at most `(2 + u²)/(c e^v)`
(`exists_mul_exp_le_den`); and `u ≤ u²/ε0`, `1 ≤ u²/ε0²`. -/
lemma abs_ad1_le_exp_of_le {ε0 : ℝ} (hε : 0 < ε0) :
    ∃ K, 0 ≤ K ∧ ∀ u, ε0 ≤ u → |ad1 V u| ≤ K * u ^ 2 * Real.exp (-V u) := by
  obtain ⟨c, hc, hcE⟩ := hV.exists_mul_exp_le_den hε
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  refine ⟨(i + 2 * i ^ 2 + 1) / c, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  have hE := hV.den_pos hu0
  have hcu := hcE u hu
  have hv := hV.pos hu0
  have h1 := hV.half_le_den hu0
  have hv2 : V u ≤ 2 * u := by
    have := hV.div_le_two hu0; rw [div_le_iff₀ hu0] at this; linarith
  have hX := Real.exp_pos (V u)
  have hq0 : 0 ≤ Real.exp (V u) - 1 := by linarith [Real.one_lt_exp_iff.2 hv]
  rw [ad1, Real.exp_neg]
  set X := Real.exp (V u) with hXdef
  set E := den V u with hEdef
  have t1 : u / E ≤ i / c * u ^ 2 * X⁻¹ := by
    rw [div_le_iff₀ hE]
    calc u ≤ u * (u * i) := le_mul_of_one_le_right hu0.le hui
      _ = i / c * u ^ 2 * X⁻¹ * (c * X) := by field_simp
      _ ≤ i / c * u ^ 2 * X⁻¹ * E := by gcongr
  have t2 : (2 + u ^ 2) * V u * (X - 1) / (4 * u * E ^ 2) ≤
      (2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ := by
    have hq2 : X - 1 ≤ 2 * E := by linarith
    have hu2 : 2 + u ^ 2 ≤ (2 * i ^ 2 + 1) * u ^ 2 := by
      have : 1 ≤ (u * i) ^ 2 := one_le_pow₀ hui
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc (2 + u ^ 2) * V u * (X - 1) ≤ ((2 * i ^ 2 + 1) * u ^ 2) * (2 * u) * (2 * E) := by
          gcongr
      _ = (2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ * (4 * u * E) * (c * X) := by field_simp; ring
      _ ≤ (2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ * (4 * u * E) * E := by gcongr
      _ = (2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ * (4 * u * E ^ 2) := by ring
  have t1' : 0 ≤ u / E := by positivity
  have t2' : 0 ≤ (2 + u ^ 2) * V u * (X - 1) / (4 * u * E ^ 2) := by positivity
  have hsum : (i + 2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ =
      i / c * u ^ 2 * X⁻¹ + (2 * i ^ 2 + 1) / c * u ^ 2 * X⁻¹ := by ring
  rw [hsum, abs_le]
  constructor <;> linarith

/-- The numerator of `a''` for `u ≥ ε0 > 0`: with `i = 1/ε0`,
`|adNum(u, v, e^v - 1)| ≤ (300 + 100C)(1 + i)² u⁴ e^{3v}` when `u², u³, u⁴ ≤ C e^v`, as
`v ≤ 2u`: each monomial `q^k u^j v^l` has `k ≤ 3`, its excess over `u⁴` is paid by the factors
`e^v` missing from `e^{3v}`, and its lack by `1 ≤ ui`. -/
lemma abs_adNum_le_exp {ε0 C : ℝ} (hε : 0 < ε0) (hu : ε0 ≤ u) (h2 : u ^ 2 ≤ C * Real.exp (V u))
    (h3 : u ^ 3 ≤ C * Real.exp (V u)) (h4 : u ^ 4 ≤ C * Real.exp (V u)) :
    |adNum u (V u) (Real.exp (V u) - 1)| ≤
      (300 + 100 * C) * (1 + 1 / ε0) ^ 2 * u ^ 4 * Real.exp (V u) ^ 3 := by
  have hu0 : 0 < u := hε.trans_le hu
  have hv := hV.pos hu0
  have hv2 : V u ≤ 2 * u := by
    have := hV.div_le_two hu0; rw [div_le_iff₀ hu0] at this; linarith
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  set X := Real.exp (V u) with hXdef
  set q := X - 1 with hqdef
  set v := V u
  have hX1 : 1 ≤ X := Real.one_le_exp hv.le
  have hq0 : 0 ≤ q := by linarith
  have hqX : q ≤ X := by linarith
  have hC : 0 ≤ C := by
    have := h2.trans' (by positivity : (0 : ℝ) ≤ u ^ 2); nlinarith [Real.exp_pos v]
  have hq2 : q ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hq0 hqX 2
  have hq3 : q ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hq0 hqX 3
  have hvv : v ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have hX23 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX13 : X ≤ X ^ 3 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  -- the powers of `u` below `u⁴`, by `1 ≤ ui`
  have hu1i : u ≤ i * u ^ 2 := by nlinarith
  have hu3i : u ^ 3 ≤ i * u ^ 4 := by nlinarith [pow_pos hu0 3]
  have hu2i : u ^ 2 ≤ i ^ 2 * u ^ 4 := by
    have : 1 ≤ (u * i) ^ 2 := one_le_pow₀ hui
    nlinarith [pow_pos hu0 2]
  set a := u ^ 4 * X ^ 3 with ha
  have ha0 : 0 ≤ a := by positivity
  have m1 : q ^ 3 * u ^ 2 * v ^ 2 ≤ 4 * a := by
    calc q ^ 3 * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by gcongr
      _ = 4 * a := by ring
  have m2 : q ^ 3 * u ^ 2 * v ≤ 2 * (i * a) := by
    calc q ^ 3 * u ^ 2 * v ≤ X ^ 3 * u ^ 2 * (2 * u) := by gcongr
      _ = 2 * (u ^ 3 * X ^ 3) := by ring
      _ ≤ 2 * (i * u ^ 4 * X ^ 3) := by gcongr
      _ = 2 * (i * a) := by ring
  have m3 : q ^ 3 * u ^ 2 ≤ i ^ 2 * a := by
    calc q ^ 3 * u ^ 2 ≤ X ^ 3 * (i ^ 2 * u ^ 4) := by gcongr
      _ = i ^ 2 * a := by ring
  have m4 : q ^ 3 * v ^ 2 ≤ 4 * (i ^ 2 * a) := by
    calc q ^ 3 * v ^ 2 ≤ X ^ 3 * (4 * (i ^ 2 * u ^ 4)) := by gcongr; linarith
      _ = 4 * (i ^ 2 * a) := by ring
  have m5 : q ^ 2 * u ^ 4 * v ^ 2 ≤ 4 * (C * a) := by
    calc q ^ 2 * u ^ 4 * v ^ 2 ≤ X ^ 2 * u ^ 4 * (4 * u ^ 2) := by gcongr
      _ ≤ X ^ 2 * u ^ 4 * (4 * (C * X)) := by gcongr
      _ = 4 * (C * a) := by ring
  have m6 : q ^ 2 * u ^ 4 * v ≤ 2 * (C * (i * a)) := by
    calc q ^ 2 * u ^ 4 * v ≤ X ^ 2 * u ^ 4 * (2 * (i * u ^ 2)) := by gcongr; linarith
      _ ≤ X ^ 2 * u ^ 4 * (2 * (i * (C * X))) := by gcongr
      _ = 2 * (C * (i * a)) := by ring
  have m7 : q ^ 2 * u ^ 4 ≤ a := by
    calc q ^ 2 * u ^ 4 ≤ X ^ 3 * u ^ 4 := by gcongr; exact hq2.trans hX23
      _ = a := by ring
  have m8 : q ^ 2 * u ^ 2 * v ^ 2 ≤ 4 * a := by
    calc q ^ 2 * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by
          gcongr; exact hq2.trans hX23
      _ = 4 * a := by ring
  have m9 : q ^ 2 * u ^ 2 * v ≤ 2 * (i * a) := by
    calc q ^ 2 * u ^ 2 * v ≤ X ^ 3 * u ^ 2 * (2 * u) := by gcongr; exact hq2.trans hX23
      _ = 2 * (u ^ 3 * X ^ 3) := by ring
      _ ≤ 2 * (i * u ^ 4 * X ^ 3) := by gcongr
      _ = 2 * (i * a) := by ring
  have m10 : q ^ 2 * v ^ 2 ≤ 4 * (i ^ 2 * a) := by
    calc q ^ 2 * v ^ 2 ≤ X ^ 3 * (4 * (i ^ 2 * u ^ 4)) := by
          gcongr
          · exact hq2.trans hX23
          · linarith
      _ = 4 * (i ^ 2 * a) := by ring
  have m11 : q * u ^ 6 * v ≤ 2 * (C * a) := by
    calc q * u ^ 6 * v ≤ X * u ^ 6 * (2 * u) := by gcongr
      _ = 2 * (u ^ 4 * (u ^ 3 * X)) := by ring
      _ ≤ 2 * (u ^ 4 * (C * X * X)) := by gcongr
      _ ≤ 2 * (C * a) := by
          have : C * X * X ≤ C * X ^ 3 := by nlinarith
          rw [ha]; nlinarith
  have m12 : q * u ^ 6 ≤ C * a := by
    calc q * u ^ 6 ≤ X * (u ^ 4 * u ^ 2) := by rw [← pow_add]; gcongr
      _ ≤ X * (u ^ 4 * (C * X)) := by gcongr
      _ = C * (u ^ 4 * X ^ 2) := by ring
      _ ≤ C * a := by rw [ha]; gcongr
  have m13 : q * u ^ 4 * v ^ 2 ≤ 4 * (C * a) := by
    calc q * u ^ 4 * v ^ 2 ≤ X * u ^ 4 * (4 * u ^ 2) := by gcongr
      _ ≤ X * u ^ 4 * (4 * (C * X)) := by gcongr
      _ = 4 * (C * (u ^ 4 * X ^ 2)) := by ring
      _ ≤ 4 * (C * a) := by rw [ha]; gcongr
  have m14 : q * u ^ 4 * v ≤ 2 * (C * (i * a)) := by
    calc q * u ^ 4 * v ≤ X * u ^ 4 * (2 * (i * u ^ 2)) := by gcongr; linarith
      _ ≤ X * u ^ 4 * (2 * (i * (C * X))) := by gcongr
      _ = 2 * (C * (i * (u ^ 4 * X ^ 2))) := by ring
      _ ≤ 2 * (C * (i * a)) := by rw [ha]; gcongr
  have m15 : q * u ^ 2 * v ^ 2 ≤ 4 * a := by
    calc q * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by gcongr; exact hqX.trans hX13
      _ = 4 * a := by ring
  have m16 : u ^ 8 ≤ C * a := by
    calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ u ^ 4 * (C * X) := by gcongr
      _ ≤ u ^ 4 * (C * X ^ 3) := by gcongr
      _ = C * a := by ring
  have n1 : 0 ≤ q ^ 3 * u ^ 2 * v ^ 2 := by positivity
  have n2 : 0 ≤ q ^ 3 * u ^ 2 * v := by positivity
  have n3 : 0 ≤ q ^ 3 * u ^ 2 := by positivity
  have n4 : 0 ≤ q ^ 3 * v ^ 2 := by positivity
  have n5 : 0 ≤ q ^ 2 * u ^ 4 * v ^ 2 := by positivity
  have n6 : 0 ≤ q ^ 2 * u ^ 4 * v := by positivity
  have n7 : 0 ≤ q ^ 2 * u ^ 4 := by positivity
  have n8 : 0 ≤ q ^ 2 * u ^ 2 * v ^ 2 := by positivity
  have n9 : 0 ≤ q ^ 2 * u ^ 2 * v := by positivity
  have n10 : 0 ≤ q ^ 2 * v ^ 2 := by positivity
  have n11 : 0 ≤ q * u ^ 6 * v := by positivity
  have n12 : 0 ≤ q * u ^ 6 := by positivity
  have n13 : 0 ≤ q * u ^ 4 * v ^ 2 := by positivity
  have n14 : 0 ≤ q * u ^ 4 * v := by positivity
  have n15 : 0 ≤ q * u ^ 2 * v ^ 2 := by positivity
  have n16 : 0 ≤ u ^ 8 := by positivity
  have p1 : 0 ≤ i * a := by positivity
  have p2 : 0 ≤ i ^ 2 * a := by positivity
  have p3 : 0 ≤ C * a := by positivity
  have p4 : 0 ≤ C * (i * a) := by positivity
  have p5 : 0 ≤ C * (i ^ 2 * a) := by positivity
  have hfin : (300 + 100 * C) * (1 + i) ^ 2 * u ^ 4 * X ^ 3 =
      300 * a + 600 * (i * a) + 300 * (i ^ 2 * a) + 100 * (C * a) + 200 * (C * (i * a)) +
        100 * (C * (i ^ 2 * a)) := by rw [ha]; ring
  rw [hfin, adNum, abs_le]
  constructor <;> linarith

/-- **Canfield's (3.8) for `a''`**: for `ε0 > 0` there is `K` with `|a''| ≤ K u² e^{-v}` for
`u ≥ ε0`: `|a''| = |adNum|/(16u²E⁴)`, with `E ≥ c e^v` (`exists_mul_exp_le_den`) and
`abs_adNum_le_exp`. -/
theorem abs_ad2_le_exp {ε0 : ℝ} (hε : 0 < ε0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ε0 ≤ u →
    |ad2 V u| ≤ K * u ^ 2 * Real.exp (-V u) := by
  obtain ⟨c, hc, hcE⟩ := hV.exists_mul_exp_le_den hε
  obtain ⟨C2, hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C3, hC3⟩ := hV.pow_mul_exp_neg_le 3
  obtain ⟨C4, hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C := max (max C2 C3) (max C4 0) with hCdef
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  set L := (300 + 100 * C) * (1 + 1 / ε0) ^ 2
  have hL : 0 ≤ L := by positivity
  refine ⟨L / c ^ 4, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hX := Real.exp_pos (V u)
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have hk : ∀ k Ck, (∀ u, 0 < u → u ^ k * Real.exp (-V u) ≤ Ck) → Ck ≤ C →
      u ^ k ≤ C * Real.exp (V u) := fun k Ck h hCk ↦ by
    have := h u hu0
    calc u ^ k = u ^ k * Real.exp (-V u) * Real.exp (V u) := by rw [mul_assoc, hP, mul_one]
      _ ≤ C * Real.exp (V u) := by gcongr; exact this.trans hCk
  have h2 := hk 2 C2 hC2 ((le_max_left _ _).trans (le_max_left _ _))
  have h3 := hk 3 C3 hC3 ((le_max_right _ _).trans (le_max_left _ _))
  have h4 := hk 4 C4 hC4 ((le_max_left _ _).trans (le_max_right _ _))
  have hN := hV.abs_adNum_le_exp hε hu h2 h3 h4
  have hE := hV.den_pos hu0
  have hE4 : (c * Real.exp (V u)) ^ 4 ≤ den V u ^ 4 := pow_le_pow_left₀ (by positivity) (hcE u hu) 4
  rw [ad2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * u ^ 2 * den V u ^ 4),
    div_le_iff₀ (by positivity), Real.exp_neg]
  calc |adNum u (V u) (Real.exp (V u) - 1)| ≤ L * u ^ 4 * Real.exp (V u) ^ 3 := hN
    _ ≤ 16 * (L * u ^ 4 * Real.exp (V u) ^ 3) := by
        have : 0 ≤ L * u ^ 4 * Real.exp (V u) ^ 3 := by positivity
        linarith
    _ = L / c ^ 4 * u ^ 2 * (Real.exp (V u))⁻¹ * (16 * u ^ 2 * (c * Real.exp (V u)) ^ 4) := by
        field_simp
    _ ≤ L / c ^ 4 * u ^ 2 * (Real.exp (V u))⁻¹ * (16 * u ^ 2 * den V u ^ 4) := by gcongr

/-! ### `e^{-v}` along the intervals of Taylor's formula -/

/-- `e^{-v(t)} ≤ e^{4(u - t)} e^{-v(u)}` for `0 < t ≤ u`: `v' ≤ 2v/u ≤ 4`, so that
`v(u) - v(t) ≤ 4(u - t)`. -/
lemma exp_neg_le_of_ge {t : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    Real.exp (-V t) ≤ Real.exp (4 * (u - t)) * Real.exp (-V u) := by
  have hpos : ∀ x ∈ Icc t u, 0 < x := fun x hx ↦ ht.trans_le hx.1
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t u) (f := V) (C := 4)
    (fun x hx ↦ (hV.continuousAt (hpos x hx)).continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hV.hasDerivAt_vd (ht.trans hx.1)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := ht.trans hx.1
      rw [(hV.hasDerivAt_vd hx0).deriv]
      refine (hV.vd_le hx0).trans ?_
      have := hV.div_le_two hx0
      rw [mul_div_assoc]; linarith)
    t ⟨le_rfl, htu⟩ u ⟨htu, le_rfl⟩ htu
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-! ### Comment 13: small `u` -/

/-- **Canfield's Comment 13** (Step 13): with the bounds (3.6), `g'' = -2/u + O(u)`,
`g''' = 2/u² + O(1)`, `a' = O(u³)`, `a'' = O(u²)`, there is `K`, depending on `ε0`, such that for
`0 < u ≤ ε0`, `0 < s ≤ u/100` and `us ≤ 1/2`, `|log T1 - (-v + s A1)| ≤ K u² s²` and
`|log T2 - (-g' + s A2)| ≤ K s²/u²`: Canfield's `T1 = e^{-v}(1 + A1/√m + O(u²/m))` and
`T2 = e^{-g'}(1 + A2/√m + O(u^{-2}/m))`, uniformly for `u ≤ ε0`, with `s = 1/√m`. -/
theorem comment13 (ε0 : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u s : ℝ, 0 < u → u ≤ ε0 → 0 < s →
    s ≤ u / 100 → u * s ≤ 1 / 2 →
    |L1 V u s - (-V u + s * A1 V u)| ≤ K * u ^ 2 * s ^ 2 ∧
      |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ K / u ^ 2 * s ^ 2 := by
  obtain ⟨Ka, hKa0, hKa⟩ := hV.abs_ad_le_small
  -- (3.6) for `g''` and `g'''` as bounds
  have hg2 : ∀ w, 0 < w → |gd2 V w| ≤ 2 / w + 12 * w := fun w hw ↦ by
    have h := hV.abs_gd2_add_le hw
    have : |gd2 V w| ≤ |gd2 V w + 2 / w| + |2 / w| := by
      simpa using abs_sub (gd2 V w + 2 / w) (2 / w)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / w)] at this
    linarith
  have hg3 : ∀ w, 0 < w → |gd3 V w| ≤ 2 / w ^ 2 + 1356 := fun w hw ↦ by
    have h := hV.abs_gd3_sub_le hw
    have : |gd3 V w| ≤ |gd3 V w - 2 / w ^ 2| + |2 / w ^ 2| := by
      have := abs_add_le (gd3 V w - 2 / w ^ 2) (2 / w ^ 2)
      rwa [sub_add_cancel] at this
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / w ^ 2)] at this
    linarith
  -- `u² ≤ B` for `u ≤ ε0`
  set B := ε0 ^ 2 + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg ε0]
  refine ⟨10 + 1356 * B + (5 * Ka + 44556) * B ^ 2, by positivity,
    fun u s hu hue hs hsu hx ↦ ⟨?_, ?_⟩⟩
  · have ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ 4 * Ka * u ^ 2 := fun t ht ↦ by
      have ht0 : 0 < t := hu.trans_le ht.1
      refine (hKa t ht0).2.trans ?_
      have : t ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
      nlinarith
    have hM3 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
        |Phi3 V u ρ| ≤ 32 * u ^ 3 * (2 / u ^ 2 + 1356) + 48 * u ^ 2 * (2 / u + 24 * u) :=
      fun ρ hρ ↦ by
        have hρ0 : 0 < ρ := by linarith [hρ.1]
        have hw : u ≤ u / ρ := by rw [le_div_iff₀ hρ0]; nlinarith [hρ.2]
        have hw2 : u / ρ ≤ 2 * u := by rw [div_le_iff₀ hρ0]; nlinarith [hρ.1]
        have hw0 : 0 < u / ρ := hu.trans_le hw
        refine abs_Phi3_le_of_bounds hu hρ.1 ((hg2 _ hw0).trans ?_) ((hg3 _ hw0).trans ?_)
        · have : 2 / (u / ρ) ≤ 2 / u := by gcongr
          linarith
        · have : 2 / (u / ρ) ^ 2 ≤ 2 / u ^ 2 := by gcongr
          linarith
    have h := hV.abs_L1_sub_le hu hs hx (hKa u hu).1 ha2 hM3 (hg2 u hu)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have e : 2 * u ^ 2 + Ka * u ^ 3 * u ^ 3 + 4 * Ka * u ^ 2 * u ^ 4 +
        (32 * u ^ 3 * (2 / u ^ 2 + 1356) + 48 * u ^ 2 * (2 / u + 24 * u) + 2 * u +
          u ^ 2 * (2 / u + 12 * u)) * u ^ 3 =
        2 * u ^ 2 + (5 * Ka + 44556) * u ^ 6 + 164 * u ^ 4 := by
      field_simp; ring
    rw [e]
    have hu2' : u ^ 2 ≤ B := by rw [hB]; nlinarith
    have h4 : u ^ 4 ≤ B * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu2' (sq_nonneg u); nlinarith
    have h6 : u ^ 6 ≤ B ^ 2 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
      have := mul_le_mul_of_nonneg_right hu2' (by positivity : (0 : ℝ) ≤ B * u ^ 2)
      nlinarith
    have hKa' : 0 ≤ 5 * Ka + 44556 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 hKa', pow_pos hu 2]
  · have hsu2 : 2 * s ≤ u := by linarith
    have hmem : ∀ t ∈ Icc (u - s) u, u / 2 ≤ t := fun t ht ↦ by linarith [ht.1]
    have h := hV.abs_L2_sub_le hs hsu2 (Mg3 := 8 / u ^ 2 + 1356) (Ma2 := Ka * u ^ 2)
      (fun t ht ↦ by
        have ht0 : 0 < t := by linarith [hmem t ht]
        refine (hg3 t ht0).trans ?_
        have : 2 / t ^ 2 ≤ 8 / u ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hmem t ht]
        linarith)
      (fun t ht ↦ by
        have ht0 : 0 < t := by linarith [hmem t ht]
        refine (hKa t ht0).2.trans ?_
        gcongr
        exact ht.2)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have hu2' : u ^ 2 ≤ B := by rw [hB]; nlinarith
    have h4 : u ^ 4 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg u) hu2' 2; rwa [← pow_mul] at this
    have e : 8 / u ^ 2 + 1356 + Ka * u ^ 2 = (8 + 1356 * u ^ 2 + Ka * u ^ 4) / u ^ 2 := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hKa0, pow_pos hu 2]

/-! ### Comment 17: large `u` -/

/-- **Canfield's Comment 17** (Step 17): with the bounds (3.8), `g'', g''' = O(e^{-v})`,
`a', a'' = O(u² e^{-v})` for `u ≥ ε0`, there is `K`, depending on `ε0`, such that for `u ≥ ε0`,
`0 < s ≤ u/100` and `s (1 + u)⁶ ≤ 1/100`, `|log T1 - (-v + s A1)| ≤ K u⁴ s²` and
`|log T2 - (-g' + s A2)| ≤ K u² e^{-v} s²`: Canfield's `T1 = e^{-v}(1 + A1/√m + O(u⁴/m))` and
`T2 = e^{-g'}(1 + A2/√m + O(u² e^{-v}/m))`, uniformly for `u ≥ ε0`. Along the intervals of
Taylor's formula, `e^{-v(t)} ≤ e^{-v(u)}` for `t ≥ u` and `e^{-v(t)} ≤ 3 e^{-v(u)}` for
`u - s ≤ t ≤ u` (Canfield: "`v(ξ) = v(u) + o(1)`"), where `t ≥ u/2 ≥ ε0/2`, so that (3.8) for
`u ≥ ε0/2` applies there. -/
theorem comment17 {ε0 : ℝ} (hε : 0 < ε0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u s : ℝ, ε0 ≤ u → 0 < s →
    s ≤ u / 100 → s * (1 + u) ^ 6 ≤ 1 / 100 →
    |L1 V u s - (-V u + s * A1 V u)| ≤ K * u ^ 4 * s ^ 2 ∧
      |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ K * u ^ 2 * Real.exp (-V u) * s ^ 2 := by
  obtain ⟨Kg2, hKg20, hKg2⟩ := hV.abs_gd2_le_exp hε
  obtain ⟨Kg3, hKg30, hKg3⟩ := hV.abs_gd3_le_exp hε
  obtain ⟨Ka1, hKa10, hKa1⟩ := hV.abs_ad1_le_exp_of_le hε
  obtain ⟨Kb, hKb0, hKb⟩ := hV.abs_ad2_le_exp hε
  obtain ⟨Kg3', hKg30', hKg3'⟩ := hV.abs_gd3_le_exp (half_pos hε)
  obtain ⟨Kb', hKb0', hKb'⟩ := hV.abs_ad2_le_exp (half_pos hε)
  obtain ⟨C1', hC1⟩ := hV.pow_mul_exp_neg_le 1
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  set C1 := max C1' 0
  set C2 := max C2' 0
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hC20 : 0 ≤ C2 := le_max_right _ _
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  set K1 := 2 * i ^ 2 + 2 + (Ka1 + 49 * Kg2) * C1 + (4 * Kb + 32 * Kg3) * C2
  set K2 := 3 * Kg3' * i ^ 2 + 3 * Kb'
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2, by positivity, fun u s hu hs hsu hs6 ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  have hui2 : 1 ≤ i ^ 2 * u ^ 2 := by
    have : 1 ≤ (u * i) ^ 2 := one_le_pow₀ hui
    nlinarith
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  constructor
  · have hup : u ≤ (1 + u) ^ 6 := (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have hx : u * s ≤ 1 / 2 := by nlinarith
    have ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ 4 * Kb * u ^ 2 * e := fun t ht ↦ by
      refine (hKb t (hu.trans ht.1)).trans ?_
      have h1 : t ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
      have h2 := hV.exp_neg_le_of_le hu0 ht.1
      calc Kb * t ^ 2 * Real.exp (-V t) ≤ Kb * (2 * u) ^ 2 * e := by gcongr
        _ = 4 * Kb * u ^ 2 * e := by ring
    have hM3 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, |Phi3 V u ρ| ≤ (32 * Kg3 * u ^ 3 + 48 * Kg2 * u ^ 2) * e :=
      fun ρ hρ ↦ by
        have hρ0 : 0 < ρ := by linarith [hρ.1]
        have hw : u ≤ u / ρ := by rw [le_div_iff₀ hρ0]; nlinarith [hρ.2]
        have hwe : ε0 ≤ u / ρ := hu.trans hw
        have hev := hV.exp_neg_le_of_le hu0 hw
        have h := abs_Phi3_le_of_bounds (B2 := Kg2 * e) (B3 := Kg3 * e) hu0 hρ.1
          ((hKg2 _ hwe).trans (by gcongr)) ((hKg3 _ hwe).trans (by gcongr))
        refine h.trans_eq ?_
        ring
    have h := hV.abs_L1_sub_le hu0 hs hx (hKa1 u hu) ha2 hM3 (hKg2 u hu)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have k1 : u * e ≤ C1 := by
      have := hC1 u hu0; rw [pow_one] at this; exact this.trans (le_max_left _ _)
    have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu0).trans (le_max_left _ _)
    have e1 : 2 * u ^ 2 + Ka1 * u ^ 2 * e * u ^ 3 + 4 * Kb * u ^ 2 * e * u ^ 4 +
        ((32 * Kg3 * u ^ 3 + 48 * Kg2 * u ^ 2) * e + 2 * u + u ^ 2 * (Kg2 * e)) * u ^ 3 =
        2 * u ^ 2 + 2 * u ^ 4 + (Ka1 + 49 * Kg2) * (u ^ 4 * (u * e)) +
          (4 * Kb + 32 * Kg3) * (u ^ 4 * (u ^ 2 * e)) := by ring
    rw [e1]
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have t0 : u ^ 2 ≤ i ^ 2 * u ^ 4 := by nlinarith [pow_pos hu0 2]
    have t1 : u ^ 4 * (u * e) ≤ C1 * u ^ 4 := by nlinarith
    have t2 : u ^ 4 * (u ^ 2 * e) ≤ C2 * u ^ 4 := by nlinarith
    have t3 : 0 ≤ Ka1 + 49 * Kg2 := by positivity
    have t4 : 0 ≤ 4 * Kb + 32 * Kg3 := by positivity
    have t5 : K1 * u ^ 4 ≤ (K1 + K2) * u ^ 4 := by nlinarith
    have e2 : K1 * u ^ 4 = 2 * (i ^ 2 * u ^ 4) + 2 * u ^ 4 + (Ka1 + 49 * Kg2) * (C1 * u ^ 4) +
        (4 * Kb + 32 * Kg3) * (C2 * u ^ 4) := by ring
    nlinarith [mul_le_mul_of_nonneg_left t1 t3, mul_le_mul_of_nonneg_left t2 t4]
  · have hs1 : s ≤ 1 / 100 := by
      have : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have hsu2 : 2 * s ≤ u := by linarith
    have hmem : ∀ t ∈ Icc (u - s) u, ε0 / 2 ≤ t ∧ Real.exp (-V t) ≤ 3 * e := fun t ht ↦ by
      have ht2 : ε0 / 2 ≤ t := by linarith [ht.1]
      refine ⟨ht2, (hV.exp_neg_le_of_ge (by linarith) ht.2).trans ?_⟩
      gcongr
      calc Real.exp (4 * (u - t)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [ht.1])
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h := hV.abs_L2_sub_le hs hsu2 (Mg3 := 3 * Kg3' * e) (Ma2 := 3 * Kb' * u ^ 2 * e)
      (fun t ht ↦ by
        obtain ⟨ht1, hte⟩ := hmem t ht
        refine (hKg3' t ht1).trans ?_
        calc Kg3' * Real.exp (-V t) ≤ Kg3' * (3 * e) := by gcongr
          _ = 3 * Kg3' * e := by ring)
      (fun t ht ↦ by
        obtain ⟨ht1, hte⟩ := hmem t ht
        refine (hKb' t ht1).trans ?_
        have htu : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) ht.2 2
        calc Kb' * t ^ 2 * Real.exp (-V t) ≤ Kb' * u ^ 2 * (3 * e) := by gcongr
          _ = 3 * Kb' * u ^ 2 * e := by ring)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have t1 : 3 * Kg3' * e ≤ 3 * Kg3' * i ^ 2 * (u ^ 2 * e) := by
      have := mul_le_mul_of_nonneg_left hui2 (by positivity : (0 : ℝ) ≤ 3 * Kg3' * e)
      nlinarith
    have t2 : K2 * (u ^ 2 * e) ≤ (K1 + K2) * (u ^ 2 * e) := by
      have : 0 ≤ u ^ 2 * e := by positivity
      nlinarith
    have e2 : K2 * (u ^ 2 * e) = 3 * Kg3' * i ^ 2 * (u ^ 2 * e) + 3 * Kb' * u ^ 2 * e := by ring
    have e3 : (K1 + K2) * u ^ 2 * e = (K1 + K2) * (u ^ 2 * e) := by ring
    rw [e3]
    linarith

/-! ### Steps 14 and 18 -/

/-- The algebra of Steps 14 and 18: from `|log T1 - (-v + s A1)| ≤ R1` and
`|log T2 - (-g' + s A2)| ≤ R2`, Step 12 (`|-log(1 - x) - x| ≤ 2x²` at `x = us` and `x = s/u`) and
`|e^y - 1 - y| ≤ y²` give the product expansion with remainder
`e^{-v}(2c1² + 3E1) + e^{-g'}(2c2² + 3E2)`, `c1 = s(A1 + βu)`, `c2 = s(A2 - α/u)`,
`E1 = R1 + 2(us)²`, `E2 = R2 + 2(s/u)²`; the linear terms `s(e^{-v} A1 + e^{-g'} A2)` cancel by
(2.2), and `e^{-v} + e^{-g'} = 1` (2.1). -/
lemma abs_T_sub_le {u s α β R1 R2 : ℝ} (hu : 0 < u) (hs : 0 < s) (hx : u * s ≤ 1 / 2)
    (hsu : s / u ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h1 : |L1 V u s - (-V u + s * A1 V u)| ≤ R1) (h2 : |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ R2)
    (hy1 : |s * (A1 V u + β * u)| + (R1 + 2 * (u * s) ^ 2) ≤ 1)
    (hy2 : |s * (A2 V u - α / u)| + (R2 + 2 * (s / u) ^ 2) ≤ 1) :
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
      α * (1 - Real.exp (-V u)) * (s / u)| ≤
      Real.exp (-V u) * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (R1 + 2 * (u * s) ^ 2)) +
      (1 - Real.exp (-V u)) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * (R2 + 2 * (s / u) ^ 2)) := by
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  set y1 := L1 V u s - β * Real.log (1 - u * s) + V u with hy1def
  set y2 := L2 V u s + α * Real.log (1 - s / u) + gd1 V u with hy2def
  set c1 := s * (A1 V u + β * u) with hc1def
  set c2 := s * (A2 V u - α / u) with hc2def
  have hR10 : 0 ≤ R1 := (abs_nonneg _).trans h1
  have hR20 : 0 ≤ R2 := (abs_nonneg _).trans h2
  have hlog1 := abs_neg_log_one_sub_sub_le (mul_pos hu hs).le hx
  have hlog2 := abs_neg_log_one_sub_sub_le (_root_.div_pos hs hu).le hsu
  have k1 : |y1 - c1| ≤ R1 + 2 * (u * s) ^ 2 := by
    have e1 : y1 - c1 = (L1 V u s - (-V u + s * A1 V u)) +
        β * (-Real.log (1 - u * s) - u * s) := by rw [hy1def, hc1def]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (_root_.add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg hβ0]
    exact (mul_le_mul hβ1 hlog1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have k2 : |y2 - c2| ≤ R2 + 2 * (s / u) ^ 2 := by
    have e2 : y2 - c2 = (L2 V u s - (-gd1 V u + s * A2 V u)) -
        α * (-Real.log (1 - s / u) - s / u) := by
      rw [hy2def, hc2def]; field_simp; ring
    rw [e2]
    refine (abs_sub _ _).trans (_root_.add_le_add h2 ?_)
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul hα1 hlog2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hy1' : |y1| ≤ 1 := by have := abs_sub_abs_le_abs_sub y1 c1; linarith
  have hy2' : |y2| ≤ 1 := by have := abs_sub_abs_le_abs_sub y2 c2; linarith
  have hE1 : R1 + 2 * (u * s) ^ 2 ≤ 1 := by linarith [abs_nonneg c1]
  have hE2 : R2 + 2 * (s / u) ^ 2 ≤ 1 := by linarith [abs_nonneg c2]
  have key := abs_mul_exp_add_le he0.le he1 k1 k2 hy1' hy2' hE1 hE2
  have hexp1 : Real.exp (L1 V u s - β * Real.log (1 - u * s)) = e * Real.exp y1 := by
    rw [he, ← Real.exp_add]; congr 1; rw [hy1def]; ring
  have hexp2 : Real.exp (L2 V u s + α * Real.log (1 - s / u)) = (1 - e) * Real.exp y2 := by
    rw [he, ← hV.exp_neg_gd1 hu, ← Real.exp_add]; congr 1; rw [hy2def]; ring
  have hlin : e * c1 + (1 - e) * c2 = β * e * (u * s) - α * (1 - e) * (s / u) := by
    have h22 := hV.exp_neg_mul_A1_add hu
    rw [← he] at h22
    have e3 : e * c1 + (1 - e) * c2 =
        s * (e * A1 V u + (1 - e) * A2 V u) + (β * e * (u * s) - α * (1 - e) * (s / u)) := by
      rw [hc1def, hc2def]; ring
    rw [e3, h22, mul_zero, zero_add]
  rw [hexp1, hexp2]
  calc _ = |e * Real.exp y1 + (1 - e) * Real.exp y2 - 1 - (e * c1 + (1 - e) * c2)| := by
        rw [hlin]; congr 1; ring
    _ ≤ _ := key

/-- `A1 = O(u)` for `0 < u ≤ ε0` (Canfield, Comment 14): `A1 = -uv/4 + u⁴g''/8 + u²a'/2 + u`, with
`v ≤ u²`, (3.6) for `g''` and `a'`, and `u² ≤ ε0² + 1`. -/
lemma abs_A1_add_le_small (ε0 : ℝ) : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ u β : ℝ, 0 < u → u ≤ ε0 → 0 ≤ β →
    β ≤ 1 → |A1 V u + β * u| ≤ CA * u := by
  obtain ⟨Ka, hKa0, hKa⟩ := hV.abs_ad_le_small
  set B := ε0 ^ 2 + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [sq_nonneg ε0]
  have hBB : B ≤ B ^ 2 := by nlinarith
  refine ⟨2 + B + 2 * B ^ 2 + Ka * B ^ 2, by positivity, fun u β hu hue hβ0 hβ1 ↦ ?_⟩
  have hu2B : u ^ 2 ≤ B := by
    have := pow_le_pow_left₀ hu.le hue 2; rw [hB]; linarith
  have hu3 : u ^ 3 ≤ B * u := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * B := by gcongr
      _ = B * u := by ring
  have hu5 : u ^ 5 ≤ B ^ 2 * u := by
    have hu4 : u ^ 4 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg u) hu2B 2; rwa [← pow_mul] at this
    calc u ^ 5 = u * u ^ 4 := by ring
      _ ≤ u * B ^ 2 := by gcongr
      _ = B ^ 2 * u := by ring
  have hg : |gd2 V u| ≤ 2 / u + 12 * u := by
    have h := hV.abs_gd2_add_le hu
    have : |gd2 V u| ≤ |gd2 V u + 2 / u| + |2 / u| := by
      simpa using abs_sub (gd2 V u + 2 / u) (2 / u)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / u)] at this
    linarith
  have ha := (hKa u hu).1
  have hvu := hV.le_sq hu
  have hv := hV.pos hu
  have t1 : |u * V u / 4| ≤ B * u := by
    rw [abs_of_pos (by positivity)]
    have : u * V u ≤ u * u ^ 2 := by gcongr
    have e : u * u ^ 2 = u ^ 3 := by ring
    have : 0 ≤ B * u := by positivity
    linarith
  have t2 : |u ^ 4 * gd2 V u / 8| ≤ 2 * B ^ 2 * u := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4), abs_of_pos (by norm_num :
      (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
    have hBu := mul_le_mul_of_nonneg_right hBB hu.le
    have hB2u : 0 ≤ B ^ 2 * u := by positivity
    calc u ^ 4 * |gd2 V u| ≤ u ^ 4 * (2 / u + 12 * u) := by gcongr
      _ = 2 * u ^ 3 + 12 * u ^ 5 := by field_simp
      _ ≤ 2 * (B * u) + 12 * (B ^ 2 * u) := by gcongr
      _ ≤ 2 * B ^ 2 * u * 8 := by linarith
  have t3 : |u ^ 2 * ad1 V u / 2| ≤ Ka * B ^ 2 * u := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2), abs_two,
      div_le_iff₀ (by norm_num)]
    have : 0 ≤ Ka * B ^ 2 * u := by positivity
    calc u ^ 2 * |ad1 V u| ≤ u ^ 2 * (Ka * u ^ 3) := by gcongr
      _ = Ka * u ^ 5 := by ring
      _ ≤ Ka * (B ^ 2 * u) := by gcongr
      _ ≤ Ka * B ^ 2 * u * 2 := by linarith
  have t4 : |β * u| ≤ u := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_of_pos hu]; exact mul_le_of_le_one_left hu.le hβ1
  calc |A1 V u + β * u| = |-(u * V u / 4) + u ^ 4 * gd2 V u / 8 + u ^ 2 * ad1 V u / 2 + u +
        β * u| := by simp only [A1]
    _ ≤ |u * V u / 4| + |u ^ 4 * gd2 V u / 8| + |u ^ 2 * ad1 V u / 2| + |u| + |β * u| := by
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        rw [abs_neg]
    _ ≤ B * u + 2 * B ^ 2 * u + Ka * B ^ 2 * u + u + u := by rw [abs_of_pos hu]; linarith
    _ = (2 + B + 2 * B ^ 2 + Ka * B ^ 2) * u := by ring

/-- `A2 = O(1/u)` for `0 < u ≤ ε0` (Canfield, Comment 14): `A2 = g''/2 - a'`, with (3.6) for `g''`
and `a'` and `u² ≤ ε0² + 1`; and `α/u ≤ 1/u`. -/
lemma abs_A2_sub_le_small (ε0 : ℝ) : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ u α : ℝ, 0 < u → u ≤ ε0 → 0 ≤ α →
    α ≤ 1 → |A2 V u - α / u| ≤ CB / u := by
  obtain ⟨Ka, hKa0, hKa⟩ := hV.abs_ad_le_small
  set B := ε0 ^ 2 + 1 with hB
  refine ⟨2 + 6 * B + Ka * B ^ 2, by positivity, fun u α hu hue hα0 hα1 ↦ ?_⟩
  have hu2B : u ^ 2 ≤ B := by
    have := pow_le_pow_left₀ hu.le hue 2; rw [hB]; linarith
  have hu4 : u ^ 4 ≤ B ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg u) hu2B 2; rwa [← pow_mul] at this
  have hg : |gd2 V u| ≤ 2 / u + 12 * u := by
    have h := hV.abs_gd2_add_le hu
    have : |gd2 V u| ≤ |gd2 V u + 2 / u| + |2 / u| := by
      simpa using abs_sub (gd2 V u + 2 / u) (2 / u)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / u)] at this
    linarith
  have ha := (hKa u hu).1
  have t1 : |gd2 V u / 2| ≤ (1 + 6 * B) / u := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    calc |gd2 V u| ≤ 2 / u + 12 * u := hg
      _ = (2 + 12 * u ^ 2) / u := by field_simp
      _ ≤ (2 + 12 * B) / u := by gcongr
      _ = (1 + 6 * B) / u * 2 := by ring
  have t2 : |ad1 V u| ≤ Ka * B ^ 2 / u := by
    refine ha.trans ?_
    rw [le_div_iff₀ hu]
    calc Ka * u ^ 3 * u = Ka * u ^ 4 := by ring
      _ ≤ Ka * B ^ 2 := by gcongr
  have t3 : |α / u| ≤ 1 / u := by
    rw [abs_div, abs_of_nonneg hα0, abs_of_pos hu]; gcongr
  calc |A2 V u - α / u| ≤ |gd2 V u / 2| + |ad1 V u| + |α / u| := by
        simp only [A2]
        exact (abs_sub _ _).trans (_root_.add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (1 + 6 * B) / u + Ka * B ^ 2 / u + 1 / u := by linarith
    _ = (2 + 6 * B + Ka * B ^ 2) / u := by ring

/-- **Canfield's Step 14**, for `0 < u ≤ ε0`: with Comment 13, `A1 = O(u)`, `A2 = O(1/u)` (from
(3.6)) and `e^{-g'} = 1 - e^{-v} ≤ u²`, there are `K` and `D ≥ 100`, depending on `ε0`, such that,
for `0 < s ≤ u/D` and `0 ≤ α, β ≤ 1`,
`T1 (1 - us)^{-β} + T2 (1 - s/u)^α = 1 + β e^{-v} us - α e^{-g'} s/u + O(K s²)`. -/
theorem T_core_small (ε0 : ℝ) : ∃ K : ℝ, ∃ D : ℕ, 100 ≤ D ∧ ∀ u s α β : ℝ, 0 < u → u ≤ ε0 →
    0 < s → s ≤ u / D → 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
      α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hV.comment13 ε0
  obtain ⟨CA, hCA, hA1'⟩ := hV.abs_A1_add_le_small ε0
  obtain ⟨CB, hCB, hA2'⟩ := hV.abs_A2_sub_le_small ε0
  -- `u² ≤ B` for `u ≤ ε0`
  set B := ε0 ^ 2 + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [sq_nonneg ε0]
  obtain ⟨D, hD⟩ := exists_nat_ge (100 + 2 * B + 2 * (CA * B) + 2 * ((K + 2) * B ^ 2) + 2 * CB +
    2 * (K + 2))
  have hCAB : 0 ≤ CA * B := by positivity
  have hKB : 0 ≤ (K + 2) * B ^ 2 := by positivity
  have hD100 : (100 : ℝ) ≤ D := by linarith
  refine ⟨B * (2 * CA ^ 2 + 3 * (K + 2)) + (2 * CB ^ 2 + 3 * (K + 2)), D,
    by exact_mod_cast hD100, fun u s α β hu hue hs hsD hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hD0 : (0 : ℝ) < D := by linarith
  have hu2B : u ^ 2 ≤ B := by
    have := pow_le_pow_left₀ hu.le hue 2; rw [hB]; linarith
  have hsD' : s / u ≤ 1 / D := by rw [div_le_iff₀ hu]; rwa [div_mul_eq_mul_div, one_mul]
  have hsu100 : s ≤ u / 100 := hsD.trans (div_le_div_of_nonneg_left hu.le (by norm_num) hD100)
  have hus : u * s ≤ B * (1 / D) := by
    calc u * s ≤ u * (u / D) := by gcongr
      _ = u ^ 2 / D := by ring
      _ ≤ B / D := by gcongr
      _ = B * (1 / D) := by ring
  have hD1 : 1 / (D : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hD100
  have hBD : B * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hx : u * s ≤ 1 / 2 := hus.trans hBD
  have hsu : s / u ≤ 1 / 2 := by linarith
  obtain ⟨h1, h2⟩ := hK u s hu hue hs hsu100 hx
  have hD2 : (1 / (D : ℝ)) ^ 2 ≤ 1 / D := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hA1 := hA1' u β hu hue hβ0 hβ1
  have hA2 := hA2' u α hu hue hα0 hα1
  -- the remainders
  have hR1 : K * u ^ 2 * s ^ 2 + 2 * (u * s) ^ 2 = (K + 2) * (u * s) ^ 2 := by ring
  have hR2 : K / u ^ 2 * s ^ 2 + 2 * (s / u) ^ 2 = (K + 2) * (s / u) ^ 2 := by
    field_simp
  have hc1 : |s * (A1 V u + β * u)| ≤ CA * (u * s) := by
    rw [abs_mul, abs_of_pos hs]
    calc s * |A1 V u + β * u| ≤ s * (CA * u) := by gcongr
      _ = CA * (u * s) := by ring
  have hc2 : |s * (A2 V u - α / u)| ≤ CB * (s / u) := by
    rw [abs_mul, abs_of_pos hs]
    calc s * |A2 V u - α / u| ≤ s * (CB / u) := by gcongr
      _ = CB * (s / u) := by ring
  have hus2 : (u * s) ^ 2 ≤ B ^ 2 * (1 / D) := by
    have : (u * s) ^ 2 ≤ (B * (1 / D)) ^ 2 := pow_le_pow_left₀ (by positivity) hus 2
    calc (u * s) ^ 2 ≤ (B * (1 / D)) ^ 2 := this
      _ = B ^ 2 * (1 / D) ^ 2 := by ring
      _ ≤ B ^ 2 * (1 / D) := by gcongr
  have hsu2 : (s / u) ^ 2 ≤ 1 / D := (pow_le_pow_left₀ (by positivity) hsD' 2).trans hD2
  have hKD1 : (K + 2) * B ^ 2 * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hKD2 : (K + 2) * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hCAD : CA * B * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hCBD : CB * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hy1 : |s * (A1 V u + β * u)| + (K * u ^ 2 * s ^ 2 + 2 * (u * s) ^ 2) ≤ 1 := by
    rw [hR1]
    have k1 : CA * (u * s) ≤ CA * (B * (1 / D)) := mul_le_mul_of_nonneg_left hus hCA
    have k2 : (K + 2) * (u * s) ^ 2 ≤ (K + 2) * (B ^ 2 * (1 / D)) :=
      mul_le_mul_of_nonneg_left hus2 (by linarith)
    have e1 : CA * (B * (1 / (D : ℝ))) = CA * B * (1 / D) := by ring
    have e2 : (K + 2) * (B ^ 2 * (1 / (D : ℝ))) = (K + 2) * B ^ 2 * (1 / D) := by ring
    linarith
  have hy2 : |s * (A2 V u - α / u)| + (K / u ^ 2 * s ^ 2 + 2 * (s / u) ^ 2) ≤ 1 := by
    rw [hR2]
    have k1 : CB * (s / u) ≤ CB * (1 / D) := mul_le_mul_of_nonneg_left hsD' hCB
    have k2 : (K + 2) * (s / u) ^ 2 ≤ (K + 2) * (1 / D) :=
      mul_le_mul_of_nonneg_left hsu2 (by linarith)
    linarith
  refine (hV.abs_T_sub_le hu hs hx hsu hα0 hα1 hβ0 hβ1 h1 h2 hy1 hy2).trans ?_
  rw [hR1, hR2]
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have h1e : 1 - e ≤ u ^ 2 := hV.one_sub_exp_neg_le hu
  have c1s : (s * (A1 V u + β * u)) ^ 2 ≤ CA ^ 2 * u ^ 2 * s ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [sq_abs] at this
    calc _ ≤ (CA * (u * s)) ^ 2 := this
      _ = CA ^ 2 * u ^ 2 * s ^ 2 := by ring
  have c2s : (s * (A2 V u - α / u)) ^ 2 ≤ CB ^ 2 * s ^ 2 / u ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc2 2
    rw [sq_abs] at this
    calc _ ≤ (CB * (s / u)) ^ 2 := this
      _ = CB ^ 2 * s ^ 2 / u ^ 2 := by ring
  have b1 : e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * ((K + 2) * (u * s) ^ 2)) ≤
      B * (2 * CA ^ 2 + 3 * (K + 2)) * s ^ 2 := by
    calc e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * ((K + 2) * (u * s) ^ 2))
        ≤ 1 * (2 * (CA ^ 2 * u ^ 2 * s ^ 2) + 3 * ((K + 2) * (u * s) ^ 2)) := by
          gcongr
      _ = (2 * CA ^ 2 + 3 * (K + 2)) * u ^ 2 * s ^ 2 := by ring
      _ ≤ (2 * CA ^ 2 + 3 * (K + 2)) * B * s ^ 2 := by gcongr
      _ = B * (2 * CA ^ 2 + 3 * (K + 2)) * s ^ 2 := by ring
  have b2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2)) ≤
      (2 * CB ^ 2 + 3 * (K + 2)) * s ^ 2 := by
    have hpos : 0 ≤ 2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2) := by positivity
    calc (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2))
        ≤ u ^ 2 * (2 * (CB ^ 2 * s ^ 2 / u ^ 2) + 3 * ((K + 2) * (s / u) ^ 2)) := by
          gcongr
      _ = (2 * CB ^ 2 + 3 * (K + 2)) * s ^ 2 := by field_simp
  linarith

/-- `A1 = O(u²)` for `u ≥ ε0` (Canfield, Comment 18): `A1 = -uv/4 + u⁴g''/8 + u²a'/2 + u`, with
`v ≤ 2u`, (3.8), `u^k e^{-v}` bounded and `1 ≤ u/ε0`. -/
lemma abs_A1_add_le_large {ε0 : ℝ} (hε : 0 < ε0) : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ u β : ℝ, ε0 ≤ u →
    0 ≤ β → β ≤ 1 → |A1 V u + β * u| ≤ CA * u ^ 2 := by
  obtain ⟨Kg2, hKg20, hKg2⟩ := hV.abs_gd2_le_exp hε
  obtain ⟨Ka1, hKa10, hKa1⟩ := hV.abs_ad1_le_exp_of_le hε
  obtain ⟨C4', hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C4 := max C4' 0
  have hC40 : 0 ≤ C4 := le_max_right _ _
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  refine ⟨1 + (Kg2 + Ka1) * C4 * i ^ 2 + 2 * i, by positivity, fun u β hu hβ0 hβ1 ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  have hui2 : 1 ≤ i ^ 2 * u ^ 2 := by
    have : 1 ≤ (u * i) ^ 2 := one_le_pow₀ hui
    nlinarith
  set e := Real.exp (-V u) with he
  have k4 : u ^ 4 * e ≤ C4 := (hC4 u hu0).trans (le_max_left _ _)
  have hg := hKg2 u hu
  have ha := hKa1 u hu
  have hv := hV.pos hu0
  have hv2 : V u ≤ 2 * u := by
    have := hV.div_le_two hu0; rw [div_le_iff₀ hu0] at this; linarith
  have t1 : |u * V u / 4| ≤ u ^ 2 / 2 := by
    rw [abs_of_pos (by positivity)]; nlinarith
  have t2 : |u ^ 4 * gd2 V u / 8| ≤ Kg2 * C4 * i ^ 2 * u ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4), abs_of_pos (by norm_num :
      (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
    calc u ^ 4 * |gd2 V u| ≤ u ^ 4 * (Kg2 * e) := by gcongr
      _ = Kg2 * (u ^ 4 * e) := by ring
      _ ≤ Kg2 * C4 := by gcongr
      _ ≤ Kg2 * C4 * (i ^ 2 * u ^ 2) := le_mul_of_one_le_right (by positivity) hui2
      _ ≤ Kg2 * C4 * i ^ 2 * u ^ 2 * 8 := by
          have : 0 ≤ Kg2 * C4 * i ^ 2 * u ^ 2 := by positivity
          nlinarith
  have t3 : |u ^ 2 * ad1 V u / 2| ≤ Ka1 * C4 * i ^ 2 * u ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2), abs_two,
      div_le_iff₀ (by norm_num)]
    calc u ^ 2 * |ad1 V u| ≤ u ^ 2 * (Ka1 * u ^ 2 * e) := by gcongr
      _ = Ka1 * (u ^ 4 * e) := by ring
      _ ≤ Ka1 * C4 := by gcongr
      _ ≤ Ka1 * C4 * (i ^ 2 * u ^ 2) := le_mul_of_one_le_right (by positivity) hui2
      _ ≤ Ka1 * C4 * i ^ 2 * u ^ 2 * 2 := by
          have : 0 ≤ Ka1 * C4 * i ^ 2 * u ^ 2 := by positivity
          nlinarith
  have t4 : |u| + |β * u| ≤ 2 * i * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_of_pos hu0]
    have : u ≤ i * u ^ 2 := by nlinarith
    nlinarith
  calc |A1 V u + β * u| = |-(u * V u / 4) + u ^ 4 * gd2 V u / 8 + u ^ 2 * ad1 V u / 2 + u +
        β * u| := by simp only [A1]
    _ ≤ |u * V u / 4| + |u ^ 4 * gd2 V u / 8| + |u ^ 2 * ad1 V u / 2| + |u| + |β * u| := by
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        rw [abs_neg]
    _ ≤ u ^ 2 / 2 + Kg2 * C4 * i ^ 2 * u ^ 2 + Ka1 * C4 * i ^ 2 * u ^ 2 + 2 * i * u ^ 2 := by
        linarith
    _ ≤ (1 + (Kg2 + Ka1) * C4 * i ^ 2 + 2 * i) * u ^ 2 := by nlinarith [sq_nonneg u]

/-- `A2 - α/u = O(1)` for `u ≥ ε0`: Canfield's `A2 = O(u² e^{-v})` (Comment 18), from
`A2 = g''/2 - a'`, (3.8) and `1 ≤ u/ε0`; then `u² e^{-v}` is bounded and `α/u ≤ 1/ε0`. -/
lemma abs_A2_sub_le_large {ε0 : ℝ} (hε : 0 < ε0) : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ u α : ℝ, ε0 ≤ u →
    0 ≤ α → α ≤ 1 → |A2 V u - α / u| ≤ CB := by
  obtain ⟨Kg2, hKg20, hKg2⟩ := hV.abs_gd2_le_exp hε
  obtain ⟨Ka1, hKa10, hKa1⟩ := hV.abs_ad1_le_exp_of_le hε
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  set C2 := max C2' 0
  have hC20 : 0 ≤ C2 := le_max_right _ _
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  refine ⟨(Kg2 * i ^ 2 + Ka1) * C2 + i, by positivity, fun u α hu hα0 hα1 ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  have hui2 : 1 ≤ i ^ 2 * u ^ 2 := by
    have : 1 ≤ (u * i) ^ 2 := one_le_pow₀ hui
    nlinarith
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu0).trans (le_max_left _ _)
  have hA2 : |A2 V u| ≤ (Kg2 * i ^ 2 + Ka1) * (u ^ 2 * e) := by
    have hg := hKg2 u hu
    have ha := hKa1 u hu
    have t1 : |gd2 V u / 2| ≤ Kg2 * i ^ 2 * (u ^ 2 * e) := by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      calc |gd2 V u| ≤ Kg2 * e := hg
        _ ≤ Kg2 * e * (i ^ 2 * u ^ 2) := le_mul_of_one_le_right (by positivity) hui2
        _ ≤ Kg2 * i ^ 2 * (u ^ 2 * e) * 2 := by
            have : 0 ≤ Kg2 * i ^ 2 * (u ^ 2 * e) := by positivity
            nlinarith
    calc |A2 V u| ≤ |gd2 V u / 2| + |ad1 V u| := by simp only [A2]; exact abs_sub _ _
      _ ≤ Kg2 * i ^ 2 * (u ^ 2 * e) + Ka1 * u ^ 2 * e := by linarith
      _ = (Kg2 * i ^ 2 + Ka1) * (u ^ 2 * e) := by ring
  have t3 : |α / u| ≤ i := by
    rw [abs_div, abs_of_nonneg hα0, abs_of_pos hu0, div_le_iff₀ hu0]; nlinarith
  calc |A2 V u - α / u| ≤ |A2 V u| + |α / u| := abs_sub _ _
    _ ≤ (Kg2 * i ^ 2 + Ka1) * C2 + i := by
        have : (Kg2 * i ^ 2 + Ka1) * (u ^ 2 * e) ≤ (Kg2 * i ^ 2 + Ka1) * C2 := by gcongr
        linarith

/-- **Canfield's Step 18**, for `u ≥ ε0`: with Comment 17, `A1 = O(u²)`, `A2 = O(u² e^{-v})` and
`u^k e^{-v}` bounded, there are `K` and `D ≥ 100`, depending on `ε0`, such that, for
`0 < s ≤ u/D` with `s (1 + u)⁶ ≤ 1/D` and `0 ≤ α, β ≤ 1`,
`T1 (1 - us)^{-β} + T2 (1 - s/u)^α = 1 + β e^{-v} us - α e^{-g'} s/u + O(K s²)`. -/
theorem T_core_large {ε0 : ℝ} (hε : 0 < ε0) : ∃ K : ℝ, ∃ D : ℕ, 100 ≤ D ∧ ∀ u s α β : ℝ,
    ε0 ≤ u → 0 < s → s ≤ u / D → s * (1 + u) ^ 6 ≤ 1 / D → 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
      α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hV.comment17 hε
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C4', hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C2 := max C2' 0
  set C4 := max C4' 0
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have hC40 : 0 ≤ C4 := le_max_right _ _
  obtain ⟨CA, hCA, hA1'⟩ := hV.abs_A1_add_le_large hε
  obtain ⟨CB, hCB, hA2'⟩ := hV.abs_A2_sub_le_large hε
  set i := 1 / ε0 with hi
  have hi0 : 0 < i := by positivity
  obtain ⟨D, hD⟩ := exists_nat_ge (100 + CA + (K + 2) + CB + (K * C2 + 2 * i ^ 2))
  have hrest : 0 ≤ CA + (K + 2) + CB + (K * C2 + 2 * i ^ 2) := by positivity
  have hD100 : (100 : ℝ) ≤ D := by linarith
  have hKC : 0 ≤ K * C2 + 2 * i ^ 2 := by positivity
  refine ⟨(2 * CA ^ 2 + 3 * K) * C4 + 6 * C2 + (2 * CB ^ 2 + 3 * (K * C2 + 2 * i ^ 2)), D,
    by exact_mod_cast hD100, fun u s α β hu hs hsD hs6 hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hu0 : 0 < u := hε.trans_le hu
  have hui : 1 ≤ u * i := by rw [hi, mul_one_div, le_div_iff₀ hε]; linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hD1 : 1 / (D : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hD100
  have hsu100 : s ≤ u / 100 := hsD.trans (div_le_div_of_nonneg_left hu0.le (by norm_num) hD100)
  obtain ⟨h1, h2⟩ := hK u s hu hs hsu100 (hs6.trans hD1)
  have h6 : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith)
  have hup : u ≤ (1 + u) ^ 6 := (le_add_of_nonneg_left zero_le_one).trans
    ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
  have hu6 : u ^ 2 ≤ (1 + u) ^ 6 :=
    (pow_le_pow_left₀ hu0.le (by linarith : u ≤ 1 + u) 2).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsD1 : s ≤ 1 / D := by nlinarith
  have hus2 : u ^ 2 * s ≤ 1 / D := by nlinarith
  have hus1 : u * s ≤ 1 / D := by nlinarith
  have hx : u * s ≤ 1 / 2 := by linarith
  have hsu' : s / u ≤ 1 / D := by rw [div_le_iff₀ hu0]; rwa [div_mul_eq_mul_div, one_mul]
  have hsu : s / u ≤ 1 / 2 := by linarith
  have hsi : s / u ≤ i * s := by
    rw [div_le_iff₀ hu0]; nlinarith
  have hD2 : (1 / (D : ℝ)) ^ 2 ≤ 1 / D := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu0).le)
  have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu0).trans (le_max_left _ _)
  have k4 : u ^ 4 * e ≤ C4 := (hC4 u hu0).trans (le_max_left _ _)
  have hA1 := hA1' u β hu hβ0 hβ1
  have hA2 := hA2' u α hu hα0 hα1
  -- the remainders
  have hc1 : |s * (A1 V u + β * u)| ≤ CA * (u ^ 2 * s) := by
    rw [abs_mul, abs_of_pos hs]
    calc s * |A1 V u + β * u| ≤ s * (CA * u ^ 2) := by gcongr
      _ = CA * (u ^ 2 * s) := by ring
  have hc2 : |s * (A2 V u - α / u)| ≤ CB * s := by
    rw [abs_mul, abs_of_pos hs, mul_comm]; gcongr
  have hsq1 : (u ^ 2 * s) ^ 2 ≤ 1 / D := (pow_le_pow_left₀ (by positivity) hus2 2).trans hD2
  have hsq2 : (u * s) ^ 2 ≤ 1 / D := (pow_le_pow_left₀ (by positivity) hus1 2).trans hD2
  have hsq3 : s ^ 2 ≤ 1 / D := (pow_le_pow_left₀ hs.le hsD1 2).trans hD2
  have hsq4 : (s / u) ^ 2 ≤ i ^ 2 * s ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsi 2
    calc (s / u) ^ 2 ≤ (i * s) ^ 2 := this
      _ = i ^ 2 * s ^ 2 := by ring
  have hE2 : K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2 ≤ (K * C2 + 2 * i ^ 2) * s ^ 2 := by
    have h1 : K * u ^ 2 * e * s ^ 2 ≤ K * C2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left k2 hK0
      have h4 := mul_le_mul_of_nonneg_right this (sq_nonneg s)
      calc K * u ^ 2 * e * s ^ 2 = K * (u ^ 2 * e) * s ^ 2 := by ring
        _ ≤ K * C2 * s ^ 2 := h4
    have h3 : (K * C2 + 2 * i ^ 2) * s ^ 2 = K * C2 * s ^ 2 + 2 * (i ^ 2 * s ^ 2) := by ring
    linarith
  have hKD1 : (K + 2) * (1 / (D : ℝ)) + CA * (1 / (D : ℝ)) ≤ 1 := by
    rw [mul_one_div, mul_one_div, ← add_div, div_le_one hD0]; linarith
  have hKD2 : (K * C2 + 2 * i ^ 2) * (1 / (D : ℝ)) + CB * (1 / (D : ℝ)) ≤ 1 := by
    rw [mul_one_div, mul_one_div, ← add_div, div_le_one hD0]; linarith
  have hy1 : |s * (A1 V u + β * u)| + (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2) ≤ 1 := by
    have k1 : CA * (u ^ 2 * s) ≤ CA * (1 / D) := mul_le_mul_of_nonneg_left hus2 hCA
    have k3 : K * (u ^ 2 * s) ^ 2 ≤ K * (1 / D) := mul_le_mul_of_nonneg_left hsq1 hK0
    have e1 : K * u ^ 4 * s ^ 2 = K * (u ^ 2 * s) ^ 2 := by ring
    have e2 : (K + 2) * (1 / (D : ℝ)) = K * (1 / D) + 2 * (1 / D) := by ring
    linarith
  have hy2 : |s * (A2 V u - α / u)| + (K * u ^ 2 * Real.exp (-V u) * s ^ 2 + 2 * (s / u) ^ 2) ≤
      1 := by
    have k1 : CB * s ≤ CB * (1 / D) := mul_le_mul_of_nonneg_left hsD1 hCB
    have k3 : (K * C2 + 2 * i ^ 2) * s ^ 2 ≤ (K * C2 + 2 * i ^ 2) * (1 / D) :=
      mul_le_mul_of_nonneg_left hsq3 (by positivity)
    rw [← he]
    linarith
  refine (hV.abs_T_sub_le hu0 hs hx hsu hα0 hα1 hβ0 hβ1 h1 h2 hy1 hy2).trans ?_
  rw [← he]
  have c1s : (s * (A1 V u + β * u)) ^ 2 ≤ CA ^ 2 * (u ^ 4 * s ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [sq_abs] at this
    calc _ ≤ (CA * (u ^ 2 * s)) ^ 2 := this
      _ = CA ^ 2 * (u ^ 4 * s ^ 2) := by ring
  have c2s : (s * (A2 V u - α / u)) ^ 2 ≤ CB ^ 2 * s ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc2 2
    rw [sq_abs] at this
    calc _ ≤ (CB * s) ^ 2 := this
      _ = CB ^ 2 * s ^ 2 := by ring
  have b1 : e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2)) ≤
      ((2 * CA ^ 2 + 3 * K) * C4 + 6 * C2) * s ^ 2 := by
    calc e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2))
        ≤ e * (2 * (CA ^ 2 * (u ^ 4 * s ^ 2)) + 3 * (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2)) := by
          gcongr
      _ = ((2 * CA ^ 2 + 3 * K) * (u ^ 4 * e) + 6 * (u ^ 2 * e)) * s ^ 2 := by ring
      _ ≤ ((2 * CA ^ 2 + 3 * K) * C4 + 6 * C2) * s ^ 2 := by gcongr
  have b2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 +
      3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2)) ≤
      (2 * CB ^ 2 + 3 * (K * C2 + 2 * i ^ 2)) * s ^ 2 := by
    have hpos : 0 ≤ 2 * (s * (A2 V u - α / u)) ^ 2 +
        3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2) := by positivity
    calc (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 +
          3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2))
        ≤ 1 * (2 * (CB ^ 2 * s ^ 2) + 3 * ((K * C2 + 2 * i ^ 2) * s ^ 2)) := by
          gcongr; linarith
      _ = (2 * CB ^ 2 + 3 * (K * C2 + 2 * i ^ 2)) * s ^ 2 := by ring
  linarith

/-- **Canfield's Steps 13, 14, 17 and 18**: for `ε0 > 0` there are `K` and `N` such that,
uniformly for `0 ≤ α, β ≤ 1` and `N ≤ n ≤ 25 √m log m`,
`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`, with
`e^{-g'} = 1 - e^{-v}`, `v = v(n/√m)`: Step 14 (`T_core_small`) for `u = n/√m ≤ ε0`, Step 18
(`T_core_large`) for `u ≥ ε0`, in the variables `m`, `n` by `T_expansion_of_core`. At
`α = β = 0` this is `T1 + T2 = 1 + O(1/m)`. -/
theorem T_expansion {ε0 : ℝ} (hε : 0 < ε0) : ∃ K : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
    (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |T1 V m n * ((m : ℝ) / (m - n)) ^ β + T2 V m n * (((n : ℝ) - 1) / n) ^ α - 1 -
      β * Real.exp (-V (n / √(m : ℝ))) * (n / m) +
      α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n| ≤ K / m := by
  obtain ⟨K1, D1, hD1, h1⟩ := hV.T_core_small ε0
  obtain ⟨K2, D2, hD2, h2⟩ := hV.T_core_large hε
  have hD : 100 ≤ max D1 D2 := hD1.trans (le_max_left _ _)
  have hD1' : (D1 : ℝ) ≤ ((max D1 D2 : ℕ) : ℝ) := by exact_mod_cast le_max_left D1 D2
  have hD2' : (D2 : ℝ) ≤ ((max D1 D2 : ℕ) : ℝ) := by exact_mod_cast le_max_right D1 D2
  have hD10 : (0 : ℝ) < D1 := by
    have : (100 : ℝ) ≤ D1 := by exact_mod_cast hD1
    linarith
  have hD20 : (0 : ℝ) < D2 := by
    have : (100 : ℝ) ≤ D2 := by exact_mod_cast hD2
    linarith
  refine ⟨max K1 K2, hV.T_expansion_of_core (max D1 D2) hD
    fun u s α β hu hs hsD hs6 hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  rcases le_total u ε0 with hue | hue
  · refine (h1 u s α β hu hue hs (hsD.trans (div_le_div_of_nonneg_left hu.le hD10 hD1'))
      hα0 hα1 hβ0 hβ1).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h2 u s α β hue hs (hsD.trans (div_le_div_of_nonneg_left hu.le hD20 hD2'))
      (hs6.trans (one_div_le_one_div_of_le hD20 hD2')) hα0 hα1 hβ0 hβ1).trans ?_
    gcongr
    exact le_max_right _ _

end Nat.Szekeres.IsSolution
