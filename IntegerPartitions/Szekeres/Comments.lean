module

public import IntegerPartitions.Szekeres.Reversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Canfield's Comments 13 and 17: the expansions of `T1` and `T2` for small and large `u`

Canfield fills the ellipses of his expansions (3.1) and (3.2) of `T1` and `T2` by Taylor's formula
with remainder, separately for small `u` (Comment 13, with the estimates (3.6) of Comment 7) and
for large `u` (Comment 17, with the estimates (3.8)), and multiplies the results out with Step 12
in Steps 14 and 18. This module follows that division: Taylor's formula with remainder is applied
in the generic form of `Nat.Szekeres.IsSolution.abs_L1_sub_le` and
`Nat.Szekeres.IsSolution.abs_L2_sub_le`, with the bounds that each comment uses.

* (3.6): `g'' = -2/u + O(u)` and `g''' = 2/u² + O(1)`, from (3.4) and Comment 7's
  `v = u² - u⁴/4 + O(u⁶)` (`Nat.Szekeres.IsSolution.abs_gd2_add_le`,
  `Nat.Szekeres.IsSolution.abs_gd3_sub_le`); `a' = O(u³)` and `a'' = O(u²)`, from the Reversion
  Theorem near `u = 0` (`Nat.Szekeres.IsSolution.reversion_estimates`) and, for `u` bounded away
  from `0`, from `|a'| ≤ 4/u + 2` and `|a''| ≤ 306(1 + 1/u²)`
  (`Nat.Szekeres.IsSolution.abs_ad_le_small`).
* (3.8), for `u ≥ 1`: `g'', g''' = O(e^{-v})` and `a'' = O(u² e^{-v})`, from (3.4) with
  `v/u ≤ π/√6` and `e^v - 1 - u²/2 ≥ e^v/4`; `a' = O(u² e^{-v})` is
  `Nat.Szekeres.IsSolution.abs_ad1_le_exp`.
* Comment 13, for `u ≤ 2`: `log T1 = -v + A1/√m + O(u²/m)` and
  `log T2 = -g' + A2/√m + O(u^{-2}/m)` (`Nat.Szekeres.IsSolution.comment13`).
* Comment 17, for `u ≥ 2`: `log T1 = -v + A1/√m + O(u⁴/m)` and
  `log T2 = -g' + A2/√m + O(u² e^{-v}/m)` (`Nat.Szekeres.IsSolution.comment17`).
* Steps 14 and 18: the product expansion
  `T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`, with
  `A1 = O(u)`, `A2 = O(1/u)` and `e^{-g'} = O(u²)` for small `u`, and `A1 = O(u²)`,
  `A2 = O(u² e^{-v})` for large `u` (`Nat.Szekeres.IsSolution.T_expansion`).

Departure from the source: the expansions are split at `u = 2` rather than at Canfield's `ε0` of
Step 15, which depends on `α` and `β`. (3.6) holds uniformly for bounded `u` and (3.8) for `u`
bounded away from `0`, so either comment applies near `ε0`, and the product expansion that the
induction uses has the same form on both sides; Steps 15 and 19 themselves split at `ε0`
(`Nat.Szekeres.IsSolution.crucial_small`, `Nat.Szekeres.IsSolution.crucial_large`).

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

/-- For `u ≥ 1`, `e^v - 1 - u²/2 ≥ e^v/4`, as `v ≥ log 2`. -/
lemma exp_div_four_le_den (hu1 : 1 ≤ u) : Real.exp (V u) / 4 ≤ den V u := by
  have hu : 0 < u := one_pos.trans_le hu1
  have h1 := hV.half_le_den hu
  have hl2 : Real.log 2 ≤ V u :=
    (le_mul_of_one_le_right (Real.log_pos one_lt_two).le hu1).trans (hV.mul_le hu1)
  have hP2 : 2 ≤ Real.exp (V u) := by
    have := Real.exp_le_exp.2 hl2; rwa [Real.exp_log two_pos] at this
  linarith

/-- `v/u ≤ 2`, from `v ≤ (π/√6) u`. -/
lemma div_le_two (hu : 0 < u) : V u / u ≤ 2 := by
  rw [div_le_iff₀ hu]
  nlinarith [hV.le_mul hu, pi_div_sqrt_six_le_two]

/-- **Canfield's (3.8) for `g''`**: `|g''| ≤ 8 e^{-v}` for `u ≥ 1`. -/
lemma abs_gd2_le_exp (hu1 : 1 ≤ u) : |gd2 V u| ≤ 8 * Real.exp (-V u) := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hE := hV.den_pos hu
  have hE4 := hV.exp_div_four_le_den hu1
  have hv := hV.pos hu
  have hvu := hV.div_le_two hu
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  rw [gd2, abs_neg, abs_of_pos (_root_.div_pos hv (mul_pos hu hE)),
    show V u / (u * den V u) = V u / u / den V u by field_simp, div_le_iff₀ hE]
  calc V u / u ≤ 2 := hvu
    _ = 8 * Real.exp (-V u) * (Real.exp (V u) / 4) := by linear_combination (-2) * hP
    _ ≤ 8 * Real.exp (-V u) * den V u := by gcongr

/-- **Canfield's (3.8) for `g'''`**: `|g'''| ≤ 280 e^{-v}` for `u ≥ 1`: with `E ≥ e^v/4`,
`e^v v² (e^v - 1)/(u²E³) ≤ 4 e^{2v}/E³ ≤ 256 e^{-v}` and `3v/(2E²) ≤ 24 v e^{-2v} ≤ 24 e^{-v}`. -/
lemma abs_gd3_le_exp (hu1 : 1 ≤ u) : |gd3 V u| ≤ 280 * Real.exp (-V u) := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hE := hV.den_pos hu
  have hE4 := hV.exp_div_four_le_den hu1
  have hv := hV.pos hu
  have hvu := hV.div_le_two hu
  have hX := Real.exp_pos (V u)
  have hY := Real.exp_pos (-V u)
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have hvX : V u ≤ Real.exp (V u) := by linarith [Real.add_one_le_exp (V u)]
  set X := Real.exp (V u)
  set E := den V u
  have hq : X - 1 ≤ X := by linarith
  have hq0 : 0 ≤ X - 1 := by linarith [Real.one_lt_exp_iff.2 hv]
  have t1 : X * V u ^ 2 * (X - 1) / (u ^ 2 * E ^ 3) ≤ 256 * Real.exp (-V u) := by
    have hE3 : X ^ 3 / 64 ≤ E ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hE4 3; nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hvu2 : V u ^ 2 ≤ 4 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_right hvu hu.le
      rw [div_mul_cancel₀ _ hu.ne'] at this
      nlinarith [hv]
    calc X * V u ^ 2 * (X - 1) ≤ X * (4 * u ^ 2) * X := by gcongr
      _ = 256 * Real.exp (-V u) * (u ^ 2 * (X ^ 3 / 64)) := by
          linear_combination (-4 * u ^ 2 * X ^ 2) * hP
      _ ≤ 256 * Real.exp (-V u) * (u ^ 2 * E ^ 3) := by gcongr
  have t2 : 3 * V u / (2 * E ^ 2) ≤ 24 * Real.exp (-V u) := by
    have hE2 : X ^ 2 / 16 ≤ E ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hE4 2; nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc 3 * V u ≤ 3 * X := by gcongr
      _ = 24 * Real.exp (-V u) * (2 * (X ^ 2 / 16)) := by linear_combination (-3 * X) * hP
      _ ≤ 24 * Real.exp (-V u) * (2 * E ^ 2) := by gcongr
  have t1' : 0 ≤ X * V u ^ 2 * (X - 1) / (u ^ 2 * E ^ 3) := by positivity
  have t2' : 0 ≤ 3 * V u / (2 * E ^ 2) := by positivity
  rw [gd3, abs_le]
  constructor <;> linarith

/-- The numerator of `a''` for `u ≥ 1`: `|adNum(u, v, e^v - 1)| ≤ (300 + 100C) u⁴ e^{3v}` when
`u², u³, u⁴ ≤ C e^v`, as `v ≤ 2u`: each monomial `q^i u^j v^k` has `i ≤ 3`, and its excess over
`u⁴` is paid by the factors `e^v` missing from `e^{3v}`. -/
lemma abs_adNum_le_exp {C : ℝ} (hu1 : 1 ≤ u) (h2 : u ^ 2 ≤ C * Real.exp (V u))
    (h3 : u ^ 3 ≤ C * Real.exp (V u)) (h4 : u ^ 4 ≤ C * Real.exp (V u)) :
    |adNum u (V u) (Real.exp (V u) - 1)| ≤ (300 + 100 * C) * u ^ 4 * Real.exp (V u) ^ 3 := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hv := hV.pos hu
  have hv2 : V u ≤ 2 * u := by
    have := hV.div_le_two hu; rw [div_le_iff₀ hu] at this; linarith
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
  have hu24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu34 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have hX23 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX13 : X ≤ X ^ 3 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hP : 0 ≤ u ^ 4 * X ^ 3 := by positivity
  have hCP : 0 ≤ C * (u ^ 4 * X ^ 3) := by positivity
  have m1 : q ^ 3 * u ^ 2 * v ^ 2 ≤ 4 * (u ^ 4 * X ^ 3) := by
    calc q ^ 3 * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by gcongr
      _ = 4 * (u ^ 4 * X ^ 3) := by ring
  have m2 : q ^ 3 * u ^ 2 * v ≤ 2 * (u ^ 4 * X ^ 3) := by
    calc q ^ 3 * u ^ 2 * v ≤ X ^ 3 * u ^ 2 * (2 * u) := by gcongr
      _ = 2 * (u ^ 3 * X ^ 3) := by ring
      _ ≤ 2 * (u ^ 4 * X ^ 3) := by gcongr
  have m3 : q ^ 3 * u ^ 2 ≤ u ^ 4 * X ^ 3 := by
    calc q ^ 3 * u ^ 2 ≤ X ^ 3 * u ^ 4 := by gcongr
      _ = u ^ 4 * X ^ 3 := by ring
  have m4 : q ^ 3 * v ^ 2 ≤ 4 * (u ^ 4 * X ^ 3) := by
    calc q ^ 3 * v ^ 2 ≤ X ^ 3 * (4 * u ^ 4) := by gcongr; linarith
      _ = 4 * (u ^ 4 * X ^ 3) := by ring
  have m5 : q ^ 2 * u ^ 4 * v ^ 2 ≤ 4 * (C * (u ^ 4 * X ^ 3)) := by
    calc q ^ 2 * u ^ 4 * v ^ 2 ≤ X ^ 2 * u ^ 4 * (4 * u ^ 2) := by gcongr
      _ ≤ X ^ 2 * u ^ 4 * (4 * (C * X)) := by gcongr
      _ = 4 * (C * (u ^ 4 * X ^ 3)) := by ring
  have m6 : q ^ 2 * u ^ 4 * v ≤ 2 * (C * (u ^ 4 * X ^ 3)) := by
    calc q ^ 2 * u ^ 4 * v ≤ X ^ 2 * u ^ 4 * (2 * u ^ 2) := by
          gcongr; nlinarith
      _ ≤ X ^ 2 * u ^ 4 * (2 * (C * X)) := by gcongr
      _ = 2 * (C * (u ^ 4 * X ^ 3)) := by ring
  have m7 : q ^ 2 * u ^ 4 ≤ u ^ 4 * X ^ 3 := by
    calc q ^ 2 * u ^ 4 ≤ X ^ 3 * u ^ 4 := by gcongr; exact hq2.trans hX23
      _ = u ^ 4 * X ^ 3 := by ring
  have m8 : q ^ 2 * u ^ 2 * v ^ 2 ≤ 4 * (u ^ 4 * X ^ 3) := by
    calc q ^ 2 * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by
          gcongr; exact hq2.trans hX23
      _ = 4 * (u ^ 4 * X ^ 3) := by ring
  have m9 : q ^ 2 * u ^ 2 * v ≤ 2 * (u ^ 4 * X ^ 3) := by
    calc q ^ 2 * u ^ 2 * v ≤ X ^ 3 * u ^ 2 * (2 * u) := by gcongr; exact hq2.trans hX23
      _ = 2 * (u ^ 3 * X ^ 3) := by ring
      _ ≤ 2 * (u ^ 4 * X ^ 3) := by gcongr
  have m10 : q ^ 2 * v ^ 2 ≤ 4 * (u ^ 4 * X ^ 3) := by
    calc q ^ 2 * v ^ 2 ≤ X ^ 3 * (4 * u ^ 4) := by
          gcongr
          · exact hq2.trans hX23
          · linarith
      _ = 4 * (u ^ 4 * X ^ 3) := by ring
  have m11 : q * u ^ 6 * v ≤ 2 * (C * (u ^ 4 * X ^ 3)) := by
    calc q * u ^ 6 * v ≤ X * u ^ 6 * (2 * u) := by gcongr
      _ = 2 * (u ^ 4 * (u ^ 3 * X)) := by ring
      _ ≤ 2 * (u ^ 4 * (C * X * X)) := by gcongr
      _ ≤ 2 * (C * (u ^ 4 * X ^ 3)) := by
          have : C * X * X ≤ C * X ^ 3 := by nlinarith
          nlinarith
  have m12 : q * u ^ 6 ≤ C * (u ^ 4 * X ^ 3) := by
    calc q * u ^ 6 ≤ X * (u ^ 4 * u ^ 2) := by rw [← pow_add]; gcongr
      _ ≤ X * (u ^ 4 * (C * X)) := by gcongr
      _ = C * (u ^ 4 * X ^ 2) := by ring
      _ ≤ C * (u ^ 4 * X ^ 3) := by gcongr
  have m13 : q * u ^ 4 * v ^ 2 ≤ 4 * (C * (u ^ 4 * X ^ 3)) := by
    calc q * u ^ 4 * v ^ 2 ≤ X * u ^ 4 * (4 * u ^ 2) := by gcongr
      _ ≤ X * u ^ 4 * (4 * (C * X)) := by gcongr
      _ = 4 * (C * (u ^ 4 * X ^ 2)) := by ring
      _ ≤ 4 * (C * (u ^ 4 * X ^ 3)) := by gcongr
  have m14 : q * u ^ 4 * v ≤ 2 * (C * (u ^ 4 * X ^ 3)) := by
    calc q * u ^ 4 * v ≤ X * u ^ 4 * (2 * u ^ 2) := by gcongr; nlinarith
      _ ≤ X * u ^ 4 * (2 * (C * X)) := by gcongr
      _ = 2 * (C * (u ^ 4 * X ^ 2)) := by ring
      _ ≤ 2 * (C * (u ^ 4 * X ^ 3)) := by gcongr
  have m15 : q * u ^ 2 * v ^ 2 ≤ 4 * (u ^ 4 * X ^ 3) := by
    calc q * u ^ 2 * v ^ 2 ≤ X ^ 3 * u ^ 2 * (4 * u ^ 2) := by gcongr; exact hqX.trans hX13
      _ = 4 * (u ^ 4 * X ^ 3) := by ring
  have m16 : u ^ 8 ≤ C * (u ^ 4 * X ^ 3) := by
    calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ u ^ 4 * (C * X) := by gcongr
      _ ≤ u ^ 4 * (C * X ^ 3) := by gcongr
      _ = C * (u ^ 4 * X ^ 3) := by ring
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
  have hfin : (300 + 100 * C) * u ^ 4 * X ^ 3 =
      300 * (u ^ 4 * X ^ 3) + 100 * (C * (u ^ 4 * X ^ 3)) := by ring
  rw [hfin, adNum, abs_le]
  constructor <;> linarith

/-- **Canfield's (3.8) for `a''`**: there is `K` with `|a''| ≤ K u² e^{-v}` for `u ≥ 1`: with
`E ≥ e^v/4`, `|a''| = |adNum|/(16u²E⁴) ≤ 16 (300 + 100C) u² e^{-v}` (`abs_adNum_le_exp`). -/
theorem abs_ad2_le_exp : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 1 ≤ u →
    |ad2 V u| ≤ K * u ^ 2 * Real.exp (-V u) := by
  obtain ⟨C2, hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C3, hC3⟩ := hV.pow_mul_exp_neg_le 3
  obtain ⟨C4, hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C := max (max C2 C3) (max C4 0) with hCdef
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨16 * (300 + 100 * C), by positivity, fun u hu1 ↦ ?_⟩
  have hu : 0 < u := one_pos.trans_le hu1
  have hX := Real.exp_pos (V u)
  have hP : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  have hk : ∀ k Ck, (∀ u, 0 < u → u ^ k * Real.exp (-V u) ≤ Ck) → Ck ≤ C →
      u ^ k ≤ C * Real.exp (V u) := fun k Ck h hCk ↦ by
    have := h u hu
    calc u ^ k = u ^ k * Real.exp (-V u) * Real.exp (V u) := by rw [mul_assoc, hP, mul_one]
      _ ≤ C * Real.exp (V u) := by gcongr; exact this.trans hCk
  have h2 := hk 2 C2 hC2 ((le_max_left _ _).trans (le_max_left _ _))
  have h3 := hk 3 C3 hC3 ((le_max_right _ _).trans (le_max_left _ _))
  have h4 := hk 4 C4 hC4 ((le_max_left _ _).trans (le_max_right _ _))
  have hN := hV.abs_adNum_le_exp hu1 h2 h3 h4
  have hE := hV.den_pos hu
  have hE4 := hV.exp_div_four_le_den hu1
  have hE44 : Real.exp (V u) ^ 4 / 256 ≤ den V u ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hE4 4; nlinarith
  rw [ad2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * u ^ 2 * den V u ^ 4),
    div_le_iff₀ (by positivity)]
  calc |adNum u (V u) (Real.exp (V u) - 1)| ≤ (300 + 100 * C) * u ^ 4 * Real.exp (V u) ^ 3 := hN
    _ = 16 * (300 + 100 * C) * u ^ 2 * Real.exp (-V u) *
          (16 * u ^ 2 * (Real.exp (V u) ^ 4 / 256)) := by
        linear_combination (-(300 + 100 * C) * u ^ 4 * Real.exp (V u) ^ 3) * hP
    _ ≤ 16 * (300 + 100 * C) * u ^ 2 * Real.exp (-V u) * (16 * u ^ 2 * den V u ^ 4) := by
        gcongr

/-! ### `e^{-v}` along the intervals of Taylor's formula -/

/-- `e^{-v(t)} ≤ e^{-v(u)}` for `0 < u ≤ t`, as `v` increases. -/
lemma exp_neg_le_of_le {t : ℝ} (hu : 0 < u) (hut : u ≤ t) :
    Real.exp (-V t) ≤ Real.exp (-V u) :=
  Real.exp_le_exp.2 (neg_le_neg (hV.strictMonoOn.monotoneOn hu (hu.trans_le hut) hut))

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
`g''' = 2/u² + O(1)`, `a' = O(u³)`, `a'' = O(u²)`, there is `K` such that for `0 < u ≤ 2` and
`0 < s ≤ u/100`, `|log T1 - (-v + s A1)| ≤ K u² s²` and `|log T2 - (-g' + s A2)| ≤ K s²/u²`:
Canfield's `T1 = e^{-v}(1 + A1/√m + O(u²/m))` and `T2 = e^{-g'}(1 + A2/√m + O(u^{-2}/m))`, with
`s = 1/√m`. -/
theorem comment13 : ∃ K : ℝ, 0 ≤ K ∧ ∀ u s : ℝ, 0 < u → u ≤ 2 → 0 < s → s ≤ u / 100 →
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
  refine ⟨713554 + 80 * Ka, by positivity, fun u s hu hu2 hs hsu ↦ ⟨?_, ?_⟩⟩
  · have hx : u * s ≤ 1 / 2 := by nlinarith
    have ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ 4 * Ka * u ^ 2 := fun t ht ↦ by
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
    have hu2' : u ^ 2 ≤ 4 := by nlinarith
    have h4 : u ^ 4 ≤ 4 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu2' (sq_nonneg u); nlinarith
    have h6 : u ^ 6 ≤ 16 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg u); nlinarith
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
    have h4 : u ^ 4 ≤ 16 := by
      have := pow_le_pow_left₀ hu.le hu2 4; norm_num at this; linarith
    have hu2' : u ^ 2 ≤ 4 := by nlinarith
    have e : 8 / u ^ 2 + 1356 + Ka * u ^ 2 = (8 + 1356 * u ^ 2 + Ka * u ^ 4) / u ^ 2 := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [pow_pos hu 2]

/-! ### Comment 17: large `u` -/

/-- **Canfield's Comment 17** (Step 17): with the bounds (3.8), `g'', g''' = O(e^{-v})`,
`a', a'' = O(u² e^{-v})`, there is `K` such that for `u ≥ 2`, `0 < s ≤ u/100` and
`s (1 + u)⁶ ≤ 1/100`, `|log T1 - (-v + s A1)| ≤ K u⁴ s²` and
`|log T2 - (-g' + s A2)| ≤ K u² e^{-v} s²`: Canfield's `T1 = e^{-v}(1 + A1/√m + O(u⁴/m))` and
`T2 = e^{-g'}(1 + A2/√m + O(u² e^{-v}/m))`. Along the intervals of Taylor's formula,
`e^{-v(t)} ≤ e^{-v(u)}` for `t ≥ u` and `e^{-v(t)} ≤ 3 e^{-v(u)}` for `u - s ≤ t ≤ u` (Canfield:
"`v(ξ) = v(u) + o(1)`"). -/
theorem comment17 : ∃ K : ℝ, 0 ≤ K ∧ ∀ u s : ℝ, 2 ≤ u → 0 < s → s ≤ u / 100 →
    s * (1 + u) ^ 6 ≤ 1 / 100 →
    |L1 V u s - (-V u + s * A1 V u)| ≤ K * u ^ 4 * s ^ 2 ∧
      |L2 V u s - (-gd1 V u + s * A2 V u)| ≤ K * u ^ 2 * Real.exp (-V u) * s ^ 2 := by
  obtain ⟨Kb, hKb0, hKb⟩ := hV.abs_ad2_le_exp
  obtain ⟨C1', hC1⟩ := hV.pow_mul_exp_neg_le 1
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  set C1 := max C1' 0
  set C2 := max C2' 0
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hC20 : 0 ≤ C2 := le_max_right _ _
  set K1 := 413 + 402 * C1 + (4 * Kb + 8960) * C2
  set K2 := 210 + 3 * Kb
  refine ⟨K1 + K2, by positivity, fun u s hu2 hs hsu hs6 ↦ ⟨?_, ?_⟩⟩
  · have hu : 0 < u := by linarith
    have hu1 : 1 ≤ u := by linarith
    have hup : u ≤ (1 + u) ^ 6 := (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one (1 + u)).symm.le.trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have hx : u * s ≤ 1 / 2 := by nlinarith
    set e := Real.exp (-V u) with he
    have he0 : 0 < e := Real.exp_pos _
    have ha2 : ∀ t ∈ Icc u (2 * u), |ad2 V t| ≤ 4 * Kb * u ^ 2 * e := fun t ht ↦ by
      have ht1 : 1 ≤ t := hu1.trans ht.1
      refine (hKb t ht1).trans ?_
      have h1 : t ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by linarith) ht.2 2
      have h2 := hV.exp_neg_le_of_le hu ht.1
      calc Kb * t ^ 2 * Real.exp (-V t) ≤ Kb * (2 * u) ^ 2 * e := by gcongr
        _ = 4 * Kb * u ^ 2 * e := by ring
    have hM3 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, |Phi3 V u ρ| ≤ (8960 * u ^ 3 + 384 * u ^ 2) * e :=
      fun ρ hρ ↦ by
        have hρ0 : 0 < ρ := by linarith [hρ.1]
        have hw : u ≤ u / ρ := by rw [le_div_iff₀ hρ0]; nlinarith [hρ.2]
        have hw1 : 1 ≤ u / ρ := hu1.trans hw
        have h := abs_Phi3_le_of_bounds (B2 := 8 * e) (B3 := 280 * e) hu hρ.1
          ((hV.abs_gd2_le_exp hw1).trans (by gcongr; exact hV.exp_neg_le_of_le hu hw))
          ((hV.abs_gd3_le_exp hw1).trans (by gcongr; exact hV.exp_neg_le_of_le hu hw))
        refine h.trans_eq ?_
        rw [he]; ring
    have h := hV.abs_L1_sub_le hu hs hx ((hV.abs_ad1_le_exp hu1).trans_eq rfl) ha2 hM3
      (hV.abs_gd2_le_exp hu1)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have k1 : u * e ≤ C1 := by
      have := hC1 u hu; rw [pow_one] at this; exact this.trans (le_max_left _ _)
    have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu).trans (le_max_left _ _)
    have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
    have hu24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
    have hu34 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have e1 : 2 * u ^ 2 + 10 * (1 + u ^ 2) * e * u ^ 3 + 4 * Kb * u ^ 2 * e * u ^ 4 +
        ((8960 * u ^ 3 + 384 * u ^ 2) * e + 2 * u + u ^ 2 * (8 * e)) * u ^ 3 =
        2 * u ^ 2 + 2 * u ^ 4 + 10 * (u ^ 3 * e) + 402 * (u ^ 4 * (u * e)) +
          (4 * Kb + 8960) * (u ^ 4 * (u ^ 2 * e)) := by ring
    rw [e1]
    have t1 : u ^ 3 * e ≤ u ^ 4 := by nlinarith [pow_pos hu 3]
    have t2 : u ^ 4 * (u * e) ≤ C1 * u ^ 4 := by nlinarith
    have t3 : u ^ 4 * (u ^ 2 * e) ≤ C2 * u ^ 4 := by nlinarith
    have t4 : 0 ≤ 4 * Kb + 8960 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left t3 t4]
  · have hu : 0 < u := by linarith
    have hu1 : 1 ≤ u := by linarith
    have hs1 : s ≤ 1 / 100 := by
      have : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have hsu2 : 2 * s ≤ u := by linarith
    set e := Real.exp (-V u) with he
    have hmem : ∀ t ∈ Icc (u - s) u, 1 ≤ t ∧ Real.exp (-V t) ≤ 3 * e := fun t ht ↦ by
      have ht1 : 1 ≤ t := by linarith [ht.1]
      refine ⟨ht1, (hV.exp_neg_le_of_ge (by linarith) ht.2).trans ?_⟩
      gcongr
      calc Real.exp (4 * (u - t)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [ht.1])
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h := hV.abs_L2_sub_le hs hsu2 (Mg3 := 840 * e) (Ma2 := 3 * Kb * u ^ 2 * e)
      (fun t ht ↦ by
        obtain ⟨ht1, hte⟩ := hmem t ht
        refine (hV.abs_gd3_le_exp ht1).trans ?_
        linarith)
      (fun t ht ↦ by
        obtain ⟨ht1, hte⟩ := hmem t ht
        refine (hKb t ht1).trans ?_
        have htu : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) ht.2 2
        calc Kb * t ^ 2 * Real.exp (-V t) ≤ Kb * u ^ 2 * (3 * e) := by gcongr
          _ = 3 * Kb * u ^ 2 * e := by ring)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    have he0 : 0 < e := Real.exp_pos _
    have h4 : 4 ≤ u ^ 2 := by nlinarith
    have hK1 : 0 ≤ K1 := by positivity
    have : 840 * e ≤ 210 * u ^ 2 * e := by nlinarith
    nlinarith [mul_nonneg hK1 (mul_nonneg (sq_nonneg u) he0.le)]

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

/-- **Canfield's Step 14**, for `0 < u ≤ 2`: with Comment 13, `A1 = O(u)`, `A2 = O(1/u)` and
`e^{-g'} = 1 - e^{-v} ≤ u²`, there are `K` and `D ≥ 100` such that, for `0 < s ≤ u/D` and
`0 ≤ α, β ≤ 1`,
`T1 (1 - us)^{-β} + T2 (1 - s/u)^α = 1 + β e^{-v} us - α e^{-g'} s/u + O(K s²)`. -/
theorem T_core_small : ∃ K : ℝ, ∃ D : ℕ, 100 ≤ D ∧ ∀ u s α β : ℝ, 0 < u → u ≤ 2 → 0 < s →
    s ≤ u / D → 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
      α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hV.comment13
  obtain ⟨Ka, hKa0, hKa⟩ := hV.abs_ad_le_small
  set CA := 4 + 8 * Ka
  set CB := 2 + 16 * Ka
  obtain ⟨D, hD⟩ := exists_nat_ge (100 + 32 * (K + 2) + 8 * CA + 2 * CB)
  have hD100 : (100 : ℝ) ≤ D := by
    have : 0 ≤ 32 * (K + 2) + 8 * CA + 2 * CB := by positivity
    linarith
  refine ⟨4 * (2 * CA ^ 2 + 3 * (K + 2)) + (2 * CB ^ 2 + 3 * (K + 2)), D,
    by exact_mod_cast hD100, fun u s α β hu hu2 hs hsD hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hD0 : (0 : ℝ) < D := by linarith
  have hsD' : s / u ≤ 1 / D := by rw [div_le_iff₀ hu]; rwa [div_mul_eq_mul_div, one_mul]
  have hsu100 : s ≤ u / 100 := hsD.trans (div_le_div_of_nonneg_left hu.le (by norm_num) hD100)
  obtain ⟨h1, h2⟩ := hK u s hu hu2 hs hsu100
  have hus : u * s ≤ 4 / D := by
    have : u * s ≤ u * (u / D) := by gcongr
    calc u * s ≤ u * (u / D) := this
      _ = u ^ 2 / D := by ring
      _ ≤ 4 / D := by gcongr; nlinarith
  have hD1 : 1 / (D : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hD100
  have hx : u * s ≤ 1 / 2 := by
    have : 4 / (D : ℝ) ≤ 4 / 100 := by gcongr
    linarith
  have hsu : s / u ≤ 1 / 2 := by linarith
  have hD2 : (1 / (D : ℝ)) ^ 2 ≤ 1 / D := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  -- `A1 = O(u)` and `A2 = O(1/u)` for `u ≤ 2`
  have hu4 : u ^ 4 ≤ 16 := by have := pow_le_pow_left₀ hu.le hu2 4; norm_num at this; linarith
  have hA1 : |A1 V u + β * u| ≤ CA * u := by
    have hg := hV.abs_gd2_le hu
    have ha := (hKa u hu).1
    have hvu := hV.le_sq hu
    have hv := hV.pos hu
    have t1 : |u * V u / 4| ≤ u := by
      rw [abs_of_pos (by positivity)]; nlinarith
    have t2 : |u ^ 4 * gd2 V u / 8| ≤ u := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4), abs_of_pos (by norm_num :
        (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
      calc u ^ 4 * |gd2 V u| ≤ u ^ 4 * (2 / u) := by gcongr
        _ = 2 * u ^ 3 := by field_simp
        _ ≤ u * 8 := by nlinarith
    have t3 : |u ^ 2 * ad1 V u / 2| ≤ 8 * Ka * u := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2), abs_two,
        div_le_iff₀ (by norm_num)]
      calc u ^ 2 * |ad1 V u| ≤ u ^ 2 * (Ka * u ^ 3) := by gcongr
        _ = Ka * u * u ^ 4 := by ring
        _ ≤ Ka * u * 16 := by gcongr
        _ = 8 * Ka * u * 2 := by ring
    have t4 : |β * u| ≤ u := by
      rw [abs_mul, abs_of_nonneg hβ0, abs_of_pos hu]; nlinarith
    calc |A1 V u + β * u| = |-(u * V u / 4) + u ^ 4 * gd2 V u / 8 + u ^ 2 * ad1 V u / 2 + u +
          β * u| := by simp only [A1]
      _ ≤ |u * V u / 4| + |u ^ 4 * gd2 V u / 8| + |u ^ 2 * ad1 V u / 2| + |u| + |β * u| := by
          refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
          rw [abs_neg]
      _ ≤ u + u + 8 * Ka * u + u + u := by rw [abs_of_pos hu]; linarith
      _ = CA * u := by ring
  have hA2 : |A2 V u - α / u| ≤ CB / u := by
    have hg := hV.abs_gd2_le hu
    have ha := (hKa u hu).1
    have t1 : |gd2 V u / 2| ≤ 1 / u := by
      rw [abs_div, abs_two]; linarith [show 2 / u / 2 = 1 / u by ring]
    have t2 : |ad1 V u| ≤ 16 * Ka / u := by
      refine ha.trans ?_
      rw [le_div_iff₀ hu]
      calc Ka * u ^ 3 * u = Ka * u ^ 4 := by ring
        _ ≤ Ka * 16 := by gcongr
        _ = 16 * Ka := by ring
    have t3 : |α / u| ≤ 1 / u := by
      rw [abs_div, abs_of_nonneg hα0, abs_of_pos hu]; gcongr
    calc |A2 V u - α / u| ≤ |gd2 V u / 2| + |ad1 V u| + |α / u| := by
          simp only [A2]
          exact (abs_sub _ _).trans (_root_.add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 1 / u + 16 * Ka / u + 1 / u := by linarith
      _ = CB / u := by ring
  have hCA : 0 ≤ CA := by positivity
  have hCB : 0 ≤ CB := by positivity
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
  have hus2 : (u * s) ^ 2 ≤ 16 * (1 / D) := by
    have : (u * s) ^ 2 ≤ (4 / D) ^ 2 := pow_le_pow_left₀ (by positivity) hus 2
    calc (u * s) ^ 2 ≤ (4 / D) ^ 2 := this
      _ = 16 * (1 / D) ^ 2 := by ring
      _ ≤ 16 * (1 / D) := by gcongr
  have hsu2 : (s / u) ^ 2 ≤ 1 / D := (pow_le_pow_left₀ (by positivity) hsD' 2).trans hD2
  have hKD : (K + 2) * (1 / (D : ℝ)) ≤ 1 / 32 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]
    have : 0 ≤ 8 * CA + 2 * CB := by positivity
    linarith
  have hCAD : CA * (1 / (D : ℝ)) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]
    have : 0 ≤ 32 * (K + 2) + 2 * CB := by positivity
    linarith
  have hCBD : CB * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]
    have : 0 ≤ 32 * (K + 2) + 8 * CA := by positivity
    linarith
  have hy1 : |s * (A1 V u + β * u)| + (K * u ^ 2 * s ^ 2 + 2 * (u * s) ^ 2) ≤ 1 := by
    rw [hR1]
    have k1 : CA * (u * s) ≤ CA * (4 * (1 / D)) :=
      mul_le_mul_of_nonneg_left (by rw [mul_one_div]; exact hus) hCA
    have k2 : (K + 2) * (u * s) ^ 2 ≤ (K + 2) * (16 * (1 / D)) :=
      mul_le_mul_of_nonneg_left hus2 (by linarith)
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
  have hu2' : u ^ 2 ≤ 4 := by nlinarith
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
      4 * (2 * CA ^ 2 + 3 * (K + 2)) * s ^ 2 := by
    calc e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * ((K + 2) * (u * s) ^ 2))
        ≤ 1 * (2 * (CA ^ 2 * u ^ 2 * s ^ 2) + 3 * ((K + 2) * (u * s) ^ 2)) := by
          gcongr
      _ = (2 * CA ^ 2 + 3 * (K + 2)) * u ^ 2 * s ^ 2 := by ring
      _ ≤ (2 * CA ^ 2 + 3 * (K + 2)) * 4 * s ^ 2 := by gcongr
      _ = 4 * (2 * CA ^ 2 + 3 * (K + 2)) * s ^ 2 := by ring
  have b2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2)) ≤
      (2 * CB ^ 2 + 3 * (K + 2)) * s ^ 2 := by
    have hpos : 0 ≤ 2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2) := by positivity
    calc (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 + 3 * ((K + 2) * (s / u) ^ 2))
        ≤ u ^ 2 * (2 * (CB ^ 2 * s ^ 2 / u ^ 2) + 3 * ((K + 2) * (s / u) ^ 2)) := by
          gcongr
      _ = (2 * CB ^ 2 + 3 * (K + 2)) * s ^ 2 := by field_simp
  linarith

/-- `A1 = O(u²)` for `u ≥ 2` (Canfield, Comment 18): `A1 = -uv/4 + u⁴g''/8 + u²a'/2 + u`, with
`v ≤ 2u`, (3.8) and `u^k e^{-v}` bounded. -/
lemma abs_A1_add_le_large : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ u β : ℝ, 2 ≤ u → 0 ≤ β → β ≤ 1 →
    |A1 V u + β * u| ≤ CA * u ^ 2 := by
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C4', hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C2 := max C2' 0
  set C4 := max C4' 0
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have hC40 : 0 ≤ C4 := le_max_right _ _
  refine ⟨2 + 6 * C4 + 5 * C2, by positivity, fun u β hu2 hβ0 hβ1 ↦ ?_⟩
  have hu : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set e := Real.exp (-V u) with he
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu).trans (le_max_left _ _)
  have k4 : u ^ 4 * e ≤ C4 := (hC4 u hu).trans (le_max_left _ _)
  have hu2' : 4 ≤ u ^ 2 := by nlinarith
  have hg := hV.abs_gd2_le_exp hu1
  have ha := hV.abs_ad1_le_exp hu1
  have hv := hV.pos hu
  have hv2 : V u ≤ 2 * u := by
    have := hV.div_le_two hu; rw [div_le_iff₀ hu] at this; linarith
  have t1 : |u * V u / 4| ≤ u ^ 2 := by
    rw [abs_of_pos (by positivity)]; nlinarith
  have t2 : |u ^ 4 * gd2 V u / 8| ≤ C4 * u ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4), abs_of_pos (by norm_num :
      (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
    calc u ^ 4 * |gd2 V u| ≤ u ^ 4 * (8 * e) := by gcongr
      _ = 8 * (u ^ 4 * e) := by ring
      _ ≤ 8 * C4 := by gcongr
      _ ≤ C4 * u ^ 2 * 8 := by nlinarith
  have t3 : |u ^ 2 * ad1 V u / 2| ≤ 5 * (C2 + C4) * u ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2), abs_two,
      div_le_iff₀ (by norm_num)]
    calc u ^ 2 * |ad1 V u| ≤ u ^ 2 * (10 * (1 + u ^ 2) * e) := by gcongr
      _ = 10 * (u ^ 2 * e + u ^ 4 * e) := by ring
      _ ≤ 10 * (C2 + C4) := by gcongr
      _ ≤ 5 * (C2 + C4) * u ^ 2 * 2 := by nlinarith
  have t4 : |u| + |β * u| ≤ u ^ 2 := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_of_pos hu]; nlinarith
  calc |A1 V u + β * u| = |-(u * V u / 4) + u ^ 4 * gd2 V u / 8 + u ^ 2 * ad1 V u / 2 + u +
        β * u| := by simp only [A1]
    _ ≤ |u * V u / 4| + |u ^ 4 * gd2 V u / 8| + |u ^ 2 * ad1 V u / 2| + |u| + |β * u| := by
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (_root_.add_le_add ?_ le_rfl)
        rw [abs_neg]
    _ ≤ u ^ 2 + C4 * u ^ 2 + 5 * (C2 + C4) * u ^ 2 + u ^ 2 := by linarith
    _ = (2 + 6 * C4 + 5 * C2) * u ^ 2 := by ring

/-- `A2 - α/u = O(1)` for `u ≥ 2` (Canfield: `A2 = O(u² e^{-v})`, Comment 18): `A2 = g''/2 - a'`
with (3.8). -/
lemma abs_A2_sub_le_large : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ u α : ℝ, 2 ≤ u → 0 ≤ α → α ≤ 1 →
    |A2 V u - α / u| ≤ CB := by
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C4', hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C2 := max C2' 0
  set C4 := max C4' 0
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have hC40 : 0 ≤ C4 := le_max_right _ _
  refine ⟨15 + 10 * C2, by positivity, fun u α hu2 hα0 hα1 ↦ ?_⟩
  have hu : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set e := Real.exp (-V u) with he
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu).trans (le_max_left _ _)
  have k4 : u ^ 4 * e ≤ C4 := (hC4 u hu).trans (le_max_left _ _)
  have hu2' : 4 ≤ u ^ 2 := by nlinarith
  have hg := hV.abs_gd2_le_exp hu1
  have ha := hV.abs_ad1_le_exp hu1
  have t1 : |gd2 V u / 2| ≤ 4 := by
    rw [abs_div, abs_two]; linarith
  have t2 : |ad1 V u| ≤ 10 + 10 * C2 := by
    refine ha.trans ?_
    have : 10 * (1 + u ^ 2) * e = 10 * e + 10 * (u ^ 2 * e) := by ring
    linarith
  have t3 : |α / u| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hα0, abs_of_pos hu, div_le_one hu]; linarith
  calc |A2 V u - α / u| ≤ |gd2 V u / 2| + |ad1 V u| + |α / u| := by
        simp only [A2]
        exact (abs_sub _ _).trans (_root_.add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 15 + 10 * C2 := by linarith

/-- **Canfield's Step 18**, for `u ≥ 2`: with Comment 17, `A1 = O(u²)`, `A2 = O(u² e^{-v})` and
`u^k e^{-v}` bounded, there are `K` and `D ≥ 100` such that, for `0 < s ≤ u/D` with
`s (1 + u)⁶ ≤ 1/D` and `0 ≤ α, β ≤ 1`,
`T1 (1 - us)^{-β} + T2 (1 - s/u)^α = 1 + β e^{-v} us - α e^{-g'} s/u + O(K s²)`. -/
theorem T_core_large : ∃ K : ℝ, ∃ D : ℕ, 100 ≤ D ∧ ∀ u s α β : ℝ, 2 ≤ u → 0 < s →
    s ≤ u / D → s * (1 + u) ^ 6 ≤ 1 / D → 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |Real.exp (L1 V u s - β * Real.log (1 - u * s)) +
      Real.exp (L2 V u s + α * Real.log (1 - s / u)) - 1 - β * Real.exp (-V u) * (u * s) +
      α * (1 - Real.exp (-V u)) * (s / u)| ≤ K * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hV.comment17
  obtain ⟨C2', hC2⟩ := hV.pow_mul_exp_neg_le 2
  obtain ⟨C4', hC4⟩ := hV.pow_mul_exp_neg_le 4
  set C2 := max C2' 0
  set C4 := max C4' 0
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have hC40 : 0 ≤ C4 := le_max_right _ _
  obtain ⟨CA, hCA, hA1'⟩ := hV.abs_A1_add_le_large
  obtain ⟨CB, hCB, hA2'⟩ := hV.abs_A2_sub_le_large
  obtain ⟨D, hD⟩ := exists_nat_ge (100 + 2 * (K + 2) + 2 * (K * C2 + 2) + 4 * CA + 4 * CB)
  have hrest : 0 ≤ 2 * (K + 2) + 2 * (K * C2 + 2) + 4 * CA + 4 * CB := by positivity
  have hD100 : (100 : ℝ) ≤ D := by linarith
  have hKC2 : 0 ≤ K * C2 + 2 := by positivity
  refine ⟨(2 * CA ^ 2 + 3 * (K + 2)) * C4 + (2 * CB ^ 2 + 3 * (K * C2 + 2)), D,
    by exact_mod_cast hD100, fun u s α β hu2 hs hsD hs6 hα0 hα1 hβ0 hβ1 ↦ ?_⟩
  have hu : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hD1 : 1 / (D : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hD100
  have hsu100 : s ≤ u / 100 := hsD.trans (div_le_div_of_nonneg_left hu.le (by norm_num) hD100)
  obtain ⟨h1, h2⟩ := hK u s hu2 hs hsu100 (hs6.trans hD1)
  have h6 : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith)
  have hu6 : u ^ 2 ≤ (1 + u) ^ 6 :=
    (pow_le_pow_left₀ hu.le (by linarith : u ≤ 1 + u) 2).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsD1 : s ≤ 1 / D := by nlinarith
  have hus2 : u ^ 2 * s ≤ 1 / D := by nlinarith
  have hx : u * s ≤ 1 / 2 := by
    have : u * s ≤ u ^ 2 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs.le
    linarith
  have hsu : s / u ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]; linarith
  have hD2 : (1 / (D : ℝ)) ^ 2 ≤ 1 / D := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  set e := Real.exp (-V u) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  have k2 : u ^ 2 * e ≤ C2 := (hC2 u hu).trans (le_max_left _ _)
  have k4 : u ^ 4 * e ≤ C4 := (hC4 u hu).trans (le_max_left _ _)
  have hu24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have hA1 := hA1' u β hu2 hβ0 hβ1
  have hA2 := hA2' u α hu2 hα0 hα1
  -- the remainders
  have hc1 : |s * (A1 V u + β * u)| ≤ CA * (u ^ 2 * s) := by
    rw [abs_mul, abs_of_pos hs]
    calc s * |A1 V u + β * u| ≤ s * (CA * u ^ 2) := by gcongr
      _ = CA * (u ^ 2 * s) := by ring
  have hc2 : |s * (A2 V u - α / u)| ≤ CB * s := by
    rw [abs_mul, abs_of_pos hs, mul_comm]; gcongr
  have hE1 : K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2 ≤ (K + 2) * (u ^ 2 * s) ^ 2 := by
    have h1 : (u * s) ^ 2 ≤ (u ^ 2 * s) ^ 2 := by
      have : u * s ≤ u ^ 2 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 : K * u ^ 4 * s ^ 2 = K * (u ^ 2 * s) ^ 2 := by ring
    have h3 : (K + 2) * (u ^ 2 * s) ^ 2 = K * (u ^ 2 * s) ^ 2 + 2 * (u ^ 2 * s) ^ 2 := by ring
    linarith
  have hE2 : K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2 ≤ (K * C2 + 2) * s ^ 2 := by
    have h1 : (s / u) ^ 2 ≤ s ^ 2 := by
      have : s / u ≤ s := _root_.div_le_self hs.le hu1
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 : K * u ^ 2 * e * s ^ 2 ≤ K * C2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left k2 hK0
      have h4 := mul_le_mul_of_nonneg_right this (sq_nonneg s)
      calc K * u ^ 2 * e * s ^ 2 = K * (u ^ 2 * e) * s ^ 2 := by ring
        _ ≤ K * C2 * s ^ 2 := h4
    have h3 : (K * C2 + 2) * s ^ 2 = K * C2 * s ^ 2 + 2 * s ^ 2 := by ring
    linarith
  have hsq1 : (u ^ 2 * s) ^ 2 ≤ 1 / D := (pow_le_pow_left₀ (by positivity) hus2 2).trans hD2
  have hsq2 : s ^ 2 ≤ 1 / D := (pow_le_pow_left₀ hs.le hsD1 2).trans hD2
  have hKD1 : (K + 2) * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hKD2 : (K * C2 + 2) * (1 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hCAD : CA * (1 / (D : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hCBD : CB * (1 / (D : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hy1 : |s * (A1 V u + β * u)| + (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2) ≤ 1 := by
    have k1 : CA * (u ^ 2 * s) ≤ CA * (1 / D) := mul_le_mul_of_nonneg_left hus2 hCA
    have k3 : (K + 2) * (u ^ 2 * s) ^ 2 ≤ (K + 2) * (1 / D) :=
      mul_le_mul_of_nonneg_left hsq1 (by linarith)
    linarith
  have hy2 : |s * (A2 V u - α / u)| +
      (K * u ^ 2 * Real.exp (-V u) * s ^ 2 + 2 * (s / u) ^ 2) ≤ 1 := by
    have k1 : CB * s ≤ CB * (1 / D) := mul_le_mul_of_nonneg_left hsD1 hCB
    have k3 : (K * C2 + 2) * s ^ 2 ≤ (K * C2 + 2) * (1 / D) :=
      mul_le_mul_of_nonneg_left hsq2 (by positivity)
    rw [← he]
    linarith
  refine (hV.abs_T_sub_le hu hs hx hsu hα0 hα1 hβ0 hβ1 h1 h2 hy1 hy2).trans ?_
  rw [← he]
  have c1s : (s * (A1 V u + β * u)) ^ 2 ≤ CA ^ 2 * (u ^ 2 * s) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [sq_abs] at this
    calc _ ≤ (CA * (u ^ 2 * s)) ^ 2 := this
      _ = CA ^ 2 * (u ^ 2 * s) ^ 2 := by ring
  have c2s : (s * (A2 V u - α / u)) ^ 2 ≤ CB ^ 2 * s ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc2 2
    rw [sq_abs] at this
    calc _ ≤ (CB * s) ^ 2 := this
      _ = CB ^ 2 * s ^ 2 := by ring
  have b1 : e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2)) ≤
      (2 * CA ^ 2 + 3 * (K + 2)) * C4 * s ^ 2 := by
    calc e * (2 * (s * (A1 V u + β * u)) ^ 2 + 3 * (K * u ^ 4 * s ^ 2 + 2 * (u * s) ^ 2))
        ≤ e * (2 * (CA ^ 2 * (u ^ 2 * s) ^ 2) + 3 * ((K + 2) * (u ^ 2 * s) ^ 2)) := by
          gcongr
      _ = (2 * CA ^ 2 + 3 * (K + 2)) * (u ^ 4 * e) * s ^ 2 := by ring
      _ ≤ (2 * CA ^ 2 + 3 * (K + 2)) * C4 * s ^ 2 := by gcongr
  have b2 : (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 +
      3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2)) ≤ (2 * CB ^ 2 + 3 * (K * C2 + 2)) * s ^ 2 := by
    have hpos : 0 ≤ 2 * (s * (A2 V u - α / u)) ^ 2 +
        3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2) := by positivity
    calc (1 - e) * (2 * (s * (A2 V u - α / u)) ^ 2 +
          3 * (K * u ^ 2 * e * s ^ 2 + 2 * (s / u) ^ 2))
        ≤ 1 * (2 * (CB ^ 2 * s ^ 2) + 3 * ((K * C2 + 2) * s ^ 2)) := by
          gcongr; linarith
      _ = (2 * CB ^ 2 + 3 * (K * C2 + 2)) * s ^ 2 := by ring
  linarith

/-- **Canfield's Steps 13, 14, 17 and 18**: there are `K` and `N` such that, uniformly for
`0 ≤ α, β ≤ 1` and `N ≤ n ≤ 25 √m log m`,
`T1 (m/(m - n))^β + T2 ((n - 1)/n)^α = 1 + β e^{-v} n/m - α e^{-g'}/n + O(1/m)`, with
`e^{-g'} = 1 - e^{-v}`, `v = v(n/√m)`: Step 14 (`T_core_small`) for `u = n/√m ≤ 2`, Step 18
(`T_core_large`) for `u ≥ 2`, in the variables `m`, `n` by `T_expansion_of_core`. At
`α = β = 0` this is `T1 + T2 = 1 + O(1/m)`. -/
theorem T_expansion : ∃ K : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
    (n : ℝ) ≤ 25 * √(m : ℝ) * Real.log m → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
    |T1 V m n * ((m : ℝ) / (m - n)) ^ β + T2 V m n * (((n : ℝ) - 1) / n) ^ α - 1 -
      β * Real.exp (-V (n / √(m : ℝ))) * (n / m) +
      α * (1 - Real.exp (-V (n / √(m : ℝ)))) / n| ≤ K / m := by
  obtain ⟨K1, D1, hD1, h1⟩ := hV.T_core_small
  obtain ⟨K2, D2, hD2, h2⟩ := hV.T_core_large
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
  rcases le_total u 2 with hu2 | hu2
  · refine (h1 u s α β hu hu2 hs (hsD.trans (div_le_div_of_nonneg_left hu.le hD10 hD1'))
      hα0 hα1 hβ0 hβ1).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h2 u s α β hu2 hs (hsD.trans (div_le_div_of_nonneg_left hu.le hD20 hD2'))
      (hs6.trans (one_div_le_one_div_of_le hD20 hD2')) hα0 hα1 hβ0 hβ1).trans ?_
    gcongr
    exact le_max_right _ _

end Nat.Szekeres.IsSolution
