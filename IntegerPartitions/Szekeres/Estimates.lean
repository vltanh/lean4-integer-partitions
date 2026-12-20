module

public import IntegerPartitions.Szekeres.Derivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Estimates for Szekeres's `v`, `g` and `a`

For a solution `V` of Canfield's (1.3), with `v = V u`, `q = e^v - 1`, `E = e^v - 1 - u²/2`:

* bounds valid for all `u > 0`: `|g''| ≤ 2/u`, `|g'''| ≤ 14/u²`, `|a'| ≤ 4/u + 2`,
  `|a''| ≤ 306 (1 + 1/u²)`, and `u^k e^{-v}` bounded. They give (3.6) for `a'`, `a''` away from
  `u = 0` and (3.6) for `g''`, `g'''` for `u ≥ 1`, and they are the bounds of the shorter route to
  Steps 13 to 18 in `IntegerPartitions/Szekeres/Taylor.lean`;
* Canfield's Comment 7 for small `u`: the right side of (1.3) is `v + v²/4 + O(v³)`
  (`abs_sq_div_primitive_sub_le`), inverted to `v = u² - u⁴/4 + O(u⁶)` (`abs_sub_sq_add_le`), so
  that `u² - u⁴ ≤ v ≤ u²` for small `u`; and (3.6) for `g`, `g = -2u log u + 2u + O(u³)` (the
  estimates of `a`, `a'`, `a''` come from the Reversion Theorem, in
  `IntegerPartitions.Szekeres.Reversion`, and those of `g''`, `g'''` are in
  `IntegerPartitions.Szekeres.Comments`);
* Canfield's (3.7), and (3.8) for `u ≥ 1` as the Lemma of Step 21 uses it: `g` increases to
  `c3 = 2π/√6`, `g' = O(e^{-v})`, `a' = O(u² e^{-v})`, and `f` is bounded above and below on
  `[1, ∞)` ((3.8) for `u ≥ ε0`, as Comment 17 uses it, is in
  `IntegerPartitions.Szekeres.Comments`).

All bounds rest on Comment 19, `u² ≤ e^v - 1`, with `v ≤ u²`, `v ≤ q`, `v² ≤ 2q`, `v² e^v ≤ q²`,
`q/2 ≤ E`, `u²/2 ≤ E`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comments 7, 17, 19.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

/-- `v e^{v/2} ≤ e^v - 1` for `v ≥ 0`, from `x ≤ sinh x`; squared, `v² e^v ≤ (e^v - 1)²`. -/
lemma sq_mul_exp_le_sq {v : ℝ} (hv : 0 ≤ v) : v ^ 2 * Real.exp v ≤ (Real.exp v - 1) ^ 2 := by
  have h1 : v / 2 ≤ Real.sinh (v / 2) := Real.self_le_sinh_iff.2 (by positivity)
  rw [Real.sinh_eq] at h1
  have h2 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hp := Real.exp_pos (v / 2)
  have h4 : v * Real.exp (v / 2) ≤ Real.exp v - 1 := by
    rw [← h3]; nlinarith
  calc v ^ 2 * Real.exp v = (v * Real.exp (v / 2)) ^ 2 := by rw [mul_pow, h3]
    _ ≤ (Real.exp v - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`, as `(1 - x + x²/2)(1 + x + x²/2) = 1 + x⁴/4`. -/
lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]

/-- `t/(e^t - 1) = 1 - t/2 + O(t²)`: `|t/(e^t - 1) - (1 - t/2)| ≤ t²/2` for `0 < t ≤ 1`, from
`e^t = 1 + t + t²/2 + O(t³)` (`Real.exp_bound`). -/
lemma abs_div_exp_sub_one_sub_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |t / (Real.exp t - 1) - (1 - t / 2)| ≤ t ^ 2 / 2 := by
  have hb := Real.exp_bound (x := t) (by rw [abs_of_pos ht]; exact ht1) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  rw [hsum, abs_of_pos ht] at hb
  set R := Real.exp t - 1 - t - t ^ 2 / 2 with hR
  have hR' : |R| ≤ 2 * t ^ 3 / 9 := by
    rw [hR, show Real.exp t - 1 - t - t ^ 2 / 2 = Real.exp t - (1 + t + t ^ 2 / 2) by ring]
    refine hb.trans_eq ?_
    norm_num
    ring
  have hq : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hq0 : 0 < Real.exp t - 1 := ht.trans_le hq
  have e : t / (Real.exp t - 1) - (1 - t / 2) =
      (t ^ 3 / 4 - R * (1 - t / 2)) / (Real.exp t - 1) := by
    rw [hR]; field_simp; ring
  rw [e, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have h1 : |t ^ 3 / 4 - R * (1 - t / 2)| ≤ t ^ 3 / 2 := by
    have : |R * (1 - t / 2)| ≤ 2 * t ^ 3 / 9 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t / 2)]
      calc |R| * (1 - t / 2) ≤ |R| * 1 := by gcongr; linarith
        _ ≤ 2 * t ^ 3 / 9 := by linarith
    calc |t ^ 3 / 4 - R * (1 - t / 2)| ≤ |t ^ 3 / 4| + |R * (1 - t / 2)| := abs_sub _ _
      _ ≤ t ^ 3 / 4 + 2 * t ^ 3 / 9 := by rw [abs_of_nonneg (by positivity)]; linarith
      _ ≤ t ^ 3 / 2 := by nlinarith [pow_pos ht 3]
  calc |t ^ 3 / 4 - R * (1 - t / 2)| ≤ t ^ 3 / 2 := h1
    _ = t ^ 2 / 2 * t := by ring
    _ ≤ t ^ 2 / 2 * (Real.exp t - 1) := by gcongr

/-- `∫₀^v t/(e^t - 1) dt = v - v²/4 + O(v³)`: within `v³/6` of `v - v²/4` for `0 ≤ v ≤ 1`. -/
lemma abs_primitive_sub_le {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |primitive v - (v - v ^ 2 / 4)| ≤ v ^ 3 / 6 := by
  have hpoly : ∫ t in (0 : ℝ)..v, (1 - t / 2) = v - v ^ 2 / 4 := by
    simp [intervalIntegral.integral_sub, intervalIntegral.integral_div]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - t / 2) MeasureTheory.volume 0 v := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [← hpoly, primitive, ← intervalIntegral.integral_sub
    (dilog_intervalIntegrable_div_exp_sub_one 0 v) hint]
  have hb : ∀ t ∈ Ioc (0 : ℝ) v, ‖t / (Real.exp t - 1) - (1 - t / 2)‖ ≤ t ^ 2 / 2 := fun t ht ↦
    abs_div_exp_sub_one_sub_le ht.1 (ht.2.trans hv1)
  refine (intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hv
    (MeasureTheory.ae_of_all _ hb) (by apply Continuous.intervalIntegrable; fun_prop)).trans_eq ?_
  simp [intervalIntegral.integral_div, integral_pow]; ring

/-- **The right side of (1.3)** (Canfield, Comment 7): `v²/∫₀^v t/(e^t - 1) dt = v + v²/4 + O(v³)`,
within `v³/2` of `v + v²/4` for `0 < v ≤ 1`. With `I = ∫₀^v = v - v²/4 + ε`, `|ε| ≤ v³/6`
(`abs_primitive_sub_le`), `v²/I - v - v²/4 = (v⁴/16 - (v + v²/4) ε)/I` and `I ≥ 7v/12`. -/
lemma abs_sq_div_primitive_sub_le {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    |v ^ 2 / primitive v - (v + v ^ 2 / 4)| ≤ v ^ 3 / 2 := by
  have h := abs_primitive_sub_le hv.le hv1
  set I := primitive v
  set ε := I - (v - v ^ 2 / 4) with hε
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith [pow_pos hv 2]
  have hI : 7 * v / 12 ≤ I := by
    have := (abs_le.1 h).1
    linarith
  have hI0 : 0 < I := by linarith
  have e : v ^ 2 / I - (v + v ^ 2 / 4) = (v ^ 4 / 16 - (v + v ^ 2 / 4) * ε) / I := by
    rw [hε]; field_simp; ring
  rw [e, abs_div, abs_of_pos hI0, div_le_iff₀ hI0]
  have hnum : |v ^ 4 / 16 - (v + v ^ 2 / 4) * ε| ≤ 13 * v ^ 4 / 48 := by
    have h2 : |(v + v ^ 2 / 4) * ε| ≤ 5 / 4 * v * (v ^ 3 / 6) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (by linarith) h (abs_nonneg _) (by positivity)
    calc |v ^ 4 / 16 - (v + v ^ 2 / 4) * ε| ≤ |v ^ 4 / 16| + |(v + v ^ 2 / 4) * ε| :=
          abs_sub _ _
      _ ≤ v ^ 4 / 16 + 5 / 4 * v * (v ^ 3 / 6) := by
          rw [abs_of_nonneg (by positivity)]; linarith
      _ = 13 * v ^ 4 / 48 := by ring
  calc |v ^ 4 / 16 - (v + v ^ 2 / 4) * ε| ≤ 13 * v ^ 4 / 48 := hnum
    _ ≤ v ^ 3 / 2 * (7 * v / 12) := by nlinarith [pow_pos hv 4]
    _ ≤ v ^ 3 / 2 * I := by gcongr

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V) {u : ℝ}
include hV

lemma le_exp_sub_one (hu : 0 < u) : V u ≤ Real.exp (V u) - 1 := by
  have := hV.pos hu
  linarith [Real.add_one_le_exp (V u)]

lemma sq_le_two_mul (hu : 0 < u) : V u ^ 2 ≤ 2 * (Real.exp (V u) - 1) := by
  have hv := hV.pos hu
  have := Real.quadratic_le_exp_of_nonneg hv.le
  linarith

lemma half_le_den (hu : 0 < u) : (Real.exp (V u) - 1) / 2 ≤ den V u := by
  have := hV.sq_le_exp_sub_one hu
  simp only [den]; linarith

lemma sq_half_le_den (hu : 0 < u) : u ^ 2 / 2 ≤ den V u := by
  have := hV.sq_le_exp_sub_one hu
  simp only [den]; linarith

lemma den_le (hu : 0 < u) : den V u ≤ Real.exp (V u) - 1 := by
  have := hV.pos hu
  simp only [den]; nlinarith [sq_nonneg u]

/-- `1 - e^{-v} ≤ v ≤ u²`. -/
lemma one_sub_exp_neg_le (hu : 0 < u) : 1 - Real.exp (-V u) ≤ u ^ 2 := by
  have := Real.one_sub_le_exp_neg (V u)
  have := hV.le_sq hu
  linarith

/-- `v' ≤ 2v/u`, as `E ≥ (e^v - 1)/2`. -/
lemma vd_le (hu : 0 < u) : vd V u ≤ 2 * V u / u := by
  have hv := hV.pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have hE := hV.den_pos hu
  have h := hV.half_le_den hu
  rw [vd, div_le_div_iff₀ (mul_pos hu hE) hu]
  nlinarith [mul_pos hv hu]

lemma vd_pos (hu : 0 < u) : 0 < vd V u :=
  _root_.div_pos (mul_pos (hV.pos hu) (sub_pos.2 (Real.one_lt_exp_iff.2 (hV.pos hu))))
    (mul_pos hu (hV.den_pos hu))

/-- `|g''| ≤ 2/u` for all `u > 0`. -/
lemma abs_gd2_le (hu : 0 < u) : |gd2 V u| ≤ 2 / u := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have h1 := hV.half_le_den hu
  have h2 := hV.le_exp_sub_one hu
  rw [gd2, abs_neg, abs_of_pos (_root_.div_pos hv (mul_pos hu hE)),
    div_le_div_iff₀ (mul_pos hu hE) hu]
  nlinarith

/-- `|g'''| ≤ 14/u²` for all `u > 0`: `3v/(2E²) ≤ 6/u²` and `e^v v² q/(u²E³) ≤ 8/u²`. -/
lemma abs_gd3_le (hu : 0 < u) : |gd3 V u| ≤ 14 / u ^ 2 := by
  rw [gd3]
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := hV.half_le_den hu
  have h2 := hV.sq_half_le_den hu
  have h3 := hV.le_exp_sub_one hu
  have h4 := sq_mul_exp_le_sq hv.le
  set q := Real.exp (V u) - 1
  set E := den V u
  have hP : Real.exp (V u) = q + 1 := by simp [q]
  have t1 : 3 * V u / (2 * E ^ 2) ≤ 6 / u ^ 2 := by
    have hEE : u ^ 2 * q ≤ 4 * E ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg u)]
  have t2 : Real.exp (V u) * V u ^ 2 * q / (u ^ 2 * E ^ 3) ≤ 8 / u ^ 2 := by
    have hEE : q ^ 3 ≤ 8 * E ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) h1 3; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.exp (V u) * V u ^ 2 * q * u ^ 2 ≤ q ^ 3 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ q * u ^ 2)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hEE (by positivity : 0 ≤ u ^ 2 * u ^ 2)]
  have t1' : 0 ≤ 3 * V u / (2 * E ^ 2) := by positivity
  have t2' : 0 ≤ Real.exp (V u) * V u ^ 2 * q / (u ^ 2 * E ^ 3) := by positivity
  have hu2 : 0 < 1 / u ^ 2 := by positivity
  have e6 : 6 / u ^ 2 = 6 * (1 / u ^ 2) := by ring
  have e8 : 8 / u ^ 2 = 8 * (1 / u ^ 2) := by ring
  have e14 : 14 / u ^ 2 = 14 * (1 / u ^ 2) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- `u v ≤ 2q`, from `u² ≤ q` and `v² ≤ 2q`. -/
lemma mul_le_two_mul (hu : 0 < u) : u * V u ≤ 2 * (Real.exp (V u) - 1) := by
  have h1 := hV.sq_le_exp_sub_one hu
  have h2 := hV.sq_le_two_mul hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 (hV.pos hu))
  have h : (u * V u) ^ 2 ≤ (2 * (Real.exp (V u) - 1)) ^ 2 := by
    rw [mul_pow]; nlinarith [mul_le_mul h1 h2 (sq_nonneg _) hq.le]
  exact (pow_le_pow_iff_left₀ (mul_pos hu (hV.pos hu)).le (by positivity) two_ne_zero).1 h

/-- `|a'| ≤ 4/u + 2` for all `u > 0`. -/
lemma abs_ad1_le (hu : 0 < u) : |ad1 V u| ≤ 4 / u + 2 := by
  rw [ad1]
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := hV.half_le_den hu
  have h2 := hV.sq_half_le_den hu
  have h3 := hV.le_exp_sub_one hu
  have h5 := hV.mul_le_two_mul hu
  set q := Real.exp (V u) - 1
  set E := den V u
  have t1 : u / E ≤ 2 / u := by
    rw [div_le_div_iff₀ hE hu]; nlinarith
  have t2 : (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) ≤ 2 / u + 2 := by
    have hEE : q ^ 2 ≤ 4 * E ^ 2 := by nlinarith
    calc (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) ≤ (2 + u ^ 2) * V u * q / (u * q ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 2 * V u / (u * q) + u * V u / q := by field_simp
      _ ≤ 2 / u + 2 := by
          refine _root_.add_le_add ?_ ?_
          · rw [div_le_div_iff₀ (mul_pos hu hq) hu]; nlinarith
          · rw [div_le_iff₀ hq]; linarith
  have t1' : 0 ≤ u / E := by positivity
  have t2' : 0 ≤ (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) := by positivity
  have hu1 : 0 < 1 / u := by positivity
  have e2 : 2 / u = 2 * (1 / u) := by ring
  have e4 : 4 / u = 4 * (1 / u) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- The monomials of `adNum` are each at most `32 (1 + u²) E⁴`, by `E ≥ q/2`, `E ≥ u²/2`. -/
lemma abs_adNum_le (hu : 0 < u) :
    |adNum u (V u) (Real.exp (V u) - 1)| ≤ 4896 * (1 + u ^ 2) * den V u ^ 4 := by
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have hq := sub_pos.2 (Real.one_lt_exp_iff.2 hv)
  have h1 := hV.half_le_den hu
  have h2 := hV.sq_half_le_den hu
  have hvq := hV.le_exp_sub_one hu
  have hv2 := hV.sq_le_two_mul hu
  have hvu := hV.le_sq hu
  have huq := hV.sq_le_exp_sub_one hu
  set q := Real.exp (V u) - 1
  set E := den V u
  set v := V u
  have hu2 := sq_nonneg u
  -- lower bounds for `E⁴`
  have e1 : q ≤ 2 * E := by linarith
  have e2 : u ^ 2 ≤ 2 * E := by linarith
  have a4 : q ^ 4 ≤ 16 * E ^ 4 := by
    have := pow_le_pow_left₀ hq.le e1 4; nlinarith
  have a22 : q ^ 2 * u ^ 4 ≤ 16 * E ^ 4 := by
    have := mul_le_mul (pow_le_pow_left₀ hq.le e1 2) (pow_le_pow_left₀ (by positivity) e2 2)
      (by positivity) (by positivity)
    nlinarith
  have a31 : q ^ 3 * u ^ 2 ≤ 16 * E ^ 4 := by
    have := mul_le_mul (pow_le_pow_left₀ hq.le e1 3) e2 (by positivity) (by positivity)
    nlinarith
  have a04 : u ^ 8 ≤ 16 * E ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) e2 4; nlinarith
  have hE4 : 0 ≤ E ^ 4 := by positivity
  have p2 : u ^ 4 ≤ q ^ 2 := by nlinarith
  have p3 : u ^ 6 ≤ q ^ 3 := by nlinarith [mul_le_mul huq p2 (by positivity) hq.le]
  have hv0 : 0 ≤ v := hv.le
  have vv : v ^ 2 ≤ u ^ 4 := by nlinarith
  have vq2 : v ^ 2 ≤ q ^ 2 := by nlinarith
  have m1 : q ^ 3 * u ^ 2 * v ^ 2 ≤ 2 * (u ^ 2 * q ^ 4) :=
    calc q ^ 3 * u ^ 2 * v ^ 2 ≤ q ^ 3 * u ^ 2 * (2 * q) := by gcongr
      _ = 2 * (u ^ 2 * q ^ 4) := by ring
  have m2 : q ^ 3 * u ^ 2 * v ≤ u ^ 2 * q ^ 4 :=
    calc q ^ 3 * u ^ 2 * v ≤ q ^ 3 * u ^ 2 * q := by gcongr
      _ = u ^ 2 * q ^ 4 := by ring
  have m3 : q ^ 3 * u ^ 2 ≤ q ^ 4 :=
    calc q ^ 3 * u ^ 2 ≤ q ^ 3 * q := by gcongr
      _ = q ^ 4 := by ring
  have m4 : q ^ 3 * v ^ 2 ≤ 2 * q ^ 4 :=
    calc q ^ 3 * v ^ 2 ≤ q ^ 3 * (2 * q) := by gcongr
      _ = 2 * q ^ 4 := by ring
  have m5 : q ^ 2 * u ^ 4 * v ^ 2 ≤ 2 * (u ^ 2 * q ^ 4) :=
    calc q ^ 2 * u ^ 4 * v ^ 2 ≤ q ^ 2 * u ^ 4 * (2 * q) := by gcongr
      _ = 2 * q ^ 3 * u ^ 2 * u ^ 2 := by ring
      _ ≤ 2 * q ^ 3 * u ^ 2 * q := by gcongr
      _ = 2 * (u ^ 2 * q ^ 4) := by ring
  have m6 : q ^ 2 * u ^ 4 * v ≤ u ^ 2 * q ^ 4 :=
    calc q ^ 2 * u ^ 4 * v ≤ q ^ 2 * u ^ 4 * q := by gcongr
      _ = q ^ 3 * u ^ 2 * u ^ 2 := by ring
      _ ≤ q ^ 3 * u ^ 2 * q := by gcongr
      _ = u ^ 2 * q ^ 4 := by ring
  have m7 : q ^ 2 * u ^ 4 ≤ q ^ 4 :=
    calc q ^ 2 * u ^ 4 ≤ q ^ 2 * q ^ 2 := by gcongr
      _ = q ^ 4 := by ring
  have m8 : q ^ 2 * u ^ 2 * v ^ 2 ≤ 2 * q ^ 4 :=
    calc q ^ 2 * u ^ 2 * v ^ 2 ≤ q ^ 2 * q * (2 * q) := by gcongr
      _ = 2 * q ^ 4 := by ring
  have m9 : q ^ 2 * u ^ 2 * v ≤ q ^ 4 :=
    calc q ^ 2 * u ^ 2 * v ≤ q ^ 2 * q * q := by gcongr
      _ = q ^ 4 := by ring
  have m10 : q ^ 2 * v ^ 2 ≤ q ^ 2 * u ^ 4 := by gcongr
  have m11 : q * u ^ 6 * v ≤ u ^ 2 * q ^ 4 :=
    calc q * u ^ 6 * v ≤ q * u ^ 6 * q := by gcongr
      _ = q ^ 2 * u ^ 2 * u ^ 4 := by ring
      _ ≤ q ^ 2 * u ^ 2 * q ^ 2 := by gcongr
      _ = u ^ 2 * q ^ 4 := by ring
  have m12 : q * u ^ 6 ≤ q ^ 4 :=
    calc q * u ^ 6 ≤ q * q ^ 3 := by gcongr
      _ = q ^ 4 := by ring
  have m13 : q * u ^ 4 * v ^ 2 ≤ 2 * q ^ 4 :=
    calc q * u ^ 4 * v ^ 2 ≤ q * q ^ 2 * (2 * q) := by gcongr
      _ = 2 * q ^ 4 := by ring
  have m14 : q * u ^ 4 * v ≤ q ^ 4 :=
    calc q * u ^ 4 * v ≤ q * q ^ 2 * q := by gcongr
      _ = q ^ 4 := by ring
  have m15 : q * u ^ 2 * v ^ 2 ≤ q ^ 3 * u ^ 2 :=
    calc q * u ^ 2 * v ^ 2 ≤ q * u ^ 2 * q ^ 2 := by gcongr
      _ = q ^ 3 * u ^ 2 := by ring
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
  have k1 : u ^ 2 * q ^ 4 ≤ 16 * (u ^ 2 * E ^ 4) := by
    calc u ^ 2 * q ^ 4 ≤ u ^ 2 * (16 * E ^ 4) := by gcongr
      _ = 16 * (u ^ 2 * E ^ 4) := by ring
  have k2 : 0 ≤ u ^ 2 * E ^ 4 := by positivity
  have hfin : 4896 * (1 + u ^ 2) * E ^ 4 = 4896 * E ^ 4 + 4896 * (u ^ 2 * E ^ 4) := by ring
  rw [hfin]
  rw [adNum, abs_le]
  constructor <;> linarith

/-- `|a''| ≤ 306 (1 + 1/u²)` for all `u > 0`. -/
lemma abs_ad2_le (hu : 0 < u) : |ad2 V u| ≤ 306 * (1 + 1 / u ^ 2) := by
  have hE := hV.den_pos hu
  have h := hV.abs_adNum_le hu
  rw [ad2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * u ^ 2 * den V u ^ 4),
    div_le_iff₀ (by positivity)]
  have : 306 * (1 + 1 / u ^ 2) * (16 * u ^ 2 * den V u ^ 4) = 4896 * (1 + u ^ 2) * den V u ^ 4 := by
    field_simp; ring
  linarith

/-- `v ≥ u² - u⁴` for every `u > 0`, by the argument of Canfield's Comment 19: `e^v - 1 ≥ u²`, so
`v ≥ log(1 + u²) ≥ 1 - 1/(1 + u²)`. The proofs that follow Canfield take this bound for small
`u` from Comment 7's expansion instead (`sq_sub_le_of_sq_le`). -/
lemma sq_sub_le (hu : 0 < u) : u ^ 2 - u ^ 4 ≤ V u := by
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2)
  have h2 := hV.log_le hu
  have h3 : u ^ 2 - u ^ 4 ≤ 1 - (1 + u ^ 2)⁻¹ := by
    have : 1 - (1 + u ^ 2)⁻¹ = u ^ 2 / (1 + u ^ 2) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg (sq_nonneg u) 3]
  linarith

/-- **Canfield's `v = u² - u⁴/4 + O(u⁶)`** (Comment 7): `|v - (u² - u⁴/4)| ≤ u⁶` for
`0 < u ≤ 1`. "The right side of the equation (1.3) is readily seen to be `v + v²/4 + O(v³)`; this
can be inverted": by (1.3), `u² = v + v²/4 + δ` with `|δ| ≤ v³/2` (`abs_sq_div_primitive_sub_le`,
at `v ≤ u² ≤ 1`), so that `0 ≤ u² - v = v²/4 + δ ≤ 3u⁴/4` and
`v - (u² - u⁴/4) = -(v² - u⁴)/4 - δ`, with `|v² - u⁴| = (u² - v)(u² + v) ≤ 3u⁶/2`. -/
lemma abs_sub_sq_add_le (hu : 0 < u) (hu1 : u ≤ 1) :
    |V u - (u ^ 2 - u ^ 4 / 4)| ≤ u ^ 6 := by
  have hv := hV.pos hu
  have hvu := hV.le_sq hu
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hv1 : V u ≤ 1 := hvu.trans hu2
  have h := abs_sq_div_primitive_sub_le hv hv1
  rw [hV.sq_div_primitive hu] at h
  set v := V u
  set δ := u ^ 2 - (v + v ^ 2 / 4) with hδ
  have hv2 : v ^ 2 ≤ u ^ 4 := by
    have := pow_le_pow_left₀ hv.le hvu 2; rw [← pow_mul] at this; exact this
  have hv3 : v ^ 3 ≤ u ^ 6 := by
    have := pow_le_pow_left₀ hv.le hvu 3; rw [← pow_mul] at this; exact this
  have hδ' : |δ| ≤ u ^ 6 / 2 := h.trans (by linarith)
  have hu46 : u ^ 6 ≤ u ^ 4 := by
    have : u ^ 6 = u ^ 4 * u ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hu 4]
  have hd0 : 0 ≤ u ^ 2 - v := by linarith
  have hd : u ^ 2 - v ≤ 3 * u ^ 4 / 4 := by
    have : u ^ 2 - v = v ^ 2 / 4 + δ := by rw [hδ]; ring
    rw [this]; linarith [(abs_le.1 hδ').2]
  have hsq : |v ^ 2 - u ^ 4| ≤ 3 * u ^ 6 / 2 := by
    have e : v ^ 2 - u ^ 4 = -((u ^ 2 - v) * (u ^ 2 + v)) := by ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg hd0 (by positivity))]
    calc (u ^ 2 - v) * (u ^ 2 + v) ≤ (3 * u ^ 4 / 4) * (2 * u ^ 2) :=
          mul_le_mul hd (by linarith) (by positivity) (by positivity)
      _ = 3 * u ^ 6 / 2 := by ring
  have e : v - (u ^ 2 - u ^ 4 / 4) = -(v ^ 2 - u ^ 4) / 4 - δ := by rw [hδ]; ring
  rw [e]
  calc |-(v ^ 2 - u ^ 4) / 4 - δ| ≤ |-(v ^ 2 - u ^ 4) / 4| + |δ| := abs_sub _ _
    _ = |v ^ 2 - u ^ 4| / 4 + |δ| := by rw [abs_div, abs_neg]; norm_num
    _ ≤ 3 * u ^ 6 / 2 / 4 + u ^ 6 / 2 := by gcongr
    _ ≤ u ^ 6 := by nlinarith [pow_pos hu 6]

/-- `u² - u⁴ ≤ v` for `u² ≤ 1/4`, from Canfield's `v = u² - u⁴/4 + O(u⁶)` (Comment 7,
`abs_sub_sq_add_le`): `v ≥ u² - u⁴/4 - u⁶` and `u⁶ ≤ u⁴/4`. -/
lemma sq_sub_le_of_sq_le (hu : 0 < u) (hu2 : u ^ 2 ≤ 1 / 4) : u ^ 2 - u ^ 4 ≤ V u := by
  have hu1 : u ≤ 1 := by nlinarith
  have h := (abs_le.1 (hV.abs_sub_sq_add_le hu hu1)).1
  have : u ^ 6 ≤ u ^ 4 / 4 := by
    have e : u ^ 6 = u ^ 4 * u ^ 2 := by ring
    rw [e]; nlinarith [pow_pos hu 4]
  linarith [pow_pos hu 4]

/-- `u^k e^{-v}` is bounded on `(0, ∞)`: for `u ≥ 1`, `v ≥ u log 2` and
`(u log 2)^k/k! ≤ e^{u log 2}`. -/
lemma pow_mul_exp_neg_le (k : ℕ) :
    ∃ C, ∀ u, 0 < u → u ^ k * Real.exp (-V u) ≤ C := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + k ! / Real.log 2 ^ k, fun u hu ↦ ?_⟩
  have he : Real.exp (-V u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV.pos hu).le)
  rcases le_or_gt u 1 with h1 | h1
  · have : u ^ k ≤ 1 := pow_le_one₀ hu.le h1
    have : 0 ≤ k ! / Real.log 2 ^ k := by positivity
    nlinarith [Real.exp_pos (-V u)]
  · have hvu := hV.mul_le h1.le
    have h2 := Real.pow_div_factorial_le_exp (Real.log 2 * u) (by positivity) k
    have h3 : Real.exp (-V u) ≤ Real.exp (-(Real.log 2 * u)) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (Real.log 2 * u) * Real.exp (-(Real.log 2 * u)) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : u ^ k = (Real.log 2 * u) ^ k / k ! * (k ! / Real.log 2 ^ k) := by
      field_simp; ring
    have h6 : 0 ≤ (Real.log 2 * u) ^ k / k ! := by positivity
    have h7 : 0 ≤ k ! / Real.log 2 ^ k := by positivity
    calc u ^ k * Real.exp (-V u) ≤ u ^ k * Real.exp (-(Real.log 2 * u)) := by gcongr
      _ = (Real.log 2 * u) ^ k / k ! * Real.exp (-(Real.log 2 * u)) * (k ! / Real.log 2 ^ k) := by
          rw [h5]; ring
      _ ≤ Real.exp (Real.log 2 * u) * Real.exp (-(Real.log 2 * u)) * (k ! / Real.log 2 ^ k) := by
          gcongr
      _ ≤ 1 + k ! / Real.log 2 ^ k := by rw [h4]; linarith

/-- **Canfield's (3.6) for `g`** (Comment 7): `|g(u) - (2u - 2u log u)| ≤ 5u³` for
`0 < u ≤ 1/2`, from `v = u² + O(u⁴)` (`sq_sub_le_of_sq_le`, `le_sq`) and
`v - v²/2 ≤ 1 - e^{-v} ≤ v`. -/
lemma abs_G_sub_le (hu : 0 < u) (hu1 : u ≤ 1 / 2) :
    |G V u - (2 * u - 2 * u * Real.log u)| ≤ 5 * u ^ 3 := by
  have hv := hV.pos hu
  have hlo := hV.sq_sub_le_of_sq_le hu (by nlinarith)
  have hhi := hV.le_sq hu
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have e1 := Real.one_sub_le_exp_neg (V u)
  have e2 := exp_neg_le_quadratic hv.le
  set r := (1 - Real.exp (-V u)) / u ^ 2 with hr
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  have hr0 : 1 - 3 / 2 * u ^ 2 ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (V u), mul_le_mul hhi hhi hv.le (sq_nonneg u)]
  have hrpos : 0 < r := by nlinarith
  have hlog : |Real.log r| ≤ 3 * u ^ 2 := by
    have h1 : Real.log r ≤ 0 := Real.log_nonpos hrpos.le hr1
    have h2 : Real.log (1 - 3 / 2 * u ^ 2) ≤ Real.log r := Real.log_le_log (by nlinarith) hr0
    have h3 := Real.one_sub_inv_le_log_of_pos (x := 1 - 3 / 2 * u ^ 2) (by nlinarith)
    have h4 : (1 - 3 / 2 * u ^ 2)⁻¹ ≤ 1 + 3 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]; nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  have hsplit : Real.log (1 - Real.exp (-V u)) = 2 * Real.log u + Real.log r := by
    rw [hr, Real.log_div (hV.one_sub_exp_neg_pos hu).ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hG : G V u - (2 * u - 2 * u * Real.log u) = 2 * (V u - u ^ 2) / u - u * Real.log r := by
    rw [G, hsplit]; field_simp; ring
  rw [hG]
  have t1 : |2 * (V u - u ^ 2) / u| ≤ 2 * u ^ 3 := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, abs_le]
    constructor <;> nlinarith
  have t2 : |u * Real.log r| ≤ 3 * u ^ 3 := by
    rw [abs_mul, abs_of_pos hu]; nlinarith
  calc |2 * (V u - u ^ 2) / u - u * Real.log r| ≤ |2 * (V u - u ^ 2) / u| + |u * Real.log r| :=
        abs_sub _ _
    _ ≤ 5 * u ^ 3 := by linarith

lemma gd1_nonneg (hu : 0 < u) : 0 ≤ gd1 V u := by
  rw [gd1, neg_nonneg]
  exact Real.log_nonpos (hV.one_sub_exp_neg_pos hu).le (by linarith [Real.exp_pos (-V u)])

/-- `g` increases on `(0, ∞)`, as `g' = -log(1 - e^{-v}) ≥ 0`. -/
lemma monotoneOn_G : MonotoneOn (G V) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hV.hasDerivAt_G hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx
      exact (hV.hasDerivAt_G hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
  rw [interior_Ioi] at hx
  rw [(hV.hasDerivAt_G hx).deriv]
  exact hV.gd1_nonneg hx

end IsSolution

/-- `g' ≤ 2e^{-v}` once `v ≥ 1` (Comment 17, (3.8)): `-log(1 - x) ≤ x/(1 - x) ≤ 2x` for
`x = e^{-v} ≤ 1/2`. -/
lemma gd1_le {V : ℝ → ℝ} {u : ℝ} (hv1 : 1 ≤ V u) : gd1 V u ≤ 2 * Real.exp (-V u) := by
  have hx : Real.exp (-V u) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (neg_le_neg hv1)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); norm_num at this ⊢; linarith
    linarith
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - Real.exp (-V u)) (by linarith)
  have h2 : (1 - Real.exp (-V u))⁻¹ ≤ 1 + 2 * Real.exp (-V u) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [Real.exp_pos (-V u)]
  rw [gd1]; linarith

/-- `c3 = 2π/√6 = π(2/3)^{1/2}`, the limit of `g` (Canfield's Lemma in Comments 21-22). -/
noncomputable def c3 : ℝ := 2 * (π / √6)

lemma sqrt_six_lt : √6 < 49 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma six_fifths_lt_pi_div_sqrt_six : 6 / 5 < π / √6 := by
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have := sqrt_six_lt
  have := Real.pi_gt_three
  nlinarith

lemma pi_div_sqrt_six_le_two : π / √6 ≤ 2 := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have h : (2 : ℝ) ≤ √6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have := Real.pi_lt_d2
  nlinarith

/-- `c3 > 5/2`, from `π > 3.14` and `√6 < 2.45`. -/
lemma five_halves_lt_c3 : 5 / 2 < c3 := by
  rw [c3, ← mul_div_assoc, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have := sqrt_six_lt
  have := Real.pi_gt_d2
  nlinarith

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V) {u : ℝ}
include hV

/-- Eventually `v ≥ (6/5) u`, as `v/u → π/√6 > 6/5` (3.7). -/
lemma eventually_mul_le : ∀ᶠ u in atTop, 6 / 5 * u ≤ V u := by
  filter_upwards [hV.tendsto_div.eventually (lt_mem_nhds six_fifths_lt_pi_div_sqrt_six),
    eventually_gt_atTop 0] with u h hu
  rw [lt_div_iff₀ hu] at h
  linarith

/-- **Canfield's limit `g(u) → c3 = π(2/3)^{1/2}`** (Comments 21-22, from (3.7) and (1.2)):
`2v/u → 2π/√6`, and `|u log(1 - e^{-v})| ≤ 2u e^{-v} ≤ 2u e^{-u} → 0`. -/
lemma tendsto_G : Tendsto (G V) atTop (𝓝 c3) := by
  have h1 : Tendsto (fun u ↦ 2 * (V u / u)) atTop (𝓝 c3) := hV.tendsto_div.const_mul 2
  have h2 : Tendsto (fun u ↦ u * Real.log (1 - Real.exp (-V u))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ 2 * (u ^ 1 * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hV.eventually_mul_le, eventually_ge_atTop 1] with u h hu1
    have hu : 0 < u := one_pos.trans_le hu1
    have hv1 : 1 ≤ V u := by linarith
    have hg := gd1_le hv1
    have hg0 := hV.gd1_nonneg hu
    rw [gd1] at hg hg0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu, abs_of_nonpos (by linarith), pow_one]
    have : Real.exp (-V u) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [G]; field_simp

lemma G_le_c3 (hu : 0 < u) : G V u ≤ c3 :=
  ge_of_tendsto hV.tendsto_G (by
    filter_upwards [eventually_ge_atTop u] with y hy
    exact hV.monotoneOn_G hu (hu.trans_le hy) hy)

/-- **Canfield's (3.8) for `a'`**: `|a'| ≤ 10 (1 + u²) e^{-v}` for `u ≥ 1`, from `E ≥ e^v/4` and
`v/u ≤ π/√6 ≤ 2`. -/
lemma abs_ad1_le_exp (hu1 : 1 ≤ u) : |ad1 V u| ≤ 10 * (1 + u ^ 2) * Real.exp (-V u) := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hv := hV.pos hu
  have hE := hV.den_pos hu
  have h1 := hV.half_le_den hu
  have hvu := hV.le_mul hu
  have h2 := pi_div_sqrt_six_le_two
  have hl2 : Real.log 2 ≤ V u :=
    (le_mul_of_one_le_right (Real.log_pos one_lt_two).le hu1).trans (hV.mul_le hu1)
  have hP2 : 2 ≤ Real.exp (V u) := by
    have := Real.exp_le_exp.2 hl2; rwa [Real.exp_log two_pos] at this
  have hP := Real.exp_pos (V u)
  have hPinv : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
  rw [ad1]
  set q := Real.exp (V u) - 1
  set E := den V u
  have hq : Real.exp (V u) / 2 ≤ q := by simp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hex := Real.exp_pos (-V u)
  have hqinv : 1 / q ≤ 2 * Real.exp (-V u) := by
    rw [div_le_iff₀ hqpos]; nlinarith
  have hEinv : 1 / E ≤ 4 * Real.exp (-V u) := by
    rw [div_le_iff₀ hE]; nlinarith
  have hVu : V u / u ≤ 2 := by
    rw [div_le_iff₀ hu]; nlinarith
  have t1 : u / E ≤ 4 * u * Real.exp (-V u) := by
    calc u / E = u * (1 / E) := by ring
      _ ≤ u * (4 * Real.exp (-V u)) := by gcongr
      _ = 4 * u * Real.exp (-V u) := by ring
  have t2 : (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) ≤ 4 * (2 + u ^ 2) * Real.exp (-V u) := by
    have hEE : u * q ^ 2 ≤ 4 * u * E ^ 2 := by
      calc u * q ^ 2 ≤ u * (2 * E) ^ 2 := by gcongr; linarith
        _ = 4 * u * E ^ 2 := by ring
    calc (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) ≤ (2 + u ^ 2) * V u * q / (u * q ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hEE
      _ = (2 + u ^ 2) * (V u / u) * (1 / q) := by field_simp
      _ ≤ (2 + u ^ 2) * 2 * (2 * Real.exp (-V u)) := by gcongr
      _ = 4 * (2 + u ^ 2) * Real.exp (-V u) := by ring
  have t1' : 0 ≤ u / E := by positivity
  have t2' : 0 ≤ (2 + u ^ 2) * V u * q / (4 * u * E ^ 2) := by positivity
  have hfin : 4 * u * Real.exp (-V u) + 4 * (2 + u ^ 2) * Real.exp (-V u) ≤
      10 * (1 + u ^ 2) * Real.exp (-V u) := by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u - 1)] : 4 * u ≤ 2 + 6 * u ^ 2)
      hex.le]
  rw [abs_le]
  constructor <;> linarith

/-- `f` is bounded on `[1, ∞)`: `f ≤ 1`, from `v/u ≤ π/√6`, `1 - (1 + u²/2) e^{-v} ≥ 1/4`. -/
lemma F_le (hu1 : 1 ≤ u) : F V u ≤ 1 := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hv := hV.pos hu
  have hD := hV.one_sub_mul_exp_neg_pos hu
  have hl2 : Real.log 2 ≤ V u :=
    (le_mul_of_one_le_right (Real.log_pos one_lt_two).le hu1).trans (hV.mul_le hu1)
  have hx : Real.exp (-V u) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (neg_le_neg hl2)
    rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← one_div] at this
  have hD4 : 1 / 4 ≤ 1 - (1 + u ^ 2 / 2) * Real.exp (-V u) := by
    rw [one_sub_mul_exp_neg]
    have h1 := hV.half_le_den hu
    have h2 : Real.exp (-V u) * Real.exp (V u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-V u)]
  have hpow : (1 - (1 + u ^ 2 / 2) * Real.exp (-V u)) ^ (-1 / 2 : ℝ) ≤ 2 := by
    calc (1 - (1 + u ^ 2 / 2) * Real.exp (-V u)) ^ (-1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hD4 (by norm_num)
      _ = 2 := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
            ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
  have hvu : V u / (2 ^ (3 / 2 : ℝ) * π * u) ≤ 1 / 2 := by
    have h1 := hV.le_mul hu
    have h2 : (2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h6 : (2 : ℝ) ≤ √6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have : π / √6 * u ≤ π / 2 * u := by gcongr
    have hpi := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ π * u)]
  calc F V u = V u / (2 ^ (3 / 2 : ℝ) * π * u) *
      (1 - (1 + u ^ 2 / 2) * Real.exp (-V u)) ^ (-1 / 2 : ℝ) := rfl
    _ ≤ 1 / 2 * 2 := by gcongr
    _ = 1 := by norm_num

/-- `f` is bounded below on `[1, ∞)`: `f ≥ log 2/(2^{3/2} π)`, from `v/u ≥ log 2` and
`1 - (1 + u²/2) e^{-v} ≤ 1`. -/
lemma le_F (hu1 : 1 ≤ u) : Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) ≤ F V u := by
  have hu : 0 < u := one_pos.trans_le hu1
  have hv := hV.pos hu
  have hD := hV.one_sub_mul_exp_neg_pos hu
  have hD1 : 1 - (1 + u ^ 2 / 2) * Real.exp (-V u) ≤ 1 := by
    have := Real.exp_pos (-V u); nlinarith
  have hpow : 1 ≤ (1 - (1 + u ^ 2 / 2) * Real.exp (-V u)) ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD hD1 (by norm_num)
  have hc : 0 < 2 ^ (3 / 2 : ℝ) * π := by positivity
  have h : Real.log 2 ≤ V u / u := by rw [le_div_iff₀ hu]; exact hV.mul_le hu1
  have hvu : Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) ≤ V u / (2 ^ (3 / 2 : ℝ) * π * u) := by
    calc Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) ≤ V u / u / (2 ^ (3 / 2 : ℝ) * π) :=
          div_le_div_of_nonneg_right h hc.le
      _ = V u / (2 ^ (3 / 2 : ℝ) * π * u) := by rw [div_div, mul_comm u]
  calc Real.log 2 / (2 ^ (3 / 2 : ℝ) * π) ≤ V u / (2 ^ (3 / 2 : ℝ) * π * u) * 1 := by
        rw [mul_one]; exact hvu
    _ ≤ F V u := mul_le_mul_of_nonneg_left hpow (by positivity)

end IsSolution

end Nat.Szekeres
