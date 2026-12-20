module

public import IntegerPartitions.Basic
public import IntegerPartitions.Dilogarithm.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import IntegerPartitions.Szekeres.Formula

/-! # Szekeres's asymptotic formula for `q(m, n)`

Let `u = n/√m`. Szekeres's formula, in the form that Canfield proves: for every `ε > 0`,
uniformly for `n ≥ m^(1/6)`,

`q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))`,

where `v = v(u) > 0` is the solution of `v = u √(Li₂(1 - e^{-v}))` (equivalently
`u² = v² / ∫₀^v t/(e^t - 1) dt`, or `v = u √(-v²/2 - Li₂(1 - e^v))`), and

`f(u) = v / (2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)`,
`g(u) = 2v/u - u log(1 - e^{-v})`.

The equation for `v` has one positive solution for each `u > 0`, as `v²/Li₂(1 - e^{-v})` increases
from `0` to `∞` on `(0, ∞)`.

## Main definitions

* `Nat.szekeresV`, `Nat.szekeresF`, `Nat.szekeresG`: `v`, `f`, `g`.

## Main statements

* `Nat.Partition.existsUnique_szekeresV`: the equation for `v` has one positive solution.
* `Nat.partitionNumberAtMost_szekeres`: Szekeres's formula, uniformly for `n ≥ m^(1/6)`.
* `Nat.partitionNumberAtMost_szekeres_of_one_le`: the same uniformly for `n ≥ 1`, with the error
  `O(m^(-1/6+ε) + 1/n)` (Canfield's remark after the theorem).
* `Nat.isEquivalent_partitionNumberAtMost_szekeres`: `q(m, n(m)) ~ (f(u)/m) exp(√m g(u))` along any `n(m)` with
  `n(m) ≥ m^(1/6)`.

## References

* G. Szekeres, *An asymptotic formula in the theory of partitions*, Quart. J. Math. Oxford (2) 2
  (1951), 85-108; *Some asymptotic formulae in the theory of partitions (II)*, Quart. J. Math.
  Oxford (2) 4 (1953), 96-111.
* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Theorem (Szekeres).
-/

@[expose] public section

open Filter Real Asymptotics

namespace Nat

open Classical in
/-- Szekeres's `v(u)`: for `u > 0`, the positive solution `v` of `v = u √(Li₂(1 - e^{-v}))`
(`0` when there is none). -/
noncomputable def szekeresV (u : ℝ) : ℝ :=
  if h : ∃ v : ℝ, 0 < v ∧ v = u * √(dilog (1 - Real.exp (-v))) then h.choose else 0

/-- Szekeres's `f(u) = v / (2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)`, with `v = v(u)`. -/
noncomputable def szekeresF (u : ℝ) : ℝ :=
  szekeresV u / (2 ^ (3 / 2 : ℝ) * π * u) *
    (1 - (1 + u ^ 2 / 2) * Real.exp (-szekeresV u)) ^ (-1 / 2 : ℝ)

/-- Szekeres's `g(u) = 2v/u - u log(1 - e^{-v})`, with `v = v(u)`. -/
noncomputable def szekeresG (u : ℝ) : ℝ :=
  2 * szekeresV u / u - u * Real.log (1 - Real.exp (-szekeresV u))

/-- `0 < t/(e^t - 1) ≤ 1` for `t > 0`, since `e^t - 1 ≥ t`. -/
private lemma szekeres_div_exp_sub_one_pos_le {t : ℝ} (ht : 0 < t) :
    0 < t / (Real.exp t - 1) ∧ t / (Real.exp t - 1) ≤ 1 := by
  have h : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  exact ⟨_root_.div_pos ht (ht.trans_le h), (_root_.div_le_one (ht.trans_le h)).2 h⟩

/-- `t/(e^t - 1)` decreases on `(0, ∞)` (Canfield, Comment 19): by the convexity of `exp`, the slope
`(e^t - 1)/t` of its secant through `0` increases. -/
private lemma szekeres_div_exp_sub_one_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    t / (Real.exp t - 1) ≤ s / (Real.exp s - 1) := by
  have h := convexOn_exp.secant_mono (a := 0) (x := s) (y := t) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hs.ne' (hs.trans_le hst).ne' hst
  simp only [Real.exp_zero, sub_zero] at h
  rw [← inv_div (Real.exp t - 1), ← inv_div (Real.exp s - 1)]
  exact inv_anti₀ (_root_.div_pos (by linarith [Real.add_one_le_exp s]) hs) h

/-- Canfield's Comment 19: for `v > 0`, `v²/(e^v - 1) ≤ ∫₀^v t/(e^t - 1) dt ≤ v`, since the
integrand decreases and is at most `1`. -/
private lemma szekeres_integral_bounds {v : ℝ} (hv : 0 < v) :
    v * v / (Real.exp v - 1) ≤ ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) ∧
      ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) ≤ v := by
  constructor
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo hv.le intervalIntegrable_const
      (dilog_intervalIntegrable_div_exp_sub_one 0 v)
      (fun t ht ↦ szekeres_div_exp_sub_one_anti ht.1 ht.2.le)
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo hv.le
      (dilog_intervalIntegrable_div_exp_sub_one 0 v) intervalIntegrable_const
      (fun t ht ↦ (szekeres_div_exp_sub_one_pos_le ht.1).2)

/-- `∫₀^v t/(e^t - 1) dt > 0` for `v > 0`, by the lower bound of `szekeres_integral_bounds`. -/
private lemma szekeres_integral_pos {v : ℝ} (hv : 0 < v) :
    0 < ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) :=
  (_root_.div_pos (_root_.mul_pos hv hv) (by linarith [Real.add_one_le_exp v])).trans_le
    (szekeres_integral_bounds hv).1

/-- The mean `(1/v) ∫₀^v t/(e^t - 1) dt` of the decreasing integrand does not increase:
`a ∫₀^b ≤ b ∫₀^a` for `0 < a ≤ b`, as `∫_a^b ≤ (b - a) ⋅ a/(e^a - 1)` and
`a ⋅ a/(e^a - 1) ≤ ∫₀^a`. -/
private lemma szekeres_mul_integral_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * ∫ t in (0 : ℝ)..b, t / (Real.exp t - 1) ≤
      b * ∫ t in (0 : ℝ)..a, t / (Real.exp t - 1) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (dilog_intervalIntegrable_div_exp_sub_one 0 a) (dilog_intervalIntegrable_div_exp_sub_one a b)
  have hab' : ∫ t in a..b, t / (Real.exp t - 1) ≤ (b - a) * a / (Real.exp a - 1) := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo hab
      (dilog_intervalIntegrable_div_exp_sub_one a b) intervalIntegrable_const
      (fun t ht ↦ szekeres_div_exp_sub_one_anti ha ht.1.le)
  have hlow := (szekeres_integral_bounds ha).1
  rw [mul_div_assoc] at hab'
  rw [mul_div_assoc] at hlow
  rw [← hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hab' ha.le,
    mul_le_mul_of_nonneg_left hlow (sub_nonneg.2 hab)]

/-- The right side `v²/∫₀^v t/(e^t - 1) dt` of Canfield's (1.3) increases on `(0, ∞)` (Canfield's
Remark): it is `v` times `v/∫₀^v t/(e^t - 1) dt`, which does not decrease by
`szekeres_mul_integral_le`. -/
private lemma szekeres_strictMonoOn :
    StrictMonoOn (fun v ↦ v ^ 2 / ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1)) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have hIa := szekeres_integral_pos ha
  have hIb := szekeres_integral_pos hb
  rw [div_lt_div_iff₀ hIa hIb]
  nlinarith [mul_le_mul_of_nonneg_left (szekeres_mul_integral_le ha hab.le) ha.le,
    mul_lt_mul_of_pos_right hab (mul_pos hb hIa)]

/-- `v ≤ v²/∫₀^v t/(e^t - 1) dt ≤ e^v - 1` for `v > 0`, by Comment 19's bounds: near `0` the right
side of Canfield's (1.3) is `v + O(v²)`, the leading term of his Comment 7, and it tends to `∞`
with `v`. -/
private lemma szekeres_sq_div_integral_bounds {v : ℝ} (hv : 0 < v) :
    v ≤ v ^ 2 / (∫ t in (0 : ℝ)..v, t / (Real.exp t - 1)) ∧
      v ^ 2 / (∫ t in (0 : ℝ)..v, t / (Real.exp t - 1)) ≤ Real.exp v - 1 := by
  have hI := szekeres_integral_pos hv
  have hb := szekeres_integral_bounds hv
  have he : 0 < Real.exp v - 1 := by linarith [Real.add_one_le_exp v]
  rw [le_div_iff₀ hI, div_le_iff₀ hI]
  rw [div_le_iff₀ he] at hb
  constructor <;> nlinarith [hb.1, hb.2]

/-- For `u > 0`, the equation `v = u √(Li₂(1 - e^{-v}))` has exactly one positive solution.

By `Real.dilog_one_sub_exp_neg` the equation is Canfield's (1.3), `u² = φ(v)` with
`φ(v) = v²/∫₀^v t/(e^t - 1) dt`. Following Canfield's Remark, `φ` is increasing on `(0, ∞)`
(`szekeres_strictMonoOn`, from Comment 19), so the root is unique. It exists by the intermediate
value theorem, as `φ` is continuous and `v ≤ φ(v) ≤ e^v - 1`: `φ(log(1 + u²)) ≤ u² ≤ φ(u²)`. -/
theorem existsUnique_szekeresV {u : ℝ} (hu : 0 < u) :
    ∃! v : ℝ, 0 < v ∧ v = u * √(dilog (1 - Real.exp (-v))) := by
  set F : ℝ → ℝ := fun v ↦ v ^ 2 / ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1)
  have hiff (v : ℝ) (hv : 0 < v) : v = u * √(dilog (1 - Real.exp (-v))) ↔ F v = u ^ 2 := by
    rw [dilog_one_sub_exp_neg]
    have hI := szekeres_integral_pos hv
    constructor
    · intro h
      have h2 : v ^ 2 = u ^ 2 * ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) := by
        conv_lhs => rw [h]
        rw [mul_pow, Real.sq_sqrt hI.le]
      simp only [F, h2]
      field_simp
    · intro h
      have h2 : ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) = (v / u) ^ 2 := by
        simp only [F] at h
        field_simp at h ⊢
        linarith
      rw [h2, Real.sqrt_sq (_root_.div_pos hv hu).le]
      field_simp
  have hcont : ContinuousOn F (Set.Ioi 0) :=
    (continuous_pow 2).continuousOn.div
      (intervalIntegral.continuous_primitive
        dilog_intervalIntegrable_div_exp_sub_one 0).continuousOn
      fun v hv ↦ (szekeres_integral_pos hv).ne'
  have hlo : 0 < Real.log (1 + u ^ 2) := Real.log_pos (by nlinarith)
  have hlohi : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2)]
  have hFlo : F (Real.log (1 + u ^ 2)) ≤ u ^ 2 := by
    have := (szekeres_sq_div_integral_bounds hlo).2
    rwa [Real.exp_log (by positivity), add_sub_cancel_left] at this
  have hFhi : u ^ 2 ≤ F (u ^ 2) := (szekeres_sq_div_integral_bounds (by positivity)).1
  obtain ⟨v, hv, hFv⟩ := intermediate_value_Icc hlohi
    (hcont.mono fun x hx ↦ hlo.trans_le hx.1) ⟨hFlo, hFhi⟩
  have hv0 : 0 < v := hlo.trans_le hv.1
  refine ⟨v, ⟨hv0, (hiff v hv0).2 hFv⟩, fun w ⟨hw, hweq⟩ ↦ ?_⟩
  exact szekeres_strictMonoOn.injOn hw hv0 (((hiff w hw).1 hweq).trans hFv.symm)

theorem szekeresV_pos {u : ℝ} (hu : 0 < u) : 0 < szekeresV u := by
  have h := (existsUnique_szekeresV hu).exists
  rw [szekeresV, dite_eq_left h]
  exact h.choose_spec.1

theorem szekeresV_eq {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(dilog (1 - Real.exp (-szekeresV u))) := by
  have h := (existsUnique_szekeresV hu).exists
  rw [szekeresV, dite_eq_left h]
  exact h.choose_spec.2

/-- The equation of `v` in Canfield's form (1.3): `u² ∫₀^v t/(e^t - 1) dt = v²`, the square of
`szekeresV_eq` with `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt` (`Real.dilog_one_sub_exp_neg`). -/
theorem sq_mul_integral_szekeresV {u : ℝ} (hu : 0 < u) :
    u ^ 2 * ∫ t in (0 : ℝ)..szekeresV u, t / (Real.exp t - 1) = szekeresV u ^ 2 := by
  have h := szekeresV_eq hu
  rw [dilog_one_sub_exp_neg] at h
  conv_rhs => rw [h]
  rw [mul_pow, Real.sq_sqrt (szekeres_integral_pos (szekeresV_pos hu)).le]

/-- The equation of `v` in the form `v = u √(-v²/2 - Li₂(1 - e^v))`: `szekeresV_eq` with Landen's
identity `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`
(`Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`). -/
theorem szekeresV_eq_mul_sqrt_dilog_one_sub_exp {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(-szekeresV u ^ 2 / 2 - dilog (1 - Real.exp (szekeresV u))) := by
  have h := dilog_one_sub_exp_add_dilog_one_sub_exp_neg (szekeresV u)
  rw [show -szekeresV u ^ 2 / 2 - dilog (1 - Real.exp (szekeresV u)) =
    dilog (1 - Real.exp (-szekeresV u)) by linarith]
  exact szekeresV_eq hu

/-- `v(u)` solves Canfield's equation (1.3), so that the proof of `Nat.Szekeres.IsSolution.szekeres`
applies to it. -/
private lemma szekeres_isSolution : Szekeres.IsSolution szekeresV := fun _u hu ↦
  ⟨szekeresV_pos hu, sq_mul_integral_szekeresV hu⟩

/-- **Szekeres's formula** (Canfield's Theorem): for every `ε > 0`, uniformly for `n ≥ m^(1/6)`,
`q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))` with `u = n/√m`. -/
theorem partitionNumberAtMost_szekeres {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) :=
  szekeres_isSolution.szekeres hε

/-- Szekeres's formula uniformly for `n ≥ 1`, with the error `O(m^(-1/6+ε) + 1/n)` (Canfield's
remark after his Theorem). -/
theorem partitionNumberAtMost_szekeres_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n →
      ∃ E : ℝ, |E| ≤ C * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) :=
  szekeres_isSolution.szekeres_of_one_le hε

/-- Szekeres's formula as an asymptotic equivalence: along any `n(m)` with `n(m) ≥ m^(1/6)`,
`q(m, n(m)) ~ (f(u)/m) exp(√m g(u))`, `u = n(m)/√m`. -/
theorem isEquivalent_partitionNumberAtMost_szekeres {k : ℕ → ℕ} (hk : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 6 : ℝ) ≤ k m) :
    (fun m : ℕ ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m : ℕ ↦ szekeresF (k m / √m) / m * Real.exp (√m * szekeresG (k m / √m)) :=
  szekeres_isSolution.isEquivalent hk

end Nat
