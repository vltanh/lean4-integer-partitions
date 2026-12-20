module

public import IntegerPartitions.Basic
public import IntegerPartitions.Dilogarithm.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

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

/-- For `u > 0`, the equation `v = u √(Li₂(1 - e^{-v}))` has exactly one positive solution. -/
theorem existsUnique_szekeresV {u : ℝ} (hu : 0 < u) :
    ∃! v : ℝ, 0 < v ∧ v = u * √(dilog (1 - Real.exp (-v))) := by
  sorry

theorem szekeresV_pos {u : ℝ} (hu : 0 < u) : 0 < szekeresV u := by
  have h := (existsUnique_szekeresV hu).exists
  rw [szekeresV, dite_eq_left h]
  exact h.choose_spec.1

theorem szekeresV_eq {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(dilog (1 - Real.exp (-szekeresV u))) := by
  have h := (existsUnique_szekeresV hu).exists
  rw [szekeresV, dite_eq_left h]
  exact h.choose_spec.2

/-- The equation of `v` in Canfield's form: `u² ∫₀^v t/(e^t - 1) dt = v²`. -/
theorem sq_mul_integral_szekeresV {u : ℝ} (hu : 0 < u) :
    u ^ 2 * ∫ t in (0 : ℝ)..szekeresV u, t / (Real.exp t - 1) = szekeresV u ^ 2 := by
  sorry

/-- The equation of `v` in the form `v = u √(-v²/2 - Li₂(1 - e^v))`. -/
theorem szekeresV_eq_mul_sqrt_dilog_one_sub_exp {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(-szekeresV u ^ 2 / 2 - dilog (1 - Real.exp (szekeresV u))) := by
  sorry

/-- **Szekeres's formula** (Canfield's Theorem): for every `ε > 0`, uniformly for `n ≥ m^(1/6)`,
`q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))` with `u = n/√m`. -/
theorem partitionNumberAtMost_szekeres {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) := by
  sorry

/-- Szekeres's formula uniformly for `n ≥ 1`, with the error `O(m^(-1/6+ε) + 1/n)` (Canfield's
remark after his Theorem). -/
theorem partitionNumberAtMost_szekeres_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n →
      ∃ E : ℝ, |E| ≤ C * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) := by
  sorry

/-- Szekeres's formula as an asymptotic equivalence: along any `n(m)` with `n(m) ≥ m^(1/6)`,
`q(m, n(m)) ~ (f(u)/m) exp(√m g(u))`, `u = n(m)/√m`. -/
theorem isEquivalent_partitionNumberAtMost_szekeres {k : ℕ → ℕ} (hk : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 6 : ℝ) ≤ k m) :
    (fun m : ℕ ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m : ℕ ↦ szekeresF (k m / √m) / m * Real.exp (√m * szekeresG (k m / √m)) := by
  sorry

end Nat
