module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Int

/-!
# Challenge: Szekeres's asymptotic formula for partitions into at most `n` parts

The real dilogarithm with the facts that Szekeres's formula uses, and the formula for the number
`q(m, n)` of partitions of `m` into at most `n` parts, after

* [C] E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6: the Theorem (Szekeres), its proof (Steps
  1-22 and the Comments), the Remark that follows it, and the equation (1.3);
* [S] G. Szekeres, *An asymptotic formula in the theory of partitions*, Quart. J. Math. Oxford (2)
  2 (1951), 85-108; *Some asymptotic formulae in the theory of partitions (II)*, Quart. J. Math.
  Oxford (2) 4 (1953), 96-111: the formula.

## Conventions

* `Real.dilog z = Li₂(z) = -∫₀^z log(1 - t)/t dt`, with Mathlib's `Real.log`, which is
  `log |x|` for `x < 0` and `0` at `0`; `hasSum_dilog` shows that it is `∑_{k ≥ 1} z^k/k²` on
  `[-1, 1]`.
* For `u > 0`, `szekeresV u` is the positive solution `v` of `v = u √(Li₂(1 - e^{-v}))`
  (`existsUnique_szekeresV`, `szekeresV_pos`, `szekeresV_eq`); by `dilog_one_sub_exp_neg` the
  equation is [C, (1.3)], `u² ∫₀^v t/(e^t - 1) dt = v²` (`sq_mul_integral_szekeresV`), and by
  Landen's identity it is `v = u √(-v²/2 - Li₂(1 - e^v))`. For `u ≤ 0`, where the equation has no
  positive solution, `szekeresV u = 0`.
* With `v = v(u)`, `szekeresF u = f(u) = v / (2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)` and
  `szekeresG u = g(u) = 2v/u - u log(1 - e^{-v})`, Szekeres's functions as [C] writes them.
* A partition of `m` is Mathlib's `Nat.Partition m`, and `Nat.partitionNumberAtMost m n = q(m, n)`
  the number of those with at most `n` parts. `x ^ (y : ℝ)` is the real power.

## Statements

* `hasSum_dilog`, `dilog_one`: `Li₂(z) = ∑_{k ≥ 1} z^k/k²` for `|z| ≤ 1`, and `Li₂(1) = π²/6`.
* `dilog_one_sub_exp_neg`: `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`.
* `dilog_one_sub_exp_add_dilog_one_sub_exp_neg` (Landen's identity at `z = 1 - e^v`):
  `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`.
* `existsUnique_szekeresV`, `szekeresV_pos`, `szekeresV_eq`, `sq_mul_integral_szekeresV`,
  `szekeresV_eq_mul_sqrt_dilog_one_sub_exp`: the equation of `v` and its unique positive solution.
* `partitionNumberAtMost_szekeres` ([C, Theorem]): for every `ε > 0`, uniformly for
  `n ≥ m^(1/6)`, `q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))` with `u = n/√m`.
* `partitionNumberAtMost_szekeres_of_one_le` ([C, the Remark after the Theorem]): the same
  uniformly for `n ≥ 1`, with the error `O(m^(-1/6+ε) + 1/n)`.
* `isEquivalent_partitionNumberAtMost_szekeres`: `q(m, n(m)) ~ (f(u)/m) exp(√m g(u))`,
  `u = n(m)/√m`, along any `n(m) ≥ m^(1/6)`.

The definitions are copied word for word from `IntegerPartitions/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in `palomar/Szekeres/Solution.lean`.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS: partitions

namespace Nat

open Finset

namespace Partition

/-- The finset of partitions of `m` into at most `n` parts. -/
def atMostParts (m n : ℕ) : Finset m.Partition :=
  univ.filter fun p ↦ p.parts.card ≤ n

end Partition

/-- The partition function `p(m)`: the number of partitions of `m`. -/
def partitionNumber (m : ℕ) : ℕ :=
  Fintype.card m.Partition

/-- The number `q(m, n)` of partitions of `m` into at most `n` parts. -/
def partitionNumberAtMost (m n : ℕ) : ℕ :=
  #(Partition.atMostParts m n)

end Nat

-- END SHARED DEFINITIONS: partitions

-- BEGIN SHARED DEFINITIONS: dilog

namespace Real

/-- The real dilogarithm `Li₂(z) = -∫₀^z log(1 - t)/t dt`. For `z ≤ 1` this is the dilogarithm,
`∑_{k ≥ 1} z^k/k²` on `[-1, 1]`. For `z > 1`, Mathlib's `Real.log` is `log |1 - t|`, and the
integral is the real part of the complex dilogarithm. The integrand at `t = 0` is
`Real.log 1 / 0 = 0`, which does not change the integral. -/
noncomputable def dilog (z : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..z, Real.log (1 - t) / t

end Real

-- END SHARED DEFINITIONS: dilog

-- BEGIN SHARED DEFINITIONS: szekeres

namespace Nat

open Real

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

end Nat

-- END SHARED DEFINITIONS: szekeres

namespace SzekeresChallenge

open Filter Real Asymptotics Nat

/-- `Li₂(z) = ∑_{k ≥ 1} z^k/k²` for `|z| ≤ 1`. -/
theorem hasSum_dilog {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2) (dilog z) := by
  sorry

/-- `Li₂(1) = π²/6`. -/
theorem dilog_one : dilog 1 = π ^ 2 / 6 := by
  sorry

/-- `Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`. -/
theorem dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp (-v)) = ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) := by
  sorry

/-- **Landen's identity** at `z = 1 - e^v`: `Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2`. -/
theorem dilog_one_sub_exp_add_dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp v) + dilog (1 - Real.exp (-v)) = -v ^ 2 / 2 := by
  sorry

/-- For `u > 0`, the equation `v = u √(Li₂(1 - e^{-v}))` has exactly one positive solution. -/
theorem existsUnique_szekeresV {u : ℝ} (hu : 0 < u) :
    ∃! v : ℝ, 0 < v ∧ v = u * √(dilog (1 - Real.exp (-v))) := by
  sorry

/-- `v(u) > 0` for `u > 0`. -/
theorem szekeresV_pos {u : ℝ} (hu : 0 < u) : 0 < szekeresV u := by
  sorry

/-- `v(u)` solves `v = u √(Li₂(1 - e^{-v}))` for `u > 0`. -/
theorem szekeresV_eq {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(dilog (1 - Real.exp (-szekeresV u))) := by
  sorry

/-- The equation of `v` in Canfield's form (1.3): `u² ∫₀^v t/(e^t - 1) dt = v²`. -/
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
Remark after his Theorem). -/
theorem partitionNumberAtMost_szekeres_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n →
      ∃ E : ℝ, |E| ≤ C * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) := by
  sorry

/-- Szekeres's formula as an asymptotic equivalence: along any `n(m)` with `n(m) ≥ m^(1/6)`,
`q(m, n(m)) ~ (f(u)/m) exp(√m g(u))`, `u = n(m)/√m`. -/
theorem isEquivalent_partitionNumberAtMost_szekeres {k : ℕ → ℕ}
    (hk : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 6 : ℝ) ≤ k m) :
    (fun m : ℕ ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m : ℕ ↦ szekeresF (k m / √m) / m * Real.exp (√m * szekeresG (k m / √m)) := by
  sorry

end SzekeresChallenge
