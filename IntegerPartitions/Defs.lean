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
# The definitions of the main statements

The definitions that the statements of `palomar/` use, in marked blocks that
`scripts/sync_challenge_defs.py` copies word for word into the Challenges. A Challenge declares them
again and imports only Mathlib, so this module imports only Mathlib, the same modules as every
Challenge, and the blocks of a Challenge follow one another here as they do there. Their theory is
in the modules named with each block.

* `partitions`: the partition function `p(m)` (`Nat.partitionNumber`), the partitions of `m` into
  at most `n` parts (`Nat.Partition.atMostParts`) and their number `q(m, n)`
  (`Nat.partitionNumberAtMost`) (`Basic.lean`, `Recurrence/`, `Conjugation/`);
* `dilog`: the real dilogarithm `Real.dilog` (`Dilogarithm/`);
* `szekeres`: the functions `v`, `f` and `g` of Szekeres's formula (`Nat.szekeresV`,
  `Nat.szekeresF`, `Nat.szekeresG`) (`Szekeres/`).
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
