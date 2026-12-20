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
# Challenge: partitions into at most `n` parts

The number `q(m, n)` of partitions of `m` into at most `n` parts: its recurrence, its boundary
values, and the conjugation of partitions, which maps the partitions into at most `n` parts onto
the partitions into parts at most `n`, after

* [C] E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6: Step 1 and Comment 1;
* [EL] P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a
  positive integer*, Duke Math. J. 8 (1941), 335-345: p. 335.

## Conventions

* A partition of `m` is Mathlib's `Nat.Partition m`: a multiset `parts` of positive integers with
  sum `m`. `Nat.partitionNumber m = p(m)` is the number of them, `Nat.Partition.atMostParts m n`
  the finset of those with at most `n` parts, and `Nat.partitionNumberAtMost m n = q(m, n)` its
  cardinality.
* `Nat.Partition.restricted m (· ≤ n)` is Mathlib's finset of the partitions of `m` whose parts are
  all at most `n`, and `Nat.Partition.conjugate` Mathlib's conjugate partition, the transpose of
  the Young diagram.
* Subtraction of natural numbers is truncated; the statements use it only where it does not
  truncate (`n ≥ 1`, `m ≥ n`).

## Statements

* `partitionNumberAtMost_eq_add` ([C, Step 1 and Comment 1]):
  `q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m`.
* The boundary values: `q(0, n) = 1`, `q(m, 0) = 0` for `m > 0`, `q(m, 1) = 1`, and
  `q(m, n) = p(m)` for `n ≥ m`; `q(m, n) ≤ p(m)`.
* `card_parts_conjugate`: the conjugate of a partition has as many parts as the largest part of the
  partition. `conjugate_mem_restricted_le_iff`: the conjugate has all its parts at most `n` if and
  only if the partition has at most `n` parts. `exists_equiv_conjugate`: conjugation is a
  bijection from the partitions into at most `n` parts onto those into parts at most `n`.
  `partitionNumberAtMost_eq_card_restricted`: so `q(m, n)` is also the number of partitions of `m`
  into parts at most `n`, which [EL, p. 335] recall as easily seen.

The definitions are copied word for word from `IntegerPartitions/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in
`palomar/PartitionsAtMost/Solution.lean`.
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

namespace PartitionsAtMostChallenge

open Finset Nat Nat.Partition

/-- **The recurrence** ([C, Step 1 and Comment 1]): `q(m, n) = q(m, n - 1) + q(m - n, n)` for
`1 ≤ n ≤ m`. -/
theorem partitionNumberAtMost_eq_add {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    partitionNumberAtMost m n =
      partitionNumberAtMost m (n - 1) + partitionNumberAtMost (m - n) n := by
  sorry

/-- `q(0, n) = 1`: the empty partition. -/
theorem partitionNumberAtMost_zero_left (n : ℕ) : partitionNumberAtMost 0 n = 1 := by
  sorry

/-- `q(m, 0) = 0` for `m > 0`. -/
theorem partitionNumberAtMost_zero_right {m : ℕ} (hm : 0 < m) : partitionNumberAtMost m 0 = 0 := by
  sorry

/-- `q(m, 1) = 1`: the only partition into at most one part is `m` itself (the empty partition
when `m = 0`). -/
theorem partitionNumberAtMost_one_right (m : ℕ) : partitionNumberAtMost m 1 = 1 := by
  sorry

/-- `q(m, n) = p(m)` for `n ≥ m`: every partition of `m` has at most `m` parts. -/
theorem partitionNumberAtMost_of_le {m n : ℕ} (h : m ≤ n) :
    partitionNumberAtMost m n = partitionNumber m := by
  sorry

/-- `q(m, n) ≤ p(m)`. -/
theorem partitionNumberAtMost_le_partitionNumber (m n : ℕ) :
    partitionNumberAtMost m n ≤ partitionNumber m := by
  sorry

/-- The number of parts of the conjugate partition is the largest part of the partition (`0` for
the empty partition). -/
theorem card_parts_conjugate {m : ℕ} (p : m.Partition) : p.conjugate.parts.card = p.parts.sup := by
  sorry

/-- The parts of `p.conjugate` are all at most `n` if and only if `p` has at most `n` parts. -/
theorem conjugate_mem_restricted_le_iff {m n : ℕ} {p : m.Partition} :
    p.conjugate ∈ restricted m (· ≤ n) ↔ p ∈ atMostParts m n := by
  sorry

/-- **Conjugation** is a bijection from the partitions of `m` into at most `n` parts onto the
partitions of `m` whose parts are all at most `n`. -/
theorem exists_equiv_conjugate (m n : ℕ) :
    ∃ e : atMostParts m n ≃ restricted m (· ≤ n),
      ∀ p, (e p : m.Partition) = (p : m.Partition).conjugate := by
  sorry

/-- `q(m, n)` is the number of partitions of `m` whose parts are all at most `n` ([EL, p. 335]).
-/
theorem partitionNumberAtMost_eq_card_restricted (m n : ℕ) :
    partitionNumberAtMost m n = #(restricted m (· ≤ n)) := by
  sorry

end PartitionsAtMostChallenge
