# Integer partitions in Lean 4

Status: every theorem below is proved; the proofs use only `propext`, `Classical.choice` and
`Quot.sound`.

A Lean 4 package, built on Mathlib, about the partition function `p(m)` and the number
`q(m, n)` of partitions of `m` into at most `n` parts.

| Theorem | Lean | Argument |
| --- | --- | --- |
| `q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m`, with the boundary values | `Nat.partitionNumberAtMost_eq_add` | Canfield 1997, Step 1 and Comment 1 |
| partitions into at most `n` parts and into parts at most `n` are in bijection | `Nat.Partition.atMostPartsEquivRestricted` | conjugation of Ferrers diagrams |
| `p(m) = Σ_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)` | `Nat.partitionNumber_eq_sum_pentagonal` | Mathlib's pentagonal number theorem and partition generating function |
| `log p(m) ≤ π √(2m/3)` | `Nat.partitionNumber_le_exp` | the generating-function bound |
| `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` (Hardy-Ramanujan) | `Nat.isEquivalent_partitionNumber` | saddle point, Flajolet and Sedgewick 2009, Sec. VIII.6, with Mathlib's transformation of Dedekind's eta function; the bound off the central arc, which Flajolet and Sedgewick only sketch, is that of Brassesco and Meyroneinc 2020, (4.8) |
| the real dilogarithm and Landen's identity | `Real.dilog`, `Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg` | termwise integration; substitution |
| `q(m, n) ~ C(m - 1, n - 1)/n!` for `n = o(m^(1/3))` | `Nat.erdosLehner_fewParts` | Erdős and Lehner 1941, Sec. 4, with Canfield 1997, Comment 5, for the compositions with a repeated part |
| the limit law of the number of parts | `Nat.tendsto_partitionNumberAtMost_div_partitionNumber` | Erdős and Lehner 1941, Secs. 1-3, with Bonferroni's inequalities |
| Szekeres's asymptotic formula for `q(m, n)`, `n ≥ m^(1/6)` | `Nat.partitionNumberAtMost_szekeres` | Canfield 1997, with the Reversion Theorem through Mathlib's analytic inverse function theorem |

Departures from the sources, each written in the docstring of its theorem: in Erdős and Lehner's
limit law, the sum is split at `√m log² m` rather than at `m^(3/4)`, where the error is `O(1)`, not
`o(1)`; in their few-parts theorem, the case `s = n/2` of (4.43), which the paper omits, is bounded
by the injection of (4.44), and Lemma 4.2 is stated with the constant its proof gives. In
Canfield's proof of Szekeres's formula: the error of the product expansion of Step 18 is `O(1/m)`,
not the printed `O(u e^{-v}/m)`; Comment 5 is applied at `M = m + C(n+1, 2)`, which its count
requires; part (iii) of the Lemma of Step 21 is used additively, since dividing by `P(n, k_1)`
makes the constants circular; and Comments 17 to 20 treat `u ≥ ε_0`, where the text prints
`u ≤ ε_0`.

## Layout

- `IntegerPartitions/Basic.lean`: `p(m)` (`Nat.partitionNumber`) and `q(m, n)`
  (`Nat.partitionNumberAtMost`).
- `IntegerPartitions/Recurrence/`: the recurrence of `q(m, n)` and its boundary values.
- `IntegerPartitions/Conjugation/`: the conjugation bijection.
- `IntegerPartitions/EulerRecurrence/`: Euler's recurrence for `p(m)`.
- `IntegerPartitions/UpperBound/`: the elementary bound.
- `IntegerPartitions/HardyRamanujan/`: the Hardy-Ramanujan formula.
- `IntegerPartitions/Dilogarithm/`: the real dilogarithm `Real.dilog`.
- `IntegerPartitions/Szekeres/`: Szekeres's formula.
- `IntegerPartitions/ErdosLehner/`: the theorems of Erdős and Lehner.

## Build

```
lake build
```

The Lean toolchain is pinned in `lean-toolchain` and Mathlib in `lakefile.toml`.

## License

Apache 2.0, see `LICENSE`.
