# Integer partitions in Lean 4

Status: in progress. The statements are being written; most proofs are still `sorry`.

A Lean 4 package, built on Mathlib, about the partition function `p(m)` and the number
`q(m, n)` of partitions of `m` into at most `n` parts. It is planned to prove:

- the recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)` with its boundary values, and the
  conjugation bijection between partitions into at most `n` parts and partitions into parts of size
  at most `n`;
- Euler's recurrence `p(m) = Σ_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)` over the generalized pentagonal
  numbers, from the pentagonal number theorem;
- the elementary bound `log p(m) ≤ π √(2m/3)`, hence `q(m, n) ≤ p(m) ≤ exp(π √(2m/3))`;
- the Hardy-Ramanujan asymptotic `p(m) ~ exp(π √(2m/3)) / (4 √3 m)`;
- Szekeres's asymptotic formula for `q(m, n)`, in terms of the real dilogarithm;
- the theorems of Erdős and Lehner on `q(m, n)`: the asymptotic `q(m, n) ~ C(m-1, n-1)/n!` for
  `n = o(m^(1/3))`, and the limit law of the number of parts of a random partition.

## Build

```
lake build
```

The Lean toolchain is pinned in `lean-toolchain` and Mathlib in `lakefile.toml`.

## License

Apache 2.0, see `LICENSE`.
