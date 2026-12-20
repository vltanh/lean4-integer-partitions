# Shorter proofs

Arguments shorter or simpler than those of the sources, noticed while following them. The library
follows the sources unless the status says "in the library".

Status:

- "in the library": the library uses the argument;
- "sketch": described here, neither written out in full nor checked in Lean.

Full references are in [REFERENCES.md](REFERENCES.md).

## The partition function

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 1 | the Hardy–Ramanujan formula, [`Nat.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/Basic.lean#L115) | the central arc `\|θ\| ≤ t`, as Brassesco and Meyroneinc's arc `A₁` with `a = 1`, in place of Flajolet and Sedgewick's `\|θ\| ≤ n^(-7/10)`: the same transformation of the eta function and the same dominated convergence apply, and the bound off the arc becomes `e^(-c√n)` with less algebra of real powers | sketch |
| 2 | the Hardy–Ramanujan formula | a corollary of Szekeres's formula (Canfield 1997, Corollary 1), about 250 to 400 lines given the formula; not used, since Erdős and Lehner's limit law needs the Hardy–Ramanujan formula on its own | sketch |
| 3 | Euler's recurrence, [`Nat.partitionNumber_eq_sum_pentagonal`](../IntegerPartitions/EulerRecurrence/Basic.lean#L154) | Mathlib's generating function of partitions with restricted parts (`Nat.Partition.hasProd_powerSeriesMk_card_restricted`), with every part allowed, in place of re-indexing the general generating function | in the library |
| 4 | `p(2) = 2` | it follows from the recurrence of `q(m, n)`, or from Euler's recurrence at `m = 2`, instead of listing the partitions | sketch |

## Erdős and Lehner

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 5 | partitions into few parts, [`Nat.erdosLehner_fewParts`](../IntegerPartitions/ErdosLehner/FewParts.lean#L291) | a sandwich that avoids their Lemmas 4.2 and 4.4: adding `k - i` to the `i`-th largest part maps the partitions of `m` into exactly `k` parts injectively to the partitions of `m + C(k, 2)` into `k` distinct parts, so that `q ≤ C(m + C(k, 2) - 1, k - 1)/k!`, and the partitions into `k` distinct parts give the lower bound | sketch |
| 6 | the compositions with a repeated part, in the same theorem | merging the two equal parts `h` into one part `2h - 1` is an injection, which gives `C(m - 2, k - 2)` for each pair of positions without a sum over `h` | sketch (a similar injection was checked in Lean, then replaced by Canfield's count) |
| 7 | the limit law, [`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`](../IntegerPartitions/ErdosLehner/LimitLaw.lean#L88) | Newton's identities (`MvPolynomial.mul_esymm_eq_sum`) give `S_r → λ^r/r!` from the power sums directly, without ordered tuples | sketch |
| 8 | the limit law | any split point between `√m log m` and `m^(3/4)` divided by a power of `log m` works; `m^(2/3)` gives an error `O(m^(-1/6))` and avoids the estimates with powers of `log m` | sketch |

## Szekeres's formula (Canfield's proof)

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 9 | Step 21 | the elementary bound `p(ν) ≤ exp(π √(2ν/3))` ([`Nat.partitionNumber_le_exp`](../IntegerPartitions/UpperBound/Basic.lean#L153)) in place of the bound drawn from the induction hypothesis | sketch |
| 10 | Steps 15 and 19 | the inequality `Δ ≥ (α - β)(1 - e^(-v))/n` of Step 19 holds for every `u`, so that Step 15 is a special case of it | sketch |

## The dilogarithm

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 11 | [`Real.dilog_one`](../IntegerPartitions/Dilogarithm/Basic.lean#L102), `Li₂(1) = π²/6` | termwise integration at `z = ±1`, justified by the summable `L¹` norms `\|z\|^(k+1)/(k+1)²`, with no Abel limit theorem | in the library |
