# Shorter proofs

Arguments shorter or simpler than those of the sources, noticed while following them. The library
follows the sources unless the status says "in the library".

Status:

- "in the library": the library uses the argument;
- "in the library, not used": proved in Lean as a theorem of its own, which the proofs that follow
  the sources do not use;
- "sketch": described here, neither written out in full nor checked in Lean.

Full references are in [REFERENCES.md](REFERENCES.md).

## The partition function

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 1 | the Hardy–Ramanujan formula, [`Nat.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/Basic.lean#L160) | the central arc in the variable `t = -log q` of the circle, with their (67), in place of Flajolet and Sedgewick's (68) in `1 - q` and their Gaussian approximation in the angle `θ`: in that variable the main part `π²/(6z) + nz` of the exponent is a rational function of `θ`, whose expansion about the real axis is exact, `N₁ + N₂ + is(N₂ - N₁) - u²/(1 + is)`, so that no cubic error term is bounded and the constant `-π²/12` of (68) does not arise; dominated convergence then gives the Gaussian integral, [`Nat.HardyRamanujan.LogVariable.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/LogVariable.lean#L518) | in the library, not used |
| 2 | the Hardy–Ramanujan formula by the proof of item 1, [`Nat.HardyRamanujan.LogVariable.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/LogVariable.lean#L518) | the central arc `\|θ\| ≤ t'`, as Brassesco and Meyroneinc's arc `A₁` with `a = 1`, in place of Flajolet and Sedgewick's `\|θ\| ≤ n^(-7/10)`: on it `\|arg z\| ≤ π/4`, so that (67) and the dominated convergence of item 1 apply, and the bound off the arc becomes `e^(-c√n)` with less algebra of real powers | sketch |
| 3 | the Hardy–Ramanujan formula and the generating function at `x = e^(-t)`, [`Nat.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/Basic.lean#L160), [`Nat.isEquivalent_tsum_partitionNumber_mul_exp`](../IntegerPartitions/HardyRamanujan/Basic.lean#L74) | the modular transformation (70) in place of the Mellin expansion (67): on the real axis the ratio of `Σ p(m) e^(-mt)` to `√(t/(2π)) exp(π²/(6t))` is `e^(-t/24) P(e^(-4π²/t))`; on the circle `\|q\| = e^(-π/√(6n))` (70) gives the integrand on the central arc exactly, `√(t/2π) e^(2N) · √(1 + is) exp(-u²/(1 + is)) e^(-z/24) P(e^(-4π²/z))`, and the prefactor is exactly the main term; no Mellin transform, no zeta function and no contour shift, [`Nat.HardyRamanujan.Modular.isEquivalent_partitionNumber`](../IntegerPartitions/HardyRamanujan/ModularProof.lean#L152), [`Nat.HardyRamanujan.Modular.isEquivalent_tsum_partitionNumber_mul_exp`](../IntegerPartitions/HardyRamanujan/ModularProof.lean#L114) | in the library, not used |
| 4 | the bound off the central arc on the circle `\|q\| = e^(-π/√(6n))` of item 3, [`Nat.HardyRamanujan.Modular.norm_integral_tail_le`](../IntegerPartitions/HardyRamanujan/ModularProof.lean#L45) | with no modular transformation off the real axis: the first step of Brassesco and Meyroneinc's proof of (4.8), [`Nat.HardyRamanujan.norm_genFun_le_exp`](../IntegerPartitions/HardyRamanujan/Concentration.lean#L89), and the decrease of `\|exp(w/(1 - w))\|` along the circle, [`Nat.HardyRamanujan.le_concentration`](../IntegerPartitions/HardyRamanujan/Concentration.lean#L157), make the tails `O(n^(3/4) e^(-c n^(1/10)))` against the main term, [`Nat.HardyRamanujan.tendsto_concentrationBound_div`](../IntegerPartitions/HardyRamanujan/Concentration.lean#L275) | in the library, not used |
| 5 | the Hardy–Ramanujan formula | a corollary of Szekeres's formula (Canfield 1997, Corollary 1), about 250 to 400 lines given the formula; not used, since Erdős and Lehner's limit law needs the Hardy–Ramanujan formula on its own | sketch |
| 6 | Euler's recurrence, [`Nat.partitionNumber_eq_sum_pentagonal`](../IntegerPartitions/EulerRecurrence/Basic.lean#L150) | Mathlib's generating function of partitions with restricted parts (`Nat.Partition.hasProd_powerSeriesMk_card_restricted`), with every part allowed, in place of re-indexing the general generating function | in the library |
| 7 | `p(2) = 2` | it follows from the recurrence of `q(m, n)`, or from Euler's recurrence at `m = 2`, instead of listing the partitions | sketch |

## Erdős and Lehner

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 8 | partitions into few parts, [`Nat.erdosLehner_fewParts`](../IntegerPartitions/ErdosLehner/FewParts.lean#L332) | a sandwich that avoids their Lemmas 4.2 and 4.4: adding `k - i` to the `i`-th largest part maps the partitions of `m` into exactly `k` parts injectively to the partitions of `m + C(k, 2)` into `k` distinct parts, so that `q ≤ C(m + C(k, 2) - 1, k - 1)/k!`, and the partitions into `k` distinct parts give the lower bound | sketch |
| 9 | the compositions with a repeated part, in the same theorem | merging the two equal parts `h` into one part `2h - 1` is an injection, which gives `C(m - 2, k - 2)` for each pair of positions without a sum over `h` | sketch (a similar injection was checked in Lean, then replaced by Canfield's count) |
| 10 | the limit law, [`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`](../IntegerPartitions/ErdosLehner/LimitLaw.lean#L89) | Newton's identities (`MvPolynomial.mul_esymm_eq_sum`) give `S_r → λ^r/r!` from the power sums directly, without ordered tuples | sketch |
| 11 | the limit law | any split point between `√m log m` and `m^(3/4)` divided by a power of `log m` works; `m^(2/3)` gives an error `O(m^(-1/6))` and avoids the estimates with powers of `log m` | sketch |

## Szekeres's formula (Canfield's proof)

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 12 | Canfield's `∫₀^∞ t/(e^t - 1) dt = π²/6` (Comment 17), [`Nat.Szekeres.tendsto_primitive`](../IntegerPartitions/Szekeres/Equation.lean#L196) | `∫₀^v t/(e^t - 1) dt = Li₂(1 - e^(-v))` ([`Real.dilog_one_sub_exp_neg`](../IntegerPartitions/Dilogarithm/Basic.lean#L125)) and `Li₂(z) → Li₂(1) = π²/6` as `z → 1⁻` by Abel's theorem ([`Real.tendsto_dilog_nhdsLT_one`](../IntegerPartitions/Dilogarithm/Basic.lean#L110)), in place of the termwise integration of `∑_{m ≥ 1} t e^(-mt)` | in the library, not used |
| 13 | Canfield's Step 7 and Comment 15, which use `v = u² + O(u⁴)` for small `u` | `v ≥ u² - u⁴` for every `u > 0` by the argument of Comment 19, `v ≥ log(1 + u²) ≥ 1 - 1/(1 + u²)` ([`Nat.Szekeres.IsSolution.sq_sub_le`](../IntegerPartitions/Szekeres/Estimates.lean#L394)), with `v ≤ u²`, in place of Comment 7's expansion `v = u² - u⁴/4 + O(u⁶)` | in the library, not used |
| 14 | Canfield's Steps 13 to 18, [`Nat.Szekeres.IsSolution.T_expansion`](../IntegerPartitions/Szekeres/Comments.lean#L1352) | one set of bounds for every `u > 0`, `\|g''\| ≤ 2/u`, `\|g'''\| ≤ 14/u²`, `\|a'\| ≤ 4/u + 2`, `\|a''\| ≤ 306(1 + 1/u²)`, gives `log T1 = -v + s A1 + O((u² + u³ + u⁴) s²)` and `log T2 = -g' + s A2 + O((1 + 1/u²) s²)` for all `u`, whose weighted sum in the product expansion is `O(1/m)` ([`Nat.Szekeres.IsSolution.T_expansion_uniform`](../IntegerPartitions/Szekeres/Taylor.lean#L1026)): no split at `ε₀`, and neither (3.8) for `g''`, `g'''`, `a''` nor (3.6) for `g''`, `g'''`, `a'`, `a''` | in the library, not used |
| 15 | Step 21 | the elementary bound `p(ν) ≤ exp(π √(2ν/3))` ([`Nat.partitionNumber_le_exp`](../IntegerPartitions/UpperBound/Basic.lean#L158)) in place of the bound drawn from the induction hypothesis | sketch |
| 16 | Steps 15 and 19 | the inequality `Δ ≥ (α - β)(1 - e^(-v))/n` of Step 19 holds for every `u`, so that Step 15 is a special case of it | sketch |

## The dilogarithm

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 17 | [`Real.dilog_one`](../IntegerPartitions/Dilogarithm/Basic.lean#L100), `Li₂(1) = π²/6` | termwise integration at `z = ±1`, justified by the summable `L¹` norms `\|z\|^(k+1)/(k+1)²`, with no Abel limit theorem | in the library |
