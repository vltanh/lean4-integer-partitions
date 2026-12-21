# IntegerPartitions

[![Lean Action CI](https://github.com/vltanh/lean4-integer-partitions/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-integer-partitions/actions/workflows/lean_action_ci.yml)

A Lean 4 library of integer partitions:

- the number `q(m, n)` of partitions of `m` into at most `n` parts:
  - its recurrence and its boundary values;
  - conjugation, between at most `n` parts and parts at most `n`;
- the partition function `p(m)`:
  - Euler's pentagonal recurrence;
  - the elementary bound `log p(m) ≤ π √(2m/3)`;
  - the Hardy–Ramanujan formula `p(m) ~ exp(π √(2m/3)) / (4 √3 m)`;
- the real dilogarithm: its series, `Li₂(1) = π²/6`, and Landen's identity;
- the theorems of Erdős and Lehner:
  - partitions into few parts, `q(m, n) ~ C(m - 1, n - 1)/n!` for `n = o(m^(1/3))`;
  - the limit law of the number of parts of a random partition;
- Szekeres's asymptotic formula for `q(m, n)`, by Canfield's proof.

**Status.** Every result below is proved, and no theorem takes an unproved result as a hypothesis.
The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and fails otherwise.

**Not formalized.**

- Rademacher's convergent series for `p(m)`, and the terms of the Hardy–Ramanujan expansion beyond
  the first;
- Szekeres's own proofs (1951, 1953) of his formula;
- the complex dilogarithm.

## Results

Notation:

- `p(m)` is [`Nat.partitionNumber`](IntegerPartitions/Defs.lean#L50), the number of partitions of `m`;
- `q(m, n)` is [`Nat.partitionNumberAtMost`](IntegerPartitions/Defs.lean#L54), the number of partitions of `m` into at most `n` parts;
- `Li₂(z) = -∫₀^z log(1 - t)/t dt` is [`Real.dilog`](IntegerPartitions/Defs.lean#L69);
- `C = π √(2/3)`;
- for `u > 0`, `v = v(u) > 0` solves `v = u √(Li₂(1 - e^(-v)))`, and
  `f(u) = v / (2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^(-v))^(-1/2)`,
  `g(u) = 2v/u - u log(1 - e^(-v))` ([`Nat.szekeresV`](IntegerPartitions/Defs.lean#L85), [`Nat.szekeresF`](IntegerPartitions/Defs.lean#L89), [`Nat.szekeresG`](IntegerPartitions/Defs.lean#L94)).

All declarations are in Mathlib's namespaces `Nat`, `Nat.Partition` and `Real`; modules are relative
to [`IntegerPartitions/`](IntegerPartitions). The full references are in
[docs/REFERENCES.md](docs/REFERENCES.md).

### Partitions into at most `n` parts

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| `q(m, n) = q(m, n - 1) + q(m - n, n)` for `1 ≤ n ≤ m` | [`Nat.partitionNumberAtMost_eq_add`](IntegerPartitions/Recurrence/Basic.lean#L167) | Canfield (1997), Step 1, with the proof of Comment 1 | [`Recurrence/Basic`](IntegerPartitions/Recurrence/Basic.lean) |
| `q(0, n) = 1`, `q(m, 0) = 0` for `m > 0`, `q(m, 1) = 1`, `q(m, n) = p(m)` for `n ≥ m`, `q(m, n) ≤ p(m)` | [`Nat.partitionNumberAtMost_zero_left`](IntegerPartitions/Recurrence/Basic.lean#L51), [`Nat.partitionNumberAtMost_zero_right`](IntegerPartitions/Recurrence/Basic.lean#L55), [`Nat.partitionNumberAtMost_one_right`](IntegerPartitions/Recurrence/Basic.lean#L65), [`Nat.partitionNumberAtMost_of_le`](IntegerPartitions/Recurrence/Basic.lean#L41), [`Nat.partitionNumberAtMost_le_partitionNumber`](IntegerPartitions/Recurrence/Basic.lean#L31) | standard | [`Recurrence/Basic`](IntegerPartitions/Recurrence/Basic.lean) |
| conjugation is a bijection from the partitions of `m` into at most `n` parts onto those with parts at most `n` | [`Nat.Partition.atMostPartsEquivRestricted`](IntegerPartitions/Conjugation/Basic.lean#L69), [`Nat.partitionNumberAtMost_eq_card_restricted`](IntegerPartitions/Conjugation/Basic.lean#L86) | standard (the transpose of the Young diagram) | [`Conjugation/Basic`](IntegerPartitions/Conjugation/Basic.lean) |

### The partition function

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| Euler's recurrence: for `m ≥ 1`, `p(m) = Σ_{k ≠ 0} (-1)^(k-1) p(m - k(3k-1)/2)`, the terms with `k(3k-1)/2 > m` being zero | [`Nat.partitionNumber_eq_sum_pentagonal`](IntegerPartitions/EulerRecurrence/Basic.lean#L150); over all `k ≠ 0`: [`Nat.hasSum_pentagonal_partitionNumber`](IntegerPartitions/EulerRecurrence/Basic.lean#L170) | Euler; Mathlib's pentagonal number theorem | [`EulerRecurrence/Basic`](IntegerPartitions/EulerRecurrence/Basic.lean) |
| `p(m) ≤ exp(π √(2m/3))`, hence `q(m, n) ≤ exp(π √(2m/3))` | [`Nat.partitionNumber_le_exp`](IntegerPartitions/UpperBound/Basic.lean#L158), [`Nat.partitionNumberAtMost_le_exp`](IntegerPartitions/UpperBound/Basic.lean#L207) | Flajolet and Sedgewick (2009), Section VIII.6, (63) and (66) | [`UpperBound/Basic`](IntegerPartitions/UpperBound/Basic.lean) |
| the Hardy–Ramanujan formula, `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` | [`Nat.isEquivalent_partitionNumber`](IntegerPartitions/HardyRamanujan/Basic.lean#L160) | Hardy and Ramanujan (1918), (1.41); the proof of Flajolet and Sedgewick (2009), Section VIII.6 | [`HardyRamanujan/Basic`](IntegerPartitions/HardyRamanujan/Basic.lean) |
| `Σ p(m) e^(-mt) ~ √(t/(2π)) exp(π²/(6t))` as `t → 0+` | [`Nat.isEquivalent_tsum_partitionNumber_mul_exp`](IntegerPartitions/HardyRamanujan/Basic.lean#L74) | Flajolet and Sedgewick (2009), Section VIII.6, (67) at the leading order | [`HardyRamanujan/Basic`](IntegerPartitions/HardyRamanujan/Basic.lean) |
| `log P(e^(-t)) = π²/(6t) + ½ log t - log √(2π) - t/24 + O(t²)` on each sector `\|arg t\| ≤ π/2 - δ`, `P(q) = Σ p(m) q^m` | [`Nat.HardyRamanujan.norm_logGenFun_sub_le`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean#L792) | Flajolet and Sedgewick (2009), Section VIII.6, (67) | [`HardyRamanujan/MellinExpansion`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean) |
| `log P(q) = π²/(6(1 - q)) + ½ log(1 - q) - π²/12 - log √(2π) + O(1 - q)` for `q = e^(-t)`, `\|Im t\| ≤ Re t`, `\|t\| ≤ 1/2` | [`Nat.HardyRamanujan.exists_norm_logGenFun_sub_le_one_sub_exp`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean#L878) | Flajolet and Sedgewick (2009), Section VIII.6, (68) | [`HardyRamanujan/MellinExpansion`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean) |

### The dilogarithm

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| `Li₂(z) = Σ_{k ≥ 1} z^k/k²` for `z ∈ [-1, 1]` | [`Real.hasSum_dilog`](IntegerPartitions/Dilogarithm/Basic.lean#L47) | termwise integration | [`Dilogarithm/Basic`](IntegerPartitions/Dilogarithm/Basic.lean) |
| `Li₂(1) = π²/6` | [`Real.dilog_one`](IntegerPartitions/Dilogarithm/Basic.lean#L100) | the series and Mathlib's `Σ 1/k² = π²/6` | [`Dilogarithm/Basic`](IntegerPartitions/Dilogarithm/Basic.lean) |
| `Li₂(1 - e^(-v)) = ∫₀^v t/(e^t - 1) dt` | [`Real.dilog_one_sub_exp_neg`](IntegerPartitions/Dilogarithm/Basic.lean#L125) | substitution | [`Dilogarithm/Basic`](IntegerPartitions/Dilogarithm/Basic.lean) |
| Landen's identity, `Li₂(1 - e^v) + Li₂(1 - e^(-v)) = -v²/2` | [`Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`](IntegerPartitions/Dilogarithm/Basic.lean#L203) | the two integrands add up to `-s` | [`Dilogarithm/Basic`](IntegerPartitions/Dilogarithm/Basic.lean) |

### Erdős and Lehner

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| partitions into few parts: for every `ε > 0` there are `δ > 0` and `M` with `\|q(m, n) / (C(m - 1, n - 1)/n!) - 1\| ≤ ε` for `m ≥ M`, `1 ≤ n`, `n³ ≤ δ m` | [`Nat.erdosLehner_fewParts`](IntegerPartitions/ErdosLehner/FewParts.lean#L332) | Erdős and Lehner (1941), Theorem 4.1; Canfield (1997), Comment 5 | [`ErdosLehner/FewParts`](IntegerPartitions/ErdosLehner/FewParts.lean) |
| the limit law: if `(n(m) - C⁻¹ √m log m)/√m → x` then `q(m, n(m))/p(m) → exp(-(2/C) e^(-Cx/2))` | [`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`](IntegerPartitions/ErdosLehner/LimitLaw.lean#L89); at `n = ⌊C⁻¹ √m log m + x √m⌋`: [`Nat.tendsto_partitionNumberAtMost_floor_div_partitionNumber`](IntegerPartitions/ErdosLehner/LimitLaw.lean#L123) | Erdős and Lehner (1941), Theorem 1.1 | [`ErdosLehner/LimitLaw`](IntegerPartitions/ErdosLehner/LimitLaw.lean) |

### Szekeres's formula

| Theorem | Lean | Source | Module |
| --- | --- | --- | --- |
| the equation for `v` has exactly one positive solution for each `u > 0` | [`Nat.existsUnique_szekeresV`](IntegerPartitions/Szekeres/Basic.lean#L81) | Canfield (1997), (1.3) and the remark after the Theorem | [`Szekeres/Basic`](IntegerPartitions/Szekeres/Basic.lean) |
| for every `ε > 0`, uniformly for `n ≥ m^(1/6)`, `q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))`, `u = n/√m` | [`Nat.partitionNumberAtMost_szekeres`](IntegerPartitions/Szekeres/Basic.lean#L159) | Szekeres (1951, 1953); Canfield (1997), Theorem | [`Szekeres/Basic`](IntegerPartitions/Szekeres/Basic.lean) |
| the same uniformly for `n ≥ 1`, with the error `O(m^(-1/6+ε) + 1/n)` | [`Nat.partitionNumberAtMost_szekeres_of_one_le`](IntegerPartitions/Szekeres/Basic.lean#L168) | Canfield (1997), the remark after the Theorem | [`Szekeres/Basic`](IntegerPartitions/Szekeres/Basic.lean) |
| along any `n(m) ≥ m^(1/6)`, `q(m, n(m)) ~ (f(u)/m) exp(√m g(u))` | [`Nat.isEquivalent_partitionNumberAtMost_szekeres`](IntegerPartitions/Szekeres/Basic.lean#L177) | Canfield (1997), Theorem | [`Szekeres/Basic`](IntegerPartitions/Szekeres/Basic.lean) |

## Palomar

The headline theorems are packaged for the [Palomar registry](https://palomar-registry.org) as
entries, not submitted yet. An entry is a directory `palomar/<Entry>/`:

- `Challenge.lean` states the theorems, with `sorry` proofs and the definitions they need, importing
  only Mathlib;
- `Solution.lean` proves the same statements from the library;
- `comparator.json` configures Comparator, which checks that the Solution proves the Challenge;
- `formalization.yaml` is the metadata (sources, scope, differences from the sources).

| Entry | Theorems | Sources | Files |
| --- | --- | --- | --- |
| [`palomar/PartitionsAtMost`](palomar/PartitionsAtMost) | the recurrence of `q(m, n)` and its boundary values, conjugation between at most `n` parts and parts at most `n` | Canfield (1997), Erdős and Lehner (1941) | [`Challenge.lean`](palomar/PartitionsAtMost/Challenge.lean), [`Solution.lean`](palomar/PartitionsAtMost/Solution.lean), [`comparator.json`](palomar/PartitionsAtMost/comparator.json), [`formalization.yaml`](palomar/PartitionsAtMost/formalization.yaml) |
| [`palomar/PartitionNumber`](palomar/PartitionNumber) | Euler's recurrence, the elementary bound, the generating function and its behaviour at `x = e^(-t)`, the Hardy–Ramanujan formula | Flajolet and Sedgewick (2009), Hardy and Ramanujan (1918) | [`Challenge.lean`](palomar/PartitionNumber/Challenge.lean), [`Solution.lean`](palomar/PartitionNumber/Solution.lean), [`comparator.json`](palomar/PartitionNumber/comparator.json), [`formalization.yaml`](palomar/PartitionNumber/formalization.yaml) |
| [`palomar/ErdosLehner`](palomar/ErdosLehner) | partitions into few parts, the limit law of the number of parts | Erdős and Lehner (1941), Canfield (1997), Hardy and Ramanujan (1918) | [`Challenge.lean`](palomar/ErdosLehner/Challenge.lean), [`Solution.lean`](palomar/ErdosLehner/Solution.lean), [`comparator.json`](palomar/ErdosLehner/comparator.json), [`formalization.yaml`](palomar/ErdosLehner/formalization.yaml) |
| [`palomar/Szekeres`](palomar/Szekeres) | the dilogarithm facts the formula needs, the equation for `v`, Szekeres's formula and its asymptotic form | Canfield (1997), Szekeres (1951, 1953), Erdős and Lehner (1941) | [`Challenge.lean`](palomar/Szekeres/Challenge.lean), [`Solution.lean`](palomar/Szekeres/Solution.lean), [`comparator.json`](palomar/Szekeres/comparator.json), [`formalization.yaml`](palomar/Szekeres/formalization.yaml) |

The definitions in the Challenges are copies of marked blocks of
[`IntegerPartitions/Defs.lean`](IntegerPartitions/Defs.lean), made by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py).

## Method

The module docstrings describe each argument, name its source and record where it departs from or
completes that source.

- **The recurrence of `q(m, n)`.** A partition into at most `n` parts has at most `n - 1` parts, or
  exactly `n`, and subtracting one from each of `n` parts is a bijection onto the partitions of
  `m - n` into at most `n` parts.
- **Euler's recurrence.** The coefficient of `X^m` in `(Σ p(n) X^n) ⋅ ∏ (1 - X^k) = 1`, the product
  being Mathlib's pentagonal number theorem and the series Mathlib's generating function of
  partitions with restricted parts, every part allowed.
- **The elementary bound.** Flajolet and Sedgewick's saddle-point bound: at `x = e^(-t)`,
  `p(m) x^m ≤ ∏ (1 - x^k)⁻¹` and `log ∏ (1 - x^k)⁻¹ ≤ (π²/6) x/(1 - x) ≤ π²/(6t)` (their (63));
  then `t = π/√(6m)` (their (66)).
- **Hardy–Ramanujan.** The saddle point method of Flajolet and Sedgewick, Example VIII.8: Cauchy's
  formula on their circle `|q| = 1 - π/√(6n)`; on the central arc `|θ| ≤ n^(-7/10)`, their
  expansion (68) of `log P(z)` in `1 - z`, from their (67), proved by Mellin asymptotics (the
  Mellin transform `Γ(s) ζ(s) ζ(s+1)` by the harmonic sum rule, Mathlib's inversion theorem, the
  continuation through the completed zeta function, the growth along vertical lines by the
  Phragmén–Lindelöf principle, the residues at `s = 1, 0, -1` by Cauchy's formula on rectangles),
  then the expansion of the exponent to second order in the angle `θ`, with a cubic error, and the
  Gaussian integral in `θ` with its tails completed, as in their Examples VIII.3 and VIII.7; off
  the arc, their bound from the modular transformation of the generating function (Mathlib's
  transformation of Dedekind's eta function), `|P(z')| ≤ P(|z'|)` and the upper half of their
  (63).
- **Erdős and Lehner.** Their proofs. Few parts: their Lemmas 4.2 to 4.5, with Canfield's count of
  the compositions with a repeated part. The limit law: the sieve over the distinct parts larger
  than `n`, with Bonferroni's inequalities, the sieve sums estimated by the Hardy–Ramanujan formula,
  and the partial sums of the exponential series.
- **Szekeres's formula.** Canfield's proof: from the recurrence of `q(m, n)`, an induction on `m`
  that controls the error of the formula. The ratios of the approximation at neighbouring points
  are expanded by Taylor's formula with the estimates (3.6) of Comment 7 for small `u` and (3.8)
  for large `u` (Comments 13 and 17); the estimates of `a` near `u = 0` come from the Reversion
  Theorem, by Mathlib's analytic inverse function theorem.

### Sources

These were read, and the results taken from them follow their proofs, except where the last column
says otherwise.

| Source | Used for | Departures and completions |
| --- | --- | --- |
| Canfield (1997) | the recurrence; Szekeres's formula; the compositions with a repeated part | Comment 5 is applied at `M = m + C(n + 1, 2)`, which its count requires; the base case (Steps 5 and 8), claimed for `n = O(m^(1/3))`, is proved for `n⁴ ≤ m`, since Comment 5's lower bound is vacuous unless `n³/m` is small, and the induction uses it for `n ≤ m^(1/4)`; the error of the product expansion of Step 18 is `O(1/m)`, not the printed `O(u e^(-v)/m)`; part (iii) of the Lemma of Step 21 is used additively, since dividing by `P(n, k₁)` makes the constants circular; Comments 17 to 20 treat `u ≥ ε₀`, where the text prints `u ≤ ε₀` |
| Erdős and Lehner (1941) | Theorems 1.1 and 4.1 | the limit law splits its sums at `√m log² m` rather than at `m^(3/4)`, where the error of the expansion of `√(m - k - r)` is `O(1)`, not `o(1)`; "`S_ν` similarly" is written out for every `ν`; in the few-parts theorem the case `s = n/2` of (4.43), which the paper omits, is bounded by the injection of (4.44), Lemma 4.2 has the constant `1/4` that its proof gives, since the proof drops the factor `1/2` of (4.41) (the statement has `1/2`), and the uniformity of footnote 6 has its own `δ` for `n³/m` |
| Flajolet and Sedgewick (2009) | the Hardy–Ramanujan formula, Section VIII.6, with the Mellin asymptotics of Appendix B.7 for (67) and (68) and the saddle-point method of Section VIII.3 and Example VIII.7 on the central arc; the elementary bound, (63) and (66) | their display before Proposition VIII.6, `P_n ∼ [z^n] e^(-π²/12) √(1 - z) exp(π²/(6(1 - z)))`, lacks the factor `1/√(2π)` of (68), which the proof keeps, since with the display as printed the computation gives `√(2π)` times (72); the central approximation, which they call "practically isomorphic" to that of Example VIII.7, is written out with the uniform version of their (25) and with the linear term in `θ` that their circle (65) gives, as it passes near the saddle point and not through it; the bound off the central arc, their step (ii), which they write out for `z → -1` with (68) for `P(\|z'\|)`, is extended to every angle with the upper half of (63) in place of (68), an asymptotic as `\|z'\| → 1` while `\|z'\|` tends to `0` near the central arc; the elementary bound is (66) at `x = e^(-π/√(6m))`, where it holds with no `o(1)` |
| Brassesco and Meyroneinc (2020) | the first step of their proof of (4.8), keeping the first term of the series for `log \|P(w)/P(\|w\|)\|`, in another bound off the central arc ([`HardyRamanujan/Concentration`](IntegerPartitions/HardyRamanujan/Concentration.lean)), which the proof of the Hardy–Ramanujan formula does not use | they bound that term on their region `\|θ\| > a(1 - r)` by the monotonicity of `sin x` and `x/sin x`; the library bounds it on `\|θ\| ≥ n^(-7/10)` by `1 - cos θ ≥ 2θ²/π²`, an estimate of its own |
| Hardy and Ramanujan (1918) | the statement (1.41) | they obtain (1.41) from their main theorem, proved by the Farey dissection with the transformations of the generating function at the rational points (their Lemmas 4.31 and 4.32); that proof is not followed, and (1.41) is proved by Flajolet and Sedgewick's argument, which uses Cauchy's integral and the functional relation (1.42), the tools that Hardy and Ramanujan name for (1.41) in their Section 1.4 |

### Facts the sources do not prove

Each fact that a source only recalls, states without proof, or takes from a work not read here, and
the argument used instead.

- Canfield, Comment 19: `t/(e^t - 1)` decreases on `(0, ∞)` (stated); by the convexity of `exp`.
- Canfield, (1.3): `v` is "determined implicitly" (its existence is taken for granted); by the
  intermediate value theorem, as the right side `φ(v)` of (1.3) is continuous with
  `φ(log(1 + u²)) ≤ u² ≤ φ(u²)`.
- Canfield, the remark after the Theorem: `φ(v) = v²/∫₀^v t/(e^t - 1) dt` increases (asserted); the
  mean of a decreasing function over `[0, v]` does not increase, so this is `v` times a
  nondecreasing positive function.
- Canfield, Comment 7: the right side of (1.3) is `v + v²/4 + O(v³)` ("readily seen"), which "can
  be inverted" to `v = u² - u⁴/4 + O(u⁶)`; by `e^t = 1 + t + t²/2 + O(t³)` under the integral, and
  the inversion of (1.3) with `v ≤ u²`
  ([`Nat.Szekeres.IsSolution.abs_sub_sq_add_le`](IntegerPartitions/Szekeres/Estimates.lean#L408)).
- Canfield, Comment 7: (3.6) for `g`, `g''` and `g'''` ("this and (3.4) lead to the formulas");
  from (3.4) and the expansion of `v`; Comment 15's `e^(-g') = u² + O(u⁴)` is taken from
  `e^(-g') = 1 - e^(-v)` (2.1) and the same expansion
  ([`Nat.Szekeres.IsSolution.abs_gd2_add_le`](IntegerPartitions/Szekeres/Comments.lean#L251),
  [`Nat.Szekeres.IsSolution.abs_gd3_sub_le`](IntegerPartitions/Szekeres/Comments.lean#L275)).
- Canfield, Comment 7: the expansions of `a`, `a'` and `a''` "by the Reversion Theorem" (cited, not
  proved); by Mathlib's analytic inverse function theorem applied to `u² = φ(v)`.
- Canfield, Comment 17: (3.8) for `u ≥ ε₀` ("this plus formulas (1.2) and (3.4) suffice to
  prove"); from (3.4) with `v/u ≤ π/√6` and `e^v - 1 - u²/2 ≥ c e^v`, `c = (1 - e^(-v(ε₀)))/2`,
  as `e^v - 1 ≥ u²` and `v ≥ v(ε₀)`
  ([`Nat.Szekeres.IsSolution.exists_mul_exp_le_den`](IntegerPartitions/Szekeres/Comments.lean#L322),
  [`Nat.Szekeres.IsSolution.abs_gd3_le_exp`](IntegerPartitions/Szekeres/Comments.lean#L353),
  [`Nat.Szekeres.IsSolution.abs_ad2_le_exp`](IntegerPartitions/Szekeres/Comments.lean#L575));
  for `u ≥ 1`, as the Lemma of Step 21 uses it, with `c = 1/4`, as `v ≥ u log 2`.
- Canfield, Comment 5: Stirling's formula (cited), with the error `O(1/n)` that Step 8 needs;
  [`Nat.Szekeres.log_factorial_le`](IntegerPartitions/Szekeres/BaseCase.lean#L42), `log n! ≤ n log n - n + ½ log(2πn) + 1/(12n)`, by summing
  Mathlib's bound on the steps of the Stirling sequence and its limit `√π`.
- Erdős and Lehner: Bonferroni's inequalities, cited from Landau (not read); by the standard
  alternating binomial sums.
- Erdős and Lehner, p. 335: the partitions of `m` into at most `n` parts are as many as those
  into parts at most `n` ("easily seen"); by conjugation of Young diagrams
  ([`Nat.partitionNumberAtMost_eq_card_restricted`](IntegerPartitions/Conjugation/Basic.lean#L86)).
- Erdős and Lehner, footnote 2: the partitions of `m` containing a given set `T` of distinct parts
  number `p(m - ΣT)` (stated); by removing the parts of `T`.
- Erdős and Lehner, the few-parts theorem: the number of compositions with a repeated part is not
  written out; by Canfield's Comment 5.
- Flajolet and Sedgewick, Appendix B.7: the harmonic sum rule (45) and the inversion theorem (47)
  ("detailed analytic conditions must be omitted"); for `L(t) = log P(e^(-t))` by the interchange
  of the double series and the integral, whose integrals of norms are summable, and Mathlib's
  `mellinInv_mellin_eq`.
- Flajolet and Sedgewick, Appendix B.7: the continuation of the Mellin transform "does not grow too
  fast along vertical lines" (a condition of the method); for `L*(s) = Γ(s) ζ(s) ζ(s+1)` by
  `L*(s) = (2π)^s E(s) E(s+1)/(2(s - 1) s² (s + 1))` with `E(s) = s(s - 1)Λ(s)`, `E(1 - s) = E(s)`,
  `|Γ(1 + iy)|² = πy/sinh(πy)` on the lines `Re s = ±2`, and the Phragmén–Lindelöf principle
  between them, with `Λ₀` bounded on vertical strips as a Mellin transform
  ([`Nat.HardyRamanujan.exists_norm_twiceXiProd_le`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean#L275)).
- Flajolet and Sedgewick, (67): the residues of `L*` at `s = 1, 0, -1` (p. 248, stated); by
  partial fractions and Cauchy's formula on rectangles ([`Complex.rectangleIntegral_div_sub`](IntegerPartitions/Analysis/Rectangle.lean#L282),
  [`Complex.rectangleIntegral_div_sub_sq`](IntegerPartitions/Analysis/Rectangle.lean#L311)), with `E(0) = E(1) = 1`, `E(2) = 2Λ(2) = π/3` and
  `(E(s) E(s + 1))' = 0` at `s = 0`.
- Flajolet and Sedgewick, (67) on the sectors `|arg t| ≤ π/2 - δ`, because "the Mellin inversion
  integral and the companion residue calculations ... extend to the complex realm" (stated, with a
  pointer to Flajolet, Gourdon and Dumas (1995)); by the inversion integral for complex `t`,
  through the Mellin transform `(1/t)^s L*(s)` of `x ↦ L(xt)` (the Mellin transform of `e^(-bx)`
  for complex `b`, [`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`](IntegerPartitions/Analysis/Gamma.lean#L109), by the identity
  theorem), and the residue calculation for complex `t`
  ([`Nat.HardyRamanujan.logGenFun_eq_add_integral`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean#L689), [`Nat.HardyRamanujan.norm_logGenFun_sub_le`](IntegerPartitions/HardyRamanujan/MellinExpansion.lean#L792)).
- Flajolet and Sedgewick, (68) from (67) ("this corresponds to an improved form of (64)",
  stated); by `1 - e^(-t) = t - t²/2 + O(t³)`.
- Flajolet and Sedgewick, Example VIII.8 (i): the analysis of the central region, "practically
  isomorphic to that of `exp(z/(1 - z))`" (Example VIII.7, where "local expansions" justify it),
  with the "suitably uniform version of (25)" that it needs (p. 555, not given); by
  `1/(t - x) = 1/t + x/t² + x²/t³ + x³/(t³(t - x))` at `x = (1 - t)(e^(iθ) - 1)`, which gives the
  main part `π²/(6(1 - z)) - inθ` of the exponent as `N - iNθ - βθ²/2 + O(θ³/t⁴)` uniformly
  ([`Nat.HardyRamanujan.norm_mainPart_sub_le`](IntegerPartitions/HardyRamanujan/Central.lean#L90)); the linear term `-iNθ` comes from their circle (65),
  which passes near the saddle point and not through it, and is `O(n^(-1/5))` on the central arc
  ([`Nat.HardyRamanujan.norm_centralError_le`](IntegerPartitions/HardyRamanujan/Central.lean#L287)).
- Flajolet and Sedgewick, Proposition VIII.6 from the display before it ("all computations done",
  not written out); by the Gaussian integral in `θ`, `∫_{-θ₀}^{θ₀} e^(-βθ²/2) dθ ~ √(2π/β)`
  ([`Nat.HardyRamanujan.tendsto_integral_gaussian_div`](IntegerPartitions/HardyRamanujan/Central.lean#L460)), and the prefactor, where the constant
  `-π²/12` of (68) cancels the term `nt²/2 = π²/12` of `-n log(1 - t)`
  ([`Nat.HardyRamanujan.tendsto_centralPrefactor_div`](IntegerPartitions/HardyRamanujan/Central.lean#L561)). The display lacks the factor `1/√(2π)` of
  (68); the computation keeps it.
- Flajolet and Sedgewick, (70): the modular transformation of the generating function; by
  Mathlib's transformation of Dedekind's eta function at `τ = iz/(2π)`.
- Flajolet and Sedgewick, step (ii) of Example VIII.8: the bound off the central arc at an
  arbitrary angle, whose extension from `z → -1` "presents no major difficulty" (stated); by (70),
  `|P(z')| ≤ P(|z'|)` and the upper half of their (63)
  ([`Nat.HardyRamanujan.norm_genFun_exp_le_modular`](IntegerPartitions/HardyRamanujan/Tails.lean#L64)).
- The elementary bound: Flajolet and Sedgewick's (66) states it with a factor `1 + o(1)` in the
  exponent; by their (63) and saddle-point bound at `x = e^(-π/√(6m))`, where it holds with none.
- Works cited but not read: Newman (1962), Szekeres (1951, 1953), Báez-Duarte (1997), Landau,
  Flajolet, Gourdon and Dumas (1995).

## Literature

Reviewed on 2026-12-19 in zbMATH Open, Crossref, the Euler Archive and the publishers' pages. Each
work is listed with its link in [docs/REFERENCES.md](docs/REFERENCES.md).

| Result | Origin | Later developments |
| --- | --- | --- |
| recurrence of `q(m, n)`, conjugation | classical (Stanley 2012, Secs. 1.7, 1.8) | the starting point of Canfield's proof of Szekeres's formula |
| Euler's recurrence | Euler's pentagonal number theorem (1760, 1783) | Franklin 1881 |
| `log p(m) ≤ π √(2m/3)` | the generating-function bound (Flajolet–Sedgewick 2009, VIII.6, (66)) | the exact order by elementary means: Erdős 1942, Newman 1951 |
| Hardy–Ramanujan formula | Hardy–Ramanujan 1918 | Lehmer 1937, Rademacher 1937; Newman 1962; Báez-Duarte 1997, Flajolet–Sedgewick 2009, Brassesco–Meyroneinc 2020 |
| dilogarithm, Landen's identity | classical (survey: Zagier 2007) | the functional equations surveyed by Zagier |
| Erdős–Lehner theorems | Erdős–Lehner 1941 | Fristedt 1993, Hwang 2001 |
| Szekeres's formula | Szekeres 1951, 1953 | Canfield 1997, 2005; Romik 2005 |

The recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)` and the conjugation of Ferrers diagrams are
classical. Stanley's textbook proves the recurrence for partitions into exactly `n` parts and the
exchange of the number of parts with the largest part
([Stanley 2012](https://doi.org/10.1017/CBO9781139058520), Secs. 1.7 and 1.8).

Euler proved the pentagonal number theorem
`∏_{k ≥ 1} (1 - x^k) = ∑_{k ∈ ℤ} (-1)^k x^{k(3k-1)/2}` in
[E244](https://scholarlycommons.pacific.edu/euler-works/244/) (1760) and expanded the product again
in [E541](https://scholarlycommons.pacific.edu/euler-works/541/) (1783); multiplying by
`∑ p(m) x^m = ∏ (1 - x^k)⁻¹` gives the recurrence for `p(m)`.
[Franklin (1881)](https://zbmath.org/?q=an:13.0188.01) proved the theorem by comparing the partitions
into an even and into an odd number of distinct parts.

The bound `p(m) ≤ exp(π √(2m/3))` needs only the generating function: it is the saddle-point bound
(66) of [Flajolet and Sedgewick (2009)](https://doi.org/10.1017/CBO9780511801655), Sec. VIII.6, at
the point `e^(-π/√(6m))`. [Erdős (1942)](https://doi.org/10.2307/1968802) found the exact order by
elementary means: from the recursion `m p(m) = ∑_{μ, ν} ν p(m - μν)` he proved that
`m p(m) exp(-π √(2m/3))` tends to a positive limit, and
[Newman (1951)](https://doi.org/10.2307/2372311) determined the limit, `1/(4√3)`, also elementarily.

[Hardy and Ramanujan (1918)](https://doi.org/10.1112/plms/s2-17.1.75) wrote `p(m)` as a finite sum
plus `O(m^{-1/4})`, from the linear transformations of elliptic functions; its first term is the
asymptotic formula. [Lehmer (1937)](https://doi.org/10.1112/jlms/s1-12.2.171) proved that their sum
diverges when continued to infinity, and [Rademacher (1937)](https://doi.org/10.1112/plms/s2-43.4.241)
replaced it with an exact convergent series. [Newman (1962)](https://doi.org/10.1307/mmj/1028998729)
gave a short proof of the formula by the circle method with one major and one minor arc.
[Báez-Duarte (1997)](https://doi.org/10.1006/aima.1997.1599) derived it from the central limit
theorem, and [Brassesco and Meyroneinc (2020)](https://doi.org/10.1007/s11139-019-00163-y), with the
random integer of law proportional to `p(m) x^m`, extended his approach to a full asymptotic
expansion. [Flajolet and Sedgewick (2009)](https://doi.org/10.1017/CBO9780511801655),
Sec. VIII.6, present the saddle-point proof followed here.

Landen's identity relates `Li₂(z)` and `Li₂(z/(z - 1))`; it is one of the classical functional
equations of the dilogarithm ([Zagier 2007](https://doi.org/10.1007/978-3-540-30308-4_1), Ch. I,
Sec. 2). On the real line it turns Szekeres's equation for `v`, which involves
`Li₂(1 - e^{-v}) = ∫₀^v t/(e^t - 1) dt`, into its form with `Li₂(1 - e^v)`.

[Erdős and Lehner (1941)](https://doi.org/10.1215/S0012-7094-41-00826-8) proved that the number of
parts of a uniformly random partition of `m`, centred at `√(6m) log m/(2π)` and scaled by `√m`,
converges in law to a Gumbel distribution; they proved an analogous result for partitions into
distinct parts, and showed by elementary means that `q(m, n) ~ C(m - 1, n - 1)/n!` uniformly for
`n = o(m^{1/3})`. [Fristedt (1993)](https://doi.org/10.1090/S0002-9947-1993-1094553-1) proved limit
theorems for the numbers of parts of each size in a random partition, and
[Hwang (2001)](https://doi.org/10.1006/jcta.2000.3170) global and local central limit theorems for
the number of parts of partitions into distinct parts taken from general sequences.

[Szekeres (1951](https://doi.org/10.1093/qmath/2.1.85), [1953)](https://doi.org/10.1093/qmath/4.1.96)
proved asymptotic formulas for `q(m, n)` by complex analysis, with substantially different methods
on two slightly overlapping ranges of `n`; his analysis also shows that the number of partitions of
`m` into exactly `n` parts is unimodal in `n` for large `m`
([Canfield 1997](https://doi.org/10.37236/1321), Sec. 1). Canfield reproved the formula from the
recurrence of `q(m, n)` and Taylor's formula, without complex variables, as one formula uniform in
`n ≥ m^{1/6}` with relative error `O(m^{-1/6+ε})`, and recovered the Hardy–Ramanujan formula as a
corollary; [Canfield (2005)](https://doi.org/10.1016/j.aam.2004.08.008) applied the method to other
arrays of partitions counted by a second parameter. [Romik (2005)](https://doi.org/10.1016/j.ejc.2004.02.005)
gave a probabilistic proof for `n` at least a constant times `√m`, from a central limit theorem of
Fristedt.

### Related formalizations

Searched on 2026-12-19:

- GitHub repository and code search (Lean, Isabelle and Coq files);
- the Mathlib source and its open pull requests;
- the Archive of Formal Proofs, through its site and its Git mirror;
- the HOL Light and HOL4 sources;
- Metamath (`set.mm`), the Mizar library and ACL2, through Freek Wiedijk's
  [list of 100 theorems](https://www.cs.ru.nl/~freek/100/);
- the Palomar registry.

Third-party code was read as text; none of it was built or audited. The projects are in Lean unless
said otherwise.

| Project | Overlap | Not seen there |
| --- | --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | none: the library builds on Mathlib's partitions and their conjugate, generating functions, pentagonal number theorem, Euler function and eta function (below) | `q(m, n)`, Euler's recurrence for `p(m)`, any bound or asymptotic of `p(m)`, the dilogarithm |
| [bjbraams/lean-COMB](https://github.com/bjbraams/lean-COMB) | the Hardy–Ramanujan formula, `COMB.isEquivalent_card_partition`, by the saddle point of Flajolet and Sedgewick with the eta transformation and the major arc `\|θ\| ≤ t`; the divisor-sum recurrence `n p(n) = ∑ σ(k) p(n - k)` | `q(m, n)` asymptotics, the dilogarithm |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | the Hardy–Ramanujan formula, by Ingham's Tauberian theorem and by the circle method with relative error `O(n^{-1/2})` (below) | `q(m, n)`, Szekeres, Erdős–Lehner |
| [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) | Wright's circle method for `r`-coloured partitions, `r ≥ 1`, so for `p(n)` at `r = 1`: an asymptotic for their number with relative error `O(e^{-c√n})` (`MetaMathlibExt.ColoredPartitionsJensen.coef_re_asymp`), and the hyperbolicity of their Jensen polynomials | `q(m, n)` |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | the elementary bound, conjugation, the polylogarithm with Landen's identity (below) | asymptotics of `p(n)` or `q(m, n)` |
| [anthropics/formal-math](https://github.com/anthropics/formal-math), folder [`eth`](https://github.com/anthropics/formal-math/tree/main/eth) | `p(E) ≤ exp(π √(2E/3))` by Erdős's induction (`ClauseBound.Part.Upper.p_le_exp`), and a lower bound `H exp(π √(2E/3))/E^3890` | the asymptotic |
| [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) (Stanley's *Enumerative Combinatorics*) | the recurrence for partitions into `k` parts, conjugation, Euler's recurrence (below) | asymptotics |
| [viazovska/PentagonalNumberTheorem](https://github.com/viazovska/PentagonalNumberTheorem), also in [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) | the pentagonal number theorem by Franklin's involution and by the Jacobi triple product | Euler's recurrence |
| [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool), `PolylogIntegrals` | the real dilogarithm, `Li₂(1) = π²/6`, Euler's reflection, Landen's identity `Li₂(-y) + Li₂(y/(1+y)) = -½ log²(1+y)` for `0 ≤ y ≤ 1` (`LeanPolyLog.Dilog.Lir_two_neg_add_Lir_two_div`) | Landen's identity outside `-1 ≤ z ≤ 0` |
| [Rademacher_Series](https://www.isa-afp.org/entries/Rademacher_Series.html) (Isabelle, AFP) | Rademacher's series (`Rademacher_series`), with remainder bounds, and the Hardy–Ramanujan formula as a corollary (`Partition'_asymp_equiv`) | `q(m, n)` |
| [Pentagonal_Number_Theorem](https://www.isa-afp.org/entries/Pentagonal_Number_Theorem.html) (Isabelle, AFP) | the pentagonal number theorem, Euler's recurrence (`Partition'_recurrence`), `p(n) ≤ π exp(π √(2n/3))/√(6(n - 1))` (`Partition'_le`) | `q(m, n)` |
| [Card_Number_Partitions](https://www.isa-afp.org/entries/Card_Number_Partitions.html) (Isabelle, AFP) | the recurrence for partitions into exactly `k` parts (`card_partitions_k_parts`), and the count of those into at most `k` parts | conjugation |
| [Theta_Functions](https://www.isa-afp.org/entries/Theta_Functions.html), [Elliptic_Functions](https://www.isa-afp.org/entries/Elliptic_Functions.html), [Polylog](https://www.isa-afp.org/entries/Polylog.html) (Isabelle, AFP) | the Jacobi triple product and the pentagonal number theorem; Dedekind's eta function and its functional equations under the modular group; the polylogarithm | Landen's identity |
| [Coq-Combi](https://github.com/math-comp/Coq-Combi) (Rocq) | integer partitions, their conjugate, and their enumeration by length and largest part ([`partition.v`](https://github.com/math-comp/Coq-Combi/blob/master/theories/Combi/partition.v)) | asymptotics |
| [Euler_Partition](https://www.isa-afp.org/entries/Euler_Partition.html) (Isabelle), [HOL Light](https://github.com/jrh13/hol-light/blob/master/100/euler.ml), [Metamath](https://us.metamath.org/mpeuni/eulerpart.html), [Mizar](https://mizar.uwb.edu.pl/version/current/html/eulrpart.html), ACL2 | Euler's partition theorem (odd parts against distinct parts) | none of the results of this package |

Mathlib, what the library uses:

- `Nat.Partition`, its conjugate `Nat.Partition.conjugate`, and the generating function of the
  restricted partitions, `Nat.Partition.hasProd_powerSeriesMk_card_restricted` (Euler's recurrence);
- the pentagonal number theorem for power series, `PowerSeries.WithPiTopology.tprod_one_sub_X_pow`
  (Euler's recurrence), and the Euler function with its product, `hasProd_eulerFunction` (the
  generating function on the unit disc);
- `ModularForm.eta` and its transformation `ModularForm.eta_comp_eq_csqrt_I_inv` under
  `τ ↦ -1/τ` (the bound off the central arc in the Hardy–Ramanujan formula);
- the Mellin transform and its inversion, `mellinInv_mellin_eq`, the Mellin transform of
  `t^(a-1) e^(-bt)` for real `b`, `Complex.integral_cpow_mul_exp_neg_mul_Ioi`, the interchange of a
  series and an integral, `MeasureTheory.hasSum_integral_of_summable_integral_norm`, the series of
  `ζ`, `zeta_eq_tsum_one_div_nat_add_one_cpow`, the completed zeta function
  `completedRiemannZeta₀` with its functional equation `completedRiemannZeta₀_one_sub` and its
  construction as a Mellin transform (`WeakFEPair.Λ₀`), `Gammaℝ_mul_Gammaℝ_add_one`, the reflection
  formula `Complex.Gamma_mul_Gamma_one_sub` with `Complex.Gamma_conj`, the Phragmén–Lindelöf
  principle `PhragmenLindelof.vertical_strip`, and the rectangles `Complex.Rectangle` with the
  Cauchy–Goursat theorem `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (the
  expansion (67) for the Hardy–Ramanujan formula). The modules of
  [`Analysis/`](IntegerPartitions/Analysis) prove what these lack, and their docstrings name the
  Mathlib results they extend: the boundary integrals of `(s - a)⁻¹` and `(s - a)⁻²` and Cauchy's
  formula on rectangles (Mathlib has them on circles), `|Γ(1 + iy)|² = πy/sinh(πy)` and the decay
  of `Γ` on vertical lines, the Mellin transform of `e^(-bx)` for complex `b`, the integrability of
  a series whose integrals of norms are summable, and the bounds of Mellin transforms and of `Λ₀`
  on vertical strips;
- the bounds `Complex.exp_bound` and `Real.norm_exp_I_mul_ofReal_sub_one_le` on `e^(iθ)`, the
  Gaussian integral `integral_gaussian` with `intervalIntegral_tendsto_integral`, and
  `Real.abs_log_sub_add_sum_range_le` (the central approximation in the Hardy–Ramanujan formula);
- Robbins's bound on the Stirling sequence, `Stirling.log_stirlingSeq_sdiff_le`, and the analytic
  inverse function theorem, `AnalyticAt.analyticAt_localInverse` (Szekeres's formula);
- `Finset.Nat.antidiagonalTuple`, the tuples with a given sum (Canfield's count of compositions);
- the series of `log(1 - t)`, `Real.hasSum_pow_div_log_of_abs_lt_one`, and `hasSum_zeta_two`
  (the dilogarithm's series and `Li₂(1) = π²/6`).

Mathlib also has Glaisher's theorem (`Nat.Partition.card_restricted_eq_card_countRestricted`) and
Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`), which the library does not
need.

google-deepmind/formal-papers, overlap:

- `Nat.Partition.card_isEquivalent_hardyRamanujan`, from Ingham's Tauberian theorem and the
  transformation of `η⁻¹` under `SL₂(ℤ)`;
- `PaperLib.Nat.Partition.isBigO_card_partition_div_sub_one`, relative error `O(n^{-1/2})`, by the
  circle method and the eta transformation;
- the library states some cited theorems as axioms ("megatheorems"); no such tag appears in these
  files.

TauCetiProject/TauCeti, overlap:

- `TauCeti.card_partition_le_exp`: `p(n) ≤ exp(π √(2n/3))`, by the generating function;
- `Nat.Partition.card_filter_card_parts_eq_card_filter_sup_eq`: as many partitions of `n` have `j`
  parts as have largest part `j`;
- `TauCeti.Polylog.polylog_two_add_polylog_two_div_sub_one`: Landen's identity for the complex
  dilogarithm off the cut `[1, ∞)`.

AxiomMath/EnumerativeCombinatorics, overlap:

- `EnumerativeCombinatorics.numPartitionsParts_succ_succ`: `p_k(n) = p_{k-1}(n-1) + p_k(n-k)`;
- `EnumerativeCombinatorics.card_parts_le_iff_partitionConjugate`: at most `k` parts if and only
  if the conjugate has parts at most `k`;
- `EnumerativeCombinatorics.numPartitions_eq_sum_pentagonal`: Euler's recurrence.

No formalization of Szekeres's formula, or of the theorems of Erdős and Lehner (the limit law of the
number of parts and the asymptotic for few parts), was found in any of the systems searched.

## Shorter proofs

Arguments shorter or simpler than those of the sources, noticed while following them, are listed in
[docs/SHORTER_PROOFS.md](docs/SHORTER_PROOFS.md), each with its scope and whether it is in the
library or only sketched.

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml),
with `<commit>` replaced by the full hash of the commit to use:

```toml
[[require]]
name = "IntegerPartitions"
git = "https://github.com/vltanh/lean4-integer-partitions"
rev = "<commit>"
```

Build with `lake build`; audit the axioms with `lake env lean scripts/Audit.lean` (it fails if a
declaration of the library depends on `sorry` or on any axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)).

| Directory | Contents |
| --- | --- |
| [`Defs.lean`](IntegerPartitions/Defs.lean) | the definitions of the main statements: `p(m)`, `q(m, n)`, the partitions into at most `n` parts, `Li₂`, Szekeres's `v`, `f` and `g` |
| [`Basic.lean`](IntegerPartitions/Basic.lean) | the partitions into at most `n` parts |
| [`Recurrence/`](IntegerPartitions/Recurrence) | the recurrence of `q(m, n)` and its boundary values |
| [`Conjugation/`](IntegerPartitions/Conjugation) | the conjugation bijection |
| [`EulerRecurrence/`](IntegerPartitions/EulerRecurrence) | Euler's recurrence |
| [`UpperBound/`](IntegerPartitions/UpperBound) | the elementary bound |
| [`Analysis/`](IntegerPartitions/Analysis) | complex analysis for the Mellin asymptotics: Cauchy's formula on rectangles, the Gamma function on vertical lines and with a complex scale, Mellin transforms on vertical strips |
| [`HardyRamanujan/`](IntegerPartitions/HardyRamanujan) | the generating function, its logarithm and Mellin transform, the expansions (67) and (68), its modular transformation, Cauchy's formula, the central arc and the tails; the proofs by the modular transformation and another bound off the central arc, which the main proofs do not use |
| [`Dilogarithm/`](IntegerPartitions/Dilogarithm) | the real dilogarithm |
| [`ErdosLehner/`](IntegerPartitions/ErdosLehner) | compositions, Bonferroni's inequalities, the sieve, partitions into few parts, the limit law |
| [`Szekeres/`](IntegerPartitions/Szekeres) | Canfield's proof of Szekeres's formula: the equation for `v`, the base case, the estimates, the expansions of Comments 13 and 17, the induction |
| [`palomar/`](palomar) | the Palomar entries |

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.5, model `claude-opus-5-5`) in Claude Code.
- No person has reviewed the proofs; Lean has checked them. An independent Claude agent reviewed
  the statements against Canfield (1997), Erdős and Lehner (1941) and Hardy and Ramanujan (1918).

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
