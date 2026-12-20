module

public import IntegerPartitions.Szekeres.Taylor

/-! # Few parts: the base case of the induction (Canfield's Steps 5, 7, 8)

For `n⁴ ≤ m`, `q(m, n) = (1/2πm) exp(n log(me²/n²) + O(n³/m + 1/n))` (Step 5, after Erdős and
Lehner, from Comment 5's count of compositions), and the approximation
`Φ(m, n) = m⁻¹ exp(√m g(u) + a(u))` has the same form with error `O(n³/m)` (Step 7, from
`g = 2u - 2u log u + O(u³)` and `a = -log 2π + O(u²)`). Hence
`log(q/Φ) = O(n³/m + 1/n)` (Step 8).

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Steps 5, 7, 8 and Comment 5.
* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345.
-/

@[expose] public section

open Filter Real Set Topology

namespace Nat.Szekeres

namespace IsSolution

variable {V : ℝ → ℝ} (hV : IsSolution V)
include hV

/-- **Canfield's Step 8**: `log(q(m, n)/Φ(m, n)) = O(n³/m + 1/n)` for `1 ≤ n` with `n⁴ ≤ m`. -/
theorem base_case : ∃ K : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 4 ≤ m →
    |Real.log (partitionNumberAtMost m n / approx V m n)| ≤ K * ((n : ℝ) ^ 3 / m + 1 / n) := by
  sorry

end IsSolution

end Nat.Szekeres
