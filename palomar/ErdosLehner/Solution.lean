module

public import IntegerPartitions.ErdosLehner.FewParts
public import IntegerPartitions.ErdosLehner.LimitLaw

/-!
# Solution: the theorems of Erdős and Lehner on the number of parts

The statements of `palomar/ErdosLehner/Challenge.lean`, word for word, proved from the library.
-/

@[expose] public section

namespace ErdosLehnerChallenge

open Filter Real Asymptotics Topology Nat

theorem erdosLehner_fewParts {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 3 ≤ δ * m →
      |(partitionNumberAtMost m n : ℝ) / ((m - 1).choose (n - 1) / (n ! : ℝ)) - 1| ≤ ε :=
  Nat.erdosLehner_fewParts hε

theorem isEquivalent_partitionNumberAtMost_choose {k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m)
    (hk : (fun m ↦ (k m : ℝ)) =o[atTop] fun m ↦ (m : ℝ) ^ (1 / 3 : ℝ)) :
    (fun m ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m ↦ ((m - 1).choose (k m - 1) : ℝ) / (k m)! :=
  Nat.isEquivalent_partitionNumberAtMost_choose hk1 hk

theorem tendsto_partitionNumberAtMost_div_partitionNumber {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (π * √(2 / 3))⁻¹ * √m * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m ↦ (partitionNumberAtMost m (k m) : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) :=
  Nat.tendsto_partitionNumberAtMost_div_partitionNumber hk

theorem tendsto_partitionNumberAtMost_floor_div_partitionNumber (x : ℝ) :
    Tendsto (fun m : ℕ ↦ (partitionNumberAtMost m
        ⌊(π * √(2 / 3))⁻¹ * √m * Real.log m + x * √m⌋₊ : ℝ) / partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) :=
  Nat.tendsto_partitionNumberAtMost_floor_div_partitionNumber x

end ErdosLehnerChallenge
