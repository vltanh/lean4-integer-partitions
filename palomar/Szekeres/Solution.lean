module

public import IntegerPartitions.Dilogarithm.Basic
public import IntegerPartitions.Szekeres.Basic

/-!
# Solution: Szekeres's asymptotic formula for partitions into at most `n` parts

The statements of `palomar/Szekeres/Challenge.lean`, word for word, proved from the library.
-/

@[expose] public section

namespace SzekeresChallenge

open Filter Real Asymptotics Nat

theorem hasSum_dilog {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2) (dilog z) :=
  Real.hasSum_dilog hz

theorem dilog_one : dilog 1 = π ^ 2 / 6 :=
  Real.dilog_one

theorem dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp (-v)) = ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) :=
  Real.dilog_one_sub_exp_neg v

theorem dilog_one_sub_exp_add_dilog_one_sub_exp_neg (v : ℝ) :
    dilog (1 - Real.exp v) + dilog (1 - Real.exp (-v)) = -v ^ 2 / 2 :=
  Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg v

theorem existsUnique_szekeresV {u : ℝ} (hu : 0 < u) :
    ∃! v : ℝ, 0 < v ∧ v = u * √(dilog (1 - Real.exp (-v))) :=
  Nat.existsUnique_szekeresV hu

theorem szekeresV_pos {u : ℝ} (hu : 0 < u) : 0 < szekeresV u :=
  Nat.szekeresV_pos hu

theorem szekeresV_eq {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(dilog (1 - Real.exp (-szekeresV u))) :=
  Nat.szekeresV_eq hu

theorem sq_mul_integral_szekeresV {u : ℝ} (hu : 0 < u) :
    u ^ 2 * ∫ t in (0 : ℝ)..szekeresV u, t / (Real.exp t - 1) = szekeresV u ^ 2 :=
  Nat.sq_mul_integral_szekeresV hu

theorem szekeresV_eq_mul_sqrt_dilog_one_sub_exp {u : ℝ} (hu : 0 < u) :
    szekeresV u = u * √(-szekeresV u ^ 2 / 2 - dilog (1 - Real.exp (szekeresV u))) :=
  Nat.szekeresV_eq_mul_sqrt_dilog_one_sub_exp hu

theorem partitionNumberAtMost_szekeres {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) :=
  Nat.partitionNumberAtMost_szekeres hε

theorem partitionNumberAtMost_szekeres_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n →
      ∃ E : ℝ, |E| ≤ C * ((m : ℝ) ^ (-1 / 6 + ε) + 1 / n) ∧
        (partitionNumberAtMost m n : ℝ) =
          szekeresF (n / √m) / m * Real.exp (√m * szekeresG (n / √m) + E) :=
  Nat.partitionNumberAtMost_szekeres_of_one_le hε

theorem isEquivalent_partitionNumberAtMost_szekeres {k : ℕ → ℕ}
    (hk : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 6 : ℝ) ≤ k m) :
    (fun m : ℕ ↦ (partitionNumberAtMost m (k m) : ℝ)) ~[atTop]
      fun m : ℕ ↦ szekeresF (k m / √m) / m * Real.exp (√m * szekeresG (k m / √m)) :=
  Nat.isEquivalent_partitionNumberAtMost_szekeres hk

end SzekeresChallenge
