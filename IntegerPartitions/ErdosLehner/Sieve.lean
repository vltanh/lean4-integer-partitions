module

public import IntegerPartitions.Conjugation.Basic
public import IntegerPartitions.ErdosLehner.Bonferroni
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Basic.Real.Basic

/-! # The sieve of Erdős and Lehner

A partition of `m` has all its parts at most `k` exactly when it contains none of the integers
`k < t ≤ m` as a part, and the partitions of `m` that contain each element of a set `T` of
distinct positive integers as a part are, after removing one copy of each, the partitions of
`m - ∑ T` (Erdős and Lehner, footnote 2). With Bonferroni's inequalities this gives the sieve
(2.1)-(2.2) of Erdős and Lehner for `q(m, k)`, through the conjugation `q(m, k) = #{partitions of
m into parts at most k}`:

`∑_{r ≤ 2ν+1} (-1)^r S'_r ≤ q(m, k) ≤ ∑_{r ≤ 2ν} (-1)^r S'_r`,
`S'_r = ∑_{T ⊆ (k, m], #T = r} #{π ⊢ m | T ⊆ π}`.

Erdős and Lehner estimate `S'_r` through ordered `r`-tuples of distinct parts: their `S₂` is half
the sum over all ordered pairs, less the diagonal. The second part of this module provides the two
facts on tuples that this needs: each `r`-set is the image of `r!` injective `r`-tuples, and the
tuples with a repeated entry weigh little when every weight is small.

## Main statements

* `Nat.LimitLaw.sieveCount_eq`, `Nat.LimitLaw.sieveCount_eq_zero`: the partitions containing `T`.
* `Nat.LimitLaw.partitionNumberAtMost_le_sieve`, `Nat.LimitLaw.sieve_le_partitionNumberAtMost`:
  the sieve inequalities.
* `Nat.LimitLaw.sum_injective_eq_factorial_smul`: injective tuples against sets.
* `Nat.LimitLaw.sum_not_injective_le`: the bound on the tuples with a repeated entry.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, §2.
-/

@[expose] public section

open Finset Function

namespace Nat.LimitLaw

/-! ### Partitions containing given parts -/

/-- The number of partitions of `m` that contain each element of `T` as a part. -/
def sieveCount (m : ℕ) (T : Finset ℕ) : ℕ :=
  #{π : m.Partition | T ⊆ π.parts.toFinset}

/-- A set `T` of distinct parts of a partition is a submultiset of its parts. -/
theorem val_le_parts {m : ℕ} {T : Finset ℕ} {π : m.Partition} (h : T ⊆ π.parts.toFinset) :
    T.val ≤ π.parts :=
  (Multiset.le_iff_subset T.nodup).2 fun _ ht ↦ Multiset.mem_toFinset.1 (h ht)

theorem val_sum (T : Finset ℕ) : T.val.sum = ∑ t ∈ T, t :=
  Finset.sum_val T

/-- The partition of `m` obtained by adding one copy of each element of `T` to a partition of
`m - ∑ T`. -/
def addParts {m : ℕ} {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t) (h : ∑ t ∈ T, t ≤ m)
    (σ : (m - ∑ t ∈ T, t).Partition) : m.Partition where
  parts := σ.parts + T.val
  parts_pos {i} hi := by
    rcases Multiset.mem_add.1 hi with hi | hi
    · exact σ.parts_pos hi
    · exact hT i hi
  parts_sum := by
    rw [Multiset.sum_add, σ.parts_sum, val_sum]
    omega

/-- **The partitions containing given parts** (Erdős and Lehner, footnote 2): if `T` is a set of
positive integers with `∑ T ≤ m`, the partitions of `m` containing each element of `T` are
`p(m - ∑ T)` in number. Removing one copy of each element of `T` is a bijection onto the
partitions of `m - ∑ T`, whose inverse adds them back. -/
theorem sieveCount_eq {m : ℕ} {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t) (h : ∑ t ∈ T, t ≤ m) :
    sieveCount m T = partitionNumber (m - ∑ t ∈ T, t) := by
  have hinj : Injective (addParts hT h) := fun σ τ hστ ↦ by
    have := congrArg Partition.parts hστ
    simp only [addParts] at this
    exact Partition.ext (add_right_cancel this)
  have himage : ({π : m.Partition | T ⊆ π.parts.toFinset} : Finset _) =
      univ.image (addParts hT h) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hπ
      have hle := val_le_parts hπ
      refine ⟨⟨π.parts - T.val, fun hi ↦ π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _)
        hi), ?_⟩, ?_⟩
      · have h1 := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
        rw [Multiset.sum_add, π.parts_sum, val_sum] at h1
        omega
      · exact Partition.ext (tsub_add_cancel_of_le hle)
    · rintro ⟨σ, -, rfl⟩ t ht
      exact Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr ht))
  rw [sieveCount, himage, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rfl

/-- No partition of `m` contains distinct parts of sum larger than `m`. -/
theorem sieveCount_eq_zero {m : ℕ} {T : Finset ℕ} (h : m < ∑ t ∈ T, t) : sieveCount m T = 0 := by
  rw [sieveCount, Finset.card_eq_zero, filter_eq_empty_iff]
  intro π _ hπ
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 (val_le_parts hπ)
  have h1 := congrArg Multiset.sum hu
  rw [Multiset.sum_add, π.parts_sum, val_sum] at h1
  omega

/-! ### The sieve -/

/-- The sieve sum `S'_r = ∑_{T ⊆ (k, m], #T = r} #{π ⊢ m | T ⊆ π}` of Erdős and Lehner (2.1),
before division by `p(m)`. -/
def sieveSum (m k r : ℕ) : ℕ :=
  ∑ T ∈ (Ioc k m).powersetCard r, sieveCount m T

/-- The distinct parts larger than `k` of a partition. -/
def largeParts {m : ℕ} (k : ℕ) (π : m.Partition) : Finset ℕ :=
  {t ∈ π.parts.toFinset | k < t}

theorem largeParts_subset {m k : ℕ} (π : m.Partition) : largeParts k π ⊆ Ioc k m := by
  intro t ht
  simp only [largeParts, mem_filter, Multiset.mem_toFinset] at ht
  exact mem_Ioc.2 ⟨ht.2, Partition.le_of_mem_parts ht.1⟩

theorem partitionNumberAtMost_eq_card_largeParts (m k : ℕ) :
    partitionNumberAtMost m k = #{π : m.Partition | largeParts k π = ∅} := by
  rw [partitionNumberAtMost_eq_card_restricted, Partition.restricted]
  congr 1
  refine filter_congr fun π _ ↦ ?_
  simp only [largeParts, filter_eq_empty_iff, Multiset.mem_toFinset, not_lt]

theorem card_filter_subset_largeParts {m k : ℕ} {T : Finset ℕ} (hT : T ⊆ Ioc k m) :
    #{π : m.Partition | T ⊆ largeParts k π} = sieveCount m T := by
  rw [sieveCount]
  congr 1
  refine filter_congr fun π _ ↦ ⟨fun h ↦ h.trans (filter_subset _ _), fun h t ht ↦ ?_⟩
  exact mem_filter.2 ⟨h ht, (mem_Ioc.1 (hT ht)).1⟩

theorem sum_powersetCard_card_filter_largeParts (m k r : ℕ) :
    ∑ T ∈ (Ioc k m).powersetCard r, (#{π : m.Partition | T ⊆ largeParts k π} : ℤ) =
      sieveSum m k r := by
  rw [sieveSum, Nat.cast_sum]
  exact sum_congr rfl fun T hT ↦ by
    rw [card_filter_subset_largeParts (mem_powersetCard.1 hT).1]

/-- **The sieve, upper bound** (Erdős and Lehner, (2.1) and (2.2)):
`q(m, k) ≤ ∑_{r ≤ 2ν} (-1)^r S'_r`, by Bonferroni's inequality over the distinct parts larger
than `k`. -/
theorem partitionNumberAtMost_le_sieve (m k ν : ℕ) :
    (partitionNumberAtMost m k : ℤ) ≤ ∑ r ∈ range (2 * ν + 1), (-1) ^ r * (sieveSum m k r : ℤ) := by
  have h := bonferroni_even (s := univ) (fun π _ ↦ largeParts_subset (k := k) (m := m) π) ν
  simp only [sum_powersetCard_card_filter_largeParts] at h
  rwa [partitionNumberAtMost_eq_card_largeParts]

/-- **The sieve, lower bound** (Erdős and Lehner, (2.1) and (2.2)):
`∑_{r ≤ 2ν+1} (-1)^r S'_r ≤ q(m, k)`. -/
theorem sieve_le_partitionNumberAtMost (m k ν : ℕ) :
    ∑ r ∈ range (2 * ν + 2), (-1) ^ r * (sieveSum m k r : ℤ) ≤ partitionNumberAtMost m k := by
  have h := bonferroni_odd (s := univ) (fun π _ ↦ largeParts_subset (k := k) (m := m) π) ν
  simp only [sum_powersetCard_card_filter_largeParts] at h
  rwa [partitionNumberAtMost_eq_card_largeParts]

/-- `S'_0 = p(m)`: every partition contains the empty set of parts. -/
theorem sieveSum_zero (m k : ℕ) : sieveSum m k 0 = partitionNumber m := by
  simp [sieveSum, sieveCount, partitionNumber]

/-! ### Ordered tuples -/

variable {β : Type*} [DecidableEq β]

/-- The injective `r`-tuples with values in an `r`-set `T` are its `r!` orderings. -/
theorem card_filter_injective_piFinset (T : Finset β) :
    #{f ∈ Fintype.piFinset fun _ : Fin #T ↦ T | Injective f} = (#T)! := by
  have e : {f // f ∈ ({f ∈ Fintype.piFinset fun _ : Fin #T ↦ T | Injective f} :
      Finset (Fin #T → β))} ≃ (Fin #T ↪ T) :=
    { toFun f := ⟨fun i ↦ ⟨f.val i, Fintype.mem_piFinset.1 (mem_filter.1 f.property).1 i⟩,
        fun i j hij ↦ (mem_filter.1 f.property).2 (congrArg Subtype.val hij)⟩
      invFun e := ⟨fun i ↦ e i, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ (e i).property,
        fun i j hij ↦ e.injective (Subtype.ext hij)⟩⟩
      left_inv f := rfl
      right_inv e := rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, Nat.descFactorial_self]

/-- **Ordered tuples against sets**: summing a function of the image over the injective
`r`-tuples with values in `X` counts each `r`-subset of `X` `r!` times. -/
theorem sum_injective_eq_factorial_smul {M : Type*} [AddCommMonoid M] (X : Finset β)
    (g : Finset β → M) (r : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ X) with Injective f, g (univ.image f) =
      r ! • ∑ T ∈ X.powersetCard r, g T := by
  have hmaps : ∀ f ∈ {f ∈ Fintype.piFinset (fun _ : Fin r ↦ X) | Injective f},
      univ.image f ∈ X.powersetCard r := by
    intro f hf
    obtain ⟨hf, hinj⟩ := mem_filter.1 hf
    refine mem_powersetCard.2
      ⟨fun b hb ↦ ?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    exact Fintype.mem_piFinset.1 hf i
  rw [← sum_fiberwise_of_maps_to' hmaps, ← sum_nsmul]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTX, hTr⟩ := mem_powersetCard.1 hT
  rw [sum_const]
  congr 1
  subst hTr
  rw [← card_filter_injective_piFinset T, filter_filter]
  congr 1
  ext f
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, hinj, himg⟩
    exact ⟨fun i ↦ himg ▸ mem_image_of_mem f (mem_univ i), hinj⟩
  · rintro ⟨hf, hinj⟩
    refine ⟨fun i ↦ hTX (hf i), hinj, eq_of_subset_of_card_le ?_ ?_⟩
    · intro b hb
      obtain ⟨i, -, rfl⟩ := mem_image.1 hb
      exact hf i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The tuples with two given distinct coordinates equal: their weight is at most the largest
weight times the total weight of the tuples with one coordinate fewer. -/
theorem sum_eq_coord_le (s : Finset β) {y : β → ℝ} (hy : ∀ b ∈ s, 0 ≤ y b) {ymax : ℝ}
    (hymax0 : 0 ≤ ymax) (hymax : ∀ b ∈ s, y b ≤ ymax) {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with f i = f j, ∏ l, y (f l) ≤
      ymax * (∑ b ∈ s, y b) ^ n := by
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  have hinj : Set.InjOn (Fin.removeNth j)
      (({f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) | f i = f j} : Finset (Fin (n + 1) → β)) :
        Set (Fin (n + 1) → β)) := by
    intro f hf f' hf' hff'
    simp only [coe_filter, Set.mem_ofPred_eq] at hf hf'
    funext l
    rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
    · rw [← hf.2, ← hf'.2, ← hi']
      exact congrFun hff' i'
    · exact congrFun hff' l'
  calc ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with f i = f j, ∏ l, y (f l)
      ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with f i = f j,
          ymax * ∏ l, y (Fin.removeNth j f l) := by
        refine sum_le_sum fun f hf ↦ ?_
        have hf := Fintype.mem_piFinset.1 (mem_filter.1 hf).1
        rw [Fin.prod_univ_succAbove _ j]
        exact mul_le_mul_of_nonneg_right (hymax _ (hf j))
          (prod_nonneg fun l _ ↦ hy _ (hf _))
    _ = ymax * ∑ g ∈ (({f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) | f i = f j} :
          Finset _).image (Fin.removeNth j)), ∏ l, y (g l) := by
        rw [sum_image hinj, mul_sum]
    _ ≤ ymax * ∑ g ∈ Fintype.piFinset (fun _ : Fin n ↦ s), ∏ l, y (g l) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hymax0
        · intro g hg
          obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
          have hf := Fintype.mem_piFinset.1 (mem_filter.1 hf).1
          exact Fintype.mem_piFinset.2 fun l ↦ hf _
        · intro g hg _
          exact prod_nonneg fun l _ ↦ hy _ (Fintype.mem_piFinset.1 hg l)
    _ = ymax * (∑ b ∈ s, y b) ^ n := by rw [sum_pow']

/-- **The tuples with a repeated entry**: if every weight on `s` is at most `ymax`, the
`r`-tuples with values in `s` and two equal entries weigh at most `r² ymax (∑_s y)^{r-1}`, by the
union bound over the pairs of coordinates. -/
theorem sum_not_injective_le (s : Finset β) {y : β → ℝ} (hy : ∀ b ∈ s, 0 ≤ y b) {ymax : ℝ}
    (hymax0 : 0 ≤ ymax) (hymax : ∀ b ∈ s, y b ≤ ymax) (r : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin r ↦ s) with ¬ Injective f, ∏ l, y (f l) ≤
      r ^ 2 * ymax * (∑ b ∈ s, y b) ^ (r - 1) := by
  rcases r with _ | n
  · have : ({f ∈ Fintype.piFinset (fun _ : Fin 0 ↦ s) | ¬ Injective f} : Finset _) = ∅ :=
      filter_eq_empty_iff.2 fun f _ h ↦ h fun i ↦ i.elim0
    rw [this, sum_empty]
    simp
  set P : Finset (Fin (n + 1) × Fin (n + 1)) := {q | q.1 ≠ q.2}
  set S : Fin (n + 1) × Fin (n + 1) → Finset (Fin (n + 1) → β) := fun q ↦
    {f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) | f q.1 = f q.2}
  have hF : ∀ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s), 0 ≤ ∏ l, y (f l) :=
    fun f hf ↦ prod_nonneg fun l _ ↦ hy _ (Fintype.mem_piFinset.1 hf l)
  calc ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with ¬ Injective f, ∏ l, y (f l)
      ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with ¬ Injective f,
          ∑ q ∈ P, if f ∈ S q then ∏ l, y (f l) else 0 := by
        refine sum_le_sum fun f hf ↦ ?_
        obtain ⟨hf, hninj⟩ := mem_filter.1 hf
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hninj
        have hq : (i, j) ∈ P := mem_filter.2 ⟨mem_univ _, hne⟩
        have hmem : f ∈ S (i, j) := mem_filter.2 ⟨hf, hij⟩
        refine le_trans ?_ (single_le_sum (fun q _ ↦ ?_) hq)
        · simp only [hmem, ↓reduceIte, le_refl]
        · split_ifs
          · exact hF f hf
          · exact le_rfl
    _ = ∑ q ∈ P, ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ s) with ¬ Injective f,
          if f ∈ S q then ∏ l, y (f l) else 0 := sum_comm
    _ ≤ ∑ q ∈ P, ymax * (∑ b ∈ s, y b) ^ n := by
        refine sum_le_sum fun q hq ↦ ?_
        rw [← sum_filter]
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun f hf _ ↦ ?_)
          (sum_eq_coord_le s hy hymax0 hymax (mem_filter.1 hq).2)
        · intro f hf
          exact (mem_filter.1 hf).2
        · exact hF f (mem_filter.1 hf).1
    _ ≤ (n + 1 : ℕ) ^ 2 * ymax * (∑ b ∈ s, y b) ^ (n + 1 - 1) := by
        rw [sum_const, nsmul_eq_mul, Nat.add_sub_cancel, mul_assoc]
        have h0 : 0 ≤ ymax * (∑ b ∈ s, y b) ^ n :=
          mul_nonneg hymax0 (pow_nonneg (sum_nonneg hy) n)
        refine mul_le_mul_of_nonneg_right ?_ h0
        have : #P ≤ (n + 1) ^ 2 := by
          calc #P ≤ #(univ : Finset (Fin (n + 1) × Fin (n + 1))) := card_filter_le _ _
            _ = (n + 1) ^ 2 := by simp [sq]
        exact_mod_cast this

end Nat.LimitLaw
