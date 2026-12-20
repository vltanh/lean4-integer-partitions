module

public import IntegerPartitions.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
import IntegerPartitions.Recurrence.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compositions and partitions into distinct parts (Canfield's Comment 5)

A composition of `M` into `n` positive parts `c_i` is the tuple `d = c - 1 : Fin n → ℕ` with
`∑ d = M - n`; there are `C(M - 1, n - 1)` of them. Canfield's Comment 5 (after Erdős and Lehner)
splits them into those with a repeated part, at most `C(n, 2) C(M - 2, n - 2)` (here bounded by
`n² C(M - 2, n - 2)`, counting ordered pairs), and those with distinct parts, `n!` times the
number of partitions of `M` into `n` distinct parts, which is `q(M - C(n+1, 2), n)` (subtract
`1, 2, …, n` from the parts in increasing order). Applied at `M = m + C(n+1, 2)`:

`C(M - 1, n - 1) - n² C(M - 2, n - 2) ≤ n! q(m, n) ≤ C(M - 1, n - 1)`.

Comment 5 counts `q(M - C(n+1, 2), n)`, and Step 5 then states the result for `q(m, n)`
(a gap of the source); the count is applied here at the shifted `M = m + C(n+1, 2)`, so that it
bounds `q(m, n)` itself, and the binomial coefficients are compared in Step 5.

Departure from the source: for the repeated parts, Canfield bounds the compositions with
`c_i = c_j` by `∑_h C(M - 2h - 1, n - 3) ≤ C(M - 2, n - 2)`; here the same bound
`C(M - 2, n - 2)` comes from the injection that deletes `c_j` and replaces `c_i` by `2c_i - 1`,
onto compositions of `M - 1` into `n - 1` parts, and the ordered pairs `(i, j)` give `n²` in
place of `C(n, 2)`.

## References

* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comment 5.
* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345.
-/

@[expose] public section

open Finset

namespace Nat.Szekeres

lemma partitionNumberAtMost_pos {m n : ℕ} (hn : 1 ≤ n) : 0 < partitionNumberAtMost m n := by
  rw [partitionNumberAtMost, Finset.card_pos]
  refine ⟨Partition.indiscrete m, Partition.mem_atMostParts.2 ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · exact (Partition.card_parts_le _).trans (Nat.zero_le _)
  · rw [Partition.indiscrete_parts hm]; simpa using hn

/-- The tuples `d : Fin n → ℕ` with `∑ d = S`: the compositions `c = d + 1` of `S + n` into `n`
positive parts. -/
noncomputable def tuples (n S : ℕ) : Finset (Fin n → ℕ) :=
  ((univ : Finset (Fin n)).finsuppAntidiag S).map Finsupp.equivFunOnFinite.toEmbedding

lemma mem_tuples {n S : ℕ} {d : Fin n → ℕ} : d ∈ tuples n S ↔ ∑ i, d i = S := by
  rw [tuples, mem_map_equiv, mem_finsuppAntidiag]
  simp

/-- The compositions of `S + n` into `n ≥ 1` positive parts number `C(S + n - 1, n - 1)`. -/
lemma card_tuples {n S : ℕ} (hn : 1 ≤ n) : #(tuples n S) = (S + n - 1).choose (n - 1) := by
  rw [tuples, card_map, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show n + S - 1 = (n - 1) + S by omega, ← Nat.choose_symm_add,
    show (n - 1) + S = S + n - 1 by omega]

/-- The compositions with `c_i = c_j` (`i ≠ j`) inject into the compositions with one part less:
delete `d_j` and double `d_i`. -/
lemma card_filter_eq_le (k S : ℕ) {i j : Fin (k + 1)} (hij : i ≠ j) :
    #((tuples (k + 1) S).filter (fun d ↦ d i = d j)) ≤ #(tuples k S) := by
  classical
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  refine card_le_card_of_injOn
    (fun d ↦ Function.update (fun t ↦ d (j.succAbove t)) i' (2 * d i)) ?_ ?_
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_tuples] at hd ⊢
    obtain ⟨hsum, heq⟩ := hd
    have h1 := Fin.sum_univ_succAbove d j
    have h2 := sum_update_of_mem (mem_univ i') (fun t ↦ d (j.succAbove t)) (2 * d i)
    have h3 := add_sum_erase univ (fun t ↦ d (j.succAbove t)) (mem_univ i')
    rw [sdiff_singleton_eq_erase] at h2
    simp only [hi'] at h3
    omega
  · intro d hd e he hde
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tuples] at hd he
    have hi : d i = e i := by
      have := congrFun hde i'
      simp only [Function.update_self] at this
      omega
    funext k
    by_cases hkj : k = j
    · rw [hkj, ← hd.2, ← he.2, hi]
    · by_cases hki : k = i
      · rw [hki, hi]
      · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkj
        have hk'i : k' ≠ i' := by
          rintro rfl; exact hki (hk'.symm.trans hi')
        have := congrFun hde k'
        simp only [Function.update_of_ne hk'i, hk'] at this
        exact this

/-- **The compositions with a repeated part** (Canfield's Comment 5): at most
`n² C(S + n - 2, n - 2)` among the `C(S + n - 1, n - 1)` compositions of `S + n`. -/
lemma card_not_injective_le (n S : ℕ) :
    #((tuples n S).filter (fun d ↦ ¬ Function.Injective d)) ≤ n * n * #(tuples (n - 1) S) := by
  classical
  rcases n with _ | k
  · have : (tuples 0 S).filter (fun d ↦ ¬ Function.Injective d) = ∅ :=
      filter_false_of_mem fun d _ ↦ not_not.2 (Function.injective_of_subsingleton d)
    simp [this]
  · have hsub : (tuples (k + 1) S).filter (fun d ↦ ¬ Function.Injective d) ⊆
        ((univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p ↦ p.1 ≠ p.2)).biUnion
          (fun p ↦ (tuples (k + 1) S).filter (fun d ↦ d p.1 = d p.2)) := by
      intro d hd
      rw [mem_filter] at hd
      obtain ⟨hd, hni⟩ := hd
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨a, b, hab, hne⟩ := hni
      exact mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hne⟩, mem_filter.2 ⟨hd, hab⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ p ∈ (univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p ↦ p.1 ≠ p.2),
          #((tuples (k + 1) S).filter (fun d ↦ d p.1 = d p.2))
        ≤ ∑ _p ∈ (univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p ↦ p.1 ≠ p.2),
          #(tuples k S) := sum_le_sum fun p hp ↦ card_filter_eq_le k S (mem_filter.1 hp).2
      _ ≤ (k + 1) * (k + 1) * #(tuples (k + 1 - 1) S) := by
          rw [sum_const, smul_eq_mul, Nat.add_sub_cancel]
          refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
          simp

/-- **Sorting** (Canfield's Comment 5): a composition with distinct parts is a strictly increasing
tuple composed with a permutation, in exactly one way, so they number `n!` times the strictly
increasing tuples. -/
lemma card_injective (n S : ℕ) :
    #((tuples n S).filter Function.Injective) = n ! * #((tuples n S).filter StrictMono) := by
  classical
  have himg : ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ (tuples n S).filter StrictMono).image
      (fun p ↦ p.2 ∘ p.1) = (tuples n S).filter Function.Injective := by
    ext e
    simp only [mem_image, mem_product, mem_univ, true_and, mem_filter, mem_tuples, Prod.exists]
    constructor
    · rintro ⟨σ, d, ⟨hd, hmono⟩, rfl⟩
      exact ⟨by rw [← hd]; exact Equiv.sum_comp σ d, hmono.injective.comp σ.injective⟩
    · rintro ⟨he, hinj⟩
      refine ⟨(Tuple.sort e)⁻¹, e ∘ Tuple.sort e, ⟨?_, ?_⟩, ?_⟩
      · rw [← he]; exact Equiv.sum_comp (Tuple.sort e) e
      · exact (Tuple.monotone_sort e).strictMono_iff_injective.2
          (hinj.comp (Tuple.sort e).injective)
      · funext t; simp
  have hinj : Set.InjOn (fun p : Equiv.Perm (Fin n) × (Fin n → ℕ) ↦ p.2 ∘ p.1)
      ↑((univ : Finset (Equiv.Perm (Fin n))) ×ˢ (tuples n S).filter StrictMono) := by
    rintro ⟨σ, d⟩ hp ⟨τ, d'⟩ hq h
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, coe_filter,
      Set.mem_ofPred_eq] at hp hq h
    have hd : d = d' := by
      have h1 : d = d' ∘ ⇑(τ * σ⁻¹) := by
        funext t; have := congrFun h (σ⁻¹ t); simpa using this
      have h2 := Tuple.unique_monotone (f := d') (σ := τ * σ⁻¹) (τ := 1)
        (h1 ▸ hp.2.monotone) hq.2.monotone
      rw [h1, h2]; rfl
    subst hd
    have hστ : σ = τ := Equiv.ext fun t ↦ hp.2.injective (congrFun h t)
    rw [hστ]
  rw [← himg, card_image_of_injOn hinj, card_product, card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- `∑_{k < n} k = C(n, 2)`. -/
lemma sum_fin_val (n : ℕ) : ∑ k : Fin n, (k : ℕ) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), sum_range_id, Nat.choose_two_right]

/-- A strictly increasing `d : Fin n → ℕ` grows at least as fast as the index. -/
lemma strictMono_add_le {n : ℕ} {d : Fin n → ℕ} (hd : StrictMono d) {i j : Fin n} (hij : i ≤ j) :
    d i + ((j : ℕ) - i) ≤ d j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [Fin.mk_le_mk] at hij
  induction j with
  | zero => have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h | h
    · have : i = j + 1 := by omega
      subst this; simp
    · have h1 := ih (by omega) h
      have h2 : d ⟨j, by omega⟩ < d ⟨j + 1, hj⟩ := hd (Fin.mk_lt_mk.2 (by omega))
      simp only at h1 ⊢
      omega

/-- **The staircase** (Canfield's Comment 5): subtracting `0, 1, …, n - 1` from a strictly
increasing tuple with sum `T + C(n, 2)` gives a nondecreasing tuple with sum `T`, and back. -/
lemma card_strictMono (n T : ℕ) :
    #((tuples n (T + n.choose 2)).filter StrictMono) = #((tuples n T).filter Monotone) := by
  classical
  have hsum := sum_fin_val n
  have hle : ∀ {d : Fin n → ℕ}, StrictMono d → ∀ k : Fin n, (k : ℕ) ≤ d k := fun hd k ↦ by
    have := strictMono_add_le hd (i := ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩) (j := k)
      (Fin.mk_le_mk.2 (Nat.zero_le _))
    simp only at this; omega
  refine card_nbij' (fun d k ↦ d k - k) (fun x k ↦ x k + k) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tuples] at hd ⊢
    obtain ⟨hs, hd⟩ := hd
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · have h : ∑ k, (d k - (k : ℕ)) + ∑ k : Fin n, (k : ℕ) = ∑ k, d k := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hle hd k)
      rw [hs, hsum] at h
      exact Nat.add_right_cancel h
    · have h1 := strictMono_add_le hd hij
      have h2 := hle hd i
      have h3 : (i : ℕ) ≤ j := hij
      simp only; omega
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tuples] at hx ⊢
    obtain ⟨hs, hx⟩ := hx
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · rw [sum_add_distrib, hs, hsum]
    · have h1 := hx hij.le
      have h3 : (i : ℕ) < j := hij
      simp only; omega
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tuples] at hd
    funext k
    exact Nat.sub_add_cancel (hle hd.2 k)
  · intro x _
    funext k
    simp

/-- `s` padded with zeros to `n` elements. -/
noncomputable def padded (n : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s + Multiset.replicate (n - Multiset.card s) 0

/-- The nondecreasing tuple of the elements of `padded n s`. -/
noncomputable def sortedTuple (n : ℕ) (s : Multiset ℕ) : Fin n → ℕ :=
  fun i ↦ ((padded n s).sort (· ≤ ·)).getD i 0

lemma card_padded {n : ℕ} {s : Multiset ℕ} (h : Multiset.card s ≤ n) :
    Multiset.card (padded n s) = n := by
  simp only [padded, Multiset.card_add, Multiset.card_replicate]; omega

lemma ofFn_sortedTuple {n : ℕ} {s : Multiset ℕ} (h : Multiset.card s ≤ n) :
    List.ofFn (sortedTuple n s) = (padded n s).sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [Multiset.length_sort, card_padded h]
  · intro i h1 h2
    rw [List.getElem_ofFn, sortedTuple, List.getD_eq_getElem _ _ h2]

lemma monotone_sortedTuple {n : ℕ} {s : Multiset ℕ} (h : Multiset.card s ≤ n) :
    Monotone (sortedTuple n s) := by
  rw [← List.sortedLE_ofFn_iff, ofFn_sortedTuple h, List.sortedLE_iff_pairwise]
  exact Multiset.pairwise_sort _ _

lemma sum_sortedTuple {n : ℕ} {s : Multiset ℕ} (h : Multiset.card s ≤ n) :
    ∑ i, sortedTuple n s i = s.sum := by
  rw [← List.sum_ofFn, ofFn_sortedTuple h, ← Multiset.sum_coe, Multiset.sort_eq]
  simp [padded]

lemma filter_padded {n : ℕ} {s : Multiset ℕ} (hs : ∀ a ∈ s, a ≠ 0) :
    (padded n s).filter (· ≠ 0) = s := by
  rw [padded, Multiset.filter_add, Multiset.filter_eq_self.2 hs,
    Multiset.filter_eq_nil.2 (fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; simp), add_zero]

lemma padded_filter {n : ℕ} (x : Fin n → ℕ) :
    padded n ((univ.val.map x).filter (· ≠ 0)) = univ.val.map x := by
  set M := univ.val.map x with hMdef
  have hM : Multiset.card M = n := by simp [M]
  have h1 := Multiset.filter_add_not (fun a : ℕ ↦ a ≠ 0) M
  have h2 : M.filter (fun a ↦ ¬ a ≠ 0) = Multiset.replicate (M.count 0) 0 := by
    simp only [ne_eq, not_not]; exact Multiset.filter_eq' M 0
  have h3 : Multiset.card (M.filter (· ≠ 0)) + M.count 0 = n := by
    have := congrArg Multiset.card h1
    rw [Multiset.card_add, h2, Multiset.card_replicate] at this; omega
  rw [padded, show n - Multiset.card (M.filter (· ≠ 0)) = M.count 0 by omega, ← h2]
  exact h1

lemma sortedTuple_eq {n : ℕ} {x : Fin n → ℕ} (hx : Monotone x) :
    sortedTuple n ((univ.val.map x).filter (· ≠ 0)) = x := by
  funext i
  have hsort : (padded n ((univ.val.map x).filter (· ≠ 0))).sort (· ≤ ·) = List.ofFn x := by
    rw [padded_filter, Fin.univ_val_map, Multiset.coe_sort, List.mergeSort_eq_self]
    exact List.sortedLE_iff_pairwise.1 (List.sortedLE_ofFn_iff.2 hx)
  simp only [sortedTuple, hsort]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The partitions of `T` into at most `n` parts correspond to the nondecreasing `n`-tuples with
sum `T` (pad with zeros and sort). -/
lemma card_monotone (n T : ℕ) :
    #((tuples n T).filter Monotone) = partitionNumberAtMost T n := by
  classical
  rw [partitionNumberAtMost]
  symm
  refine card_bij (fun p _ ↦ sortedTuple n p.parts) ?_ ?_ ?_
  · intro p hp
    rw [Partition.mem_atMostParts] at hp
    rw [mem_filter, mem_tuples, sum_sortedTuple hp, p.parts_sum]
    exact ⟨rfl, monotone_sortedTuple hp⟩
  · intro p hp q hq h
    rw [Partition.mem_atMostParts] at hp hq
    have h1 := congrArg List.ofFn h
    rw [ofFn_sortedTuple hp, ofFn_sortedTuple hq] at h1
    have h2 : padded n p.parts = padded n q.parts := by
      rw [← Multiset.sort_eq (padded n p.parts) (· ≤ ·), h1, Multiset.sort_eq]
    have h3 := congrArg (Multiset.filter (· ≠ 0)) h2
    rw [filter_padded (fun a ha ↦ (p.parts_pos ha).ne'),
      filter_padded (fun a ha ↦ (q.parts_pos ha).ne')] at h3
    exact Partition.ext h3
  · intro x hx
    rw [mem_filter, mem_tuples] at hx
    have hsum : ((univ.val.map x).filter (· ≠ 0)).sum = T := by
      have h1 := Multiset.filter_add_not (fun a : ℕ ↦ a ≠ 0) (univ.val.map x)
      have h2 : ((univ.val.map x).filter (fun a ↦ ¬ a ≠ 0)).sum = 0 :=
        Multiset.sum_eq_zero fun a ha ↦ by simpa using (Multiset.of_mem_filter ha)
      have h3 := congrArg Multiset.sum h1
      rw [Multiset.sum_add, h2, add_zero, ← sum_eq_multiset_sum, hx.1] at h3
      exact h3
    refine ⟨⟨(univ.val.map x).filter (· ≠ 0),
      fun {i} hi ↦ Nat.pos_of_ne_zero (Multiset.of_mem_filter (p := fun x ↦ x ≠ 0) hi), hsum⟩, ?_, ?_⟩
    · rw [Partition.mem_atMostParts]
      have hc : Multiset.card ((univ : Finset (Fin n)).val.map x) = n := by
        rw [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hc.le
    · exact sortedTuple_eq hx.2

/-- **Canfield's Comment 5**: `n! q(m, n)` is the number of compositions of `m + C(n+1, 2)` into
`n` distinct positive parts. -/
theorem factorial_mul_partitionNumberAtMost (m n : ℕ) :
    n ! * partitionNumberAtMost m n = #((tuples n (m + n.choose 2)).filter Function.Injective) := by
  rw [card_injective, card_strictMono, card_monotone]

/-- **Canfield's Comment 5**, at `M = m + C(n+1, 2)` (so `M - 1 = m + C(n, 2) + n - 1`):
`C(M - 1, n - 1)(1 - n³/(M - 1)) ≤ n! q(m, n) ≤ C(M - 1, n - 1)`. -/
theorem partitionNumberAtMost_bounds (m n : ℕ) (hn : 1 ≤ n) :
    ((m + n.choose 2 + n - 1).choose (n - 1) : ℝ) * (1 - (n : ℝ) ^ 3 / (m + n.choose 2 + n - 1)) ≤
        n ! * partitionNumberAtMost m n ∧
      (n ! * partitionNumberAtMost m n : ℝ) ≤ (m + n.choose 2 + n - 1).choose (n - 1) := by
  classical
  set S := m + n.choose 2 with hS
  have htot := card_filter_add_card_filter_not (s := tuples n S) (p := Function.Injective)
  rw [card_tuples hn] at htot
  have hfac := factorial_mul_partitionNumberAtMost m n
  rw [← hS] at hfac
  have hup : n ! * partitionNumberAtMost m n ≤ (S + n - 1).choose (n - 1) := by omega
  refine ⟨?_, by exact_mod_cast hup⟩
  have hden : (m : ℝ) + ((n.choose 2 : ℕ) : ℝ) + n - 1 = (S : ℝ) + n - 1 := by
    rw [hS]; push_cast; ring
  rw [hden]
  have hc0 : (0 : ℝ) ≤ (S + n - 1).choose (n - 1) := Nat.cast_nonneg _
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: every composition has distinct parts
    have h1 : n = 1 := by omega
    subst h1
    have : #((tuples 1 S).filter (fun d ↦ ¬ Function.Injective d)) = 0 :=
      card_eq_zero.2 (filter_false_of_mem fun d _ ↦ not_not.2 (Function.injective_of_subsingleton d))
    have heq : (1 ! * partitionNumberAtMost m 1 : ℝ) = (S + 1 - 1).choose (1 - 1) := by
      exact_mod_cast (show 1 ! * partitionNumberAtMost m 1 = (S + 1 - 1).choose (1 - 1) by omega)
    have hx : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 3 / ((S : ℝ) + ((1 : ℕ) : ℝ) - 1) := by
      apply div_nonneg (by positivity); push_cast; linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
    push_cast at heq ⊢
    rw [heq]
    nlinarith
  · -- `n ≥ 2`: `n² C(S + n - 2, n - 2) = n² (n - 1)/(S + n - 1) · C(S + n - 1, n - 1)`
    have hrep := card_not_injective_le n S
    rw [card_tuples (by omega : 1 ≤ n - 1), show S + (n - 1) - 1 = S + n - 2 by omega,
      show n - 1 - 1 = n - 2 by omega] at hrep
    have hid := Nat.add_one_mul_choose_eq (S + n - 2) (n - 2)
    rw [show S + n - 2 + 1 = S + n - 1 by omega, show n - 2 + 1 = n - 1 by omega] at hid
    have hpos : (0 : ℝ) < (S : ℝ) + n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
    have hreal : ((S + n - 1).choose (n - 1) : ℝ) ≤
        n ! * partitionNumberAtMost m n + n * n * (S + n - 2).choose (n - 2) := by
      exact_mod_cast (show (S + n - 1).choose (n - 1) ≤
        n ! * partitionNumberAtMost m n + n * n * (S + n - 2).choose (n - 2) by omega)
    have hidr : ((S : ℝ) + n - 1) * (S + n - 2).choose (n - 2) =
        (S + n - 1).choose (n - 1) * ((n : ℝ) - 1) := by
      have := congrArg (fun k : ℕ ↦ (k : ℝ)) hid
      push_cast [show 1 ≤ S + n by omega, show 1 ≤ n by omega] at this
      exact this
    have hn3 : (n : ℝ) * n * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have key : (n : ℝ) * n * (S + n - 2).choose (n - 2) ≤
        (S + n - 1).choose (n - 1) * ((n : ℝ) ^ 3 / ((S : ℝ) + n - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos]
      calc (n : ℝ) * n * (S + n - 2).choose (n - 2) * ((S : ℝ) + n - 1) =
            n * n * (((S : ℝ) + n - 1) * (S + n - 2).choose (n - 2)) := by ring
        _ = n * n * ((S + n - 1).choose (n - 1) * ((n : ℝ) - 1)) := by rw [hidr]
        _ = (S + n - 1).choose (n - 1) * (n * n * ((n : ℝ) - 1)) := by ring
        _ ≤ (S + n - 1).choose (n - 1) * (n : ℝ) ^ 3 := by gcongr
    nlinarith

end Nat.Szekeres
