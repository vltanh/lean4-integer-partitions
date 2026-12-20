module

public import IntegerPartitions.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-! # Compositions into a given number of parts

A composition of `m` indexed by a finite type `ι` is a map `c : ι → ℕ` with positive values summing
to `m`: an ordered partition of `m` into `card ι` parts. This file counts the compositions and
compares those with distinct parts with the partitions into distinct parts, for the proof of
Theorem 4.1 of Erdős and Lehner (`Nat.erdosLehner_fewParts`).

## Main statements

* `Nat.FewParts.card_compositions`: there are `C(m-1, k-1)` compositions of `m ≥ 1` into `k ≥ 1`
  parts (Erdős-Lehner, Lemma 4.5).
* `Nat.FewParts.card_injective_compositions`: the compositions of `m` into `k` distinct parts are
  `k!` times as many as the partitions of `m` into `k` distinct parts.
* `Nat.FewParts.card_not_injective_compositions_le`: at most `C(k, 2) C(m-2, k-2)` compositions of
  `m` into `k ≥ 2` parts have a repeated part (the count of Canfield 1997, Comment 5).

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Lemma 4.5.
* E. R. Canfield, *From recursions to asymptotics: on Szekeres' formula for the number of
  partitions*, Electron. J. Combin. 4(2) (1997), R6, Comment 5.
-/

@[expose] public section

open Finset

namespace Nat.FewParts

/-- The compositions of `m` indexed by `ι`: the maps `c : ι → ℕ` with positive values summing to
`m`. -/
def compositions (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℕ) :=
  {c ∈ Fintype.piFinset fun _ : ι ↦ Icc 1 m | ∑ i, c i = m}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_compositions {m : ℕ} {c : ι → ℕ} :
    c ∈ compositions ι m ↔ (∀ i, 0 < c i) ∧ ∑ i, c i = m := by
  simp only [compositions, mem_filter, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩, fun h ↦ ⟨fun i ↦ ⟨h.1 i, ?_⟩, h.2⟩⟩
  rw [← h.2]
  exact single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (mem_univ i)

/-- The partition of `m` whose parts are the nonzero entries of `l` when `l` sums to `m`, and the
one-part partition otherwise. -/
def partitionOf (m : ℕ) (l : Multiset ℕ) : m.Partition :=
  if h : l.sum = m then Partition.ofSums m l h else Partition.indiscrete m

theorem parts_partitionOf {m : ℕ} {l : Multiset ℕ} (h : l.sum = m) :
    (partitionOf m l).parts = l.filter (· ≠ 0) := by
  simp [partitionOf, h]

theorem parts_partitionOf_of_pos {m : ℕ} {l : Multiset ℕ} (h : l.sum = m)
    (hl : ∀ x ∈ l, 0 < x) : (partitionOf m l).parts = l := by
  rw [parts_partitionOf h, Multiset.filter_eq_self]
  exact fun x hx ↦ (hl x hx).ne'

/-! ### Lemma 4.5: the number of compositions -/

/-- The composition of `m` as a set whose boundaries are `0`, `m` and the shifts by one of the
points of `S`. -/
private theorem card_boundaries_symm {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (m - 1))) :
    ((compositionAsSetEquiv m).symm S).boundaries.card = S.card + 2 := by
  let f : Fin (m - 1) ↪ Fin (m + 1) :=
    ⟨fun j ↦ ⟨j + 1, by have := j.isLt; omega⟩, fun a b h ↦ by
      simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at h; exact Fin.ext h⟩
  have e : ((compositionAsSetEquiv m).symm S).boundaries =
      insert 0 (insert (Fin.last m) (S.map f)) := by
    ext i
    simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.mem_toFinset, Set.mem_ofPred_eq,
      mem_insert, mem_map, exists_prop]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, Fin.ext h.symm⟩)
    · rintro (h | h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  rw [e, card_insert_of_notMem, card_insert_of_notMem, card_map]
  · intro h
    obtain ⟨j, -, hj⟩ := mem_map.1 h
    have h1 : (j : ℕ) + 1 = m := congrArg Fin.val hj
    have := j.isLt
    omega
  · intro h
    rcases mem_insert.1 h with h | h
    · have h1 : 0 = m := congrArg Fin.val h
      omega
    · obtain ⟨j, -, hj⟩ := mem_map.1 h
      have h1 : (j : ℕ) + 1 = 0 := congrArg Fin.val hj
      omega

/-- Mathlib's compositions of `m ≥ 1` of length `k ≥ 1` number `C(m-1, k-1)`: through their
boundaries `0 < a₁ < a₁ + a₂ < ⋯ < m`, they correspond to the `(k-1)`-subsets of
`{1, …, m-1}`. -/
private theorem card_composition_length {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    #{c : Composition m | c.length = k} = (m - 1).choose (k - 1) := by
  have hlen : ∀ s : CompositionAsSet m, s.length = (compositionAsSetEquiv m s).card + 1 := by
    intro s
    have h := card_boundaries_symm hm (compositionAsSetEquiv m s)
    rw [Equiv.symm_apply_apply] at h
    rw [CompositionAsSet.length, h]
    omega
  have hu : (m - 1).choose (k - 1) = #(powersetCard (k - 1) (univ : Finset (Fin (m - 1)))) := by
    rw [card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hu]
  refine card_equiv ((compositionEquiv m).trans (compositionAsSetEquiv m)) fun c ↦ ?_
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, Equiv.trans_apply]
  have h : c.length = (compositionAsSetEquiv m c.toCompositionAsSet).card + 1 := by
    rw [← Composition.toCompositionAsSet_length]
    exact hlen _
  change c.length = k ↔ (compositionAsSetEquiv m c.toCompositionAsSet).card = k - 1
  rw [h]
  constructor <;> intro <;> omega

/-- A list of length `k` is the list of its first `k` entries. -/
theorem ofFn_getD {k : ℕ} {l : List ℕ} (hl : l.length = k) :
    List.ofFn (fun i : Fin k ↦ l.getD i 0) = l := by
  subst hl
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- **Erdős-Lehner, Lemma 4.5** for `Fin k`: the compositions of `m ≥ 1` into `k ≥ 1` parts number
`C(m-1, k-1)`. The source makes the composition `a₁ + ⋯ + a_k` correspond to the combination
`a₁, a₁ + a₂, …, a₁ + ⋯ + a_{k-1}` of `k - 1` of the integers `1, …, m-1`; these partial sums are
the boundaries of Mathlib's `Composition`, and the correspondence is
`compositionAsSetEquiv`. -/
theorem card_compositions_fin {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    #(compositions (Fin k) m) = (m - 1).choose (k - 1) := by
  rw [← card_composition_length hm hk]
  refine card_bij' (fun c hc ↦ ⟨List.ofFn c, ?_, ?_⟩) (fun c _ ↦ fun i ↦ c.blocks.getD i 0)
    ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (mem_compositions.1 hc).1 i
  · rw [List.sum_ofFn]
    exact (mem_compositions.1 hc).2
  · intro c _
    simp [Composition.length]
  · intro c hc
    simp only [mem_filter, mem_univ, true_and, Composition.length] at hc
    rw [mem_compositions]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact c.blocks_pos (List.getElem_mem _)
    · rw [← List.sum_ofFn, ofFn_getD hc, c.blocks_sum]
  · intro c _
    funext i
    simp
  · intro c hc
    simp only [mem_filter, mem_univ, true_and, Composition.length] at hc
    exact Composition.ext (ofFn_getD hc)

/-- **Erdős-Lehner, Lemma 4.5**: the compositions of `m ≥ 1` indexed by a type with `k ≥ 1`
elements number `C(m-1, k-1)`. -/
theorem card_compositions {m : ℕ} (hm : 1 ≤ m) (hι : 1 ≤ Fintype.card ι) :
    #(compositions ι m) = (m - 1).choose (Fintype.card ι - 1) := by
  rw [← card_compositions_fin hm hι]
  refine card_equiv ((Fintype.equivFin ι).arrowCongr (Equiv.refl ℕ)) fun c ↦ ?_
  simp only [mem_compositions, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm c]
  refine and_congr_left fun _ ↦ ⟨fun h j ↦ h _, fun h i ↦ ?_⟩
  simpa using h (Fintype.equivFin ι i)

/-! ### Compositions with distinct parts -/

/-- The partitions of `m` into exactly `k` distinct parts. -/
def distinctParts (m k : ℕ) : Finset m.Partition :=
  {p | p.parts.card = k ∧ p.parts.Nodup}

/-- The compositions of `m` into `k` distinct parts are `k!` times as many as the partitions of
`m` into `k` distinct parts: the parts of a partition into `k` distinct parts can be ordered in
`k!` ways (Erdős-Lehner, proof of Theorem 4.1). -/
theorem card_injective_compositions (m k : ℕ) :
    #{c ∈ compositions (Fin k) m | Function.Injective c} = k ! * #(distinctParts m k) := by
  classical
  have hparts : ∀ c ∈ compositions (Fin k) m,
      (partitionOf m (univ.val.map c)).parts = univ.val.map c := by
    intro c hc
    refine parts_partitionOf_of_pos (mem_compositions.1 hc).2 fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_compositions.1 hc).1 i
  rw [card_eq_sum_card_fiberwise (f := fun c ↦ partitionOf m (univ.val.map c))
    (t := distinctParts m k), mul_comm, ← smul_eq_mul, ← sum_const]
  · refine sum_congr rfl fun p hp ↦ ?_
    simp only [distinctParts, mem_filter, mem_univ, true_and] at hp
    set l := p.parts.toList with hl_def
    have hl : (l : Multiset ℕ) = p.parts := Multiset.coe_toList _
    have hlen : l.length = k := by rw [Multiset.length_toList, hp.1]
    have hnd : l.Nodup := by rw [← Multiset.coe_nodup, hl]; exact hp.2
    rw [← hlen, ← List.length_permutations, ← List.toFinset_card_of_nodup
      (List.nodup_permutations l hnd), hlen]
    refine card_bij' (fun c _ ↦ List.ofFn c) (fun L _ ↦ fun i ↦ L.getD i 0) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter] at hc
      rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, hl, ← Fin.univ_val_map,
        ← hparts c hc.1.1, hc.2]
    · intro L hL
      rw [List.mem_toFinset, List.mem_permutations] at hL
      have hLl : L.length = k := by rw [hL.length_eq, hlen]
      have hof := ofFn_getD hLl
      have hLp : (L : Multiset ℕ) = p.parts := by rw [Multiset.coe_eq_coe.2 hL, hl]
      have hc : (fun i : Fin k ↦ L.getD i 0) ∈ compositions (Fin k) m := by
        rw [mem_compositions]
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by omega)]
          exact p.parts_pos (by rw [← hLp]; exact Multiset.mem_coe.2 (List.getElem_mem _))
        · rw [← List.sum_ofFn, hof, ← Multiset.sum_coe, hLp, p.parts_sum]
      simp only [mem_filter]
      refine ⟨⟨hc, ?_⟩, ?_⟩
      · rw [← List.nodup_ofFn, hof]
        exact hL.nodup_iff.2 hnd
      · ext1
        rw [hparts _ hc, Fin.univ_val_map, hof, hLp]
    · intro c _
      funext i
      simp
    · intro L hL
      rw [List.mem_toFinset, List.mem_permutations] at hL
      exact ofFn_getD (by rw [hL.length_eq, hlen])
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    rw [mem_coe]
    simp only [distinctParts, mem_filter, mem_univ, true_and, hparts c hc.1]
    exact ⟨by simp, Multiset.Nodup.map hc.2 univ.nodup⟩

/-! ### Compositions with a repeated part -/

/-- `∑_{h=1}^{n} C(n-h, r) = C(n, r+1)`. -/
private theorem sum_Icc_choose_sub (n r : ℕ) :
    ∑ h ∈ Icc 1 n, (n - h).choose r = n.choose (r + 1) := by
  have hrange : ∀ n, ∑ i ∈ range n, i.choose r = n.choose (r + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← hrange n]
  refine sum_nbij' (fun h ↦ n - h) (fun i ↦ n - i) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_Icc, mem_range] at hh ⊢
    omega
  · intro i hi
    simp only [mem_Icc, mem_range] at hi ⊢
    omega
  · intro h hh
    simp only [mem_Icc] at hh
    omega
  · intro i hi
    simp only [mem_range] at hi
    omega
  · intro h _
    rfl

/-- The compositions of `m` indexed by `Fin k` that take the value `h` on a set `S` of two indices
are at most as many as the compositions of `m - 2h` indexed by the other `k - 2` indices. -/
private theorem card_const_on_pair_le {m k h : ℕ} {S : Finset (Fin k)} (hS : S.card = 2) :
    #{c ∈ compositions (Fin k) m | ∀ i ∈ S, c i = h} ≤
      #(compositions {i : Fin k // i ∉ S} (m - 2 * h)) := by
  refine card_le_card_of_injOn (fun c i ↦ c i.val) ?_ ?_
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq] at hc
    simp only [mem_coe, mem_compositions]
    refine ⟨fun i ↦ (mem_compositions.1 hc.1).1 i.val, ?_⟩
    have h1 : ∑ i : {i : Fin k // i ∉ S}, c i = ∑ i ∈ Sᶜ, c i :=
      (Finset.sum_subtype Sᶜ (fun i ↦ by simp) c).symm
    have h2 := Finset.sum_add_sum_compl S c
    rw [(mem_compositions.1 hc.1).2, sum_congr rfl hc.2, sum_const, hS, smul_eq_mul] at h2
    change ∑ i : {i : Fin k // i ∉ S}, c i = m - 2 * h
    omega
  · intro c hc c' hc' hcc'
    simp only [coe_filter, Set.mem_ofPred_eq] at hc hc'
    funext i
    by_cases hi : i ∈ S
    · rw [hc.2 i hi, hc'.2 i hi]
    · exact congrFun hcc' ⟨i, hi⟩

/-- **The count of Canfield 1997, Comment 5**: at most `C(k, 2) C(m-2, k-2)` compositions of `m`
into `k ≥ 2` parts have a repeated part. Canfield bounds them by `C(k, 2) ∑_{h ≥ 1} C(m-2h-1, k-3)`
(the two equal parts, their value `h`, and a composition of `m - 2h` into the other `k - 2`
parts), then by `C(k, 2) ∑_{h ≥ 1} C(m-2-h, k-3) = C(k, 2) C(m-2, k-2)`. For `k = 2` the only
such composition is `m/2 + m/2`. -/
theorem card_not_injective_compositions_le {m k : ℕ} (hk : 2 ≤ k) :
    #{c ∈ compositions (Fin k) m | ¬ Function.Injective c} ≤
      k.choose 2 * (m - 2).choose (k - 2) := by
  classical
  obtain rfl | hk3 := hk.eq_or_lt
  · -- `k = 2`: a composition `c₀ + c₁` with `c₀ = c₁` is determined by `2 c₀ = m`.
    simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, one_mul]
    refine card_le_one.2 fun c hc c' hc' ↦ ?_
    simp only [mem_filter, mem_compositions, Fin.sum_univ_two] at hc hc'
    obtain ⟨⟨-, hs⟩, hni⟩ := hc
    obtain ⟨⟨-, hs'⟩, hni'⟩ := hc'
    have h01 : ∀ d : Fin 2 → ℕ, ¬ Function.Injective d → d 0 = d 1 := by
      intro d hd
      by_contra hne
      refine hd fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have e := h01 c hni
    have e' := h01 c' hni'
    funext i
    fin_cases i <;> simp <;> omega
  -- `k ≥ 3`
  have hcover : {c ∈ compositions (Fin k) m | ¬ Function.Injective c} ⊆
      (powersetCard 2 (univ : Finset (Fin k))).biUnion fun S ↦
        (Icc 1 m).biUnion fun h ↦ {c ∈ compositions (Fin k) m | ∀ i ∈ S, c i = h} := by
    intro c hc
    simp only [mem_filter, Function.Injective, not_forall] at hc
    obtain ⟨hc, i, j, hij, hne⟩ := hc
    have hpos := (mem_compositions.1 hc).1
    have hle : c i ≤ m := by
      rw [← (mem_compositions.1 hc).2]
      exact single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (mem_univ i)
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_Icc, mem_filter]
    refine ⟨{i, j}, card_pair hne, c i, ⟨hpos i, hle⟩, hc, ?_⟩
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · rfl
    · rw [mem_singleton.1 hl, hij]
  have hterm : ∀ S ∈ powersetCard 2 (univ : Finset (Fin k)), ∀ h ∈ Icc 1 m,
      #{c ∈ compositions (Fin k) m | ∀ i ∈ S, c i = h} ≤
        if h ≤ m - 2 then (m - 2 - h).choose (k - 3) else 0 := by
    intro S hS h hh
    rw [mem_powersetCard] at hS
    rw [mem_Icc] at hh
    refine (card_const_on_pair_le hS.2).trans ?_
    have hcard : Fintype.card {i : Fin k // i ∉ S} = k - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS.2, Fintype.card_fin]
    obtain hm | hm := Nat.eq_zero_or_pos (m - 2 * h)
    · -- `2h ≥ m`: the other `k - 2 ≥ 1` parts would sum to `0`
      have : compositions {i : Fin k // i ∉ S} (m - 2 * h) = ∅ := by
        rw [hm, eq_empty_iff_forall_notMem]
        intro c hc
        rw [mem_compositions] at hc
        have hne : Nonempty {i : Fin k // i ∉ S} := by
          rw [← Fintype.card_pos_iff, hcard]; omega
        obtain ⟨i⟩ := hne
        have := hc.1 i
        have := single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (mem_univ i)
        omega
      rw [this, card_empty]
      exact Nat.zero_le _
    · rw [card_compositions hm (by rw [hcard]; omega), hcard, ite_eq_left (by omega)]
      exact Nat.choose_le_choose _ (by omega)
  calc #{c ∈ compositions (Fin k) m | ¬ Function.Injective c}
      ≤ ∑ S ∈ powersetCard 2 (univ : Finset (Fin k)),
          ∑ h ∈ Icc 1 m, #{c ∈ compositions (Fin k) m | ∀ i ∈ S, c i = h} :=
        (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
    _ ≤ ∑ _S ∈ powersetCard 2 (univ : Finset (Fin k)),
          ∑ h ∈ Icc 1 m, if h ≤ m - 2 then (m - 2 - h).choose (k - 3) else 0 :=
        sum_le_sum fun S hS ↦ sum_le_sum fun h hh ↦ hterm S hS h hh
    _ = k.choose 2 * (m - 2).choose (k - 2) := by
        rw [sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← sum_filter]
        have : {h ∈ Icc 1 m | h ≤ m - 2} = Icc 1 (m - 2) := by
          ext h; simp only [mem_filter, mem_Icc]; omega
        rw [this, sum_Icc_choose_sub, show k - 3 + 1 = k - 2 by omega]

end Nat.FewParts
