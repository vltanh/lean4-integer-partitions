module

public import IntegerPartitions.ErdosLehner.Compositions

/-! # Erdős-Lehner, Lemma 4.4: partitions with a repeated part

Merging the equal parts of a partition of `m` into exactly `k` parts, not all distinct, gives a
partition into `k - t` parts for some `1 ≤ t ≤ k - 1`, and a partition into `k - t` parts arises in
this way from at most `4^t k^t` partitions. Hence the partitions of `m` into exactly `k` parts
not all distinct number at most `∑_{t=1}^{k-1} 4^t k^t q(m, k - t)`.

## Main statements

* `Nat.FewParts.merge`: the merging map (4.51)-(4.52).
* `Nat.FewParts.card_codes_le`: the count of decompositions (4.54)-(4.56).
* `Nat.FewParts.card_repeatedParts_le`: Lemma 4.4.

## References

* P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
  integer*, Duke Math. J. 8 (1941), 335-345, Lemma 4.4 and footnotes 9 and 11.
-/

@[expose] public section

open Finset

namespace Nat.FewParts

/-- The partitions of `m` into exactly `k` parts, not all distinct. -/
def repeatedParts (m k : ℕ) : Finset m.Partition :=
  {p | p.parts.card = k ∧ ¬ p.parts.Nodup}

/-- **The merging map** (Erdős-Lehner (4.51), (4.52)): the partition `m = t₁ b₁ + ⋯ + t_x b_x`
with `t_i` equal parts `b_i` is sent to the partition with the parts `c_i = t_i b_i`. -/
def merge {m : ℕ} (p : m.Partition) : m.Partition :=
  partitionOf m (p.parts.toFinset.val.map fun b ↦ p.parts.count b * b)

theorem parts_merge {m : ℕ} (p : m.Partition) :
    (merge p).parts = p.parts.toFinset.val.map fun b ↦ p.parts.count b * b := by
  refine parts_partitionOf_of_pos ?_ fun x hx ↦ ?_
  · have h := Finset.sum_multiset_count p.parts
    rw [p.parts_sum] at h
    simp only [smul_eq_mul] at h
    exact h.symm
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    have hb' : b ∈ p.parts := Multiset.mem_toFinset.1 hb
    exact Nat.mul_pos (Multiset.count_pos.2 hb') (p.parts_pos hb')

/-- The parts of `merge p` coming from repeated parts of `p`, with their multiplicities: the
pairs `(t b, t)` for the distinct parts `b` of `p` of multiplicity `t ≥ 2`. These are the source's
choice of the `v` parts `d_{i_1}, …, d_{i_v}` and of the numbers `w_1, …, w_v` of equal parts into
which they split back ((4.53)-(4.54)). -/
def mergedPairs {m : ℕ} (p : m.Partition) : Multiset (ℕ × ℕ) :=
  (p.parts.toFinset.filter fun b ↦ 2 ≤ p.parts.count b).val.map
    fun b ↦ (p.parts.count b * b, p.parts.count b)

/-- A partition is recovered from its merge and its merged pairs: split each `(c, w)` into `w`
parts `c / w`, and keep the other parts of the merge. -/
theorem parts_eq_of_merge {m : ℕ} (p : m.Partition) :
    p.parts = (mergedPairs p).bind (fun x ↦ Multiset.replicate x.2 (x.1 / x.2)) +
      ((merge p).parts - (mergedPairs p).map Prod.fst) := by
  classical
  set F := p.parts.toFinset
  set P : ℕ → Prop := fun b ↦ 2 ≤ p.parts.count b
  set g : ℕ → ℕ := fun b ↦ p.parts.count b * b
  set h : ℕ → Multiset ℕ := fun b ↦ Multiset.replicate (p.parts.count b) b
  have hcount : ∀ b ∈ F, 1 ≤ p.parts.count b := fun b hb ↦
    Multiset.count_pos.2 (Multiset.mem_toFinset.1 hb)
  have h1 : (mergedPairs p).bind (fun x ↦ Multiset.replicate x.2 (x.1 / x.2)) =
      (F.filter P).val.bind h := by
    rw [mergedPairs, Multiset.bind_map]
    refine Multiset.bind_congr fun b hb ↦ ?_
    have := hcount b (mem_filter.1 hb).1
    simp only [h, Nat.mul_div_cancel_left _ (by omega : 0 < p.parts.count b)]
  have h2 : (mergedPairs p).map Prod.fst = (F.filter P).val.map g := by
    rw [mergedPairs, Multiset.map_map]
    rfl
  have h3 : (merge p).parts = (F.filter P).val.map g + (F.filter fun b ↦ ¬ P b).val.map g := by
    rw [parts_merge, ← Multiset.map_add, filter_val, filter_val, Multiset.filter_add_not]
  have h4 : (F.filter fun b ↦ ¬ P b).val.map g = (F.filter fun b ↦ ¬ P b).val := by
    conv_rhs => rw [← Multiset.map_id (F.filter fun b ↦ ¬ P b).val]
    refine Multiset.map_congr rfl fun b hb ↦ ?_
    have hb' := mem_filter.1 hb
    have := hcount b hb'.1
    have h1 : p.parts.count b = 1 := by simp only [P] at hb'; omega
    simp [g, h1]
  have h5 : (F.filter fun b ↦ ¬ P b).val.bind h = (F.filter fun b ↦ ¬ P b).val := by
    conv_rhs => rw [← Multiset.map_id (F.filter fun b ↦ ¬ P b).val]
    rw [← Multiset.bind_singleton]
    refine Multiset.bind_congr fun b hb ↦ ?_
    have hb' := mem_filter.1 hb
    have := hcount b hb'.1
    have h1 : p.parts.count b = 1 := by simp only [P] at hb'; omega
    simp [h, h1]
  have h6 : F.val.bind h = p.parts := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq p.parts]
    simp only [h, ← Multiset.nsmul_singleton]
    rfl
  rw [h1, h2, h3, add_tsub_cancel_left, h4, ← h5, ← Multiset.add_bind, filter_val, filter_val,
    Multiset.filter_add_not, h6]

/-! ### The count of decompositions -/

/-- The encodings of the decompositions (4.54): a composition `w` of some `j ≤ 2t` into parts
`w_i ≥ 2`, and a list of as many elements of `A` (the parts `d_{i_1}, …, d_{i_v}` that are
split). -/
def codes (t : ℕ) (A : Finset ℕ) : Finset (List ℕ × List ℕ) :=
  (Icc 1 (2 * t)).biUnion fun j ↦
    ({c : Composition j | ∀ b ∈ c.blocks, 2 ≤ b} : Finset (Composition j)).biUnion
      fun c ↦ (Fintype.piFinset fun _ : Fin c.length ↦ A).image fun f ↦ (c.blocks, List.ofFn f)

/-- **The count of decompositions** (Erdős-Lehner (4.55), (4.56)): the decompositions
`w_1 + ⋯ + w_v = v + t` with `w_i ≥ 2` have `v + t ≤ 2t`. Listed in some order, they are
compositions of `v + t`, so there are at most `2^0 + 2^1 + ⋯ + 2^(2t-1) < 4^t` of them: the bound
`p(1) + ⋯ + p(2t) < 4^t` of the source, which obtains `p(j) ≤ 2^(j-1)` from the `2^(j-1)`
compositions of `j` (footnotes 9 and 11). The choices of the `v ≤ t` parts that are split number at
most `|A|^v ≤ |A|^t`. -/
theorem card_codes_le (t : ℕ) (A : Finset ℕ) : #(codes t A) ≤ 4 ^ t * #A ^ t := by
  have hlen : ∀ j, 1 ≤ j → ∀ c : Composition j, (∀ b ∈ c.blocks, 2 ≤ b) →
      1 ≤ c.length ∧ 2 * c.length ≤ j := by
    intro j hj c hc
    have h := Multiset.card_nsmul_le_sum (s := (c.blocks : Multiset ℕ)) (a := 2)
      fun x hx ↦ hc x (Multiset.mem_coe.1 hx)
    rw [Multiset.coe_card, Multiset.sum_coe, c.blocks_sum, smul_eq_mul] at h
    refine ⟨?_, by rw [Composition.length]; omega⟩
    by_contra h0
    have : c.blocks = [] := List.eq_nil_of_length_eq_zero (by rw [← Composition.length]; omega)
    have := c.blocks_sum
    simp_all
  calc #(codes t A)
      ≤ ∑ j ∈ Icc 1 (2 * t), ∑ c ∈ ({c : Composition j | ∀ b ∈ c.blocks, 2 ≤ b} :
          Finset (Composition j)), #A ^ c.length := by
        refine card_biUnion_le.trans (sum_le_sum fun j _ ↦ card_biUnion_le.trans
          (sum_le_sum fun c _ ↦ Finset.card_image_le.trans ?_))
        rw [Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ j ∈ Icc 1 (2 * t), ∑ _c ∈ ({c : Composition j | ∀ b ∈ c.blocks, 2 ≤ b} :
          Finset (Composition j)), #A ^ t := by
        refine sum_le_sum fun j hj ↦ sum_le_sum fun c hc ↦ ?_
        rw [mem_Icc] at hj
        rw [mem_filter] at hc
        obtain ⟨h1, h2⟩ := hlen j hj.1 c hc.2
        rcases Nat.eq_zero_or_pos #A with hA | hA
        · rw [hA, zero_pow (by omega)]
          exact Nat.zero_le _
        · exact Nat.pow_le_pow_right hA (by omega)
    _ ≤ ∑ j ∈ Icc 1 (2 * t), 2 ^ (j - 1) * #A ^ t := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, composition_card]
    _ ≤ 4 ^ t * #A ^ t := by
        rw [← sum_mul, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
          show 4 ^ t = 2 ^ (2 * t) by rw [pow_mul]; norm_num]
        refine Nat.mul_le_mul_right _ (le_of_lt ?_)
        simpa using Nat.geomSum_lt le_rfl fun j hj ↦ mem_range.1 hj

/-! ### Lemma 4.4 -/

/-- The quantities of the source for a partition `p` with `k` parts: with `x` distinct parts and
`t = k - x`, the multiplicities `w ≥ 2` of the repeated parts sum to `v + t` with `v ≤ t`. -/
private theorem sum_snd_mergedPairs {m : ℕ} (p : m.Partition) :
    ((mergedPairs p).map Prod.snd).sum + 2 * #p.parts.toFinset ≤ 2 * p.parts.card ∧
      p.parts.card ≤ ((mergedPairs p).map Prod.snd).sum + #p.parts.toFinset := by
  classical
  set F := p.parts.toFinset
  have hcount : ∀ b ∈ F, 1 ≤ p.parts.count b := fun b hb ↦
    Multiset.count_pos.2 (Multiset.mem_toFinset.1 hb)
  have hsum : ((mergedPairs p).map Prod.snd).sum =
      ∑ b ∈ F.filter (fun b ↦ 2 ≤ p.parts.count b), p.parts.count b := by
    rw [mergedPairs, Multiset.map_map]
    rfl
  have htot := Multiset.toFinset_sum_count_eq p.parts
  rw [← sum_filter_add_sum_filter_not F (fun b ↦ 2 ≤ p.parts.count b)] at htot
  have hone : ∑ b ∈ F.filter (fun b ↦ ¬ 2 ≤ p.parts.count b), p.parts.count b =
      #(F.filter fun b ↦ ¬ 2 ≤ p.parts.count b) := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun b hb ↦ ?_
    have hb' := mem_filter.1 hb
    have := hcount b hb'.1
    omega
  have hcard := card_filter_add_card_filter_not (s := F) (fun b ↦ 2 ≤ p.parts.count b)
  have htwo : #(F.filter fun b ↦ 2 ≤ p.parts.count b) • 2 ≤
      ∑ b ∈ F.filter (fun b ↦ 2 ≤ p.parts.count b), p.parts.count b :=
    card_nsmul_le_sum _ _ _ fun b hb ↦ (mem_filter.1 hb).2
  rw [smul_eq_mul] at htwo
  rw [hsum]
  omega

/-- **Erdős-Lehner, Lemma 4.4** (counting form): the partitions of `m` into exactly `k` parts, not
all distinct, number at most `∑_{t=1}^{k-1} 4^t k^t q(m, k - t)`. A partition with `x` distinct
parts, `t = k - x ≥ 1`, merges into a partition with `k - t` parts (`merge`); the partition is
recovered from the merge and the decomposition (`parts_eq_of_merge`), and the decompositions
number at most `4^t k^t` (`card_codes_le`). -/
theorem card_repeatedParts_le (m k : ℕ) :
    #(repeatedParts m k) ≤
      ∑ t ∈ Icc 1 (k - 1), 4 ^ t * k ^ t * partitionNumberAtMost m (k - t) := by
  classical
  have hcover : repeatedParts m k ⊆ (Icc 1 (k - 1)).biUnion fun t ↦
      {p ∈ repeatedParts m k | #p.parts.toFinset = k - t} := by
    intro p hp
    have hp' := hp
    simp only [repeatedParts, mem_filter, mem_univ, true_and] at hp'
    have hlt : #p.parts.toFinset < k := by
      rw [Multiset.card_toFinset, ← hp'.1]
      refine lt_of_le_of_ne (Multiset.card_le_card (Multiset.dedup_le _)) fun h ↦ hp'.2 ?_
      rw [← Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) h.ge]
      exact Multiset.nodup_dedup _
    have hpos : 1 ≤ #p.parts.toFinset := by
      by_contra h0
      have h0' : p.parts.toFinset = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [Multiset.toFinset_eq_empty] at h0'
      exact hp'.2 (h0' ▸ Multiset.nodup_zero)
    rw [mem_biUnion]
    exact ⟨k - #p.parts.toFinset, mem_Icc.2 ⟨by omega, by omega⟩, mem_filter.2 ⟨hp, by omega⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun t ht ↦ ?_))
  rw [mem_Icc] at ht
  rw [partitionNumberAtMost]
  refine card_le_mul_card_image_of_maps_to (f := merge) ?_ _ fun ν hν ↦ ?_
  · intro p hp
    rw [mem_filter] at hp
    rw [Partition.mem_atMostParts, parts_merge, Multiset.card_map, card_val, hp.2]
  -- the fiber over `ν`
  rw [Partition.mem_atMostParts] at hν
  have hA : #ν.parts.toFinset ≤ k := by
    rw [Multiset.card_toFinset]
    exact (Multiset.card_le_card (Multiset.dedup_le _)).trans (hν.trans (Nat.sub_le k t))
  let enc : m.Partition → List ℕ × List ℕ := fun p ↦
    ((mergedPairs p).toList.map Prod.snd, (mergedPairs p).toList.map Prod.fst)
  calc #{p ∈ {p ∈ repeatedParts m k | #p.parts.toFinset = k - t} | merge p = ν}
      ≤ #(codes t ν.parts.toFinset) := by
        refine card_le_card_of_injOn enc (fun p hp ↦ ?_) (fun p hp p' hp' he ↦ ?_)
        · rw [coe_filter, Set.mem_ofPred_eq, mem_filter] at hp
          obtain ⟨⟨hp, hx⟩, hν⟩ := hp
          simp only [repeatedParts, mem_filter, mem_univ, true_and] at hp
          set L := (mergedPairs p).toList
          have hD : (L : Multiset (ℕ × ℕ)) = mergedPairs p := Multiset.coe_toList _
          have hsnd : (L.map Prod.snd).sum = ((mergedPairs p).map Prod.snd).sum := by
            rw [← hD, Multiset.map_coe, Multiset.sum_coe]
          obtain ⟨hj1, hj2⟩ := sum_snd_mergedPairs p
          have hw : ∀ w ∈ L.map Prod.snd, 2 ≤ w := by
            intro w hw
            obtain ⟨x, hxL, rfl⟩ := List.mem_map.1 hw
            have hx' : x ∈ mergedPairs p := by rw [← hD]; exact Multiset.mem_coe.2 hxL
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx'
            exact (mem_filter.1 hb).2
          have hc : ∀ c ∈ L.map Prod.fst, c ∈ ν.parts.toFinset := by
            intro c hc
            obtain ⟨x, hxL, rfl⟩ := List.mem_map.1 hc
            have hx' : x ∈ mergedPairs p := by rw [← hD]; exact Multiset.mem_coe.2 hxL
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx'
            rw [Multiset.mem_toFinset, ← hν, parts_merge]
            exact Multiset.mem_map.2 ⟨b, (mem_filter.1 hb).1, rfl⟩
          let c : Composition (L.map Prod.snd).sum :=
            ⟨L.map Prod.snd, fun {w} hw' ↦ by have := hw w hw'; omega, rfl⟩
          have hlen : (L.map Prod.fst).length = c.length := by
            simp [c, Composition.length]
          simp only [codes, mem_coe, mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and,
            mem_image, Fintype.mem_piFinset]
          refine ⟨(L.map Prod.snd).sum, ⟨by omega, by omega⟩, c, hw,
            fun i ↦ (L.map Prod.fst).getD i 0, fun i ↦ hc _ ?_, ?_⟩
          · change (L.map Prod.fst).getD i 0 ∈ L.map Prod.fst
            rw [List.getD_eq_getElem _ _ (by have := i.isLt; omega)]
            exact List.getElem_mem _
          · have hof : List.ofFn (fun i : Fin c.length ↦ (L.map Prod.fst).getD i 0) =
                L.map Prod.fst := List.ext_getElem (by simp [hlen]) fun i _ h ↦ by
              rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h
            rw [hof]
        · rw [coe_filter, Set.mem_ofPred_eq, mem_filter] at hp hp'
          have hL : ∀ L L' : List (ℕ × ℕ), L.map Prod.snd = L'.map Prod.snd →
              L.map Prod.fst = L'.map Prod.fst → L = L' := by
            intro L L' h1 h2
            rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_fst, List.unzip_snd,
              List.unzip_fst, List.unzip_snd, h1, h2]
          have hD : mergedPairs p = mergedPairs p' := by
            rw [← Multiset.coe_toList (mergedPairs p), ← Multiset.coe_toList (mergedPairs p'),
              hL _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)]
          ext1
          rw [parts_eq_of_merge p, parts_eq_of_merge p', hD, hp.2, hp'.2]
    _ ≤ 4 ^ t * #ν.parts.toFinset ^ t := card_codes_le t _
    _ ≤ 4 ^ t * k ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA t)

end Nat.FewParts
