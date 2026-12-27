module

public import SymmetricTableauxAndCodingBounds.ParDigits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Glaisher


open Finset Nat.Partition

variable {d n : ℕ}

abbrev Regular (d n : ℕ) := ↥(restricted n (fun a => ¬ d ∣ a))

abbrev Bounded (d n : ℕ) := ↥(countRestricted n d)

lemma regular_mem (p : Regular d n) (b : ℕ) (hb : b ∈ p.val.parts) : b ∈ bases d n :=
  mem_bases.mpr ⟨⟨p.val.parts_pos hb, le_of_mem_parts hb⟩,(mem_filter.mp p.property).2 b hb⟩

lemma count_lt (hd : 1 < d) (q : Bounded d n) (b : ℕ) : q.val.parts.count b < d := by
  by_cases h : b ∈ q.val.parts
  · exact (mem_filter.mp q.property).2 b h
  · rw [Multiset.count_eq_zero_of_notMem h]; omega

def expand (p : Regular d n) (x : ℕ × ℕ) := digit d (p.val.parts.count x.1) x.2

def compress (q : Bounded d n) (b : ℕ) :=
  readDigits d n (fun e => q.val.parts.count (d^e*b))

lemma expand_sum (hd : 1 < d) (p : Regular d n) :
    (parts (points d n) (value d) (expand p)).sum = n := by
  rw [parts_sum,points,sum_product]
  refine Eq.trans ?_ (count_weight (regular_mem p))
  refine sum_congr rfl fun b _ => ?_
  have h := read_digit hd ((count_bound p.val b).trans_lt (Nat.lt_pow_self hd))
  simp only [value,expand,← mul_assoc,← Finset.sum_mul]
  exact congrArg (· * b) h

lemma compress_sum (hd : 1 < d) (q : Bounded d n) :
    (parts (bases d n) id (compress q)).sum = n := by
  have he := count_weight (p:=q.val) (s:=(points d n).image (value d)) fun a ha =>
    covers hd (q.val.parts_pos ha) (le_of_mem_parts ha)
  rw [sum_image (index_injective hd),points,sum_product] at he
  rw [parts_sum]
  simpa only [compress,readDigits,Finset.sum_mul,id_eq,mul_assoc,value] using he

def groupParts (hd : 1 < d) (p : Regular d n) : Bounded d n :=
  let s := parts (points d n) (value d) (expand p)
  let q : Nat.Partition n := ⟨s,by
    intro b hb
    change b ∈ s at hb
    obtain ⟨x,hx,rfl⟩ := parts_mem hb
    exact value_pos hd hx,expand_sum hd p⟩
  ⟨q,mem_filter.mpr ⟨mem_univ _,by
    intro b hb
    change b ∈ s at hb
    obtain ⟨x,hx,rfl⟩ := parts_mem hb
    rw [show q.parts = s by rfl,parts_count (index_injective hd) _ hx]
    exact Nat.mod_lt _ (by omega)⟩⟩

def splitParts (hd : 1 < d) (q : Bounded d n) : Regular d n :=
  let s := parts (bases d n) id (compress q)
  let p : Nat.Partition n := ⟨s,by
    intro b hb
    change b ∈ s at hb
    obtain ⟨x,hx,rfl⟩ := parts_mem hb
    exact (mem_bases.mp hx).1.1,compress_sum hd q⟩
  ⟨p,mem_filter.mpr ⟨mem_univ _,by
    intro b hb
    change b ∈ s at hb
    obtain ⟨x,hx,rfl⟩ := parts_mem hb
    exact (mem_bases.mp hx).2⟩⟩

lemma group_count (hd : 1 < d) (p : Regular d n) {b e : ℕ}
    (hb : b ∈ bases d n) (he : e < n) :
    (groupParts hd p).val.parts.count (d^e*b) = digit d (p.val.parts.count b) e :=
  parts_count (index_injective hd) (expand p) (i:=(b,e))
    (mem_product.mpr ⟨hb,mem_range.mpr he⟩)

lemma split_count (hd : 1 < d) (q : Bounded d n) {b : ℕ} (hb : b ∈ bases d n) :
    (splitParts hd q).val.parts.count b = compress q b :=
  parts_count (v:=id) (fun _ _ _ _ h => h) (compress q) hb

lemma split_group (hd : 1 < d) (p : Regular d n) : splitParts hd (groupParts hd p) = p := by
  refine Subtype.ext (Nat.Partition.ext (Multiset.ext.mpr fun b => ?_))
  by_cases hb : b ∈ bases d n
  · rw [split_count hd _ hb,compress]
    refine Eq.trans ?_ (read_digit hd ((count_bound p.val b).trans_lt (Nat.lt_pow_self hd)))
    exact sum_congr rfl fun e he =>
      congrArg (· * d^e) (group_count hd p hb (mem_range.mp he))
  · rw [Multiset.count_eq_zero_of_notMem (mt (regular_mem _ b) hb),
      Multiset.count_eq_zero_of_notMem (mt (regular_mem _ b) hb)]

lemma group_split (hd : 1 < d) (q : Bounded d n) : groupParts hd (splitParts hd q) = q := by
  refine Subtype.ext (Nat.Partition.ext (Multiset.ext.mpr fun a => ?_))
  by_cases ha : a ∈ (points d n).image (value d)
  · obtain ⟨⟨b,e⟩,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hb,he⟩ := mem_product.mp hp
    rw [value,group_count hd _ hb (mem_range.mp he),split_count hd _ hb]
    exact digit_read hd (f:=fun e => q.val.parts.count (d^e*b))
      (fun _ => count_lt hd q _) (mem_range.mp he)
  · have zero (p : Nat.Partition n) : p.parts.count a = 0 :=
      Multiset.count_eq_zero_of_notMem fun h => ha (covers hd (p.parts_pos h) (le_of_mem_parts h))
    rw [zero,zero]

def glaisherEquiv (hd : 1 < d) (n : ℕ) : Regular d n ≃ Bounded d n :=
  ⟨groupParts hd, splitParts hd, split_group hd, group_split hd⟩

theorem glaisher (hd : 1 < d) (n : ℕ) :
    #(restricted n (fun a => ¬ d ∣ a)) = #(countRestricted n d) := by
  simpa [Regular,Bounded] using Fintype.card_congr (glaisherEquiv hd n)

def oddDistinctEquiv (n : ℕ) : ↥(odds n) ≃ ↥(distincts n) :=
  (Equiv.subtypeEquivRight (p:=fun p => p ∈ odds n)
    (q:=fun p => p ∈ restricted n (fun a => ¬ 2 ∣ a)) fun _ => by simp [odds,even_iff_two_dvd]).trans
      ((glaisherEquiv (d:=2) (by decide) n).trans
        (Equiv.subtypeEquivRight (fun _ => by rw [countRestricted_two])))

theorem odd_distinct (n : ℕ) : #(odds n) = #(distincts n) := by
  simpa using Fintype.card_congr (oddDistinctEquiv n)

theorem one_degenerate (n : ℕ) :
    restricted n (fun a => ¬ 1 ∣ a) = countRestricted n 1 := by
  ext p
  simp [restricted,countRestricted]

theorem zero_boundary :
    #(restricted 1 (fun a => ¬ 0 ∣ a)) = 1 ∧ #(countRestricted 1 0) = 0 := by
  simp [restricted,countRestricted]

end SymmetricTableauxAndCodingBounds.Glaisher
