import TwistCompatibility.Elliptic.Dyadic.Check
import TwistCompatibility.Elliptic.Dyadic.Baseline
import TwistCompatibility.Elliptic.Dyadic.RankMasks

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (decode decode_size decode_mem)

abbrev Comparison := Fin 112 × Fin 112 × Label

theorem comparison_size : Fintype.card Comparison = 56 * 56 * 4 * 8 ∧
    Fintype.card Comparison = 100352 := by
  simp only [Comparison,Label,Fintype.card_prod,Fintype.card_fin]
  decide

theorem shifted_bit (i : Fin 112) (t l : Label) (r : Fin 2) :
    (entry (shifted (row i.val) t.val) r).testBit l.val = true ↔
    virtualRank i t l = r.val := by
  rw [shifted,entry_encode,pack_bit,row_rank,beq_iff_eq,Option.some.injEq]

def support (i : Fin 112) (t : Label) : Finset Label :=
  let x := shifted (row i.val) t.val
  decode (x.1 ||| x.2)

theorem support_mem (i : Fin 112) (t l : Label) :
    l ∈ support i t ↔ virtualRank i t l ≤ 1 := by
  rw [support,decode_mem,Nat.testBit_or,Bool.or_eq_true]
  change (entry (shifted (row i.val) t.val) 0).testBit l.val = true ∨
      (entry (shifted (row i.val) t.val) 1).testBit l.val = true ↔ _
  rw [shifted_bit,shifted_bit]
  change virtualRank i t l = 0 ∨ virtualRank i t l = 1 ↔ _
  omega

theorem five_support (i : Fin 112) (t : Label) : 5 ≤ (support i t).card := by
  have hi : row i.val ∈ profiles :=
    List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp (regroup.mem_iff.mp hi)
  have he : row i.val = a.1 := (List.mem_replicate.mp h).2
  rw [support,he,decode_size]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp five _ ha) _
    (List.mem_range.mpr t.isLt))

/-- Both simultaneous scores are small on at least two common labels,
even allowing two independent frame changes. -/
theorem common_labels (i j : Fin 112) (t u : Label) :
    2 ≤ (support i t ∩ support j u).card :=
  two_curves (five_support i t) (five_support j u)

def simultaneous (c : Comparison) : Prop :=
  ∃ l : Label, virtualRank c.1 0 l ≤ 1 ∧ virtualRank c.2.1 c.2.2 l ≤ 1

theorem simultaneous_all (c : Comparison) : simultaneous c := by
  obtain ⟨l,h⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le
    (common_labels c.1 c.2.1 0 c.2.2))
  exact ⟨l,by simpa only [Finset.mem_inter,support_mem] using h⟩

open scoped Classical in
theorem simultaneous_count : (Finset.univ.filter simultaneous).card = 100352 := by
  have h : Finset.univ.filter simultaneous = Finset.univ := by
    ext c
    simp [simultaneous_all c]
  rw [h,Finset.card_univ,comparison_size.2]

def allTypes (c : Comparison) : Prop :=
  ∀ r s : Fin 2, ∃ l : Label,
    virtualRank c.1 0 l = r.val ∧ virtualRank c.2.1 c.2.2 l = s.val

theorem full_spec (i j : Fin 112) (t : Label) :
    full (shifted (row i.val) 0) (shifted (row j.val) t.val) = true ↔ allTypes (i,j,t) := by
  rw [full_iff]
  refine forall_congr' fun r => forall_congr' fun s => ?_
  have hbound : entry (shifted (row j.val) t.val) s < 2^8 := by
    rw [shifted,entry_encode]
    exact pack_bound _
  rw [common_bit _ _ hbound]
  exact exists_congr fun l => and_congr (shifted_bit i 0 l r) (shifted_bit j t l s)

theorem weighted (f : List Nat → Nat) :
    (∑ i : Fin 112, f (row i.val)) =
      (groups.map fun a => a.2 * f a.1).sum := by
  have hs : (List.finRange 112).toFinset = Finset.univ := by ext; simp
  have hr : List.range 112 = (List.finRange 112).map Fin.val := by decide +kernel
  have he : ((List.finRange 112).map fun i => f (row i.val)) = profiles.map f := by
    rw [profiles,hr,List.map_map,List.map_map]
    rfl
  rw [← hs,List.sum_toFinset _ (List.nodup_finRange 112),he,(regroup.map f).sum_eq,ungroup]
  generalize groups = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
      List.map_cons,List.sum_cons,ih,smul_eq_mul]

theorem offset_sum (a b : List Nat) :
    (∑ t : Label, if full (shifted a 0) (shifted b t.val) then 1 else 0) = offsetsFor a b := by
  have hs : (List.finRange 8).toFinset = Finset.univ := by ext; simp
  rw [← hs,← Finset.card_filter,← List.toFinset_filter,
    List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _),offsetsFor,
    show List.range 8 = (List.finRange 8).map Fin.val by decide +kernel,
    List.filter_map,List.length_map]
  rfl

open scoped Classical in
/-- No quotient by symmetries in this cardinality. The intermediate
histogram is related to the generated table by a multiplicity-preserving
permutation on each of the two axes. -/
theorem all_types_count : (Finset.univ.filter allTypes).card = 29315 := by
  let p (c : Comparison) :=
    full (shifted (row c.1.val) 0) (shifted (row c.2.1.val) c.2.2.val) = true
  have he : Finset.univ.filter allTypes = Finset.univ.filter p :=
    Finset.filter_congr fun c _ => (full_spec c.1 c.2.1 c.2.2).symm
  rw [he,Finset.card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,offset_sum]
  have h (x : List Nat) := weighted (offsetsFor x)
  simp only [h]
  rw [weighted (fun x => (groups.map fun b => b.2 * offsetsFor x b.1).sum)]
  exact all_four

end TwistCompatibility.Elliptic.Dyadic
