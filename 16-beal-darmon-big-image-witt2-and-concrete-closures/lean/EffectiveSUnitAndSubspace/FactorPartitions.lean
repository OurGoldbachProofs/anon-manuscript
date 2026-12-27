import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.FactorPartitions

/-! Linear relations cut into minimal zero blocks and their multiplicative freedom. -/

variable {F I J : Type*} [Field F]

def MinimalZero (s : Finset I) (z : I → F) : Prop :=
  s.Nonempty ∧ ∑ i ∈ s, z i = 0 ∧
    ∀ t : Finset I, t ⊂ s → t.Nonempty → ∑ i ∈ t, z i ≠ 0

theorem choose_block (s : Finset I) (z : I → F) (hs : s.Nonempty)
    (hz : ∑ i ∈ s, z i = 0) : ∃ t ⊆ s, MinimalZero t z := by
  classical
  let choices := s.powerset.filter fun t => t.Nonempty ∧ ∑ i ∈ t, z i = 0
  have hm : s ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,hs,hz⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image choices Finset.card ⟨s,hm⟩
  obtain ⟨hts,htn,htz⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hts
  refine ⟨t,hsub,htn,htz,?_⟩
  intro u hu hne he
  have hmem : u ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hu.1.trans hsub), hne, he⟩
  exact (Finset.card_lt_card hu).not_ge (hmin u hmem)

theorem peel [DecidableEq I] (s : Finset I) (z : I → F) (hs : s.Nonempty)
    (hz : ∑ i ∈ s, z i = 0) :
    ∃ t ⊆ s, MinimalZero t z ∧ ∑ i ∈ s \ t, z i = 0 ∧ (s \ t).card < s.card := by
  obtain ⟨t,hsub,hm⟩ := choose_block s z hs hz
  refine ⟨t,hsub,hm,?_,?_⟩
  · have h := Finset.sum_sdiff (f := z) hsub
    rwa [hm.2.1, add_zero, hz] at h
  · rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_pos.mpr hm.1
    have := Finset.card_le_card hsub
    omega

theorem normalize [DecidableEq I] {s : Finset I} {z : I → F} (hm : MinimalZero s z)
    {j : I} (hj : j ∈ s) (nz : z j ≠ 0) :
    (∑ i ∈ s.erase j, z i / (-z j)) = 1 ∧
    ∀ t ⊆ s.erase j, t.Nonempty → ∑ i ∈ t, z i / (-z j) ≠ 0 := by
  constructor
  · rw [← Finset.sum_div]
    have h := Finset.sum_erase_add s z hj
    rw [hm.2.1] at h
    rw [eq_neg_of_add_eq_zero_left h, div_self (neg_ne_zero.mpr nz)]
  intro t ht hne
  have hproper : t ⊂ s := by
    refine ⟨ht.trans (Finset.erase_subset _ _), ?_⟩
    intro h
    exact (Finset.notMem_erase j s) (ht (h hj))
  rw [← Finset.sum_div]
  exact div_ne_zero (hm.2.2 t hproper hne) (neg_ne_zero.mpr nz)

theorem ratio_equivalence {x y : I → F} {i j : I} (hx : x j ≠ 0) (hy : y j ≠ 0)
    (hxi : x i ≠ 0) :
    x i / x j = y i / y j ↔ y i / x i = y j / x j := by
  rw [div_eq_div_iff hx hy, div_eq_div_iff hxi hx]
  constructor <;> intro h <;> linear_combination -h

theorem block_preserved {s : Finset I} {z : I → F} (hz : ∑ i ∈ s, z i = 0)
    (g : I → F) (c : F) (same : ∀ i ∈ s, g i = c) :
    ∑ i ∈ s, z i * g i = 0 := by
  calc
    _ = ∑ i ∈ s, z i * c := Finset.sum_congr rfl fun i hi => by rw [same i hi]
    _ = _ := by rw [← Finset.sum_mul, hz, zero_mul]

theorem all_relations [Fintype I] [Fintype J] [DecidableEq J] (label : I → J)
    (z : I → F) (g : J → F) (h : ∀ j, ∑ i with label i = j, z i = 0) :
    ∑ i, z i * g (label i) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := label) (t := Finset.univ) (fun i _ => Finset.mem_univ (label i))]
  exact Finset.sum_eq_zero fun j _ =>
    block_preserved (h j) (fun i => g (label i)) (g j)
      fun i hi => congrArg g (Finset.mem_filter.mp hi).2

theorem weighted_product [Fintype I] (z g : I → F) (e : I → ℕ) :
    (∏ i, (z i * g i) ^ e i) = (∏ i, (z i)^e i) * ∏ i, (g i)^e i := by
  simp only [mul_pow, Finset.prod_mul_distrib]

theorem fixed_target [Fintype I] (z g : I → F) (e : I → ℕ)
    (h : (∏ i, (z i)^e i) ≠ 0) :
    (∏ i, (z i * g i)^e i) = (∏ i, (z i)^e i) ↔ (∏ i, (g i)^e i) = 1 := by
  rw [weighted_product]
  exact mul_eq_left₀ h

theorem scalar_action [Fintype I] (z : I → F) (u : F) (e : I → ℕ) :
    (∏ i, (z i * u)^e i) = (∏ i, (z i)^e i) * u ^ (∑ i, e i) := by
  rw [weighted_product z (fun _ => u), Finset.prod_pow_eq_pow_sum]

end EffectiveSUnitAndSubspace.FactorPartitions

#print axioms EffectiveSUnitAndSubspace.FactorPartitions.choose_block
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.peel
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.normalize
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.ratio_equivalence
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.block_preserved
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.all_relations
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.weighted_product
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.fixed_target
#print axioms EffectiveSUnitAndSubspace.FactorPartitions.scalar_action
