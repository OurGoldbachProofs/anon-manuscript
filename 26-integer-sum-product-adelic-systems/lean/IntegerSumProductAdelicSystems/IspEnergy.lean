import IntegerSumProductAdelicSystems.IspSectors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def collisions {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2

theorem collision_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (collisions S f).card = mass S f (S.image f) (· ^ 2) := by
  let C := fun b => S.filter fun x => f x = b
  have h : collisions S f = (S.image f).biUnion (fun b => C b ×ˢ C b) := by
    ext z
    simp only [collisions, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, C,
      Finset.mem_image]
    grind
  have hd : (↑(S.image f) : Set β).PairwiseDisjoint (fun b => C b ×ˢ C b) := by
    intro a _ b _ hn
    apply Finset.disjoint_left.mpr
    intro z hz hw
    exact hn (((Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2)
  rw [h, Finset.card_biUnion hd]
  simp only [mass, C, Finset.card_product, sq]

theorem product_to_ratio {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a) :
    mass (A ×ˢ A) mult ((A ×ˢ A).image mult) (· ^ 2) ≤
      ∑ r ∈ (A ×ˢ A).image slope, (ray A r).card ^ 2 := by
  change _ ≤ mass (A ×ˢ A) slope ((A ×ˢ A).image slope) (· ^ 2)
  rw [← collision_count, ← collision_count]
  let f := fun z : (ℚ × ℚ) × (ℚ × ℚ) => ((z.1.1,z.2.1),(z.2.2,z.1.2))
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨h,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp h₁
    obtain ⟨c,d⟩ := Finset.mem_product.mp h₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨a,c⟩, Finset.mem_product.mpr ⟨d,b⟩⟩, ?_⟩
    simp only [f, slope, div_eq_div_iff (ha _ a).ne' (ha _ d).ne']
    exact hz'.symm.trans (mul_comm _ _)
  · intro z _ w _ h
    exact congrArg (fun q : (ℚ × ℚ) × (ℚ × ℚ) => ((q.1.1,q.2.2),(q.1.2,q.2.1))) h

theorem solymosi_core {A : Finset ℚ} (ha : ∀ a ∈ A, 0 < a) :
    A.card ^ 4 ≤ (pairs A A (· * ·)).card *
      ((Nat.log 2 A.card + 1) * (5 * (pairs A A (· + ·)).card ^ 2)) := by
  have hc := mass_cauchy (A ×ˢ A) mult
  rw [Finset.card_product, ← sq, ← pow_mul] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ((product_to_ratio ha).trans ?_))
  apply dyadic_ratio_energy ha
  intro r _
  apply lt_of_le_of_lt _ (Nat.lt_pow_succ_log_self (by decide) _)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx y hy h
    change x.1 = y.1 at h
    exact Prod.ext h (by rw [(ray_data ha hx).2, (ray_data ha hy).2, h])

end IntegerSumProductAdelicSystems
