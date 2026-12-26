import TwistCompatibility.Elliptic.DyadicPadic.Normalize

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct)
open TwistCompatibility.Elliptic.Dyadic (classify unit_rep layer representative)
open Module Submodule

variable {h k : ℚ_[2]}

theorem ordered_table (s : Distinct h k) (he : k.valuation < h.valuation) :
    ∃ (j : Fin 56) (r : Fin 4), ∀ a b c : Cl2,
      Hit h k a b c ↔ a+b+c = 0 ∧ pack a b ∈ layer j (2*r.val+1) := by
  obtain ⟨z,v,t,u,d,hz,ht,hu,hh,hk⟩ := normalize s he
  have hd := (unit_rep hk.1).1
  simp only [Boundary.units,List.mem_cons,List.not_mem_nil,or_false] at hd
  let r : Fin 4 := ⟨representative d / 2,by omega⟩
  have hr : representative d = 2*r.val+1 := by dsimp only [r]; omega
  refine ⟨classify v t ht u,r,fun a b c => ?_⟩
  rw [scale_iff hz,← range_iff (distinct hh hk (by omega)),
    table_iff ht hh hk hu,hr]

/-- Place the closest pair first. The omitted coordinate is always
the sum of the retained pair. -/
def order (h k : ℚ_[2]) : Plane ≃ Plane :=
  if k.valuation < h.valuation then Equiv.refl _
  else if h.valuation < k.valuation then
    { toFun := fun x => (x.1,x.1+x.2)
      invFun := fun x => (x.1,x.1+x.2)
      left_inv := by rintro ⟨a,b⟩; simp [← add_assoc,twice]
      right_inv := by rintro ⟨a,b⟩; simp [← add_assoc,twice] }
  else
    { toFun := fun x => (x.2,x.1+x.2)
      invFun := fun x => (x.1+x.2,x.1)
      left_inv := by rintro ⟨a,b⟩; change (b+(a+b),b) = (a,b); rw [← add_assoc,cancel_pair]
      right_inv := by rintro ⟨a,b⟩; simp [cancel_pair] }

theorem classification (s : Distinct h k) :
    ∃ (j : Fin 56) (r : Fin 4), ∀ a b c : Cl2,
      (a,b,c) ∈ Set.range (kummerMap2 h k) ↔
        a+b+c = 0 ∧ packed (order h k (a,b)) ∈ layer j (2*r.val+1) := by
  by_cases he : k.valuation < h.valuation
  · obtain ⟨j,r,hj⟩ := ordered_table s he
    refine ⟨j,r,fun a b c => ?_⟩
    rw [range_iff s,order,ite_eq_left he]
    exact hj _ _ _
  by_cases hd : h.valuation < k.valuation
  · obtain ⟨j,r,hj⟩ := ordered_table (h := k) (k := h) ⟨s.right,s.left,s.apart.symm⟩ hd
    refine ⟨j,r,fun a b c => ?_⟩
    rw [range_iff s,swap_iff,hj,add_right_comm a c b,order,ite_eq_right he,ite_eq_left hd]
    apply and_congr_right
    intro ht
    rw [third ht]
    rfl
  have hu := equal_depth s (by omega)
  obtain ⟨j,r,hj⟩ := ordered_table (shifted_distinct s) hu
  refine ⟨j,r,fun a b c => ?_⟩
  rw [range_iff s,shift_iff,swap_iff,hj,add_comm (b+c) a,← add_assoc a b c,
    order,ite_eq_right he,ite_eq_right hd]
  apply and_congr_right
  intro ht
  rw [third ht]
  rfl

theorem ordered_codes (s : Distinct h k) :
    ∃ (j : Fin 56) (r : Fin 4),
      (packed ∘ order h k) '' (image s : Set Plane) = entries j (2*r.val+1) := by
  obtain ⟨j,r,hj⟩ := classification s
  obtain ⟨s₀,h₀,_⟩ := all_layers j r
  refine ⟨j,r,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨a,b⟩,hm,rfl⟩
    exact ((hj a b (a+b)).mp ((range_iff s).mpr hm)).2
  intro z hz
  rw [← h₀] at hz
  obtain ⟨x,_,hx⟩ := hz
  obtain ⟨⟨a,b⟩,rfl⟩ := (order h k).surjective x
  refine ⟨(a,b),?_,hx⟩
  apply (range_iff s).mp
  apply (hj a b (a+b)).mpr
  refine ⟨twice _,?_⟩
  change packed (order h k (a,b)) ∈ entries j (2*r.val+1)
  rw [← h₀]
  exact ⟨_,by assumption,rfl⟩

theorem dimension (s : Distinct h k) : finrank (ZMod 2) (image s) = 3 := by
  obtain ⟨j,r,he⟩ := ordered_codes s
  have hu : 2*r.val+1 ∈ Boundary.units := (by decide : ∀ b : Fin 4, 2*b.val+1 ∈ Boundary.units) _
  have hc := eight j hu
  rw [← he,Set.ncard_image_of_injective _ (packed_injective.comp (order h k).injective),
    ← Set.ncard_image_of_injective _ packed_injective] at hc
  change (codes s).ncard = 8 at hc
  rw [codes_size] at hc
  exact Nat.pow_right_injective (by decide : 1 < 2) hc

theorem lagrangian (s : Distinct h k) : form.orthogonal (image s) = image s := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (isotropic s)
  rw [LinearMap.BilinForm.finrank_orthogonal nondegenerate,dimension s,dim_plane]

def complete (x : Plane) : Cl2 × Cl2 × Cl2 := (x.1,x.2,x.1+x.2)

theorem image_range (s : Distinct h k) :
    Set.range (kummerMap2 h k) = complete '' (image s : Set Plane) := by
  ext ⟨a,b,c⟩
  rw [range_iff s,hit_image s]
  constructor
  · rintro ⟨ht,hm⟩
    exact ⟨(a,b),hm,by simp [complete,third ht]⟩
  rintro ⟨⟨x,y⟩,hm,he⟩
  simp only [complete,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  exact ⟨twice _,hm⟩

theorem image_size (s : Distinct h k) : (Set.range (kummerMap2 h k)).ncard = 8 := by
  have hi : Function.Injective complete := by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    simp only [complete,Prod.mk.injEq] at he
    exact Prod.ext he.1 he.2.1
  rw [image_range s,Set.ncard_image_of_injective _ hi,
    ← Set.ncard_image_of_injective _ packed_injective]
  change (codes s).ncard = 8
  rw [codes_size,dimension s]
  rfl

end TwistCompatibility.Elliptic.DyadicPadic
