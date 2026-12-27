import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.NAry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem finite_linear_projection (F : Type*) [Field F] [Infinite F]
    {E : Type*} [Field E] [Algebra F E] [DecidableEq E] (S : Finset E) :
    ∃ f : E →ₗ[F] F, Set.InjOn f ↑S := by
  let T := ((S ×ˢ S).image (fun z => z.1-z.2)).erase 0
  obtain ⟨f,h⟩ : ∃ f : Module.Dual F E, ∀ i : ↥T, f i.val ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero (fun i : ↥T => i.val)
      (fun i => (Finset.mem_erase.mp i.property).1)
  refine ⟨f, ?_⟩
  intro x hx y hy e
  by_contra hn
  have ht : x-y ∈ T := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hn,
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  exact h ⟨_,ht⟩ (by dsimp; rw [map_sub,e,sub_self])

theorem scalar_slice_projection {F E : Type*} [Field F] [Infinite F] [DecidableEq F]
    [Field E] [Algebra F E] [DecidableEq E]
    (u : E) (hu : u ≠ 0) (X : Finset F) (A B C : Finset E)
    (hx : ∀ a ∈ X, a • u ∈ A) (hc : (0 : E) ∉ C) :
    ∃ Y Z : Finset F, Y.card = B.card ∧ Z.card = C.card ∧ (0 : F) ∉ Z ∧
      (Finset.image₂ (· + ·) X Y).card ≤ (Finset.image₂ (· + ·) A B).card ∧
      (Finset.image₂ (· * ·) X Z).card ≤ (Finset.image₂ (· * ·) A C).card := by
  let S := insert 0 (insert u (B ∪ C))
  obtain ⟨f,hf⟩ := finite_linear_projection F S
  have h₀ : 0 ∈ S := Finset.mem_insert_self _ _
  have hu' : u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hB : B ⊆ S := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hC : C ⊆ S := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have hfu : f u ≠ 0 := fun h => hu (hf hu' h₀ (h.trans (map_zero f).symm))
  let g := fun b => f b / f u
  have hg : Set.InjOn g ↑B := by
    intro x hx' y hy' he
    exact hf (hB hx') (hB hy') ((div_left_inj₀ hfu).mp he)
  refine ⟨B.image g, C.image f, Finset.card_image_of_injOn hg,
    Finset.card_image_of_injOn (hf.mono (show (↑C : Set E) ⊆ S from hC)), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨c,hc',he⟩ := Finset.mem_image.mp h
    exact hc ((hf (hC hc') h₀ (he.trans (map_zero f).symm)) ▸ hc')
  · apply le_trans _ (Finset.card_image_le (f := g) (s := Finset.image₂ (· + ·) A B))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨a,ha,y,hy,rfl⟩ := Finset.mem_image₂.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image₂.mpr ⟨_,hx a ha,b,hb,rfl⟩, ?_⟩
    simp only [g, map_add, map_smul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ hfu]
  · apply le_trans _ (Finset.card_image_le (f := fun w => f (w/u))
      (s := Finset.image₂ (· * ·) A C))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨a,ha,y,hy,rfl⟩ := Finset.mem_image₂.mp hz
    obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image₂.mpr ⟨_,hx a ha,c,hc',rfl⟩, ?_⟩
    rw [smul_mul_assoc, smul_div_assoc, mul_div_cancel_left₀ _ hu, map_smul, smul_eq_mul]

end IntegerSumProductAdelicSystems
