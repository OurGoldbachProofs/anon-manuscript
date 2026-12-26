import AlgebraicLifting.PolytopeEuler.Reverse

/-! Transport all ranks and incidences under translation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s a : Finset E}

/-- At most d incident facets per vertex. -/
structure Simple (s : Finset E) : Prop where
  reduced : Reduced s
  incident : ∀ x ∈ s, (between s {x} (dim s-1)).card ≤ dim s

def shift (v : E) (s : Finset E) := s.image (v + ·)

omit [NormedSpace ℝ E] in
theorem shift_inj (v : E) : Function.Injective (shift v) :=
  image_injective (fun _ _ h => add_left_cancel h)

omit [NormedSpace ℝ E] in
theorem shift_set (v : E) (s : Finset E) : (shift v s : Set E) = v +ᵥ (s : Set E) :=
  coe_image

theorem shift_dim (v : E) (s : Finset E) : dim (shift v s) = dim s := by
  rw [dim,shift_set,vectorSpan_vadd,dim]

theorem shift_winners (v : E) (s : Finset E) (u : Dual ℝ E) :
    winners (shift v s) u = shift v (winners s u) := by
  ext x
  rw [mem_winners,shift,shift,mem_image,mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hu⟩
    refine ⟨x,mem_winners.mpr ⟨hx,fun y hy => ?_⟩,rfl⟩
    simpa only [map_add,add_le_add_iff_left] using hu _ (mem_image_of_mem (v + ·) hy)
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hx,hu⟩ := mem_winners.mp hx
  refine ⟨⟨x,hx,rfl⟩,fun y hy => ?_⟩
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  rw [map_add,map_add,add_le_add_iff_left]
  exact hu y hy'

theorem shift_faces (v : E) (s t : Finset E) :
    t ∈ faces (shift v s) ↔ ∃ a ∈ faces s, shift v a = t := by
  simp only [mem_faces,shift_winners]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,⟨u,rfl⟩,h⟩
  rintro ⟨_,⟨u,rfl⟩,h⟩
  exact ⟨u,h⟩

theorem shift_between (v : E) (s a : Finset E) (k : ℕ) :
    (between (shift v s) (shift v a) k).card = (between s a k).card := by
  have hm : between (shift v s) (shift v a) k = (between s a k).image (shift v) := by
    ext t
    rw [mem_between,shift_faces,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hd,hs⟩
      rw [shift_dim] at hd
      exact ⟨b,mem_between.mpr ⟨hb,hd,
        (image_subset_image_iff (f := (v + ·)) (fun _ _ h => add_left_cancel h)).mp hs⟩,rfl⟩
    rintro ⟨b,hb,rfl⟩
    obtain ⟨hb,hd,hs⟩ := mem_between.mp hb
    exact ⟨⟨b,hb,rfl⟩,(shift_dim _ _).trans hd,image_subset_image hs⟩
  rw [hm,card_image_of_injective _ (shift_inj _)]

theorem shift_f (v : E) (s : Finset E) (k : ℕ) : f (shift v s) k = f s k := by
  have he (a : Finset E) : (between a ∅ k).card = f a k := by simp [between,layer,f]
  have hz : shift v ∅ = ∅ := image_empty _
  simpa only [hz,he] using shift_between v s ∅ k

theorem Simple.shifted (h : Simple s) (v : E) : Simple (shift v s) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (shift_faces _ _ _).mpr ⟨_,h.reduced _ hy,image_singleton _ _⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [shift_dim,← show shift v {y} = {v+y} from image_singleton _ _,shift_between]
  exact h.incident y hy

end AlgebraicLifting.PolytopeEuler

