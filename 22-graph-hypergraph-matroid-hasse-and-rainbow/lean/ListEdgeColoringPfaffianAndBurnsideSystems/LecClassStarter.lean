import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassSide

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ} (c : SymmetricBoard p) (b : Bool) (t : F p)

def localInput (j : V p) (z : F p) : V p := if z = 0 then j else side b z

theorem localInput_injective (j : V p) (hj : ∀ z, side b z ≠ j) :
    Function.Injective (localInput b j) := by
  intro x y h
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact hx.trans hy.symm
    simp [localInput, hx, hy] at h
    exact (hj y h.symm).elim
  by_cases hy : y = 0
  · simp [localInput, hx, hy] at h
    exact (hj x h).elim
  apply side_inj b
  simpa [localInput, hx, hy] using h

theorem starter_reflect (j : V p) (u : F p → F p) (hu : u 0 = 0)
    (h : ∀ z, row c.val (side b 0) (localInput b j z) = .inl (t + u z))
    (z : F p) : u (-z) = u z - z := by
  by_cases hz : z = 0
  · simp [hz, hu]
  have h₁ := h z
  have h₂ := h (-z)
  simp [localInput, hz] at h₁ h₂
  have he := side_neg c b z
  rw [h₁, h₂, shift_l] at he
  apply add_left_cancel (a := t)
  rw [Sum.inl.inj he]
  abel

theorem starter_extend (f : Starter p)
    (h : ∀ z, row c.val (side b 0) (side b z) = inside t f 0 z) (x y : F p) :
    row c.val (side b x) (side b y) = inside t f x y := by
  have he := side_stable c b x 0 (y - x)
  rw [h, ← inside_shift, add_zero, add_sub_cancel] at he
  exact he

variable [Fact p.Prime]

theorem exists_starter (hp : Odd p) (j : V p) (hj : ∀ z, side b z ≠ j)
    (ht : row c.val (side b 0) j = .inl t) :
    ∃ f : Starter p, ∀ x y, row c.val (side b x) (side b y) = inside t f x y := by
  have h (z : F p) : ∃ y, row c.val (side b 0) (localInput b j z) = .inl (t + y) := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [localInput, hz, ht]⟩
    obtain ⟨y, hy⟩ := inside_moving c hp b hz
    exact ⟨y - t, by simp [localInput, hz, hy]⟩
  choose u hu using h
  have h0 : u 0 = 0 := by
    have h' := hu 0
    simpa [localInput, ht] using h'
  have inj : Function.Injective u := by
    intro x y he
    apply localInput_injective b j hj
    apply (row c.val (side b 0)).injective
    rw [hu, hu, he]
  let f : Starter p :=
    ⟨Equiv.ofBijective u ⟨inj, Finite.surjective_of_injective inj⟩,
      h0, starter_reflect c b t j u h0 hu⟩
  refine ⟨f, starter_extend c b t f ?_⟩
  intro z
  by_cases hz : z = 0
  · simp [inside, hz]
  simpa [inside, hz, f, localInput] using! hu z

end Lec.Layers
