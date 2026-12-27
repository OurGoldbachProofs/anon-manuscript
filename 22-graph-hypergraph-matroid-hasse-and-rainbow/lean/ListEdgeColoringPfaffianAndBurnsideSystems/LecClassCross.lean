import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassStarter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ} (c : SymmetricBoard p) (d t : F p)

theorem other_cross_fixed (ht : row c.val (.inl 0) (.inr d) = .inl t)
    (f : Starter p) (hf : ∀ y, row c.val (.inl 0) (.inl y) = inside t f 0 y)
    {z : F p} (hz : z ≠ 0) :
    ∃ y, row c.val (.inl 0) (.inr (z + d)) = .inr y := by
  cases he : row c.val (.inl 0) (.inr (z + d)) with
  | inr y => exact ⟨y, rfl⟩
  | inl u =>
    obtain ⟨v, hv⟩ := f.val.surjective (u - t)
    by_cases h : v = 0
    · have hut : u = t := sub_eq_zero.mp (hv.symm.trans ((starter_zero f v).mpr h))
      rw [hut, ← ht] at he
      have hz' := Sum.inr.inj ((row c.val (.inl 0)).injective he)
      exact (hz (add_right_cancel (hz'.trans (zero_add d).symm))).elim
    have h' := hf v
    simp [inside, h, hv] at h'
    exact (Sum.inr_ne_inl ((row c.val (.inl 0)).injective (he.trans h'.symm))).elim

def crossInput (d z : F p) : V p :=
  if z = 0 then .inl 0 else .inr (z + d)

theorem crossInput_injective : Function.Injective (crossInput d) := by
  intro x y h
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact hx.trans hy.symm
    simp [crossInput, hx, hy] at h
  by_cases hy : y = 0
  · simp [crossInput, hx, hy] at h
  simpa [crossInput, hx, hy] using h

theorem cross_extend (σ : FixedZero p)
    (h : ∀ y, row c.val (.inl 0) (.inr y) = cross σ d t 0 y) (x y : F p) :
    row c.val (.inl x) (.inr y) = cross σ d t x y := by
  have he := cross_stable c x 0 (y - x)
  rw [h, ← cross_shift, add_zero, add_sub_cancel] at he
  exact he

theorem exists_fixed [NeZero p] (ht : row c.val (.inl 0) (.inr d) = .inl t)
    (f : Starter p) (hf : ∀ y, row c.val (.inl 0) (.inl y) = inside t f 0 y) :
    ∃ σ : FixedZero p, ∀ x y, row c.val (.inl x) (.inr y) = cross σ d t x y := by
  have h (z : F p) : ∃ y, row c.val (.inl 0) (crossInput d z) = .inr y := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [crossInput, hz]⟩
    rw [crossInput, ite_eq_right hz]
    exact other_cross_fixed c d t ht f hf hz
  choose u hu using h
  have h0 : u 0 = 0 := by
    have h' := hu 0
    simpa [crossInput, eq_comm] using h'
  have inj : Function.Injective u := by
    intro x y he
    apply crossInput_injective d
    apply (row c.val (.inl 0)).injective
    rw [hu, hu, he]
  let σ : FixedZero p :=
    ⟨Equiv.ofBijective u ⟨inj, Finite.surjective_of_injective inj⟩, h0⟩
  refine ⟨σ, cross_extend c d t σ ?_⟩
  intro y
  by_cases hy : y - d = 0
  · rw [sub_eq_zero.mp hy]
    simp [cross, ht]
  simpa [cross, crossInput, hy, σ] using! hu (y - d)

end Lec.Layers
