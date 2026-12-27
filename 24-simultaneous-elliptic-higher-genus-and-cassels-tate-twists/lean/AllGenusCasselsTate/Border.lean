import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Border
open Module LinearMap
variable {K E U : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup U] [Module K U]

def full (M : E →ₗ[K] U) (C : LinearMap.BilinForm K E) : Prop :=
  ∀ x, M x = 0 → (∀ y, M y = 0 → C x y = 0) → x = 0

def clean (M : E →ₗ[K] U) (C : LinearMap.BilinForm K E) : Prop :=
  ∀ (x : E) (z : Dual K U), M x = 0 → C x = M.dualMap z → x = 0 ∧ z = 0

theorem obstruction (M : E →ₗ[K] U) (C : LinearMap.BilinForm K E) (x : E) :
    (∀ y, M y = 0 → C x y = 0) ↔ ∃ z, C x = M.dualMap z := by
  rw [← show (C x ∈ range M.dualMap) ↔ ∃ z, C x = M.dualMap z by
    simp only [mem_range,eq_comm]]
  rw [range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  rfl

theorem bordered_iff (M : E →ₗ[K] U) (C : LinearMap.BilinForm K E) :
    clean M C ↔ Function.Surjective M ∧ full M C := by
  constructor
  · intro h
    constructor
    · apply dualMap_injective_iff.mp
      rw [← ker_eq_bot,ker_eq_bot']
      exact fun z hz => (h 0 z (map_zero M) ((map_zero C).trans hz.symm)).2
    · intro x hx hy
      obtain ⟨z,hz⟩ := (obstruction M C x).mp hy
      exact (h x z hx hz).1
  · rintro ⟨h,f⟩ x z hx hz
    have e := f x hx ((obstruction M C x).mpr ⟨z,hz⟩)
    refine ⟨e,(dualMap_injective_iff.mpr h) ?_⟩
    rw [← hz,e,map_zero,map_zero]

theorem nullity [FiniteDimensional K E] [FiniteDimensional K U]
    (M : E →ₗ[K] U) (C : LinearMap.BilinForm K E) (h : clean M C) :
    finrank K U + finrank K (ker M) = finrank K E ∧ full M C := by
  obtain ⟨s,f⟩ := (bordered_iff M C).mp h
  have e := M.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr s,finrank_top] at e
  exact ⟨e,f⟩

/-- Degree zero and one of a null vector over the dual numbers. -/
theorem first_order (M : E →ₗ[K] Dual K E) (C : LinearMap.BilinForm K E)
    (sym : ∀ x y, M x y = M y x)
    (reflexive : ∀ z : Dual K (Dual K E), ∃ y, ∀ l, z l = l y) :
    full M C ↔ ∀ x y, M x = 0 → C x + M y = 0 → x = 0 := by
  constructor
  · intro h x y hx eq
    refine h x hx fun z hz => ?_
    rw [eq_neg_of_add_eq_zero_left eq,LinearMap.neg_apply,sym,hz,LinearMap.zero_apply,neg_zero]
  · intro h x hx hz
    obtain ⟨z,hz'⟩ := (obstruction M C x).mp hz
    obtain ⟨y,hy⟩ := reflexive z
    apply h x (-y) hx
    rw [map_neg,← sub_eq_add_neg,sub_eq_zero,hz']
    exact LinearMap.ext fun t => (hy (M t)).trans (sym t y)

end Border

end AllGenusCasselsTate
