import LabuteMildnessAndTameGaloisSystems.LmtConfluence
import LabuteMildnessAndTameGaloisSystems.LmtWordFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

def dualSlice (R : System W w D K) (n : ℕ) : Submodule K (List A → K) where
  carrier := {f | (∀ s, Consistent R f s) ∧ ∀ t, weight w t ≠ n → f t = 0}
  zero_mem' := ⟨by intro s a i b _; simp [values],fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,uf⟩ ⟨hg,ug⟩
    constructor
    · intro s a i b e
      rw [Pi.add_apply,hf s a i b e,hg s a i b e]
      simp only [values,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · intro t ht
      rw [Pi.add_apply,uf t ht,ug t ht,add_zero]
  smul_mem' := by
    rintro z f ⟨hf,uf⟩
    constructor
    · intro s a i b e
      rw [Pi.smul_apply,hf s a i b e]
      simp only [values,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · intro t ht
      rw [Pi.smul_apply,uf t ht,smul_zero]

def restrictDual (R : System W w D K) (n : ℕ) :
    dualSlice R n →ₗ[K] (Slice w W n → K) where
  toFun f s := f.val s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_injective (R : System W w D K) (n : ℕ) :
    Function.Injective (restrictDual R n) := by
  intro f g e
  refine Subtype.ext (reduce_unique R _ _ f.property.1 g.property.1 ?_)
  intro s h
  by_cases t : weight w s = n
  · exact congrFun e ⟨s,h,t⟩
  · rw [f.property.2 s t,g.property.2 s t]

end LabuteMildnessAndTameGaloisSystems

end
