import NoetherCalogeroMoserAndBrauerObstructions.NcmCCharacters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

theorem rootExt (f g : ratField k n →ₐ[k] ratField k n)
    (h : ∀ i, f (rootVar k n i) = g (rootVar k n i)) : f = g := by
  apply AlgHom.ext
  intro x
  have hx : x ∈ adjoin k (Set.range (rootVar k n)) := by
    rw [show adjoin k (Set.range (rootVar k n)) = ⊤ from Cyclic.coordinateGenerate k n]
    exact mem_top
  induction hx using adjoin_induction with
  | mem t ht => obtain ⟨i,rfl⟩ := ht; exact h i
  | algebraMap t => rw [f.commutes, g.commutes]
  | add t u _ _ ht hu => rw [map_add, map_add, ht, hu]
  | inv t _ ht => rw [map_inv₀, map_inv₀, ht]
  | mul t u _ _ ht hu => rw [map_mul, map_mul, ht, hu]

theorem action_substitute (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ)
    (x : ratField k n) :
    action k n π ε (substitute k n x) = substitute k n (permAction k n π x) := by
  have h : (action k n π ε).toAlgHom.comp (substitute k n) =
      (substitute k n).comp (permAction k n π).toAlgHom := by
    apply rootExt
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, substitute_root, action_y,
      permAction_rootVar]
  exact AlgHom.congr_fun h x

theorem action_fixes_base (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    action k n π ε ∈ (base k n).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,hx,rfl⟩
  change action k n π ε (substitute k n x) = substitute k n x
  rw [action_substitute, (mem_symField k n _).mp hx π]

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
