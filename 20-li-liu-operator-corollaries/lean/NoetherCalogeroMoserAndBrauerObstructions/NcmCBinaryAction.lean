import NoetherCalogeroMoserAndBrauerObstructions.NcmCWeylFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Equiv.Perm

variable [CharP k 2]

theorem action_binary (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    action k n π ε = permAction k n π := by
  have h (i : Fin n) : coeffSign (ratField k n) (ε i) = 1 := by
    rcases Int.units_eq_one_or (ε i) with he | he
    · rw [he, map_one]
    · rw [he, coeffSign_negative, CharTwo.neg_eq]
  have he := rootExt k n (action k n π ε).toAlgHom (permAction k n π).toAlgHom
    fun i => by rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, action_apply,
      permAction_rootVar, h i, one_mul]
  exact AlgEquiv.ext fun t => AlgHom.congr_fun he t

theorem binaryImage (P : Equiv.Perm (Fin n) → (Fin n → ℤˣ) → Prop)
    (H : Subgroup (Equiv.Perm (Fin n))) (hP : ∀ π, π ∈ H ↔ ∃ ε, P π ε) :
    invariants k n P = permFixed k n H := by
  have he : {σ | ∃ π ε, P π ε ∧ σ = action k n π ε} =
      (H.map (permAction k n) : Set _) := by
    ext σ
    constructor
    · rintro ⟨π,ε,h,rfl⟩
      exact ⟨π,(hP π).mpr ⟨ε,h⟩,(action_binary k n π ε).symm⟩
    · rintro ⟨π,hπ,rfl⟩
      obtain ⟨ε,h⟩ := (hP π).mp hπ
      exact ⟨π,ε,h,(action_binary k n π ε).symm⟩
  rw [invariants,he,Subgroup.closure_eq,permFixed]

theorem binaryB : typeB k n = symField k n := by
  apply binaryImage
  intro π
  simp

theorem binaryD : typeD k n = symField k n := by
  apply binaryImage
  intro π
  exact ⟨fun _ => ⟨fun _ => 1, by simp⟩, fun _ => Subgroup.mem_top π⟩

theorem binaryEven : evenPermutations k n = altField k n := by
  apply binaryImage
  intro π
  simp [Equiv.Perm.mem_alternatingGroup]

theorem binaryDPlus : typeDPlus k n = altField k n := by
  apply binaryImage
  intro π
  rw [Equiv.Perm.mem_alternatingGroup]
  exact ⟨fun h => ⟨fun _ => 1,by simp,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem binaryBPlus (hn : 1 ≤ n) : typeBPlus k n = symField k n := by
  apply binaryImage
  intro π
  refine ⟨fun _ => ?_, fun _ => Subgroup.mem_top π⟩
  let i : Fin n := ⟨0,hn⟩
  exact ⟨fun j => if j = i then sign π else 1, by simp [Int.units_mul_self]⟩

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
