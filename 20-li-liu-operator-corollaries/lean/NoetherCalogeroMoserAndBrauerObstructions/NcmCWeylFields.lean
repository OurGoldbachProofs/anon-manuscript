import NoetherCalogeroMoserAndBrauerObstructions.NcmCSignedFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Equiv.Perm

def typeB := invariants k n ⊤

def typeD := invariants k n (fun _ ε => ∏ i, ε i = 1)

def evenPermutations := invariants k n (fun π _ => sign π = 1)

def typeBPlus := invariants k n (fun π ε => (∏ i, ε i) * sign π = 1)

def typeDPlus := invariants k n (fun π ε => (∏ i, ε i) = 1 ∧ sign π = 1)

theorem typeB_eq (h₂ : (2 : k) ≠ 0) : typeB k n = base k n := by
  have h : ∀ π ε, (⊤ : Equiv.Perm (Fin n) → (Fin n → ℤˣ) → Prop) π ε ↔
      ∀ x ∈ (∅ : Set (ratField k n)), action k n π ε x = x := by simp
  simpa [typeB] using signedDescent k n h₂ ⊤ ∅ h

theorem typeD_eq (h₂ : (2 : k) ≠ 0) :
    typeD k n = base k n ⊔ adjoin k {productRoot k n} := by
  apply signedDescent k n h₂
  intro π ε
  simp only [Set.mem_singleton_iff, forall_eq, action_productRoot]
  exact characterFixed k n h₂ _ _ (productRoot_ne k n)

theorem evenPermutations_eq (h₂ : (2 : k) ≠ 0) :
    evenPermutations k n = base k n ⊔ adjoin k {delta k n} := by
  apply signedDescent k n h₂
  intro π ε
  simp only [Set.mem_singleton_iff, forall_eq, action_delta]
  exact characterFixed k n h₂ _ _ (delta_ne k n)

theorem typeBPlus_eq (h₂ : (2 : k) ≠ 0) :
    typeBPlus k n = base k n ⊔ adjoin k {productRoot k n * delta k n} := by
  apply signedDescent k n h₂
  intro π ε
  simp only [Set.mem_singleton_iff, forall_eq, action_mixed]
  exact characterFixed k n h₂ _ _ (mul_ne_zero (productRoot_ne k n) (delta_ne k n))

theorem typeDPlus_eq (h₂ : (2 : k) ≠ 0) :
    typeDPlus k n = base k n ⊔ adjoin k {productRoot k n, delta k n} := by
  apply signedDescent k n h₂
  intro π ε
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, action_productRoot,
    action_delta]
  exact and_congr (characterFixed k n h₂ _ _ (productRoot_ne k n))
    (characterFixed k n h₂ _ _ (delta_ne k n))

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
