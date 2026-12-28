import NoetherCalogeroMoserAndBrauerObstructions.NcmCSignedStabilizer
import NoetherCalogeroMoserAndBrauerObstructions.NcmCGaloisReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

/-- Invariants of the signed substitutions satisfying P. -/
def invariants (P : Equiv.Perm (Fin n) → (Fin n → ℤˣ) → Prop) :
    IntermediateField k (ratField k n) :=
  fixedField (Subgroup.closure {σ | ∃ π ε, P π ε ∧ σ = action k n π ε})

theorem signedDescent (h₂ : (2 : k) ≠ 0)
    (P : Equiv.Perm (Fin n) → (Fin n → ℤˣ) → Prop) (S : Set (ratField k n))
    (hP : ∀ π ε, P π ε ↔ ∀ s ∈ S, action k n π ε s = s) :
    invariants k n P = base k n ⊔ adjoin k S := by
  let K := base k n ⊔ adjoin k S
  have he : {σ | ∃ π ε, P π ε ∧ σ = action k n π ε} =
      (K.fixingSubgroup : Set _) := by
    ext σ
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, show K = base k n ⊔ adjoin k S from rfl, fixingSubgroup_sup,
      Subgroup.mem_inf, recognizeAction, fixingGenerated]
    constructor
    · rintro ⟨π,ε,h,rfl⟩
      exact ⟨⟨π,ε,rfl⟩, (hP π ε).mp h⟩
    · rintro ⟨⟨π,ε,rfl⟩,h⟩
      exact ⟨π,ε,(hP π ε).mpr h,rfl⟩
  rw [invariants,he,Subgroup.closure_eq]
  exact galoisReturn k n h₂ K le_sup_left

theorem characterFixed (h₂ : (2 : k) ≠ 0) (u : ℤˣ) (x : ratField k n) (hx : x ≠ 0) :
    u = 1 ↔ coeffSign (ratField k n) u * x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  rw [coeffSign_negative, neg_one_mul]
  have h : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap k (ratField k n)) (algebraMap k _).injective).mpr h₂
  refine ⟨fun hc => (by decide : (-1 : ℤˣ) ≠ 1) hc |>.elim, ?_⟩
  intro he
  exact (mul_ne_zero h hx (by rw [two_mul, ← neg_eq_iff_add_eq_zero, he])).elim

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
