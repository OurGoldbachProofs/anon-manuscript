module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem quotient_balance [FiniteDimensional K V] (P : Submodule K V)
    (f : V →ₗ[K] W) (h : P ≤ f.ker) :
    Module.finrank K (P.liftQ f h).ker + Module.finrank K P = Module.finrank K f.ker := by
  have he : (P.liftQ f h).range = f.range := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨v,rfl⟩ := P.mkQ_surjective x
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨P.mkQ v,rfl⟩
  have a := (P.liftQ f h).finrank_range_add_finrank_ker
  rw [he] at a
  have b := P.finrank_quotient_add_finrank
  have c := f.finrank_range_add_finrank_ker
  omega

/-- Restrict to the perpendicular space first, including in the degenerate case. -/
def pinInside (B : LinearMap.BilinForm K V) (P : Submodule K V) :
    Submodule K (B.orthogonal P) := P.comap (B.orthogonal P).subtype

theorem pin_size [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (P : Submodule K V) (h : P ≤ B.orthogonal P) :
    Module.finrank K (pinInside B P) = Module.finrank K P := by
  have e : (pinInside B P).map (B.orthogonal P).subtype = P := by
    rw [pinInside, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]
  have he := Submodule.finrank_map_subtype_eq (B.orthogonal P) (pinInside B P)
  rw [e] at he
  exact he.symm

theorem reduction [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (P : Submodule K V) (h : P ≤ B.orthogonal P)
    (f : (B.orthogonal P) →ₗ[K] W) (kill : pinInside B P ≤ f.ker) (s : ℕ) :
    Module.finrank K f.ker ≤ Module.finrank K P + s ↔
    Module.finrank K ((pinInside B P).liftQ f kill).ker ≤ s := by
  rw [← quotient_balance (pinInside B P) f kill,pin_size B P h]
  omega

/-- Appending local rows, with no assertion about arithmetic realization. -/
def cut (S : Submodule K V) (r : V →ₗ[K] K) : Submodule K V := S ⊓ r.ker

theorem single_cost [FiniteDimensional K V] (S : Submodule K V) (r : V →ₗ[K] K) :
    Module.finrank K S ≤ Module.finrank K (cut S r) + 1 := by
  let f := r.domRestrict S
  have eq : f.ker.map S.subtype = cut S r := by
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨v,h⟩,k,rfl⟩
  have a := f.finrank_range_add_finrank_ker
  have b := Submodule.finrank_map_subtype_eq S f.ker
  rw [eq] at b
  have c := f.range.finrank_le
  rw [Module.finrank_self] at c
  omega

def impose (S : Submodule K V) (r : List (V →ₗ[K] K)) := r.foldl cut S

theorem impose_mem (S : Submodule K V) (r : List (V →ₗ[K] K)) (x : V) :
    x ∈ impose S r ↔ x ∈ S ∧ ∀ a ∈ r, a x = 0 := by
  induction r generalizing S with
  | nil => simp [impose]
  | cons a r ih =>
    change x ∈ impose (cut S a) r ↔ _
    rw [ih]
    simp [cut, and_assoc]

theorem lower_cost [FiniteDimensional K V] (S : Submodule K V) (r : List (V →ₗ[K] K)) :
    Module.finrank K S ≤ Module.finrank K (impose S r) + r.length := by
  induction r generalizing S with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    change _ ≤ Module.finrank K (impose (cut S a) r) + _
    rw [List.length_cons]
    have := single_cost S a
    specialize ih (cut S a)
    omega

end Qdt
