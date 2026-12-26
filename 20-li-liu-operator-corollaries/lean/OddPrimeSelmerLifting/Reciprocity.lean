import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Module LinearMap

/-- Old local dimensions i,j, ranks of old localization x,y, old global
dimensions a,b and new global dimensions c,d. The gains u,v lie in
transverse directions. -/
def Change (i j x y a b c d : ℕ) : Prop :=
  x ≤ i ∧ y ≤ j ∧ x ≤ a ∧ y ≤ b ∧
  ∃ u v : ℕ, c + x = a + u ∧ d + y = b + v ∧
    u + y ≤ j ∧ v + x ≤ i ∧ u + y + i = v + x + j

section
variable {K V X Y : Type} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def loc (f : V →ₗ[K] X) (g : V →ₗ[K] Y) := (f.comp g.ker.subtype).range

theorem strict_dimension (f : V →ₗ[K] X) (g : V →ₗ[K] Y) :
    finrank K (loc f g) + finrank K ↥(f.ker ⊓ g.ker) = finrank K g.ker := by
  have e := (f.comp g.ker.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp] at e
  have h := (Submodule.equivMapOfInjective g.ker.subtype g.ker.subtype_injective
    (f.ker.comap g.ker.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype, inf_comm] at h
  rwa [h] at e

theorem projected (f : V →ₗ[K] X) (g : V →ₗ[K] Y) :
    finrank K (loc f g) ≤ finrank K f.range :=
  Submodule.finrank_mono (range_comp_le_range _ _)

theorem projected_sum (f : V →ₗ[K] X) (g : V →ₗ[K] Y) :
    finrank K (loc f g) + finrank K g.range = finrank K (f.prod g).range := by
  have h := (f.prod g).finrank_range_add_finrank_ker
  rw [ker_prod] at h
  have := g.finrank_range_add_finrank_ker
  have := strict_dimension f g
  omega

end

section
variable {K V W X Y : Type} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem annihilate {U : Submodule K (Dual K X)} {T : Submodule K X}
    (h : ∀ f ∈ U, ∀ x ∈ T, f x = 0) :
    finrank K U + finrank K T ≤ finrank K X := by
  have le : U ≤ T.dualAnnihilator := fun f hf =>
    (Submodule.mem_dualAnnihilator f).mpr (h f hf)
  rw [add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono le) _).trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq T).le

/-- In coordinates adapted to the two complementary Kummer conditions,
the relaxed localization images are orthogonal and of complementary
dimensions. These are the reciprocity and exactness inputs respectively. -/
theorem change_of_reciprocity
    (f : V →ₗ[K] Dual K X) (g : V →ₗ[K] Dual K Y)
    (r : W →ₗ[K] Y) (s : W →ₗ[K] X)
    (orth : ∀ v w, f v (s w) = g v (r w))
    (pt : finrank K (f.prod g).range + finrank K (r.prod s).range =
      finrank K X + finrank K Y) :
    Change (finrank K X) (finrank K Y) (finrank K (loc f g)) (finrank K (loc r s))
      (finrank K g.ker) (finrank K s.ker) (finrank K f.ker) (finrank K r.ker) := by
  have hfs : finrank K f.range + finrank K (loc s r) ≤ finrank K X := by
    apply annihilate
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    change f v (s w.val) = 0
    rw [orth, LinearMap.mem_ker.mp w.property, map_zero]
  have hgr : finrank K g.range + finrank K (loc r s) ≤ finrank K Y := by
    apply annihilate
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    change g v (r w.val) = 0
    rw [← orth, LinearMap.mem_ker.mp w.property, map_zero]
  have hsf : finrank K (loc f g) + finrank K s.range ≤ finrank K X := by
    apply annihilate
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    change f v.val (s w) = 0
    rw [orth, LinearMap.mem_ker.mp v.property]
    rfl
  have hrg : finrank K (loc g f) + finrank K r.range ≤ finrank K Y := by
    apply annihilate
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    change g v.val (r w) = 0
    rw [← orth, LinearMap.mem_ker.mp v.property]
    rfl
  have hf := strict_dimension f g
  have hg := strict_dimension g f
  have hr := strict_dimension r s
  have hs := strict_dimension s r
  rw [inf_comm] at hg hs
  have pf := projected f g
  have pr := projected r s
  have h₁ := projected_sum f g
  have h₂ := projected_sum r s
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := g.finrank_range_add_finrank_ker
  have h₅ := r.finrank_range_add_finrank_ker
  have h₆ := s.finrank_range_add_finrank_ker
  refine ⟨by omega, by omega, by omega, by omega,
    finrank K (loc g f), finrank K (loc s r), ?_⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end

end OddPrimeSelmerLifting
