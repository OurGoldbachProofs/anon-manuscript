import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Conjugacy
open scoped commutatorElement

variable {G : Type} [Group G] (A : Subgroup G) [hn : A.Normal]
  (ab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (g : G)

def delta (g a : G) := a * g * a⁻¹ * g⁻¹

lemma inside {a : G} (ha : a ∈ A) : delta g a ∈ A := by
  rw [delta, mul_assoc, mul_assoc, ← mul_assoc g]
  exact A.mul_mem ha (hn.conj_mem _ (A.inv_mem ha) _)

include ab in
lemma combine {a b : G} (ha : a ∈ A) (hb : b ∈ A) :
    delta g (a * b) = delta g a * delta g b := by
  calc
    _ = a * delta g b * a⁻¹ * delta g a := by unfold delta; group
    _ = _ := by
      rw [ab _ ha _ (inside A g hb), mul_assoc (delta _ _) a, mul_inv_cancel, mul_one,
        ab _ (inside A g hb) _ (inside A g ha)]

def differences (ab' : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (z : G) : Subgroup G where
  carrier := {x | ∃ a ∈ A, delta z a = x}
  one_mem' := ⟨1,A.one_mem,by simp [delta]⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,A.mul_mem ha hb,combine A ab' z ha hb⟩
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨_,A.inv_mem ha,?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← combine A ab' z (A.inv_mem ha) ha,inv_mul_cancel]
    simp [delta]

variable (gen : ∀ x : G, ∃ a ∈ A, ∃ n : ℕ, x = a * g ^ n)
include gen ab

theorem normal : (differences A ab g).Normal := by
  constructor
  rintro _ ⟨a,ha,rfl⟩ x
  obtain ⟨b,hb,n,rfl⟩ := gen x
  refine ⟨_,hn.conj_mem _ ha (g^n),?_⟩
  have u : delta g (g^n*a*(g^n)⁻¹) = g^n * delta g a * (g^n)⁻¹ := by
    unfold delta
    group
  rw [u]
  symm
  calc
    _ = b * (g^n * delta g a * (g^n)⁻¹) * b⁻¹ := by group
    _ = _ := by rw [ab _ hb _ (hn.conj_mem _ (inside A g ha) (g^n))]; group

theorem derived_le : commutator G ≤ differences A ab g := by
  let R := differences A ab g
  let _ : R.Normal := normal A ab g gen
  let f := QuotientGroup.mk' R
  have h (a : G) (ha : a ∈ A) : Commute (f a) (f g) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,ha,rfl⟩
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  apply commutatorElement_eq_one_iff_commute.mpr
  obtain ⟨a,ha,i,rfl⟩ := gen x
  obtain ⟨b,hb,j,rfl⟩ := gen y
  rw [map_mul,map_mul,map_pow,map_pow]
  have e : Commute (f a) (f b) := by
    change f a * f b = f b * f a
    rw [← map_mul,← map_mul,ab a ha b hb]
  exact (e.mul_right ((h a ha).pow_right j)).mul_left
    (((h b hb).symm.pow_left i).mul_right (((Commute.refl (f g)).pow_left i).pow_right j))

theorem conjugate_of_difference (y : G) (hy : y * g⁻¹ ∈ commutator G) :
    ∃ a ∈ A, y = a * g * a⁻¹ := by
  obtain ⟨a,ha,e⟩ := derived_le A ab g gen hy
  exact ⟨a,ha,mul_right_cancel e.symm⟩

end SelmerDescent.Conjugacy
