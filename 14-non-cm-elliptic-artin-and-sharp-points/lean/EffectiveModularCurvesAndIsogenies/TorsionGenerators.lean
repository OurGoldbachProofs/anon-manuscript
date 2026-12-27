module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
abbrev KernelSpace (r n : ℕ) := Submodule ℤ (Fin r → ZMod n)
abbrev Generators (r n : ℕ) := Fin r → Fin r → ZMod n

theorem pad_generators {A : Type*} [AddCommGroup A] {k r : ℕ} (hk : k ≤ r)
    (x : Fin k → A) : ∃ y : Fin r → A,
    Submodule.span ℤ (Set.range y) = Submodule.span ℤ (Set.range x) := by
  let y (i : Fin r) := if h : i.val < k then x ⟨i.val,h⟩ else 0
  refine ⟨y, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)⟩
  · rintro _ ⟨i,rfl⟩
    unfold y
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    · exact Submodule.zero_mem _
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.castLE hk, by simp [y]⟩

theorem torsion_generators (r n : ℕ) :
    Function.Surjective (fun x : Generators r n => Submodule.span ℤ (Set.range x)) := by
  intro H
  let red : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ZMod n) :=
    LinearMap.pi (fun i => (Int.castAddHom (ZMod n)).toIntLinearMap.comp (LinearMap.proj i))
  have hs : Function.Surjective red := by
    intro x
    choose a ha using fun i => ZMod.intCast_surjective (x i)
    exact ⟨a, funext ha⟩
  let L := H.comap red
  obtain ⟨k,b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) L
  have hk : k ≤ r := by
    have t := L.finrank_le
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at t
    exact t
  obtain ⟨v,hv⟩ := pad_generators hk (red ∘ L.subtype ∘ b)
  refine ⟨v, hv.trans ?_⟩
  rw [Set.range_comp, Set.range_comp, Submodule.span_image, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]
  exact Submodule.map_comap_eq_of_surjective hs H

theorem subgroup_number (r n : ℕ) [NeZero n] :
    Nat.card (KernelSpace r n) ≤ n^(r*r) := by
  have h := Nat.card_le_card_of_surjective _ (torsion_generators r n)
  simpa only [Generators, Nat.card_eq_fintype_card (α := Fin r → Fin r → ZMod n),
    Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul] using h

abbrev KernelPool (r b : ℕ) := Σ i : Fin b, KernelSpace r (i.val + 1)

def classBound (g b : ℕ) : ℕ := ∑ i ∈ Finset.range b, (i+1)^((2*g)*(2*g))

theorem kernel_pool_bound (g b : ℕ) :
    Nat.card (KernelPool (2*g) b) ≤ classBound g b := by
  classical
  have : ∀ i : Fin b, Finite (KernelSpace (2*g) (i.val+1)) :=
    fun i => Finite.of_surjective _ (torsion_generators (2*g) (i.val+1))
  unfold classBound
  rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => subgroup_number (2*g) (i.val+1))

#print axioms pad_generators
#print axioms torsion_generators
#print axioms subgroup_number
#print axioms kernel_pool_bound
end EffectiveModularCurvesAndIsogenies
