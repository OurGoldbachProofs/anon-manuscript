import CondensedAnalytic.LiquidTheory.SmashTensor

/-! Free sections can be compared after a finite closed cover. We use
this to merge coincident atoms without assuming that all light
condensed objects are separated by their points. -/
noncomputable section
open CategoryTheory Limits LiquidNullSequence
namespace CondensedAnalytic.LiquidTheory

theorem union_cover {X : LightProfinite.{0}} {M : LightCondAb} (u : Fr X ⟶ M)
    (A : Set X) (ha : IsClosed A)
    (hA : ∀ {Z : LightProfinite.{0}} (i : Z ⟶ X), (∀ z : Z, i z ∈ A) → FrMap i ≫ u = 0)
    {I : Type} (s : Finset I) (B : I → Set X) (hb : ∀ i, IsClosed (B i))
    (hB : ∀ j ∈ s, ∀ {Z : LightProfinite.{0}} (i : Z ⟶ X),
       (∀ z : Z, i z ∈ B j) → FrMap i ≫ u = 0)
    {T : LightProfinite.{0}} (g : T ⟶ X) (h : ∀ x, g x ∈ A ∨ ∃ j ∈ s, g x ∈ B j) :
    FrMap g ≫ u = 0 := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => exact hA g (by simpa using h)
  | @insert j s hj ih =>
    let U := A ∪ ⋃ k ∈ s, B k
    have hu : IsClosed U := ha.union (isClosed_biUnion_finset (fun k _ => hb k))
    refine free_closed_cover (g ⁻¹' B j) (g ⁻¹' U)
      ((hb j).preimage (ConcreteCategory.hom g).continuous)
      (hu.preimage (ConcreteCategory.hom g).continuous) ?_ ?_ ?_
    · intro x
      change g x ∈ B j ∨ g x ∈ U
      simp only [U, Set.mem_union, Set.mem_iUnion]
      rcases h x with hx|⟨k,hk,hx⟩
      · exact .inr (.inl hx)
      · rcases Finset.mem_insert.mp hk with rfl|hk
        · exact .inl hx
        · exact .inr (.inr ⟨k,hk,hx⟩)
    · intro Z i hi
      unfold FrMap
      rw [comp_zero, ← Category.assoc, ← Functor.map_comp]
      exact hB j (Finset.mem_insert_self _ _) (i ≫ g) hi
    · intro Z i hi
      unfold FrMap
      rw [comp_zero, ← Category.assoc, ← Functor.map_comp]
      apply ih (fun k hk => hB k (Finset.mem_insert_of_mem hk))
      intro z
      have hz : g (i z) ∈ U := hi z
      simp only [U, Set.mem_union, Set.mem_iUnion, exists_prop] at hz
      exact hz

namespace Atoms
local notation "S" => LiquidNullSequence.Seq

abbrev atom {T : LightProfinite.{0}} (a : T ⟶ S) : Fr T ⟶ P := FrMap a ≫ cokernel.π base

lemma atom_pull {T U : LightProfinite.{0}} (i : U ⟶ T) (a : T ⟶ S) :
    FrMap i ≫ atom a = atom (i ≫ a) := by
  unfold atom FrMap
  rw [Functor.map_comp, Category.assoc]

lemma atom_inf {T : LightProfinite.{0}} (a : T ⟶ S) (h : ∀ x, a x = OnePoint.infty) :
    atom a = 0 := by
  let z : T ⟶ Point := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩
  have he : a = z ≫ point OnePoint.infty := ConcreteCategory.hom_ext _ _ h
  unfold atom FrMap
  rw [he, Functor.map_comp, Category.assoc, cokernel.condition, comp_zero]

def read {T : LightProfinite.{0}} (x : T) (n : ℕ) : (Fr T ⟶ ProdZ) →+ ℤ where
  toFun f := prodCoeffs T f n x
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

open scoped Classical in
theorem read_atom {T : LightProfinite.{0}} (x : T) (n : ℕ) (a : T ⟶ S) :
    read x n (atom a ≫ eta) = if a x = OnePoint.some n then 1 else 0 := by
  change prodCoeffs T ((freeProfinite.map a ≫ cokernel.π base) ≫ eta) n x = _
  rw [Category.assoc, prodCoeffs_natural_apply, eta_base_coeffs, coordDelta_apply]

end Atoms
end CondensedAnalytic.LiquidTheory
