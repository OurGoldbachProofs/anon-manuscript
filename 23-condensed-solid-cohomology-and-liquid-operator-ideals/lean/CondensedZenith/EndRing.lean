import CondensedZenith.EndMatrix
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Composition is ordinary matrix composition. The kernel ideal consists
of all operators factoring through the null sequences by the inclusion. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedApex.Corona CondensedApex.Division
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedZenith.Endomorphism
attribute [local instance] onto_epi
variable {p : ℕ}

def matrices (p : ℕ) : Subring (End (series p)) where
  carrier := {f | f.asHom ∈ preserves p}
  add_mem' hf hg := (preserves p).add_mem hf hg
  zero_mem' := (preserves p).zero_mem
  neg_mem' hf := (preserves p).neg_mem hf
  one_mem' := by
    change embedding p ≫ 𝟙 _ ≫ ontoQ p = 0
    rw [Category.id_comp]
    exact cokernel.condition _
  mul_mem' {f g} hf hg := by
    change embedding p ≫ (g.asHom ≫ f.asHom) ≫ ontoQ p = 0
    have d : f.asHom ≫ ontoQ p = ontoQ p ≫ act p ⟨_,hf⟩ := (action (p := p) ⟨f.asHom,hf⟩).symm
    have h : embedding p ≫ g.asHom ≫ ontoQ p = 0 := hg
    rw [Category.assoc,d,← Category.assoc g.asHom,← Category.assoc,h,zero_comp]

def entry (u : matrices p) : preserves p := ⟨u.val.asHom,u.property⟩

def operate (p : ℕ) : matrices p →+* End (corona p) where
  toFun f := End.of (act p (entry f))
  map_one' := by
    apply End.ext
    apply (cancel_epi (ontoQ p)).mp
    change ontoQ p ≫ act p (entry 1) = ontoQ p ≫ 𝟙 _
    rw [action,Category.comp_id]
    exact Category.id_comp _
  map_mul' f g := by
    apply End.ext
    apply (cancel_epi (ontoQ p)).mp
    change ontoQ p ≫ act p (entry (f*g)) = ontoQ p ≫ act p (entry g) ≫ act p (entry f)
    rw [action,← Category.assoc,action,Category.assoc,action]
    exact Category.assoc _ _ _
  map_zero' := by
    apply End.ext
    exact map_zero (act p)
  map_add' f g := by
    apply End.ext
    exact map_add (act p) (entry f) (entry g)

theorem operate_surjective (hp : 2 ≤ p) : Function.Surjective (operate p) := by
  intro f
  obtain ⟨u,hu⟩ := every_matrix hp f.asHom
  exact ⟨⟨End.of u.val,u.property⟩,End.ext hu⟩

theorem ideal_description (hp : 2 ≤ p) (f : matrices p) :
    f ∈ RingHom.ker (operate p) ↔
      ∃ u : series p ⟶ integral p, u ≫ embedding p = f.val.asHom := by
  rw [RingHom.mem_ker]
  refine Iff.trans ?_ (kernel_matrix hp (entry f))
  exact ⟨fun h => congrArg End.asHom h,fun h => End.ext h⟩

def endomorphism_ring (hp : 2 ≤ p) : (matrices p ⧸ RingHom.ker (operate p)) ≃+* End (corona p) :=
  RingHom.quotientKerEquivOfSurjective (operate_surjective hp)

end CondensedZenith.Endomorphism
