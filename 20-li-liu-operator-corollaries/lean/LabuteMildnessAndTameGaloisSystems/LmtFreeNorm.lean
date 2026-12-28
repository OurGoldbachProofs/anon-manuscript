import LabuteMildnessAndTameGaloisSystems.LmtOrbitHalf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G : Type} [Group G]

theorem free_norm {c : G} (hc : c*c=1) (hne : c ≠ 1) (I : Type) :
    FixedAreNorms (basisElt c) (I →₀ BinaryRing G) := by
  intro a h
  refine ⟨a.mapRange (half c) (half_zero c),?_⟩
  apply Finsupp.ext
  intro i
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply]
  apply orbit_norm hc hne
  exact DFunLike.congr_fun h i

theorem projective_norm {c : G} (hc : c*c=1) (hne : c ≠ 1) (M : Type)
    [AddCommGroup M] [Module (BinaryRing G) M] [hp : Module.Projective (BinaryRing G) M] :
    FixedAreNorms (basisElt c) M := by
  obtain ⟨s,hs⟩ := Module.projective_def.mp hp
  intro x hx
  obtain ⟨y,hy⟩ := free_norm hc hne M (s x) (by rw [← map_smul,hx])
  let f := Finsupp.linearCombination (BinaryRing G) (id : M → M)
  refine ⟨f y,?_⟩
  rw [← map_smul,← map_add,hy]
  exact hs x

end LabuteMildnessAndTameGaloisSystems

end
