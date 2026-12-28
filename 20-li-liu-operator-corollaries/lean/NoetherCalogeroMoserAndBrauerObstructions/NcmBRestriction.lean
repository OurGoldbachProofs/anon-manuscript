import NoetherCalogeroMoserAndBrauerObstructions.NcmBCohomology
import Mathlib.GroupTheory.Subgroup.Centralizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

variable {G H : Type} [Group G] [Group H]

theorem brauer_commuting_closure (x y : G) (he : x*y = y*x) :
    IsBicyclicSubgroup (Subgroup.closure {x,y}) := by
  refine ⟨?_,x,y,rfl⟩
  have h : Subgroup.closure {x,y} ≤ Subgroup.centralizer {x,y} := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exact he | exact he.symm
  intro a ha b hb
  have he' : Subgroup.closure {x,y} ≤ Subgroup.centralizer {a} := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (rfl : _ = a)
    exact (Subgroup.mem_centralizer_iff.mp (h ha) g hg).symm
  exact Subgroup.mem_centralizer_iff.mp (he' hb) a rfl

theorem brauer_cocycle_symmetric (c : unramifiedCocycles G) (x y : G) (he : x*y = y*x) :
    c.val x y = c.val y x := by
  obtain ⟨f,hf⟩ := c.property.2 _ (brauer_commuting_closure x y he)
  have hx : x ∈ Subgroup.closure {x,y} := Subgroup.subset_closure (by simp)
  have hy : y ∈ Subgroup.closure {x,y} := Subgroup.subset_closure (by simp)
  rw [hf x hx y hy, hf y hy x hx, add_comm, he]

theorem brauer_pullback (c : unramifiedCocycles G) (j : H →* G) :
    (fun x y => c.val (j x) (j y)) ∈ unramifiedCocycles H := by
  constructor
  · intro x y z
    simp only [map_mul]
    exact c.property.1 _ _ _
  rintro K ⟨hK,u,v,rfl⟩
  have hu : u ∈ Subgroup.closure {u,v} := Subgroup.subset_closure (by simp)
  have hv : v ∈ Subgroup.closure {u,v} := Subgroup.subset_closure (by simp)
  have e : j u * j v = j v * j u := by rw [← map_mul, ← map_mul, hK u hu v hv]
  obtain ⟨f,hf⟩ := c.property.2 _ (brauer_commuting_closure _ _ e)
  have hi : Subgroup.closure {u,v} ≤ (Subgroup.closure {j u,j v}).comap j :=
    (Subgroup.closure_le _).mpr <| Set.pair_subset_iff.mpr
      ⟨Subgroup.subset_closure (by simp),Subgroup.subset_closure (by simp)⟩
  refine ⟨f ∘ j, fun x hx y hy => ?_⟩
  simp only [Function.comp_apply,map_mul]
  exact hf _ (hi hx) _ (hi hy)

theorem brauer_pullback_splits (c : unramifiedCocycles G) (j : H →* G)
    (hH : Subsingleton (BogomolovMultiplier H)) :
    ∃ f : H → BrauerPhase, ∀ x y, c.val (j x) (j y) = f x + f y - f (x*y) :=
  (bogomolov_zero_iff ⟨_,brauer_pullback c j⟩).mp (hH.elim _ _)

end NoetherCalogeroMoserAndBrauerObstructions
