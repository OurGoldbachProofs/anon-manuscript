import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase
import Mathlib.Combinatorics.SetFamily.Shatter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Neighbourhood family on the original vertex set. -/
noncomputable def traces [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.image fun x => G.neighborFinset x

theorem traces_member [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V) :
    ∃ s ∈ traces G, ∀ y, y ∈ s ↔ G.Adj x y := by
  classical
  exact ⟨G.neighborFinset x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
    fun _ => SimpleGraph.mem_neighborFinset _ _ _⟩

/-- The cross-edges realize the full membership relation, independently
of the two graphs used inside the sides. -/
def incidenceHost (L : SimpleGraph U) (R : SimpleGraph (Finset U)) :
    SimpleGraph (U ⊕ Finset U) where
  Adj
    | .inl x, .inl y => L.Adj x y
    | .inl x, .inr t => x ∈ t
    | .inr t, .inl y => y ∈ t
    | .inr s, .inr t => R.Adj s t
  symm.symm
    | .inl _, .inl _ => L.adj_symm
    | .inr _, .inr _ => R.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl x => L.loopless.irrefl x
    | .inr t => R.loopless.irrefl t

def points (U : Type) [Fintype U] : Finset (U ⊕ Finset U) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

theorem points_left [Fintype U] (x : U) : Sum.inl x ∈ points U :=
  Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem points_right [Fintype U] (s : Finset U) : Sum.inr s ∉ points U := by
  simp [points]

theorem incidence_shatters [Fintype U] [DecidableEq U]
    (L : SimpleGraph U) (R : SimpleGraph (Finset U)) :
    (traces (incidenceHost L R)).Shatters (points U) := by
  intro t ht
  let u := Finset.univ.filter (fun x : U => Sum.inl x ∈ t)
  obtain ⟨s, hs, he⟩ := traces_member (incidenceHost L R) (Sum.inr u)
  refine ⟨s, hs, ?_⟩
  ext x
  cases x with
  | inl x =>
    rw [Finset.mem_inter, and_iff_right (points_left x), he]
    change x ∈ u ↔ _
    simp [u]
  | inr x =>
    have hn : Sum.inr x ∉ t := fun h => points_right x (ht h)
    simp [hn, points_right]

theorem incidence_vc [Fintype U] [DecidableEq U]
    (L : SimpleGraph U) (R : SimpleGraph (Finset U)) :
    Fintype.card U ≤ (traces (incidenceHost L R)).vcDim := by
  simpa only [points, Finset.card_map, Finset.card_univ] using
    (incidence_shatters L R).card_le_vcDim

end Ehb
