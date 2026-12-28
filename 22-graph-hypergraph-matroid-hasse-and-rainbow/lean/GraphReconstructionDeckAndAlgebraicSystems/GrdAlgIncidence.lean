import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeInversion
import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

def algTag (S : EdgeFamily V) (f : Sym2 V → Sym2 V) (x : V) : EdgeFamily V :=
  S.filter fun e => x ∈ f e

theorem algTagSubset {R S : EdgeFamily V} (h : R ⊆ S) (f : Sym2 V → Sym2 V) (x : V) :
    R ⊆ algTag S f x ↔ ∀ e ∈ R.image f, x ∈ e := by
  constructor
  · intro hs e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (hs ha)).2
  · intro hs e he
    exact Finset.mem_filter.mpr ⟨h he, hs _ (Finset.mem_image_of_mem f he)⟩

variable [Fintype V]

def algCommon (S : EdgeFamily V) : ℕ :=
  (Finset.univ.filter fun x : V => ∀ e ∈ S, x ∈ e).card

theorem algTagMoments {R S : EdgeFamily V} (h : R ⊆ S) (f : Sym2 V → Sym2 V) :
    (∑ x : V, edgeHit R (algTag S f x)) = algCommon (R.image f) := by
  simp only [edgeHit, algTagSubset h, Finset.sum_boole, algCommon]

theorem algTagCounts {S : EdgeFamily V} (f : Sym2 V → Sym2 V)
    (hc : ∀ R ⊆ S, algCommon R = algCommon (R.image f)) (T : EdgeFamily V) :
    (Finset.univ.filter fun x => algTag S id x = T).card =
      (Finset.univ.filter fun x => algTag S f x = T).card := by
  have count (g : Sym2 V → Sym2 V) : (∑ x : V, edgeSlice S T (algTag S g x)) =
      (Finset.univ.filter fun x => algTag S g x = T).card := by
    have hi (x) : algTag S g x ∩ S = algTag S g x :=
      Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
    simp only [edgeSlice, hi, Finset.sum_boole]
  apply Int.ofNat_inj.mp
  rw [← count, ← count]
  by_cases ht : T ⊆ S
  · simp only [edgeSlice_sum ht]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (S \ T).powerset)]
    refine Finset.sum_congr rfl fun R hr => ?_
    have hu := Finset.union_subset ht ((Finset.mem_powerset.mp hr).trans Finset.sdiff_subset)
    rw [← Finset.mul_sum, ← Finset.mul_sum, algTagMoments hu, algTagMoments hu,
      Finset.image_id, hc _ hu]
  · have hn (g : Sym2 V → Sym2 V) (x : V) : algTag S g x ∩ S ≠ T := by
      intro e
      exact ht (e ▸ Finset.inter_subset_right : T ⊆ S)
    simp [edgeSlice, hn]

end GraphReconstructionDeckAndAlgebraicSystems
