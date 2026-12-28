module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCohomology

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] (A : Action G)

theorem trivial_of_zero (t : Slot) (h : ∀ a ∈ code A t, a = 0) : Subsingleton (HOne A) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := encode_surjective A t x
  obtain ⟨b,rfl⟩ := encode_surjective A t y
  exact congrArg (encode A t) (Subtype.ext ((h a.val a.property).trans (h b.val b.property).symm))

theorem transitive_zero (t : Slot) (h : ∀ i, ∃ g, A.p g t = i) : Subsingleton (HOne A) := by
  apply trivial_of_zero A t
  intro a (ha : Admissible A t a)
  funext i
  obtain ⟨g,rfl⟩ := h i
  exact (ha.fixed g t).trans ha.pivot

theorem four_one_zero (r t : Slot) 
    (h : ∀ i, i ≠ r → ∃ g, A.p g t = i) : Subsingleton (HOne A) := by
  classical
  apply trivial_of_zero A t
  intro a (ha : Admissible A t a)
  have hf (i) (hi : i ≠ r) : a i = 0 := by
    by_cases e : i = t
    · exact e.symm ▸ ha.pivot
    obtain ⟨g,rfl⟩ := h i hi
    exact (ha.fixed g t).trans ha.pivot
  have hz : a r = 0 := by
    by_cases e : A.Active r
    · obtain ⟨g,_,hg⟩ := e
      have b := ha.rows g
      change ∑ i, (flip A g i : Bit) * a i = 0 at b
      rw [Finset.sum_eq_single r (fun i _ hi => by rw [hf i hi,mul_zero])
        (fun hn => (hn (Finset.mem_univ r)).elim),flip,hg] at b
      norm_num at b
      exact b
    · exact ha.off r e
  funext i
  by_cases e : i = r
  · exact e.symm ▸ hz
  · exact hf i e

end Qdp
