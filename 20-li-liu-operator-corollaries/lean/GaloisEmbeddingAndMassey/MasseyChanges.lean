import GaloisEmbeddingAndMassey.MasseyLow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Dwyer Cohomology

variable {G F : Type*} [TopologicalSpace G] [Field F] [Group G] [ContinuousMul G] [Finite F]

theorem right_third {A : Family G F 3} (ha : Valid A) :
    δ (entry A 1 4) = cup (entry A 1 2) (entry A 2 4) + cup (entry A 1 3) (entry A 3 4) := by
  rw [(coordinates A).mp ha 1 4 (by decide) (by decide)]
  exact three_chord A 1 2 3 4 rfl rfl rfl

omit [Group G] [ContinuousMul G] [Finite F] in
theorem variation (a d u w r s x z p q : C1 G F) :
    cup a (s+q) + cup (u+x) (w+z) + cup (r+p) d =
      cup a s + cup u w + cup r d + cup a q + cup u z + cup x w + cup x z + cup p d := by
  simp only [cup_add_left,cup_add_right]
  abel

/-- All three independent degree-two changes and both constrained degree-three
changes are included. In particular there is a mixed quadratic term. -/
theorem four_zero_iff {a b c d u v w r s : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (hd : Closed d)
    (hu : δ u = cup a b) (hv : δ v = cup b c) (hw : δ w = cup c d)
    (hr : δ r = cup a v + cup u c) (hs : δ s = cup b w + cup v d) :
    0 ∈ product (assemble (fourArray a b c d u v w r s)) ↔
    ∃ x y z p q : C1 G F, Closed x ∧ Closed y ∧ Closed z ∧
      δ p = cup a y + cup x c ∧ δ q = cup b z + cup y d ∧
      Exact (cup a s + cup u w + cup r d + cup a q + cup u z + cup x w + cup x z + cup p d) := by
  constructor
  · rintro ⟨B,hB,adj,e⟩
    have lift := (lifts_iff hB).mp ((lift_criterion hB).mpr e.symm)
    have A : entry B 0 1 = a := by
      rw [← adj 0 1 rfl,assemble_entry _ (by decide)]
      simp [fourArray]
    have D : entry B 1 2 = b := by
      rw [← adj 1 2 rfl,assemble_entry _ (by decide)]
      simp [fourArray]
    have E : entry B 2 3 = c := by
      rw [← adj 2 3 rfl,assemble_entry _ (by decide)]
      simp [fourArray]
    have H : entry B 3 4 = d := by
      rw [← adj 3 4 rfl,assemble_entry _ (by decide)]
      simp [fourArray]
    rw [four_chord,A,H] at lift
    refine ⟨entry B 0 2 - u,entry B 1 3 - v,entry B 2 4 - w,
      entry B 0 3 - r,entry B 1 4 - s,?_,?_,?_,?_,?_,?_⟩
    · rw [Closed,map_sub,pair_equation hB 0 1 2 rfl rfl (by decide),A,D,hu,sub_self]
    · rw [Closed,map_sub,pair_equation hB 1 2 3 rfl rfl (by decide),D,E,hv,sub_self]
    · rw [Closed,map_sub,pair_equation hB 2 3 4 rfl rfl (by decide),E,H,hw,sub_self]
    · rw [map_sub,third_entry hB,A,E,hr]
      apply LocallyConstant.ext
      rintro ⟨g,k⟩
      simp only [LocallyConstant.add_apply,LocallyConstant.sub_apply,cup_eval]
      ring
    · rw [map_sub,right_third hB,D,H,hs]
      apply LocallyConstant.ext
      rintro ⟨g,k⟩
      simp only [LocallyConstant.add_apply,LocallyConstant.sub_apply,cup_eval]
      ring
    · rw [← variation]
      simpa using lift
  · rintro ⟨x,y,z,p,q,hx,hy,hz,hp,hq,e⟩
    have h := four_valid ha hb hc hd
      (show δ (u+x) = cup a b by rw [map_add,hx,add_zero,hu])
      (show δ (v+y) = cup b c by rw [map_add,hy,add_zero,hv])
      (show δ (w+z) = cup c d by rw [map_add,hz,add_zero,hw])
      (show δ (r+p) = cup a (v+y) + cup (u+x) c by
        rw [map_add,hr,hp,cup_add_left,cup_add_right]
        abel)
      (show δ (s+q) = cup b (w+z) + cup (v+y) d by
        rw [map_add,hs,hq,cup_add_left,cup_add_right]
        abel)
    refine ⟨_,h,four_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _,?_⟩
    symm
    rw [obstruction_formula,cl_eq_zero,four_value,variation]
    exact e

/-- Correction of a triple by two multiples of a single auxiliary character. -/
theorem auxiliary_lift {a b c u v f : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (hf : Closed f)
    (hu : δ u = cup a b) (hv : δ v = cup b c)
    {l r p q x y : F}
    (detect : ∀ i j : F, TameTrace.residual l r i j p q x y = (0,0,0) →
      Exact (cup a (v + j • f) + cup (u + i • f) c))
    (solve : ∃ i j, TameTrace.residual l r i j p q x y = (0,0,0)) :
    0 ∈ product (assemble (tripleArray a b c u v)) := by
  obtain ⟨u',v',hu',hv',e⟩ := TameTrace.corrected hu hv hf detect solve
  have h := triple_valid ha hb hc hu' hv'
  refine ⟨_,h,triple_edges _ _ _ _ _ _ _,?_⟩
  symm
  rw [obstruction_formula,cl_eq_zero,triple_value]
  exact e


end Massey
end GaloisEmbeddingAndMassey
