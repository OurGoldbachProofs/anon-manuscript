import GaloisEmbeddingAndMassey.MasseyTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Dwyer Cohomology Finset

variable {G F : Type*} [TopologicalSpace G] [Field F]

def tripleArray (a b c u v : C1 G F) : Array1 G F 2 :=
  ![![0,a,u,0],![0,0,b,v],![0,0,0,c],![0,0,0,0]]

def fourArray (a b c d u v w r s : C1 G F) : Array1 G F 3 :=
  ![![0,a,u,r,0],![0,0,b,v,s],![0,0,0,c,w],![0,0,0,0,d],![0,0,0,0,0]]

theorem low_value {n : ℕ} (A : Array1 G F n) (i j : Idx n) :
    value univ A i j = ∑ k, if i < k ∧ k < j then cup (A i k) (A k j) else 0 := by
  rw [value,gap,sum_filter]

theorem triple_value (a b c u v : C1 G F) :
    chord (assemble (tripleArray a b c u v)) 0 (last 2) = cup a v + cup u c := by
  rw [assemble_val,low_value,Fin.sum_univ_four]
  change (if (0 : Fin 4) < 0 ∧ (0 : Fin 4) < 3 then _ else _) + _ + _ + _ = _
  simp [last, show Fin.last 3 = 3 from rfl,tripleArray]

theorem four_value (a b c d u v w r s : C1 G F) :
    chord (assemble (fourArray a b c d u v w r s)) 0 (last 3) =
      cup a s + cup u w + cup r d := by
  rw [four_chord]
  repeat rw [assemble_entry _ (by decide)]
  rfl

variable [Group G] [ContinuousMul G] [Finite F]

theorem triple_valid {a b c u v : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c)
    (hu : δ u = cup a b) (hv : δ v = cup b c) :
    Valid (assemble (tripleArray a b c u v)) := by
  apply assemble_valid
  intro i j cellIJ p
  have ij := cellIJ.2.2.2.1
  unfold Closed at *
  rw [law,low_value,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> first
    | exact (absurd ij (by decide))
    | exact (absurd p (by decide))
    | simp [tripleArray,ha,hb,hc,hu,hv]

theorem four_valid {a b c d u v w r s : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (hd : Closed d)
    (hu : δ u = cup a b) (hv : δ v = cup b c) (hw : δ w = cup c d)
    (hr : δ r = cup a v + cup u c) (hs : δ s = cup b w + cup v d) :
    Valid (assemble (fourArray a b c d u v w r s)) := by
  apply assemble_valid
  intro i j cellIJ p
  have ij := cellIJ.2.2.2.1
  unfold Closed at *
  rw [law,low_value,Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> first
    | exact (absurd ij (by decide))
    | exact (absurd p (by decide))
    | simp [fourArray,ha,hb,hc,hd,hu,hv,hw,hr,hs]


omit [Group G] [ContinuousMul G] [Finite F] in
theorem triple_edges (a b c u v x y : C1 G F) (i j : Idx 2) (ij : j.val = i.val+1) :
    entry (assemble (tripleArray a b c u v)) i j =
      entry (assemble (tripleArray a b c x y)) i j := by
  have h : i < j := Fin.lt_def.mpr (by rw [ij]; omega)
  rw [assemble_entry _ h,assemble_entry _ h]
  have e : ∀ (u v : Idx 2), v.val = u.val + 1 →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by decide
  rcases e i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [tripleArray]

omit [Group G] [ContinuousMul G] [Finite F] in
theorem four_edges (a b c d u v w r s x y z p q : C1 G F)
    (i j : Idx 3) (ij : j.val = i.val+1) :
    entry (assemble (fourArray a b c d u v w r s)) i j =
      entry (assemble (fourArray a b c d x y z p q)) i j := by
  have h : i < j := Fin.lt_def.mpr (by rw [ij]; omega)
  rw [assemble_entry _ h,assemble_entry _ h]
  have e : ∀ (u v : Idx 3), v.val = u.val + 1 →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by decide
  rcases e i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [fourArray]

/-- The complete triple indeterminacy, including its converse. -/
theorem triple_zero_iff {a b c u v : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c)
    (hu : δ u = cup a b) (hv : δ v = cup b c) :
    0 ∈ product (assemble (tripleArray a b c u v)) ↔
    ∃ x y : C1 G F, Closed x ∧ Closed y ∧
      Exact (cup a v + cup u c + cup a y + cup x c) := by
  constructor
  · rintro ⟨B,hB,adj,z⟩
    have e := (lifts_iff hB).mp ((lift_criterion hB).mpr z.symm)
    have E : entry B 0 1 = a := by
      rw [← adj 0 1 rfl,assemble_entry _ (by decide)]
      simp [tripleArray]
    have D : entry B 1 2 = b := by
      rw [← adj 1 2 rfl,assemble_entry _ (by decide)]
      simp [tripleArray]
    have C : entry B 2 3 = c := by
      rw [← adj 2 3 rfl,assemble_entry _ (by decide)]
      simp [tripleArray]
    change Exact (chord B 0 3) at e
    rw [three_chord B 0 1 2 3 rfl rfl rfl,E,C] at e
    refine ⟨entry B 0 2 - u,entry B 1 3 - v,?_,?_,?_⟩
    · rw [Closed,map_sub,pair_equation hB 0 1 2 rfl rfl (by decide),E,D,hu,sub_self]
    · rw [Closed,map_sub,pair_equation hB 1 2 3 rfl rfl (by decide),D,C,hv,sub_self]
    · obtain ⟨f,hf⟩ := e
      refine ⟨f,?_⟩
      rw [hf]
      apply LocallyConstant.ext
      rintro ⟨g,k⟩
      simp only [LocallyConstant.add_apply,LocallyConstant.sub_apply,cup_eval]
      ring
  · rintro ⟨x,y,hx,hy,e⟩
    have h := triple_valid ha hb hc
      (show δ (u+x) = cup a b by rw [map_add,hx,add_zero,hu])
      (show δ (v+y) = cup b c by rw [map_add,hy,add_zero,hv])
    refine ⟨_,h,triple_edges _ _ _ _ _ _ _,?_⟩
    symm
    rw [obstruction_formula,cl_eq_zero,triple_value,cup_add_right,cup_add_left]
    obtain ⟨f,hf⟩ := e
    exact ⟨f,by rw [hf]; abel⟩


end Massey
end GaloisEmbeddingAndMassey
