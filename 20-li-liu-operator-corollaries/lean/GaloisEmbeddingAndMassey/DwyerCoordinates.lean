import GaloisEmbeddingAndMassey.Dwyer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Dwyer

open Unitriangular Cohomology Matrix Finset

variable {R G : Type*} [CommRing R] {n : ℕ}

theorem product_entry (x y : U R n) {i j : Idx n} (h : i < j) :
    (x*y).val i j = x.val i j + y.val i j +
      ∑ k ∈ Ioo i j, x.val i k * y.val k j := by
  have e : (∑ k ∈ Ioo i j, x.val i k * y.val k j) =
      ∑ k ∈ (univ.erase i).erase j, x.val i k * y.val k j := by
    apply sum_subset
    · intro k hk
      obtain ⟨a,b⟩ := mem_Ioo.mp hk
      simp [a.ne',b.ne]
    · intro k hk hno
      obtain ⟨hj,hi,_⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ univ from
        ⟨(mem_erase.mp hk).1,mem_erase.mp (mem_erase.mp hk).2⟩
      rcases hi.lt_or_gt with l|l
      · rw [lower x l,zero_mul]
      rcases hj.lt_or_gt with m|m
      · exact (hno (mem_Ioo.mpr ⟨l,m⟩)).elim
      rw [lower y m,mul_zero]
  rw [e, sum_erase_eq_sub (by simp [h.ne']), sum_erase_eq_sub (mem_univ _),
      Unitriangular.diagonal, Unitriangular.diagonal, one_mul, mul_one, mul_matrix, Matrix.mul_apply]
  abel

variable [Group G] [TopologicalSpace G] [ContinuousMul G] [Finite R]

def chord (A : Family G R n) (i j : Idx n) : C2 G R :=
  ∑ k ∈ Ioo i j, cup (entry A i k) (entry A k j)

omit [Finite R] [Group G] [ContinuousMul G] in
theorem chord_eval (A : Family G R n) (i j : Idx n) (g h : G) :
    chord A i j (g,h) = ∑ k ∈ Ioo i j, (A g).val i k * (A h).val k j := by
  exact map_sum (LocallyConstant.evalAddMonoidHom (g,h))
    (fun k => cup (entry A i k) (entry A k j)) (Ioo i j)

/-- The only possibly missing relation is the full interval. -/
def Equations (A : Family G R n) : Prop :=
  ∀ i j, i < j → ¬(i = 0 ∧ j = last n) → δ (entry A i j) = chord A i j

theorem coordinates (A : Family G R n) : Valid A ↔ Equations A := by
  constructor
  · intro ha i j hij proper
    apply LocallyConstant.ext
    rintro ⟨g,h⟩
    have e := congrArg (fun x : U R n => x.val i j) (factor ha g h)
    change (A g * A h).val i j = (z _ * A (g*h)).val i j at e
    rw [product_entry _ _ hij,z_left,Matrix.add_apply,single_apply,ite_eq_right _,add_zero] at e
    · rw [δ_eval,chord_eval]
      change (A (g*h)).val i j - (A g).val i j - (A h).val i j = _
      rw [← e]
      abel
    · exact fun c => proper ⟨c.1.symm,c.2.symm⟩
  · intro ha g h
    have f : A g * A h = z (defect A (g,h)) * A (g*h) := by
      apply Subtype.ext
      ext i j
      by_cases c : i = 0 ∧ j = last n
      · obtain ⟨rfl,rfl⟩ := c
        change corner (A g * A h) = corner (z _ * A (g*h))
        rw [corner_z_left]
        change _ = corner (A (g*h)) + (corner (A g * A h) - corner (A (g*h)))
        abel
      rw [z_left, Matrix.add_apply, single_apply, ite_eq_right _, add_zero]
      · rcases lt_trichotomy i j with l|rfl|l
        · have e := congrArg (fun u : C2 G R => u (g,h)) (ha i j l c)
          change δ (entry A i j) (g,h) = chord _ _ _ (g,h) at e
          rw [δ_eval,chord_eval] at e
          change (A (g*h)).val i j - (A g).val i j - (A h).val i j = _ at e
          rw [product_entry _ _ l, ← e]
          abel
        · rw [Unitriangular.diagonal,Unitriangular.diagonal]
        · rw [lower _ l,lower _ l]
      · exact fun eq => c ⟨eq.1.symm,eq.2.symm⟩
    rw [f,map_mul,proj_z,one_mul]

omit [Finite R] in
theorem defect_formula (A : Family G R n) :
    defect A = chord A 0 (last n) - δ (top A) := by
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  rw [LocallyConstant.sub_apply,chord_eval,δ_eval]
  change (A g * A h).val 0 (last n) - (A (g*h)).val 0 (last n) =
    _ - ((A (g*h)).val 0 (last n) - (A g).val 0 (last n) - (A h).val 0 (last n))
  rw [product_entry _ _ (last_pos n)]
  abel

theorem chord_cycle {A : Family G R n} (ha : Valid A) : chord A 0 (last n) ∈ cycles G R := by
  have e := (cycles G R).add_mem (two_cycle ha) (boundary_cycle (top A))
  rwa [defect_formula,sub_add_cancel] at e

theorem obstruction_formula {A : Family G R n} (ha : Valid A) :
    obstruction ha = cl (chord A 0 (last n)) (chord_cycle ha) := by
  apply (cl_eq (two_cycle ha) (chord_cycle ha)).mpr
  refine ⟨-top A, ?_⟩
  rw [map_neg,defect_formula]
  abel

theorem obstruction_eq_iff {A B : Family G R n} (ha : Valid A) (hb : Valid B) :
    obstruction ha = obstruction hb ↔ Exact (chord A 0 (last n) - chord B 0 (last n)) := by
  rw [obstruction_formula ha, obstruction_formula hb, cl_eq]

theorem lifts_iff {A : Family G R n} (ha : Valid A) :
    Lifts A ↔ Exact (chord A 0 (last n)) := by
  rw [lift_criterion ha, obstruction_formula ha, cl_eq_zero]

omit [Finite R] [ContinuousMul G] [Group G] in
theorem chord_change (A B : Family G R n) :
    chord B 0 (last n) - chord A 0 (last n) =
    ∑ k ∈ Ioo 0 (last n), (cup (entry B 0 k - entry A 0 k) (entry B k (last n)) +
      cup (entry A 0 k) (entry B k (last n) - entry A k (last n))) := by
  unfold chord
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  simp only [LocallyConstant.add_apply, LocallyConstant.sub_apply, cup_eval]
  ring

end Dwyer
end GaloisEmbeddingAndMassey
