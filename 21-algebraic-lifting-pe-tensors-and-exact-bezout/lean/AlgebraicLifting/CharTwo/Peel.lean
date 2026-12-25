import AlgebraicLifting.CharTwo.Shifts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
namespace Model
variable (A : Model ι K)

def run (B : Finset ι) (T : Finset (ι → K)) :=
  ∀ t ∈ T, ∃ I : Finset ι, LinearIndepOn K (A.H t).row I ∧
    (∀ i ∈ I, i ∉ B ∧ (∀ j ∈ B, A.W j i = 0)) ∧
    ∀ s ∈ T, (∀ i, A.e i ≠ 0 → t i = s i) → (∀ i ∈ I, t i = s i) →
      ∀ i ∉ B, t i = s i

theorem relation (t : ι → K) (I B : Finset ι) (j : ι)
    (hI : ∀ i ∈ I, i ∉ B ∧ (∀ l ∈ B, A.W l i = 0))
    (hw : ∀ l ∈ B, A.W l j = 0)
    (hm : (A.H t).row j ∈ Submodule.span K ((A.H t).row '' (I : Set ι))) :
    ∃ v : ι → K, (∀ l ∈ B, A.W l ⬝ᵥ v = 0) ∧
      (∀ l ∈ B, v l = if l = j then 1 else 0) ∧ (∀ x, v ⬝ᵥ A.H t *ᵥ x = 0) := by
  rw [← Subtype.range_coe (s := (I : Set ι)), ← Set.range_comp] at hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  let v := Pi.single j (1 : K) - ∑ i : ↥I, c i • Pi.single i.val 1
  refine ⟨v,?_,?_,?_⟩
  · intro l hl
    simp only [v,dotProduct_sub,dotProduct_single,mul_one,dotProduct_sum,dotProduct_smul,
      smul_eq_mul,hw l hl]
    simp [fun i : ↥I => (hI i i.property).2 l hl]
  · intro l hl
    have he (i : ↥I) : l ≠ i.val := fun h => (hI i i.property).1 (h ▸ hl)
    simp [v,Pi.single_apply,he]
  · intro x
    have hh := congrArg (fun y : ι → K => y ⬝ᵥ x) hc
    simp only [sum_dotProduct,smul_dotProduct,Function.comp_apply] at hh
    simp only [v,sub_dotProduct,single_dotProduct,one_mul,sum_dotProduct,smul_dotProduct,
      sub_eq_zero]
    exact hh.symm

theorem step [CharP K 2] [Fintype K] (B : Finset ι) (low : ∀ i ∈ B, A.e i = 0) (j : ι) (hj : j ∈ B)
    (hw : ∀ l ∈ B, A.W l j = 0) (f : Vec ι K →+ K) (T : Finset (ι → K))
    (h : A.run B T) :
    A.run (B.erase j) (T.filter fun t => A.total B f t ≠ 0) := by
  intro t ht
  obtain ⟨ht0,ht1⟩ := mem_filter.mp ht
  obtain ⟨I,hi,hu,he⟩ := h t ht0
  have hi' (i : ι) (hii : i ∈ I) : i ∉ B.erase j ∧ (∀ l ∈ B.erase j, A.W l i = 0) :=
    ⟨fun h' => (hu i hii).1 (mem_of_mem_erase h'),fun l hl => (hu i hii).2 l (mem_of_mem_erase hl)⟩
  by_cases hm : (A.H t).row j ∈ Submodule.span K ((A.H t).row '' (I : Set ι))
  · obtain ⟨v,hv,hv',hz⟩ := A.relation t I B j hu hw hm
    refine ⟨I,hi,hi',?_⟩
    intro s hs hs' hsI l hl
    obtain ⟨hs0,hs1⟩ := mem_filter.mp hs
    have hh := he s hs0 hs' hsI
    by_cases hj' : l = j
    · subst l
      exact A.distinguish B low f t s ht1 hs1 hh j hj v hv hv' hz
    exact hh l (fun h' => hl (mem_erase.mpr ⟨hj',h'⟩))
  · refine ⟨insert j I,?_,?_,?_⟩
    · rw [coe_insert]
      exact (linearIndepOn_insert (show j ∉ (I : Set ι) from fun h' =>
        (hu j h').1 hj)).mpr ⟨hi,hm⟩
    · intro i hii
      rcases mem_insert.mp hii with rfl|hii
      · exact ⟨notMem_erase _ _,fun l hl => hw l (mem_of_mem_erase hl)⟩
      exact hi' i hii
    · intro s hs hs' hsI l hl
      by_cases hj' : l = j
      · exact hsI l (mem_insert.mpr (.inl hj'))
      exact he s (mem_filter.mp hs).1 hs' (fun i h' => hsI i (mem_insert_of_mem h')) l
        (fun h' => hl (mem_erase.mpr ⟨hj',h'⟩))

theorem extendBasis (T : Finset (ι → K)) (h : A.run ∅ T) (t : ι → K) (ht : t ∈ T) :
    ∃ I : Finset ι, I.card = (A.H t).rank ∧
      ((A.H t).submatrix (Subtype.val : ↥I → ι) (Subtype.val : ↥I → ι)).det ≠ 0 ∧
      ∀ s ∈ T, (∀ i, A.e i ≠ 0 → t i = s i) → (∀ i ∈ I, t i = s i) → t = s := by
  obtain ⟨J,hj,_,he⟩ := h t ht
  obtain ⟨S,_,hj',hs,hi⟩ := exists_linearIndepOn_extension hj (Set.subset_univ _)
  let I := S.toFinset
  have hI : (I : Set ι) = S := Set.coe_toFinset _
  let e := (Subtype.val : ↥I → ι)
  have hli : LinearIndependent K ((A.H t).row ∘ e) := by
    change LinearIndepOn K (A.H t).row (I : Set ι)
    rwa [hI]
  have hsp : Submodule.span K (Set.range ((A.H t).row ∘ e)) =
      Submodule.span K (Set.range (A.H t).row) := by
    unfold e
    rw [Set.range_comp,Subtype.range_coe,hI]
    rw [Set.image_univ] at hs
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr hs)
  refine ⟨I,?_,Pencil.principal_of_basis _ (A.sym t) e hli hsp,?_⟩
  · rw [rank_eq_finrank_span_row,← hsp,finrank_span_eq_card hli,Fintype.card_coe]
  · intro s hs' ha hb
    exact funext fun i => he s hs' ha (fun l hl => hb l (Set.mem_toFinset.mpr (hj' hl))) i
      (notMem_empty _)

end Model
end AlgebraicLifting.CharTwo.Directed
