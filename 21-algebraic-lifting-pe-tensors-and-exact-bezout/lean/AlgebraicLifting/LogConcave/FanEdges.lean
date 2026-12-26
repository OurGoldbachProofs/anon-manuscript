import AlgebraicLifting.LogConcave.FanSignature

/-! Strict increase for incident facets and vanishing outside the facet adjacency graph. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

open MeasureTheory MixedVolume Facet

theorem strict_volume {P Q : Shape n} (hp : Body P) (hq : Body Q) (hv : 0 < volume.real Q)
    (hs : P ⊆ Q) (hn : ¬ Q ⊆ P) : volume.real P < volume.real Q := by
  have hi : (interior Q).Nonempty := by
    by_contra he
    have hz := hq.convex.addHaar_frontier volume
    rw [hq.compact.isClosed.frontier_eq,Set.not_nonempty_iff_eq_empty.mp he,Set.sdiff_empty] at hz
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hv
    exact hv.false
  have ht : (interior Q \ P).Nonempty := by
    apply Set.sdiff_nonempty.mpr
    intro he
    have hz := closure_minimal he hp.compact.isClosed
    rw [hq.convex.closure_interior_eq_closure_of_nonempty_interior hi] at hz
    exact hn (subset_closure.trans hz)
  have ha : 0 < volume (Q \ P) :=
    ((isOpen_interior.sdiff hp.compact.isClosed).measure_pos volume ht).trans_le
      (measure_mono (Set.sdiff_subset_sdiff_left interior_subset))
  have hr : 0 < volume.real (Q \ P) :=
    ENNReal.toReal_pos ha.ne' (measure_ne_top_of_subset Set.sdiff_subset hq.compact.measure_ne_top)
  rw [measureReal_sdiff hs hp.compact.measurableSet hq.compact.measure_ne_top] at hr
  exact sub_pos.mp hr

theorem strict_mixed_area {P Q : Shape 2} (p : Body P) (q : Body Q) (hv : 0 < volume.real P)
    (h : volume.real P < volume.real Q) : mixedVolume ![P,P] < mixedVolume ![Q,P] := by
  have he (X Y : Shape 2) : form 0 1 P X Y = mixedVolume ![X,Y] := by
    unfold form pair
    apply congrArg mixedVolume
    funext i
    fin_cases i <;> rfl
  have hd (U : Shape 2) (hu : Body U) : mixedVolume ![U,U] = 2 * volume.real U := by
    have heq : ![U,U] = (fun _ => U) := by funext i; fin_cases i <;> rfl
    rw [heq,mixedVolume_unmixed _ hu.convex hu.ne]
    norm_num [Nat.factorial]
  have hb := form_support (show (0 : Fin 2) ≠ 1 by decide) p q
  rw [he,he,he] at hb
  have hn : 0 ≤ mixedVolume ![Q,P] := mixed_nonneg _ (by
    intro i
    fin_cases i
    · exact q
    exact p)
  apply lt_of_pow_lt_pow_left₀ 2 hn
  apply lt_of_lt_of_le _ hb
  rw [hd P p,hd Q q,sq]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

variable [Fintype ρ] [DecidableEq ρ] {D : Chamber 2 ρ} {r : ρ → ℝ}
  {i j : ρ} {t : ℝ} {e : FacetCoordinates 2}

def meet (D : Chamber 2 ρ) (r : ρ → ℝ) (i j : ρ) :=
  ∃ x ∈ D.K r, D.L i x = r i ∧ D.L j x = r j

theorem face_growth (he : ∀ a b, D.L i (e (a,b)) = a) (hr : r ∈ D.C)
    (hij : i ≠ j) (ht : 0 < t) (hm : move r j t ∈ D.C) :
    ¬ face D e i (move r j t) ⊆ face D e i r ↔ meet D r i j := by
  constructor
  · intro hn
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hn
    rw [face,Set.mem_ofPred_eq,move_other hij] at hz
    have hgt : r j < D.L j (e (r i,z)) := by
      by_contra! h
      apply hz'
      intro k
      by_cases hkj : k = j
      · exact hkj ▸ h
      exact (hz k).trans_eq (move_other hkj _ _)
    obtain ⟨y,hy⟩ := (Facet.body he hr).1.ne
    have hy' : y ∈ face D e i (move r j t) := by
      rw [face,Set.mem_ofPred_eq,move_other hij]
      exact move_mono D _ j ht.le hy
    have hc : Continuous (fun w => D.L j (e (r i,w))) :=
      (D.L j).continuous_of_finiteDimensional.comp
        (e.toLinearMap.continuous_of_finiteDimensional.comp
          (continuous_const.prodMk continuous_id))
    obtain ⟨u,hu,hu'⟩ :=
      (Facet.convex hm i e).isPreconnected.intermediate_value hy'
        (b := z) (by rw [face,Set.mem_ofPred_eq,move_other hij]; exact hz)
          hc.continuousOn (show r j ∈ Set.Icc _ _ from ⟨hy j,hgt.le⟩)
    rw [face,Set.mem_ofPred_eq,move_other hij] at hu
    refine ⟨e (r i,u),fun k => ?_,he _ _,hu'⟩
    by_cases hkj : k = j
    · exact hkj ▸ hu'.le
    exact (hu k).trans_eq (move_other hkj _ _)
  rintro ⟨x,hx,hi,hj⟩ hn
  obtain ⟨y,hy,_,ha⟩ := strong_isomorphism hr hm hx
  have hi' : D.L i y = move r j t i := (show i ∈ active D.L (move r j t) y by rw [← ha]; exact hi)
  have hj' : D.L j y = move r j t j := (show j ∈ active D.L (move r j t) y by rw [← ha]; exact hj)
  have hu : (e.symm y).2 ∈ face D e i (move r j t) := by
    rw [face,Set.mem_ofPred_eq,coordinates_of he hi']
    exact hy
  have hv := hn hu j
  rw [move_other hij] at hi'
  rw [coordinates_of he hi',hj',move_self] at hv
  exact (lt_add_of_pos_right _ ht).not_ge hv


theorem areaMatrix_adjacent {E : ρ → FacetCoordinates 2}
    (he : ∀ l a b, D.L l (E l (a,b)) = a) (hr : r ∈ D.C)
    (ht : 0 < t) (hm : ∀ l, move r l t ∈ D.C) (hij : i ≠ j) :
    0 < areaMatrix D E r t i j ↔ meet D r i j := by
  rw [← (areaMatrix_symm he hr ht hm).apply i j]
  have hs : face D (E i) i r ⊆ face D (E i) i (move r j t) := by
    intro w hw
    rw [face,Set.mem_ofPred_eq,move_other hij]
    exact move_mono D _ j ht.le hw
  rw [← face_growth (he i) hr hij ht (hm j)]
  constructor
  · intro h ha
    have heq := Set.Subset.antisymm ha hs
    simp [areaMatrix,areaVector,heq] at h
  intro hn
  obtain ⟨hp,hp'⟩ := Facet.body (he i) hr
  obtain ⟨hq,hq'⟩ := Facet.body (he i) (hm j)
  exact div_pos (sub_pos.mpr (mul_lt_mul_of_pos_left
    (strict_mixed_area hp hq hp' (strict_volume hp hq hq' hs hn)) (facetFactor_pos _))) ht

theorem support_matrix_graph (hr : r ∈ D.C) :
    ∃ A, SupportMatrix D r A ∧ ∀ i j, i ≠ j → (0 < A i j ↔ meet D r i j) := by
  choose E he using fun i => exists_facetCoordinates (D.L i) (D.nonzero ⟨r,hr⟩ i)
  obtain ⟨t,ht,hm⟩ := move_all hr
  exact ⟨areaMatrix D E r t,⟨areaMatrix_symm he hr ht hm,areaMatrix_offdiag he hr ht hm,
    fun _ hh _ hk => areaMatrix_represents he hr ht hm hh hk⟩,
    fun _ _ hij => areaMatrix_adjacent he hr ht hm hij⟩

end AlgebraicLifting.LogConcave.Fan
