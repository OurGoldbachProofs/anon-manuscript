import AlgebraicLifting.Core.GenericSystem
import AlgebraicLifting.Core.CoordinateField
import AlgebraicLifting.Resultants.ResultantCriterion

/-! # Three generic combinations on a projective plane

At a normalized point only two coordinates are free. If an original form
does not vanish, each of three generic rows recovers one of its coefficients.
This would put the independent coefficients in a field with too few generators. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

open IntermediateField
variable {K E I : Type} [Field K] [Field E] [Algebra K E]

theorem independent_generator_bound {J A : Type} [Fintype J] [Fintype A]
    (u : J → E) (hu : AlgebraicIndependent K u) (v : A → E)
    (h : ∀ j, u j ∈ adjoin K (Set.range v)) : Fintype.card J ≤ Fintype.card A := by
  let T := adjoin K (Set.range v)
  let a : J → T := fun j => ⟨u j,h j⟩
  have ha : AlgebraicIndependent K a := AlgebraicIndependent.of_comp T.val hu
  have hb := ha.cardinalMk_le_trdeg.trans (Core.generated_trdeg_le
    (Core.coords K v) (Core.coords_generate K v))
  rw [Cardinal.mk_fintype] at hb
  exact Nat.cast_le.mp hb

theorem recover_all_forms [Fintype I] (f : I → Form K) (c : Fin 3 × I → E)
    (hc : AlgebraicIndependent K c) {y : Fin 3 → E} {k : Fin 3} (hk : y k = 1)
    (he : ∀ i : Fin 3, ∑ j, c (i,j) * aeval y (f j) = 0) :
    ∀ j, aeval y (f j) = 0 := by
  classical
  intro j
  by_contra hj
  let A := {i : Fin 3 // i ≠ k} ⊕ (Fin 3 × {l : I // l ≠ j})
  let v : A → E := Sum.elim (fun i => y i.val) (fun z => c (z.1,z.2.val))
  let T := adjoin K (Set.range v)
  have hgen : adjoin K (Set.range y) ≤ T := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = k
    · rw [hi,hk]
      exact T.one_mem
    exact subset_adjoin K (Set.range v) (Set.mem_range_self (f := v) (.inl ⟨i,hi⟩))
  have hfree (i : Fin 3) (l : I) (hl : l ≠ j) : c (i,l) ∈ T :=
    subset_adjoin K (Set.range v) (Set.mem_range_self (f := v) (.inr (i,⟨l,hl⟩)))
  have hall (z : Fin 3 × I) : c z ∈ T := by
    obtain ⟨i,l⟩ := z
    by_cases hl : l = j
    · subst l
      exact Core.recover_row T (fun a => aeval y (f a)) (fun a => c (i,a)) j hj
        (fun a => hgen (Core.value_mem_coordinates _ _)) (hfree i) (he i)
    exact hfree i l hl
  have hle := independent_generator_bound c hc v hall
  have h1 : Fintype.card {i : Fin 3 // i ≠ k} = 2 := by
    rw [Fintype.card_subtype_compl (fun i => i = k)]
    simp
  have h2 : Fintype.card {l : I // l ≠ j} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun l => l = j)]
    simp
  simp only [A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,h1,h2] at hle
  have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  omega

/-- A normalized extension-field point specializes over the algebraically
closed ground field while its chosen coordinate remains one. -/
theorem descend_normalized [IsAlgClosed K] {y : Fin 3 → E} {k : Fin 3} (hk : y k = 1)
    {f : I → Form K} (hf : ∀ i, aeval y (f i) = 0) :
    ∃ x : Fin 3 → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  obtain ⟨M,hM,hs⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval (R := K) y))
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hz (p : Form K) (hp : aeval y p = 0) : eval x p = 0 := by
    rw [← aeval_eq_eval, ← mem_vanishingIdeal_singleton_iff, ← hx]
    exact hs hp
  refine ⟨x,?_,fun i => hz _ (hf i)⟩
  have hu := hz (X k - 1) (by simp [hk])
  intro he
  simp [he] at hu

end AlgebraicLifting.Resultants
