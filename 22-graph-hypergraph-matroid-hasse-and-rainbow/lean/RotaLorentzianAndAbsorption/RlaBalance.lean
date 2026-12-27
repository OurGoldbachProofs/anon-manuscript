import RotaLorentzianAndAbsorption.RlaTight
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E J K : Type} [DecidableEq E] [Fintype E] [DecidableEq J] [DecidableEq K]

noncomputable def parts (x : E → ℚ) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ¬ Whole (x e)

omit [DecidableEq E] in
theorem partMem (x : E → ℚ) (e : E) : e ∈ parts x ↔ ¬ Whole (x e) := by
  classical
  simp [parts]

def fibre (f : E → J) (j : J) : Finset E := Finset.univ.filter fun e => f e = j

omit [Fintype E] [DecidableEq E] in
theorem wholeSum (x : E → ℚ) (S : Finset E) (hx : ∀ e ∈ S, Whole (x e)) :
    Whole (∑ e ∈ S, x e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u,hu⟩ := hx a (by simp)
    obtain ⟨v,hv⟩ := ih fun e he => hx e (Finset.mem_insert_of_mem he)
    exact ⟨u+v,by rw [Int.cast_add,hu,hv,Finset.sum_insert ha]⟩

theorem halfCount (x : E → ℚ) (f : E → J)
    (h : ∀ e, Whole (∑ y ∈ fibre f (f e), x y)) :
    2 * ((parts x).image f).card ≤ (parts x).card := by
  refine Finset.mul_card_image_le_card_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) 2 ?_
  intro j hj
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
  by_contra! hlt
  have hem : e ∈ fibre f (f e) := by simp [fibre]
  have hall : ∀ b ∈ (fibre f (f e)).erase e, Whole (x b) := by
    intro b hb
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    by_contra hn
    have hbig : 1 < ((parts x).filter fun a => f a = f e).card :=
      Finset.one_lt_card.mpr ⟨b,Finset.mem_filter.mpr ⟨(partMem x _).mpr hn,
        (Finset.mem_filter.mp hm).2⟩,e,by simp [he],hne⟩
    omega
  obtain ⟨u,hu⟩ := h e
  obtain ⟨v,hv⟩ := wholeSum x _ hall
  apply (partMem x e).mp he
  exact ⟨u-v,by rw [Int.cast_sub,hu,hv,← Finset.sum_erase_add _ x hem]; ring⟩

omit [DecidableEq E] in
theorem kernelVector {L : Type} [Fintype L] (T : L → Finset E)
    (h : Fintype.card L < Fintype.card E) :
    ∃ d : E → ℚ, d ≠ 0 ∧ ∀ k, ∑ e ∈ T k, d e = 0 := by
  let F : (E → ℚ) →ₗ[ℚ] (L → ℚ) :=
    { toFun := fun v j => ∑ e ∈ T j, v e
      map_add' := by intro u v; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intro u v; ext; simp [Finset.mul_sum] }
  have hn : ¬ Function.Injective F := by
    intro hf
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_pi, Module.finrank_pi] at this
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hne⟩ := hn
  refine ⟨a-b, sub_ne_zero.mpr hne, fun k => ?_⟩
  change F (a-b) k = 0
  rw [map_sub,he,sub_self]
  rfl

omit [DecidableEq E] in
theorem fibreTotal (D : Finset E) (d : E → ℚ) (hd : ∀ e, e ∉ D → d e = 0)
    (f : E → J) : ∑ j ∈ D.image f, ∑ e ∈ fibre f j, d e = ∑ e, d e := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun e _ he => hd e he),
    ← Finset.sum_fiberwise_of_maps_to (t := D.image f)
      (fun e (he : e ∈ D) => Finset.mem_image_of_mem f he) d]
  refine Finset.sum_congr rfl ?_
  intro j _
  symm
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ D))
  intro e he hn
  exact hd e fun h => hn (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp he).2⟩)

theorem balance (x : E → ℚ) (f : E → J) (g : E → K)
    (hf : ∀ e, Whole (∑ y ∈ fibre f (f e), x y))
    (hg : ∀ e, Whole (∑ y ∈ fibre g (g e), x y)) (hne : (parts x).Nonempty) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ j, ∑ e ∈ fibre f j, d e = 0) ∧
      ∀ k, ∑ e ∈ fibre g k, d e = 0 := by
  let D := parts x
  let R := D.image f
  let S := D.image g
  obtain ⟨k,hk⟩ := hne.image g
  let T : (↥(Dᶜ) ⊕ ↥R ⊕ ↥(S.erase k)) → Finset E :=
    Sum.elim (fun a => {a.val}) (Sum.elim (fun j => fibre f j.val) (fun j => fibre g j.val))
  have hsmall : Fintype.card (↥(Dᶜ) ⊕ ↥R ⊕ ↥(S.erase k)) < Fintype.card E := by
    simp only [Fintype.card_sum, Fintype.card_coe, Finset.card_compl]
    have hr : 2 * R.card ≤ D.card := halfCount x f hf
    have hs : 2 * S.card ≤ D.card := halfCount x g hg
    have he : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hk
    have := Finset.card_le_univ D
    omega
  obtain ⟨d,hd,h⟩ := kernelVector T hsmall
  have hz : ∀ e, e ∉ D → d e = 0 := fun e he => by
    simpa [T] using h (.inl ⟨e,Finset.mem_compl.mpr he⟩)
  have hl : ∀ j, ∑ e ∈ fibre f j, d e = 0 := by
    intro j
    by_cases hj : j ∈ R
    · exact h (.inr (.inl ⟨j,hj⟩))
    exact Finset.sum_eq_zero fun e he => hz e fun hem =>
      hj (Finset.mem_image.mpr ⟨e,hem,(Finset.mem_filter.mp he).2⟩)
  refine ⟨d,hd,hl, fun j => ?_⟩
  have hne' : ∀ l ∈ S.erase k, ∑ e ∈ fibre g l, d e = 0 :=
    fun l h₁ => h (.inr (.inr ⟨l,h₁⟩))
  by_cases hj : j ∈ S
  · by_cases he : j = k
    · subst j
      have ht : ∑ l ∈ S, ∑ e ∈ fibre g l, d e = 0 := by
        rw [fibreTotal D d hz g, ← fibreTotal D d hz f]
        exact Finset.sum_eq_zero fun j _ => hl j
      rw [← Finset.sum_erase_add S _ hk, Finset.sum_eq_zero hne',zero_add] at ht
      exact ht
    exact hne' j (Finset.mem_erase.mpr ⟨he,hj⟩)
  exact Finset.sum_eq_zero fun e he => hz e fun hem =>
    hj (Finset.mem_image.mpr ⟨e,hem,(Finset.mem_filter.mp he).2⟩)

end RotaLorentzianAndAbsorption
