import AlgebraicLifting.Resultants.Complement

/-! A block triangular argument for the correction factors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open Matrix MvPolynomial Finset
variable {d : Fin 3 → ℕ} {R : Type*} [CommRing R]

theorem det_agree_blocks {ι : Type} [DecidableEq ι] [Fintype ι] (b : ι → Prop)
    (A B : Matrix ι ι R) (h₁ : ∀ i j, b i → ¬b j → A i j = 0 ∧ B i j = 0)
    (h₂ : ∀ i j, (b i ↔ b j) → A i j = B i j) : A.det = B.det := by
  classical
  rw [det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases h : ∀ j, b (σ j) → b j
  · let S := univ.filter fun i => ¬b i
    have hsub : S.image σ ⊆ S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,mt (h i) (mem_filter.mp hi).2⟩
    have he := eq_of_subset_of_card_le hsub (card_image_of_injective S σ.injective).ge
    apply prod_congr rfl
    intro j _
    refine h₂ _ _ ⟨h j, fun hb => ?_⟩
    by_contra hn
    have hh : σ j ∈ S.image σ := he.symm ▸ mem_filter.mpr ⟨mem_univ _,hn⟩
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hh
    exact (mem_filter.mp hi).2 (σ.injective hi' ▸ hb)
  push Not at h
  obtain ⟨j,hb,hb'⟩ := h
  obtain ⟨hA,hB⟩ := h₁ _ _ hb hb'
  exact (prod_eq_zero (f := fun i => A (σ i) i) (mem_univ j) hA).trans
    (prod_eq_zero (f := fun i => B (σ i) i) (mem_univ j) hB).symm

def outerPair (k : Fin 3) : Relations d → Prop
  | .inl _ => k = 2
  | .inr (.inl _) => k = 1
  | .inr (.inr _) => k = 0

set_option maxHeartbeats 1000000 in
theorem omit_block (k : Fin 3) {f g : Fin 3 → Form R} (he : ∀ i, i ≠ k → f i = g i) :
    (correction d k f).det = (correction d k g).det := by
  apply det_agree_blocks (fun s => ¬ outerPair k s)
  · intro s t
    rw [correction_apply,correction_apply]
    fin_cases k <;> rcases s with s|(s|s) <;> rcases t with t|(t|t) <;>
      simp [outerPair,marker,koszul]
  · intro s t
    rw [correction_apply,correction_apply]
    fin_cases k <;> rcases s with s|(s|s) <;> rcases t with t|(t|t) <;>
      simp [outerPair,marker,koszul] <;> first | rw [he 0 (by decide)] | rw [he 1 (by decide)] | rw [he 2 (by decide)]


end AlgebraicLifting.Resultants
