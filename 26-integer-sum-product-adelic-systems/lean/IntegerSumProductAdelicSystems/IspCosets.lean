import IntegerSumProductAdelicSystems.IspModernInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def sumUnits {F : Type} [Field F] (z : Fˣ × Fˣ) : F := z.1.val + z.2.val

def normalizePair {F : Type} [Field F] (i z : Fˣ × Fˣ) : Fˣ × Fˣ :=
  (z.1 / i.1, z.2 / i.2)

theorem unit_union_bound {F : Type} [Field F] [DecidableEq F]
    (A B : Finset Fˣ) (G : Subgroup Fˣ) (C : ℕ) (he : UnitEquationBound F G C)
    (f : Fˣ → Fˣ) (hf : ∀ x ∈ A, f x ∈ B ∧ x / f x ∈ G) :
    A.card ^ 2 ≤ A.card + C * (((A ×ˢ A).image sumUnits).card * B.card ^ 2) := by
  let S := A ×ˢ A
  let Z := S.filter fun z => sumUnits z = 0
  let T := S.filter fun z => sumUnits z ≠ 0
  have hz : Z.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z h
      exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    intro x hx y hy h
    have hxy := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    change x.1 = y.1 at h
    unfold sumUnits at hxy
    rw [h] at hxy
    exact Prod.ext h (Units.ext (add_left_cancel hxy))
  let encode := fun z : Fˣ × Fˣ => (sumUnits z, f z.1, f z.2)
  have ht : T.card ≤ C * ((S.image sumUnits).card * B.card ^ 2) := by
    rw [sq, ← Finset.card_product, ← Finset.card_product]
    apply Finset.card_le_mul_card_image_of_maps_to (f := encode)
    · intro z hz'
      have hm := (Finset.mem_filter.mp hz').1
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hm,
        Finset.mem_product.mpr ⟨(hf _ hx).1,(hf _ hy).1⟩⟩
    rintro ⟨s,i⟩ _
    let R := T.filter fun z => encode z = (s,i)
    by_cases h : R.Nonempty
    · obtain ⟨z,hz'⟩ := h
      have e : sumUnits z = s := congrArg Prod.fst (Finset.mem_filter.mp hz').2
      have hs : s ≠ 0 := e ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2
      have hi : Function.Injective (normalizePair i) := by
        intro x y hxy
        have e₁ : x.1 / i.1 = y.1 / i.1 := congrArg Prod.fst hxy
        have e₂ : x.2 / i.2 = y.2 / i.2 := congrArg Prod.snd hxy
        exact Prod.ext (div_left_inj.mp e₁) (div_left_inj.mp e₂)
      change R.card ≤ C
      rw [← Finset.card_image_of_injective R hi]
      apply he (i.1.val / s) (i.2.val / s) (div_ne_zero i.1.ne_zero hs) (div_ne_zero i.2.ne_zero hs)
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ht',hew⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw₁,hw₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht').1
      have es : sumUnits w = s := congrArg Prod.fst hew
      have ei : (f w.1, f w.2) = i := congrArg Prod.snd hew
      subst i
      refine ⟨(hf _ hw₁).2, (hf _ hw₂).2, ?_⟩
      simp only [normalizePair, Units.val_div_eq_div_val]
      have h₁ := (f w.1).ne_zero
      have h₂ := (f w.2).ne_zero
      unfold sumUnits at es
      field_simp
      linear_combination es
    · change R.card ≤ C
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : Z.card + T.card = A.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    exact Finset.card_filter_add_card_filter_not (fun z => sumUnits z = 0)
  exact hpart.symm.le.trans (Nat.add_le_add hz ht)

end IntegerSumProductAdelicSystems
