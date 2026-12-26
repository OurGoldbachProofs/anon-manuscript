import TwistCompatibility.Genus2.MumfordV6.ShapeSwap

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open Matrix
local notation "I" => Fin 5

variable {s t : Finset I}

theorem lineup {a b c d f : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbf : b ≠ f)
    (hcd : c ≠ d) (hcf : c ≠ f) (hdf : d ≠ f) :
    ∃ e : Equiv.Perm I, e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d ∧ e 4 = f := by
  let g : I → I := ![a,b,c,d,f]
  have hi : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [g,hab,hac,had,haf,hbc,hbd,hbf,hcd,hcf,hdf,Ne.symm hab,Ne.symm hac,Ne.symm had,
        Ne.symm haf,Ne.symm hbc,Ne.symm hbd,Ne.symm hbf,Ne.symm hcd,Ne.symm hcf,Ne.symm hdf] at h ⊢
  exact ⟨Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem order_two (hs : s.card = 2) :
    ∃ e : Equiv.Perm I, (∀ i : I, i.val < 2 → e i ∈ s) ∧ (∀ i : I, 2 ≤ i.val → e i ∉ s) := by
  have hc : sᶜ.card = 3 := by rw [Finset.card_compl,hs]; rfl
  obtain ⟨a,b,hab,ha⟩ := Finset.card_eq_two.mp hs
  obtain ⟨c,d,f,hcd,hcf,hdf,ht⟩ := Finset.card_eq_three.mp hc
  have hn (x y : I) (hx : x ∈ s) (hy : y ∈ sᶜ) : x ≠ y :=
    fun he => (Finset.mem_compl.mp hy) (he ▸ hx)
  have h1 : a ∈ s := by simp [ha]
  have h2 : b ∈ s := by simp [ha]
  have h3 : c ∈ sᶜ := by simp [ht]
  have h4 : d ∈ sᶜ := by simp [ht]
  have h5 : f ∈ sᶜ := by simp [ht]
  obtain ⟨e,he0,he1,he2,he3,he4⟩ := lineup hab (hn _ _ h1 h3) (hn _ _ h1 h4) (hn _ _ h1 h5)
    (hn _ _ h2 h3) (hn _ _ h2 h4) (hn _ _ h2 h5) hcd hcf hdf
  refine ⟨e,?_,?_⟩
  · intro i
    fin_cases i <;> simp [he0,he1,h1,h2]
  intro i
  fin_cases i <;> simp [he2,he3,he4,Finset.mem_compl.mp h3,Finset.mem_compl.mp h4,
    Finset.mem_compl.mp h5]

theorem order_three (hs : s.card = 3) :
    ∃ e : Equiv.Perm I, (∀ i : I, i.val < 3 → e i ∈ s) ∧ (∀ i : I, 3 ≤ i.val → e i ∉ s) := by
  obtain ⟨e,h₁,h₂⟩ := order_two (s := sᶜ) (by rw [Finset.card_compl,hs]; rfl)
  refine ⟨(Equiv.trans (Equiv.subLeft (4:I)) e),?_,?_⟩
  · intro i hi
    exact not_not.mp (fun h => h₂ _ (by change 2 ≤ ((4:I)-i).val; revert hi; fin_cases i <;> decide)
      (Finset.mem_compl.mpr h))
  intro i hi
  exact Finset.mem_compl.mp (h₁ _ (by change ((4:I)-i).val < 2; revert hi; fin_cases i <;> decide))

theorem order_pairs (hs : s.card = 2) (ht : t.card = 2) (hst : Disjoint s t) :
    ∃ e : Equiv.Perm I, (∀ i : I, i.val < 2 → e i ∈ s) ∧
      (∀ i : I, 2 ≤ i.val → i.val < 4 → e i ∈ t) ∧ e 4 ∉ s ∪ t := by
  have hc : (s ∪ t)ᶜ.card = 1 := by
    rw [Finset.card_compl,Finset.card_union_of_disjoint hst,hs,ht]; rfl
  obtain ⟨a,b,hab,ha⟩ := Finset.card_eq_two.mp hs
  obtain ⟨c,d,hcd,hb⟩ := Finset.card_eq_two.mp ht
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hc
  have hn (x y : I) (hx : x ∈ s) (hy : y ∈ t) : x ≠ y :=
    fun he => Finset.disjoint_left.mp hst hx (he.symm ▸ hy)
  have h1 : a ∈ s := by simp [ha]
  have h2 : b ∈ s := by simp [ha]
  have h3 : c ∈ t := by simp [hb]
  have h4 : d ∈ t := by simp [hb]
  have h5 : f ∉ s ∪ t := Finset.mem_compl.mp (by rw [hf]; exact Finset.mem_singleton_self _)
  have hg (x : I) (hx : x ∈ s ∪ t) : x ≠ f := fun he => h5 (he ▸ hx)
  obtain ⟨e,he0,he1,he2,he3,he4⟩ := lineup hab (hn _ _ h1 h3) (hn _ _ h1 h4)
    (hg _ (Finset.mem_union_left _ h1)) (hn _ _ h2 h3) (hn _ _ h2 h4)
    (hg _ (Finset.mem_union_left _ h2)) hcd (hg _ (Finset.mem_union_right _ h3))
    (hg _ (Finset.mem_union_right _ h4))
  refine ⟨e,?_,?_,he4 ▸ h5⟩
  · intro i
    fin_cases i <;> simp [he0,he1,h1,h2]
  intro i
  fin_cases i <;> simp [he2,he3,h3,h4]

end TwistCompatibility.Genus2.MumfordV6.Tree
