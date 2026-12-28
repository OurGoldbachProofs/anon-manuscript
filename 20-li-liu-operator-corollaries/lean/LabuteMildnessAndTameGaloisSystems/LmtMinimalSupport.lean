import LabuteMildnessAndTameGaloisSystems.LmtInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem exact_support {I G : Type} [Fintype I] [Group G] [Finite G]
    {p : ℕ} {q : I → ℕ} (pg : IsPGroup p G)
    (rank : Group.rank (Group.Abelianization G) = Fintype.card I)
    (kw : KroneckerWeberTameLowerBound p) (away : p ∉ Finset.univ.image q)
    (e : ∃ S ⊆ Finset.univ.image q, Realizes G S) :
    Realizes G (Finset.univ.image q) ∧
      ∀ T : Finset ℕ, p ∉ T → Realizes G T → (Finset.univ.image q).card ≤ T.card := by
  obtain ⟨S,hS,h⟩ := e
  have bound : (Finset.univ.image q).card ≤ Group.rank (Group.Abelianization G) := by
    rw [rank]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  have lower := kw G pg S (fun hp => away (hS hp)) h
  have eq := Finset.eq_of_subset_of_card_le hS (bound.trans lower)
  exact ⟨eq ▸ h,fun T a k => bound.trans (kw G pg T a k)⟩

end LabuteMildnessAndTameGaloisSystems

end
