import LabuteMildnessAndTameGaloisSystems.LmtMinimalSupport
import LabuteMildnessAndTameGaloisSystems.LmtAllClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem tame_transfer {p c m d N : ℕ} [Fact p.Prime] {η : ℝ} (hc : 3 ≤ c)
    (q : Places d → ℕ) (F : FrobeniusWords (Places d))
    (sign : ∀ (G : Type) [Group G] [Finite G], (Places d → G) → G)
    (law : TameKochShafarevichPresentation p q F sign)
    (kw : KroneckerWeberTameLowerBound p)
    (hs : p = 2 → sign (twin p c m d) (inertia p c m) = 1)
    (allowed : Places d → Set (twin p c m d))
    (hm : HigherMasseyTameRealization F (inertia p c m) allowed)
    (localEq : ∀ i, ∀ y ∈ allowed i, y * inertia p c m i * y⁻¹ = inertia p c m i ^ q i)
    (small : ∀ i, ShortWindow N η (q i)) :
    IsPGroup p (twin p c m d) ∧ Group.nilpotencyClass (twin p c m d) = c ∧
    ¬ Semiabelian (twin p c m d) ∧ Realizes (twin p c m d) (Finset.univ.image q) ∧
    (Finset.univ.image q).card = d+2 ∧ p ∉ Finset.univ.image q ∧
    (∀ r ∈ Finset.univ.image q, ShortWindow N η r) ∧
    ∀ T : Finset ℕ, p ∉ T → Realizes (twin p c m d) T → (Finset.univ.image q).card ≤ T.card := by
  have pg := twin_primary p c m d
  have r := (twin_ranks p c m d).2.trans (places_card d).symm
  have e := law.2.2 _ pg _ (twin_generates p c m d) hs (fun i => localEq i _ (hm i))
  obtain ⟨a,b⟩ := exact_support pg r kw law.2.1.1 e
  refine ⟨pg,twin_class p c m d hc,twin_not_semi p c m d hc,a,?_,law.2.1.1,?_,b⟩
  · rw [Finset.card_image_of_injective _ law.1,Finset.card_univ,places_card]
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact small i

end LabuteMildnessAndTameGaloisSystems

end
