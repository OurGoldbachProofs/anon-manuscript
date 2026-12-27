import FranklUnionClosedEntropy.FucStructural

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

variable {α : Type*} [DecidableEq α]

theorem empty_only (x : α) : degree ({∅} : Finset (Finset α)) x = 0 := by
  simp [degree]

theorem pair_saturation (x : α) : 2 * degree ({∅,{x}} : Finset (Finset α)) x =
    ({∅,{x}} : Finset (Finset α)).card := by
  simp [degree, Finset.filter_insert, Finset.filter_singleton]

theorem erase_upper (F : Finset (Finset α)) (x : α)
    (h : ∀ A ∈ F, A.erase x ∈ F) : 2 * degree F x ≤ F.card := by
  have hcount : degree F x ≤ (F.filter fun A => x ∉ A).card := by
    apply Finset.card_le_card_of_injOn (fun A => A.erase x)
    · exact fun A hA => Finset.mem_filter.mpr ⟨h A (Finset.mem_filter.mp hA).1, by simp⟩
    · intro A ha B hb he
      have ht := congrArg (insert x) he
      simpa only [Finset.insert_erase (Finset.mem_filter.mp ha).2,
        Finset.insert_erase (Finset.mem_filter.mp hb).2] using ht
  have he := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  unfold degree at *
  omega

theorem powerset_saturation (S : Finset α) {x : α} (hx : x ∈ S) :
    2 * degree S.powerset x = S.powerset.card := by
  apply le_antisymm
  · exact erase_upper _ _ (fun A hA => Finset.mem_powerset.mpr
      ((Finset.erase_subset x A).trans (Finset.mem_powerset.mp hA)))
  · exact insertion_half _ _ fun _ hA => Finset.mem_powerset.mpr
      (Finset.insert_subset hx (Finset.mem_powerset.mp hA))

theorem upper_family_half (S : Finset α) (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A ⊆ S) (hup : ∀ A ∈ F, ∀ B, A ⊆ B → B ⊆ S → B ∈ F)
    {x : α} (hx : x ∈ S) : F.card ≤ 2 * degree F x :=
  insertion_half F x fun A ha => hup A ha _ (Finset.subset_insert x A)
    (Finset.insert_subset hx (hsub A ha))

theorem dense_ground_half (S : Finset α) (F : Finset (Finset α)) (hne : S.Nonempty)
    (hsub : ∀ A ∈ F, A ⊆ S) (hd : F.card * S.card ≤ 2 * ∑ A ∈ F, A.card) :
    ∃ x ∈ S, F.card ≤ 2 * degree F x := by
  apply density_half hne
  have h : ∑ A ∈ F, (S ∩ A).card = ∑ A ∈ F, A.card :=
    Finset.sum_congr rfl fun A ha => by rw [Finset.inter_eq_right.mpr (hsub A ha)]
  rwa [h]

end FranklUnionClosedEntropy
