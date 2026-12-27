module
public import BooleanFourierAndSunflowers.FamilySimplex
public import BooleanFourierAndSunflowers.FamilyCross

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {n k : ℕ} {A : Finset (Finset (Fin n))} {r : Fin n → ℕ} {x : Fin n}

/-- Split at the least point. Every facet of every avoiding member lies in the link. -/
theorem splitLeast (he : eligible (k+1) A) (hs : shifted r univ A)
    (hx : ∀ y, x ≠ y → r x < r y) :
    Joint r (univ.erase x) k (A.memberSubfamily x) (A.nonMemberSubfamily x) := by
  have hu : onLayer univ (k+1) A := fun s h => mem_powersetCard.mpr ⟨subset_univ _, he.1 h⟩
  refine ⟨hu.link x, hu.avoid x, hs.link x, hs.avoid x, ?_, ?_⟩
  · intro s h₁ t h₂ hd
    obtain ⟨ht, hxt⟩ := mem_nonMemberSubfamily.mp h₂
    obtain ⟨i, hi, hit⟩ := not_disjoint_iff.mp (he.2.1 (mem_memberSubfamily.mp h₁).1 ht)
    exact disjoint_left.mp hd ((mem_insert.mp hi).resolve_left (fun ne => hxt (ne ▸ hit))) hit
  · intro s h
    obtain ⟨t, ht, i, hit, rfl⟩ := mem_shadow_iff.mp h
    obtain ⟨ht', hxt⟩ := mem_nonMemberSubfamily.mp ht
    have hxi : x ≠ i := fun e => hxt (e ▸ hit)
    exact mem_memberSubfamily.mpr
      ⟨hs x (mem_univ x) i (mem_univ i) (hx i hxi) t ht' hxt hit, by simp [hxt]⟩

/-- Hilton–Milner, including the boundary where the numerical bound equals EKR. -/
theorem hiltonMilner (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hu : (A : Set (Finset (Fin n))).Sized k)
    (hi : (A : Set (Finset (Fin n))).Intersecting) (hc : noCentre A) :
    #A ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  obtain ⟨r, F, hr, hle, hf, hs⟩ := shiftNoCentre (A := A) (k := k) ⟨hu, hi, hc⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image univ r hne
  have hl (y) (hne : x ≠ y) : r x < r y := lt_of_le_of_ne (hmin y (mem_univ y))
    (fun he => hne (hr he))
  have hb : (F.nonMemberSubfamily x).Nonempty := by
    obtain ⟨s, hm, hn⟩ := hf.2.2 x
    exact ⟨s, mem_nonMemberSubfamily.mpr ⟨hm, hn⟩⟩
  cases k with
  | zero => omega
  | succ j =>
    have hc : #(univ.erase x) = n-1 := by simp
    have h := (splitLeast hf hs hl).bound hr hb (by rw [hc]; omega)
    rw [card_memberSubfamily_add_card_nonMemberSubfamily, hc,
      show n - 1 - (j+1) = n - j.succ - 1 by omega] at h
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h ⊢
    omega

end BooleanFourierAndSunflowers.Family
