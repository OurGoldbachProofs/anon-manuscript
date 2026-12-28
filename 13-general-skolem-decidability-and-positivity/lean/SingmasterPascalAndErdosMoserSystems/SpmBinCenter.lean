module

public import SingmasterPascalAndErdosMoserSystems.SpmBinMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

def axis (t : ℕ) := leftFiber t ∩ (leftFiber t).image mirror

theorem mem_axis {t n k : ℕ} (ht : 1 < t) :
    (n, k) ∈ axis t ↔ n = 2 * k ∧ Nat.centralBinom k = t := by
  rw [axis, Finset.mem_inter, mem_leftFiber ht, mem_reflected ht,
    Nat.centralBinom_eq_two_mul_choose]
  constructor
  · rintro ⟨⟨h, l⟩, _, r⟩
    have e : n = 2 * k := by omega
    exact ⟨e, e ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨h, le_rfl⟩, h, le_rfl⟩

theorem axis_at_most_one {t : ℕ} (ht : 1 < t) : (axis t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨n,k⟩ hx ⟨m,l⟩ hy
  obtain ⟨rfl, a⟩ := (mem_axis ht).mp hx
  obtain ⟨rfl, b⟩ := (mem_axis ht).mp hy
  rw [Nat.centralBinom_strictMono.injective (a.trans b.symm)]

theorem N_axis {t : ℕ} (ht : 1 < t) :
    N t + (axis t).card = 2 * (leftFiber t).card := by
  have h := Finset.card_union_add_card_inter (leftFiber t) ((leftFiber t).image mirror)
  rw [fiber_split ht, card_reflected ht, ← two_mul] at h
  exact h

theorem odd_iff_central {t : ℕ} (ht : 1 < t) :
    Odd (N t) ↔ ∃ k, Nat.centralBinom k = t := by
  have h := N_axis ht
  have c := axis_at_most_one ht
  constructor
  · rintro ⟨n, he⟩
    obtain ⟨⟨m,k⟩,mem⟩ := Finset.card_pos.mp (show 0 < (axis t).card by omega)
    exact ⟨k, ((mem_axis ht).mp mem).2⟩
  · rintro ⟨k,hk⟩
    have := Finset.card_pos.mpr (show (axis t).Nonempty from
      ⟨(2 * k,k),(mem_axis ht).mpr ⟨rfl,hk⟩⟩)
    exact ⟨(leftFiber t).card - 1, by omega⟩

end Spm
