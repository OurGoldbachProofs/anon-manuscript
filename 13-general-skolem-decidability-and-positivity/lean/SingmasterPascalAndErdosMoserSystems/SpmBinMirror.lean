module

public import SingmasterPascalAndErdosMoserSystems.SpmBinFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Reflection across the axis of a row. -/
def mirror (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.1 - x.2)

theorem mirror_mirror {x : ℕ × ℕ} (hx : x.2 ≤ x.1) : mirror (mirror x) = x := by
  exact Prod.ext rfl (Nat.sub_sub_self hx)

theorem mem_reflected {t n k : ℕ} (ht : 1 < t) :
    (n, k) ∈ (leftFiber t).image mirror ↔ n.choose k = t ∧ n ≤ 2 * k := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩, h, he⟩
    simp only [mirror, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨eq, le⟩ := (mem_leftFiber ht).mp h
    exact ⟨(Nat.choose_symm (by omega)).trans eq, by omega⟩
  · rintro ⟨h, le⟩
    have hk := Nat.choose_ne_zero_iff.mp (show n.choose k ≠ 0 by omega)
    exact ⟨(n, n - k), (mem_leftFiber ht).mpr
      ⟨(Nat.choose_symm hk).trans h, by omega⟩, Prod.ext rfl (Nat.sub_sub_self hk)⟩

theorem fiber_split {t : ℕ} (ht : 1 < t) :
    leftFiber t ∪ (leftFiber t).image mirror = fiber t := by
  ext ⟨n,k⟩
  rw [Finset.mem_union, mem_leftFiber ht, mem_reflected ht, mem_fiber ht]
  omega

theorem card_reflected {t : ℕ} (ht : 1 < t) :
    ((leftFiber t).image mirror).card = (leftFiber t).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  have bx := left_bounds ht hx
  have by' := left_bounds ht hy
  exact (mirror_mirror (x := x) (by omega)).symm.trans
    ((congrArg mirror e).trans (mirror_mirror (by omega)))

theorem N_le_twice_left {t : ℕ} (ht : 1 < t) : N t ≤ 2 * (leftFiber t).card := by
  have h := Finset.card_union_le (leftFiber t) ((leftFiber t).image mirror)
  rwa [fiber_split ht, card_reflected ht, ← two_mul] at h

end Spm
