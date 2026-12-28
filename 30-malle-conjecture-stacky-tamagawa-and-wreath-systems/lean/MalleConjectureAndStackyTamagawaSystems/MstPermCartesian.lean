import MalleConjectureAndStackyTamagawaSystems.MstPermMinimum
import MalleConjectureAndStackyTamagawaSystems.MstPermProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*}

/-- Cartesian product action as a permutation subgroup. -/
def prodPermGroup (A : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) :
    Subgroup (Equiv.Perm (α × β)) where
  carrier := {u | ∃ g ∈ A, ∃ h ∈ H, Equiv.prodCongr g h = u}
  one_mem' := ⟨1, A.one_mem, 1, H.one_mem, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, rfl⟩ ⟨g', hg', h', hh', rfl⟩
    exact ⟨_, A.mul_mem hg hg', _, H.mul_mem hh hh', Equiv.Perm.ext fun _ => rfl⟩
  inv_mem' := by
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact ⟨_, A.inv_mem hg, _, H.inv_mem hh, Equiv.Perm.ext fun _ => rfl⟩

variable [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)} {d e : ℕ}

theorem IsPermMinimum.cartesian (ha : IsPermMinimum A d) (hh : IsPermMinimum H e) :
    IsPermMinimum (prodPermGroup A H) (min (Fintype.card β * d) (Fintype.card α * e)) := by
  constructor
  · obtain ⟨g, hg, hg', rfl⟩ := ha.attained
    obtain ⟨h, hk, hk', rfl⟩ := hh.attained
    have hl := permIndex_prod_one (β := β) g
    have hr := (permIndex_prod_swap (1 : Equiv.Perm α) h).trans (permIndex_prod_one h)
    rcases le_total (Fintype.card β * permIndex g) (Fintype.card α * permIndex h) with he | he
    · refine ⟨_, ⟨g, hg, 1, H.one_mem, rfl⟩, (permIndex_pos_iff _).mp ?_,
        hl.trans (min_eq_left he).symm⟩
      rw [hl]
      exact Nat.mul_pos Fintype.card_pos (permIndex_pos hg')
    · refine ⟨_, ⟨1, A.one_mem, h, hk, rfl⟩, (permIndex_pos_iff _).mp ?_,
        hr.trans (min_eq_right he).symm⟩
      rw [hr]
      exact Nat.mul_pos Fintype.card_pos (permIndex_pos hk')
  · rintro _ ⟨g, hg, h, hk, rfl⟩ hn
    by_cases he : g = 1
    · have hn' : h ≠ 1 := by
        rintro rfl
        subst g
        exact hn rfl
      exact (min_le_right _ _).trans ((Nat.mul_le_mul_left _ (hh.lower _ hk hn')).trans
        (permIndex_prod_lower_right g h))
    · exact (min_le_left _ _).trans ((Nat.mul_le_mul_left _ (ha.lower _ hg he)).trans
        (permIndex_prod_lower_left g h))

end MalleConjectureAndStackyTamagawaSystems
