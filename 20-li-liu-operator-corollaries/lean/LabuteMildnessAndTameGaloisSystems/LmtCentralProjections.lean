import Mathlib.GroupTheory.Nilpotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G H : Type} [Group G] [Group H]

theorem project_central (f : G →* H) {n c : ℕ} (hn : n ≤ c)
    (hh : (⊤ : Subgroup H).lowerCentralSeries n = ⊥)
    {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries c) : f x = 1 := by
  have h : f x ∈ ((⊤ : Subgroup G).lowerCentralSeries c).map f := ⟨x,hx,rfl⟩
  rw [Subgroup.map_lowerCentralSeries] at h
  have h₁ := Subgroup.lowerCentralSeries_mono c (show (⊤ : Subgroup G).map f ≤ ⊤ from le_top) h
  have h₂ := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup H) hn h₁
  rw [hh] at h₂
  exact Subgroup.mem_bot.mp h₂

theorem abelian_depth (A : Type) [CommGroup A] :
    (⊤ : Subgroup A).lowerCentralSeries 1 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  exact fun x _ y _ => Subgroup.mem_bot.mpr
    (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y))

end LabuteMildnessAndTameGaloisSystems

end
