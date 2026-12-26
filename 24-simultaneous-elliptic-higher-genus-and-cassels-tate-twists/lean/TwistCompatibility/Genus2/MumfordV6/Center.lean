import TwistCompatibility.Genus2.MumfordV6.PairDisk
import TwistCompatibility.Genus2.MumfordV6.Shape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
open scoped Classical
local notation "F" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}

def neutral (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : Submodule F Five where
  carrier := {v | v 0 = v 1 ∧ (back r d = 0 → (v 0).1 = 0)}
  zero_mem' := ⟨rfl,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,hc⟩ ⟨hb,hd⟩
    exact ⟨congrArg₂ (· + ·) ha hb,fun e => by
      change (a 0).1+(b 0).1 = 0
      rw [hc e,hd e,add_zero]⟩
  smul_mem' := by
    rintro t a ⟨ha,hc⟩
    exact ⟨congrArg (t • ·) ha, fun e => by
      change t • (a 0).1 = 0
      rw [hc e,smul_zero]⟩

def core (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : Submodule F Five := image r d ⊓ neutral r d

def forget : core r d →ₗ[F] (SC × SC) where
  toFun z := (z.val 2,z.val 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_two_of_three (S : Submodule F (SC × SC)) (h : 3 ≤ (S : Set (SC × SC)).ncard) :
    2 ≤ finrank F S := by
  rw [← Nat.card_coe_set_eq] at h
  change 3 ≤ Nat.card S at h
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_eq_fintype_card (α := F),ZMod.card] at h
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F S ≤ 1 by omega)
  omega

theorem one_rank (hu : ∃ a : SC, a ≠ 0 ∧ (back r d = 0 → a.1 = 0) ∧
    ![a,a,0,0,0] ∈ image r d) (ht : core r d < image r d)
    (hf : 3 ≤ ((LinearMap.range (forget (r := r) (d := d))) : Set (SC × SC)).ncard) :
    4 ≤ finrank F (image r d) := by
  obtain ⟨a,hne,ha,h⟩ := hu
  let f := forget (r := r) (d := d)
  let v : core r d := ⟨![a,a,0,0,0],h,rfl,ha⟩
  have hm : v ∈ LinearMap.ker f := LinearMap.mem_ker.mpr rfl
  have hk : (⊥ : Submodule F (core r d)) < LinearMap.ker f := by
    refine lt_of_le_of_ne bot_le fun he => ?_
    rw [← he,Submodule.mem_bot] at hm
    exact hne (congrArg (fun z : core r d => z.val 0) hm)
  have hk' := Submodule.finrank_lt_finrank_of_lt hk
  rw [finrank_bot] at hk'
  have hn := Submodule.finrank_lt_finrank_of_lt ht
  have hd := f.finrank_range_add_finrank_ker
  have hf' := rank_two_of_three (LinearMap.range f) hf
  exact (Nat.succ_le_succ ((Nat.add_le_add hf' hk').trans_eq hd)).trans hn

theorem at_center {R : ℝ}
    (hs : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r j‖ = R)
    (j : Fin 5) (hj : 2 ≤ j.val) : (back r d).1 = (far r d j).1 := by
  have ht (i : Fin 5) (hi : 2 ≤ i.val) : (far r d i).1 = (far r d j).1 :=
    congrArg ((cl d).1 + ·) (parity_same ((hs i hi).trans (hs j hj).symm))
  rw [back,Prod.fst_add,Prod.fst_add,ht 2 (by decide),ht 3 (by decide),ht 4 (by decide),
    CharTwo.add_self_eq_zero,zero_add]

end TwistCompatibility.Genus2.MumfordV6.Tree
