import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Proportion
open LinearMap Module Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2
variable {H J : Type} [AddCommGroup H] [Module k H] (R : Submodule k H)
  (χ : Dual k R) (W : Submodule k H)

def compatible : Prop := ∀ x : R, (x : H) ∈ W → χ x = 0

def fiber (φ : Dual k H) : Prop := R.dualRestrict φ = χ ∧ W ≤ ker φ

theorem solvable : (∃ φ, fiber R χ W φ) ↔ compatible R χ W := by
  constructor
  · rintro ⟨φ, h, hw⟩ x hx
    rw [← h]
    exact hw hx
  intro h
  obtain ⟨φ,hφ⟩ := Subspace.dualRestrict_surjective χ
  have hm : φ ∈ (R ⊓ W).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    simpa only [← hφ, Submodule.dualRestrict_apply] using h ⟨x,hx.1⟩ hx.2
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hm
  obtain ⟨a,ha,b,hb,rfl⟩ := hm
  change R.dualRestrict a = 0 at ha
  rw [map_add, ha, zero_add] at hφ
  exact ⟨b,hφ,fun x hx => (W.mem_dualAnnihilator _).mp hb x hx⟩

def translate (φ : Dual k H) (h : fiber R χ W φ) :
    (R ⊔ W).dualAnnihilator ≃ {ψ // fiber R χ W ψ} where
  toFun a := ⟨φ + a, by
    have ha : a.val ∈ R.dualAnnihilator ⊓ W.dualAnnihilator :=
      (Submodule.dualAnnihilator_sup_eq R W) ▸ a.property
    refine ⟨?_,fun x hx => ?_⟩
    · rw [map_add, h.1, show R.dualRestrict a = 0 from ha.1, add_zero]
    · rw [mem_ker, LinearMap.add_apply, show φ x = 0 from h.2 hx,
          (W.mem_dualAnnihilator _).mp ha.2 x hx, add_zero]⟩
  invFun ψ := ⟨ψ.val - φ, by
    rw [Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf]
    constructor
    · change R.dualRestrict (ψ.val - φ) = 0
      rw [map_sub, ψ.property.1, h.1, sub_self]
    · rw [Submodule.mem_dualAnnihilator]
      intro x hx
      rw [LinearMap.sub_apply, show ψ.val x = 0 from ψ.property.2 hx, show φ x = 0 from h.2 hx, sub_self]⟩
  left_inv a := Subtype.ext (add_sub_cancel_left φ a.val)
  right_inv ψ := Subtype.ext (add_sub_cancel _ _)

variable [FiniteDimensional k H]

theorem count :
    Nat.card {φ // fiber R χ W φ} =
      if compatible R χ W then 2 ^ finrank k (R ⊔ W).dualAnnihilator else 0 := by
  split_ifs with h
  · obtain ⟨φ,hφ⟩ := (solvable R χ W).mpr h
    rw [Nat.card_congr (translate R χ W φ hφ).symm, Module.natCard_eq_pow_finrank (K := k)]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · have hh : IsEmpty {φ // fiber R χ W φ} :=
      ⟨fun x => h ((solvable R χ W).mp ⟨x.val,x.property⟩)⟩
    exact Nat.card_eq_zero.mpr (.inl hh)

theorem denominator :
    Nat.card {φ : Dual k H // R.dualRestrict φ = χ} = 2 ^ finrank k R.dualAnnihilator := by
  have h : compatible R χ ⊥ := by
    intro x hx
    have hx' : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp hx)
    rw [hx', map_zero]
  have hh := count R χ ⊥
  rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), sup_bot_eq] at hh
  simpa only [fiber, bot_le, and_true] using hh

theorem fraction :
    (Nat.card {φ // fiber R χ W φ} : ℚ) /
      Nat.card {φ : Dual k H // R.dualRestrict φ = χ} =
    if compatible R χ W then ((2:ℚ) ^ (finrank k ↥(R ⊔ W) - finrank k R))⁻¹ else 0 := by
  rw [count, denominator]
  split_ifs
  · have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq (R ⊔ W)
    have h₃ := Submodule.finrank_mono (show R ≤ R ⊔ W from le_sup_left)
    have he : finrank k R.dualAnnihilator =
        finrank k (R ⊔ W).dualAnnihilator + (finrank k ↥(R ⊔ W) - finrank k R) := by omega
    rw [he, pow_add]
    push_cast
    field_simp
  · simp

omit [FiniteDimensional k H] in
theorem indicator (s : Finset J) (U : J → Submodule k H) (φ : Dual k H) :
    (if R.dualRestrict φ = χ ∧ ∀ j ∈ s, ¬ U j ≤ ker φ then (1:ℚ) else 0) =
    ∑ I ∈ s.powerset, (-1:ℚ)^I.card * (if fiber R χ (I.sup U) φ then 1 else 0) := by
  by_cases h : R.dualRestrict φ = χ
  · simp only [fiber, h, true_and, Finset.sup_le_iff]
    have sub (j : J) : (1:ℚ) - (if U j ≤ ker φ then 1 else 0) =
        if ¬ U j ≤ ker φ then 1 else 0 := by split_ifs <;> simp_all
    simpa only [sub, prod_boole, prod_const_one, mul_one] using
      (Finset.prod_sub (fun _ => (1:ℚ)) (fun j => if U j ≤ ker φ then 1 else 0) s)
  · simp [fiber,h]

theorem sum_count {α : Type} [Fintype α] (P : α → Prop) :
    (Nat.card {x // P x} : ℚ) = ∑ x, if P x then 1 else 0 := by
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The exponent is minus the dimension of the sum modulo the prescribed subspace. -/
theorem inclusion_exclusion (s : Finset J) (U : J → Submodule k H) :
    (Nat.card {φ : Dual k H // R.dualRestrict φ = χ ∧ ∀ j ∈ s, ¬ U j ≤ ker φ} : ℚ) /
       Nat.card {φ : Dual k H // R.dualRestrict φ = χ} =
    ∑ I ∈ s.powerset, (-1:ℚ)^I.card *
      (if compatible R χ (I.sup U) then
        ((2:ℚ) ^ (finrank k ↥(R ⊔ I.sup U) - finrank k R))⁻¹ else 0) := by
  let _ := Module.fintypeOfFintype (Module.finBasis k (Dual k H))
  simp_rw [← fraction, ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  rw [sum_count]
  conv_rhs => enter [2, I]; rw [sum_count, Finset.mul_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  convert! indicator R χ s U φ using 1
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end
end SelmerDescent.Proportion
