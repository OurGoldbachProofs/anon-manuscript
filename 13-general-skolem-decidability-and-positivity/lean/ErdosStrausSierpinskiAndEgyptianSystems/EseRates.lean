module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem scale_anti (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    Inputs.scale N y ≤ Inputs.scale N x :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) (Nat.cast_nonneg _)

theorem combineRates {N k : ℕ} {x y : ℝ} (hx : Inputs.losses k N ≤ Inputs.scale N x)
    (hy : Inputs.losses k N ≤ Inputs.scale N y) :
    Inputs.losses k N ≤ Inputs.scale N (max x y) := by
  rcases le_total x y with t | t
  · rw [max_eq_right t]
    exact hy
  rw [max_eq_left t]
  exact hx

theorem quantitative (pw : Inputs.PomeranceWeingartner) (cubic : Inputs.Trybushnyi)
    (four : Inputs.FourRefinement) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Inputs.tower 77 ≤ N → 2 ≤ N →
      5 ≤ (Real.log N)^2 → 5 ≤ (Real.log N)^3 / 2^72 →
      (Inputs.count N (fun n => ¬ Sol 4 n) : ℝ) ≤ Inputs.scale N
        (max (C * Inputs.pwRate 4 N) (Inputs.threeQuarters N / 311)) ∧
      (Inputs.count N (fun n => ¬ Sol 5 n) : ℝ) ≤ Inputs.scale N
        (max (C * Inputs.pwRate 5 N) (Inputs.cubicRate 5 N / 220)) := by
  obtain ⟨C,hC,T⟩ := pw
  refine ⟨C,hC,?_⟩
  intro N hN hn hs hu
  have q4 := T 4 N le_rfl hn (by norm_num; exact le_trans (by norm_num : (4:ℝ) ≤ 5) hs)
  have q5 := T 5 N (by decide) hn (by simpa only [Nat.cast_ofNat] using hs)
  have a5 := cubic 5 N hN (by decide) (by simpa only [Nat.cast_ofNat] using hu)
  exact ⟨combineRates q4 (four N hN),combineRates q5 a5⟩

end Ese
