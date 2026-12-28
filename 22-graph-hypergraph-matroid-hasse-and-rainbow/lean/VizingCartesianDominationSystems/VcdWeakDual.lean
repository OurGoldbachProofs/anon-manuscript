import VizingCartesianDominationSystems.VcdFractional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem swap_real (a b : V → ℝ) :
    (∑ x, a x * ∑ y ∈ ball G x, b y) = ∑ y, b y * ∑ x ∈ ball G y, a x := by
  classical
  simp only [ball,traceNear,select,Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Near G y x
  · simp [h,turn G h,mul_comm]
  · simp [h,mt (turn G) h]

theorem weak {u : V → ℝ} (hu : Dual G u) : ∑ x, u x ≤ fractional G := by
  refine frac_floor G fun w hw => ?_
  calc
    _ ≤ ∑ x, u x * ∑ y ∈ ball G x, w y :=
      Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (hu.1 x) (hw.2 x)
    _ = _ := swap_real G u w
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hw.1 y) (hu.2 y)

theorem marker_trace (S : Finset V) (x : V) :
    ∑ y ∈ ball G x, marker S y = ((traceNear G S x).card : ℝ) := by
  classical
  have he : select (ball G x) (· ∈ S) = traceNear G S x := by
    ext; simp [selected, in_ball, traceNear, and_comm]
  rw [← he]
  simp only [marker,select,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem pack_dual {P : Finset V} (hp : Pack G P) : Dual G (marker P) := by
  refine ⟨marker_nonneg P,fun x => ?_⟩
  rw [marker_trace]
  exact_mod_cast hp x

theorem pack_frac : (rho G : ℝ) ≤ fractional G := by
  obtain ⟨P,hp,he⟩ := maximumPack G
  rw [← he,← marker_sum]
  exact weak G (pack_dual G hp)

end VizingCartesianDominationSystems
