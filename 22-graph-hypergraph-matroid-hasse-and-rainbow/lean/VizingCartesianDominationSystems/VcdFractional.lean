import VizingCartesianDominationSystems.VcdWeights
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Feasible (w : V → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ x, 1 ≤ ∑ y ∈ ball G x, w y

def Dual (w : V → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ x, ∑ y ∈ ball G x, w y ≤ 1

def values : Set ℝ := {t | ∃ w, Feasible G w ∧ ∑ x, w x = t}

noncomputable def fractional := sInf (values G)

theorem values_bdd : BddBelow (values G) := by
  refine ⟨0,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact Finset.sum_nonneg fun x _ => hw.1 x

theorem primal_le {w : V → ℝ} (hw : Feasible G w) : fractional G ≤ ∑ x, w x :=
  csInf_le (values_bdd G) ⟨w,hw,rfl⟩

noncomputable def marker (S : Finset V) (x : V) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

omit [Fintype V] in
theorem marker_nonneg (S : Finset V) (x : V) : 0 ≤ marker S x := by
  unfold marker; split <;> norm_num

omit [Fintype V] in
theorem marker_point (S : Finset V) {x : V} (hx : x ∈ S) : marker S x = 1 := by
  simp [marker,hx]

theorem marker_sum (S : Finset V) : ∑ x, marker S x = (S.card : ℝ) := by
  classical
  have h : select Finset.univ (· ∈ S) = S := by ext; simp [selected]
  conv => rhs; rw [← h]
  simp only [marker,select,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem marker_cover {D : Finset V} (hd : Dominates G D) : Feasible G (marker D) := by
  refine ⟨marker_nonneg D,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hd x
  exact (marker_point D hy).ge.trans (Finset.single_le_sum
    (f := marker D) (fun z _ => marker_nonneg _ z) ((in_ball G).mpr he))

theorem values_ne : (values G).Nonempty := by
  obtain ⟨D,_,hd⟩ := minimumSet G
  exact ⟨_,_,marker_cover G hd,rfl⟩

theorem frac_floor {r : ℝ} (h : ∀ w, Feasible G w → r ≤ ∑ x, w x) : r ≤ fractional G := by
  refine le_csInf (values_ne G) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

theorem frac_nonnegative : 0 ≤ fractional G := frac_floor G fun _ h =>
  Finset.sum_nonneg fun x _ => h.1 x

theorem frac_integral : fractional G ≤ gamma G := by
  obtain ⟨D,he,hd⟩ := minimumSet G
  rw [← he,← marker_sum]
  exact primal_le G (marker_cover G hd)

end VizingCartesianDominationSystems
