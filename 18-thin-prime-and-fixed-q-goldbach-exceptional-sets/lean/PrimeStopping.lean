import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeStopping

open Finset

theorem rejection {ι : Type} (s : Finset ι) (tail : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ tail i) (full : ℝ) :
    full - ∑ i ∈ s, tail i ≤ full := by
  exact sub_le_self _ (sum_nonneg h)

theorem refund {v t : ℝ} (hv : v ≤ 0) (ht : t ≤ 1) :
    v + (-v)*t ≤ 0 := by nlinarith

theorem regroup (a b : ℝ) (xs : List ℝ)
    (small : ∀ x ∈ xs, x < b-a) (v : ℝ) (start : v < a)
    (finish : a ≤ v + xs.sum) :
    ∃ u w : List ℝ, xs = u ++ w ∧ a ≤ v + u.sum ∧ v + u.sum < b := by
  induction xs generalizing v with
  | nil => simp at finish; linarith
  | cons x xs ih =>
    have hx := small x (by simp)
    by_cases h : a ≤ v+x
    · exact ⟨[x],xs,rfl,by simpa using h,by simp; linarith⟩
    · obtain ⟨u,w,eq,lo,hi⟩ := ih (fun y hy => small y (by simp [hy]))
        (v+x) (lt_of_not_ge h) (by simpa [add_assoc] using finish)
      exact ⟨x::u,w,by simp [eq],by simpa [add_assoc] using lo,
        by simpa [add_assoc] using hi⟩

theorem group_or_flat {a b D u v t : ℝ}
    (h : t+u+v = 1) (ht : t ≤ D) (hd : D < 1-a)
    (hbig : b < v) : a < v+u ∧ t+u < 1-b := by
  constructor <;> linarith

theorem rank_gap {x u a r : ℝ} (h : x+u < a)
    (lo : a ≤ r) (hi : r ≤ (1-a)/2) :
    x+u < r ∧ 2*r+x+u < 1 := by constructor <;> linarith

theorem exponents {a : ℝ} (h : 23/75 < a) :
    (5-a)/2 < 176/75 ∧ (3-a)/4 < 101/150 ∧
    (5-a)/4-17/32 < 1541/2400 := by
  constructor
  · linarith
  constructor <;> linarith

end PrimeStopping

#print axioms PrimeStopping.rejection
#print axioms PrimeStopping.refund
#print axioms PrimeStopping.regroup
#print axioms PrimeStopping.group_or_flat
#print axioms PrimeStopping.rank_gap
#print axioms PrimeStopping.exponents
