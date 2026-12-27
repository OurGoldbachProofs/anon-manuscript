import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

/-- At a real place the norm and coboundary agree in characteristic two. -/
theorem real_cohomology {g fixed rank h : ℕ}
    (rn : fixed+rank=2*g) (quotient : h+rank=fixed) :
    h=2*(fixed-g) ∧ g ≤ fixed := by omega

theorem split_real {g rank h : ℕ}
    (rn : 2*g+rank=2*g) (quotient : h+rank=2*g) :
    rank=0 ∧ h=2*g := by omega

theorem arch_sum (g r₁ r₂ : ℕ) :
    r₁*(2*g)+r₂*0 = 2*(r₁*g+r₂*0) := by ring

theorem local_half (r₁ r₂ s d g : ℕ) (deg : d=r₁+2*r₂) :
    r₁*g + d*g + s*(2*g) = (r₁+r₂+s)*(2*g) := by rw [deg]; ring

theorem real_odd {A : Type} [AddCommGroup A] {l : ℕ} (odd : ∃ k, l=2*k+1)
    (x : A) (norm : (2:ℕ) • x=0) (killed : l • x=0) : x=0 := by
  obtain ⟨k,rfl⟩ := odd
  simpa [add_smul, Nat.mul_comm 2 k, mul_smul, norm] using killed

theorem complex_cocycle {A : Type} [AddCommGroup A] (f : Unit → A)
    (cocycle : f () = f () + f ()) : ∀ g, f g = 0 := by
  intro g
  cases g
  exact add_left_cancel (cocycle.symm.trans (add_zero _).symm)

/-- The target sign decides whether the two real components of the image
are accessible, as measured by the positive-x condition. -/
theorem real_quartic (a : ℤ) (h : a ≠ 0) :
    (if a < 0 then 1 else 2) * (if -4*a < 0 then 1 else 2) = (2 : ℕ) := by
  split <;> split <;> omega

end HigherOrderTwists
