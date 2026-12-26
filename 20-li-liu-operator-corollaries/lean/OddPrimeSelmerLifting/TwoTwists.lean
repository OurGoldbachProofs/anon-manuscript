import OddPrimeSelmerLifting.Descent
import OddPrimeSelmerLifting.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddPrimeSelmerLifting.TwoTwists

/-- Two choices for the residue of Q according to the parity of its
number of factors. The other two prime forms are r and 4Q-r. -/
theorem residue_choices :
    (2 : ZMod 5)^2 = -1 ∧ (2 : ZMod 13)^6 = -1 ∧
    (3 : ZMod 5)^2 = -1 ∧ (5 : ZMod 13)^6 = -1 ∧
    ((4 : ZMod 5)*1-3)^2 = 1 ∧ ((4 : ZMod 5)*2-2)^2 = 1 ∧
    ((4 : ZMod 13)*1-5)^6 = 1 ∧ ((4 : ZMod 13)*2-5)^6 = 1 := by decide

/-- Norm -1 and nonconstant residue in the integral basis at two. -/
theorem units :
    1^2 + 4 = 5 ∧ 3^2 + 4 = 13 ∧
    ((1-1)/2%2, 1%2) = (0,1) ∧ ((3-1)/2%2, 1%2) = (1,1) := by decide

/-- At x = -1 on the twist by five, y can be taken congruent to four.
The last coordinate is the imaginary part of the eighth power. -/
theorem at_five (Q r : ZMod 9) (hQ : Q = 1) (hr : r = 5) :
    5*Q^2*r-3*Q = 4 ∧ -1+5*(5*Q^2*r-3*Q)^2 = 4^2 ∧
    (8*4^7*(-4)+56*4^5*(-4)^3*5+56*4^3*(-4)^5*5^2+8*4*(-4)^7*5^3 : ZMod 9) = 3 := by
  subst Q
  subst r
  decide

/-- On the isogenous curve at thirteen write B' = 39 C.
For x = 1 use y squared, for x = 3 use y squared divided by 27. -/
theorem at_thirteen (Q r : ZMod 9) (hQ : Q = 1) (hr : r = 5) :
    let C := Q^2*(r-4*Q)
    C = 1 ∧ Q+13*C = 5 ∧ 3*Q+13*C = 7 ∧
    1-39*(3*Q+39*C)^2 = 1 ∧ 1-13*(3*Q+13*C)^2 = 3 := by
  subst Q
  subst r
  decide

theorem two_lines {s t u : F} (hs : s ≠ 0) (ht : t ≠ 0) (x : Plane)
    (a : tate 1 x (0,s) = 0) (b : tate 1 x (t,u) = 0) : x = 0 := by
  simp [tate] at a b
  have h := a.resolve_right hs
  rw [h, zero_mul, zero_add] at b
  exact Prod.ext h ((mul_eq_zero.mp b).resolve_right ht)

/-- The two-adic localization is injective on the unique unit column.
Silent factors have no contribution to the global ratio. -/
theorem fixed_twist {k a b full rank sha phiSha r : ℕ} {w : ℤ}
    (localIndex : Fin k → ℤ) (silent : ∀ i, localIndex i = 0)
    (hr : r ≤ 1) (unit : ∃ z : F, z ≠ 0 ∧ ∃ f : (Fin b → F) → F,
      Function.Injective f ∧ ∀ x, f x * z = 0)
    (ratio : (a : ℤ) - b = -1 + 1 + r + ∑ i, localIndex i)
    (ct : CasselsTate a b 0 0 0 full) (kum : Kummer 0 full rank sha phiSha)
    (par : r = 1 → FiniteShaParity sha) (sign : SignLaw 0 0 a b w) :
    a = r ∧ b = 0 ∧ full = r ∧ rank = r ∧ sha = 0 ∧ phiSha = 0 ∧
      w = (-1 : ℤ)^r := by
  obtain ⟨z,hz,f,hf,h⟩ := unit
  have eq (x) : f x = 0 := (mul_eq_zero.mp (h x)).resolve_right hz
  have hb : b = 0 := by
    by_contra hn
    have e := hf ((eq (fun _ => 0)).trans (eq (fun _ => 1)).symm)
    exact zero_ne_one (congrFun e ⟨0, Nat.pos_of_ne_zero hn⟩)
  simp [silent, hb] at ratio
  have ha : a = r := by omega
  exact ⟨ha,hb,by simpa using minimal_rank ct kum par sign hr (by omega)⟩

end OddPrimeSelmerLifting.TwoTwists
