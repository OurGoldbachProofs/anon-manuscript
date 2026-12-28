module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

def sumTwo (y z : ℤ) : ℤ := y^2 + z^2

theorem chatelet_odd (x : ℤ) (h : x % 2 = 1) :
    (3-x^2) % 8 = 2 ∧ (x^2-2) % 4 = 3 := by
  have e : (x^2) % 8 = 1 := by
    rw [sq,Int.mul_emod]
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases this with u|u|u|u <;> rw [u] <;> decide
  omega

theorem chatelet_even (x : ℤ) (h : x % 2 = 0) : (3-x^2) % 4 = 3 := by
  have e : x^2 % 4 = 0 := by
    rw [sq,Int.mul_emod]
    rcases (show x%4=0 ∨ x%4=2 by omega) with u|u <;> rw [u] <;> decide
  omega

theorem singular_model (w u x y z : ℤ) (h : w = 1) (k : w*u=x^2) :
    sumTwo y z = (3*w-u)*(u-2*w) ↔ sumTwo y z = (3-x^2)*(x^2-2) := by
  subst w
  rw [one_mul] at k
  rw [k]
  norm_num

theorem mod_thirteen : ∀ x : ZMod 13, x^2 ≠ 2 := by decide

theorem mod_thirteen_unit : ∀ x : ZMod 13, x ≠ 0 → ∀ y : ZMod 13, y^2 ≠ 2*x^2 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro x h y e
  apply mod_thirteen (y/x)
  rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

end Qdp
