module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseRatio

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- Set (s,t)=(n,1) in Type I and (1,n) in Type II.
The final equation uses addition to keep every integer operation exact. -/
def Sigma (k s t a b c d e f : ℕ) : Prop :=
  k*a*b*d = s*e+t ∧ c*e = a+b ∧ Surface k s t a b c d ∧
  k*a*c*d*e = s*e+k*a^2*d+t ∧ k*b*c*d*e = s*e+k*b^2*d+t ∧
  k*a*c*d = s+f ∧ e*f = k*a^2*d+t ∧ b*f = s*a+t*c ∧
  s^2+k*c^2*d*t+f*s = f*(k*b*c*d)

theorem sextuple {k s t a b c d e : ℕ}
    (ht : 0 < t)
    (h : k*a*b*d = s*e+t) (g : c*e = a+b) :
    ∃ f, 0 < f ∧ Sigma k s t a b c d e f := by
  have h₃ := surface_of_split g.symm h
  have h₄ : k*a*c*d*e = s*e+k*a^2*d+t := by
    nlinarith only [h,congrArg (fun u => k*a*d*u) g]
  have h₅ : k*b*c*d*e = s*e+k*b^2*d+t := by
    nlinarith only [h,congrArg (fun u => k*b*d*u) g]
  have l : s < k*a*c*d := by
    by_contra! hs
    nlinarith only [h₄,ht,Nat.zero_le (k*a^2*d),Nat.mul_le_mul_right e hs]
  obtain ⟨f,h₆⟩ := Nat.exists_eq_add_of_le l.le
  have h₇ : e*f = k*a^2*d+t := by
    nlinarith only [h₄,congrArg (fun u => u*e) h₆]
  have h₈ : b*f = s*a+t*c := by
    unfold Surface at h₃
    nlinarith only [h₃,congrArg (fun u => u*b) h₆]
  refine ⟨f,by omega,h,g,h₃,h₄,h₅,h₆,h₇,h₈,?_⟩
  nlinarith only [congrArg (fun u => k*c*d*u) h₈,congrArg (fun u => u*s) h₆]

end Ese
