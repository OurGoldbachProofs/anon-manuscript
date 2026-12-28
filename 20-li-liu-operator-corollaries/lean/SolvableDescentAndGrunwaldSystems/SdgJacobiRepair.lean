import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Half traces give the local vanishing needed near the identity. -/
variable {F A : Type*} [Field F] [AddCommGroup A]

theorem half_trace_identity (a b u v : F) :
    (a+u)*(b-v)+(b+v)*(a-u) = 2*(a*b-u*v) := by ring

theorem jacobi_steinberg (m : ℕ) (P : F → F → A)
    (hpow : ∀ a b x y, P (a^m*x) (b^m*y) = P x y)
    (hinv : ∀ x y, P x y⁻¹ = -P x y)
    (hstein : ∀ z, z ≠ 0 → z ≠ 1 → P z (1-z) = 0)
    (N a b u v w : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : w = a*v + b*u) (ht : ∃ t, N = t^m*a) (hs : ∃ s, b = s^m) :
    P (N*v/w) (w/u) = 0 := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨s,hs⟩ := hs
  have e : 1 - a*v/w = b*u/w := by
    field_simp
    rw [h]
    ring
  have ne : a*v/w ≠ 1 := by
    intro hx
    rw [hx,sub_self] at e
    exact (div_ne_zero (mul_ne_zero hb hu) hw) e.symm
  have e₁ : N*v/w = t^m*(a*v/w) := by rw [ht]; ring
  have e₂ : w/u = s^m*(1-a*v/w)⁻¹ := by
    rw [e,← hs]
    field_simp
  rw [e₁,e₂,hpow,hinv,hstein _ (div_ne_zero (mul_ne_zero ha hv) hw) ne,neg_zero]

end SolvableDescentAndGrunwaldSystems
