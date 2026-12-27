import TranscendentalK3AndEtaleBrauerObstructions.TkeQuartic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic

def hess (x z : ℚ) : ℚ :=
  9*(16*x^4 +104*x^3*z+864*x^2*z^2+936*x*z^3-2367*z^4)

def sext (x z : ℚ) : ℚ :=
  -9*(104*x^6+3456*x^5*z+14040*x^4*z^2+30420*x^3*z^3+
    126360*x^2*z^4+675540*x*z^5+504387*z^6)

set_option maxHeartbeats 1500000 in
theorem identity (x z : ℚ) :
    sext x z ^ 2 = hess x z ^ 3 - 64*1221*g x z ^ 3 := by
  unfold g hess sext
  ring

theorem noRoot : ∀ a b : ZMod 5, g a b = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

theorem finiteNoRoot (x : ℚ) : g x 1 ≠ 0 := by
  intro hx
  have h : g x.num (x.den:ℤ) = 0 := by
    apply Int.cast_injective (α := ℚ)
    unfold g
    push_cast
    rw [← Rat.mul_den_eq_num]
    unfold g at hx
    linear_combination (x.den:ℚ)^4*hx
  have u := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [g,map_mul,map_pow,map_sub,map_ofNat,map_zero] at u
  obtain ⟨a,b⟩ := noRoot _ _ u
  have c := (Descent.coprime x).map (Int.castRingHom (ZMod 5))
  rw [a,b] at c
  obtain ⟨r,s,hs⟩ := c
  simp at hs
  exact (by decide : (0:ZMod 5) ≠ 1) hs

theorem quarticNonzero {x z : ℚ} (n : x ≠ 0 ∨ z ≠ 0) : g x z ≠ 0 := by
  by_cases hz : z = 0
  · have hx := n.resolve_right (not_not.mpr hz)
    simpa [g,hz] using hx
  intro h
  apply finiteNoRoot (x/z)
  unfold g at *
  field_simp
  linear_combination h

theorem mapToMordell (h : curve (1:ℚ)) : ∃ X Y : ℚ, Y^2 = X^3-1221 := by
  obtain ⟨x,z,y,n,e⟩ := h
  rw [one_mul] at e
  have hy : y ≠ 0 := by intro he; exact quarticNonzero n (by rw [← e,he]; norm_num)
  refine ⟨hess x z / (4*y^2),sext x z / (8*y^3),?_⟩
  have h' := identity x z
  rw [← e] at h'
  field_simp
  linear_combination 64*h'

/-- The Mordell curve in this hypothesis is the Jacobian of the quartic. -/
theorem noRational (rankInput : ∀ X Y : ℚ, Y^2 ≠ X^3-1221) :
    ¬patch ℚ ∧ ¬ curve (1:ℚ) := by
  have h : ¬curve (1:ℚ) := by
    intro e
    obtain ⟨x,y,k⟩ := mapToMordell e
    exact rankInput x y k
  exact ⟨fun e => h (reduction.mp e),h⟩

end Bielliptic
end TranscendentalK3AndEtaleBrauerObstructions
