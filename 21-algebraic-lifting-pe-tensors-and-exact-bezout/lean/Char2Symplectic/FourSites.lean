import Char2Symplectic.Orientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
section
variable {K : Type*} [Field K]

/-- Combine the constant term of the two-site derivative with the
quadratic-constant coefficient of the un-differentiated equation. -/
theorem twoSites [CharP K 2] {a b H s t x : K}
    (h : H*a*b + t*(x+a+b) = 0)
    (g : H*(1+a)*b + s*b + t*(x+b) = 0) :
    (H+s)*b + t*a = 0 := by
  calc
    _ = H*(1+a)*b + s*b + t*(x+b) - (H*a*b + t*(x+a+b)) + 2*(t*a) := by ring
    _ = 0 := by rw [h,g,CharTwo.two_eq_zero]; ring

theorem triangleProportional {I : Type*} (H s a : I → K)
    (h : ∀ i j, i ≠ j → (H i + s i)*a j + s j*a i = 0)
    (k : I) (hk : H k ≠ 0) : ∃ c, ∀ i, a i = c * H i := by
  refine ⟨a k / H k, fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hk]
  by_cases e : k = i
  · subst k
    rfl
  have m : a i * H k - a k * H i = 0 := by
    calc
      _ = ((H k+s k)*a i+s i*a k)-((H i+s i)*a k+s k*a i) := by ring
      _ = 0 := by rw [h _ _ e,h _ _ (Ne.symm e),sub_self]
  exact sub_eq_zero.mp m

/-- The residual two-dimensional projection written in a basis that
diagonalizes the reference projection. -/
theorem projectionAxes {a b c : K}
    (h : a*(a+1)-b*c = 0) (t : a+1 = 1) :
    a = 0 ∧ (b = 0 ∨ c = 0) := by
  have z : a = 0 := add_right_cancel (t.trans (zero_add 1).symm)
  subst a
  simp at h
  exact ⟨rfl,h⟩

theorem commonAxis {I : Type*} (b c : I → K)
    (h : ∀ i, b i * c i = 0)
    (g : ∀ i j, b i * c j + b j * c i = 0) :
    (∀ i, b i = 0) ∨ (∀ i, c i = 0) := by
  by_cases e : ∀ i, b i = 0
  · exact .inl e
  obtain ⟨i,hi⟩ := not_forall.mp e
  have ce := (mul_eq_zero.mp (h i)).resolve_left hi
  refine .inr fun j => ?_
  have eq := g i j
  rw [ce,mul_zero,add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left hi

theorem exceptionalAxes {b c d e : K} (h : b*c = 0) (k : d*e = 0)
    (g : b*e+d*c ≠ 0) :
    (b ≠ 0 ∧ c = 0 ∧ d = 0 ∧ e ≠ 0) ∨ (d ≠ 0 ∧ e = 0 ∧ b = 0 ∧ c ≠ 0) := by
  rcases mul_eq_zero.mp h with h|h <;> rcases mul_eq_zero.mp k with k|k <;>
    simp [h,k] at g ⊢ <;> tauto

/-- Polarization of the traces after two independent rank-one changes. -/
theorem varyBoth {x a b c : K} (h : ∀ u v : K, x+u*a+v*b+u*v*c = 0) :
    x = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx := h 0 0
  simp at hx
  subst x
  have ha := h 1 0
  have hb := h 0 1
  simp at ha hb
  subst a
  subst b
  simpa using h 1 1

/-- A nonzero vector coefficient of an alternating two-column minor
forces the two rank-one directions to coincide projectively. -/
theorem coupleDirections [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V]
    (u : V) (hu : u ≠ 0) (x y z w : K)
    (h : (x^2*w^2 + y^2*z^2) • u = 0) : x*w = y*z := by
  have d := (smul_eq_zero.mp h).resolve_right hu
  have m : (x*w-y*z)^2 = 0 := by
    rw [sub_sq,show (2 : K) = 0 from CharTwo.two_eq_zero]
    rw [mul_pow,mul_pow]
    simpa using d
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp m)

end
end Char2Symplectic.Network
