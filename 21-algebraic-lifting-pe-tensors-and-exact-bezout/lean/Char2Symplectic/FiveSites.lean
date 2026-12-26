import Char2Symplectic.Petals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
section
variable {K : Type*} [Field K]

/-- Combine the linear and the quadratic terms of the two-site equation. -/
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


/-- Three nonzero Hamilton deletion sums already force the
proportionality parameter to zero. -/
theorem threeNonzero [CharP K 2] {I : Type*} (H s a : I → K)
    (h : ∀ i j, i ≠ j → (H i + s i)*a j + s j*a i = 0)
    (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hi : H i ≠ 0) (hj : H j ≠ 0) (hk : H k ≠ 0) :
    ∀ l, a l = 0 := by
  obtain ⟨c,hc⟩ := triangleProportional H s a h i hi
  have z : c * (H i * (H j * H k)) = 0 := by
    calc
      _ = H k*((H i + s i)*a j + s j*a i) +
          H i*((H j + s j)*a k + s k*a j) -
          H j*((H k + s k)*a i + s i*a k) -
          2*(H k*s j*c*H i) := by simp only [hc]; ring
      _ = 0 := by rw [h i j ij,h j k jk,h k i ki,CharTwo.two_eq_zero]; ring
  have e := (mul_eq_zero.mp z).resolve_right (mul_ne_zero hi (mul_ne_zero hj hk))
  intro l
  rw [hc,e,zero_mul]

/-- The leading coefficient of the direct crossing cannot be paired
with a nonzero reverse term of order one. If the latter also vanishes
the two order-two terms must be units. -/
theorem crossingCoefficients {f g r s t : K}
    (third : s*r = 0) (fourth : s*g + f*r = 1)
    (whenZero : r = 0 → g = 0)
    (next : s = 0 → f = t*r) :
    r ≠ 0 ∧ s = 0 ∧ t*r^2 = 1 := by
  have hr : r ≠ 0 := by
    intro e
    simp [e,whenZero e] at fourth
  have hs := (mul_eq_zero.mp third).resolve_right hr
  rw [hs,zero_mul,zero_add,next hs,mul_assoc,← pow_two] at fourth
  exact ⟨hr,hs,fourth⟩

theorem constantCross [CharP K 2] {r s t : K}
    (a : t*r^2 = 1) (b : t*s^2 = 1) : r = s := by
  have nt : t ≠ 0 := fun h => by simp [h] at a
  have z := mul_left_cancel₀ nt (a.trans b.symm)
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [sub_sq,z,show (2 : K) = 0 from CharTwo.two_eq_zero]
  simpa using CharTwo.add_self_eq_zero (s^2)

/-- The scalar adjugate coefficient on any longest path detects the
constant obstruction once the quadratic term disappears. -/
theorem pathCoefficient {n d : Polynomial K} {a b c : K}
    (adj : n.coeff 3 = a*b) (det : d.coeff 3 = 0)
    (weight : a ≠ 0) (constant : n = Polynomial.C c * d) : b = 0 := by
  rw [constant,Polynomial.coeff_C_mul,det,mul_zero] at adj
  exact (mul_eq_zero.mp adj.symm).resolve_left weight

end
end Char2Symplectic.Network
