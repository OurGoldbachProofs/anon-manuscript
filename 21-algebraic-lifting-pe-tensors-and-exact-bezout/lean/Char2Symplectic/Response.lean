import Char2Symplectic.OrbitPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Module Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The truncated numerator map sends a Krylov family to scalar
multiples of the coordinate vectors. This suffices to recover the
input vector from its transfer numerator. -/
theorem numeratorInjective [FiniteDimensional K V] {n : ℕ}
    (hd : finrank K V = n) (u : V →ₗ[K] (Fin n → K))
    (b : Fin n → V) (c : K) (hc : c ≠ 0)
    (h : ∀ i j, u (b i) j = if i = j then c else 0) :
    Function.Injective u := by
  have he : finrank K V = finrank K (Fin n → K) := by simp [hd]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
  intro x
  refine ⟨∑ i, (x i / c) • b i, ?_⟩
  ext j
  simp [map_sum, Finset.sum_apply, h, mul_ite, hc]

theorem liftNumerator [FiniteDimensional K V] {n : ℕ}
    (hd : finrank K V = n) (u : V →ₗ[K] (Fin n → K))
    (b : Fin n → V) (c : K) (hc : c ≠ 0)
    (h : ∀ i j, u (b i) j = if i = j then c else 0)
    (x : V) (f : Fin n → K) (s : K)
    (hx : ∀ j, u x j = s * f j) :
    ∑ i, f i • b i = (c/s) • x ∨ s = 0 := by
  by_cases z : s = 0
  · exact .inr z
  left
  apply numeratorInjective hd u b c hc h
  ext j
  simp [map_sum, Finset.sum_apply, h, hx, mul_ite]
  field_simp

/-- Degree two is impossible when a double root accounts for the
whole factor and the translated missing factor avoids that root. -/
theorem thirdDegree (A B : K[X]) (a b : K)
    (ha : (X-C a)^2 ∣ A) (hb : A.eval b = 0)
    (hn : A ≠ 0) (h : B.eval a ≠ 0) (hz : B.eval b = 0) :
    3 ≤ A.natDegree := by
  obtain ⟨q,rfl⟩ := ha
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul hp hq,natDegree_pow,natDegree_X_sub_C]
  by_contra bad
  have d : q.natDegree = 0 := by omega
  have ne : b - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hb
  have eq := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ ne)
  apply hq
  rw [eq_C_of_natDegree_eq_zero d] at eq ⊢
  rw [eval_C] at eq
  rw [eq,map_zero]

/-- Both the factor and its derivative annihilate the starting
vector. Its minimal polynomial cannot have degree three. -/
theorem smallOrbit [CharP K 2] (m f : K[X])
    (hf : f ≠ 0) (hd : f.natDegree ≤ 3) (h₁ : m ∣ f) (h₂ : m ∣ derivative f) :
    m.natDegree ≤ 2 := by
  have hle := natDegree_le_of_dvd h₁ hf
  by_contra h
  have e : f.natDegree = 3 := by omega
  have zero : derivative f = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd h₂ hn
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  have hh := congrArg (fun p : K[X] => p.coeff 2) zero
  have hn := leadingCoeff_ne_zero.mpr hf
  rw [leadingCoeff,e] at hn
  simp [coeff_derivative,hn,CharTwo.two_eq_zero] at hh

/-- Local order exclusions and their combination on the triangle. -/
structure Budget (direct : Bool) where
  w : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  size : w = 2 ∨ w = 4
  cover : x + y + z = 8
  tail : a + b + w = 8
  first : 2 ≤ a
  second : 2 ≤ b
  repeated : 2 ≤ x ∧ 2 ≤ y
  roots : w = 2 → 3 ≤ x ∧ 3 ≤ y
  position : (direct = true ∧ z = a) ∨ (direct = false ∧ z = b ∧ w ≤ x+1 ∧ w ≤ y+1)

theorem reverseBounds {d : Bool} (u : Budget d) :
    3 ≤ (if d then 8-u.x else u.x) ∧ 3 ≤ (if d then 8-u.y else u.y) := by
  rcases u with ⟨w,x,y,z,a,b,hw,hc,ht,ha,hb,h,hr,hp⟩
  rcases hp with ⟨rfl,hz⟩|⟨rfl,hz,hx,hy⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem lastProfile {d : Bool} (u : Budget d)
    (hv : Budget d) (h : u.b = 2 → (if d then 8-hv.x else hv.x) ≤ 2) :
    d = true ∧ u.x = 3 ∧ u.y = 3 ∧ u.a = 2 ∧ u.b = 4 := by
  have ne : u.b ≠ 2 := by
    intro e
    exact (Nat.not_le_of_gt (reverseBounds hv).1) (h e)
  rcases u with ⟨w,x,y,z,a,b,hw,hc,ht,ha,hb,hxy,hr,hp⟩
  simp only at ne ⊢
  rcases hp with ⟨rfl,hz⟩|⟨rfl,hz,hx,hy⟩ <;> simp <;> omega

end Char2Symplectic.Network
