import Char2Symplectic.LeafGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network.Pendant
open Module Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- In the moving line case the two denominators are monic quadratics. -/
theorem quadraticPair (b c a d e f : K) (hb : b ≠ 0)
    (eq : C b * (X^2 + C a * X + C d) = C c * (X^2 + C e * X + C f)) :
    b = c ∧ a = e ∧ d = f := by
  have h := congrArg (fun p : K[X] => p.coeff 2) eq
  have g := congrArg (fun p : K[X] => p.coeff 1) eq
  have k := congrArg (fun p : K[X] => p.coeff 0) eq
  simp [coeff_C_mul,coeff_X_pow,coeff_C] at h g k
  subst c
  exact ⟨rfl,mul_left_cancel₀ hb g,mul_left_cancel₀ hb k⟩

variable (J : LinearMap.BilinForm K V)

/-- The first and second moments allow independent changes of representatives
of both middle vectors modulo the line. -/
theorem cubic (A : Module.End K V) (v y : V) (r s : K)
    (h₁ : J v (A v) = 0) (h₂ : J v (A (A v)) = 0)
    (hy : A v = y + r • v) (hf : ∀ z, J v (A z) = J (y + s • v) z) :
    J v (A (A (A v))) = J y (A y) := by
  have e : J v (A y) = 0 := by
    rw [hy] at h₂
    simpa [h₁] using h₂
  calc
    _ = J v (A (A (y + r • v))) := by rw [← hy]
    _ = J v (A (A y)) := by simp [h₂]
    _ = _ := by rw [hf]; simp [e]

/-- A shift exchanges the two resolvents. Their scalar forms on y
agree. The two fourth power tails differ by a nonzero scalar. -/
theorem shiftObstruction [CharP K 2] (v y : V)
    (A B L G H : Module.End K V) (t e r s u w : K)
    (he : e ≠ 0) (hg : J y (G v) ≠ 0) (hh : J v (G y) ≠ 0)
    (adj : ∀ x z, J x (G z) = J z (H x))
    (ha : A y = L y + G y + t^4 • (J v (G y) • G v))
    (hb : B y = L y + H y + (t+e)^4 • (J v (H y) • H v))
    (ha₁ : J v (A v) = 0) (ha₂ : J v (A (A v)) = 0)
    (hb₁ : J v (B v) = 0) (hb₂ : J v (B (B v)) = 0)
    (hva : A v = y + r • v) (hvb : B v = y + s • v)
    (hla : ∀ z, J v (A z) = J (y + u • v) z)
    (hlb : ∀ z, J v (B z) = J (y + w • v) z) :
    J v (A (A (A v))) ≠ J v (B (B (B v))) := by
  rw [cubic J A v y r u ha₁ ha₂ hva hla,cubic J B v y s w hb₁ hb₂ hvb hlb,ha,hb]
  simp only [map_add,map_smul,smul_eq_mul,← adj]
  intro h
  have sq (x z : K) : (x+z)^2 = x^2 + z^2 := by
    rw [add_sq,show (2:K) = 0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero]
  have fourth : (t+e)^4 = t^4 + e^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq,sq,pow_mul,pow_mul]
  rw [fourth] at h
  apply mul_ne_zero (pow_ne_zero 4 he) (mul_ne_zero hh hg)
  linear_combination -h

/-- Vanishing of the square moment makes the two vectors equal
modulo the original line in a four-dimensional symplectic space. -/
theorem sameRepresentative [FiniteDimensional K V]
    (hj : J.Nondegenerate) (hd : finrank K V = 4)
    (hs : ∀ x y, J x y = J y x) (ha : ∀ x, J x x = 0)
    (v a b x : V) (hv : v ≠ 0)
    (va : J v a = 0) (vb : J v b = 0) (ab : J a b = 0)
    (vx : J x v = 0) (ne : J x a ≠ 0) (eq : J x a = J x b) :
    ∃ r : K, b = a + r • v := by
  have ind : ∀ r : K, r • v ≠ a := by
    intro r he
    exact ne (by rw [← he]; simp [vx])
  obtain ⟨r,s,h⟩ := Submodule.mem_span_pair.mp
    (Leaf.planeMember J hj hd hs ha hv ind va b vb ab)
  have one : r = 1 := by
    apply mul_right_cancel₀ ne
    rw [one_mul]
    rw [← h] at eq
    simpa [vx] using eq.symm
  exact ⟨s, by rw [← h,one,one_smul]⟩

end Char2Symplectic.Network.Pendant
