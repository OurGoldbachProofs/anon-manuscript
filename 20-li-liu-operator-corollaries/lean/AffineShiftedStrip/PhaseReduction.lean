import AffineShiftedStrip.CharacterAverage
import AffineShiftedStrip.PolynomialCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.Phases
open Polynomial Finset Places PrimeLayers
open scoped ComplexConjugate Classical
noncomputable section

variable {K : Type} [Field K] {p s h : K[X]}

/-- Cancel the polynomial gcd both in the exact slice and in the
congruence, allowing the shift to carry the common factor. -/
theorem reduce (hs : s ≠ 0) (hp : IsCoprime p h) :
    ∃ g a b : K[X], g ≠ 0 ∧ p = g*a ∧ s = g*b ∧ IsCoprime a b ∧
      IsCoprime g h ∧ ∀ A B t : K[X],
      (p*B-s*A = g*t ↔ a*B-b*A = t) ∧
      (h ∣ p*B-s*A-g*t ↔ h ∣ a*B-b*A-t) := by
  let g := GCDMonoid.gcd p s
  have hn : g ≠ 0 := gcd_ne_zero_of_right hs
  have hg := hp.of_isCoprime_of_dvd_left (gcd_dvd_left p s)
  have e := (EuclideanDomain.mul_div_cancel' hn (gcd_dvd_left p s)).symm
  have f := (EuclideanDomain.mul_div_cancel' hn (gcd_dvd_right p s)).symm
  refine ⟨g,p/g,s/g,hn,e,f,isCoprime_div_gcd_div_gcd hs,hg,?_⟩
  intro A B t
  have q : p*B-s*A = g*(p/g*B-s/g*A) := by
    rw [mul_sub,← mul_assoc,← e,← mul_assoc,← f]
  rw [q,mul_right_inj' hn,← mul_sub]
  exact ⟨Iff.rfl,⟨hg.symm.dvd_of_dvd_mul_left,fun h' => dvd_mul_of_dvd_right h' _⟩⟩

theorem exact_slice (hc : IsCoprime p s) (hp : p ≠ 0) (A B : K[X]) :
    p*B = s*A ↔ ∃ D, A = p*D ∧ B = s*D := by
  constructor
  · intro e
    obtain ⟨D,he⟩ := hc.dvd_of_dvd_mul_left (show p ∣ s*A from ⟨B,e.symm⟩)
    refine ⟨D,he,mul_left_cancel₀ hp ?_⟩
    rw [e,he]
    ring
  · rintro ⟨D,rfl,rfl⟩
    ring

theorem slope_cancel [Fintype (AdjoinRoot h)] (χ : MulChar (AdjoinRoot h) ℂ)
    (g a b : K[X]) (hg : IsCoprime g h) :
    χ (AdjoinRoot.mk h (g*b)) * conj (χ (AdjoinRoot.mk h (g*a))) =
    χ (AdjoinRoot.mk h b) * conj (χ (AdjoinRoot.mk h a)) := by
  have e : χ (AdjoinRoot.mk h g) * conj (χ (AdjoinRoot.mk h g)) = 1 := by
    obtain ⟨u,eq⟩ := unit_residue.mpr hg
    rw [← eq,conjugate_unit,← map_mul,Units.mul_inv,map_one]
  simp only [map_mul]
  rw [mul_mul_mul_comm,e,one_mul]

theorem opposite [Fintype (AdjoinRoot h)] (χ : MulChar (AdjoinRoot h) ℂ)
    (p s : K[X]) :
    let a := χ (AdjoinRoot.mk h p)
    let b := χ (AdjoinRoot.mk h s)
    1 - (b*conj a + a*conj b)/2 = ((1-(b*conj a).re:ℝ):ℂ) := by
  intro a b
  have q := Complex.add_conj (b*conj a)
  rw [map_mul,starRingEnd_self_apply,mul_comm (conj b)] at q
  rw [q]
  push_cast
  ring

/-- Pair the shifted and ordinary additive Fourier terms on any
finite quotient, including products of prime powers. -/
theorem affine_pair {R : Type} [CommRing R] [Fintype R] (ψ : AddChar R ℂ)
    (p s t : R) (A B : R → ℝ) :
    ((∑ b, (B b:ℂ)*ψ (p*b)) * conj (∑ a, (A a:ℂ)*ψ (s*a+t))) =
      ∑ b, ∑ a, (B b:ℂ)*A a*ψ (p*b-s*a-t) := by
  simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [← AddChar.map_neg_eq_conj,show p*b-s*a-t = p*b + -(s*a+t) by ring,
    AddChar.map_add_eq_mul]
  ring

end
end AffineShiftedStrip.Phases
