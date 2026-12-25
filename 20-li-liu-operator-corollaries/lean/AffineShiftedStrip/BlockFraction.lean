import AffineShiftedStrip.DeterminantLattice

/-! Intrinsic block parameter. The fractional part is the canonical proper
rational representative, so there is no choice of Laurent expansion. -/
namespace AffineShiftedStrip.JointBlock
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K]
variable {P Q A B z w z' w' : K[X] × K[X]} {H : K[X]}

def τ (P Q z : K[X] × K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) z.1 +
    algebraMap K[X] (RatFunc K) Q.1 / algebraMap K[X] (RatFunc K) P.1 *
      algebraMap K[X] (RatFunc K) z.2

theorem tau_eq (hu : P.1 ≠ 0) (Q z : K[X] × K[X]) :
    τ P Q z = algebraMap K[X] (RatFunc K) (cols P Q z).1 /
      algebraMap K[X] (RatFunc K) P.1 := by
  have h := RatFunc.algebraMap_ne_zero hu
  simp only [τ,cols,map_add,map_mul]
  field_simp

/-- The denominators depend on the root by a fixed scalar. -/
theorem tau_ratio (hu : P.1 ≠ 0) (Q z w : K[X] × K[X]) :
    τ P Q w / τ P Q z = algebraMap K[X] (RatFunc K) (cols P Q w).1 /
      algebraMap K[X] (RatFunc K) (cols P Q z).1 := by
  rw [tau_eq hu,tau_eq hu,div_div_div_cancel_right₀ (RatFunc.algebraMap_ne_zero hu)]

def ρ (P Q z w : K[X] × K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) ((cols P Q w).1 %ₘ (cols P Q z).1) /
    algebraMap K[X] (RatFunc K) (cols P Q z).1

theorem fractional_part (hu : P.1 ≠ 0) (hz : (cols P Q z).1.Monic) (w : K[X] × K[X]) :
    ((cols P Q w).1 %ₘ (cols P Q z).1).degree < (cols P Q z).1.degree ∧
      τ P Q w / τ P Q z =
        algebraMap K[X] (RatFunc K) ((cols P Q w).1 /ₘ (cols P Q z).1) + ρ P Q z w := by
  refine ⟨degree_modByMonic_lt _ hz, ?_⟩
  rw [tau_ratio hu,ρ,modByMonic_eq_sub_mul_div,map_sub,map_mul]
  have h := RatFunc.algebraMap_ne_zero hz.ne_zero
  field_simp
  ring

/-- The images of two oriented companions differ by a polynomial multiple
of the same primitive column. This simultaneously allows a change of root,
of basis and of the companion. -/
theorem intrinsic (hq : det P Q = H) (hb : det A B = H)
    (hp : IsCoprime (cols P Q z).1 (cols P Q z).2)
    (hz : (cols P Q z).1.Monic) (he : cols P Q z = cols A B z')
    (hw : det z w = 1) (hw' : det z' w' = 1) :
    ρ P Q z w = ρ A B z' w' := by
  have h₁ : det (cols P Q z) (cols P Q w) = H := by rw [det_mul,hw,hq,mul_one]
  have h₂ : det (cols P Q z) (cols A B w') = H := by rw [he,det_mul,hw',hb,mul_one]
  obtain ⟨t,ht,_⟩ := companion_unique hp h₁ h₂
  rw [ρ,ρ,← he,modByMonic_eq_of_dvd_sub hz ⟨t,ht⟩]

theorem rooted_fraction (hq : det P Q = H) (ha : IsCoprime A.1 A.2)
    (hu : A.1.Monic) (he : cols P Q z = A) (hw : det z w = 1)
    (hb : det A B = H) (hd : B.1.degree < A.1.degree) :
    ρ P Q z w = algebraMap K[X] (RatFunc K) B.1 / algebraMap K[X] (RatFunc K) A.1 := by
  have h₁ : det A (cols P Q w) = H := by rw [← he,det_mul,hw,hq,mul_one]
  obtain ⟨t,ht,_⟩ := companion_unique ha h₁ hb
  rw [ρ,he,modByMonic_eq_of_dvd_sub hu ⟨t,ht⟩,(modByMonic_eq_self_iff hu).mpr hd]

/-- For the first coordinate, the monic slice in a block determines the
polynomial part of the first coordinate of z from its second coordinate. -/
theorem position (hu : P.1.Monic) (Q z : K[X] × K[X]) :
    ((cols P Q z).1 - P.1).degree < P.1.degree ↔
      z.1 = 1 - (Q.1*z.2 /ₘ P.1) := by
  constructor
  · intro h
    have heq : (cols P Q z).1 - P.1 + P.1*(1-z.1) = Q.1*z.2 := by
      simp only [cols]
      ring
    rw [(div_modByMonic_unique _ _ hu ⟨heq,h⟩).1]
    ring
  intro h
  rw [show (cols P Q z).1 - P.1 = Q.1*z.2 %ₘ P.1 by
    simp only [cols,h,modByMonic_eq_sub_mul_div]
    ring]
  exact degree_modByMonic_lt _ hu

/-- The radius constraint in the joint block is exactly a bound on z₂. -/
theorem radius (hh : H ≠ 0) (hq : det P Q = H) (z : K[X] × K[X]) (l : ℕ) :
    (det P (cols P Q z)).degree < H.degree + l ↔ z.2.degree < l := by
  have hd : det P (cols P Q z) = H*z.2 := by
    simp only [det,cols] at hq ⊢
    linear_combination z.2*hq
  rw [hd,degree_mul,degree_eq_natDegree hh]
  exact WithBot.add_lt_add_iff_left (by simp)

end
end AffineShiftedStrip.JointBlock
