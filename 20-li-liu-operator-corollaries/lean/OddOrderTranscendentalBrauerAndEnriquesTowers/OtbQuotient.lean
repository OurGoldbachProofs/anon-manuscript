import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbDescentSigns
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCoverSmooth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques

variable {K : Type*} [Field K] [CharZero K]

/-- Coordinates have weights one for x,y,z and two for the invariant products. -/
def QuotientPoint (K : Type*) [Field K] :=
  ∃ (x y z : K) (m : Fin 3 → Fin 3 → K), ¬(x=0 ∧ y=0 ∧ z=0) ∧
    (∀ i j, m i j=m j i) ∧ (∀ i j k l, m i j*m k l=m i l*m k j) ∧
    m 0 0=x*y+5*z^2 ∧ 5*m 1 1=5*z^2-x^2-2*x*y-2*y^2 ∧
    m 2 2=12*x^2+111*y^2+13*z^2

theorem invariantDescent : QuotientPoint K ↔ Point K := by
  constructor
  · rintro ⟨x,y,z,m,n,sym,minor,f,g,h⟩
    have nz : ∃ i, m i i ≠ 0 := by
      by_contra! a
      have q := fixedTest (by norm_num : (2:K) ≠ 0) n (f.symm.trans (a 0))
        (by rw [← g,a,mul_zero]) (h.symm.trans (a 2))
      norm_num at q
    obtain ⟨i,hi⟩ := nz
    have d (j : Fin 3) : (m i i)⁻¹*(m i j)^2=m j j := by
      apply mul_left_cancel₀ hi
      rw [← mul_assoc,mul_inv_cancel₀ hi,one_mul,sq,minor i i j j,sym j i]
    refine ⟨_,inv_ne_zero hi,x,y,z,m i 0,m i 1,m i 2,n,(d 0).trans f,?_,(d 2).trans h⟩
    rw [mul_assoc,d,g]
  · rintro ⟨d,_,x,y,z,s,t,u,n,f,g,h⟩
    let v : Fin 3 → K := ![s,t,u]
    refine ⟨x,y,z,fun i j => d*v i*v j,n,fun i j => by ring,fun i j k l => by ring,?_,?_,?_⟩
    · change d*s*s=_
      linear_combination f
    · change 5*(d*t*t)=_
      linear_combination g
    · change d*u*u=_
      linear_combination h

theorem quotientHasse : QuotientPoint ℝ ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], QuotientPoint ℚ_[p]) ∧ ¬QuotientPoint ℚ :=
  ⟨invariantDescent.mpr hasse.1,fun p _ => invariantDescent.mpr (hasse.2.1 p),
    fun h => hasse.2.2 (invariantDescent.mp h)⟩

end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
