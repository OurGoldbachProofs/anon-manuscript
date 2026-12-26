import AlgebraicLifting.Resultants.ResultantCriterion

/-! # Gradient resultant and projective singularities -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

variable {K : Type} [Field K] {d : ℕ} {f : Form K}

/-- A nonzero homogeneous representative on the curve with zero differential. -/
def HasSingularPoint (f : Form K) : Prop :=
  ∃ x : Fin 3 → K, x ≠ 0 ∧ eval x f = 0 ∧ ∀ j, eval x (pderiv j f) = 0

/-- The gradient resultant, without division by a degree-dependent constant. -/
def gradientResultant {R : Type} [CommRing R] (d : ℕ) (hd : 1 < d) (f : Form R) : R :=
  macaulayRes (fun _ => d - 1) (fun _ => by omega) (fun i => pderiv i f)

theorem gradient_iff [IsAlgClosed K] (hd : 1 < d) (hf : f.IsHomogeneous d) :
    gradientResultant d hd f = 0 ↔ ∃ x : Fin 3 → K, x ≠ 0 ∧
      ∀ i, eval x (pderiv i f) = 0 :=
  macaulay_iff (d := fun _ => d - 1) (f := fun i => pderiv i f)
    (fun _ => by omega) (fun _ => hf.pderiv)

/-- Euler's identity supplies the missing equation when the degree is a unit. -/
theorem gradient_discriminant_iff [IsAlgClosed K] (hd : 1 < d) (hdK : (d : K) ≠ 0)
    (hf : f.IsHomogeneous d) :
    gradientResultant d hd f = 0 ↔ HasSingularPoint f := by
  rw [gradient_iff hd hf]
  constructor
  · rintro ⟨x,hx,hg⟩
    refine ⟨x,hx,?_,hg⟩
    have he := congrArg (eval x) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, hg, mul_zero, Finset.sum_const_zero, nsmul_eq_mul,
      map_natCast] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hdK
  rintro ⟨x,hx,_,hg⟩
  exact ⟨x,hx,hg⟩

end AlgebraicLifting.Resultants
