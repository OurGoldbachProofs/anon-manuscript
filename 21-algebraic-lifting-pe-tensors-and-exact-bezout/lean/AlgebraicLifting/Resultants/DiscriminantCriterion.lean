import AlgebraicLifting.Resultants.DiscriminantGradient
import AlgebraicLifting.Resultants.DiscriminantSystem

/-! # Ternary singularity criterion in every characteristic

The parameter polynomial is an equation test. It retains the original
form as well as all degree-matched coordinate multiples of its derivatives.
It requires no division by the degree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

variable {K : Type} [Field K] {d : ℕ} {f : Form K}

def singularityForms {R : Type} [CommRing R] (f : Form R) : Option (Fin 3 × Fin 3) → Form R
  | none => f
  | some (i,j) => X i * pderiv j f

theorem singularityForms_homogeneous (hd : 0 < d) (hf : f.IsHomogeneous d) :
    ∀ i, (singularityForms f i).IsHomogeneous d := by
  rintro (_|⟨i,j⟩)
  · exact hf
  have h := (isHomogeneous_X K i).mul (hf.pderiv (i := j))
  rw [show 1 + (d - 1) = d by omega] at h
  exact h

theorem singularityForms_iff {x : Fin 3 → K} (hx : x ≠ 0) :
    (∀ i, eval x (singularityForms f i) = 0) ↔
      eval x f = 0 ∧ ∀ j, eval x (pderiv j f) = 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    refine ⟨h none,fun j => ?_⟩
    have he := h (some (i,j))
    rw [singularityForms, map_mul, eval_X] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  rintro ⟨h,hg⟩ (_|⟨i,j⟩)
  · exact h
  rw [singularityForms,map_mul,hg,mul_zero]

/-- A polynomial in thirty independent combination parameters.
The zero test is simultaneous vanishing of its coefficients. -/
def singularityResultant {R : Type} [CommRing R] (d : ℕ) (hd : 0 < d) (f : Form R) :
    MvPolynomial (Fin 3 × Option (Fin 3 × Fin 3)) R :=
  systemResultant d hd (singularityForms f)

theorem singularityResultant_zero (hd : 0 < d) (hf : f.IsHomogeneous d)
    (hs : HasSingularPoint f) : singularityResultant d hd f = 0 := by
  obtain ⟨x,hx,hz,hg⟩ := hs
  exact systemResultant_of_root hd (singularityForms_homogeneous hd hf) hx
    ((singularityForms_iff hx).mpr ⟨hz,hg⟩)

/-- Projective singularity is detected for every positive degree, including
degrees divisible by the characteristic. -/
theorem discriminant_criterion [IsAlgClosed K] (hd : 0 < d) (hf : f.IsHomogeneous d) :
    singularityResultant d hd f = 0 ↔ HasSingularPoint f := by
  refine ⟨fun h => ?_,singularityResultant_zero hd hf⟩
  obtain ⟨x,hx,hg⟩ := (systemResultant_iff hd (singularityForms_homogeneous hd hf)).mp h
  exact ⟨x,hx,(singularityForms_iff hx).mp hg⟩

theorem discriminant_coefficients [IsAlgClosed K] (hd : 0 < d) (hf : f.IsHomogeneous d) :
    (∀ a, (singularityResultant d hd f).coeff a = 0) ↔ HasSingularPoint f := by
  rw [← discriminant_criterion hd hf]
  constructor
  · intro h
    ext a
    simpa using h a
  intro h a
  simp [h]

theorem gradient_agrees [IsAlgClosed K] (hd : 1 < d) (hdK : (d : K) ≠ 0)
    (hf : f.IsHomogeneous d) :
    gradientResultant d hd f = 0 ↔ singularityResultant d (by omega) f = 0 := by
  rw [gradient_discriminant_iff hd hdK hf,discriminant_criterion _ hf]

end AlgebraicLifting.Resultants
