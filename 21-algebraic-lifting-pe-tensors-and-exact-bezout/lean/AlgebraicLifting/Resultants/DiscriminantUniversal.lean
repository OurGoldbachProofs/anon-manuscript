import AlgebraicLifting.Resultants.DiscriminantCriterion

/-! # Integral coefficient equations and specialization of the discriminant locus -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] {d : ℕ}

theorem map_gradientResultant (φ : R →+* S) (hd : 1 < d) (f : Form R) :
    φ (gradientResultant d hd f) = gradientResultant d hd (MvPolynomial.map φ f) := by
  simp only [gradientResultant, map_macaulayRes, pderiv_map]

theorem map_combinations (φ : R →+* S) (f : I → Form R) (i : Fin 3) :
    MvPolynomial.map (MvPolynomial.map φ) (genericCombinations f i) =
      genericCombinations (fun j => MvPolynomial.map φ (f j)) i := by
  have h : (MvPolynomial.map (σ := Fin 3 × I) φ).comp C = C.comp φ :=
    RingHom.ext fun a => map_C φ a
  simp only [genericCombinations, map_sum, map_mul, map_C, map_X, MvPolynomial.map_map, h]

theorem map_systemResultant (φ : R →+* S) (hd : 0 < d) (f : I → Form R) :
    MvPolynomial.map φ (systemResultant d hd f) =
      systemResultant d hd (fun j => MvPolynomial.map φ (f j)) := by
  simp only [systemResultant, map_macaulayRes, map_combinations]

theorem map_singularityResultant (φ : R →+* S) (hd : 0 < d) (f : Form R) :
    MvPolynomial.map φ (singularityResultant d hd f) =
      singularityResultant d hd (MvPolynomial.map φ f) := by
  have h : (fun i => MvPolynomial.map φ (singularityForms f i)) =
      singularityForms (MvPolynomial.map φ f) := by
    funext i
    rcases i with _|⟨i,j⟩
    · rfl
    simp [singularityForms,pderiv_map]
  rw [singularityResultant,map_systemResultant,h]
  rfl

/-- One coefficient variable for each degree-d ternary monomial. -/
def universalTernary (d : ℕ) : Form (MvPolynomial (Layer d 0) ℤ) :=
  expandLayer (fun i => X i)

def assignCoefficients (d : ℕ) (f : Form R) : MvPolynomial (Layer d 0) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) (fun i => f.coeff i.val)

theorem specialize_ternary {f : Form R} (hf : f.IsHomogeneous d) :
    MvPolynomial.map (assignCoefficients d f) (universalTernary d) = f := by
  simp only [universalTernary,expandLayer,map_sum,map_monomial,assignCoefficients,eval₂Hom_X']
  change expandLayer (fun s : Layer d 0 => f.coeff s.val) = _
  rw [expandLayer_clip,clip_hom hf,ite_eq_left (add_zero _)]

/-- Its coefficients in the combination parameters are integral polynomials
in the input coefficients. Their common vanishing cuts out the discriminant locus. -/
def discriminantEquations (d : ℕ) (hd : 0 < d) :
    MvPolynomial (Fin 3 × Option (Fin 3 × Fin 3)) (MvPolynomial (Layer d 0) ℤ) :=
  singularityResultant d hd (universalTernary d)

theorem specialize_discriminant (hd : 0 < d) {f : Form R} (hf : f.IsHomogeneous d) :
    MvPolynomial.map (assignCoefficients d f) (discriminantEquations d hd) =
      singularityResultant d hd f := by
  rw [discriminantEquations,map_singularityResultant,specialize_ternary hf]

/-- The same integral equations specialize over fields of every characteristic,
testing geometric singularity even over a finite ground field. -/
theorem geometric_discriminant {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    (e : K →+* L) (hd : 0 < d) {f : Form K} (hf : f.IsHomogeneous d) :
    MvPolynomial.map (assignCoefficients d f) (discriminantEquations d hd) = 0 ↔
      HasSingularPoint (MvPolynomial.map e f) := by
  rw [specialize_discriminant hd hf, ← discriminant_criterion hd (hf.map e),
    ← map_singularityResultant]
  exact (map_eq_zero_iff (MvPolynomial.map e) (MvPolynomial.map_injective e e.injective)).symm

end AlgebraicLifting.Resultants
