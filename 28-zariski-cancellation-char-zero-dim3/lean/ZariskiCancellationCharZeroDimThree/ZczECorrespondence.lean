import ZariskiCancellationCharZeroDimThree.ZczEIntegration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {D : Derivation k A A}

theorem jets_of_action {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    OrbitJets (expTangent h) a (φ a) := by
  intro n
  rw [← expTangent_iterate h, exp_eval_zero h]

variable [CharZero k]

theorem tangent_integrate (hD : IsLND D) :
    expTangent (integrate_isExpMap hD) = D := by
  apply Derivation.ext
  intro a
  rw [expTangent_apply, integrated_derivative, integrated_initial]

theorem integrate_tangent {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) :
    integrateLND (expTangent_isLND h) = φ := by
  apply AlgHom.ext
  intro a
  exact orbitJets_unique (orbitPolynomial_jets (expTangent_isLND h) a) (jets_of_action h a)

/-- In characteristic zero the two definitions of the additive actions agree,
even on algebras that have zero divisors. -/
def lndExpEquiv (k : Type u) (A : Type v) [Field k] [CharZero k] [CommRing A] [Algebra k A] :
    {D : Derivation k A A // IsLND D} ≃ {φ : A →ₐ[k] Polynomial A // IsExpMap φ} where
  toFun D := ⟨integrateLND D.property, integrate_isExpMap D.property⟩
  invFun φ := ⟨expTangent φ.property, expTangent_isLND φ.property⟩
  left_inv D := Subtype.ext (tangent_integrate D.property)
  right_inv φ := Subtype.ext (integrate_tangent φ.property)

theorem integrate_fixed (hD : IsLND D) : expFixed (integrateLND hD) = lndKer D := by
  let : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
  rw [expFixed_tangent_kernel (integrate_isExpMap hD), tangent_integrate]

theorem integrate_nonconstant (hD : IsLND D) (hn : D ≠ 0) :
    integrateLND hD ≠ Polynomial.CAlgHom := by
  intro he
  apply hn
  apply Derivation.ext
  intro a
  apply (mem_lndKer D a).mp
  rw [← integrate_fixed hD, he]
  rfl

theorem ML_eq_ML_exp : ML k A = ML_exp k A := by
  let : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
  refine le_antisymm ML_le_ML_exp ?_
  intro a ha
  apply mem_ML.mpr
  intro D hD
  have hm := ML_exp_le_fixed (integrate_isExpMap hD) ha
  rw [integrate_fixed hD] at hm
  exact hm

theorem DK_eq_DK_exp : DK k A = DK_exp k A := by
  let : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
  refine le_antisymm (DK_le_iff.mpr ?_) DK_exp_le_DK
  intro D hn hD
  rw [← integrate_fixed hD]
  exact expFixed_le_DK (integrate_isExpMap hD) (integrate_nonconstant hD hn)

end ZariskiCancellationCharZeroDimThree
