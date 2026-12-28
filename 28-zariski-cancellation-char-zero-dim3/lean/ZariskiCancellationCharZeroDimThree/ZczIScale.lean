import ZariskiCancellationCharZeroDimThree.ZczETransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Change coordinates and replace the translation parameter by a multiple. -/
def scaled (φ : A →ₐ[k] Polynomial A) (g : A ≃ₐ[k] A) (c : A) : A →ₐ[k] Polynomial A :=
  (expPoint φ (Polynomial.CAlgHom.comp g.toAlgHom)
    (Polynomial.C c * Polynomial.X)).comp g.symm.toAlgHom

theorem scaled_point (φ : A →ₐ[k] Polynomial A) (g : A ≃ₐ[k] A) (c : A)
    {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (t : B) :
    expPoint (scaled φ g c) f t = expPoint (expTransport g φ) f (f c * t) := by
  rw [expTransport_point]
  have h : (Polynomial.aevalTower f t).comp Polynomial.CAlgHom = f :=
    AlgHom.ext (Polynomial.aevalTower_C f t)
  unfold scaled
  change (Polynomial.aevalTower f t).comp _ = _
  rw [← AlgHom.comp_assoc, expPoint_natural, ← AlgHom.comp_assoc, h, map_mul,
    Polynomial.aevalTower_C, Polynomial.aevalTower_X]

variable {φ : A →ₐ[k] Polynomial A}

theorem scaled_zero (hφ : IsExpMap φ) (g : A ≃ₐ[k] A) (c a : A) :
    (scaled φ g c a).eval 0 = a := by
  change expPoint (scaled φ g c) (AlgHom.id k A) 0 a = a
  rw [scaled_point, mul_zero, expPoint_zero (expTransport_action g hφ)]
  rfl

/-- A coefficient invariant under the transported action gives another action. -/
theorem scaled_action (hφ : IsExpMap φ) (g : A ≃ₐ[k] A) (c : A)
    (hc : g.symm c ∈ expFixed φ) : IsExpMap (scaled φ g c) := by
  have hg := expTransport_action g hφ
  have hf := (expTransport_fixed g φ (g.symm c)).mpr hc
  rw [g.apply_symm_apply] at hf
  intro S _ _ f
  constructor
  · rw [scaled_point, mul_zero, expPoint_zero hg]
  · intro s t
    rw [scaled_point, scaled_point, scaled_point, expFixed_eval hf, expPoint_add hg, mul_add]

theorem exp_involution [CharP k 2] (hφ : IsExpMap φ) :
    expPoint φ φ Polynomial.X = Polynomial.CAlgHom := by
  have h : (2 : Polynomial A) = 0 := by
    have hc : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (Polynomial A)) hc
  have h₁ := expPoint_add hφ Polynomial.CAlgHom Polynomial.X Polynomial.X
  rw [expPoint_universal, ← two_mul, h, zero_mul, expPoint_zero hφ] at h₁
  exact h₁

theorem scaled_involution [CharP k 2] (hφ : IsExpMap φ) (g : A ≃ₐ[k] A) (c : k) :
    expPoint (scaled φ g (algebraMap k A c)) (scaled φ g (algebraMap k A c)) Polynomial.X =
      Polynomial.CAlgHom := by
  apply exp_involution
  apply scaled_action hφ
  rw [AlgEquiv.commutes]
  exact (expFixed φ).algebraMap_mem c

end

end ZariskiCancellationCharZeroDimThree.Asanuma
