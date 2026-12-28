import ZariskiCancellationCharZeroDimThree.ZczMSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k σ B : Type} [Field k] [CommRing B] [Algebra k B]

theorem retract_one (e : B ≃ₐ[k] MvPolynomial σ k) (b : B) (i : σ)
    (h : e b = MvPolynomial.X i) :
    ∃ ρ : B →ₐ[k] B, ρ b = 1 ∧
      ∀ F : B →ₐ[k] Polynomial k, F b = 1 → F.comp ρ = F := by
  classical
  let v : σ → B := fun j => if j = i then 1 else e.symm (MvPolynomial.X j)
  refine ⟨(MvPolynomial.aeval v).comp e.toAlgHom, ?_, ?_⟩
  · simp [h,v]
  intro F hb
  have he : F.comp (MvPolynomial.aeval v) = F.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      rw [AlgHom.comp_apply,MvPolynomial.aeval_X,AlgHom.comp_apply]
      simp [v, ← h, hb]
    · simp [v,hj]
  apply AlgHom.ext
  intro a
  exact (AlgHom.congr_fun he (e a)).trans (by simp)

theorem quad_factor {R : Type} [CommRing R] (x y z r d : R)
    (h : x*y = z*(z+1)+d) (hr : r*(r+1)+d = 0) :
    x ∣ (z-r)*(z-(-1-r)) := by
  refine ⟨y, ?_⟩
  rw [h, show d = -(r*(r+1)) by rw [add_comm] at hr; exact eq_neg_of_add_eq_zero_left hr]
  ring

end

end ZariskiCancellationCharZeroDimThree.Compression
