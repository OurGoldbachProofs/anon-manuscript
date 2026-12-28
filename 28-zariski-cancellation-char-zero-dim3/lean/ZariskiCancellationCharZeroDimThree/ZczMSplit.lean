import ZariskiCancellationCharZeroDimThree.ZczMFibers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k σ : Type} [Field k] [Infinite k] {v d : k}

theorem incompatible (r s : k) (hr : r*(r+1)+d = 0) (hs : s*(s+1)+d = 0)
    (hne : r ≠ s) (a b : Tube v d)
    (h : ∀ F : Tube v d →ₐ[k] Polynomial k, F (P v d) = 1 → F (a*b) = F (X v d))
    (ha : line v d s hs a ∣ Polynomial.C (s-r))
    (hb : line v d r hr b ∣ Polynomial.C (r-s)) : False := by
  have he := constant_factor r s hr hs a b h
  have hx : line v d r hr (a*b) = Polynomial.X := by
    unfold line
    rw [h _ (point_p _ _ _ _ _ _), point_x]
  rw [map_mul, he] at hx
  have hh : (Polynomial.X : Polynomial k) ∣ Polynomial.C (s-r)*Polynomial.C (r-s) :=
    hx ▸ mul_dvd_mul ha hb
  have hz := map_dvd (Polynomial.evalRingHom 0) hh
  simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm] at hz

theorem split_forbidden (e : Tube v d ≃ₐ[k] MvPolynomial σ k)
    (ρ : Tube v d →ₐ[k] Tube v d)
    (he : ∀ F : Tube v d →ₐ[k] Polynomial k, F (P v d) = 1 → F.comp ρ = F)
    (r s : k) (hr : r*(r+1)+d = 0) (hs : s*(s+1)+d = 0) (hne : r ≠ s)
    (hfactor : ρ (X v d) ∣ (ρ (Z v d)-algebraMap k _ r)*(ρ (Z v d)-algebraMap k _ s)) :
    False := by
  have hh := map_dvd e hfactor
  rw [map_mul] at hh
  obtain ⟨a,b,ha,hb,hx⟩ := exists_dvd_and_dvd_of_dvd_mul hh
  have ht := congrArg e.symm hx
  rw [e.symm_apply_apply, map_mul] at ht
  apply incompatible (v := v) r s hr hs hne (e.symm a) (e.symm b)
  · intro F hp
    rw [← ht]
    exact AlgHom.congr_fun (he F hp) _
  · have h := map_dvd (line v d s hs) (map_dvd e.symm ha)
    rw [e.symm_apply_apply, map_sub, AlgHom.commutes] at h
    have hf := he (line v d s hs) (point_p _ _ _ _ _ _)
    rw [← AlgHom.comp_apply, hf, line, point_z] at h
    rw [map_sub]
    exact h
  · have h := map_dvd (line v d r hr) (map_dvd e.symm hb)
    rw [e.symm_apply_apply, map_sub, AlgHom.commutes] at h
    have hf := he (line v d r hr) (point_p _ _ _ _ _ _)
    rw [← AlgHom.comp_apply, hf, line, point_z] at h
    rw [map_sub]
    exact h

end

end ZariskiCancellationCharZeroDimThree.Compression
