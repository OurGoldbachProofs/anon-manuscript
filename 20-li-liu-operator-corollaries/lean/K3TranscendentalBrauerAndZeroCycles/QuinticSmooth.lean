import K3TranscendentalBrauerAndZeroCycles.QuinticJacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Quintic

open MvPolynomial

theorem gradient_vanish {K : Type*} [Field K] [Algebra ℚ K] (v : Fin 3 → K)
    (h : ∀ i, aeval v (pderiv i F) = 0) :
    ∀ g ∈ gradient, aeval v g = 0 := by
  have he : gradient ≤ RingHom.ker (aeval v).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact fun _ hg => he hg

theorem smooth {K : Type*} [Field K] [Algebra ℚ K] (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ i, aeval v (pderiv i F) ≠ 0 := by
  by_contra! h
  have hh := gradient_vanish v h
  apply hv
  ext i
  fin_cases i
  · simpa using hh _ power_x
  · simpa using hh _ power_y
  · simpa using hh _ power_z

theorem mod_two :
    ∀ x y z : ZMod 2, form x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by decide +kernel

theorem scales {R : Type*} [CommRing R] (t x y z : R) :
    form (t*x) (t*y) (t*z) = t^5 * form x y z := by
  unfold form
  ring

def Point (K : Type*) [CommRing K] : Prop :=
  ∃ x y z : K, form x y z = 0 ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)

theorem clear (h : Point ℚ) : Point ℤ := by
  obtain ⟨x,y,z,he,hn⟩ := h
  obtain ⟨⟨r,hr⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (![x,y,z] : Fin 3 → ℚ)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hr
  have lift (i : Fin 3) : ∃ w : ℤ, (w:ℚ) = r * ![x,y,z] i := by
    obtain ⟨w,hw⟩ := h i
    exact ⟨w,by simpa [Algebra.smul_def] using hw⟩
  obtain ⟨a,ha⟩ := lift 0
  obtain ⟨b,hb⟩ := lift 1
  obtain ⟨c,hc⟩ := lift 2
  simp at ha hb hc
  refine ⟨a,b,c,?_,?_⟩
  · apply Int.cast_injective (α := ℚ)
    simpa only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_zero,ha,hb,hc] using
      (scales (r : ℚ) x y z).trans (by rw [he,mul_zero])
  · by_contra! hz
    obtain ⟨rfl,rfl,rfl⟩ := hz
    simp [hr0] at ha hb hc
    simp [ha,hb,hc] at hn

theorem no_rational_point : ¬Point ℚ := by
  classical
  intro hp
  let T (n : ℕ) := ∃ x y z : ℤ, form x y z = 0 ∧
    x.natAbs+y.natAbs+z.natAbs = n ∧ 0 < n
  have ht : ∃ n, T n := by
    obtain ⟨x,y,z,h,hn⟩ := clear hp
    refine ⟨_,x,y,z,h,rfl,?_⟩
    simp only [← Int.natAbs_pos] at hn
    omega
  obtain ⟨x,y,z,h,he,hn⟩ := Nat.find_spec ht
  have h₂ : form (x : ZMod 2) y z = 0 := by
    simpa [form] using congrArg (Int.castRingHom (ZMod 2)) h
  obtain ⟨hx,hy,hz⟩ := mod_two _ _ _ h₂
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  norm_num [scales] at h
  norm_num [Int.natAbs_mul] at he
  have hmin := Nat.find_min' ht ⟨a,b,c,h,rfl,by omega⟩
  omega

end Quintic
end K3TranscendentalBrauerAndZeroCycles
end
