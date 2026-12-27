import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Coverage and independence of the six local representatives. -/

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {R F : Type*} [CommRing R] [Field F] {M u v x y z b c : R}

theorem boundary_map (f : R →+* F) :
    f (boundaryForm M u v x y z) = boundaryForm (f M) (f u) (f v) (f x) (f y) (f z) := by
  simp only [boundaryForm,map_add,map_mul,map_pow,map_ofNat]

theorem boundary_sum {m a d p q r : F} (ha : a = 0) (hd : d = 0) :
    boundaryForm m a d p q r + boundaryForm m a d p q (-r) = 4*p^2 := by
  unfold boundaryForm
  rw [ha,hd]
  ring

theorem boundary_product {m a d p q r : F} (ha : a = 0) (hd : d = 0)
    (h : On m a d p q r) :
    boundaryForm m a d p q r * boundaryForm m a d p q (-r) = 0 := by
  unfold boundaryForm
  subst a d
  linear_combination -4*p^2*h.1 - 4*m*q^2*h.2

theorem ordinary_or_pole (f : R →+* F) (hf : ∀ t, f t ≠ 0 ↔ IsUnit t)
    (none : ¬∃ b, Chart u v b) : f u = 0 ∧ f v = 0 := by
  by_contra h
  have hn : IsUnit (u+v) ∨ IsUnit (u+2*v) := by
    rw [← hf, ← hf,map_add,map_add,map_mul,map_ofNat]
    by_contra! e
    exact h ⟨by linear_combination 2 * e.1 - e.2, by linear_combination e.2 - e.1⟩
  have hd : IsUnit u ∨ IsUnit v := by rw [← hf,← hf]; tauto
  have make (n d : R) (hun : IsUnit n) (hud : IsUnit d)
      (hn : n = u+v ∨ n = u+2*v) (hd : d = u ∨ d = v) : False := by
    obtain ⟨i,hi⟩ := hud.exists_right_inv
    exact none ⟨n*i,n,d,hn,hd,hun,hud,by rw [mul_assoc,mul_comm i,hi,mul_one]⟩
  rcases hn with hn|hn <;> rcases hd with hd|hd <;> exact make _ _ hn hd (by simp) (by simp)

theorem pole_chart (f : R →+* F) (hf : ∀ t, f t ≠ 0 ↔ IsUnit t)
    (h₂ : IsUnit (2 : R)) (hm : IsUnit M) (h : On M u v x y z)
    (nz : Nonzero (f u) (f v) (f x) (f y) (f z)) (hu : f u = 0) (hv : f v = 0) :
    ∃ b, BoundaryChart M u v x y z b := by
  have hx : f x ≠ 0 := by
    intro he
    have h₁ := (h.map f).1
    have h₂' := (h.map f).2
    simp [hu,hv,he,(hf M).mpr hm] at h₁ h₂'
    exact nz ⟨hu,hv,he,h₁,h₂'⟩
  have hn : IsUnit (boundaryForm M u v x y z) ∨ IsUnit (boundaryForm M u v x y (-z)) := by
    rw [← hf,← hf,boundary_map,boundary_map,map_neg]
    by_contra! he
    have ht : (2 : F) ≠ 0 := by simpa only [map_ofNat] using (hf 2).mpr h₂
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2*2 by ring]
      exact mul_ne_zero ht ht
    have e := boundary_sum (m := f M) (p := f x) (q := f y) (r := f z) hu hv
    rw [he.1,he.2,add_zero] at e
    exact mul_ne_zero h4 (pow_ne_zero 2 hx) e.symm
  have hx' := (hf _).mp hx
  obtain ⟨a,ha⟩ := (hx'.pow 2).exists_right_inv
  have make (w : R) (hw : w = z ∨ w = -z) (hd : IsUnit (boundaryForm M u v x y w)) :
      ∃ b, BoundaryChart M u v x y z b := by
    refine ⟨boundaryForm M u v x y w*a,hx',hd.mul (IsUnit.of_mul_eq_one_right _ ha),w,hw,?_⟩
    rw [mul_assoc,mul_comm a,ha,mul_one]
  exact hn.elim (make z (.inl rfl)) (make (-z) (.inr rfl))

theorem unique_at_pole (f : R →+* F) (hf : ∀ t, f t ≠ 0 ↔ IsUnit t)
    (h : On M u v x y z) (hu : f u = 0) (hv : f v = 0)
    (hb : BoundaryChart M u v x y z b) (hc : BoundaryChart M u v x y z c) : b = c := by
  obtain ⟨hx,hb,s,hs,eb⟩ := hb
  obtain ⟨_,hc,t,ht,ec⟩ := hc
  have he : s = t := by
    have e := (hf _).mpr ((hb.mul (hx.pow 2)).mul (hc.mul (hx.pow 2)))
    rw [eb,ec,map_mul,boundary_map,boundary_map] at e
    have hz := boundary_product hu hv (h.map f)
    rcases hs with hs|hs <;> rcases ht with ht|ht
    · exact hs.trans ht.symm
    · exact (e (by rw [hs,ht,map_neg,hz])).elim
    · exact (e (by rw [hs,ht,map_neg,mul_comm,hz])).elim
    · exact hs.trans ht.symm
  apply (hx.pow 2).mul_right_cancel
  rw [eb,ec,he]

theorem atlas_equiv (f : R →+* F) (hf : ∀ t, f t ≠ 0 ↔ IsUnit t)
    (h : On M u v x y z) (hb : Atlas M u v x y z b) (hc : Atlas M u v x y z c) :
    Nonempty (QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c) := by
  by_cases he : ∃ a, Chart u v a
  · obtain ⟨a,ha⟩ := he
    obtain ⟨g⟩ := atlas_chart_equiv h hb ha
    obtain ⟨j⟩ := atlas_chart_equiv h hc ha
    exact ⟨g.trans j.symm⟩
  obtain ⟨hu,hv⟩ := ordinary_or_pole f hf he
  have hh := unique_at_pole f hf h hu hv
    (hb.resolve_left fun e => he ⟨_,e⟩) (hc.resolve_left fun e => he ⟨_,e⟩)
  subst c
  exact ⟨AlgEquiv.refl⟩

theorem atlas_exists (f : R →+* F) (hf : ∀ t, f t ≠ 0 ↔ IsUnit t)
    (h₂ : IsUnit (2 : R)) (hm : IsUnit M) (h : On M u v x y z)
    (nz : Nonzero (f u) (f v) (f x) (f y) (f z)) : ∃ b, Atlas M u v x y z b := by
  by_cases he : ∃ a, Chart u v a
  · obtain ⟨a,ha⟩ := he
    exact ⟨a,.inl ha⟩
  obtain ⟨hu,hv⟩ := ordinary_or_pole f hf he
  obtain ⟨b,hb⟩ := pole_chart f hf h₂ hm h nz hu hv
  exact ⟨b,.inr hb⟩

theorem atlas_map {S : Type*} [CommRing S] (f : R →+* S) (h : Atlas M u v x y z b) :
    Atlas (f M) (f u) (f v) (f x) (f y) (f z) (f b) := by
  rcases h with ⟨n,d,hn,hd,hnu,hdu,he⟩|⟨hx,hb,w,hw,he⟩
  · refine .inl ⟨f n,f d,?_,?_,hnu.map f,hdu.map f,by rw [← map_mul,he]⟩
    · rcases hn with hn|hn
      · exact .inl (by rw [hn,map_add])
      exact .inr (by rw [hn,map_add,map_mul,map_ofNat])
    rcases hd with hd|hd <;> simp [hd]
  refine .inr ⟨hx.map f,hb.map f,f w,?_,?_⟩
  · rcases hw with hw|hw <;> simp [hw]
  simpa only [boundaryForm,map_mul,map_add,map_pow,map_ofNat] using congrArg f he

/-- Over each local ring with a primitive point and invertible 2M, a single
Azumaya quaternion class works for every allowed representative. -/
theorem local_atlas [IsLocalRing R] (h₂ : IsUnit (2 : R)) (hm : IsUnit M)
    (h : On M u v x y z) (nz : IsUnit u ∨ IsUnit v ∨ IsUnit x ∨ IsUnit y ∨ IsUnit z) :
    ∃ b, Atlas M u v x y z b ∧ IsAzumaya R (QuaternionAlgebra R M 0 b) ∧
      ∀ c, Atlas M u v x y z c →
        Nonempty (QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c) := by
  let f := IsLocalRing.residue R
  have hf : ∀ t, f t ≠ 0 ↔ IsUnit t := IsLocalRing.residue_ne_zero_iff_isUnit
  have hn : Nonzero (f u) (f v) (f x) (f y) (f z) := by
    simp only [← hf] at nz
    unfold Nonzero
    tauto
  obtain ⟨b,hb⟩ := atlas_exists f hf h₂ hm h hn
  exact ⟨b,hb,atlas_azumaya h₂ hm hb,fun _ hc => atlas_equiv f hf h hb hc⟩

theorem atlas_split [NeZero (2 : F)] {m a d p q r t : F} (hm : m ≠ 0) (hs : IsSquare m)
    (ht : Atlas m a d p q r t) :
    Nonempty (QuaternionAlgebra F m 0 t ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨s,he⟩ := hs
  exact ⟨splitQuaternion s hm (by rw [sq,← he]) ht.unit.ne_zero⟩

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
