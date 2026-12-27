import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

/-- A projective point with integral coordinates, at least one of them a unit. -/
structure LocalPoint (p : ℕ) [Fact p.Prime] (a b c d : ℤ) where
  x : ℤ_[p]
  y : ℤ_[p]
  z : ℤ_[p]
  t : ℤ_[p]
  equation : (a:ℤ_[p])*x^3+b*y^3+c*z^3+d*t^3=0
  prim : IsUnit x ∨ IsUnit y ∨ IsUnit z ∨ IsUnit t

variable {p : ℕ} [Fact p.Prime] {a b c d : ℤ}

noncomputable def approx (n : ℕ) (x : ℤ_[p]) : ℤ := (PadicInt.toZModPow n x).val

theorem approx_cast (n : ℕ) (x : ℤ_[p]) :
    (approx n x : ZMod (p^n)) = PadicInt.toZModPow n x := by
  simp [approx]

theorem approx_unit {n : ℕ} (hn : 0 < n) {x : ℤ_[p]} (hx : IsUnit x) :
    ¬(p:ℤ) ∣ approx n x := by
  let f := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  have hu := hx.map (f.comp (PadicInt.toZModPow n))
  rw [RingHom.comp_apply, ← approx_cast, map_intCast] at hu
  exact fun hd => hu.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)

namespace LocalPoint

theorem congruence (P : LocalPoint p a b c d) (n : ℕ) :
    (p:ℤ)^n ∣ a*(approx n P.x)^3+b*(approx n P.y)^3+c*(approx n P.z)^3+d*(approx n P.t)^3 := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [approx_cast]
  simpa only [map_add, map_mul, map_pow, map_intCast, map_zero] using
    congrArg (PadicInt.toZModPow n) P.equation

theorem primitive (P : LocalPoint p a b c d) {n : ℕ} (hn : 0 < n) :
    ¬((p:ℤ) ∣ approx n P.x ∧ (p:ℤ) ∣ approx n P.y ∧
      (p:ℤ) ∣ approx n P.z ∧ (p:ℤ) ∣ approx n P.t) := by
  rintro ⟨hx,hy,hz,ht⟩
  rcases P.prim with h|h|h|h
  · exact approx_unit hn h hx
  · exact approx_unit hn h hy
  · exact approx_unit hn h hz
  · exact approx_unit hn h ht


theorem normalize {x y z t : ℚ_[p]}
    (he : (a:ℚ_[p])*x^3+b*y^3+c*z^3+d*t^3=0)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    ∃ (P : LocalPoint p a b c d) (r : ℚ_[p]), r ≠ 0 ∧
      (P.x : ℚ_[p]) = r*x ∧ (P.y : ℚ_[p]) = r*y ∧
      (P.z : ℚ_[p]) = r*z ∧ (P.t : ℚ_[p]) = r*t := by
  let u : Fin 4 → ℚ_[p] := ![x,y,z,t]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) Finset.univ_nonempty
  have hmax (j : Fin 4) : ‖u j‖ ≤ ‖u i‖ := hi j (Finset.mem_univ j)
  have hne : u i ≠ 0 := by
    intro h
    have allzero (j : Fin 4) : u j = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa [h] using hmax j) (norm_nonneg _))
    exact hn.elim (fun e => e (allzero 0)) (fun f =>
      f.elim (fun e => e (allzero 1)) (fun g =>
        g.elim (fun e => e (allzero 2)) (fun e => e (allzero 3))))
  let r := (u i)⁻¹
  have bound (j : Fin 4) : ‖r*u j‖ ≤ 1 := by
    rw [norm_mul, show r = (u i)⁻¹ from rfl, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hne),
      mul_one]
    exact hmax j
  let v (j : Fin 4) := Padic.lift (r*u j) (bound j)
  have eq : (a:ℤ_[p])*(v 0)^3+b*(v 1)^3+c*(v 2)^3+d*(v 3)^3=0 := by
    apply PadicInt.coe_inj.mp
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_zero,
      PadicInt.coe_intCast, v, PadicInt.coe_lift]
    change (a:ℚ_[p])*(r*x)^3+b*(r*y)^3+c*(r*z)^3+d*(r*t)^3 = 0
    linear_combination r^3*he
  have hu : IsUnit (v i) := by
    apply PadicInt.isUnit_iff.mpr
    unfold v
    rw [PadicInt.norm_lift, show r = (u i)⁻¹ from rfl,
      inv_mul_cancel₀ hne, norm_one]
  have hpr : IsUnit (v 0) ∨ IsUnit (v 1) ∨ IsUnit (v 2) ∨ IsUnit (v 3) := by
    fin_cases i
    · exact .inl hu
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr hu))
  exact ⟨⟨v 0,v 1,v 2,v 3,eq,hpr⟩,r,inv_ne_zero hne,rfl,rfl,rfl,rfl⟩

theorem of_soluble (h : Soluble (a : ℚ_[p]) b c d) : Nonempty (LocalPoint p a b c d) := by
  obtain ⟨x,y,z,t,he,hn⟩ := h
  obtain ⟨P,_⟩ := normalize he hn
  exact ⟨P⟩

end LocalPoint

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
