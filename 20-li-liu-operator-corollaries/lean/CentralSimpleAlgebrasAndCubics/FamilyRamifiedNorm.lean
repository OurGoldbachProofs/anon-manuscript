import CentralSimpleAlgebrasAndCubics.FamilyPadicBranches
import CentralSimpleAlgebrasAndCubics.CyclicFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cubic


variable {p : ℕ} [Fact p.Prime]

theorem ramified_integral {m b x y z t : ℤ_[p]}
    (hm : PadicInt.toZMod m ≠ 0) (hb : ∀ c : ZMod p, c^3 ≠ PadicInt.toZMod b)
    (he : x^3 + (p*m)*y^3 + (p*m)^2*z^3 - 3*(p*m)*x*y*z = b*t^3)
    (hu : IsUnit x ∨ IsUnit y ∨ IsUnit z ∨ IsUnit t) : False := by
  have hp : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have dv (s : ℤ_[p]) (h : PadicInt.toZMod s = 0) : (p:ℤ_[p]) ∣ s := by
    rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h
  have he' : PadicInt.toZMod x ^ 3 = PadicInt.toZMod b * PadicInt.toZMod t ^ 3 := by
    simpa [map_ofNat] using congrArg PadicInt.toZMod he
  have ht : PadicInt.toZMod t = 0 := by
    by_contra ht
    apply hb (PadicInt.toZMod x / PadicInt.toZMod t)
    rw [div_pow,div_eq_iff (pow_ne_zero _ ht),he']
  have hx : PadicInt.toZMod x = 0 := by simpa [ht] using he'
  have hyz := (hu.resolve_left (mod_zero.mp hx)).imp_right
    (fun h => h.resolve_right (mod_zero.mp ht))
  obtain ⟨s,rfl⟩ := dv x hx
  obtain ⟨u,rfl⟩ := dv t ht
  have eq : (p:ℤ_[p])^2*s^3 + m*y^3 + p*m^2*z^3 - 3*p*m*s*y*z = b*p^2*u^3 := by
    apply mul_left_cancel₀ hp
    linear_combination he
  have hy : PadicInt.toZMod y = 0 := by
    simpa [map_ofNat,hm] using congrArg PadicInt.toZMod eq
  have hz' := hyz.resolve_left (mod_zero.mp hy)
  obtain ⟨r,rfl⟩ := dv y hy
  have eq' : (p:ℤ_[p])*s^3 + m*p^2*r^3 + m^2*z^3 - 3*p*m*s*r*z = b*p*u^3 := by
    apply mul_left_cancel₀ hp
    linear_combination eq
  have hz : PadicInt.toZMod z = 0 := by
    simpa [map_ofNat,hm] using congrArg PadicInt.toZMod eq'
  exact mod_zero.mp hz hz'

theorem ramified_projective {m b : ℤ_[p]} {x y z t : ℚ_[p]}
    (hm : PadicInt.toZMod m ≠ 0) (hb : ∀ c : ZMod p, c^3 ≠ PadicInt.toZMod b)
    (he : x^3 + (p*(m:ℚ_[p]))*y^3 + (p*(m:ℚ_[p]))^2*z^3 -
      3*(p*(m:ℚ_[p]))*x*y*z = (b:ℚ_[p])*t^3)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) : False := by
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
  apply ramified_integral (x := v 0) (y := v 1) (z := v 2) (t := v 3) hm hb
  · apply PadicInt.coe_inj.mp
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub,
      PadicInt.coe_natCast, v, PadicInt.coe_lift,
      show ((3:ℤ_[p]):ℚ_[p]) = 3 from map_ofNat PadicInt.Coe.ringHom 3]
    change (r*x)^3+(p*(m:ℚ_[p]))*(r*y)^3+(p*(m:ℚ_[p]))^2*(r*z)^3-
      3*(p*(m:ℚ_[p]))*(r*x)*(r*y)*(r*z) = (b:ℚ_[p])*(r*t)^3
    linear_combination r^3*he
  have hu : IsUnit (v i) := by
    apply PadicInt.isUnit_iff.mpr
    unfold v
    rw [PadicInt.norm_lift, show r = (u i)⁻¹ from rfl,
      inv_mul_cancel₀ hne, norm_one]
  fin_cases i
  · exact .inl hu
  · exact .inr (.inl hu)
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr hu))

theorem ramified_nonsplit {m b : ℤ_[p]} {ω : ℚ_[p]}
    (hm : PadicInt.toZMod m ≠ 0) (hb : ∀ c : ZMod p, c^3 ≠ PadicInt.toZMod b)
    (hw : IsPrimitiveRoot ω 3) :
    ¬ Nonempty (Cyclic.Symbol (p*(m:ℚ_[p])) b ω ≃ₐ[ℚ_[p]] Cyclic.Mat ℚ_[p]) := by
  have ha : ∀ s : ℚ_[p], s^3 ≠ p*(m:ℚ_[p]) := by
    intro s hs
    apply ramified_projective (x := -s) (y := 1) (z := 0) (t := 0) hm hb
    · linear_combination -hs
    simp
  have hb' : (b:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr
    (fun e => hb 0 (by rw [e, map_zero, zero_pow (by decide : 3 ≠ 0)]))
  rw [Cyclic.split_iff_cubic ha hb' hw]
  rintro ⟨x,y,z,e⟩
  exact ramified_projective (x := x) (y := y) (z := z) (t := 1) hm hb
    (by simpa only [one_pow, mul_one] using e) (by simp)

end Cubic
end CentralSimpleAlgebrasAndCubics
end
