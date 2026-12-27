import QuadraticFormsAndSpinorGenera.SpinorPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

theorem split_norm (hp : p % 4 = 1) {t : ℚ_[p]} (ht : t ≠ 0) : NormI t := by
  obtain ⟨a,ha⟩ := (FiniteField.isSquare_neg_one_iff (F := ZMod p)).mpr
    (by rw [ZMod.card, hp]; decide)
  let A := (a.val : ℤ_[p])
  have hA : PadicInt.toZMod A = a := by simp [A]
  have hU : IsUnit A := by
    by_contra hn
    have hz := hA.symm.trans (mod_zero.mpr hn)
    rw [hz,zero_mul] at ha
    exact neg_ne_zero.mpr one_ne_zero ha
  have hv : ¬ IsUnit (A^2-(-1)) := by
    rw [← mod_zero, map_sub, map_pow, map_neg, map_one, hA, sq, ← ha, sub_self]
  obtain ⟨u,hu⟩ := root_lift (a := A) (x := -1) (by
    rw [PadicInt.isUnit_iff.mp ((two_unit (by omega)).mul hU), one_pow]
    exact PadicInt.not_isUnit_iff.mp hv)
  have hu' : (u : ℚ_[p])^2 = -1 := by
    rw [← PadicInt.coe_pow,hu,PadicInt.coe_neg,PadicInt.coe_one]
  refine ⟨ht,(t+1)/2,((u : ℚ_[p])*(t-1))/2,?_⟩
  rw [div_pow,div_pow,mul_pow,hu']
  ring

def FourClasses (t : ℚ_[2]) : Prop :=
  t ≠ 0 ∧ ∃ s : ℚ_[2], t = s^2 ∨ t = 2*s^2 ∨ t = 5*s^2 ∨ t = 10*s^2

theorem dyadic_data {x : ℤ_[2]} (h : ∃ r : ℤ_[2], x = 1+r^2) :
    ∃ e d : ℕ, (e = 1 ∨ e = 2) ∧ (d = 1 ∨ d = 5) ∧
      ∃ y : ℤ_[2], x = e*y ∧ PadicInt.toZModPow 3 y = d := by
  obtain ⟨r,rfl⟩ := h
  have ht : ∀ z : ZMod (2^4), 1+z^2 = 1 ∨ 1+z^2 = 2 ∨ 1+z^2 = 5 ∨ 1+z^2 = 10 :=
    by decide +kernel
  have mid : ∃ e d f : ℕ, (e = 1 ∨ e = 2) ∧ (d = 1 ∨ d = 5) ∧ e*f=16 ∧ 8 ∣ f ∧
      PadicInt.toZModPow 4 (1+r^2) = ↑(e*d) := by
    rw [map_add,map_one,map_pow]
    rcases ht (PadicInt.toZModPow 4 r) with he|he|he|he
    · exact ⟨1,1,16,by decide,by decide,by decide,by decide,by rw [he]; decide⟩
    · exact ⟨2,1,8,by decide,by decide,by decide,by decide,by rw [he]; decide⟩
    · exact ⟨1,5,16,by decide,by decide,by decide,by decide,by rw [he]; decide⟩
    · exact ⟨2,5,8,by decide,by decide,by decide,by decide,by rw [he]; decide⟩
  obtain ⟨e,d,f,he,hd,hf,hf',hh⟩ := mid
  have hu : (1+r^2)-↑(e*d) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 4) := by
    rw [RingHom.mem_ker, map_sub, map_natCast,hh,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hu
  obtain ⟨k,hk⟩ := hu
  refine ⟨e,d,he,hd,d+f*k,?_,?_⟩
  · have hv : (e : ℤ_[2])*f = ((2:ℕ) : ℤ_[2])^4 := by
      rw [← Nat.cast_mul, hf]; norm_num
    rw [Nat.cast_mul] at hk
    linear_combination hk - k*hv
  · have hz : (f : ZMod (2^3)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hf'
    rw [map_add,map_mul,map_natCast,map_natCast,hz,zero_mul,add_zero]

theorem dyadic_classes_le {a b : ℚ_[2]} (ht : a^2+b^2 ≠ 0) (hb : ‖b‖ ≤ ‖a‖) :
    FourClasses (a^2+b^2) := by
  have ha : a ≠ 0 := by
    intro ha
    have hz : b = 0 := norm_le_zero_iff.mp (by simpa [ha] using hb)
    exact ht (by rw [ha,hz]; ring)
  let r : ℤ_[2] := ⟨b/a,by
    change ‖b/a‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr ha)).mpr hb⟩
  obtain ⟨e,d,he,hd,y,hy,hy'⟩ := dyadic_data (x := 1+r^2) ⟨r,rfl⟩
  obtain ⟨s,hs⟩ := dyadic_one (x := d*y) (by
    rw [map_mul,map_natCast,hy']
    rcases hd with hd|hd <;> rw [hd] <;> decide +kernel)
  have hx : 1+(b/a)^2 = (e:ℚ_[2])*y := by
    have hv := congrArg (fun x : ℤ_[2] ↦ (x : ℚ_[2])) hy
    simpa only [PadicInt.coe_add,PadicInt.coe_one,PadicInt.coe_pow,PadicInt.coe_mul,
      PadicInt.coe_natCast] using hv
  have hs' : (s : ℚ_[2])^2 = d*(y:ℚ_[2]) := by
    rw [← PadicInt.coe_pow, hs, PadicInt.coe_mul, PadicInt.coe_natCast]
  have hd0 : (d:ℚ_[2]) ≠ 0 := by
    rcases hd with h|h <;> rw [h] <;> norm_num
  have heq : a^2+b^2 = (e:ℚ_[2])*d * (a*s/d)^2 := by
    calc
      _ = (1+(b/a)^2)*a^2 := by field_simp
      _ = _ := by rw [hx,div_pow,mul_pow,hs']; field_simp
  refine ⟨ht,a*s/d,?_⟩
  rcases he with he|he <;> rcases hd with hd|hd <;> subst e <;> subst d <;>
    norm_num at heq ⊢ <;> tauto

theorem dyadic_classes (t : ℚ_[2]) : NormI t ↔ FourClasses t := by
  constructor
  · rintro ⟨ht,a,b,rfl⟩
    rcases le_total ‖b‖ ‖a‖ with h|h
    · exact dyadic_classes_le ht h
    · rw [add_comm] at ht ⊢
      exact dyadic_classes_le ht h
  · rintro ⟨ht,s,h⟩
    refine ⟨ht,?_⟩
    rcases h with h|h|h|h
    · exact ⟨s,0,by rw [h]; ring⟩
    · exact ⟨s,s,by rw [h]; ring⟩
    · exact ⟨s,2*s,by rw [h]; ring⟩
    · exact ⟨s,3*s,by rw [h]; ring⟩

theorem exact_dyadic (t : ℚ_[2]) :
    (Rotation t ↔ FourClasses t) ∧ (Relative t ↔ FourClasses t) :=
  ⟨(rotation_dyadic t).trans (dyadic_classes t), (relative_iff t).trans (dyadic_classes t)⟩

theorem three_square_table :
    ∀ a b c : ZMod (2^3), a^2+b^2+c^2 ≠ 7 := by decide +kernel

theorem seven_obstruction (m : ℕ) (hm : m % 2 = 1) :
    ¬ ∃ x y z : ℤ_[2], L x y z = 7*(m : ℤ_[2])^2 := by
  rintro ⟨x,y,z,he⟩
  have hh : (m : ZMod (2^3))^2 = 1 := by
    have hu : m ≡ 1 [MOD 2^3] ∨ m ≡ 3 [MOD 2^3] ∨ m ≡ 5 [MOD 2^3] ∨
        m ≡ 7 [MOD 2^3] := by
      unfold Nat.ModEq
      norm_num
      omega
    rcases hu with hu|hu|hu|hu <;>
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hu] <;> decide +kernel
  have hv : (x+y+z)^2+(x-y)^2+(2*z)^2=7*(m : ℤ_[2])^2 := by
    unfold L at he
    linear_combination he
  have hs := congrArg (PadicInt.toZModPow 3) hv
  simp only [map_add,map_pow,map_mul,map_ofNat,map_natCast,hh,mul_one] at hs
  exact three_square_table _ _ _ hs

theorem simultaneous_separation (ps : List ℕ) (h : ∀ p ∈ ps, p % 4 = 1 ∧ p.Prime) :
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y z : ℤ_[p], L x y z = (ps.prod : ℤ_[p])^2) ∧
    (∃ x y z : ℝ, L x y z = (ps.prod : ℝ)^2) ∧
    K (ps.prod : ℤ) 0 0 = (ps.prod : ℤ)^2 ∧
    ¬ SpinorSquare ps.prod ∧ ¬ ∃ x y z : ℤ, L x y z = (ps.prod : ℤ)^2 :=
  ⟨fun p _ ↦ padic_square p _, real_square _, companion_square _,
    spinor_miss ps h, split_miss ps h⟩

end Ternary
end QuadraticFormsAndSpinorGenera
