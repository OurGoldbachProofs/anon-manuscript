import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyValueBalanced
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

variable {L : List ℕ} {q : ℕ} {M x y z t u v : ℤ}

theorem value_two (hu : (2:ℤ) ∣ u) (hv : (2:ℤ) ∣ v) (h : ¬(2:ℤ) ∣ M*y) :
    reduce (value M u v y z t) = 1 := by
  have hm := cast_odd (show ¬(2:ℤ) ∣ M from fun e => h (dvd_mul_of_dvd_left e _))
  have hy := cast_odd (show ¬(2:ℤ) ∣ y from fun e => h (dvd_mul_of_dvd_right e _))
  have h2 : (2:Four) = 0 := by simpa using (CharP.cast_eq_zero Four 2)
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  simp [value, residual, mixed, map_ofNat, h2, hm, hy]

theorem value_twist (ρ : E →+* ZMod q) (hm : (q:ℤ) ∣ M) (hv : (q:ℤ) ∣ v)
    (u y z t : ℤ) :
    ρ (twist (value M u v y z t)) = ρ w * (-((u:ZMod q)*t^3))^3 := by
  have hM := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
  have hV := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
  have hw : star w = w^2 := by apply QuadraticAlgebra.ext <;> decide
  have hw3 : ρ w ^ 3 = 1 := by rw [← map_pow, w_cube, map_one]
  rw [twist,norm_star_mul]
  simp [value, residual, mixed, hw, hM, hV]
  linear_combination -(ρ w)*(u:ZMod q)^3*t^9 * hw3

theorem value_residue [Fact q.Prime] (ρ : E →+* ZMod q) (hq : q % 9 = 4)
    (hm : (q:ℤ) ∣ M) (hv : (q:ℤ) ∣ v) (ht : ¬(q:ℤ) ∣ u*t) (y z : ℤ) :
    ρ (twist (value M u v y z t)) ≠ 0 ∧
    ρ (twist (value M u v y z t))^((q-1)/3) = ρ w := by
  have hu : (u:ZMod q) ≠ 0 := fun e =>
    ht (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e) _)
  have ht' : (t:ZMod q) ≠ 0 := fun e =>
    ht (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e) _)
  have hne := neg_ne_zero.mpr (mul_ne_zero hu (pow_ne_zero 3 ht'))
  rw [value_twist ρ hm hv]
  refine ⟨mul_ne_zero ((root_prim (by omega : q ≠ 3) ρ).ne_zero (by decide))
    (pow_ne_zero _ hne),?_⟩
  rw [mul_pow, modPower hq hne, mul_one,
    show (q-1)/3 = 3*((q-1)/9)+1 by omega, pow_succ, pow_mul, ← map_pow, w_cube,
    map_one, one_pow, one_mul]

theorem family_value (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length) (hs : Family ℚ L) :
    ∃ F : E, Balanced (rad L) F ∧ reduce F = 1 ∧ Clean L F ∧ Trace L F (w^L.length) := by
  obtain ⟨x,y,z,t,u,v,he,hv,hp,hmy,hu2,hv2,hq,hu⟩ := primitiveFamily h hn hk hs
  have M : (L.prod:ℤ) ∣ (rad L : ℤ) := by
    rw [rad, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hb : Balanced (rad L) (value L.prod u v y z t) := by
    apply value_balanced hp M hu <;>
      rw [rad, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> assumption
  have eval (q : ℕ) (hq' : q ∈ L) (ρ : E →+* ZMod q) :
      ρ (twist (value L.prod u v y z t)) ≠ 0 ∧
      ρ (twist (value L.prod u v y z t))^((q-1)/3) = ρ w := by
    have : Fact q.Prime := ⟨(h q hq').1⟩
    obtain ⟨n,hm,_⟩ := list_split h hn hq'
    exact value_residue ρ (h q hq').2.1 ⟨n,hm⟩ (hq q hq').1 (hq q hq').2 y z
  exact ⟨_,hb,value_two hu2 hv2 hmy,fun p hq' ρ => (eval p hq' ρ).1,
    trace_const h w_cube (fun p hq' ρ => (eval p hq' ρ).2)⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
