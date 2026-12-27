import CentralSimpleAlgebrasAndCubics.CasselsPadicResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

open Eisen

variable {p : ℕ} [Fact p.Prime]

abbrev LocalE (p : ℕ) [Fact p.Prime] := QuadraticAlgebra ℤ_[p] (-1) (-1)

noncomputable def localChart (P : LocalPoint p 5 9 10 12) : LocalE p :=
  let r := -2*(P.x^3+2*P.t^3) - 8*P.x^2*P.z - 24*P.x*P.y*P.z + 6*P.y^3 -
    12*P.y*P.z^2 + 18*P.z^3
  let s := -4*(P.x^3+2*P.t^3) - 3*P.x^2*P.y - 9*P.x*P.y^2 - 24*P.x*P.y*P.z +
    4*P.x*P.z^2 - 15*P.y^3 + 4*P.z^3
  ⟨r-s,r⟩

noncomputable def localG (P : LocalPoint p 5 9 10 12) : LocalE p := 60 * localChart P

theorem localChart_mod (P : LocalPoint p 5 9 10 12) (n : ℕ) :
    let f := chart (approx n P.x) (approx n P.y) (approx n P.z) (approx n P.t)
    PadicInt.toZModPow n (localChart P).re = (f.re : ZMod (p^n)) ∧
    PadicInt.toZModPow n (localChart P).im = (f.im : ZMod (p^n)) := by
  simp only [localChart, chart, chartRe, chartIm, map_add, map_mul, map_sub, map_pow, map_neg,
    map_ofNat, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, approx_cast, and_self]

theorem close_lift {u : ℤ_[p]} {m : ℤ} {n : ℕ}
    (he : PadicInt.toZModPow n u = (m : ZMod (p^n))) :
    ∃ a : ℤ_[p], u = (m:ℤ_[p]) + (p:ℤ_[p])^n*a := by
  have hd : u - (m:ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, he, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hd
  obtain ⟨a,ha⟩ := hd
  exact ⟨a,by rw [add_comm, ← ha, sub_add_cancel]⟩

theorem close_mod {u : ℤ_[p]} {m : ℤ} {n : ℕ} (hn : 0 < n)
    (he : PadicInt.toZModPow n u = (m : ZMod (p^n))) :
    PadicInt.toZMod u = (m : ZMod p) := by
  obtain ⟨a,ha⟩ := close_lift he
  rw [ha, map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow hn.ne',
    zero_mul, add_zero, map_intCast]

theorem local_chart_two (P : LocalPoint 2 5 9 10 12) :
    PadicInt.toZMod (localChart P).re = 1 ∧ PadicInt.toZMod (localChart P).im = 0 ∧
    localG P = 4 * (15 * localChart P) := by
  obtain ⟨ha,hb⟩ := localChart_mod P 3
  rw [close_mod (by decide) ha, close_mod (by decide) hb]
  have hz := (cassels_two_value P 3 (by decide)).1
  let f := chart (approx 3 P.x) (approx 3 P.y) (approx 3 P.z) (approx 3 P.t)
  change reduce f = 1 at hz
  rw [asPair f, map_add, map_mul, map_intCast, map_intCast, reduce, eval_root] at hz
  have h₁ := congrArg QuadraticAlgebra.re hz
  have h₂ := congrArg QuadraticAlgebra.im hz
  constructor
  · simpa [QuadraticAlgebra.re_one] using h₁
  constructor
  · simpa [QuadraticAlgebra.im_one] using h₂
  unfold localG
  ring

theorem local_chart_three (P : LocalPoint 3 5 9 10 12) :
    ∃ Z : LocalE 3,
      localChart P = (1+2*QuadraticAlgebra.omega)*Z ∧
      localG P = 60*(1+2*QuadraticAlgebra.omega)*Z ∧
      (9:ℤ_[3]) ∣ Z.re ∧ IsUnit Z.im := by
  obtain ⟨hr,hi⟩ := localChart_mod P 3
  obtain ⟨u,hu⟩ := close_lift hr
  obtain ⟨v,hv⟩ := close_lift hi
  obtain ⟨_,z,hz,_,⟨a,ha⟩,hb⟩ := cassels_three_value P 3 (by decide)
  let Z : LocalE 3 := ⟨z.re + 9*(2*v-u),z.im + 9*(v-2*u)⟩
  have h : localChart P = (1+2*QuadraticAlgebra.omega)*Z := by
    rw [show (1+2*w:E) = ⟨1,2⟩ by decide +kernel] at hz
    rw [hz] at hu hv
    rw [show (1+2*QuadraticAlgebra.omega:LocalE 3) = ⟨1,2⟩ by
      apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]]
    apply QuadraticAlgebra.ext
    · rw [hu]
      simp [Z]
      ring
    · rw [hv]
      simp [Z]
      ring
  refine ⟨Z,h,by rw [localG,h,mul_assoc],?_,?_⟩
  · refine ⟨(a:ℤ_[3])+(2*v-u),?_⟩
    simp [Z,ha,mul_add]
  · by_contra h0
    have hv0 := mod_zero.mpr h0
    have h9 : (9:ZMod 3) = 0 := by decide
    have hc : (z.im : ZMod 3) = 0 := by
      simpa only [Z,map_add,map_mul,map_intCast,map_ofNat,h9,zero_mul,add_zero] using hv0
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc)

end Cubic
end CentralSimpleAlgebrasAndCubics

