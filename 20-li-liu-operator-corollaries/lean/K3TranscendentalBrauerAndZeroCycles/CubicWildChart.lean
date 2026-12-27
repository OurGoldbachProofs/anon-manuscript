import K3TranscendentalBrauerAndZeroCycles.CubicLocalHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Cubic
namespace WildChart

open Polynomial

/-- Lift a point with first coordinate one modulo 81, keeping that
coordinate equal to one modulo 27 despite the derivative at three. -/
theorem lift_close (y z t c : ℤ_[3]) (e : 5+9*y^3+10*z^3+12*t^3 = 81*c) :
    ∃ x : ℤ_[3], IsUnit x ∧ PadicInt.toZModPow 3 x = 1 ∧
      5*x^3+9*y^3+10*z^3+12*t^3 = 0 := by
  let f : ℤ_[3][X] := 1215*X^3 + 135*X^2 + 5*X + C c
  have hf (v : ℤ_[3]) : aeval v f = 1215*v^3+135*v^2+5*v+c := by simp [f]
  have hd : aeval c (derivative f) = 3645*c^2+270*c+5 := by
    simp [f,derivative_pow]
    ring
  have hu : IsUnit (aeval c (derivative f)) := by
    by_contra h
    have eq := mod_zero.mpr h
    rw [hd,map_add,map_add,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat] at eq
    generalize PadicInt.toZMod c = a at eq
    revert eq
    fin_cases a <;> decide
  have hn : ¬IsUnit (aeval c f) := by
    rw [← mod_zero,hf,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
      map_ofNat,map_ofNat,map_ofNat]
    generalize PadicInt.toZMod c = a
    fin_cases a <;> decide
  obtain ⟨v,hv,_⟩ := hensels_lemma (F := f) (a := c) (by
    rw [PadicInt.isUnit_iff.mp hu,one_pow]
    exact PadicInt.not_isUnit_iff.mp hn)
  rw [hf] at hv
  refine ⟨1+27*v,?_,?_,?_⟩
  · by_contra h
    have eq := mod_zero.mpr h
    rw [map_add,map_one,map_mul,map_ofNat,show (27:ZMod 3) = 0 by decide,zero_mul,add_zero] at eq
    exact one_ne_zero eq
  · rw [map_add,map_one,map_mul,map_ofNat,show (27:ZMod (3^3)) = 0 by decide,zero_mul,add_zero]
  · linear_combination e + 81*hv

abbrev RingAtThree := QuadraticAlgebra (ZMod (3^3)) (-1) (-1)
abbrev omega : RingAtThree := QuadraticAlgebra.omega

/-- The first numerator in equation (6.10) of Kresch and Tschinkel. -/
def numerator (x y z t : RingAtThree) : RingAtThree :=
  (2*omega-2)*x^3 - 3*omega*x^2*y - 8*omega*x^2*z - 9*omega^2*x*y^2 +
  24*omega*x*y*z + 4*omega*x*z^2 + (-6*omega-21)*y^3 - 12*omega*y*z^2 +
  (-18*omega-14)*z^3 + (4*omega-4)*t^3

def reduce (x : ℤ_[3]) : RingAtThree :=
  algebraMap (ZMod (3^3)) RingAtThree (PadicInt.toZModPow 3 x)

/-- Cross multiplication by the uniformizer. Reduction modulo 27
determines the quotient modulo 9 when the numerator is divisible. -/
def residue (y z t : ℤ_[3]) (a b : ZMod 9) : Prop :=
  ∃ x : ℤ_[3], IsUnit x ∧ PadicInt.toZModPow 3 x = 1 ∧ 5*x^3+9*y^3+10*z^3+12*t^3 = 0 ∧
    ∃ u : RingAtThree, numerator (reduce x) (reduce y) (reduce z) (reduce t) =
      (1+2*omega)*reduce x^3*u ∧ u.re.val % 9 = a.val ∧ u.im.val % 9 = b.val

theorem three_residues :
    residue 0 1 (-2) 5 8 ∧ residue 1 (-2) (-2) 8 2 ∧ residue (-1) 4 1 2 5 := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,hr,he⟩ := lift_close 0 1 (-2) (-1) (by norm_num)
    refine ⟨x,hx,hr,he,⟨14,26⟩,?_⟩
    simp only [reduce,hr,map_zero,map_one,map_neg,map_ofNat]
    decide +kernel
  · obtain ⟨x,hx,hr,he⟩ := lift_close 1 (-2) (-2) (-2) (by norm_num)
    refine ⟨x,hx,hr,he,⟨17,11⟩,?_⟩
    simp only [reduce,hr,map_one,map_neg,map_ofNat]
    decide +kernel
  · obtain ⟨x,hx,hr,he⟩ := lift_close (-1) 4 1 8 (by norm_num)
    refine ⟨x,hx,hr,he,⟨2,5⟩,?_⟩
    simp only [reduce,hr,map_one,map_neg,map_ofNat]
    decide +kernel

theorem quotient_unique {u v : RingAtThree} (e : (1+2*omega)*u = (1+2*omega)*v) :
    u.re.val % 9 = v.re.val % 9 ∧ u.im.val % 9 = v.im.val % 9 := by
  have h := congrArg (fun a => (1+2*omega)*a) e
  change (1+2*omega)*((1+2*omega)*u) = (1+2*omega)*((1+2*omega)*v) at h
  rw [← mul_assoc,← mul_assoc,← sq,show (1+2*omega)^2 = -3 by decide,
    neg_mul,neg_mul,neg_inj] at h
  have step : ∀ a b : ZMod (3^3), 3*a = 3*b → a.val % 9 = b.val % 9 := by decide +kernel
  constructor
  · apply step
    simpa [show (3 : RingAtThree).re = 3 by decide,
      show (3 : RingAtThree).im = 0 by decide] using congrArg QuadraticAlgebra.re h
  · apply step
    simpa [show (3 : RingAtThree).re = 3 by decide,
      show (3 : RingAtThree).im = 0 by decide] using congrArg QuadraticAlgebra.im h

/-- The six entries printed in (9.5), in the basis 1, zeta. -/
def listed (u : RingAtThree) : Prop :=
  (u.re.val % 9 = 0 ∨ u.re.val % 9 = 3) ∧
  (u.im.val % 9 = 1 ∨ u.im.val % 9 = 4 ∨ u.im.val % 9 = 7)

theorem omitted_residue :
    ∃ x : ℤ_[3], IsUnit x ∧ 5*x^3+10+12*(-2)^3 = 0 ∧
      ∃ u : RingAtThree, numerator (reduce x) 0 1 (-2) = (1+2*omega)*(reduce x)^3*u ∧
        ∀ v : RingAtThree, numerator (reduce x) 0 1 (-2) = (1+2*omega)*(reduce x)^3*v →
          ¬listed v := by
  obtain ⟨x,hx,hr,he,u,hu,hre,_⟩ := three_residues.1
  refine ⟨x,hx,by simpa using he,u,?_,?_⟩
  · simpa only [reduce,map_zero,map_one,map_neg,map_ofNat] using hu
  · intro v hv h
    simp only [reduce,hr,map_zero,map_one,map_neg,map_ofNat,one_pow,mul_one] at hu
    simp only [reduce,hr,map_one,one_pow,mul_one] at hv
    have e := (quotient_unique (hu.symm.trans hv)).1
    rw [hre,show (5 : ZMod 9).val = 5 by decide] at e
    rcases h.1 with h | h <;> omega

theorem norm_identity {K : Type*} [CommRing K] {q a : K}
    (hq : q^2+q+1 = 0) (ha : 3*a = 2) :
    1+a*(-(1+2*q))^3 = 3+4*q := by
  linear_combination (1+2*q)*ha - 4*a*(1+2*q)*hq

/-- Each of the three additional residues is zeta times a scalar
multiple of 3 + 4 zeta. This last factor is a cubic norm. -/
theorem cosets :
    let q : QuadraticAlgebra (ZMod 9) (-1) (-1) := QuadraticAlgebra.omega
    let a := q*(3+4*q)
    a = ⟨5,8⟩ ∧ 7*a = ⟨8,2⟩ ∧ 4*a = ⟨2,5⟩ ∧
    1 + 2 * (1+2*q) = 3+4*q ∧ (1+2*q)^2 = -3 := by decide +kernel

end WildChart
end Cubic
end K3TranscendentalBrauerAndZeroCycles
end

