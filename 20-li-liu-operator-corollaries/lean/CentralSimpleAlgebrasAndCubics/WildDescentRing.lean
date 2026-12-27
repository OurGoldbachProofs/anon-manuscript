import CentralSimpleAlgebrasAndCubics.CasselsPadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

noncomputable section

theorem norm_three_ne {z : LocalE 3} (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  by_cases hi : z.im = 0
  · apply hz
    simp [hi] at h
    exact QuadraticAlgebra.ext h hi
  have e : (2*z.re-z.im)^2 = (-3)*z.im^2 := by linear_combination 4*h
  have vn : PadicInt.valuation (-3:ℤ_[3]) = 1 := by
    have he : (-3:ℤ_[3])^2 = 3^2 := by ring
    have hv := congrArg PadicInt.valuation he
    have v3 : PadicInt.valuation (3:ℤ_[3]) = 1 := by
      simpa using (PadicInt.valuation_p (p:=3))
    rw [PadicInt.valuation_pow, PadicInt.valuation_pow,v3] at hv
    omega
  have hv := congrArg PadicInt.valuation e
  rw [PadicInt.valuation_pow, PadicInt.valuation_mul (by norm_num) (pow_ne_zero _ hi),
    PadicInt.valuation_pow,vn] at hv
  omega

theorem localThreeDomain : IsDomain (LocalE 3) := by
  have : NoZeroDivisors (LocalE 3) := by
    constructor
    intro u v he
    by_contra! h
    have hz := congrArg QuadraticAlgebra.norm he
    rw [map_mul,QuadraticAlgebra.norm_zero] at hz
    exact mul_ne_zero (norm_three_ne h.1) (norm_three_ne h.2) hz
  exact NoZeroDivisors.to_isDomain _

namespace Ramified

def prime : LocalE 3 := 1+2*QuadraticAlgebra.omega

theorem prime_pair : prime = ⟨1,2⟩ := by
  apply QuadraticAlgebra.ext <;> simp [prime,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]

theorem norm_prime : prime.norm = 3 := by
  rw [prime_pair,QuadraticAlgebra.norm_def]
  norm_num

theorem prime_ne : prime ≠ 0 := by
  intro h
  have e := norm_prime
  rw [h,QuadraticAlgebra.norm_zero] at e
  norm_num at e

def rho : LocalE 3 →+* ZMod 3 where
  toFun z := PadicInt.toZMod z.re + PadicInt.toZMod z.im
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_mul,map_add,map_neg,map_one]
    have h : (3:ZMod 3) = 0 := by decide
    linear_combination -(PadicInt.toZMod u.im * PadicInt.toZMod v.im) * h

theorem rho_prime : rho prime = 0 := by
  rw [prime_pair]
  change PadicInt.toZMod (1:ℤ_[3]) + PadicInt.toZMod (2:ℤ_[3]) = 0
  rw [map_one, map_ofNat]
  decide

theorem divide {z : LocalE 3} (hz : rho z = 0) : ∃ w : LocalE 3, z = prime*w := by
  have h : z.re + z.im ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker,map_add]
    exact hz
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨m,hm⟩ := h
  norm_num at hm
  refine ⟨⟨z.im-m,m-z.re⟩,?_⟩
  rw [prime_pair]
  apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  · linear_combination -hm
  · linear_combination -hm

theorem measure_step {t : LocalE 3} (ht : t ≠ 0) :
    t.norm.valuation < (prime*t).norm.valuation := by
  have hp : PadicInt.valuation (3:ℤ_[3]) = 1 := by
    simpa using (PadicInt.valuation_p (p:=3))
  rw [map_mul,norm_prime,PadicInt.valuation_mul (by norm_num) (norm_three_ne ht),hp]
  omega

end Ramified

end

end Cubic
end CentralSimpleAlgebrasAndCubics

