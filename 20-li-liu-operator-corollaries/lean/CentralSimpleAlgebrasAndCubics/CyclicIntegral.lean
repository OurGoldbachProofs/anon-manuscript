import CentralSimpleAlgebrasAndCubics.CyclicPeriod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

theorem uniform_norm {K : Type*} [Field K] [CharZero K] {a b r : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : IsPrimitiveRoot r 3)
    (h : Nonempty (Symbol a b r ≃ₐ[K] Mat K)) :
    ∃ x y z : K, x^3+a*y^3+a^2*z^3-3*a*x*y*z=b := by
  by_cases hc : ∃ s : K, s^3=a
  · obtain ⟨s,rfl⟩ := hc
    have hs : s ≠ 0 := by simpa using ha
    refine ⟨(b+2)/3,(b-1)/(3*s),(b-1)/(3*s^2),?_⟩
    field_simp
    ring
  push Not at hc
  exact (split_iff_cubic hc hb hr).mp h

theorem integral_norm {O K : Type*} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] {d b : O} {u v w : K}
    (e : u^3+algebraMap O K d*v^3+algebraMap O K d^2*w^3-
      3*algebraMap O K d*u*v*w=algebraMap O K b) :
    ∃ x y z t : O, t ≠ 0 ∧ x^3+d*y^3+d^2*z^3-3*d*x*y*z=b*t^3 := by
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors O) (![u,v,w] : Fin 3 → K)
  obtain ⟨x,hx⟩ := ht 0
  obtain ⟨y,hy⟩ := ht 1
  obtain ⟨z,hz⟩ := ht 2
  change algebraMap O K x = (t:O) • u at hx
  change algebraMap O K y = (t:O) • v at hy
  change algebraMap O K z = (t:O) • w at hz
  refine ⟨x,y,z,t,nonZeroDivisors.ne_zero t.prop,?_⟩
  apply IsFractionRing.injective O K
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,hx,hy,hz,Algebra.smul_def]
  linear_combination (algebraMap O K (t:O))^3*e

theorem integral_norm_of_split {O K : Type*} [CommRing O] [IsDomain O] [Field K]
    [CharZero K] [Algebra O K] [IsFractionRing O K] {d b : O} {r a c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : IsPrimitiveRoot r 3)
    (e : algebraMap O K d * c^3 = a)
    (h : Nonempty (Symbol a (algebraMap O K b) r ≃ₐ[K] Mat K)) :
    ∃ x y z t : O, t ≠ 0 ∧ x^3+d*y^3+d^2*z^3-3*d*x*y*z=b*t^3 := by
  obtain ⟨x,y,z,hz⟩ := uniform_norm ha (mt IsFractionRing.to_map_eq_zero_iff.mp hb) hr h
  rw [← e] at hz
  apply integral_norm (u := x) (v := c*y) (w := c^2*z)
  linear_combination hz

end Cyclic
end CentralSimpleAlgebrasAndCubics
