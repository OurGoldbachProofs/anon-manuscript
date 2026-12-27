import K3HassePrincipleAndAllOrderFibrations.KhfEisenLaw
import K3HassePrincipleAndAllOrderFibrations.KhfEisenCharacterThree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Eisen

/-!
For the radicand eighteen the two local character constraints can be expressed as
a joint condition modulo two and nine. The generator of the kernel at nine is
`2 - w`, whose cube is `1 - 18*w`.
-/

def ramified : E →+* ZMod 3 := evalRoot 1 (by decide)

lemma ramified_apply (x : E) : ramified x = (x.re : ZMod 3) + x.im := by
  conv => lhs; arg 2; rw [asPair x]
  rw [map_add, map_mul, map_intCast, map_intCast, ramified, eval_root, mul_one]

abbrev ninth := Ideal.Quotient.mk (Ideal.span {(9 : E)})

lemma ninth_eq (x y : E) : ninth x = ninth y ↔
    (9 : ℤ) ∣ x.re - y.re ∧ (9 : ℤ) ∣ x.im - y.im := by
  rw [ninth, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have h9 : (9:E).re = 9 := rfl
  have h0 : (9:E).im = 0 := rfl
  constructor
  · rintro ⟨t,ht⟩
    have h₁ := congrArg QuadraticAlgebra.re ht
    have h₂ := congrArg QuadraticAlgebra.im ht
    exact ⟨⟨t.re, by simpa [h9,h0] using h₁⟩, ⟨t.im, by simpa [h9,h0] using h₂⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩, by apply QuadraticAlgebra.ext <;> simp [ha,hb,h9,h0]⟩

/-- The joint congruence condition for elements prime to two and three. -/
def Ray (z : E) : Prop :=
  ramified z ≠ 0 → reduce z ≠ 0 →
    ∃ (i j : ℕ) (a : ℤ), reduce z = reduce w ^ i ∧
      ninth z = ninth (a : E) * ninth w ^ i * ninth (2 - w) ^ j

lemma ray_mul (x y : E) (hx : Ray x) (hy : Ray y) : Ray (x * y) := by
  intro hn h₂
  rw [map_mul] at hn h₂
  obtain ⟨i,j,a,ha,h⟩ := hx (left_ne_zero_of_mul hn) (left_ne_zero_of_mul h₂)
  obtain ⟨k,l,b,hb,g⟩ := hy (right_ne_zero_of_mul hn) (right_ne_zero_of_mul h₂)
  refine ⟨i+k, j+l, a*b, by rw [map_mul,ha,hb,pow_add], ?_⟩
  rw [map_mul,h,g,Int.cast_mul,map_mul,pow_add,pow_add]
  ring

lemma ray_int (a : ℤ) : Ray (a : E) := by
  intro _ hn
  have odd : ¬(2 : ℤ) ∣ a := by
    rintro ⟨t,rfl⟩
    have h0 : (2 : Four) = 0 := by simpa using CharP.cast_eq_zero Four 2
    rw [map_intCast,Int.cast_mul,Int.cast_ofNat,h0,zero_mul] at hn
    exact hn rfl
  exact ⟨0,0,a,by rw [map_intCast,cast_odd odd,pow_zero], by simp⟩

lemma ray_omega : Ray w := by
  intro _ _
  exact ⟨1,0,1,by simp, by simp⟩

lemma ray_lambda : Ray (1-w) := by
  intro hn
  exact (hn (by rw [ramified,map_sub,map_one,eval_root,sub_self])).elim

lemma cubeImaginary (x : E) (hx : ramified x ≠ 0) : (9 : ℤ) ∣ (x^3).im := by
  have aux : ∀ a b : ZMod 3, a + b ≠ 0 → a*b*(a-b) = 0 := by decide
  rw [ramified_apply] at hx
  have h : (3 : ℤ) ∣ x.re*x.im*(x.re-x.im) := by
    rw [show (3 : ℤ) = (↑(3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact aux _ _ hx
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  linear_combination 3 * hu

lemma ray_cube (x : E) : Ray (x ^ 3) := by
  intro hr ht
  rw [map_pow] at hr ht
  have hn : ramified x ≠ 0 := fun e => hr (by rw [e]; decide)
  have hm : reduce x ≠ 0 := fun e => ht (by rw [e, zero_pow (by decide : 3 ≠ 0)])
  refine ⟨0,0,(x^3).re, by rw [map_pow,reduce_cube _ hm,pow_zero], ?_⟩
  rw [pow_zero,pow_zero,mul_one,mul_one,ninth_eq]
  simpa using cubeImaginary x hn

lemma kernelGenerator (k : ℕ) (hk : k < 3) :
    ninth w ^ k * ninth (2-w) ^ k = ninth (1 + 3*(k:E)*w) := by
  rw [← map_pow, ← map_pow, ← map_mul, ninth_eq]
  interval_cases k <;> decide

lemma ray_primary (z : E) {k : ℕ} (hk : k < 3)
    (ht : reduce z = reduce w ^ k) (hr : (3:ℤ) ∣ z.re + 1)
    (hi : z.im ≡ -3 * (k : ℤ) [ZMOD 9]) : Ray z := by
  intro _ _
  refine ⟨k,k,z.re,ht,?_⟩
  rw [mul_assoc,kernelGenerator k hk,← map_mul,ninth_eq]
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hi
  have h₃ : (3:E).re = 3 := rfl
  have h₀ : (3:E).im = 0 := rfl
  constructor
  · simp [h₀,show (1:E).re = 1 from rfl]
  · refine ⟨-b - a*k, ?_⟩
    simp [h₃,h₀,show (1:E).im = 0 from rfl]
    linear_combination -hb - 3*(k:ℤ)*ha

end Eisen
end K3HassePrincipleAndAllOrderFibrations
