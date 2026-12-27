import K3HassePrincipleAndAllOrderFibrations.KhfEisenCasselsRay

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Eisen

/-! Cubic reciprocity for the radicand eighteen and the ray obstruction. -/

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

lemma characterEquality (hp : p % 3 = 1) (hc : IsCubeAt 18 p) (h3 : χ ^ 3 = 1) :
    χ 2 = χ 3 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two hp2
  have h₃ : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_three hp3
  obtain ⟨u,hu⟩ := hc
  have he : u^3 = 2 * (3 : ZMod p)^2 := hu.trans (by norm_num)
  have hn : u ≠ 0 := fun h => (mul_ne_zero h₂ (pow_ne_zero 2 h₃))
    (he.symm.trans (by rw [h,zero_pow (by decide : 3 ≠ 0)]))
  have hval (a : ZMod p) (ha : a ≠ 0) : χ a ^ 3 = 1 := by
    rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0), h3, MulChar.one_apply ha.isUnit]
  have h : χ 2 * χ 3 ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, ← he, map_pow, hval u hn]
  calc
    χ 2 = χ 2 * χ 3 ^ 3 := by rw [hval 3 h₃,mul_one]
    _ = χ 3 := by rw [pow_succ,← mul_assoc,h,one_mul]

lemma jacobiPrimary (hp : p % 3 = 1) (h3 : χ ^ 3 = 1) :
    (3:ℤ) ∣ (jacobiSum χ χ).re + 1 := by
  obtain ⟨a,_,ha⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) h3 h3
    (by rw [ZMod.card]; omega) primitive
  have hw : (w-1)^2 = -3*w := by linear_combination w_sq
  rw [ha,hw]
  refine ⟨a.im, ?_⟩
  simp [show (3:E).re = 3 from rfl, show (3:E).im = 0 from rfl,
    show (1:E).re = 1 from rfl,mul_comm]

lemma ray_jacobi (hp : p % 3 = 1) (hc : IsCubeAt 18 p)
    (χ : MulChar (ZMod p) E) (h : χ ≠ 1) (h3 : χ ^ 3 = 1) : Ray (jacobiSum χ χ) := by
  obtain ⟨k,hk,he,hi⟩ := supplement h h3 hp
  refine ray_primary _ hk ?_ (jacobiPrimary hp h3) hi
  rw [atTwo h h3 (by omega) reduce reduce_w, characterEquality hp hc h3, he, map_pow]

theorem ray_of_balanced (z : E) (hn : z ≠ 0) (hz : Balanced 18 z) : Ray z := by
  apply factor_induction Ray ray_mul _ _ ray_omega ray_lambda _ ray_cube _ hn hz
  · simpa using ray_int 1
  · simpa using ray_int (-1)
  · intro n _
    simpa using ray_int n
  · exact fun _ _ h hc χ hn h3 => ray_jacobi h hc χ hn h3

lemma ray_fixed (z : E) (hr : Ray z) (h₃ : ramified z ≠ 0) (h₂ : reduce z = 1) :
    ∃ (k : ℕ) (a : ℤ), k < 3 ∧ ninth z = ninth (a : E) * ninth (2-w) ^ k := by
  obtain ⟨i,j,a,hi,hj⟩ := hr h₃ (h₂.trans_ne one_ne_zero)
  have e : reduce w ^ 3 = 1 := by rw [← map_pow, w_cube, map_one]
  have hdiv : 3 ∣ i := by
    rw [← orderOf_eq_prime e reduce_w]
    exact orderOf_dvd_of_pow_eq_one (hi.symm.trans h₂)
  have hw : ninth w ^ i = 1 := by rw [← map_pow,(primitive.pow_eq_one_iff_dvd i).mpr hdiv,map_one]
  have hgen : ninth (2-w) ^ 3 = 1 := by
    rw [← map_pow, ← map_one ninth, ninth_eq]
    decide
  have hj' : ninth (2-w) ^ j = ninth (2-w) ^ (j % 3) := by
    calc
      _ = ninth (2-w) ^ (j % 3 + 3*(j/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hgen,one_pow,mul_one]
  rw [hw,mul_one,hj'] at hj
  exact ⟨j%3,a,Nat.mod_lt _ (by decide),hj⟩

theorem cassels_reciprocity (z : E) (hz : Balanced 18 z) (h2 : reduce z = 1)
    (him : (9:ℤ) ∣ z.re) (hu : ¬ (3:ℤ) ∣ z.im) : False := by
  have hn : z ≠ 0 := by intro h; rw [h,map_zero] at h2; exact zero_ne_one h2
  have h₃ : ramified z ≠ 0 := by
    have ha : (z.re : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (by norm_num; omega)
    rw [ramified_apply,ha,zero_add,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hu
  obtain ⟨k,a,hk,he⟩ := ray_fixed z (ray_of_balanced z hn hz) h₃ h2
  rw [← map_pow,← map_mul,ninth_eq] at he
  have h₁ : (2-w:E) = ⟨2,-1⟩ := by apply QuadraticAlgebra.ext <;> decide
  have h₂ : (2-w:E)^2 = ⟨3,-5⟩ := by apply QuadraticAlgebra.ext <;> decide
  interval_cases k
  · simp at he; omega
  · rw [pow_one,h₁] at he; simp at he; omega
  · rw [h₂] at he; simp at he; omega

end Eisen
end K3HassePrincipleAndAllOrderFibrations
