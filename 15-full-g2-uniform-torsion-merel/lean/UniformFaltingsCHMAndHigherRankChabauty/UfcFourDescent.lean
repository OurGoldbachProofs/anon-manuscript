import UniformFaltingsCHMAndHigherRankChabauty.UfcCubes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

theorem factorNine {a b c : ℤ} (h : a^3 + b^3 = 4*c^3) :
    3 ∣ c ∧ 3 ∣ a+b := by
  have hh : ∀ x y z : ZMod 9, x^3+y^3 = 4*z^3 → 3*z = 0 ∧ 3*(x+y) = 0 := by
    decide +kernel
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at h9
  obtain ⟨hu,hv⟩ := hh _ _ _ h9
  have hu' : (9 : ℤ) ∣ 3*c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hu)
  have hv' : (9 : ℤ) ∣ 3*(a+b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (by push_cast; exact hv)
  omega

theorem factorFour {a b c : ℤ} (hp : IsCoprime a b) (h : a^3 + b^3 = 4*c^3) :
    4 ∣ a+b := by
  have hh : ∀ x y : ZMod 4, x^3+y^3 = 0 → x+y = 0 ∨ (2*x = 0 ∧ 2*y = 0) := by decide
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  rw [show (4 : ZMod 4) = 0 by decide,zero_mul] at h4
  rcases hh _ _ h4 with h1|⟨h1,h2⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact h1)
  have hx : (4 : ℤ) ∣ 2*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact h1)
  have hy : (4 : ℤ) ∣ 2*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact h2)
  exact (Int.prime_two.not_isUnit (hp.isUnit_of_dvd' (by omega : 2 ∣ a) (by omega))).elim

theorem reducePrimitive {a b c : ℤ} (hp : IsCoprime a b) (hc : c ≠ 0)
    (h : a^3 + b^3 = 4*c^3) : Smaller c := by
  have h4 := factorFour hp h
  obtain ⟨⟨k,rfl⟩,⟨l,hl⟩⟩ := factorNine h
  have hk : k ≠ 0 := right_ne_zero_of_mul hc
  have hb : IsCoprime b (3*l) := by rw [← hl]; simpa using hp.symm.add_mul_left_right 1
  have hh : l * (b^2 + 3*(l^2-l*b)) = 12*k^3 := by
    rw [show a = 3*l-b by linarith] at h
    linarith
  have he : IsCoprime (3 : ℤ) (b^2 + 3*(l^2-l*b)) :=
    hb.of_mul_right_left.symm.pow_right.add_mul_left_right _
  have hl3 : 3 ∣ l := he.dvd_of_dvd_mul_right ⟨4*k^3,by rw [hh]; ring⟩
  obtain ⟨D,hD⟩ : (12 : ℤ) ∣ l := by omega
  have hp' : IsCoprime b (3*(4*D)) := by
    rw [show 3*(4*D) = l by linarith]
    exact hb.of_mul_right_right
  apply descendPrimitive hp' hk
  rw [hD] at hh
  linarith

theorem shrinkCommon {a b c : ℤ} (hp : ¬ IsCoprime a b) (hc : c ≠ 0)
    (h : a^3 + b^3 = 4*c^3) : Smaller c := by
  rw [Int.isCoprime_iff_nat_coprime] at hp
  obtain ⟨p,hp',ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hp
  obtain ⟨x,rfl⟩ := Int.natCast_dvd.mpr ha
  obtain ⟨y,rfl⟩ := Int.natCast_dvd.mpr hb
  have hpr : Prime (p : ℤ) := by simpa [Int.prime_iff_natAbs_prime] using hp'
  have hd : (p : ℤ) ∣ c := by
    have hd' : (p : ℤ) ∣ 4*c^3 := ⟨(p : ℤ)^2*(x^3+y^3),by rw [← h]; ring⟩
    rcases hpr.dvd_mul.mp hd' with h4|h3
    · have h2 : (p : ℤ) ∣ 2 := hpr.dvd_of_dvd_pow (n := 2) (by norm_num; exact h4)
      have hp2 : p = 2 := by
        have hh : p ∣ 2 := Int.natCast_dvd_natCast.mp (by norm_num; exact h2)
        exact le_antisymm (Nat.le_of_dvd (by decide) hh) hp'.two_le
      rw [hp2] at h ⊢
      norm_num at h
      change (2 : ℤ) ∣ c
      apply Int.prime_two.dvd_of_dvd_pow (n := 3)
      exact ⟨x^3+y^3,by linarith⟩
    · exact hpr.dvd_of_dvd_pow h3
  obtain ⟨t,rfl⟩ := hd
  have ht := right_ne_zero_of_mul hc
  refine ⟨x,y,t,ht,?_,?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ht) hp'.one_lt
  · apply mul_left_cancel₀ (pow_ne_zero 3 hpr.ne_zero)
    linear_combination h

theorem noFourCubes (a b c : ℤ) (hc : c ≠ 0) (h : a^3 + b^3 = 4*c^3) : False := by
  have hs : Smaller c := by
    by_cases hp : IsCoprime a b
    · exact reducePrimitive hp hc h
    · exact shrinkCommon hp hc h
  obtain ⟨x,y,t,ht,_,he⟩ := hs
  exact noFourCubes x y t ht he
termination_by c.natAbs

theorem noFourRational (x y : ℚ) : x^3 + y^3 ≠ 4 := by
  intro h
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  rw [← x.num_div_den,← y.num_div_den] at h
  field_simp at h
  apply noFourCubes (x.num*y.den) (y.num*x.den) ((x.den : ℤ)*y.den) (by positivity)
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination h

end Ufc
