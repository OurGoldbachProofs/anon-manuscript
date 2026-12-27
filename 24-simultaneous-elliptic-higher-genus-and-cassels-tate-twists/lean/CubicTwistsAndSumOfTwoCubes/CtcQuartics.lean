module
public import CubicTwistsAndSumOfTwoCubes.CtcSquareClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma integer_square {m : ℤ} {q : ℚ} (he : q^2 = (m:ℚ)) : ∃ z : ℤ, z^2 = m := by
  have h := congrArg Rat.den he
  rw [Rat.den_pow, Rat.den_intCast, Nat.pow_eq_one] at h
  have e := (Rat.den_eq_one_iff q).mp (h.resolve_right (by decide))
  refine ⟨q.num,?_⟩
  rw [← e] at he
  exact_mod_cast he

lemma quartic_integer (s r : ℚ) (a b c : ℤ)
    (e : r^2 = a*s^4 + b*s^2 + c) :
    ∃ z : ℤ, z^2 = a*s.num^4 + b*s.num^2*s.den^2 + c*s.den^4 := by
  apply integer_square (q := r*s.den^2)
  push_cast
  have h := Rat.num_div_den s
  have hd := Rat.den_pos s
  rw [mul_pow,e]
  conv_lhs => lhs; rw [← h]
  field_simp

lemma not_both (s : ℚ) {p : ℕ} (hp : p.Prime) (hd : p ∣ s.den) :
    ¬(p : ℤ) ∣ s.num := by
  rw [Int.natCast_dvd]
  intro he
  exact hp.not_dvd_one (s.reduced.gcd_eq_one ▸ Nat.dvd_gcd he hd)

lemma at_eight (a b z : ZMod 8) (h : z^2 = a^4 + 9*a^2*b^2 + 27*b^4) :
    4*b = 0 := by
  revert a b z
  decide +kernel

lemma at_twenty_seven (a b z : ZMod 27)
    (h : z^2 = 3*a^4 - 18*a^2*b^2 - 9*b^4) : 9*a = 0 ∧ 9*b = 0 := by
  have units : ∀ i j : ZMod 27, ¬(9*i=0 ∧ 9*j=0) →
      (3*i^4 - 18*i^2*j^2 - 9*j^4 = 18 ∨ 9*(3*i^4 - 18*i^2*j^2 - 9*j^4) = 0 ∧
        3*(3*i^4 - 18*i^2*j^2 - 9*j^4) ≠ 0) := by decide +kernel
  have sq : ∀ t : ZMod 27, ¬(t^2 = 18 ∨ 9*t^2 = 0 ∧ 3*t^2 ≠ 0) := by decide +kernel
  by_contra he
  apply sq z
  rw [h]
  exact units a b he

lemma no_bad_quartic (s r : ℚ) (he : r^2 = 3*s^4-18*s^2-9) : False := by
  obtain ⟨z,hz⟩ := quartic_integer s r 3 (-18) (-9) (by push_cast; linarith)
  have h := congrArg (fun x : ℤ => (x : ZMod 27)) hz
  push_cast at h
  obtain ⟨ha,hb⟩ := at_twenty_seven s.num s.den z (by linear_combination h)
  have ha' : (27:ℤ) ∣ 9*s.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by
    push_cast; exact ha)
  have hb' : 27 ∣ 9*s.den := (ZMod.natCast_eq_zero_iff _ 27).mp (by push_cast; exact hb)
  have hd : (3:ℤ) ∣ s.num := by omega
  exact not_both s Nat.prime_three (by omega) hd

lemma even_denom {s y : ℚ} (hs : s ≠ 0) (he : s^2 + 9 + 27/s^2 = y^2) :
    padicValRat 2 s < 0 := by
  have eq : (y*s)^2 = s^4+9*s^2+27 := by
    field_simp at he
    linarith
  obtain ⟨z,hz⟩ := quartic_integer s (y*s) 1 9 27 (by push_cast; linarith)
  have h := congrArg (fun x : ℤ => (x : ZMod 8)) hz
  push_cast at h
  have hb := at_eight s.num s.den z (by linear_combination h)
  have hd : 8 ∣ 4*s.den := (ZMod.natCast_eq_zero_iff _ 8).mp (by push_cast; exact hb)
  have hd' : 2 ∣ s.den := by omega
  have hm := Nat.prime_two.factorization_pos_of_dvd s.den_ne_zero hd'
  rw [padicValRat_def,padicValInt.eq_zero_of_not_dvd (not_both s Nat.prime_two hd'),
    ← Nat.factorization_def _ Nat.prime_two]
  omega

lemma dual_square {x y : ℚ} (hp : 0 < x) (h : x - 18 - 27/x = y^2) :
    ∃ w : ℚ, w ≠ 0 ∧ x = w^2 := by
  rcases square_or_three (b := -27) (-18) (by decide) hp (.inr rfl)
    (by push_cast; rw [neg_div]; linarith : x + ((-18 : ℤ):ℚ) + -27/x = y^2) with ⟨w,e⟩|⟨w,e⟩
  · exact ⟨w,by rintro rfl; linarith,e⟩
  exfalso
  apply no_bad_quartic w (y*w)
  rw [e] at h
  have : w ≠ 0 := by rintro rfl; linarith
  field_simp at h
  linarith

end CubicTwistsAndSumOfTwoCubes
