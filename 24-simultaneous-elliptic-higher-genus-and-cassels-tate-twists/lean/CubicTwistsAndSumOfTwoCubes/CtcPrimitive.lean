module
public import CubicTwistsAndSumOfTwoCubes.CtcFamilies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def single (p n : ℕ) : Prop := p.Prime ∧ (n = p ∨ n = p^2) ∧
  (p%3 = 2 ∨ p = 3) ∧ n%9 ≠ 0 ∧ n%9 ≠ 1 ∧ n%9 ≠ 8

lemma single_free {n p : ℕ} (hs : single p n) : CubeFree n := by
  obtain ⟨hp,h,_⟩ := hs
  rcases h with rfl|rfl
  · exact free_prime hp
  refine ⟨pow_pos hp.pos _,fun q _ => ?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases e : p = q
  · subst q; rw [hp.factorization_self]; decide
  simp [hp.factorization,e]

lemma clear_cubes {n : ℕ} (hf : CubeFree n) {a b : ℤ} {c : ℚ}
    (h : (a:ℚ)^3 + (b:ℚ)^3 = n*c^3) : ∃ z : ℤ, a^3+b^3 = n*z^3 := by
  have hn := hf.1
  have he : c^3 = Rat.divInt (a^3+b^3) n := by
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
    linarith
  have hd : c.den^3 ∣ n := by
    rw [← Rat.den_pow,he]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h1 : c.den = 1 := by
    by_contra e
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
    have hpn := (pow_dvd_pow_of_dvd hpd 3).trans hd
    have hl := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero) hn.ne').mpr hpn p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self] at hl
    have := hf.2 p hp
    omega
  rw [← (Rat.den_eq_one_iff c).mp h1] at h
  exact ⟨c.num, by exact_mod_cast h⟩

lemma primitive_ratio {n : ℕ} (hf : CubeFree n) {x y : ℚ} (hy : y ≠ 0)
    (h : x^3+y^3=n) :
    ∃ a b c : ℤ, IsCoprime a b ∧ a^3+b^3=n*c^3 ∧
       (a:ℚ)+b ≠ 0 ∧ (x-y)/(x+y) = ((a:ℚ)-b)/(a+b) := by
  let q := x/y
  have hb := q.den_pos
  have e : x*(q.den:ℚ) = q.num*y := by
    have := Rat.mul_den_eq_num q
    change x/y * _ = _ at this
    field_simp at this
    linarith
  have eq : (q.num:ℚ)^3+q.den^3 = n*((q.den:ℚ)/y)^3 := by
    field_simp
    rw [← h]
    grind +ring
  obtain ⟨c,hc⟩ := clear_cubes hf (a := q.num) (b := q.den) (c := (q.den:ℚ)/y)
    (by simpa using eq)
  have hd := sum_ne hf.1 h
  have hs : (q.num:ℚ)+q.den ≠ 0 := by
    intro hz
    apply (mul_ne_zero hd (show (q.den:ℚ) ≠ 0 by positivity))
    linear_combination e + y*hz
  refine ⟨q.num,q.den,c,Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced),
    hc,by simpa using hs,?_⟩
  push_cast
  field_simp
  linarith

lemma prime_on_sum {n p : ℕ} (hs : single p n) {a b c : ℤ}
    (he : a^3+b^3 = n*c^3) : (p:ℤ) ∣ a+b := by
  let : Fact p.Prime := ⟨hs.1⟩
  have hd : p ∣ n := by rcases hs.2.1 with h|h <;> rw [h]; simp
  have hp := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have e := congrArg (fun k : ℤ => (k : ZMod p)) he
  push_cast at e
  rw [hp,zero_mul] at e
  have eh : (a:ZMod p)^3 = (-b:ZMod p)^3 := by linear_combination e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases hb : (b:ZMod p) = 0
  · rw [hb] at e ⊢
    simpa using e
  have eq : ((a:ZMod p)/(-b))^3 = 1 := by rw [div_pow,eh,div_self (pow_ne_zero _ (neg_ne_zero.mpr hb))]
  by_contra h
  have hne : (a:ZMod p)/(-b) ≠ 1 := by
    intro hz
    apply h
    rw [(div_eq_one_iff_eq (neg_ne_zero.mpr hb)).mp hz,neg_add_cancel]
  have e0 : (a:ZMod p)/(-b) ≠ 0 := by intro h0; simp [h0] at eq
  have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one e0)
  rw [orderOf_eq_prime eq hne] at ho
  have := hs.2.2.1
  have := hs.1.two_le
  omega

lemma mod_three_lift {n : ℕ} {a b c : ℤ} (hn : n%9 ≠ 0 ∧ n%9 ≠ 1 ∧ n%9 ≠ 8)
    (hc : IsCoprime a b) (he : a^3+b^3=n*c^3) :
    ¬(3:ℤ) ∣ b ∧ (3 ∣ b-a ∨ 9 ∣ a+b) := by
  have hc' : ¬(3 ∣ a ∧ 3 ∣ b) := fun h =>
    (by decide : ¬IsUnit (3:ℤ)) (hc.isUnit_of_dvd' h.1 h.2)
  have hn' : (n:ZMod 9) ≠ 0 ∧ (n:ZMod 9) ≠ 1 ∧ (n:ZMod 9) ≠ -1 := by
    change (n:ZMod 9) ≠ ((0:ℕ):ZMod 9) ∧ (n:ZMod 9) ≠ ((1:ℕ):ZMod 9) ∧
      (n:ZMod 9) ≠ ((8:ℕ):ZMod 9)
    simp only [ne_eq, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    exact hn
  have eq := congrArg (fun k : ℤ => (k:ZMod 9)) he
  push_cast at eq
  have mod9 (z : ℤ) : 3*(z:ZMod 9)=0 ↔ 3 ∣ z := by
    rw [← show ((3*z:ℤ):ZMod 9) = 3*(z:ZMod 9) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  have mod27 (z : ℤ) : 9*(z:ZMod 27)=0 ↔ 3 ∣ z := by
    rw [← show ((9*z:ℤ):ZMod 27) = 9*(z:ZMod 27) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  have aux : ∀ x y : ZMod 9, ¬(3*x=0 ∧ 3*y=0) → x^3+y^3 ≠ 1 → x^3+y^3 ≠ -1 →
      3*y ≠ 0 ∧ (3*(y-x)=0 ∨ x^3+y^3=0) := by decide +kernel
  have aux2 : ∀ k z : ZMod 9, k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 →
      k*z^3 ≠ 1 ∧ k*z^3 ≠ -1 ∧ (k*z^3=0 → 3*z=0) := by decide +kernel
  have e := aux2 n c hn'
  rw [← eq] at e
  obtain ⟨hb,h⟩ := aux a b (by simpa only [mod9] using hc') e.1 e.2.1
  have hb' := mt (mod9 b).mpr hb
  refine ⟨hb',?_⟩
  rcases h with h|h
  · left
    rw [← mod9,Int.cast_sub]; exact h
  right
  obtain ⟨k,hk⟩ := (mod9 c).mp (e.2.2 h)
  have e27 := congrArg (fun z : ℤ => (z:ZMod 27)) he
  rw [hk] at e27
  push_cast at e27
  have aux3 : ∀ x y : ZMod 27, 9*y≠0 → x^3+y^3=0 → 3*(x+y)=0 := by decide +kernel
  have ht := aux3 a b (mt (mod27 b).mp hb') (by
    rw [e27,mul_pow,show (3:ZMod 27)^3=0 by decide,zero_mul,mul_zero])
  have hd : (27:ℤ) ∣ 3*(a+b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
    (by push_cast; exact ht)
  omega

end CubicTwistsAndSumOfTwoCubes
