import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalGood

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

/-- Coefficients in the order 1, M², Mb, b² for M the product of the list. -/
def Family (K : Type*) [CommRing K] (L : List ℕ) : Prop :=
  Soluble (1 : K) (L.prod^2 : ℕ) (L.prod*2^(L.length%3) : ℕ) ((2^(L.length%3))^2 : ℕ)

def Places (L : List ℕ) : Prop :=
  ∀ q ∈ L, q.Prime ∧ q % 9 = 4 ∧ ∃ t : ℕ, t^3 % q = 2

variable {L : List ℕ}

theorem product_nine (h : Places L) : (L.prod : ZMod 9) = 4^L.length := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq : (q : ZMod 9) = 4 := by
      rw [← ZMod.natCast_mod, (h q (by simp)).2.1]
      rfl
    have hL := ih (fun p hp => h p (List.mem_cons_of_mem q hp))
    rw [List.prod_cons, Nat.cast_mul, hq, hL, List.length_cons, pow_succ']

theorem twist_nine (h : Places L) :
    ((L.prod*2^(L.length%3) : ℕ) : ZMod 9) = 1 ∨
    ((L.prod*2^(L.length%3) : ℕ) : ZMod 9) = -1 := by
  have e : (4:ZMod 9)^L.length = 4^(L.length%3) := by
    calc
      _ = (4:ZMod 9)^(L.length%3 + 3*(L.length/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (4:ZMod 9)^3 = 1 by decide +kernel,one_pow,mul_one]
  rw [Nat.cast_mul, product_nine h, e, Nat.cast_pow, Nat.cast_ofNat]
  have hlt := Nat.mod_lt L.length (by decide : 0 < 3)
  generalize L.length % 3 = k at *
  interval_cases k <;> decide +kernel

theorem prime_mem {p : ℕ} (hp : p.Prime) (h : Places L) (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q L ih =>
    rcases hp.dvd_mul.mp hd with hq|hL
    · have := (Nat.prime_dvd_prime_iff_eq hp (h q (by simp)).1).mp hq
      exact List.mem_cons.mpr (.inl this)
    · exact List.mem_cons_of_mem _ (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) hL)

theorem family_real (L : List ℕ) : Family ℝ L :=
  real_point (by norm_num) (by positivity) _ _

theorem family_three (h : Places L) : Family ℚ_[3] L := by
  let u := L.prod*2^(L.length%3)
  obtain ⟨x,hx⟩ := cube_mod_nine (a := (u : ℤ_[3])) (by
    rw [map_natCast]
    exact twist_nine h)
  have h0 : Soluble (1 : ℤ_[3]) (L.prod^2 : ℕ) u ((2^(L.length%3))^2 : ℕ) :=
    ⟨x,0,-1,0,by rw [hx]; ring,by simp⟩
  simpa only [Family, PadicInt.coe_natCast, PadicInt.coe_one] using integral_point h0

theorem family_two (h : Places L) : Family ℚ_[2] L := by
  have he : (L.prod : ZMod 2) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro hd
    have h2 := (h 2 (prime_mem Nat.prime_two h hd)).2.1
    exact (by decide : ¬ 2%9 = 4) h2
  have he' : (L.prod : ZMod 2) = 1 := by
    have table : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide +kernel
    exact table _ he
  obtain ⟨x,hx⟩ := smooth_lift (a := (1 : ℤ_[2])) (b := (L.prod^2 : ℕ)) (by decide)
    (by simp) (by rw [map_add,map_one,map_natCast,Nat.cast_pow,he']; decide +kernel)
  have h0 : Soluble (1 : ℤ_[2]) (L.prod^2 : ℕ) (L.prod*2^(L.length%3) : ℕ)
      ((2^(L.length%3))^2 : ℕ) := ⟨x,1,0,0,by simpa using hx,by simp⟩
  simpa only [Family, PadicInt.coe_natCast, PadicInt.coe_one] using integral_point h0

theorem family_at_product {p : ℕ} [Fact p.Prime] (h₂ : p ≠ 2) (h₃ : p ≠ 3)
    (h : Places L) (hd : p ∣ L.prod) : Family ℚ_[p] L := by
  obtain ⟨t,ht⟩ := (h p (prime_mem (Fact.out : p.Prime) h hd)).2.2
  have ht' : (t : ZMod p)^3 = 2 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ht, Nat.cast_ofNat]
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_two h₂
  let k := L.length%3
  let x : ℤ_[p] := -((t:ℤ_[p])^k)^2
  have hne : x ≠ 0 := by
    have ht0 : (t:ℤ_[p]) ≠ 0 := by
      intro hz
      have htz : (t:ZMod p) = 0 := by simpa using congrArg PadicInt.toZMod hz
      exact h2 (by rw [← ht',htz]; simp)
    exact neg_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero _ ht0))
  obtain ⟨w,hw⟩ := smooth_lift (a := (((2^k)^2 : ℕ) : ℤ_[p])) (b := x^3) h₃
    (by simp [map_ofNat, h2]) (by
      simp only [x, map_add, map_natCast, map_pow, map_neg, map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      rw [show ∀ u : ZMod p, (-u)^3 = -(u^3) by intro u; ring,
        ← pow_mul ((t:ZMod p)^k) 2 3, Nat.mul_comm 2 3, pow_mul ((t:ZMod p)^k) 3 2,
        ← pow_mul (t:ZMod p) k 3, Nat.mul_comm k 3, pow_mul (t:ZMod p) 3 k, ht', add_neg_cancel])
  have h0 : Soluble (1 : ℤ_[p]) (L.prod^2 : ℕ) (L.prod*2^k : ℕ) ((2^k)^2 : ℕ) :=
    ⟨x,0,0,w,by simpa [add_comm] using hw, .inl hne⟩
  simpa only [Family, PadicInt.coe_natCast, PadicInt.coe_one] using integral_point h0

theorem family_padic (h : Places L) (p : ℕ) [hp : Fact p.Prime] : Family ℚ_[p] L := by
  by_cases h₂ : p = 2
  · subst p
    exact family_two h
  by_cases h₃ : p = 3
  · subst p
    exact family_three h
  by_cases hd : p ∣ L.prod
  · exact family_at_product h₂ h₃ h hd
  have h2 := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h₂
  have hb : ¬p ∣ 2^(L.length%3) := fun e => h2 (hp.out.dvd_of_dvd_pow e)
  have hc := mt hp.out.dvd_mul.mp (not_or.mpr ⟨hd,hb⟩)
  have he : ¬p ∣ L.prod^2 := fun e => hd (hp.out.dvd_of_dvd_pow e)
  have hf : ¬p ∣ (2^(L.length%3))^2 := fun e => hb (hp.out.dvd_of_dvd_pow e)
  simpa only [Family,Nat.cast_one] using good_prime h₃ hp.out.not_dvd_one he hc hf

theorem family_everywhere (h : Places L) :
    Family ℝ L ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Family ℚ_[p] L :=
  ⟨family_real L,fun p _ => family_padic h p⟩

theorem family_rational (L : List ℕ) (h : 3 ∣ L.length) : Family ℚ L := by
  have hz := Nat.mod_eq_zero_of_dvd h
  unfold Family
  exact ⟨1,0,0,-1,by norm_num [hz], by simp⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
