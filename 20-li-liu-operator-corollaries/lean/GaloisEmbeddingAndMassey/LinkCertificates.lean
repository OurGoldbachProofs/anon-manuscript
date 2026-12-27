import GaloisEmbeddingAndMassey.TameTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey
namespace LinkCertificates

/-- Balanced intervals keep the proof reduction depth logarithmic. -/
def block (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | k+1, a => block n k a && block n k (a+2^k)

theorem sound (n k a : ℕ) (ok : block n k a = true) (m : ℕ)
    (l : a ≤ m) (r : m < a+2^k) : ¬ m ∣ n := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at r
    have e : m = a := by omega
    subst m
    simpa [block,Nat.dvd_iff_mod_eq_zero] using ok
  | succ k ih =>
    rw [block,Bool.and_eq_true] at ok
    rw [pow_succ] at r
    by_cases h : m < a + 2^k
    · exact ih a ok.1 l h
    exact ih _ ok.2 (by omega) (by omega)

theorem checked (p k : ℕ) (l : 2 ≤ p) (hi : p < (2+2^k)^2)
    (ok : block p k 2 = true) : p.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨l,fun m ml mr => sound p k 2 ok m ml
    (lt_of_le_of_lt mr (Nat.sqrt_lt'.mpr hi))⟩


def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a^n % p
  | k+1, a, n => if n = 0 then 1 % p else
      power p k (a*a % p) (n/2) * a^(n%2) % p

theorem power_eq (p k a n : ℕ) : power p k a n = a^n % p := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    rw [power]
    split
    · subst n; rw [pow_zero]
    rw [ih,← Nat.pow_mod,Nat.mod_mul_mod,← sq,← pow_mul,← pow_add,Nat.div_add_mod]

theorem primes :
    Nat.Prime 7 ∧ Nat.Prime 673 ∧ Nat.Prime 181 ∧ Nat.Prime 139
    ∧ Nat.Prime 11 ∧ Nat.Prime 3301 ∧ Nat.Prime 1871 ∧ Nat.Prime 331
    ∧ Nat.Prime 5 ∧ Nat.Prime 8081 ∧ Nat.Prime 101 ∧ Nat.Prime 416401 :=
  ⟨checked _ 1 (by decide) (by decide) (by decide +kernel),
   checked _ 5 (by decide) (by decide) (by decide +kernel),
   checked _ 4 (by decide) (by decide) (by decide +kernel),
   checked _ 4 (by decide) (by decide) (by decide +kernel),
   checked _ 2 (by decide) (by decide) (by decide +kernel),
   checked _ 6 (by decide) (by decide) (by decide +kernel),
   checked _ 6 (by decide) (by decide) (by decide +kernel),
   checked _ 5 (by decide) (by decide) (by decide +kernel),
   checked _ 1 (by decide) (by decide) (by decide +kernel),
   checked _ 7 (by decide) (by decide) (by decide +kernel),
   checked _ 4 (by decide) (by decide) (by decide +kernel),
   checked _ 10 (by decide) (by decide) (by decide +kernel)⟩

/-- The two directions at odd order already differ at length two. -/
theorem directed : 13^2 % 7 = 1 ∧ 7^4 % 13 = 9 ∧ Nat.Prime 13 := by decide

theorem links3 :
    power 673 21 (7) 224 = 1 ∧
    power 181 21 (7) 60 = 1 ∧
    power 7 21 (673) 2 = 1 ∧
    power 181 21 (673) 60 = 1 ∧
    power 7 21 (181) 2 = 1 ∧
    power 673 21 (181) 224 = 1 ∧
    power 7 21 (139) 2 = 1 ∧
    power 181 21 (139) 60 = 1 ∧
    power 139 21 (7) 46 = 42 ∧
    power 139 21 (181) 46 = 42 := by
  decide +kernel

theorem ray3 :
    power 673 21 (255) 3 = 1 ∧
    power 673 21 (418) 224 = 417 ∧
    power 673 21 (183) 224 = 1 ∧
    power 673 21 (73) 224 = 255 ∧
    power 673 21 (430) 224 = 255 ∧
    power 673 21 (313) 224 = 417 ∧
    power 673 21 (605) 224 = 1 := by
  decide +kernel

theorem links5 :
    power 3301 21 (11) 660 = 1 ∧
    power 1871 21 (11) 374 = 1 ∧
    power 11 21 (3301) 2 = 1 ∧
    power 1871 21 (3301) 374 = 1 ∧
    power 11 21 (1871) 2 = 1 ∧
    power 3301 21 (1871) 660 = 1 ∧
    power 11 21 (331) 2 = 1 ∧
    power 1871 21 (331) 374 = 1 ∧
    power 331 21 (11) 66 = 124 ∧
    power 331 21 (1871) 66 = 64 := by
  decide +kernel

theorem ray5 :
    power 3301 21 (454) 5 = 1 ∧
    power 3301 21 (1917) 660 = 3217 ∧
    power 3301 21 (1380) 660 = 3217 ∧
    power 3301 21 (2083) 660 = 1476 ∧
    power 3301 21 (2697) 660 = 1 ∧
    power 3301 21 (1825) 660 = 1 ∧
    power 3301 21 (2038) 660 = 1 ∧
    power 3301 21 (2212) 660 = 454 ∧
    power 3301 21 (2614) 660 = 454 ∧
    power 3301 21 (1347) 660 = 1 ∧
    power 3301 21 (1458) 660 = 3217 := by
  decide +kernel

theorem quartics :
    power 101 21 (5) 25 = 1 ∧
    power 8081 21 (5) 2020 = 1 ∧
    power 416401 21 (5) 104100 = 1 ∧
    power 5 21 (101) 1 = 1 ∧
    power 8081 21 (101) 2020 = 1 ∧
    power 416401 21 (101) 104100 = 1 ∧
    power 5 21 (8081) 1 = 1 ∧
    power 101 21 (8081) 25 = 1 ∧
    power 416401 21 (8081) 104100 = 1 ∧
    power 5 21 (416401) 1 = 1 ∧
    power 101 21 (416401) 25 = 1 ∧
    power 8081 21 (416401) 2020 = 1 := by
  decide +kernel

theorem conics :
    11^2 = 5 * 2^2 + 101 * 1^2 ∧ (11+2) % 4 = 1 ∧
    169^2 = 5 * 64^2 + 8081 * 1^2 ∧ (169+64) % 4 = 1 ∧
    689^2 = 5 * 108^2 + 416401 * 1^2 ∧ (689+108) % 4 = 1 ∧
    809^2 = 101 * 80^2 + 8081 * 1^2 ∧ (809+80) % 4 = 1 ∧
    34365^2 = 101 * 3316^2 + 416401 * 13^2 ∧ (34365+3316) % 4 = 1 ∧
    787329^2 = 8081 * 8740^2 + 416401 * 79^2 ∧ (787329+8740) % 4 = 1 := by
  decide +kernel

theorem roots :
    45^2 % 101 = 5 % 101 ∧
    3154^2 % 8081 = 5 % 8081 ∧
    111805^2 % 416401 = 5 % 416401 ∧
    1^2 % 5 = 101 % 5 ∧
    899^2 % 8081 = 101 % 8081 ∧
    72215^2 % 416401 = 101 % 416401 ∧
    1^2 % 5 = 8081 % 5 ∧
    1^2 % 101 = 8081 % 101 := by
  decide +kernel

theorem splitPair1 :
    power 5 21 (11) 2 = 1 ∧
    power 101 21 (22) 50 = 1 ∧
    power 8081 21 (11+2*3154) 4040 = 1 ∧
    power 8081 21 (11+2*(8081-3154)) 4040 = 1 ∧
    power 416401 21 (11+2*111805) 208200 = 1 ∧
    power 416401 21 (11+2*(416401-111805)) 208200 = 1 := by
  decide +kernel

theorem splitPair2 :
    power 5 21 (169) 2 = 1 ∧
    power 8081 21 (338) 4040 = 1 ∧
    power 101 21 (169+64*45) 50 = 1 ∧
    power 101 21 (169+64*(101-45)) 50 = 1 ∧
    power 416401 21 (169+64*111805) 208200 = 1 ∧
    power 416401 21 (169+64*(416401-111805)) 208200 = 1 := by
  decide +kernel

theorem splitPair3 :
    power 5 21 (689) 2 = 1 ∧
    power 416401 21 (1378) 208200 = 1 ∧
    power 101 21 (689+108*45) 50 = 1 ∧
    power 101 21 (689+108*(101-45)) 50 = 1 ∧
    power 8081 21 (689+108*3154) 4040 = 1 ∧
    power 8081 21 (689+108*(8081-3154)) 4040 = 1 := by
  decide +kernel

theorem splitPair4 :
    power 101 21 (809) 50 = 1 ∧
    power 8081 21 (1618) 4040 = 1 ∧
    power 5 21 (809+80*1) 2 = 1 ∧
    power 5 21 (809+80*(5-1)) 2 = 1 ∧
    power 416401 21 (809+80*72215) 208200 = 1 ∧
    power 416401 21 (809+80*(416401-72215)) 208200 = 1 := by
  decide +kernel

theorem splitPair5 :
    power 101 21 (34365) 50 = 1 ∧
    power 416401 21 (68730) 208200 = 1 ∧
    power 5 21 (34365+3316*1) 2 = 1 ∧
    power 5 21 (34365+3316*(5-1)) 2 = 1 ∧
    power 8081 21 (34365+3316*899) 4040 = 1 ∧
    power 8081 21 (34365+3316*(8081-899)) 4040 = 1 := by
  decide +kernel

theorem splitPair6 :
    power 8081 21 (787329) 4040 = 1 ∧
    power 416401 21 (1574658) 208200 = 1 ∧
    power 5 21 (787329+8740*1) 2 = 1 ∧
    power 5 21 (787329+8740*(5-1)) 2 = 1 ∧
    power 101 21 (787329+8740*1) 50 = 1 ∧
    power 101 21 (787329+8740*(101-1)) 50 = 1 := by
  decide +kernel

theorem normFour :
    (25^2 + 5*2^2 - 101*2^2)^2 = 5 * (2*25*2)^2 + 8081 ∧
    25^2 > 5*2^2 + 101*2^2 ∧
    (25^2 - 5*2^2 - 101*2^2)^2 > 4*5*101*2^4 := by
  decide +kernel

theorem centralFour :
    power 416401 21 (25+2*111805+2*72215) 208200 = 416400 ∧
    power 416401 21 (25+2*111805+2*(416401-72215)) 208200 = 416400 ∧
    power 416401 21 (25+2*(416401-111805)+2*72215) 208200 = 416400 ∧
    power 416401 21 (25+2*(416401-111805)+2*(416401-72215)) 208200 = 416400 := by
  decide +kernel


theorem momentThree :
    (-(0*2+1*0+2*1) : ZMod 3) = 1 ∧ (0*1+1*2+2*0 : ZMod 3) = 2 ∧
    TameTrace.residual (2 : ZMod 3) 1 2 1 1 1 0 0 = (0,0,0) := by decide

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem momentFive :
    (-(0*3+1*3+2*4+3*0+4*0) : ZMod 5) = 4 ∧
    (0*0+1*1+2*1+3*0+4*3 : ZMod 5) = 0 ∧
    TameTrace.residual (0 : ZMod 5) 4 1 0 2 1 0 0 = (0,0,0) := by decide

end LinkCertificates
end GaloisEmbeddingAndMassey
