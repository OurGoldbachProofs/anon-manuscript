module
public import EffectiveModularCurvesAndIsogenies.LevelFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Finset Nat

def divisorCusps (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, Nat.totient (Nat.gcd d (n / d))

theorem pair_gcd {a b x y u v : ℕ} (h : a.Coprime b)
    (hx : x ∣ a) (hy : y ∣ b) (hu : u ∣ a) (hv : v ∣ b) :
    (x*y).gcd (u*v) = x.gcd u * y.gcd v := by
  have h1 : (x*y).gcd a = x := by
    rw [mul_comm, gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left hy) hx]
  have h2 : (u*v).gcd a = u := by
    rw [mul_comm, gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left hv) hu]
  have h3 := gcd_mul_of_coprime_of_dvd (h.of_dvd_left hx) hy
  have h4 := gcd_mul_of_coprime_of_dvd (h.of_dvd_left hu) hv
  have d := dvd_trans (Nat.gcd_dvd_left (x*y) (u*v)) (Nat.mul_dvd_mul hx hy)
  have t := (gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr d
  rw [← gcd_gcd_gcd_right, ← gcd_gcd_gcd_right (x*y) (u*v) b, h1, h2, h3, h4] at t
  exact t.symm

theorem divisorCusps_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    divisorCusps (a*b) = divisorCusps a * divisorCusps b := by
  unfold divisorCusps
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine sum_bij' (fun z _ => z.1*z.2) (fun x _ => (x.gcd a, x.gcd b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_divisors.mpr ⟨Nat.mul_dvd_mul (mem_divisors.mp hx).1
      (mem_divisors.mp hy).1, mul_ne_zero ha hb⟩
  · intro x _
    exact mem_product.mpr ⟨mem_divisors.mpr ⟨Nat.gcd_dvd_right .., ha⟩,
      mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hb⟩⟩
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have dx : x ∣ a := (mem_divisors.mp hx).1
    have dy : y ∣ b := (mem_divisors.mp hy).1
    apply Prod.ext
    · change (x*y).gcd a = x
      rw [mul_comm, gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left dy) dx]
    · exact gcd_mul_of_coprime_of_dvd (h.of_dvd_left dx) dy
  · intro x hx
    exact (gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr (mem_divisors.mp hx).1
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have dx : x ∣ a := (mem_divisors.mp hx).1
    have dy : y ∣ b := (mem_divisors.mp hy).1
    dsimp
    rw [Nat.mul_div_mul_comm dx dy, pair_gcd h dx dy (div_dvd_of_dvd dx) (div_dvd_of_dvd dy),
      totient_mul (h.of_dvd (dvd_trans (Nat.gcd_dvd_left ..) dx) (dvd_trans (Nat.gcd_dvd_left ..) dy))]

theorem cusp_power_sum {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    divisorCusps (p^e) = p ^ (e/2) + p ^ ((e-1)/2) := by
  unfold divisorCusps
  rw [sum_divisors_prime_pow hp]
  have ht (k : ℕ) : ∑ i ∈ range (k+1), (p^i).totient = p^k := by
    rw [← sum_divisors_prime_pow hp, sum_totient]
  let f := fun i : ℕ => (Nat.gcd (p^i) (p^e / p^i)).totient
  have hs : e+1 = (e/2+1) + ((e-1)/2+1) := by omega
  change ∑ i ∈ range (e+1), f i = _
  rw [hs, sum_range_add, ← sum_range_reflect (fun i => f (e/2+1+i)), ← ht, ← ht ((e-1)/2)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    dsimp [f]
    rw [Nat.pow_div (by omega : i ≤ e) hp.pos, Nat.gcd_eq_left (Nat.pow_dvd_pow p (by omega))]
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have hid : e/2 + 1 + ((e-1)/2-i) = e-i := by omega
    dsimp [f]
    rw [hid, Nat.pow_div (by omega : e-i ≤ e) hp.pos, show e-(e-i) = i by omega,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))]

theorem cusp_formula (n : ℕ) (hn : 0 < n) :
    cusp n = ∑ d ∈ n.divisors, Nat.totient (Nat.gcd d (n/d)) := by
  change assemble cuspFactor n = divisorCusps n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [assemble_one, divisorCusps]
  | prime_pow p e hp he =>
    rw [assemble_power _ hp he, cusp_power_sum hp he]
    rfl
  | coprime a b ha hb h ia ib =>
    rw [assemble_mul _ (by omega : a ≠ 0) (by omega : b ≠ 0) h,
      divisorCusps_mul (by omega) (by omega) h, ia (by omega), ib (by omega)]

#print axioms pair_gcd
#print axioms divisorCusps_mul
#print axioms cusp_power_sum
#print axioms cusp_formula
end EffectiveModularCurvesAndIsogenies
