module

public import SingmasterPascalAndErdosMoserSystems.SpmEmPlus
public import SingmasterPascalAndErdosMoserSystems.SpmEmTwins

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def nearPrimes (m : ℕ) : Finset ℕ := (m - 1).primeFactors ∪ (m + 1).primeFactors

def farPrimes (m : ℕ) : Finset ℕ := (2 * m - 1).primeFactors ∪ (2 * m + 1).primeFactors

def moserPrimes (m : ℕ) : Finset ℕ := nearPrimes m ∪ farPrimes m

theorem Solution.half_support {m k : ℕ} (h : Solution m k) :
    ((m + 1) / 2).primeFactors = (m + 1).primeFactors := by
  have hm := h.mod_eight
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  have he : m + 1 = (m + 1) / 2 * 2 := by omega
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨hp, hd.trans ⟨2, he⟩, by omega⟩
  rintro ⟨hp, hd, _⟩
  refine ⟨hp, ?_, by omega⟩
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact h1
  have := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one
  subst p
  omega

theorem Solution.near_overlap {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    (m - 1).primeFactors ∩ (m + 1).primeFactors = {2} := by
  ext p
  rw [Finset.mem_inter, Finset.mem_singleton, Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, ha, _⟩, _, hb, _⟩
    have hd := Nat.dvd_sub hb ha
    rw [show m + 1 - (m - 1) = 2 by omega] at hd
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
  rintro rfl
  have := h.mod_eight
  exact ⟨⟨Nat.prime_two, by omega, by omega⟩, Nat.prime_two, by omega, by omega⟩

theorem far_disjoint {m : ℕ} (hm : 3 < m) :
    (2 * m - 1).primeFactors ∩ (2 * m + 1).primeFactors = ∅ := by
  ext p
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, Nat.mem_primeFactors, Nat.mem_primeFactors]
  rintro ⟨⟨hp, ha, _⟩, _, hb, _⟩
  have hd := Nat.dvd_sub hb ha
  rw [show 2 * m + 1 - (2 * m - 1) = 2 by omega] at hd
  have h2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
  subst p
  omega

theorem Solution.cross_overlap {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    nearPrimes m ∩ farPrimes m = {3} := by
  ext p
  simp only [nearPrimes, farPrimes, Finset.mem_inter, Finset.mem_union, Nat.mem_primeFactors,
    Finset.mem_singleton]
  constructor
  · rintro ⟨(⟨hp, ha, _⟩ | ⟨hp, ha, _⟩), (⟨_, hb, _⟩ | ⟨_, hb, _⟩)⟩
    · have hd := Nat.dvd_sub hb (dvd_mul_of_dvd_right ha 2)
      rw [show 2 * m - 1 - 2 * (m - 1) = 1 by omega] at hd
      exact (hp.not_dvd_one hd).elim
    · have hd := Nat.dvd_sub hb (dvd_mul_of_dvd_right ha 2)
      rw [show 2 * m + 1 - 2 * (m - 1) = 3 by omega] at hd
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one
    · have hd := Nat.dvd_sub (dvd_mul_of_dvd_right ha 2) hb
      rw [show 2 * (m + 1) - (2 * m - 1) = 3 by omega] at hd
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one
    · have hd := Nat.dvd_sub (dvd_mul_of_dvd_right ha 2) hb
      rw [show 2 * (m + 1) - (2 * m + 1) = 1 by omega] at hd
      exact (hp.not_dvd_one hd).elim
  rintro rfl
  have := h.not_three hm
  simp only [Nat.prime_three, true_and]
  rcases show 3 ∣ m - 1 ∨ 3 ∣ m + 1 by omega with hm1 | hm2
  · refine ⟨Or.inl ⟨hm1, by omega⟩, Or.inr ⟨?_, by omega⟩⟩
    rw [show 2 * m + 1 = 2 * (m - 1) + 3 by omega]
    exact dvd_add (dvd_mul_of_dvd_right hm1 2) (dvd_refl _)
  refine ⟨Or.inr ⟨hm2, by omega⟩, Or.inl ⟨?_, by omega⟩⟩
  rw [show 2 * m - 1 = 2 * (m + 1) - 3 by omega]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hm2 2) (dvd_refl _)

end Spm.Em
