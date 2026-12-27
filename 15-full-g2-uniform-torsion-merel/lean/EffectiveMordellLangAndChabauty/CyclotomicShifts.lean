module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Polynomial Finset

/-- A finite rational Laurent presentation. -/
structure TorusEquation (ι : Type) where
  terms : Finset ι
  first : ι → ℤ
  second : ι → ℤ
  coeff : ι → ℚ

variable {ι : Type}

def character (x y : ℂˣ) (a b : ℤ) : ℂˣ := x ^ a * y ^ b

noncomputable def TorusEquation.atPoint (F : TorusEquation ι) (x y : ℂˣ) : ℂ :=
  ∑ i ∈ F.terms, (F.coeff i : ℂ) * (character x y (F.first i) (F.second i) : ℂˣ).val

theorem charPower (x y : ℂˣ) (a b : ℤ) (n : ℕ) :
    character (x^n) (y^n) a b = character x y a b ^ n := by
  simp only [character, ← zpow_natCast, mul_zpow, ← zpow_mul]
  rw [mul_comm (n : ℤ) a, mul_comm (n : ℤ) b]

theorem simultaneousShift (s : Finset ι) (c : ι → ℚ) (z : ι → ℂ)
    {N k : ℕ} (hN : N ≠ 0) (hz : ∀ i, z i ^ N = 1)
    (hk : k.Coprime N) (h : ∑ i ∈ s, (c i : ℂ) * z i = 0) :
    ∑ i ∈ s, (c i : ℂ) * z i ^ k = 0 := by
  let : NeZero N := ⟨hN⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  choose a _ ha using fun i => prim.eq_pow_of_pow_eq_one (hz i)
  let f : ℚ[X] := ∑ i ∈ s, C (c i) * X ^ a i
  have hv : aeval ζ f = 0 := by simpa [f, ha] using h
  have hm : minpoly ℚ (ζ ^ k) = minpoly ℚ ζ := by
    rw [← cyclotomic_eq_minpoly_rat (prim.pow_of_coprime k hk) (Nat.pos_of_ne_zero hN),
      cyclotomic_eq_minpoly_rat prim (Nat.pos_of_ne_zero hN)]
  have hw : aeval (ζ ^ k) f = 0 := minpoly.dvd_iff.mp (hm ▸ minpoly.dvd ℚ ζ hv)
  have hp (i : ι) : (ζ ^ k) ^ a i = z i ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, ha]
  simpa [f, hp] using hw

theorem galoisShift {F : TorusEquation ι} {x y : ℂˣ} {N k : ℕ} (hN : N ≠ 0)
    (hx : x ^ N = 1) (hy : y ^ N = 1) (hk : k.Coprime N)
    (h : F.atPoint x y = 0) : F.atPoint (x^k) (y^k) = 0 := by
  unfold TorusEquation.atPoint
  simp only [charPower, Units.val_pow_eq_pow_val]
  apply simultaneousShift F.terms F.coeff
    (fun i => (character x y (F.first i) (F.second i)).val) hN _ hk h
  intro i
  rw [← Units.val_pow_eq_pow_val, ← charPower, hx, hy]
  simp [character]

theorem primeShift {F : TorusEquation ι} {x y : ℂˣ} {p k : ℕ} (hp : p.Prime)
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hk : ¬ p ∣ k)
    (h : F.atPoint x y = 0) : F.atPoint (x^k) (y^k) = 0 :=
  galoisShift hp.ne_zero hx hy (hp.coprime_iff_not_dvd.mpr hk).symm h

theorem oddShift {F : TorusEquation ι} {x y : ℂˣ} {n : ℕ} (hn : Odd n)
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : F.atPoint x y = 0) :
    F.atPoint (x^2) (y^2) = 0 :=
  galoisShift (by obtain ⟨t,ht⟩ := hn; omega) hx hy (Nat.coprime_two_left.mpr hn) h

theorem twoPowerShift {F : TorusEquation ι} {x y : ℂˣ} {s k : ℕ} (hk : Odd k)
    (hx : x ^ (2^s) = 1) (hy : y ^ (2^s) = 1) (h : F.atPoint x y = 0) :
    F.atPoint (x^k) (y^k) = 0 :=
  galoisShift (by positivity) hx hy ((Nat.coprime_two_left.mpr hk).symm.pow_right s) h

/-- For exact simultaneous order 2n the signs are x^n and y^n.
At least one is nontrivial. -/
theorem evenShift {F : TorusEquation ι} {x y : ℂˣ} {n : ℕ} (hn : 0 < n)
    (hx : x ^ (2*n) = 1) (hy : y ^ (2*n) = 1) (hm : ¬ (x^n = 1 ∧ y^n = 1))
    (h : F.atPoint x y = 0) :
    ∃ a b : ℂˣ, a^2 = 1 ∧ b^2 = 1 ∧ ¬ (a = 1 ∧ b = 1) ∧
      (if Even n then F.atPoint (a*x) (b*y) else F.atPoint (a*x^2) (b*y^2)) = 0 := by
  refine ⟨x^n, y^n, by rw [← pow_mul, mul_comm, hx], by rw [← pow_mul, mul_comm, hy], hm, ?_⟩
  split
  next he =>
    have hco : (n+1).Coprime (2*n) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.coprime_two_left]
      exact ⟨he.add_odd odd_one, by simp⟩
    simpa only [pow_succ] using galoisShift (by positivity) hx hy hco h
  next ho =>
    have hodd := Nat.not_even_iff_odd.mp ho
    have hco : (n+2).Coprime (2*n) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.coprime_two_left,
        add_comm n 2, Nat.coprime_add_self_left]
      exact ⟨(even_two.add_odd hodd), Nat.coprime_two_left.mpr hodd⟩
    simpa only [pow_add] using galoisShift (by positivity) hx hy hco h

/-- An entire progression of simultaneous shifts. For large prime divisors
of N the residues are (j+1) times the step. -/
theorem coprimeProgression (s N : ℕ) (hN : N ≠ 0) :
    ∃ k : ℕ, ∀ j < s, (k + s.factorial * j).Coprime N := by
  let a := fun p : ℕ => if p ≤ s then 1 else s.factorial
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id N.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
    (fun _ hp _ hq => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr)
  refine ⟨k, fun j hj => Nat.coprime_of_dvd ?_⟩
  intro p hp hd hn
  have e : p ∣ a p + s.factorial * j :=
    ((hk p (Nat.mem_primeFactors.mpr ⟨hp,hn,hN⟩)).add_right _).dvd_iff (dvd_refl p) |>.mp hd
  by_cases hps : p ≤ s
  · rw [show a p = 1 by simp [a,hps]] at e
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left
      (Nat.dvd_factorial hp.pos hps) j)).mp e)
  · rw [show a p = s.factorial by simp [a,hps], ← mul_one s.factorial,
      mul_assoc, one_mul, ← mul_add] at e
    rcases hp.dvd_mul.mp e with hd'|hd'
    · exact hps (hp.dvd_factorial.mp hd')
    · have := Nat.le_of_dvd (by omega : 0 < 1+j) hd'
      omega

#print axioms charPower
#print axioms simultaneousShift
#print axioms galoisShift
#print axioms primeShift
#print axioms oddShift
#print axioms twoPowerShift
#print axioms evenShift
#print axioms coprimeProgression

end EffectiveMordellLangAndChabauty
