import PowerReciprocityV3.ElementarySigns
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
For a X^(2n) - b Y^(2n) = c Z^n, compare the Jacobi symbol of cZ
modulo ab by two independent calculations.  No root of unity or
higher reciprocity law is assumed. Higher powers enter via the
2n-th power character at each coefficient prime.
-/
namespace PowerReciprocity
open scoped NumberTheorySymbols

variable {a b c x y z n p : ℕ}

theorem squareDiv {u v w : ℕ} (hd : u ∣ v) (hw : 2 ≤ w) : u * u ∣ v ^ w := by
  rw [← sq]
  exact (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow v hw)

theorem noCollision (hp : p.Prime) (hpa : p ∣ a) (hs : Squarefree (a * b))
    (hxy : x.Coprime y) (hn : 2 ≤ n)
    (ht : p ∣ b * y ^ n) (ht' : p * p ∣ b * y ^ n → p * p ∣ a * x ^ n) :
    False := by
  have hsq := Nat.squarefree_iff_prime_squarefree.mp hs p hp
  have hpy : p ∣ y := hp.dvd_of_dvd_pow <|
    (hp.dvd_mul.mp ht).resolve_left fun hpb => hsq (mul_dvd_mul hpa hpb)
  have hpx : ¬ p ∣ x := fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy h hpy)
  have hc := (hp.coprime_iff_not_dvd.mpr hpx).pow_right n
  have hpc := (hc.pow_left 2).dvd_mul_right (m := a)
  rw [sq] at hpc
  exact hsq (dvd_mul_of_dvd_left (hpc.mp (ht' (dvd_mul_of_dvd_right (squareDiv hpy hn) b))) b)

theorem avoidsZ (hp : p.Prime) (hd : p ∣ a * b) (hs : Squarefree (a * b))
    (hxy : x.Coprime y) (hn : 2 ≤ n)
    (he : a * x ^ (2*n) = b * y ^ (2*n) + c * z ^ n) : ¬ p ∣ z := by
  intro hz
  have ht (m : ℕ) (hm : m ∣ p * p) :
      m ∣ a * x ^ (2*n) ↔ m ∣ b * y ^ (2*n) := by
    rw [he, Nat.dvd_add_left (dvd_mul_of_dvd_right (hm.trans (squareDiv hz hn)) c)]
  have h₁ := ht p (dvd_mul_right _ _)
  have h₂ := ht (p * p) dvd_rfl
  rcases hp.dvd_mul.mp hd with ha | hb
  · exact noCollision hp ha hs hxy (by omega : 2 ≤ 2*n)
      (h₁.mp (dvd_mul_of_dvd_left ha _)) h₂.mpr
  · exact noCollision hp hb (by rwa [mul_comm]) hxy.symm (by omega : 2 ≤ 2*n)
      (h₁.mpr (dvd_mul_of_dvd_left hb _)) h₂.mp

theorem reciprocityPrime {N u : ℕ} (hn : N ≠ 0)
    (hm : ∀ p ∈ N.primeFactorsList, p % 8 = 1) (hu : u ≠ 0)
    (hj : J(u | N) = -1) : ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ J(N | q) = -1 := by
  rw [← Nat.prod_primeFactorsList hu, Nat.cast_list_prod, jacobiSym.list_prod_left] at hj
  obtain ⟨i, hi, h⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one hj)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
  have hq' := Nat.prime_of_mem_primeFactorsList hq
  refine ⟨q, hq', Nat.dvd_of_mem_primeFactorsList hq, ?_⟩
  have h0 (i : ℕ) (hi : i ∈ N.primeFactorsList) : i ≠ 0 :=
    (Nat.prime_of_mem_primeFactorsList hi).ne_zero
  rw [← Nat.prod_primeFactorsList hn, jacobiSym.list_prod_right h0] at h
  rcases hq'.eq_two_or_odd' with rfl | ho
  · have hall : (N.primeFactorsList.map fun p => J((↑(2 : ℕ) : ℤ) | p)).prod = 1 := by
      apply List.prod_eq_one
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
      have h8 := hm p hp
      rw [Nat.cast_ofNat, ← jacobiSym.legendreSym.to_jacobiSym, twoSign (by omega),
        neg_one_pow_eq_pow_mod_two, show (p/2-p/4)%2=0 by omega, pow_zero]
    omega
  · have : Fact q.Prime := ⟨hq'⟩
    rw [← Nat.prod_primeFactorsList hn, Nat.cast_list_prod, jacobiSym.list_prod_left,
      List.map_map, ← h]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactorsList hp⟩
    exact primeSwap (hm p hp) ho

theorem excludesNegative (hne : a * b ≠ 0)
    (hm : ∀ p ∈ (a*b).primeFactorsList, p % 8 = 1) (hxy : x.Coprime y) (hn : 2 ≤ n)
    (hu : c * z ≠ 0) (he : a * x ^ (2*n) = b * y ^ (2*n) + c * z ^ n) :
    J((c * z : ℕ) | a * b) ≠ -1 := by
  intro hj
  obtain ⟨q, hq, hd, hneg⟩ := reciprocityPrime hne hm hu hj
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hqz : q ∣ c * z ^ n := by
    rcases hq.dvd_mul.mp hd with hc | hz
    · exact dvd_mul_of_dvd_left hc _
    · exact dvd_mul_of_dvd_right (dvd_pow hz (by omega)) _
  have he' : (a : ℤ) * ((x : ℤ) ^ n) ^ 2 =
      b * ((y : ℤ) ^ n) ^ 2 + c * (z : ℤ) ^ n := by
    rw [mul_comm 2 n, pow_mul, pow_mul y] at he
    exact_mod_cast he
  have hd' : (q : ℤ) ∣ (c : ℤ) * (z : ℤ) ^ n := by exact_mod_cast hqz
  have H (A B X Y : ℤ) (hab : A * B = ((a * b : ℕ) : ℤ))
      (h : (q : ℤ) ∣ A * X ^ 2 - B * Y ^ 2) : (q : ℤ) ∣ Y := by
    refine (jacobiSym.prime_dvd_of_eq_neg_one hneg (x := A * X) (y := Y) ?_).2
    rw [← hab, show (A * X)^2 - A * B * Y^2 = A * (A * X^2 - B * Y^2) by ring]
    exact dvd_mul_of_dvd_right h _
  have h : (q : ℤ) ∣ (a : ℤ) * ((x : ℤ)^n)^2 - b * ((y : ℤ)^n)^2 := by
    rwa [he', add_sub_cancel_left]
  have hy := H _ _ _ _ (Nat.cast_mul (α := ℤ) a b).symm h
  have hx := H (b : ℤ) a ((y : ℤ) ^ n) ((x : ℤ) ^ n)
    (by rw [Nat.cast_mul, mul_comm]) (by rw [← neg_sub]; exact dvd_neg.mpr h)
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hxy
    (hq.dvd_of_dvd_pow (show q ∣ x ^ n by exact_mod_cast hx))
    (hq.dvd_of_dvd_pow (show q ∣ y ^ n by exact_mod_cast hy)))

/-- A two-valued test.  Only the class 1 is accepted as positive.
    In the presence of a solution the other class must be -1. -/
def powerSign (a b c n p : ℕ) : ℤ :=
  if (((a : ℤ) - b) * (c : ℤ)^(n-1)) ^ ((p-1)/(2*n)) % p = 1 % (p : ℤ)
  then 1 else -1

theorem extractSign [Fact p.Prime] (hn : 2 ≤ n) (ht : 2*n ∣ p-1)
    (hu : (↑(c * z) : ZMod p) ≠ 0) (u : ZMod p)
    (he : ((a : ZMod p) - b) * u ^ (2*n) = c * (z : ZMod p) ^ n) :
    J((c * z : ℕ) | p) = powerSign a b c n p := by
  have hp : Nat.Prime p := Fact.out
  have hp' : 2 < p := by
    have : 2*n ≤ p-1 := Nat.le_of_dvd hp.pred_pos ht
    omega
  have : Fact (2 < p) := ⟨hp'⟩
  have hu' : u ≠ 0 := by
    intro H
    rw [H, zero_pow (by omega : 2*n ≠ 0), mul_zero] at he
    rw [Nat.cast_mul] at hu
    rcases mul_eq_zero.mp he.symm with h | h
    · exact hu (mul_eq_zero_of_left h _)
    · exact hu (mul_eq_zero_of_right _ (eq_zero_of_pow_eq_zero h))
  let k := (p-1)/(2*n)
  have hd : 2*n*k = p-1 := Nat.mul_div_cancel' ht
  have hd' : n*k = p/2 := by rw [mul_assoc] at hd; omega
  have hpow : (↑(c*z) : ZMod p) ^ n =
      (((a : ZMod p) - b) * (c : ZMod p) ^ (n-1)) * u ^ (2*n) := by
    rw [Nat.cast_mul, mul_pow, ← mul_right_comm, he, mul_right_comm, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hcast : (J((c*z : ℕ) | p) : ZMod p) =
      ((((a : ℤ) - b) * (c : ℤ)^(n-1)) ^ ((p-1)/(2*n)) : ℤ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast,
      ← hd', pow_mul, hpow, mul_pow, ← pow_mul, hd, ZMod.pow_card_sub_one_eq_one hu', mul_one]
    push_cast
    rfl
  have htest : ((((a : ℤ) - b) * (c : ℤ)^(n-1)) ^ ((p-1)/(2*n))) % p = 1 % (p : ℤ) ↔
      (J((c * z : ℕ) | p) : ZMod p) = 1 := by
    rw [← ZMod.intCast_eq_intCast_iff', hcast, Int.cast_one]
  have hj := legendreSym.eq_one_or_neg_one p (a := ↑(c*z : ℕ)) (by rwa [Int.cast_natCast])
  rw [jacobiSym.legendreSym.to_jacobiSym] at hj
  unfold powerSign
  rcases hj with h | h
  · rw [ite_eq_left (htest.mpr (by rw [h, Int.cast_one]))]
    exact h
  · rw [ite_eq_right (mt htest.mp (by rw [h, Int.cast_neg, Int.cast_one]; exact ZMod.neg_one_ne_one))]
    exact h

theorem primeCharacter (hp : p.Prime) (hd : p ∣ a * b) (hs : Squarefree (a * b))
    (hc : (a*b).Coprime c) (hn : 2 ≤ n) (ht : 2*n ∣ p-1) (hxy : x.Coprime y)
    (he : a * x ^ (2*n) = b * y ^ (2*n) + c * z ^ n) :
    J((c * z : ℕ) | p) = powerSign a b c n p := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : (↑(c * z) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.not_dvd_mul (fun d => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hd d))
      (avoidsZ hp hd hs hxy hn he)
  have h := congrArg (fun i : ℕ => (i : ZMod p)) he
  push_cast at h
  rcases hp.dvd_mul.mp hd with ha | hb
  · apply extractSign hn ht hu (y : ZMod p)
    rw [(ZMod.natCast_eq_zero_iff a p).mpr ha] at h ⊢
    linear_combination h
  · apply extractSign hn ht hu (x : ZMod p)
    rw [(ZMod.natCast_eq_zero_iff b p).mpr hb] at h ⊢
    linear_combination h

/-- A finite test solely on the coefficients and n. -/
structure Certificate (a b c n : ℕ) : Prop where
  abSquarefree : Squarefree (a*b)
  cSquarefree : Squarefree c
  coprime : (a*b).Coprime c
  two : ∀ p ∈ (a*b).primeFactorsList, p % 8 = 1
  split : ∀ p ∈ (a*b).primeFactorsList, 2*n ∣ p-1
  negative : ((a*b).primeFactorsList.map (powerSign a b c n)).prod = -1

theorem integerObstruction (hc : Certificate a b c n) (hn : 2 ≤ n)
    (hxy : x.Coprime y) (hz : z ≠ 0) :
    a * x ^ (2*n) ≠ b * y ^ (2*n) + c * z ^ n := by
  intro he
  have hnz := mul_ne_zero hc.cSquarefree.ne_zero hz
  apply excludesNegative hc.abSquarefree.ne_zero hc.two hxy hn hnz he
  rw [← hc.negative]
  have hl (i : ℕ) (hi : i ∈ (a*b).primeFactorsList) : i ≠ 0 :=
    (Nat.prime_of_mem_primeFactorsList hi).ne_zero
  have heq := jacobiSym.list_prod_right (a := ((c*z : ℕ) : ℤ)) hl
  rw [Nat.prod_primeFactorsList hc.abSquarefree.ne_zero] at heq
  rw [heq]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact primeCharacter (Nat.prime_of_mem_primeFactorsList hi)
    (Nat.dvd_of_mem_primeFactorsList hi) hc.abSquarefree hc.coprime hn (hc.split i hi) hxy he

#print axioms squareDiv
#print axioms noCollision
#print axioms avoidsZ
#print axioms reciprocityPrime
#print axioms excludesNegative
#print axioms extractSign
#print axioms primeCharacter
#print axioms integerObstruction
end PowerReciprocity
