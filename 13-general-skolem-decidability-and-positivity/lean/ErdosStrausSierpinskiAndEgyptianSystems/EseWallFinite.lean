module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {k m : ℕ}

/-- With a fixed denominator modulus and threshold, a successful evaluation
extends to *every* smaller positive argument in the same residue class. -/
theorem descent (hm : 0 < m) (P : Fin k → Polynomial ℚ) :
    ∃ D B : ℕ, 0 < D ∧ ∀ {n b : ℕ}, B < n → 0 < b → b ≤ n → n ≡ b [MOD D] →
      Works m n P → Works m b P := by
  choose d f hf using fun i => scaled (P i)
  obtain ⟨B, hB⟩ := eventually_formula m P
  refine ⟨∏ i, d i, B, Finset.prod_pos (fun i _ => (hf i).1), ?_⟩
  intro n b hn hb hle hmod hw
  have h := hB n hn hw
  have hs := sign_descent hm h hw hb hle
  obtain ⟨X, hX, _, _⟩ := hw
  have hi (i : Fin k) : ∃ y : ℕ, 0 < y ∧ (P i).eval (b : ℚ) = (y : ℚ) :=
    (hf i).transfer (hmod.of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) (hX i) (hs i)
  choose Y hY hY' using hi
  exact ⟨Y, hY', hY, (evaluation P Y hY').mp (congrArg (Polynomial.eval (b : ℚ)) h)⟩

theorem finite_descent (hm : 0 < m) (L : List (Fin k → Polynomial ℚ)) :
    ∃ D B : ℕ, 0 < D ∧ ∀ {n b : ℕ}, B < n → 0 < b → b ≤ n → n ≡ b [MOD D] →
      ∀ P ∈ L, Works m n P → Works m b P := by
  induction L with
  | nil => exact ⟨1, 0, by decide, fun _ _ _ _ _ h => by simp at h⟩
  | cons P L ih =>
    obtain ⟨d, a, hd, hp⟩ := descent hm P
    obtain ⟨e, b, he, hl⟩ := ih
    refine ⟨d * e, max a b, Nat.mul_pos hd he, ?_⟩
    intro n r hn hr hle hmod Q hQ
    rcases List.mem_cons.mp hQ with hQ | hQ
    · subst Q
      exact hp (by omega) hr hle (hmod.of_mul_right e)
    · exact hl (by omega) hr hle (hmod.of_mul_left d) Q hQ

/-- A progression through one defeats all formulas, whatever the numerator
strictly greater than the number of terms. -/
theorem missed_one (hm : k < m) (L : List (Fin k → Polynomial ℚ)) :
    ∃ D B : ℕ, 0 < D ∧ ∀ n > B, n ≡ 1 [MOD D] → ∀ P ∈ L, ¬Works m n P := by
  obtain ⟨D, B, hD, hd⟩ := finite_descent (by omega : 0 < m) L
  refine ⟨D, B, hD, ?_⟩
  intro n hn hmod P hP hw
  obtain ⟨X, _, hX⟩ := hd hn (by decide) (by omega) hmod P hP hw
  have := tuple_bound hX
  omega

/-- The progression through one may be intersected with any other prescribed
progression through one and still contains arbitrarily large primes. -/
theorem missed_one_primes {q : ℕ} (hq : 0 < q) (hm : k < m)
    (L : List (Fin k → Polynomial ℚ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ 1 [MOD q] ∧ ∀ P ∈ L, ¬Works m p P := by
  obtain ⟨D, C, hD, h⟩ := missed_one hm L
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max B C)
    (Nat.mul_pos hq hD).ne' (Nat.coprime_one_left _)
  exact ⟨p, by omega, hprime, hmod.of_mul_right D, h p (by omega) (hmod.of_mul_left q)⟩

/-- In particular, the obstruction for five does not require a Jacobi symbol. -/
theorem five_primes {q : ℕ} (hq : 0 < q)
    (L : List (Fin 3 → Polynomial ℚ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ 1 [MOD q] ∧ ∀ P ∈ L, ¬Works 5 p P :=
  missed_one_primes hq (by decide : 3 < 5) L B

end Ese.Wall
