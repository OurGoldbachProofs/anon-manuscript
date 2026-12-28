module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallFinite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {q k : ℕ} {b : ℤ}

/-- Schinzel's obstruction to a polynomial identity with positive leading
coefficients. The numerator may be any positive multiple of four. -/
theorem three_terms (hk : 0 < k) (hq : 0 < q)
    (hb : IsCoprime b (q : ℤ)) (hs : ∃ a : ℤ, a ^ 2 ≡ b [ZMOD q])
    (P Q R : Polynomial ℤ) (hP : 0 < P.leadingCoeff) (hQ : 0 < Q.leadingCoeff)
    (hR : 0 < R.leadingCoeff) :
    4 * (k : Polynomial ℤ) * P * Q * R ≠ progression q b * (P * Q + P * R + Q * R) := by
  intro h
  obtain ⟨B, hB⟩ := eventually_natural P hP
  obtain ⟨C, hC⟩ := eventually_natural Q hQ
  obtain ⟨D, hD⟩ := eventually_natural R hR
  obtain ⟨t, ht, p, _, hp, hmiss⟩ := missed_affine_prime hk hq hb hs
    (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ))
    (B + C + D)
  obtain ⟨x, hx, hx', hx''⟩ := hB t (by omega)
  obtain ⟨y, hy, hy', hy''⟩ := hC t (by omega)
  obtain ⟨z, hz, hz', hz''⟩ := hD t (by omega)
  apply hmiss
  refine ⟨x, y, z, hx'', hy'', hz'', hx, hy, hz, ?_⟩
  have he := congrArg (Polynomial.eval (t : ℤ)) h
  simp only [progression, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_natCast,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hx', hy', hz', ← hp] at he
  exact_mod_cast he

/-- A shorter identity could be lengthened by splitting its last unit fraction. -/
theorem two_terms (hk : 0 < k) (hq : 0 < q)
    (hb : IsCoprime b (q : ℤ)) (hs : ∃ a : ℤ, a ^ 2 ≡ b [ZMOD q])
    (P Q : Polynomial ℤ) (hP : 0 < P.leadingCoeff) (hQ : 0 < Q.leadingCoeff) :
    4 * (k : Polynomial ℤ) * P * Q ≠ progression q b * (P + Q) := by
  intro h
  apply three_terms hk hq hb hs P (Q + 1) (Q * (Q + 1)) hP
    (positive_increment hQ) (positive_split hQ)
  calc
    _ = 4 * (k : Polynomial ℤ) * P * Q * (Q + 1) ^ 2 := by ring
    _ = _ := by rw [h]; ring

theorem one_term (hk : 0 < k) (hq : 0 < q)
    (hb : IsCoprime b (q : ℤ)) (hs : ∃ a : ℤ, a ^ 2 ≡ b [ZMOD q])
    (P : Polynomial ℤ) (hP : 0 < P.leadingCoeff) :
    4 * (k : Polynomial ℤ) * P ≠ progression q b := by
  intro h
  apply two_terms hk hq hb hs (P + 1) (P * (P + 1))
    (positive_increment hP) (positive_split hP)
  rw [← h]
  ring

/-- The original numerator, in the variable ranging over the progression. -/
theorem schinzel_four (hq : 0 < q) (hb : IsCoprime b (q : ℤ))
    (hs : ∃ a : ℤ, a ^ 2 ≡ b [ZMOD q]) (P Q R : Polynomial ℤ)
    (hP : 0 < P.leadingCoeff) (hQ : 0 < Q.leadingCoeff) (hR : 0 < R.leadingCoeff) :
    4 * P * Q * R ≠ progression q b * (P * Q + P * R + Q * R) := by
  simpa using three_terms (by decide : 0 < 1) hq hb hs P Q R hP hQ hR

/-- The full obstruction on primes, specialized to four and stated directly
with integer witnesses and rational polynomial evaluations. -/
theorem mordell_wall {r : ℕ} (hq : 0 < q) (hr : r.Coprime q)
    (hs : ∃ a : ℕ, a ^ 2 ≡ r [MOD q])
    (L : List (Polynomial ℚ × Polynomial ℚ × Polynomial ℚ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ r [MOD q] ∧
      ∀ P Q R : Polynomial ℚ, (P, Q, R) ∈ L →
        ¬∃ x y z : ℕ, P.eval (p : ℚ) = (x : ℚ) ∧ Q.eval (p : ℚ) = (y : ℚ) ∧
          R.eval (p : ℚ) = (z : ℚ) ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
          4 * x * y * z = p * (x * y + x * z + y * z) := by
  simpa only [Valid, Representation, mul_one] using
    missed_primes (by decide : 0 < 1) hq hr hs L B


theorem omitted_three (X : Fin 3 → ℕ) :
    omitted X = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
  rw [omitted, Fin.sum_univ_three]
  rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} from by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} from by decide,
      show (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} from by decide]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  ring

theorem works_of_three {m p x y z : ℕ} {P Q R : Polynomial ℚ}
    (hP : P.eval (p : ℚ) = (x : ℚ)) (hQ : Q.eval (p : ℚ) = (y : ℚ))
    (hR : R.eval (p : ℚ) = (z : ℚ)) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : m * x * y * z = p * (x * y + x * z + y * z)) :
    Works m p ![P, Q, R] := by
  refine ⟨![x, y, z], ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    exact ⟨hP, hQ, hR, fun i => Fin.elim0 i⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    exact ⟨hx, hy, hz, fun i => Fin.elim0 i⟩
  · rw [Fin.prod_univ_three, omitted_three, ← mul_assoc, ← mul_assoc]
    exact h

/-- Every fixed numerator at least four has a finite-family obstruction
on primes congruent to one modulo any prescribed modulus. -/
theorem general_wall {m : ℕ} (hq : 0 < q) (hm : 3 < m)
    (L : List (Polynomial ℚ × Polynomial ℚ × Polynomial ℚ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ 1 [MOD q] ∧
      ∀ P Q R : Polynomial ℚ, (P, Q, R) ∈ L →
        ¬∃ x y z : ℕ, P.eval (p : ℚ) = (x : ℚ) ∧ Q.eval (p : ℚ) = (y : ℚ) ∧
          R.eval (p : ℚ) = (z : ℚ) ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
          m * x * y * z = p * (x * y + x * z + y * z) := by
  let F (T : Polynomial ℚ × Polynomial ℚ × Polynomial ℚ) := ![T.1, T.2.1, T.2.2]
  obtain ⟨p, hp, hprime, hmod, h⟩ := missed_one_primes hq hm (L.map F) B
  refine ⟨p, hp, hprime, hmod, ?_⟩
  intro P Q R hL hw
  obtain ⟨x, y, z, hP, hQ, hR, hx, hy, hz, he⟩ := hw
  exact h (F (P, Q, R)) (List.mem_map_of_mem hL) (works_of_three hP hQ hR hx hy hz he)

end Ese.Wall
