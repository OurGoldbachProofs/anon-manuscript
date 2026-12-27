import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenDescent
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenCharacterJacobi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen

variable {D : ℕ} {z : E}

lemma split_factor {p : ℕ} [Fact p.Prime] (h : p ∣ size z) (hs : p % 3 = 1) :
    ∃ χ : MulChar (ZMod p) E, χ ≠ 1 ∧ χ ^ 3 = 1 ∧ jacobiSum χ χ ∣ z := by
  obtain ⟨χ,hχ,h3⟩ := existsCubic p hs
  rcases prime_above (normJacobi hχ h3) h with hd|hd
  · exact ⟨χ,hχ,h3,hd⟩
  rw [starJacobi h3] at hd
  exact ⟨χ⁻¹,inv_ne_one.mpr hχ,by rw [inv_pow,h3,inv_one],hd⟩

lemma lambda_factor (h : 3 ∣ size z) : (1-w) ∣ z := by
  have hn : (1-w).norm = ((3:ℕ):ℤ) := by decide
  rcases prime_above hn h with hd|hd
  · exact hd
  exact dvd_trans ⟨-w^2,by apply QuadraticAlgebra.ext <;> decide⟩ hd

/-- It suffices to check cubes, units, the ramified and inert factors, and
Jacobi sums above split primes where the radicand is a cube. -/
theorem factor_induction (P : E → Prop)
    (mul : ∀ x y, P x → P y → P (x*y)) (one : P 1) (neg : P (-1))
    (omegaP : P w) (lam : P (1-w))
    (rat : ∀ p : ℕ, p.Prime → P (p:E))
    (cube : ∀ a : E, P (a^3))
    (jac : ∀ (p : ℕ) [Fact p.Prime], p%3 = 1 → IsCubeAt D p →
      ∀ χ : MulChar (ZMod p) E, χ ≠ 1 → χ^3 = 1 → P (jacobiSum χ χ))
    (nz : z ≠ 0) (bal : Balanced D z) : P z := by
  induction ez : size z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    have step (a : E) (ha : a ∣ z) (hsize : 1 < size a) (pa : P a) (ba : Balanced D a) :
        P z := by
      obtain ⟨b,rfl⟩ := ha
      have hb := right_ne_zero_of_mul nz
      have hl : size b < n := by
        rw [← ez,size_mul]
        exact lt_mul_of_one_lt_left (size_pos hb) hsize
      exact mul a b pa (ih _ hl hb (Balanced.quotient nz bal ba) rfl)
    by_cases hu : size z = 1
    · have sqp : P (w^2) := by simpa [sq] using mul w w omegaP omegaP
      rcases unit_cases hu with e|e|e|e|e|e <;> rw [e]
      · exact one
      · exact neg
      · exact omegaP
      · simpa using mul _ _ neg omegaP
      · exact sqp
      · simpa using mul _ _ neg sqp
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu
    have : Fact p.Prime := ⟨hp⟩
    by_cases h3 : p = 3
    · subst p
      exact step (1-w) (lambda_factor hd) (by decide) lam
        (Balanced.single Nat.prime_three (by decide) (by intro e; contradiction))
    by_cases hs : p%3 = 1
    · obtain ⟨χ,hχ,hc,hj⟩ := split_factor hd hs
      have hn := normJacobi hχ hc
      by_cases hv : IsCubeAt D p
      · exact step _ hj (by rw [size_of_norm hn]; exact hp.one_lt) (jac p hs hv χ hχ hc)
          (Balanced.single hp hn (fun _ => hv))
      have hm := bal p hp hs _ hn hv
      have hg := multiplicity_pos_of_dvd hj (finite_mult hn nz)
      exact step _ (pow_dvd_of_le_multiplicity (Nat.le_of_dvd hg hm)) (by
        rw [show size (jacobiSum χ χ ^ 3) = p^3 by simp [size,hn]]
        exact one_lt_pow₀ hp.one_lt (by decide)) (cube _) (Balanced.cube D _)
    exact step _ (inert_divides h3 hs hd) (by
      simp only [size,QuadraticAlgebra.norm_natCast,Int.natAbs_pow,Int.natAbs_natCast]
      exact one_lt_pow₀ hp.one_lt (by decide)) (rat p hp) (Balanced.inert hp hs)
end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
