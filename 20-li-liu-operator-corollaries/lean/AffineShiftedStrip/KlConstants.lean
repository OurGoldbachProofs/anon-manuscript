import AffineShiftedStrip.BinaryWitnesses
import AffineShiftedStrip.KlCritical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


def cubeRatio (Q M G B : ℚ) : Prop :=
  1 ≤ B ∧ M^3 ≤ B*Q^2 ∧ G^3 ≤ B^2*Q ∧ (M^3 = B*Q^2 ∨ G^3 = B^2*Q)

instance (Q M G B : ℚ) : Decidable (cubeRatio Q M G B) := by unfold cubeRatio; infer_instance

def globalCube : ℚ := 2^2 * 4 * (125/64)^2 * 2^3 * (1331/1024)^6

theorem smallRatios :
    cubeRatio 2 1 2 2 ∧ cubeRatio 4 3 4 4 ∧ cubeRatio 8 5 2 (125/64) ∧
    cubeRatio 16 7 4 2 ∧ cubeRatio 32 11 2 (1331/1024) := by decide +kernel

theorem multiplicities :
    (Binary.primes 1).length = 2 ∧ (Binary.primes 2).length = 1 ∧
    (Binary.primes 3).length = 2 ∧ (Binary.primes 4).length = 3 ∧
    (Binary.primes 5).length = 6 := by decide +kernel

theorem constantValue :
    globalCube = 86873708023316116890625/36893488147419103232 := by norm_num [globalCube]

theorem constantProduct :
    let mult := fun i => (Binary.primes i).length
    (2:ℚ)^(mult 1) * 4^(mult 2) * (125/64)^(mult 3) * 2^(mult 4) * (1331/1024)^(mult 5)
      = globalCube ∧ globalCube = 86873708023316116890625/36893488147419103232 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := multiplicities
  refine ⟨?_,constantValue⟩
  dsimp only
  rw [h₁,h₂,h₃,h₄,h₅,pow_one]
  rfl

theorem largeRatio (Q : ℝ) (hQ : 64 ≤ Q) (f : ℕ) :
    (2*Real.sqrt Q)^3 ≤ Q^2 ∧ ((2:ℝ)^Nat.gcd 2 f)^3 ≤ Q := by
  have hs := Real.sq_sqrt (show 0 ≤ Q by linarith)
  have h : 8 ≤ Real.sqrt Q := by nlinarith only [hs,hQ,Real.sqrt_nonneg Q]
  constructor
  · calc
      _ = 8 * (Real.sqrt Q)^3 := by ring
      _ ≤ Real.sqrt Q * (Real.sqrt Q)^3 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = Q^2 := by rw [← pow_succ',show 3+1 = 2*2 by rfl, pow_mul,hs]
  · have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.gcd_le_left f (by decide : 0<2))
    exact (pow_le_pow_left₀ (by positivity) ht 3).trans (by norm_num; exact hQ)

theorem cubicBudget (Q G B : ℝ) (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hB : 1 ≤ B)
    (hg : G^3 ≤ B^2*Q) :
    Real.sqrt (Q*G)^3 ≤ B*Q^2 := by
  have hp : 0 ≤ B := by linarith
  have ht : (Real.sqrt (Q*G)^3)^2 ≤ (B*Q^2)^2 := by
    rw [← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (by positivity)]
    calc
      _ = Q^3 * G^3 := by ring
      _ ≤ Q^3 * (B^2*Q) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq ht (by positivity)

theorem exponentBudget (e : ℕ) (Q G B z M : ℝ) (hQ : 1 ≤ Q) (hG : 0 ≤ G)
    (hB : 1 ≤ B) (hg : G^3 ≤ B^2*Q) (hm : M^3 ≤ B*Q^2)
    (hz : 0 ≤ z) (h1 : e = 1 → z ≤ M)
    (h2 : ∀ r, e = 3*r → z ≤ Q^(2*r))
    (h3 : ∀ r, e = 3*r+2 → z ≤ Q^(2*r+1))
    (h4 : ∀ r, 0 < r → e = 3*r+1 → z ≤ Q^(2*r)*Real.sqrt (Q*G)) :
    z^3 ≤ B*Q^(2*e) := by
  have hq : 0 ≤ Q := by linarith
  by_cases he : e = 1
  · rw [he]
    exact (pow_le_pow_left₀ hz (h1 he) 3).trans hm
  let r := e/3
  rcases show e = 3*r ∨ e = 3*r+2 ∨ e = 3*r+1 by unfold r; omega with h|h|h
  · refine (pow_le_pow_left₀ hz (h2 r h) 3).trans ?_
    rw [← pow_mul,show 2*r*3 = 2*e by omega]
    exact le_mul_of_one_le_left (by positivity) hB
  · refine (pow_le_pow_left₀ hz (h3 r h) 3).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hQ (by omega : (2*r+1)*3 ≤ 2*e)).trans
      (le_mul_of_one_le_left (by positivity) hB)
  · refine (pow_le_pow_left₀ hz (h4 r (by omega) h) 3).trans ?_
    rw [mul_pow,← pow_mul]
    refine (mul_le_mul_of_nonneg_left (cubicBudget Q G B hq hG hB hg)
      (pow_nonneg hq _)).trans_eq ?_
    rw [mul_left_comm,← pow_add,show 2*r*3+2 = 2*e by omega]

variable {R : Type} [CommRing R] [Fintype R] [CharP R 2] [DecidableEq R]
variable {C : Chain R} (P : Uniformizer C)
variable {K : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
variable (D : Residue P K)

theorem primitiveBound (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (θ : AddChar K ℂ) (hθ : θ.IsPrimitive) (htr : ∀ x : K, θ (x^2) = θ x)
    (f : ℕ) (hf : C.q = 2^f) (a b : R) (hb : C.v b = 0) (c : K) (hc : c ≠ 0)
    (ht : ∀ z, ψ (P.π^(C.e-1)*z) = θ (c*D.red z))
    (B M : ℝ) (hB : 1 ≤ B) (hg : ((2:ℝ)^Nat.gcd 2 f)^3 ≤ B^2*C.q)
    (hm : M^3 ≤ B*(C.q:ℝ)^2) (hs : C.e = 1 → ‖kl ψ a b‖ ≤ M) :
    ‖kl ψ a b‖^3 ≤ B*(C.q:ℝ)^(2*C.e) := by
  have q : (1:ℝ) ≤ C.q := by exact_mod_cast C.hq
  refine exponentBudget _ _ _ _ _ _ q (by positivity) hB hg hm (norm_nonneg _) hs ?_ ?_ ?_
  · intro r hr
    have h := localizedBound P ψ hψ a b hb r (by omega)
    exact h.trans_eq (by congr 1;omega)
  · intro r hr
    have h := localizedBound P ψ hψ a b hb (r+1) (by omega)
    exact h.trans_eq (by congr 1;omega)
  · intro r hr he
    apply criticalBound P D ψ hψ θ hθ htr f hf r hr he a b hb c hc
    rwa [show 3*r = C.e-1 by omega]

end AffineShiftedStrip.Kloosterman
