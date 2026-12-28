import NoetherCalogeroMoserAndBrauerObstructions.NcmFVandermonde
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable {n : ℕ} {E : Type*} [Field E]

def scaleWeight (e : ℕ) (z : Fin n → E) : E :=
  (∏ i, z i) * ((∏ a ∈ finPairsLT n, (z a.2 - z a.1)) ^ 2) ^ e

def scaleDegree (n e : ℕ) := n + (finPairsLT n).card * 2 * e

theorem scaleWeight_dilate (e : ℕ) (z : Fin n → E) (s : E) :
    scaleWeight e (fun i => s * z i) = s ^ scaleDegree n e * scaleWeight e z := by
  simp only [scaleWeight, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, scaleDegree, pow_add, pow_mul]
  ring

theorem scaleDegree_odd (e : ℕ) (hn : Odd n) : Odd (scaleDegree n e) := by
  obtain ⟨m,hm⟩ := hn
  refine ⟨m + (finPairsLT n).card * e, ?_⟩
  unfold scaleDegree
  rw [hm]
  ring

theorem scale_recovery (b t s : E) (m : ℕ)
    (ht : t ≠ 0) (hs : s ≠ 0) (he : s = b ^ m / t) :
    (s * b) ^ (2 * m) / (s ^ (2 * m + 1) * t ^ 2) = s := by
  have h : b ^ m = s * t := ((eq_div_iff ht).mp he).symm
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht)),
    mul_pow, pow_succ, show b ^ (2 * m) = (b ^ m)^2 by rw [mul_comm, pow_mul], h]
  ring

end

end NoetherCalogeroMoserAndBrauerObstructions
