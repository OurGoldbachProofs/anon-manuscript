import NoetherCalogeroMoserAndBrauerObstructions.NcmLax
import NoetherCalogeroMoserAndBrauerObstructions.NcmFPairMinors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm Finset

variable {n : ℕ} {K : Type*} [Field K]

theorem spectral_pair_minor (x : Fin n → K) (a : Σ _ : Fin n, Fin n) (ha : a ∈ finPairsLT n) :
    ((spectral x).submatrix (Subtype.val : ↥(lowerPairSet a) → Fin n) Subtype.val).det =
      x a.2 * x a.1 / (x a.2 - x a.1) ^ 2 := by
  unfold lowerPairSet
  rw [principal_pair_det _ _ _ (mem_finPairsLT.mp ha).ne]
  simp only [spectral_entry, sub_self, div_zero, zero_mul, zero_sub]
  rw [← neg_sub (x a.2) (x a.1), div_neg, mul_neg, neg_neg, div_mul_div_comm,
    mul_comm (x a.1), sq]

/-- The first spectral coordinate is the sum of all pair minors. -/
theorem spectral_first_coefficient (x : Fin n → K) (hn : 2 ≤ n) :
    (spectral x).charpoly.coeff (n - 2) =
      ∑ a ∈ finPairsLT n, x a.2 * x a.1 / (x a.2 - x a.1) ^ 2 := by
  have h := charpoly_coeff_eq_sum_minors (spectral x) 2 (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, neg_sq, one_pow, one_mul] at h
  rw [h]
  have hb := lowerPairSet_bij (n := n)
  exact (sum_nbij lowerPairSet (fun _ ha => hb.1 ha) hb.2.1 hb.2.2
    fun a ha => (spectral_pair_minor x a ha).symm).symm

variable (k : Type*) [Field k] (n : ℕ)

theorem spectral_berlekampDisc (hn : 2 ≤ n) :
    (spectral (rootVar k n)).charpoly.coeff (n - 2) = berlekampDisc k n :=
  spectral_first_coefficient _ hn

theorem berlekamp_spectral_equation [CharP k 2] (hn : 2 ≤ n) :
    berlekampRoot k n ^ 2 + berlekampRoot k n =
      (spectral (rootVar k n)).charpoly.coeff (n - 2) := by
  rw [berlekamp_equation, spectral_berlekampDisc k n hn]

end

end NoetherCalogeroMoserAndBrauerObstructions
