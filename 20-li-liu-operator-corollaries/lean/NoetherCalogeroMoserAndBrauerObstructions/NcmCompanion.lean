import NoetherCalogeroMoserAndBrauerObstructions.NcmKrylov

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial Finset
variable {K : Type*} [Field K] {n : ℕ}

def shiftTable (c : ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j.val+1 < n then (if i.val = j.val+1 then 1 else 0)
    else -c i.val

theorem last_power (A : Matrix (Fin n) (Fin n) K) :
    A ^ n = ∑ i : Fin n, (-A.charpoly.coeff i.val) • A ^ i.val := by
  have p := aeval_self_charpoly A
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin, sum_range_succ] at p
  have lead : A.charpoly.coeff n = 1 := by
    simpa only [charpoly_natDegree_eq_dim, Fintype.card_fin] using A.charpoly_monic.coeff_natDegree
  rw [lead, one_smul, add_comm] at p
  simp only [neg_smul, Finset.sum_neg_distrib]
  rw [← Fin.sum_univ_eq_sum_range] at p
  exact eq_neg_of_add_eq_zero_left p

theorem last_column (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    orbitColumn A n i =
      ∑ j : Fin n, orbitColumn A j.val i * (-A.charpoly.coeff j.val) := by
  unfold orbitColumn
  rw [last_power, sum_mulVec]
  simp only [smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem companion_relation (A : Matrix (Fin n) (Fin n) K) :
    A * krylov A = krylov A * shiftTable A.charpoly.coeff := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change (A *ᵥ orbitColumn A j.val) i = _
  rw [← orbit_succ]
  by_cases hj : j.val + 1 < n
  · let l : Fin n := ⟨j.val + 1, hj⟩
    rw [sum_eq_single l]
    · simp [shiftTable, hj, l, krylov]
    · intro b _ hb
      have hn : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [shiftTable, hj, hn]
    · simp
  · have h : j.val + 1 = n := by omega
    simp only [shiftTable, of_apply, hj, ↓reduceIte, krylov]
    rw [h, last_column]

end NoetherCalogeroMoserAndBrauerObstructions
