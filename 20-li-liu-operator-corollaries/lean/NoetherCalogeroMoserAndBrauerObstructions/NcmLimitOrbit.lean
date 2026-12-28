import NoetherCalogeroMoserAndBrauerObstructions.NcmKrylov
import NoetherCalogeroMoserAndBrauerObstructions.NcmDegeneration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial
variable (k : Type*) [Field k] (n : ℕ)

theorem limit_orbit (t : ℕ) (i : Fin n) (hi : i.val ≤ t) :
    orbitColumn (limitMatrix k n) t i = if i.val = t then (-1 : k)^t else 0 := by
  induction t generalizing i with
  | zero => simp [orbit_zero, Nat.eq_zero_of_le_zero hi]
  | succ t ih =>
    rw [orbit_succ, mulVec, dotProduct]
    by_cases he : i.val = t+1
    · let j : Fin n := ⟨t, by omega⟩
      rw [Finset.sum_eq_single j]
      · have hji : j < i := by show t < i.val; omega
        rw [ih j le_rfl]
        simp [limitMatrix, hji, j, he, pow_succ']
      · intro b _ hb
        by_cases hbi : b < i
        · have hb' : b.val ≠ t := fun h => hb (Fin.ext h)
          rw [ih b (by omega), ite_eq_right hb', mul_zero]
        · simp [limitMatrix, hbi]
      · simp
    · rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hbi : b < i
      · rw [ih b (by omega), ite_eq_right (by omega), mul_zero]
      · simp [limitMatrix, hbi]

theorem limit_cyclic : (krylov (limitMatrix k n)).det ≠ 0 := by
  have h : (krylov (limitMatrix k n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    exact (limit_orbit k n j.val i hij.le).trans (ite_eq_right (ne_of_lt (show i.val < j.val from hij)))
  rw [det_of_isLowerTriangular _ h]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change orbitColumn (limitMatrix k n) i.val i ≠ 0
  rw [limit_orbit _ _ _ _ le_rfl]; simp

theorem generic_cyclic : (krylov (spectral (rootVar k n))).det ≠ 0 := by
  have h := specializes_nonzero (stepRatio k n) (ratio_independent k n)
    (krylov (familyMatrix k n)).det
  simp only [RingHom.map_det, RingHom.mapMatrix_apply, krylov_map, generic_family,
    special_family] at h
  exact h (limit_cyclic k n)

end NoetherCalogeroMoserAndBrauerObstructions
