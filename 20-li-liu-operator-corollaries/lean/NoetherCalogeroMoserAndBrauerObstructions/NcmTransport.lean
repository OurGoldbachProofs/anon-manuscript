import NoetherCalogeroMoserAndBrauerObstructions.NcmCompanion
import NoetherCalogeroMoserAndBrauerObstructions.NcmMoments
import NoetherCalogeroMoserAndBrauerObstructions.NcmSylvester

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

noncomputable def traceList (x : Fin n → K) (i : Fin n) :=
  (diagonal x * spectral x ^ i.val).trace

def seed (i : Fin n) : K := if i.val = 0 then 1 else 0

theorem krylov_seed (A : Matrix (Fin n) (Fin n) K) :
    krylov A *ᵥ seed = fun _ => 1 := by
  ext i
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [seed, j, krylov, orbit_zero]
  · intro l _ hl
    have he : l.val ≠ 0 := fun h => hl (Fin.ext h)
    simp [seed, he]
  · simp

theorem krylov_trace (x : Fin n → K) (h : Function.Injective x) :
    x ᵥ* krylov (spectral x) = traceList x := by
  ext i
  rw [traceList, weighted_trace x h]
  rfl

theorem recovery_intertwining (x : Fin n → K) (hx : Function.Injective x)
    (T B : Matrix (Fin n) (Fin n) K)
    (hT : spectral x * krylov (spectral x) = krylov (spectral x) * T)
    (hc : IsCoprime T.charpoly (spectral x - 1).charpoly)
    (hB : B*T - (T-1)*B = vecMulVec seed (traceList x)) :
    diagonal x * krylov (spectral x) = krylov (spectral x) * B := by
  let P := krylov (spectral x)
  have hP : (spectral x - 1) * P = P * (T - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hT]
  apply sylvester_injective T (spectral x - 1) hc
  change diagonal x * P * T - (spectral x - 1) * (diagonal x * P) =
    P * B * T - (spectral x - 1) * (P * B)
  rw [mul_assoc, ← hT, ← mul_assoc, ← mul_assoc, ← sub_mul, spectral_weighted _ hx,
    vecMulVec_mul, mul_assoc, ← mul_assoc (spectral x - 1), hP, mul_assoc, ← mul_sub,
    hB, mul_vecMulVec, krylov_seed, krylov_trace _ hx]

end NoetherCalogeroMoserAndBrauerObstructions
