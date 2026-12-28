import NoetherCalogeroMoserAndBrauerObstructions.NcmTransport
import NoetherCalogeroMoserAndBrauerObstructions.NcmSpectralResultant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {K E : Type*} [Field K] [Field E] {n : ℕ}

theorem map_reconstruction (f : K →+* E) (T B : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (hB : B * T - (T - 1) * B = vecMulVec seed v) :
    B.map f * T.map f - (T.map f - 1) * B.map f = vecMulVec seed (f ∘ v) := by
  have h := congrArg f.mapMatrix hB
  rw [map_sub, map_mul, map_mul, map_sub, map_one] at h
  refine h.trans ?_
  ext i j
  simp [seed, vecMulVec_apply, apply_ite f]

theorem spectral_descent (f : K →+* E) (x : Fin n → E) (hx : Function.Injective x)
    (hP : (krylov (spectral x)).det ≠ 0)
    (hc : IsCoprime (spectral x).charpoly (spectral x - 1).charpoly)
    (T : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (hT : spectral x * krylov (spectral x) = krylov (spectral x) * T.map f)
    (hv : f ∘ v = traceList x) :
    ∃ B : Matrix (Fin n) (Fin n) K, (diagonal x).charpoly = B.charpoly.map f := by
  have h := charpoly_eq_of_mul_eq_mul hP hT
  have hh : IsCoprime T.charpoly (T-1).charpoly := by
    rw [← separated_iff]
    intro e
    have p := congrArg f e
    rw [separation_map, map_zero] at p
    apply (separated_iff (T.map f)).mpr _ p
    have ht : (T.map f - 1).charpoly = (spectral x - 1).charpoly := by
      symm
      apply charpoly_eq_of_mul_eq_mul hP
      rw [sub_mul, mul_sub, one_mul, mul_one, hT]
    rw [ht, ← h]
    exact hc
  obtain ⟨B,hB,_⟩ := sylvester_solution T (T-1) (vecMulVec seed v) hh
  refine ⟨B, ?_⟩
  rw [← charpoly_map]
  apply charpoly_eq_of_mul_eq_mul hP
  apply recovery_intertwining x hx _ _ hT
  · rwa [← h]
  · rw [← hv]
    exact map_reconstruction f T B v hB

theorem map_shiftTable (f : K →+* E) (c : ℕ → K) (g : ℕ → E)
    (h : ∀ i : Fin n, f (c i.val) = g i.val) :
    (shiftTable c : Matrix (Fin n) (Fin n) K).map f = shiftTable g := by
  ext i j
  simp [shiftTable, apply_ite f, h]

end NoetherCalogeroMoserAndBrauerObstructions
