import TensorRigidity.SharpDiff
import TensorRigidity.SharpSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Sharp

open Matrix TensorRigidity.Pencil

variable {K F m J : Type} [Field K] [Field F] [Algebra K F]
  [Fintype m] [Fintype J] [DecidableEq m] [DecidableEq J] [Nonempty J]

/-- The projected, generic column test and the twisted support projection
have trivial joint kernel. The affine part need not vanish. -/
theorem sharp_kernel {s p e : ℕ} [ExpChar K p] [ExpChar F p]
    (hp : p.Prime) (he : 0 < e) (hd : Fintype.card (Option J) = p ^ e)
    (U : (m → K) →ₗ[K] Matrix m (J → m) K) (B : Matrix m (J → m) K)
    (hf : ∀ y, HasForm (U y + B) y) (t : m → K) (hs : CommonSupport (U t + B))
    (D : Matrix (J → m) (Fin s) K) (P : Matrix (Fin s) m K)
    (hP : P * ((U t + B) * D) = 1)
    (hD : (U t + B) * D * P * (U t + B) = U t + B)
    (δ : (J → m) → Derivation K F F) (c : (J → m) → F)
    (hc : ∀ i j, δ i (c j) = if i = j then 1 else 0)
    (h : m → F)
    (hk : (∑ i, h i • ((U (Pi.single i 1) * (1 - D * P * (U t + B))).map
      (algebraMap K F))) *ᵥ c = 0)
    (hk' : (P.map (iterateFrobenius K p e)).map (algebraMap K F) *ᵥ h = 0) :
    h = 0 := by
  let φ := iterateFrobenius K p e
  let ψ := (iterateFrobenius F p e).comp (algebraMap K F)
  let Y := (U t + B) * D
  have hi : P.map φ * Y.map φ = 1 := by
    rw [← Matrix.map_mul, show P * Y = 1 from hP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hY : (Y.map φ).map (algebraMap K F) = Y.map ψ := by
    ext i j
    simp only [Matrix.map_apply, φ, ψ, RingHom.comp_apply, iterateFrobenius_def, map_pow]
  have hr : ((U t + B).map ψ).mulVecLin.range ≤
      ((Y.map φ).map (algebraMap K F)).mulVecLin.range := by
    have ha : (U t + B).map ψ = Y.map ψ * (P * (U t + B)).map ψ := by
      rw [← Matrix.map_mul, ← Matrix.mul_assoc]
      exact congrArg (fun M : Matrix m (J → m) K => M.map ψ) hD.symm
    rw [ha, hY, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hh := sharp_support (algebraMap K F) hd U B hf t hs (D * P) h
  exact sharp_diff hp he δ c hc (fun i => U (Pi.single i 1) * (1 - D * P * (U t + B)))
    (P.map φ) (Y.map φ) hi h (sup_le_sup_left hr _ hh) hk hk'

end TensorRigidity.Sharp
