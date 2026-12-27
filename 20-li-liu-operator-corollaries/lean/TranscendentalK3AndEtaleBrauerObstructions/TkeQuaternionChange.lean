import TranscendentalK3AndEtaleBrauerObstructions.TkeSurface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Explicit algebra isomorphisms for the quaternion charts. -/

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {R : Type*} [CommRing R] {M b c : R}

/-- Send the second generator of the source to $(x+iy)j$ in the target.
Only the norm of the twisting factor must be invertible. -/
def normChange (x y t : R) (h : b = c * (x^2 - M*y^2)) (ht : (x^2 - M*y^2)*t = 1) :
    QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c where
  toFun q := ⟨q.re,q.imI,x*q.imJ + M*y*q.imK,y*q.imJ + x*q.imK⟩
  invFun q := ⟨q.re,q.imI,t*(x*q.imJ - M*y*q.imK),t*(x*q.imK - y*q.imJ)⟩
  left_inv q := by
    apply QuaternionAlgebra.ext
    · rfl
    · rfl
    · dsimp
      linear_combination q.imJ * ht
    · dsimp
      linear_combination q.imK * ht
  right_inv q := by
    apply QuaternionAlgebra.ext
    · rfl
    · rfl
    · dsimp
      linear_combination q.imJ * ht
    · dsimp
      linear_combination q.imK * ht
  map_mul' p q := by
    subst b
    apply QuaternionAlgebra.ext <;> simp <;> ring
  map_add' p q := by apply QuaternionAlgebra.ext <;> simp <;> ring
  commutes' z := by simp [QuaternionAlgebra.algebraMap_eq]

variable {F : Type*} [Field F]

noncomputable def normRatio {m b c : F} (hb : b ≠ 0) (hc : c ≠ 0)
    (x y : F) (h : b/c = x^2 - m*y^2) :
    QuaternionAlgebra F m 0 b ≃ₐ[F] QuaternionAlgebra F m 0 c :=
  normChange x y (b/c)⁻¹ (by rw [← h, mul_div_cancel₀ _ hc])
    (by rw [← h, mul_inv_cancel₀ (div_ne_zero hb hc)])

set_option maxHeartbeats 1000000 in
noncomputable def splitQuaternion [NeZero (2 : F)] {m b : F}
    (s : F) (hm : m ≠ 0) (hs : m = s^2) (hb : b ≠ 0) :
    QuaternionAlgebra F m 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun q := !![q.re + s*q.imI, b*(q.imJ + s*q.imK);
                 q.imJ - s*q.imK, q.re - s*q.imI]
  invFun A := ⟨(A 0 0 + A 1 1)/2,(A 0 0 - A 1 1)/(2*s),
               (A 0 1/b + A 1 0)/2,(A 0 1/b - A 1 0)/(2*s)⟩
  left_inv q := by
    have h : s ≠ 0 := by intro e; exact hm (by rw [hs,e]; simp)
    apply QuaternionAlgebra.ext <;> simp <;> field_simp <;> ring
  right_inv A := by
    have h : s ≠ 0 := by intro e; exact hm (by rw [hs,e]; simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  map_mul' p q := by
    subst m
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' x := by
    rw [Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) F)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.algebraMap_eq]

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
