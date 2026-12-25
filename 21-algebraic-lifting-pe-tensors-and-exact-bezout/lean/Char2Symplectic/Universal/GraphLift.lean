import Char2Symplectic.Universal.Graph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph
noncomputable section

variable {F K : Type*} [Field F] [Field K] {k : ℕ}

def vecMap (f : F →+* K) (a : V F) : V K := fun i => f (a i)

theorem decompose (a : V F) : a 0 • (![1, 0] : V F) + a 1 • (![0, 1] : V F) = a := by
  ext i
  fin_cases i <;> simp

def prolong (f : F →+* K) (T : V F ≃ₗ[F] V F) : V K →ₗ[K] V K where
  toFun a := a 0 • vecMap f (T ![1, 0]) + a 1 • vecMap f (T ![0, 1])
  map_add' a b := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' x a := by simp [smul_add, mul_smul]

theorem prolong_vecMap (f : F →+* K) (T : V F ≃ₗ[F] V F) (a : V F) :
    prolong f T (vecMap f a) = vecMap f (T a) := by
  conv_rhs => rw [← decompose a, map_add, map_smul, map_smul]
  ext i
  simp [prolong, vecMap]

theorem prolong_inv (f : F →+* K) (T : V F ≃ₗ[F] V F) (a : V K) :
    prolong f T.symm (prolong f T a) = a := by
  change prolong f T.symm (a 0 • vecMap f (T ![1, 0]) + a 1 • vecMap f (T ![0, 1])) = a
  rw [map_add, map_smul, map_smul, prolong_vecMap, prolong_vecMap,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  ext i
  fin_cases i <;> simp [vecMap]

def extendEquiv (f : F →+* K) (T : V F ≃ₗ[F] V F) : V K ≃ₗ[K] V K where
  toLinearMap := prolong f T
  invFun := prolong f T.symm
  left_inv := prolong_inv f T
  right_inv := prolong_inv f T.symm

theorem extend_apply (f : F →+* K) (T : V F ≃ₗ[F] V F) (a : V F) :
    extendEquiv f T (vecMap f a) = vecMap f (T a) := prolong_vecMap _ _ _

theorem extend_symp [CharP K 2] (f : F →+* K) (T : V F ≃ₗ[F] V F)
    (h : ∀ a b, pair (T a) (T b) = pair a b) (a b : V K) :
    pair (extendEquiv f T a) (extendEquiv f T b) = pair a b := by
  let x := vecMap f (T ![1, 0])
  let y := vecMap f (T ![0, 1])
  have hxy : pair x y = 1 := by
    have h1 : pair (T ![1, 0]) (T ![0, 1]) = 1 := by rw [h]; simp [pair]
    simpa [x, y, pair, vecMap] using congrArg f h1
  change pair (a 0 • x + a 1 • y) (b 0 • x + b 1 • y) = _
  rw [← one_mul (pair a b), ← hxy]
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  grind

theorem vecMap_row (f : F →+* K) (l : Fin k → F) (v : Fin k → V F) :
    row (fun i => f (l i)) (fun i => vecMap f (v i)) = vecMap f (row l v) := by
  ext i
  simp [row, vecMap, Finset.sum_apply]

theorem vecMap_graph (f : F →+* K) (s e z : F) (a : V F) :
    (A (f s) (f e) (f z)).mulVec (vecMap f a) = vecMap f ((A s e z).mulVec a) := by
  ext i
  fin_cases i <;>
    simp [A, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, vecMap]

variable [CharP K 2]

def Data.extend (D : Data F k) (f : F →+* K) : Data K k where
  e i := f (D.e i)
  s i := f (D.s i)
  W := D.W.map f
  C i := extendEquiv f (D.C i)
  line := vecMap f D.line
  symp i := extend_symp f (D.C i) (D.symp i)
  reciprocity i j := by
    simp only [Matrix.map_apply, ← map_add, D.reciprocity]
    by_cases h : i = j <;> simp [h]

theorem Data.restrictGood (D : Data F k) (f : F →+* K) {z : Fin k → F}
    (h : (D.extend f).Good (fun i => f (z i))) : D.Good z := by
  intro v hv hsol
  have hz : (fun i => vecMap f (v i)) = 0 := by
    apply h
    · obtain ⟨x, hx⟩ := hv
      refine ⟨f x, ?_⟩
      change row (fun i => f (D.e i)) _ = f x • vecMap f D.line
      rw [vecMap_row, hx]
      ext i
      simp [vecMap]
    · intro i
      change extendEquiv f (D.C i) (row (fun j => f (D.W i j)) _) =
        (A (f (D.s i)) (f (D.e i)) (f (z i))).mulVec (extendEquiv f (D.C i) (vecMap f (v i)))
      rw [vecMap_row, extend_apply, extend_apply, vecMap_graph]
      exact congrArg (vecMap f) (hsol i)
  ext i j
  apply f.injective
  simpa [vecMap] using congrFun (congrFun hz i) j

def Data.lift (D : Data (ZMod 2) k) (K : Type*) [Field K] [CharP K 2] : Data K k :=
  D.extend (ZMod.castHom (dvd_refl 2) K)

/-- Zero kernel over a characteristic-two field gives a binary parameter and
zero kernel in the original binary system, including all original changes of basis. -/
theorem binaryBaseDescent (D : Data (ZMod 2) k) (K : Type*) [Field K] [CharP K 2]
    (h : ∃ z, (D.lift K).Good z) : ∃ b : Fin k → ZMod 2, D.Good b := by
  obtain ⟨b, hb⟩ := binaryDescent (D.lift K) h
  let f := ZMod.castHom (dvd_refl 2) K
  have heq : (fun i => if b i = 0 then (0 : K) else 1) = fun i => f (b i) := by
    funext i
    have h2 : b i = 0 ∨ b i = 1 := by
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h01 _
    rcases h2 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq] at hb
  exact ⟨b, D.restrictGood f hb⟩

#print axioms Data.restrictGood
#print axioms binaryBaseDescent

end
#print axioms decompose
#print axioms prolong_vecMap
#print axioms prolong_inv
#print axioms extend_apply
#print axioms extend_symp
#print axioms vecMap_row
#print axioms vecMap_graph

end Char2Symplectic.Universal.Graph
