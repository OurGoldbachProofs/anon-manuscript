import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

/-- Regular representation in the basis 1, √u. -/
def regular (u : k) : QuadraticAlgebra k u 0 →* Matrix (Fin 2) (Fin 2) k where
  toFun z := !![z.re, u * z.im; z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem regular_injective (u : k) : Function.Injective (regular u) := by
  intro z w h
  exact QuadraticAlgebra.ext (congrArg (fun A => A 0 0) h) (congrArg (fun A => A 1 0) h)

def embed (u : k) : (QuadraticAlgebra k u 0)ˣ →* GL (Fin 2) k :=
  Units.map (regular u)

theorem embed_injective (u : k) : Function.Injective (embed u) := by
  intro z w h
  exact Units.ext (regular_injective u (congrArg Units.val h))

def torus (u : k) : Subgroup (GL (Fin 2) k) := (embed u).range

theorem torus_commute {a b : GL (Fin 2) k} (ha : a ∈ torus u) (hb : b ∈ torus u) :
    a * b = b * a := by
  obtain ⟨z,rfl⟩ := ha
  obtain ⟨w,rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm]

theorem embed_det (z : (QuadraticAlgebra k u 0)ˣ) :
    GeneralLinearGroup.det (embed u z) = Units.map (Algebra.norm k) z := by
  apply Units.ext
  change (regular u z.val).det = Algebra.norm k z.val
  rw [Algebra.norm_apply]
  change _ = (DistribSMul.toLinearMap k (QuadraticAlgebra k u 0) z.val).det
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
  simp [regular, QuadraticAlgebra.norm_def, Matrix.det_fin_two]

theorem torus_order [Finite k] (u : k) [Fact (¬ IsSquare u)] :
    Nat.card (torus u) = Nat.card k ^ 2 - 1 := by
  rw [torus, ← Nat.card_congr (MonoidHom.ofInjective (embed_injective u)).toEquiv, Nat.card_units,
    Nat.card_congr (QuadraticAlgebra.equivProd u 0), Nat.card_prod, sq]

end SerreUniformitySiegelAndNonSplitCartan.Cartan
