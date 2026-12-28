import ZariskiCancellationCharZeroDimThree.ZczHChange
import ZariskiCancellationCharZeroDimThree.ZczHFixed
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k K : Type} [Field k] [Field K]

theorem infiniteA (k : Type) [Field k] : Infinite (A k) := by
  let g := mkA k (S := Polynomial k) Polynomial.X 0 0 0 (by simp)
  have hg : g (x k) = Polynomial.X := mkA_x k _ _ _ _ _
  apply Infinite.of_injective (fun n : ℕ => x k ^ n)
  intro m n he
  change x k ^ m = x k ^ n at he
  have hh := congrArg g he
  rw [map_pow, map_pow, hg] at hh
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hh

/-- Evaluating at the point determined by an embedding of the coordinate
ring into a field splits the base extension after this embedding. -/
theorem changeField_injective (p : A k →+* K) (hp : Function.Injective p) :
    Function.Injective (changeField (p.comp (algebraMap k (A k)))) := by
  let u := p.comp (algebraMap k (A k))
  let g := changePoint K (R := K) p
  have hg : ∀ a : A k, g (changeField u a) = p a := by
    intro a
    apply inductionA k (fun b => g (changeField u b) = p b) _ _ _ _ _ _ _ a
    · intro c
      rw [changeField_scalar, AlgHom.commutes, Algebra.algebraMap_self_apply]
      rfl
    · rw [changeField_x, show g (x K) = p (x k) from changePoint_x p]
    · rw [changeField_y, show g (y K) = p (y k) from changePoint_y p]
    · rw [changeField_z, show g (z K) = p (z k) from changePoint_z p]
    · rw [changeField_t, show g (t K) = p (t k) from changePoint_t p]
    · intro a b ha hb
      rw [map_add, map_add, map_add, ha, hb]
    · intro a b ha hb
      rw [map_mul, map_mul, map_mul, ha, hb]
  intro a b he
  apply hp
  rw [← hg a, ← hg b]
  exact congrArg g he

theorem changeField_char [CharP k 2] (u : k →+* K) : CharP K 2 := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff k 2 n, ← u.injective.eq_iff, map_natCast, map_zero]

theorem transfer_fixed
    (h : ∀ (K : Type) [Field K] [CharP K 2] [Infinite K] (φ : A K →ₐ[K] Polynomial (A K)),
      IsExpMap φ → φ (x K) = Polynomial.C (x K))
    (k : Type) [Field k] [CharP k 2] (φ : A k →ₐ[k] Polynomial (A k)) (hp : IsExpMap φ) :
    φ (x k) = Polynomial.C (x k) := by
  have := domain k
  have := infiniteA k
  let L := FractionRing (A k)
  let p := algebraMap (A k) L
  have hi : Function.Injective p := IsFractionRing.injective (A k) L
  let u := p.comp (algebraMap k (A k))
  have := Infinite.of_injective p hi
  have := changeField_char u
  have he := h L (changeAction u φ) (changeAction_isExpMap u hp)
  apply Polynomial.map_injective (changeField u) (changeField_injective p hi)
  rw [← changeAction_apply, Polynomial.map_C, changeField_x, he]

end ZariskiCancellationCharZeroDimThree.Asanuma
