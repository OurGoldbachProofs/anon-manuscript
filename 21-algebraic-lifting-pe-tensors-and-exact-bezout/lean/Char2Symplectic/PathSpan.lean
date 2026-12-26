import Char2Symplectic.CubicFilter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Filter
open Matrix

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- A path with two endpoint phases separates each ordered word from
the product in the opposite order. -/
theorem isolate [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (u v : K) (h : v+u = 1) (A B : V)
    (p : A+B ∈ W) (q : u • A + v • B ∈ W) : A ∈ W := by
  have e : v • (A+B) + (u • A + v • B) = A := by
    rw [smul_add,add_add_add_comm,← add_smul,← add_smul,h,CharTwo.add_self_eq_zero,
      one_smul,zero_smul,add_zero]
  exact e ▸ W.add_mem (W.smul_mem v p) q

/-- A positive-length word span containing an invertible matrix and
stable under its left action also contains the unit. -/
theorem leftStable {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
    (W : Submodule K A) (M : A) (hm : IsUnit M)
    (mem : M ∈ W) (closed : ∀ x ∈ W, M*x ∈ W) : (1 : A) ∈ W := by
  let f : W →ₗ[K] W := (LinearMap.mulLeft K M).restrict closed
  have hi : Function.Injective f := by
    intro u v hu
    apply Subtype.ext
    exact hm.mul_left_cancel (congrArg Subtype.val hu)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨M,mem⟩
  have h : M * (x : A) = M := congrArg Subtype.val hx
  have e : (x : A) = 1 := hm.mul_left_cancel (h.trans (mul_one M).symm)
  exact e ▸ x.property

def block (M : Matrix (Fin 2 × I) (Fin 2 × I) K) (a b : Fin 2) : Matrix I I K :=
  fun i j => M (a,i) (b,j)

def blockSpace (W : Submodule K (Matrix I I K)) :
    Submodule K (Matrix (Fin 2 × I) (Fin 2 × I) K) where
  carrier := {M | ∀ a b, block M a b ∈ W}
  zero_mem' := fun _ _ => W.zero_mem
  add_mem' := fun h g a b => W.add_mem (h a b) (g a b)
  smul_mem' := fun c _ h a b => W.smul_mem c (h a b)

omit [DecidableEq I] in
theorem blockMul (M N : Matrix (Fin 2 × I) (Fin 2 × I) K) (a b : Fin 2) :
    block (M*N) a b = block M a 0 * block N 0 b + block M a 1 * block N 1 b := by
  ext i j
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem identityFromBlocks (W : Submodule K (Matrix I I K))
    (M : Matrix (Fin 2 × I) (Fin 2 × I) K)
    (hm : IsUnit M) (mem : ∀ a b, block M a b ∈ W)
    (closed : ∀ X ∈ W, ∀ Y ∈ W, X * Y ∈ W) :
    (1 : Matrix I I K) ∈ W := by
  have one : (1 : Matrix (Fin 2 × I) (Fin 2 × I) K) ∈ blockSpace W := by
    apply leftStable (blockSpace W) M hm mem
    intro N hn a b
    rw [blockMul]
    exact W.add_mem (closed _ (mem a 0) _ (hn 0 b)) (closed _ (mem a 1) _ (hn 1 b))
  have h := one 0 0
  have e : block (1 : Matrix (Fin 2 × I) (Fin 2 × I) K) 0 0 = 1 := by
    ext i j
    simp [block,Matrix.one_apply]
  rwa [e] at h

/-- The four compressions correspond to the axes and two distinct
nonzero slopes. No closure under adjoint is assumed. -/
theorem compressionSpan [CharP K 2] (W : Submodule K (Matrix I I K))
    (u v : K) (h : v+u = 1)
    (M : Matrix (Fin 2 × I) (Fin 2 × I) K) (hm : IsUnit M)
    (ha : block M 0 0 ∈ W) (hd : block M 1 1 ∈ W)
    (h₁ : (block M 0 0 + block M 1 1) + (block M 0 1 + block M 1 0) ∈ W)
    (h₂ : (block M 0 0 + block M 1 1) + (u • block M 0 1 + v • block M 1 0) ∈ W)
    (closed : ∀ X ∈ W, ∀ Y ∈ W, X * Y ∈ W) :
    (1 : Matrix I I K) ∈ W := by
  have diag := W.add_mem ha hd
  have p := (W.add_mem_iff_right diag).mp h₁
  have q := (W.add_mem_iff_right diag).mp h₂
  have b := isolate W u v h _ _ p q
  have c := (W.add_mem_iff_right b).mp p
  apply identityFromBlocks W M hm _ closed
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact b
  · exact c
  · exact hd

end Char2Symplectic.Filter
