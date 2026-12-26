import AlgebraicLifting.ProjectiveEq.FaceValue
import AlgebraicLifting.Projective.Classes

/-! Translate the affine chart, retaining the highest terms on blocks at infinity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Intersection Finset

variable {γ β K : Type} [Field K] {t : γ → β} {w : γ → ℤ} {b : β → ℤ}
  {d : β → ℕ} {p : MvPolynomial γ K} {x : γ → K}

def shift (c : γ → K) : MvPolynomial γ K →ₐ[K] MvPolynomial γ K :=
  bind₁ (fun i => X i + C (c i))

theorem eval_shift (c x : γ → K) (p : MvPolynomial γ K) :
    eval x (shift c p) = eval (x+c) p := by
  rw [shift,Core.coverEval]
  exact congrArg (fun y => eval y p) (funext fun i => by simp)

theorem unshift (c : γ → K) (p : MvPolynomial γ K) : shift (-c) (shift c p) = p := by
  have h : (shift (-c)).comp (shift c) = AlgHom.id K (MvPolynomial γ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift]
  exact DFunLike.congr_fun h p

/-- Coordinates retained by a face after undoing the translation. -/
def limitPoint (t : γ → β) (w : γ → ℤ) (b : β → ℤ) (c x : γ → K) (i : γ) : K :=
  (if w i = b (t i) then x i else 0) + (if b (t i) = 0 then c i else 0)

variable [Fintype γ] [Fintype β] [DecidableEq β]

theorem shift_variable (c x : γ → K) (i : γ) :
    FaceValue t w b x (Pi.single (t i) 1) (X i + C (c i)) (limitPoint t w b c x i) := by
  apply FaceValue.add (variable_face _)
  simpa only [floorHeight_single,Nat.cast_one,mul_one,Int.cast_eq_zero] using
    constant_face (t := t) (w := w) (b := b) (x := x) (d := Pi.single (t i) 1) (c i)

theorem shift_monomial (h : Minima t w b) (c x : γ → K) (e : γ →₀ ℕ) (z : K)
    (he : ∀ j, Finsupp.weight (blockWeight t j) e = d j) :
    FaceValue t w b x d (shift c (monomial e z)) (eval (limitPoint t w b c x) (monomial e z)) := by
  have hd : (∑ i ∈ e.support, e i • (Pi.single (t i) 1 : β → ℕ)) = d := by
    funext j
    rw [← he j,Finset.sum_apply,Finsupp.weight_apply]
    simp [Finsupp.sum,blockWeight,Pi.single_apply,eq_comm]
  rw [shift,bind₁_monomial,eval_monomial]
  have hv := FaceValue.prod h e.support (fun i => e i • (Pi.single (t i) 1 : β → ℕ))
    (fun i => (X i + C (c i)) ^ e i)
    (fun i => limitPoint t w b c x i ^ e i)
    (fun i => FaceValue.pow h (shift_variable c x i) (e i))
  have hu := FaceValue.mul h (scalar_face z) hv
  rw [zero_add,hd] at hu
  exact hu

theorem shift_homogeneous (h : Minima t w b) (c x : γ → K) (hp : BlockHomogeneous t d p) :
    FaceValue t w b x d (shift c p) (eval (limitPoint t w b c x) p) := by
  rw [p.as_sum,map_sum,map_sum]
  exact FaceValue.sum _ _ _ (fun e he => shift_monomial h c x e _ (fun j => hp j
    (mem_support_iff.mp he)))

omit [Fintype β] in
theorem form_homogeneous (t : γ → β) (a : γ → K) (j : β) :
    BlockHomogeneous t (Pi.single j 1) (blockForm t a j) := by
  classical
  intro k e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (support_sum (mem_support_iff.mpr he))
  by_cases h : t i = j
  · rw [C_mul_X_eq_monomial] at hi
    have hx := mem_singleton.mp (support_monomial_subset hi)
    rw [hx, Finsupp.weight_single, one_smul]
    simp [blockWeight, h, Pi.single_apply, eq_comm]
  simp [blockWeight, h] at hi

theorem shift_chart (h : Minima t w b) (a c x : γ → K) (j : β) :
    FaceValue t w b x (Pi.single j 1) (shift c (blockForm t a j - 1))
      (chartSum t a (limitPoint t w b c x) j - (if b j = 0 then 1 else 0)) := by
  rw [map_sub,← eval_blockForm]
  apply FaceValue.sub (shift_homogeneous h c x (form_homogeneous _ _ _))
  rw [map_one]
  simpa only [floorHeight_single,Nat.cast_one,mul_one,Int.cast_eq_zero,map_one] using
    constant_face (t := t) (w := w) (b := b) (x := x) (d := Pi.single j 1) 1

end AlgebraicLifting.ProjectiveEq
