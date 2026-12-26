import AlgebraicLifting.Projective.ThreeFaces

/-! A two-dimensional torus component coexists with a simple isolated
solution and a deficit of exactly one. This works over any field having
a nonzero parameter different from one. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Projective.Three
open MeasureTheory MixedVolume MvPolynomial Intersection AlgebraicLifting.Convex
open scoped Pointwise
variable {K : Type} [Field K]

theorem plane_not_isolated (a : K) (x : I → K) (h : x 0 = 1) :
    ¬ IsIsolatedZero (rows a) x := by
  let g : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
    aeval (fun j => if j = 0 then 1 else X j)
  have he : (aeval x).comp g = (aeval (R := K) x : MvPolynomial I K →ₐ[K] K) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = 0 <;> simp [g,hj,h]
  have hf (i) : rows a i ∈ RingHom.ker g := by
    rw [RingHom.mem_ker,row_eq,map_mul]
    simp [g]
  have hl : RingHom.ker g ≤ pointIdeal x := by
    intro p hp
    change eval x p = 0
    rw [← aeval_eq_eval,← he,AlgHom.comp_apply,show g p = 0 from hp,map_zero]
  intro h'
  have hn : X 1 - C (x 1) ∈ RingHom.ker g := by
    rw [h'.2 _ (RingHom.ker_isPrime _) hf hl]
    change eval x (X 1 - C (x 1)) = 0
    simp
  have hh := congrArg (eval (fun _ : I => x 1 + 1)) (show g (X 1 - C (x 1)) = 0 from hn)
  simp [g] at hh

theorem torus_locus (a : K) (x : I → K) (hx : ∀ i, x i ≠ 0) :
    TorusZero (rows a) x ↔ x 0 = 1 ∨ x = fun _ => a := by
  constructor
  · intro h
    by_cases h₀ : x 0 = 1
    · exact Or.inl h₀
    right
    funext i
    have hi := h.2 i
    simpa [row_eq,h₀,sub_eq_zero] using hi
  rintro (h|rfl)
  · exact ⟨hx,fun i => by simp [row_eq,h]⟩
  exact ⟨hx,fun i => by simp [row_eq]⟩

theorem simple_point {a : K} (h : a ≠ 1) :
    IsIsolatedZero (rows a) (fun _ => a) ∧ MixedVolume.multiplicity (rows a) (fun _ => a) = 1 := by
  apply simple_isolated_multiplicity
  · intro i; simp [row_eq]
  have e : (Matrix.of fun i j => eval (fun _ : I => a) (pderiv j (rows a i))) =
      Matrix.diagonal (fun _ : I => a-1) := by
    ext i j
    by_cases he : i = j
    · subst j; simp [row_eq,pderiv_X]
    simp [row_eq,pderiv_X,he]
  rw [e,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => sub_ne_zero.mpr h

theorem isolated_locus {a : K} (ha : a ≠ 0) (h : a ≠ 1) (x : I → K) :
    TorusZero (rows a) x ∧ IsIsolatedZero (rows a) x ↔ x = fun _ => a := by
  constructor
  · rintro ⟨hx,hi⟩
    exact ((torus_locus a x hx.1).mp hx).resolve_left (fun e => plane_not_isolated a x e hi)
  rintro rfl
  exact ⟨(torus_locus _ _ (fun _ => ha)).mpr (.inr rfl),(simple_point h).1⟩

theorem edge_deficit {a : K} (ha : a ≠ 0) (h : a ≠ 1) :
    ¬ BernsteinCondition regions (rows a) ∧
    (∀ i, supportHull (rows a i) = (regions i).body) ∧
    (∃ x, TorusZero (rows a) x ∧ ¬ IsIsolatedZero (rows a) x) ∧
    ∃ Z : Finset (I → K), (∀ x, x ∈ Z ↔ TorusZero (rows a) x ∧ IsIsolatedZero (rows a) x) ∧
      ((∑ x ∈ Z, MixedVolume.multiplicity (rows a) x : ℕ) : ℝ) + 1 =
        mixedVolume (fun i => (regions i).body) := by
  refine ⟨bad ha,actual ha,⟨1,(torus_locus _ _ (fun _ => one_ne_zero)).mpr (.inl rfl),
    plane_not_isolated a 1 rfl⟩,{fun _ => a},fun x => ?_,?_⟩
  · rw [Finset.mem_singleton,isolated_locus ha h]
  rw [Finset.sum_singleton,(simple_point h).2,mixed]
  norm_num

end AlgebraicLifting.Projective.Three
