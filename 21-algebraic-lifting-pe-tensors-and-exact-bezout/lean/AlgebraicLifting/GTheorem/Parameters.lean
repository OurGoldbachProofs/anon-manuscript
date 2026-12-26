import AlgebraicLifting.GTheorem.Free

/-! A generic matrix supplies linear parameters on every facet and an extra linear form. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

variable [Fintype σ] [Fintype ι]

def form (a : σ → K) : Poly σ K := ∑ j, C (a j) * X j

theorem combine (b : ι → K) (a : ι → σ → K) :
    ∑ i, C (b i) * form (a i) = form fun j => ∑ i, b i * a i j := by
  simp only [form,map_sum,map_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem cut_form {S : Finset σ} (e : ι ≃ S) (a : σ → K) :
    cut S (form a) = bind₁ (fun j => X (e j).val) (form (fun j => a (e j))) := by
  rw [form,map_sum,← sum_subset (subset_univ S) (by
    intro i _ hi
    rw [map_mul,cut_X,ite_eq_right hi,mul_zero]),form,map_sum]
  symm
  refine sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
    (fun _ _ _ _ h => e.injective (Subtype.ext h)) (fun j hj =>
      ⟨e.symm ⟨j,hj⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩) ?_
  intro i _
  symm
  rw [map_mul,cut_X,ite_eq_left (e i).property,map_mul,bind₁_C_right,bind₁_X_right]
  exact congrArg (· * X (e i).val) ((cut S).commutes _)

theorem solve_row {S : Finset σ} (e : ι ≃ S) (a : ι → σ → K)
    (B : Matrix ι ι K) (hb : B * Matrix.of (fun i j => a i (e j)) = 1)
    (i : σ) (hi : i ∈ S) :
    ∃ (u : ι → K) (b : σ → K), b i = 1 ∧ (∀ j ∈ S, j ≠ i → b j = 0) ∧
    ∑ k, C (u k) * form (a k) = ∑ j, C (b j) * X j := by
  obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
  have he (j : ι) : ∑ l, B k l * a l (e j) = if k = j then 1 else 0 := by
    rw [← Matrix.one_apply,← hb,Matrix.mul_apply]
    rfl
  refine ⟨B k,fun j => ∑ l, B k l * a l j,?_,?_,combine _ _⟩
  · simpa [hk] using he k
  intro j hj hji
  obtain ⟨l,hl⟩ := e.surjective ⟨j,hj⟩
  have hn : k ≠ l := fun h => hji (congrArg Subtype.val (hl.symm.trans ((congrArg e h.symm).trans hk)))
  simpa only [hl,ite_eq_right hn] using he l


theorem independent_row {S : Finset σ} (e : ι ≃ S) (a : ι → σ → K)
    (B : Matrix ι ι K) (hb : Matrix.of (fun i j => a i (e j)) * B = 1)
    (p : Poly ι K) (h : cut S (bind₁ (fun i => form (a i)) p) = 0) : p = 0 := by
  let g (j : σ) : Poly ι K := if hj : j ∈ S then form (B (e.symm ⟨j,hj⟩)) else 0
  have hg (i : ι) : g (e i) = form (B i) := by simp [g,(e i).property]
  have E : (bind₁ g).comp ((cut S).comp (bind₁ fun i => form (a i))) =
      AlgHom.id K (Poly ι K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,bind₁_X_right,cut_form e,bind₁_bind₁,hg,AlgHom.id_apply]
    rw [form,map_sum]
    simp only [map_mul,bind₁_C_right,bind₁_X_right]
    rw [combine (fun j => a i (e j)) (fun j => B j)]
    have hh (j : ι) : ∑ k, a i (e k) * B k j = if i = j then 1 else 0 := by
      rw [← Matrix.one_apply,← hb,Matrix.mul_apply]
      rfl
    simp [form,hh,ite_mul]
  have hh := DFunLike.congr_fun E p
  simpa only [AlgHom.comp_apply,h,map_zero,AlgHom.id_apply] using hh.symm

end AlgebraicLifting.GTheorem
