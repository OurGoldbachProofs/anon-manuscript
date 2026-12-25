import CondensedAnalytic.OperatorIdeals.C3GeoQuad

/-! The isotropic recurrence and the number of points in a polar section. -/

noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3
namespace Quad

section
variable {K E : Type} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup E] [Module K E] {B : LinearMap.BilinForm K E} {e f : E}

theorem affine_count (a b : K) (ha : a ≠ 0) :
    ∑ x : K, (if a*x + b = 0 then 1 else 0) = (1:ℕ) := by
  have he (x : K) : a*x + b = 0 ↔ x = -b/a := by
    rw [eq_div_iff ha,mul_comm x,eq_neg_iff_add_eq_zero]
  simp [he]

variable [Fintype E]

theorem transverse (h₂ : (2:K) ≠ 0) (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1)
    {y : K} (hy : y ≠ 0) :
    (∑ x, ∑ u : plane B e f,
      if B (point B e f (x,y,u)) (point B e f (x,y,u)) = 0 then 1 else 0) =
      Fintype.card (plane B e f) := by
  simp only [equation hs he hf]
  rw [sum_comm]
  simp_rw [affine_count _ _ (mul_ne_zero h₂ hy)]
  simp

theorem count_recurrence (h₂ : (2:K) ≠ 0) (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1) :
    (univ.filter fun x => B x x = 0).card =
      (Fintype.card K-1)* Fintype.card (plane B e f) +
        Fintype.card K * (univ.filter fun u => B.restrict (plane B e f) u u = 0).card := by
  let h := Equiv.ofBijective _ (point_bijective hs he hf)
  rw [card_filter,← Equiv.sum_comp h,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,h,Equiv.ofBijective_apply]
  rw [sum_comm,← add_sum_erase _ _ (mem_univ (0:K)),add_comm]
  apply congrArg₂ (· + ·)
  · rw [sum_congr rfl (fun y hy => transverse h₂ hs he hf (mem_erase.mp hy).1),
      sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]
  · simp only [equation hs he hf,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      zero_add,sum_const,card_univ,smul_eq_mul,card_filter]

theorem tangent_count (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1) :
    (univ.filter fun x => B x x = 0 ∧ B e x = 0).card =
      Fintype.card K * (univ.filter fun u => B.restrict (plane B e f) u u = 0).card := by
  let h := Equiv.ofBijective _ (point_bijective hs he hf)
  rw [card_filter,← Equiv.sum_comp h,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,h,Equiv.ofBijective_apply,first_pair he hf]
  rw [sum_comm,sum_eq_single (0:K)]
  · simp only [equation hs he hf,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      zero_add,sum_const,card_univ,smul_eq_mul,card_filter,and_true]
  · intro y _ hy
    simp [hy]
  simp

end

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] {B : LinearMap.BilinForm K E}

theorem ortho_mem (e x : E) :
    x ∈ B.orthogonal (K ∙ e) ↔ B e x = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact h _ (Submodule.mem_span_singleton_self _)
  · intro h y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [h]

theorem ortho_count [Fintype E] [DecidableEq K] (B : LinearMap.BilinForm K E) (e : E) :
    (univ.filter fun x => B x x = 0 ∧ B e x = 0).card =
      (univ.filter fun u => B.restrict (B.orthogonal (K ∙ e)) u u = 0).card := by
  let P := B.orthogonal (K ∙ e)
  let s : Finset E := univ.filter fun x => B e x = 0
  have hs (x) : x ∈ s ↔ x ∈ P := by simp only [s,P,mem_filter,mem_univ,true_and,ortho_mem]
  have ht := sum_subtype (F := (inferInstance : Fintype P)) s hs (fun x => if B x x = 0 then 1 else (0:ℕ))
  rw [card_filter,card_filter]
  simp only [s,sum_filter] at ht
  simpa only [ite_and,and_comm] using! ht

end Quad
end CondensedAnalytic.OperatorIdeals.C3
