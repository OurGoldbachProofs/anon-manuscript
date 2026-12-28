module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {I R : Type} [Fintype I] [CommRing R] [CharP R 2]

def quad (M : Matrix I I R) (x : I → R) := dotProduct x (M.mulVec x)

omit [CharP R 2] in
theorem quad_sum (M : Matrix I I R) (x : I → R) :
    quad M x = ∑ i, ∑ j, x i * (M i j * x j) := by
  simp only [quad,dotProduct,Matrix.mulVec,Finset.mul_sum]

theorem symmetric_null (M : Matrix I I R) (s : ∀ i j, M i j = M j i)
    (d : ∀ i, M i i = 0) (x : I → R) : quad M x = 0 := by
  have h : ∑ p ∈ (Finset.univ : Finset I) ×ˢ Finset.univ,
      x p.1 * (M p.1 p.2 * x p.2) = 0 := by
    apply Finset.sum_involution (fun p _ => Prod.swap p)
    · rintro ⟨i,j⟩ _
      change x i * (M i j * x j) + x j * (M j i * x i) = 0
      rw [s j i,show x j * (M i j * x i) = x i * (M i j * x j) by ring,
        CharTwo.add_self_eq_zero]
    · rintro ⟨i,j⟩ _ hn he
      have h : j = i := congrArg Prod.fst he
      subst j
      exact hn (by simp [d])
    · intros; simp
    · intros; rfl
  rw [Finset.sum_product] at h
  exact (quad_sum M x).trans h

theorem diagonal_cancellation (M : Matrix I I R) (s : ∀ i j, M i j = M j i) (x : I → R) :
    quad M x = ∑ i, M i i * (x i)^2 := by
  classical
  let D := Matrix.diagonal (fun i => M i i)
  have h := symmetric_null (M-D) (by
    intro i j
    by_cases e : i = j
    · subst j; rfl
    · simp [D,e,Ne.symm e,s i j]) (by simp [D]) x
  rw [quad,Matrix.sub_mulVec,dotProduct_sub,sub_eq_zero] at h
  unfold quad
  rw [h]
  simp only [D,Matrix.mulVec_diagonal,dotProduct]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Qdp
