import ZariskiCancellationCharZeroDimThree.ZczHDegrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k] [CharP k 2]

theorem y_fixed (f : A k →ₐ[k] Polynomial (A k)) (h0 : ∀ a, (f a).eval 0 = a)
    (hy : f (y k) = Polynomial.C (y k)) : ∀ a, f a = Polynomial.C a := by
  have := domain k
  have hn : ∀ a : A k, a ≠ 0 → f a ≠ 0 := by
    intro a ha he
    exact ha (by rw [← h0 a, he, Polynomial.eval_zero])
  have hr := congrArg f (rel k)
  rw [map_mul, map_add, map_add, map_pow, map_pow, map_pow, hy] at hr
  obtain ⟨hx, hz, ht⟩ := degree_collapse (tangentY k) _ _ _ _ hr (tangentY_y k)
    (hn _ (x_ne k)) (hn _ (t_ne k))
  have hc : ∀ a : A k, (f a).natDegree = 0 → f a = Polynomial.C a := by
    intro a h
    exact (Polynomial.eq_C_of_natDegree_eq_zero h).trans (congrArg Polynomial.C
      ((Polynomial.coeff_zero_eq_eval_zero (f a)).trans (h0 a)))
  have he : f = Polynomial.CAlgHom :=
    extA k (S := Polynomial (A k)) (f := f) (g := Polynomial.CAlgHom) (hc _ hx) hy (hc _ hz) (hc _ ht)
  exact fun a => DFunLike.congr_fun he a

theorem x_nonscalar (k : Type) [Field k] [CharP k 2] :
    ∀ c : k, algebraMap k (A k) c ≠ x k := by
  intro c hc
  let g := mkA k (S := k) 0 0 0 0 (by simp)
  have he := congrArg g hc
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply, show g (x k) = 0 by
    exact mkA_x k _ _ _ _ _] at he
  exact x_ne k (by rw [← hc, he, map_zero])

end ZariskiCancellationCharZeroDimThree.Asanuma
