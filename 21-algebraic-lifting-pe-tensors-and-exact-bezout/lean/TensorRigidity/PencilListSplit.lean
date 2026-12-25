import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K m n : Type*} [Field K] [Fintype m]

theorem twist_surj (P : Matrix n m K) (g : K ≃+* K)
    (h : Function.Surjective P.mulVec) :
    Function.Surjective (P.map g).mulVecLin := by
  intro y
  obtain ⟨x, hx⟩ := h (g.symm ∘ y)
  refine ⟨g ∘ x, ?_⟩
  funext i
  change (P.map g.toRingHom *ᵥ g.toRingHom ∘ x) i = _
  rw [← g.toRingHom.map_mulVec, hx]
  exact g.apply_symm_apply (y i)

/-- Kill the column space of a single error. The entrywise Frobenius
twist is still surjective and loses exactly the error rank. -/
theorem quotient_error [Fintype n] (E : Matrix m n K) (g : K ≃+* K) :
    ∃ k ≤ Fintype.card m, ∃ P : Matrix (Fin k) m K, P * E = 0 ∧
      Function.Surjective (P.map g).mulVecLin ∧
      finrank K (P.map g).mulVecLin.ker = E.rank := by
  classical
  let W := E.mulVecLin.range
  let k := finrank K ((m → K) ⧸ W)
  let e := (Module.finBasis K ((m → K) ⧸ W)).equivFun
  let P : Matrix (Fin k) m K := LinearMap.toMatrix' (e.toLinearMap.comp W.mkQ)
  have he (x : m → K) : P *ᵥ x = e (W.mkQ x) := toMatrix'_mulVec _ x
  have hs : Function.Surjective P.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := W.mkQ_surjective (e.symm y)
    exact ⟨x, by rw [he, hx, e.apply_symm_apply]⟩
  have hk : k + E.rank = Fintype.card m := by
    rw [← Module.finrank_pi K]
    exact W.finrank_quotient_add_finrank
  have hQ := twist_surj P g hs
  refine ⟨k, Nat.le.intro hk, P, ?_, hQ, ?_⟩
  · apply Matrix.mulVec_injective
    funext y
    rw [← mulVec_mulVec, he, zero_mulVec, W.mkQ_apply, ← mulVecLin_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (E.mulVecLin.mem_range_self y), map_zero]
  have hd := (P.map g).mulVecLin.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hQ, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi] at hd
  exact Nat.add_left_cancel (hd.trans hk.symm)

variable {X V W : Type*} [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]

/-- Encode a hit by its dropped parameter and surviving quotient coordinate.
This version uses subtypes and so needs no decidability of the predicates. -/
theorem split_count [Fintype K] (L : X → V) (hL : Function.Injective L)
    (Q : V →ₗ[K] W) (S : W →ₗ[K] V) (hS : Q.comp S = LinearMap.id)
    (G : V → Prop) (hg : ∀ x, G (L x)) {N : ℕ}
    (hN : ∀ u : Q.ker, Nat.card {y : W // G (S y + u.val)} ≤ N) :
    Nat.card X ≤ Fintype.card K ^ finrank K Q.ker * N := by
  classical
  let := Fintype.ofFinite Q.ker
  let Y (u : Q.ker) := {y : W // G (S y + u.val)}
  let d (x : X) : Q.ker :=
    ⟨L x - S (Q (L x)), by
      rw [mem_ker, map_sub, show Q (S (Q (L x))) = Q (L x) from
        LinearMap.congr_fun hS _, sub_self]⟩
  have hr (x : X) : S (Q (L x)) + (d x).val = L x :=
    add_sub_cancel _ _
  let encode (x : X) : Σ u, Y u :=
    ⟨d x, Q (L x), by rw [hr]; exact hg x⟩
  let decode (y : Σ u, Y u) := S y.2.val + y.1.val
  have hi : Function.Injective encode := by
    intro x y h
    apply hL
    exact (hr x).symm.trans ((congrArg decode h).trans (hr y))
  refine (Nat.card_le_card_of_injective encode hi).trans ?_
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Q.ker, N := Finset.sum_le_sum (fun u _ => hN u)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Module.card_eq_pow_finrank (K := K),
        smul_eq_mul]

end TensorRigidity.Pencil
