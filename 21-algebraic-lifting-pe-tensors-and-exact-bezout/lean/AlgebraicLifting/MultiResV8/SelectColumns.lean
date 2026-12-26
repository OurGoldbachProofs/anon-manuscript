import AlgebraicLifting.MultiResV8.Matrix

/-! A column basis can be chosen with at most the nullity bound many columns from a designated equation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant Matrix Module


variable {U V B K : Type} [Fintype U] [Fintype V] [Fintype B] [Field K]

omit [Fintype U] [Fintype V] in
theorem dual_span {s t : Set V} (v : V → Dual K (U → K))
    (h : v '' s ⊆ Submodule.span K (v '' t)) (x : U → K)
    (hx : ∀ c ∈ t, v c x = 0) (c : V) (hc : c ∈ s) : v c x = 0 := by
  let f : Dual K (U → K) →ₗ[K] K := LinearMap.applyₗ (R := K) x
  have he : Submodule.span K (v '' t) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact hx _ ha
  exact he (h ⟨c,hc,rfl⟩)

omit [Fintype V] in
theorem test_size (v : B → Dual K (U → K))
    (h : ∀ x, (∀ b, v b x = 0) → x = 0) : Fintype.card U ≤ Fintype.card B := by
  have hi : Function.Injective (LinearMap.pi v) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact h x (fun b => congrFun hx b)
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

open scoped Classical

theorem choose_columns [DecidableEq U] (A : Matrix U V K)
    (P : V → Prop) [DecidablePred P] (z : B → Dual K (U → K))
    (h : ∀ x, x ᵥ* A = 0 → x = 0)
    (hz : ∀ x, (∀ c : V, ¬ P c → (x ᵥ* A) c = 0) → (∀ b, z b x = 0) → x = 0) :
    ∃ e : U ↪ V, (A.submatrix id e).det ≠ 0 ∧
      ∑ u, (if P (e u) then 1 else 0) ≤ Fintype.card B := by
  let v (c : V) : Dual K (U → K) := (LinearMap.proj c).comp A.vecMulLinear
  obtain ⟨s,hs,_,hsp,his⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K v)
    (Set.empty_subset {c | ¬ P c})
  obtain ⟨t,_,hst,htp,hit⟩ := exists_linearIndepOn_extension his (Set.subset_univ s)
  have ht (x) (hx : ∀ c ∈ t, v c x = 0) : x = 0 := by
    apply h x
    exact funext fun c => dual_span v htp x hx c (Set.mem_univ _)
  have hU : Fintype.card U = Fintype.card t := by
    apply le_antisymm
    · exact test_size (fun i : t => v i) (fun x hx => ht x (fun c hc => hx ⟨c,hc⟩))
    simpa only [Dual,finrank_linearMap,finrank_pi,finrank_self,mul_one] using
      hit.linearIndependent_restrict.fintype_card_le_finrank
  have hc : Fintype.card U ≤ Fintype.card s + Fintype.card B := by
    rw [← Fintype.card_sum]
    refine test_size (Sum.elim (fun i : s => v i) z) ?_
    intro x hx
    exact hz x (dual_span v hsp x (fun c h => hx (.inl ⟨c,h⟩))) (fun b => hx (.inr b))
  let w := Fintype.equivOfCardEq hU
  let e : U ↪ V := w.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : t ↪ V)
  refine ⟨e,?_,?_⟩
  · intro hd
    obtain ⟨x,hx,he⟩ := exists_vecMul_eq_zero_iff.mpr hd
    apply hx
    apply ht
    intro c hct
    obtain ⟨u,hu⟩ := w.surjective ⟨c,hct⟩
    have hcu : e u = c := congrArg Subtype.val hu
    rw [← hcu]
    exact congrFun he u
  have hh : Fintype.card s ≤ Fintype.card {u // ¬ P (e u)} := by
    let f (c : s) : {u // ¬ P (e u)} :=
      ⟨w.symm ⟨c.val,hst c.property⟩,by
        change ¬ P (w (w.symm ⟨c.val,hst c.property⟩)).val
        rw [w.apply_symm_apply]
        exact hs c.property⟩
    refine Fintype.card_le_of_injective f fun c d he => ?_
    exact Subtype.ext (congrArg (Subtype.val : t → V) (w.symm.injective (congrArg Subtype.val he)))
  rw [Fintype.card_subtype_compl] at hh
  have hk := Fintype.card_subtype_le (fun u => P (e u))
  rw [← card_filter,← Fintype.card_subtype]
  omega

end AlgebraicLifting.MultiResV8
