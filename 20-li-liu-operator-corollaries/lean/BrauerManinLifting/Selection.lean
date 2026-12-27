import BrauerManinLifting.Sieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Selection
open Window Module
variable {F U E : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup E] [Module F E]

/-- Sift the actual local span. Extra rows need only be bounded above
by the host space. The bad tests each involve just one vector. -/
theorem exact_span [Fintype U] [FiniteDimensional F U] [FiniteDimensional F E]
    (N n X : ℕ) (C : ℕ → Prop)
    (A : ℕ → U →ₗ[F] U) (embed : U →ₗ[F] E) (inj : Function.Injective embed)
    (V : ℕ → Submodule F E)
    (lo : ∀ q, C q → ∀ u, embed (A q u) ∈ V q)
    (hi : ∀ q, C q → V q ≤ LinearMap.range embed)
    (δ : ℝ) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : (1000 * ((n:ℝ)*Fintype.card U))^2 * height N X ^ 4 ≤ (X:ℝ))
    (start : Endpoints N n X δ C)
    (test : ∀ u : U, u ≠ 0 →
      interval N (fun q => C q ∧ A q u = 0) X = ∅ ∨
      ∃ d, 0 < d ∧ Fintype.card U*d ≤ δ ∧
        Endpoints N n X d (fun q => C q ∧ A q u = 0)) :
    δ * X / (2 * Fintype.card U * Real.log (2*X:ℝ)) ≤
      ((interval N (fun q => C q ∧ V q = LinearMap.range embed ∧
        finrank F (E ⧸ V q) + finrank F U = finrank F E) X).card:ℝ) := by
  apply (injective_count N n X C A δ hx hd large start test).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨a,b,p,e,c,h⟩ := (member _ _ _ _).mp hq
  have eq : V q = LinearMap.range embed := by
    apply le_antisymm (hi q c)
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := LinearMap.surjective_of_injective h v
    exact lo q c u
  refine (member _ _ _ _).mpr ⟨a,b,p,e,c,eq,?_⟩
  rw [eq,← LinearMap.finrank_range_of_inj inj,Submodule.finrank_quotient_add_finrank]

/-- With all but one row fixed, a nonzero relation either cannot
vanish or specifies that final row uniquely. -/
theorem last_row (L : U →ₗ[F] E) (c : U →ₗ[F] F)
    (separated : ∀ u, c u = 0 → L u = 0 → u = 0)
    (u : U) (hu : u ≠ 0) :
    (∀ x : E, L u + c u • x ≠ 0) ∨ ∃! x : E, L u + c u • x = 0 := by
  by_cases h : c u = 0
  · exact .inl (fun _ z => hu (separated u h (by simpa [h] using z)))
  refine .inr ⟨(c u)⁻¹ • (-L u),by simp only [smul_inv_smul₀ h,add_neg_cancel],?_⟩
  intro x hx
  have e : c u • x = - L u := eq_neg_of_add_eq_zero_right hx
  rw [← e,inv_smul_smul₀ h]

end Selection

end BrauerManinLifting
