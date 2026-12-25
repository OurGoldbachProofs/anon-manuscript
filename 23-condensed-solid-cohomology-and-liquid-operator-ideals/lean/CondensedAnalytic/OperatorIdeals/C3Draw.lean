import CondensedAnalytic.OperatorIdeals.C3Average
import CondensedAnalytic.OperatorIdeals.C3Spectral
import CondensedAnalytic.OperatorIdeals.C3Subspaces

/-! A single linear family gives all the required pointwise collision bounds. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Finset Module
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  [Fintype E] [DecidableEq E] {B : LinearMap.BilinForm (ZMod p) E}

theorem draw (hp : 11 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 7)
    (R : Finset E) (hR : ∀ x ∈ R, x ≠ 0 ∧ B x x = 0)
    (hinj : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x) :
    ∃ (A : Parameter p → E →ₗ[ZMod p] E) (S : ℕ → Parameter p → Finset (Parameter p)),
      (∀ g u v, B (A g u) v = -B (A g v) u) ∧
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ h, (S j h).card ≤ 64*p^(13-3*j)) ∧
      ∀ g h, g ≠ h → ∀ j, j ≤ 3 → (j = 3 ∨ g ∉ S (j+1) h) →
        (R.filter fun x => ∃ c : ZMod p, A g x - A h x = c • x).card ≤ 21*p^j := by
  classical
  have hp' : 3 ≤ p := by omega
  obtain ⟨A,ha,h₃⟩ := regular hp hb hd fun j hj =>
    bad_bound hp' hb hd j hj (all_bound hp' hd _ (by omega))
      (iso_bound hp' hs hb hd _ (by omega) (by omega))
  let S (j : ℕ) (h : Parameter p) := (exc A (j-1)).image (fun x => x+h)
  refine ⟨fun x => (A x).val,S,fun g => (A g).property,?_,?_⟩
  · intro j h₁ h₂ _
    have hc := ha (j-1) (by omega)
    rw [Nat.sub_add_cancel h₁] at hc
    exact card_image_le.trans hc
  intro g h hne j hj he
  have hg := sub_ne_zero.mpr hne
  have hn : ¬ Bad B j (A (g-h)).val := by
    rcases he with rfl|he
    · exact h₃ _ hg
    intro hf
    apply he
    simp only [S,Nat.add_sub_cancel]
    exact mem_image.mpr ⟨g-h,mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_univ _⟩,hf⟩,sub_add_cancel ..⟩
  have hl := spectral p E hp' B hs hb hd R hR hinj _ (A (g-h)).property j hj hn
  rw [map_sub] at hl
  exact hl

end CondensedAnalytic.OperatorIdeals.Geometry
