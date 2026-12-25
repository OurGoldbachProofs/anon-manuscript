import CondensedAnalytic.OperatorIdeals.C4CollAverage
import CondensedAnalytic.OperatorIdeals.C3Spectral
import CondensedAnalytic.OperatorIdeals.C4CollSpaces

/-! A single linear family gives all the required pointwise collision bounds. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Finset Module CondensedAnalytic.OperatorIdeals.Geometry
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  [Fintype E] [DecidableEq E] {B : LinearMap.BilinForm (ZMod p) E}

def SpectrumBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] [Module (ZMod p) E] [Fintype E] [DecidableEq E],
  3 ≤ p → ∀ B : LinearMap.BilinForm (ZMod p) E, B.IsSymm → B.Nondegenerate →
  finrank (ZMod p) E = 9 → ∀ R : Finset E, (∀ x ∈ R, x ≠ 0 ∧ B x x = 0) →
  (∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x) →
  ∀ (A : E →ₗ[ZMod p] E), Skew B A → ∀ j : ℕ, j ≤ 4 → ¬ Bad B j A →
    (R.filter (fun x => ∃ c : ZMod p, A x = c • x)).card ≤ 27*p^j

theorem spectral : SpectrumBound := by
  intro p _ E _ _ _ _ hp B hs _ hn R hx hr A ha j _ h
  let C := A.charpoly.roots.toFinset
  have hc : C.card ≤ 9 := by
    apply (Multiset.toFinset_card_le _).trans
    exact (Polynomial.card_roots' _).trans_eq (A.charpoly_natDegree.trans hn)
  let F (c : ZMod p) := R.filter fun x => A x = c • x
  have hh : (R.filter fun x => ∃ c : ZMod p, A x = c • x) ⊆ C.biUnion F := by
    intro x hmem
    obtain ⟨he,c,hc'⟩ := mem_filter.mp hmem
    refine mem_biUnion.mpr ⟨c,?_,mem_filter.mpr ⟨he,hc'⟩⟩
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr ?_)
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly A c).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hc',(hx _ he).1⟩))
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (s := C) (fun c _ => per_value hp hs ha h hx hr c)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

theorem draw (hp : 11 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (R : Finset E) (hR : ∀ x ∈ R, x ≠ 0 ∧ B x x = 0)
    (hinj : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x) :
    ∃ (A : Parameter p → E →ₗ[ZMod p] E) (S : ℕ → Parameter p → Finset (Parameter p)),
      (∀ g u v, B (A g u) v = -B (A g v) u) ∧
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ h, (S j h).card ≤ 64*p^(18-3*j)) ∧
      ∀ g h, g ≠ h → ∀ j, j ≤ 4 → (j = 4 ∨ g ∉ S (j+1) h) →
        (R.filter fun x => ∃ c : ZMod p, A g x - A h x = c • x).card ≤ 27*p^j := by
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

end CondensedAnalytic.OperatorIdeals.Further
