import NonSplitAllGenusTwist.Greedy
import NonSplitAllGenusTwist.Density

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Padding
open Greedy
variable {I X U V : Type} [Fintype I] [Zero X] [Zero V]

/-- The controls have rank one. V records the ramified projection at the new
split prime. Old relaxed classes supply every dual test on that projection. -/
theorem preserve (H : X → Prop) (L : I → Bool → X → Prop)
    (B : I → X → X → F)
    (recip : ∀ x y, H x → H y → ∑ i, B i x y = 0)
    (same : ∀ i b x y, L i b x → L i b y → B i x y = 0)
    (cross : ∀ i x y, L i false x → L i true y → B i x y = 0 →
      L i true x ∨ L i false y)
    (ram : X → V) (pair : U → V → F) (nondeg : ∀ v, (∀ u, pair u v = 0) → v = 0)
    (tests : Set U) (onto : ∀ u, u ∈ tests)
    (orth : ∀ x, H x → (∀ i, intersection L i x) → ∀ u ∈ tests, pair u (ram x) = 0)
    (old : ∀ x, H x → (∀ i, intersection L i x) → ram x = 0 → x = 0) :
    ∃ z, ∀ x, H x → passes L z x → x = 0 := by
  apply (zero_iff H L B recip same cross).mpr
  intro x hx h
  exact old x hx h (nondeg _ (fun u => orth x hx h u (onto u)))

theorem repeat_step {A : Type} (valid : A → Prop) (bad : A → Finset ℕ)
    (next : ∀ a, valid a → ∃ b p, valid b ∧ p ∉ bad a ∧ bad b = insert p (bad a))
    (a : A) (ha : valid a) (k : ℕ) :
    ∃ b, valid b ∧ bad a ⊆ bad b ∧ (bad b).card = (bad a).card + k := by
  induction k with
  | zero => exact ⟨a,ha,Finset.Subset.refl _,rfl⟩
  | succ k ih =>
    obtain ⟨b,hb,hs,he⟩ := ih
    obtain ⟨c,p,hc,hp,hu⟩ := next b hb
    exact ⟨c,hc,hu.symm ▸ (hs.trans (Finset.subset_insert p _)), by
      rw [hu,Finset.card_insert_of_notMem hp,he,Nat.add_assoc]⟩

/-- Choose a split Frobenius acting as the identity evaluation matrix on
the relaxed basis, then choose old unit tags. No condition on the unknown
self-pairing of a new global generator occurs. -/
theorem full_padding {J : Type} [Fintype J] [DecidableEq J]
    (W : Submodule F (J → J → F)) (ind : Evaluation.Independent W)
    (stable : Evaluation.Stable W)
    (H : (J → J → F) → X → Prop) (L : I → Bool → X → Prop)
    (B : I → X → X → F) (ram : X → J → F)
    (recip : ∀ w ∈ W, ∀ x y, H w x → H w y → ∑ i, B i x y = 0)
    (same : ∀ i b x y, L i b x → L i b y → B i x y = 0)
    (cross : ∀ i x y, L i false x → L i true y → B i x y = 0 →
      L i true x ∨ L i false y)
    (orth : ∀ w ∈ W, ∀ x, H w x → (∀ i, intersection L i x) →
      ∀ j, dotProduct (w j) (ram x) = 0)
    (old : ∀ w ∈ W, ∀ x, H w x → (∀ i, intersection L i x) → ram x = 0 → x = 0) :
    ∃ w ∈ W, ∃ z, ∀ x, H w x → passes L z x → x = 0 := by
  let w : J → J → F := fun j => Pi.single j 1
  have hw : w ∈ W := by rw [Evaluation.density W ind stable]; trivial
  refine ⟨w,hw,(zero_iff (H w) L B (recip w hw) same cross).mpr ?_⟩
  intro x hx h
  apply old w hw x hx h
  ext j
  simpa [w,single_dotProduct] using orth w hw x hx h j
end NonSplitAllGenusTwist.Padding
