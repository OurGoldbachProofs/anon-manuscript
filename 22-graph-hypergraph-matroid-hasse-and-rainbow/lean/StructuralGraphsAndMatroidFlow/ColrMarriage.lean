module

public import StructuralGraphsAndMatroidFlow.ColrGalvin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

variable {E A B C : Type*}

/-- Full-vertex kernel theorem without a palette inhabitation requirement. -/
theorem bondy_boppana_siegel [Fintype E] (arc : E → E → Prop)
    (hk : ∀ t : Finset E, ∃ k, IsKernelOn arc t k)
    (L : E → Finset C)
    (hl : ∀ e, (univ.filter (arc e)).card < (L e).card) :
    ∃ c : E → C, (∀ e, c e ∈ L e) ∧
      ∀ e f, arc e f → c e ≠ c f := by
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | inr h =>
    obtain ⟨e⟩ := h
    obtain ⟨a, _⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hl e))
    have : Nonempty C := ⟨a⟩
    obtain ⟨c, hc, hp⟩ := kernel_list_coloring arc univ (fun t _ => hk t) L (fun x _ => hl x)
    exact ⟨c, fun x => hc x (mem_univ _), fun x y => hp x (mem_univ _) y (mem_univ _)⟩

/-- For complete preferences on two equally large finite sets, a kernel saturates both sides. -/
lemma stable_saturated [Fintype A] [Fintype B] (h : Fintype.card A = Fintype.card B)
    {p q : A × B → ℕ} {k : Finset (A × B)}
    (hp : StrictRanks Prod.fst p univ) (hq : StrictRanks Prod.snd q univ)
    (hk : IsKernelOn (prefers Prod.fst Prod.snd p q) univ k) :
    k.image Prod.fst = univ ∧ k.image Prod.snd = univ := by
  obtain ⟨hl, hr⟩ := stable_isMatching hp hq hk
  have hs : (k.image Prod.fst).card = (k.image Prod.snd).card :=
    (card_image_iff.mpr hl).trans (card_image_iff.mpr hr).symm
  have ht : Fintype.card A ≤ (k.image Prod.fst).card := by
    by_contra! hlt
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
      (show (k.image Prod.fst).card < univ.card by rwa [card_univ])
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
      (show (k.image Prod.snd).card < univ.card by rwa [card_univ, ← h, ← hs])
    have he : (a, b) ∉ k := fun he => ha (mem_image.mpr ⟨(a, b), he, rfl⟩)
    obtain ⟨e, he', h' | h'⟩ := hk.2.2 (a, b) (mem_univ _) he
    · exact ha (mem_image.mpr ⟨e, he', h'.1.symm⟩)
    exact hb (mem_image.mpr ⟨e, he', h'.1.symm⟩)
  exact ⟨eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ]),
    eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ, ← h, ← hs])⟩

/-- A stable bijection for complete strict rankings. Larger ranks are preferred.
For every pair at least one participant weakly prefers the assigned partner. -/
theorem gale_shapley [Fintype A] [Fintype B] (h : Fintype.card A = Fintype.card B)
    (p : A → B → ℕ) (q : B → A → ℕ)
    (hp : ∀ a, Function.Injective (p a)) (hq : ∀ b, Function.Injective (q b)) :
    ∃ f : A ≃ B, ∀ a b, p a b ≤ p a (f a) ∨ q b a ≤ q b (f.symm b) := by
  let P := fun e : A × B => p e.1 e.2
  let Q := fun e : A × B => q e.2 e.1
  have hl : StrictRanks Prod.fst P univ := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ ha he
    change a = a' at ha
    subst a'
    exact Prod.ext rfl (hp a he)
  have hr : StrictRanks Prod.snd Q univ := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hb he
    change b = b' at hb
    subst b'
    exact Prod.ext (hq b he) rfl
  obtain ⟨k, hk⟩ := stable_marriage Prod.fst Prod.snd P Q univ hl hr
  obtain ⟨hi, hj⟩ := stable_isMatching hl hr hk
  obtain ⟨he, _⟩ := stable_saturated h hl hr hk
  have hall : ∀ a : A, ∃ b : B, (a, b) ∈ k := by
    intro a
    obtain ⟨⟨a', b⟩, hab, ha⟩ := mem_image.mp (show a ∈ k.image Prod.fst by
      rw [he]; exact mem_univ _)
    change a' = a at ha
    exact ⟨b, ha ▸ hab⟩
  choose g hg using hall
  have hinj : Function.Injective g := fun a a' ha =>
    congrArg Prod.fst (hj (hg a) (hg a') ha)
  let f := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, h⟩)
  have hfun : ∀ a b, (a, b) ∈ k → f a = b :=
    fun a _ hab => congrArg Prod.snd (hi (hg a) hab rfl)
  refine ⟨f, ?_⟩
  intro a b
  by_cases hab : (a, b) ∈ k
  · exact Or.inl (le_of_eq (congrArg (p a) (hfun a b hab).symm))
  obtain ⟨⟨x, y⟩, hxy, ⟨h', hh⟩ | ⟨h', hh⟩⟩ := hk.2.2 (a, b) (mem_univ _) hab
  · change a = x at h'
    subst x
    rw [hfun a y hxy]
    exact Or.inl (le_of_lt hh)
  change b = y at h'
  subst y
  rw [show f.symm b = x by rw [← hfun x b hxy, f.symm_apply_apply]]
  exact Or.inr (le_of_lt hh)

variable [Fintype E]

/-- Maximum degree of a bipartite multigraph, computed from both ends of each edge. -/
noncomputable def bipartiteDegree (l : E → A) (r : E → B) : ℕ :=
  univ.sup fun e => max (univ.filter (fun f => l f = l e)).card
    (univ.filter (fun f => r f = r e)).card

lemma fiber_of_pointwise (l : E → A) (d : ℕ)
    (h : ∀ e, (univ.filter (fun f => l f = l e)).card ≤ d) : FiberBound l univ d := by
  intro x
  rcases (univ.filter (fun f => l f = x)).eq_empty_or_nonempty with he | ⟨e, he⟩
  · simp [he]
  rw [← (mem_filter.mp he).2]
  exact h e

theorem galvin_exact (l : E → A) (r : E → B) :
    IsLeast {d : ℕ | ∀ L : E → Finset ℕ, (∀ e, d ≤ (L e).card) →
      ∃ c : E → ℕ, (∀ e, c e ∈ L e) ∧ ProperFibers l c ∧ ProperFibers r c}
      (bipartiteDegree l r) := by
  constructor
  · apply (galvin_iff l r _).mpr
    constructor
    · apply fiber_of_pointwise
      intro e
      unfold bipartiteDegree
      exact le_sup_of_le (mem_univ e) (le_max_left ..)
    apply fiber_of_pointwise
    intro e
    unfold bipartiteDegree
    exact le_sup_of_le (mem_univ e) (le_max_right ..)
  intro d hd
  obtain ⟨hl, hr⟩ := (galvin_iff l r d).mp hd
  exact Finset.sup_le fun e _ => max_le (hl _) (hr _)

end StructuralGraphsAndMatroidFlow
