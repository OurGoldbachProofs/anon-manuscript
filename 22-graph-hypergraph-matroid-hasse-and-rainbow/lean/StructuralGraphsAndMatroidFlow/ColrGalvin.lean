module

public import StructuralGraphsAndMatroidFlow.ColrBipartite

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

variable {E A B C : Type*}

/-- Injectivity of colors at every vertex in one part. -/
def ProperFibers (l : E → A) (c : E → C) : Prop :=
  ∀ e f, l e = l f → c e = c f → e = f

lemma galvin_outdegree {l : E → A} {r : E → B} {s : Finset E} {d : ℕ} {c : E → ℕ}
    (hl : StrictRanks l c s) (hr : StrictRanks r c s) (hc : ∀ f ∈ s, c f < d)
    {e : E} (he : e ∈ s) :
    (s.filter (prefers l r c (fun f => d - c f) e)).card < d := by
  let u := s.filter (fun f => l e = l f ∧ c e < c f)
  let v := s.filter (fun f => r e = r f ∧ d - c e < d - c f)
  have hsub : s.filter (prefers l r c (fun f => d - c f) e) ⊆ u ∪ v := by
    intro f hf
    obtain ⟨hf, h⟩ := mem_filter.mp hf
    exact mem_union.mpr (h.imp (fun h' => mem_filter.mpr ⟨hf, h'⟩) (fun h' =>
      mem_filter.mpr ⟨hf, h'⟩))
  have hu : u.card ≤ (Ioo (c e) d).card := by
    apply card_le_card_of_injOn c
    · intro f hf
      exact mem_Ioo.mpr ⟨(mem_filter.mp hf).2.2, hc f (mem_filter.mp hf).1⟩
    intro f hf g hg
    obtain ⟨hf, hf', _⟩ := mem_filter.mp hf
    obtain ⟨hg, hg', _⟩ := mem_filter.mp hg
    exact hl f hf g hg (hf'.symm.trans hg')
  have hv : v.card ≤ (range (c e)).card := by
    apply card_le_card_of_injOn c
    · intro f hf
      have h := (mem_filter.mp hf).2.2
      exact mem_range.mpr (by omega)
    intro f hf g hg
    obtain ⟨hf, hf', _⟩ := mem_filter.mp hf
    obtain ⟨hg, hg', _⟩ := mem_filter.mp hg
    exact hr f hf g hg (hf'.symm.trans hg')
  refine (card_le_card hsub).trans_lt ((card_union_le u v).trans_lt ?_)
  rw [Nat.card_Ioo] at hu
  rw [card_range] at hv
  have := hc e he
  omega

/-- Galvin's list edge coloring theorem, including the empty graph and arbitrary palettes. -/
theorem galvin [Fintype E] (l : E → A) (r : E → B) (d : ℕ)
    (hl : FiberBound l univ d) (hr : FiberBound r univ d)
    (L : E → Finset C) (hL : ∀ e, d ≤ (L e).card) :
    ∃ c : E → C, (∀ e, c e ∈ L e) ∧ ProperFibers l c ∧ ProperFibers r c := by
  obtain ⟨c, hcl, hcr, hc⟩ := bipartite_edge_coloring l r univ d hl hr
  let q := fun e => d - c e
  let arc := prefers l r c q
  have hqr : StrictRanks r q univ := by
    intro e he f hf h h'
    apply hcr e he f hf h
    have := hc e he
    have := hc f hf
    dsimp only [q] at h'
    omega
  have hs : ∀ t ⊆ (univ : Finset E), ∃ k, IsKernelOn arc t k := by
    intro t ht
    exact stable_marriage l r c q t
      (fun x hx y hy => hcl x (ht hx) y (ht hy)) (fun x hx y hy => hqr x (ht hx) y (ht hy))
  have hsize : ∀ e ∈ (univ : Finset E), (univ.filter (arc e)).card < (L e).card :=
    fun e he => (galvin_outdegree hcl hcr hc he).trans_le (hL e)
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e,
      fun e => isEmptyElim e⟩
  | inr h =>
    obtain ⟨e⟩ := h
    have : Nonempty C :=
      let ⟨a, _⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (hsize e (mem_univ e)))
      ⟨a⟩
    obtain ⟨g, hg, hgp⟩ := kernel_list_coloring arc univ hs L hsize
    have same : ∀ x y, g x = g y → ¬ arc x y := fun x y hxy h' =>
      hgp x (mem_univ _) y (mem_univ _) h' hxy
    refine ⟨g, fun x => hg x (mem_univ _), ?_, ?_⟩
    · intro x y hxy h'
      apply hcl x (mem_univ _) y (mem_univ _) hxy
      exact le_antisymm (le_of_not_gt fun h'' => same y x h'.symm (.inl ⟨hxy.symm, h''⟩))
        (le_of_not_gt fun h'' => same x y h' (.inl ⟨hxy, h''⟩))
    intro x y hxy h'
    apply hqr x (mem_univ _) y (mem_univ _) hxy
    exact le_antisymm (le_of_not_gt fun h'' => same y x h'.symm (.inr ⟨hxy.symm, h''⟩))
      (le_of_not_gt fun h'' => same x y h' (.inr ⟨hxy, h''⟩))

lemma degree_necessary [Fintype E] {l : E → A} {c : E → ℕ} {d : ℕ}
    (h : ProperFibers l c) (hc : ∀ e, c e ∈ range d) : FiberBound l univ d := by
  intro x
  rw [← card_range d]
  apply card_le_card_of_injOn c
  · exact fun e _ => hc e
  intro e he f hf
  exact h e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

/-- Exact equality in threshold form, with constant lists proving necessity. -/
theorem galvin_iff [Fintype E] (l : E → A) (r : E → B) (d : ℕ) :
    (∀ L : E → Finset ℕ, (∀ e, d ≤ (L e).card) →
      ∃ c : E → ℕ, (∀ e, c e ∈ L e) ∧ ProperFibers l c ∧ ProperFibers r c) ↔
    FiberBound l univ d ∧ FiberBound r univ d := by
  constructor
  · intro h
    obtain ⟨_, hc, hl, hr⟩ := h (fun _ => range d) (by simp)
    exact ⟨degree_necessary hl hc, degree_necessary hr hc⟩
  exact fun h => galvin l r d h.1 h.2

lemma fiber_bound_of_pair [Fintype E] [Fintype B] (l : E → A) (r : E → B)
    (h : ∀ e f, l e = l f → r e = r f → e = f) : FiberBound l univ (Fintype.card B) := by
  intro x
  rw [← card_univ]
  apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
  exact fun e he f hf => h e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

/-- A square of lists, with no repeated entry in a row or column. -/
theorem dinitz (n : ℕ) (L : Fin n → Fin n → Finset C)
    (hL : ∀ i j, n ≤ (L i j).card) :
    ∃ c : Fin n → Fin n → C, (∀ i j, c i j ∈ L i j) ∧
      (∀ i, Function.Injective (c i)) ∧ (∀ j, Function.Injective (fun i => c i j)) := by
  have hl : FiberBound (Prod.fst : Fin n × Fin n → Fin n) univ n := by
    simpa using (fiber_bound_of_pair (Prod.fst : Fin n × Fin n → Fin n)
      Prod.snd (fun _ _ => Prod.ext))
  have hr : FiberBound (Prod.snd : Fin n × Fin n → Fin n) univ n := by
    simpa using (fiber_bound_of_pair (Prod.snd : Fin n × Fin n → Fin n)
      Prod.fst (fun _ _ h h' => Prod.ext h' h))
  obtain ⟨g, hg, hgl, hgr⟩ := galvin _ _ n hl hr (fun e => L e.1 e.2) (fun _ => hL _ _)
  exact ⟨fun i j => g (i, j), fun i j => hg (i, j),
    fun i j k h => congrArg Prod.snd (hgl (i, j) (i, k) rfl h),
    fun j i k h => congrArg Prod.fst (hgr (i, j) (k, j) rfl h)⟩

end StructuralGraphsAndMatroidFlow
