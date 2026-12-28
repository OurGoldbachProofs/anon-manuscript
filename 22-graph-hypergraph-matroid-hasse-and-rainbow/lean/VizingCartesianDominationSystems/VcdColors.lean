import VizingCartesianDominationSystems.VcdSignals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {W : Type*} [Fintype W] (H : SimpleGraph W)

theorem color_pair (n : W → ℕ) (a b : W → Prop)
    (ha : ∀ x, a x → 0 < n x ∧ Sees H b x)
    (hb : ∀ x, b x → 0 < n x ∧ Sees H a x)
    (hc : ∀ x, a x → b x → 2 ≤ n x)
    (hz : ∀ x, n x = 0 → Sees H a x ∧ Sees H b x)
    (hf : ∀ x, 0 < n x → n x ≤ 1 → ∃ y, Near H x y ∧ y ≠ x ∧ 0 < n y)
    (hl : ∀ x, 2 ≤ n x → a x) :
    2 * gamma H ≤ ∑ x, n x := by
  classical
  let S := select Finset.univ fun x => 0 < n x ∧ ¬ Sees H a x
  obtain ⟨I,hi,he,hd⟩ := maximalFree H S
  let A := fun x => a x ∨ x ∈ I
  let B := fun x => b x ∨ (0 < n x ∧ ¬ A x)
  refine cost_two H (p := A) (q := B) n ?_ ?_ ?_
  · intro x
    by_cases hs : Sees H a x
    · obtain ⟨y,hy,ha'⟩ := hs
      exact ⟨y,hy,Or.inl ha'⟩
    have hp : 0 < n x := Nat.pos_of_ne_zero fun hn => hs (hz x hn).1
    obtain ⟨y,hy,hn⟩ := hd x (selected.mpr ⟨Finset.mem_univ _,hp,hs⟩)
    exact ⟨y,hn,Or.inr hy⟩
  · intro x
    by_cases hs : Sees H b x
    · obtain ⟨y,hy,hb'⟩ := hs
      exact ⟨y,hy,Or.inl hb'⟩
    have hp : 0 < n x := Nat.pos_of_ne_zero fun hn => hs (hz x hn).2
    have na : ¬ a x := fun h => hs (ha x h).2
    by_cases hx : x ∈ I
    · obtain ⟨y,hxy,hne,hny⟩ := hf x hp (by by_contra! h; exact na (hl x h))
      refine ⟨y,hxy,Or.inr ⟨hny,?_⟩⟩
      rintro (hy|hy)
      · exact (selected.mp (hi hx)).2.2 ⟨y,hxy,hy⟩
      · exact hne (he _ hy _ hx (turn H hxy))
    · exact signal_self H (p := B) (Or.inr ⟨hp,not_or.mpr ⟨na,hx⟩⟩)
  · intro x
    by_cases h : A x
    · rw [bit_yes h]
      have hp : 0 < n x := h.elim (fun hy => (ha x hy).1) fun hy => (selected.mp (hi hy)).2.1
      by_cases hb' : B x
      · rw [bit_yes hb']
        have bx : b x := hb'.resolve_right fun z => z.2 h
        exact hc x (h.resolve_right fun hy => (selected.mp (hi hy)).2.2 (hb x bx).2) bx
      · rw [bit_no hb']; omega
    · rw [bit_no h]
      by_cases hb' : B x
      · rw [bit_yes hb']
        exact hb'.elim (fun hy => (hb x hy).1) And.left
      · rw [bit_no hb']; omega

end VizingCartesianDominationSystems
