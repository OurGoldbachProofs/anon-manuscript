import CaccettaHaggkvistFlagAlgebraSystems.ChcIndPivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace CSS

variable {V : Type} (A : V → V → Prop)

/-- Arcs violating a proposed topological ranking. Ties count as violations. -/
def bad (f : V → ℕ) (x y : V) : Prop := A x y ∧ f y ≤ f x

noncomputable def loss (s : Finset V) (f : V → ℕ) : ℕ := mass (bad A f) s s

theorem concat [DecidableEq V] {X Y : Finset V} (hd : Disjoint X Y) (p q : V → ℕ) :
    ∃ f, loss A (X ∪ Y) f ≤ loss A X p + loss A Y q + mass A X Y := by
  let f := fun z => if z ∈ X then (Y.sup q + 1) + p z else q z
  have eX : ∀ x ∈ X, f x = Y.sup q + 1 + p x := fun x hx => by simp [f, hx]
  have eY : ∀ y ∈ Y, f y = q y := fun y hy => by
    simp [f, Finset.disjoint_right.mp hd hy]
  have xx : mass (bad A f) X X = mass (bad A p) X X := by
    apply mass_eq
    intro x hx y hy
    simp [bad, eX x hx, eX y hy]
  have yy : mass (bad A f) Y Y = mass (bad A q) Y Y := by
    apply mass_eq
    intro x hx y hy
    simp [bad, eY x hx, eY y hy]
  have xy : mass (bad A f) X Y ≤ mass A X Y := mass_mono _ fun _ _ _ _ h => h.1
  have yx : mass (bad A f) Y X = 0 := by
    apply mass_zero
    intro y hy x hx h
    have he := h.2
    rw [eX x hx, eY y hy] at he
    have : q y ≤ Y.sup q := Finset.le_sup hy
    omega
  refine ⟨f, ?_⟩
  unfold loss
  rw [mass_square _ hd, xx, yy, yx, Nat.add_zero]
  exact Nat.add_le_add_left xy _

variable {A}

theorem css_order (ho : Oriented A) (ht : ¬ Triangle A) (s : Finset V) :
    ∃ f, 2 * loss A s f ≤ gaps A s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v,hv,hc⟩ := pivot ho ht hs
      let X := localOut A s v
      have hsub : X ⊆ s := localOut_subset A s v
      have hn : v ∉ X := fun h => ho.loopless v (mem_localOut.mp h).2
      by_cases hx : X.Nonempty
      · have hxs : X ⊂ s := (Finset.ssubset_iff_of_subset hsub).mpr ⟨v,hv,hn⟩
        have hys : s \ X ⊂ s := by
          obtain ⟨x,hx⟩ := hx
          exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
            ⟨x,hsub hx,fun h => (Finset.mem_sdiff.mp h).2 hx⟩
        obtain ⟨p,hp⟩ := ih X hxs
        obtain ⟨q,hq⟩ := ih _ hys
        have hd : Disjoint X (s \ X) := Finset.disjoint_sdiff
        obtain ⟨f,hf⟩ := concat A hd p q
        have hg := gaps_union A hd
        rw [Finset.union_sdiff_of_subset hsub] at hf hg
        change mass A X (s \ X) ≤ mass (gap A) (s \ X) X at hc
        exact ⟨f, by omega⟩
      · have hv0 : ∀ y ∈ s, ¬ A v y :=
          fun y hy e => hx ⟨y,mem_localOut.mpr ⟨hy,e⟩⟩
        obtain ⟨q,hq⟩ := ih _ (Finset.erase_ssubset hv)
        have hd : Disjoint ({v} : Finset V) (s.erase v) := by simp
        obtain ⟨f,hf⟩ := concat A hd (fun _ => 0) q
        have hvv : loss A {v} (fun _ => 0) = 0 := by
          refine mass_zero _ fun x hx y hy h => ?_
          simp only [Finset.mem_singleton] at hx hy
          subst x y
          exact ho.loopless _ h.1
        have hvy : mass A {v} (s.erase v) = 0 := by
          refine mass_zero _ fun x hx y hy => ?_
          rw [Finset.mem_singleton.mp hx]
          exact hv0 y (Finset.mem_erase.mp hy).2
        rw [Finset.singleton_union, Finset.insert_erase hv, hvv, hvy] at hf
        have hg := gaps_mono A (Finset.erase_subset v s)
        exact ⟨f, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0, by simp [loss, mass]⟩

end CSS

end Chc
