import ListEdgeColoringPfaffianAndBurnsideSystems.LecGame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

variable {A B : Type} [DecidableEq A] [DecidableEq B] {G : B → B → Prop}
  {s : Finset B} {f : B → ℕ} (e : A ↪ B)

theorem Win.induce (h : Win G s f) {u : Finset A} (hu : ∀ x ∈ u, e x ∈ s) :
    Win (fun x y => G (e x) (e y)) u (f ∘ e) := by
  induction h generalizing u with
  | @play s f pos reply legal _ ih =>
    refine Win.intro (fun v hv => pos _ (hu v hv)) ?_
    intro m hmu hm
    have hms : m.map e ⊆ s := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact hu _ (hmu hx)
    have hn : (m.map e).Nonempty := hm.map
    let t := m.filter fun x => e x ∈ reply (m.map e)
    have hr := legal (m.map e) hms hn
    refine ⟨t, Finset.filter_subset _ _, ?_, ?_⟩
    · exact fun x hx y hy => hr.2 _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
    have heq : debit (f ∘ e) m = debit f (m.map e) ∘ e := by
      funext x
      simp [debit]
    rw [heq]
    apply ih (m.map e) hms hn
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hu _ h1,fun h3 => h2 (Finset.mem_filter.mpr ⟨?_,h3⟩)⟩
    simpa using hr.1 h3

theorem Paintable.induce [Fintype A] [Fintype B] (h : Paintable G f) :
    Paintable (fun x y => G (e x) (e y)) (f ∘ e) :=
  Win.induce e h (fun _ _ => Finset.mem_univ _)

end Lec
