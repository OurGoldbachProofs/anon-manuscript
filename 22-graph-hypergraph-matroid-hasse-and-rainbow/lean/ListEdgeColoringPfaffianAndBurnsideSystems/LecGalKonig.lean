import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalKempe

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

variable [DecidableEq E] {e : E} {b k : ℕ}

theorem ProperOn.extend (hp : ProperOn L R s c) (hk : ∀ x ∈ s, c x < k)
    (hb : b < k) (he : e ∉ s) (hl : ∀ x ∈ s, L x = L e → c x ≠ b)
    (hr : ∀ x ∈ s, R x = R e → c x ≠ b) :
    ∃ d : E → ℕ, ProperOn L R (insert e s) d ∧ (∀ x ∈ insert e s, d x < k) := by
  let d := fun x => if x = e then b else c x
  have atOld : ∀ x ∈ s, d x = c x := by
    intro x hx
    exact ite_eq_right (show x ≠ e from fun h => he (h ▸ hx))
  have atNew : d e = b := by simp [d]
  have safe : ∀ x ∈ s, Line L R x e → d x ≠ d e := by
    intro x hx h
    rw [atOld x hx, atNew]
    exact h.2.elim (hl x hx) (hr x hx)
  refine ⟨d, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxe | hxs <;>
      rcases Finset.mem_insert.mp hy with hye | hys
    · exact (hxy.1 (hxe.trans hye.symm)).elim
    · subst x
      exact Ne.symm (safe y hys (line_symm L R hxy))
    · subst y
      exact safe x hxs hxy
    rw [atOld x hxs, atOld y hys]
    exact hp x hxs y hys hxy
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [atNew]
    exact hb
  rw [atOld x hx]
  exact hk x hx

/-- Kőnig's line colouring theorem with named edges and parallel edges. -/
theorem konig (h : degree L R s ≤ k) :
    ∃ c : E → ℕ, ProperOn L R s c ∧ ∀ x ∈ s, c x < k := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun x hx => (Finset.notMem_empty x hx).elim,
      fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert e s he ih =>
    have sub : s ⊆ insert e s := Finset.subset_insert _ _
    obtain ⟨hl, hr⟩ := degree_le_iff.mp h
    obtain ⟨c, hp, hk⟩ := ih (degree_le_iff.mpr ⟨hl.mono sub, hr.mono sub⟩)
    obtain ⟨a, ha, hla⟩ := hl.missing sub (Finset.mem_insert_self e s) he c
    obtain ⟨b, hb, hrb⟩ := hr.missing sub (Finset.mem_insert_self e s) he c
    obtain ⟨d, hd, hd', hdl, hdr⟩ := kempe_swap hp hk ha hb hla hrb
    exact hd.extend hd' hb he hdl hdr

theorem colorable_iff :
    (∃ c : E → ℕ, ProperOn L R s c ∧ ∀ x ∈ s, c x < k) ↔ degree L R s ≤ k :=
  ⟨fun ⟨_, hp, hk⟩ => hp.degree_le hk, konig⟩

end Lec.Galvin
