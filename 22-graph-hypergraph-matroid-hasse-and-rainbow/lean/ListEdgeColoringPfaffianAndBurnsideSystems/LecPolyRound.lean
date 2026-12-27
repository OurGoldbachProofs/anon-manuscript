import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyDiagonal
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyResponse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type} [DecidableEq V] [CommSemiring R] {G : V → V → Prop}
    {s m t : Finset V} {P : MvPolynomial V R} {d e : V →₀ ℕ} {f : V → ℕ}

/-- A strict drop at each marked vertex left behind pays for the token it loses. -/
theorem budget_after (hf : ∀ v ∈ s, d v < f v) (he : e ≤ d)
    (hs : ∀ v ∈ m, v ∉ t → e v < d v) :
    ∀ v ∈ s \ t, e v < debit f m v := by
  intro v hv
  obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
  have hb := hf v hv
  by_cases hm : v ∈ m
  · rw [debit, ite_eq_left hm]
    exact lt_of_lt_of_le (hs v hm hn) (Nat.le_sub_one_of_lt hb)
  rw [debit, ite_eq_right hm]
  exact lt_of_le_of_lt (he v) hb

/-- One move with a homogeneous certificate. The new polynomial lives on
the same variable type, but only surviving vertices constrain the next move. -/
theorem homogeneous_move (hp : P.IsHomogeneous d.degree) (hc : P.coeff d ≠ 0)
    (hg : Avoids G s P) (hf : ∀ v ∈ s, d v < f v)
    (hms : m ⊆ s) (hm : m.Nonempty) :
    ∃ t ⊆ m, t.Nonempty ∧ Independent G t ∧ Avoids G (s \ t) (freeze t P) ∧
      ∃ e : V →₀ ℕ, (freeze t P).coeff e ≠ 0 ∧ ∀ v ∈ s \ t, e v < debit f m v := by
  have h : mass P m d ≠ 0 := by rwa [mass_initial hp]
  obtain ⟨t, ht, e, he, hz, hs, hmass⟩ := descend h
  have hn := response_nonempty hp hm he hs hmass
  have hi := hg.independent (ht.trans hms) (freeze_nonzero hz hmass)
  refine ⟨t, ht, hn, hi, hg.rest t, e, ?_, budget_after hf he hs⟩
  rwa [freeze_coeff P hz]

/-- Projection to the desired homogeneous component is valid even if the
input contains higher monomials, because identifying variables preserves degree. -/
theorem poly_move (hc : P.coeff d ≠ 0)
    (hg : Avoids G s P) (hf : ∀ v ∈ s, d v < f v)
    (hms : m ⊆ s) (hm : m.Nonempty) :
    ∃ t ⊆ m, t.Nonempty ∧ Independent G t ∧
      ∃ (Q : MvPolynomial V R) (e : V →₀ ℕ), Q.coeff e ≠ 0 ∧
        Avoids G (s \ t) Q ∧ ∀ v ∈ s \ t, e v < debit f m v := by
  let Q := MvPolynomial.homogeneousComponent d.degree P
  have hq : Q.coeff d ≠ 0 := by simpa [Q, MvPolynomial.coeff_homogeneousComponent]
  obtain ⟨t, ht, hn, hi, ha, e, he, hb⟩ :=
    homogeneous_move (MvPolynomial.homogeneousComponent_isHomogeneous d.degree P)
      hq (hg.component _) hf hms hm
  exact ⟨t, ht, hn, hi, freeze t Q, e, he, ha, hb⟩

end Lec.Poly
