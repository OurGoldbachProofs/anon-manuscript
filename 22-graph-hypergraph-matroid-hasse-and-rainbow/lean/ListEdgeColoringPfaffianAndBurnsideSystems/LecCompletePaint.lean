import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteCoefficient
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteIncidence
import ListEdgeColoringPfaffianAndBurnsideSystems.LecOffline

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Complete

variable {d : ℕ}

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

theorem signed_nonzero (h : Rounds.signed V ≠ 0) :
    Rounds.signed (Fin (Fintype.card V)) ≠ 0 := by
  rw [← Rounds.signed_congr (Fintype.equivFin V)]
  exact h

theorem coefficient_nonzero (hd : Odd d) (h : Rounds.signed (Fin d) ≠ 0) :
    (Sign.linePoly (flags d)).coeff (Sign.profile (Edge d) d) ≠ 0 := by
  rw [line_signed hd]
  refine mul_ne_zero ?_ (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos d).ne')
    (by exact_mod_cast h))
  intro hz
  have hs := Sign.unitQ_sq (Sign.parity d ^ ((d + 1) / 2))
  rw [hz] at hs
  norm_num at hs

theorem paint_budget (hodd : Odd (Fintype.card V)) (h : Rounds.signed V ≠ 0)
    {f : Edge (Fintype.card V) → ℕ} (hf : ∀ e, Fintype.card V ≤ f e) :
    Paintable (Sign.adjacent (flags (Fintype.card V))) f := by
  refine Poly.schauz_budget (coefficient_nonzero hodd (signed_nonzero h))
    (Sign.conflict_vanish _) ?_
  intro e
  rw [Sign.profile_apply]
  have := hodd.pos
  have := hf e
  omega

theorem paint_of_signed (hodd : Odd (Fintype.card V)) (h : Rounds.signed V ≠ 0) :
    Paintable (Sign.adjacent (flags (Fintype.card V))) (fun _ => Fintype.card V) :=
  paint_budget hodd h (fun _ => le_rfl)

/-- The star of the distinguished vertex is a clique of order d. -/
theorem degree_lower {c : Edge d → Fin k}
    (hc : ∀ e f, Sign.adjacent (flags d) e f → c e ≠ c f) : d ≤ k := by
  have inj : Function.Injective (c ∘ Sign.port (flags d) none) := by
    intro i j h
    by_contra hn
    exact hc _ _ ⟨(port_injective none).ne hn, none, i, j, rfl, rfl⟩ h
  simpa using Fintype.card_le_of_injective _ inj

def Thresholds (d k : ℕ) : Prop :=
  (Paintable (Sign.adjacent (flags d)) (fun _ => k) ↔ d ≤ k) ∧
  (Choosable (Sign.adjacent (flags d)) (fun _ => k) ↔ d ≤ k) ∧
  ((∃ c : Edge d → Fin k, ∀ x y, Sign.adjacent (flags d) x y → c x ≠ c y) ↔ d ≤ k)

theorem thresholds_of_signed (hodd : Odd (Fintype.card V)) (h : Rounds.signed V ≠ 0)
    (k : ℕ) : Thresholds (Fintype.card V) k := by
  have paint (hk : Fintype.card V ≤ k) :
      Paintable (Sign.adjacent (flags (Fintype.card V))) (fun _ => k) :=
    paint_budget hodd h (fun _ => hk)
  refine ⟨⟨?_, paint⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hp
    obtain ⟨_, hc⟩ := hp.color
    exact degree_lower hc
  · intro hp
    obtain ⟨_, hc⟩ := Choosable.color (@hp)
    exact degree_lower hc
  · exact fun hk => (paint hk).choosable
  · exact fun ⟨_, hc⟩ => degree_lower hc
  exact fun hk => (paint hk).color

end Lec.Complete
