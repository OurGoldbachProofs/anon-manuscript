import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyRound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type} [DecidableEq V] [CommSemiring R] {G : V → V → Prop}

/-- A nonzero coefficient dominated by the token budget supplies a complete
strategy, with at least one newly painted vertex in every round. -/
theorem win {s : Finset V} {f : V → ℕ} {P : MvPolynomial V R} {d : V →₀ ℕ}
    (hc : P.coeff d ≠ 0) (hg : Avoids G s P) (hf : ∀ v ∈ s, d v < f v) :
    Win G s f := by
  refine Win.intro (fun v hv => lt_of_le_of_lt (Nat.zero_le _) (hf v hv)) ?_
  intro m hms hm
  obtain ⟨t, ht, hn, hi, Q, e, he, ha, hb⟩ := poly_move hc hg hf hms hm
  have hlt := Finset.card_lt_card (Finset.sdiff_ssubset (ht.trans hms) hn)
  exact ⟨t, ht, hi, win he ha hb⟩
termination_by s.card

variable [Fintype V]

/-- Formal version of the polynomial criterion, valid in every commutative semiring. -/
theorem formal_schauz {P : MvPolynomial V R} {d : V →₀ ℕ} (hc : P.coeff d ≠ 0)
    (hg : Avoids G Finset.univ P) : Paintable G (fun v => d v + 1) :=
  win hc hg (fun _ _ => Nat.lt_succ_self _)

/-- Over an infinite domain it suffices to check every graph diagonal pointwise. -/
theorem schauz {K : Type} [CommRing K] [IsDomain K] [Infinite K]
    {P : MvPolynomial V K} {d : V →₀ ℕ} (hc : P.coeff d ≠ 0)
    (hz : ∀ (x : V → K) (v w : V), G v w → x v = x w → MvPolynomial.eval x P = 0) :
    Paintable G (fun v => d v + 1) :=
  formal_schauz hc (avoids_of_eval hz _)

theorem schauz_budget {K : Type} [CommRing K] [IsDomain K] [Infinite K]
    {P : MvPolynomial V K} {d : V →₀ ℕ} {f : V → ℕ}
    (hc : P.coeff d ≠ 0)
    (hz : ∀ (x : V → K) (v w : V), G v w → x v = x w → MvPolynomial.eval x P = 0)
    (hf : ∀ v, d v < f v) : Paintable G f :=
  win hc (avoids_of_eval hz _) (fun v _ => hf v)

end Lec.Poly
