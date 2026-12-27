import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type} [DecidableEq V] {d : V →₀ ℕ} {i : V} {a : ℕ}

theorem drop_lt (ha : d i = a + 1) : d.update i a < d := by
  refine lt_of_le_not_ge (Finsupp.le_def.mpr fun j => ?_) (fun h => ?_)
  · by_cases he : j = i
    · subst j
      simp [Finsupp.update_apply, ha]
    simp [Finsupp.update_apply, he]
  have hj := (Finsupp.le_def.mp h) i
  simp [Finsupp.update_apply, ha] at hj

variable [CommSemiring R] {P : MvPolynomial V R} {m : Finset V}

/-- Repeatedly decrease the thresholds, retaining an exact exponent on every
vertex removed from the marking set. At termination every remaining threshold is zero. -/
theorem descend {m : Finset V} {d : V →₀ ℕ} (h : mass P m d ≠ 0) :
    ∃ t ⊆ m, ∃ e : V →₀ ℕ, e ≤ d ∧
      (∀ j ∈ t, e j = 0) ∧ (∀ j ∈ m, j ∉ t → e j < d j) ∧ mass P t e ≠ 0 := by
  by_cases hd : ∀ j ∈ m, d j = 0
  · exact ⟨m, Finset.Subset.refl _, d, le_rfl, hd, fun j hj hn => (hn hj).elim, h⟩
  push Not at hd
  obtain ⟨j, hj, hjd⟩ := hd
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hjd
  have hlt := drop_lt hb
  have hdeg := Finsupp.degree_strictMono hlt
  rcases mass_lower hj hb h with hh | hh
  · obtain ⟨t, ht, e, he, hz, hs, hm⟩ := descend hh
    exact ⟨t, ht, e, he.trans hlt.le, hz,
      fun k hk hn => lt_of_lt_of_le (hs k hk hn) (hlt.le k), hm⟩
  obtain ⟨t, ht, e, he, hz, hs, hm⟩ := descend hh
  refine ⟨t, ht.trans (Finset.erase_subset j m), e, he.trans hlt.le, hz, ?_, hm⟩
  intro k hk hn
  by_cases hkj : k = j
  · subst k
    have hle := he j
    simp only [Finsupp.update_apply, ↓reduceIte] at hle
    rw [hb]
    exact Nat.lt_succ_of_le hle
  exact lt_of_lt_of_le (hs k (Finset.mem_erase.mpr ⟨hkj, hk⟩) hn) (hlt.le k)
termination_by d.degree

theorem mass_empty (P : MvPolynomial V R) (e : V →₀ ℕ) :
    mass P ∅ e = P.coeff e := by
  classical
  have fits_iff (b : V →₀ ℕ) : Fits ∅ e b ↔ b = e := by
    refine ⟨fun h => Finsupp.ext fun i => (h i).2 (Finset.notMem_empty i), ?_⟩
    rintro rfl
    exact Fits.refl _ _
  unfold mass
  simp only [fits_iff, Finset.sum_ite_eq']
  by_cases hd : P.coeff e = 0 <;> simp [MvPolynomial.mem_support_iff, hd]

/-- Homogeneity rules out an empty response, since a strict decrease of any
one exponent with no increases elsewhere lowers total degree. -/
theorem response_nonempty {t : Finset V} {e : V →₀ ℕ} (hp : P.IsHomogeneous d.degree)
    (hm : m.Nonempty) (he : e ≤ d) (hs : ∀ j ∈ m, j ∉ t → e j < d j)
    (hc : mass P t e ≠ 0) : t.Nonempty := by
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, mass_empty] at hc
  obtain ⟨i, hi⟩ := hm
  have hlt : e < d := lt_of_le_not_ge he fun h => (hs i hi (fun h => hn ⟨i, h⟩)).not_ge (h i)
  have hd := Finsupp.degree_strictMono hlt
  rw [Finsupp.degree_eq_weight_one] at hd
  have heq := hp hc
  rw [Finsupp.degree_eq_weight_one] at heq
  exact hd.ne heq

end Lec.Poly
