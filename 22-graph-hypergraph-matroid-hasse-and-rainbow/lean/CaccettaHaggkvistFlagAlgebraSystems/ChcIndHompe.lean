import CaccettaHaggkvistFlagAlgebraSystems.ChcIndInnerCount
import CaccettaHaggkvistFlagAlgebraSystems.ChcDigons

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop} {d r : ℕ}

/-- Hompe's small-independence theorem, including odd and even radii.
The argument for the radius three endpoint is separate. -/
theorem hompe_short (hr : 1 ≤ r) (ha : 2 * alpha A ≤ r + 1)
    (hd : MinOut A d) (hn : Fintype.card V ≤ r * d) : Short A r := by
  have hp : 0 < d := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero] at hn
    exact (not_lt_of_ge hn) Fintype.card_pos
  obtain ⟨v,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun x => (out A x).card) Finset.univ_nonempty
  have hv : ∀ z, (out A v).card ≤ (out A z).card := fun z => hm z (Finset.mem_univ z)
  have hpv := hp.trans_le (hd v)
  have hnv := hn.trans (Nat.mul_le_mul_left r (hd v))
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | rfl | h4
  · have he : out A v = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hnv)
    have ev := mem_out.mp (show v ∈ out A v from he.symm ▸ Finset.mem_univ v)
    by_contra h
    exact Hompe.shorten h (Hompe.single ev) (by decide) (le_refl _)
  · exact radius_two (hn.trans (Nat.mul_le_mul_left _ ((minOut_iff A).mp hd)))
  · exact alpha_two_short (by omega) (by decide) hd hn
  · let a := (r-1)/2
    have he : r = 2*a+1 ∨ r = 2*a+2 := by dsimp [a]; omega
    have hc : alpha A ≤ a+1 := by omega
    by_contra h
    rcases he with he | he
    · have hx := Hompe.odd_bound (he ▸ h : ¬ Short A (2*a+1)) hv hpv (by omega) hc
      rw [← he] at hx
      exact not_lt_of_ge hnv hx
    · have hx := Hompe.even_bound (he ▸ h : ¬ Short A (2*a+2)) hv hpv (by omega) hc
      rw [← he] at hx
      exact not_lt_of_ge hnv hx

theorem hompe_cycle (hr : 1 ≤ r) (ha : alpha A ≤ (r+1)/2)
    (hn : Fintype.card V ≤ r * delta A) : ∃ k ≤ r, Cycle A k :=
  (hompe_short hr (by omega) (minOut_delta A) hn).cycle

theorem hompe_girth (hr : 1 ≤ r) (ha : alpha A ≤ (r+1)/2)
    (hn : Fintype.card V ≤ r * delta A) : 0 < girth A ∧ girth A ≤ r :=
  short_iff_girth.mp (hompe_short hr (by omega) (minOut_delta A) hn)

/-- In a putative counterexample the underlying graph must contain
a large independent set. -/
theorem counterexample_independence (hr : 1 ≤ r) (hn : Fintype.card V ≤ r * delta A)
    (h : ¬ Short A r) : ∃ s, Independent A s ∧ r + 1 < 2 * s.card := by
  obtain ⟨s,hs,he⟩ := alpha_attained A
  exact ⟨s,hs,he.symm ▸ lt_of_not_ge fun ha => h (hompe_short hr ha (minOut_delta A) hn)⟩

end Chc
