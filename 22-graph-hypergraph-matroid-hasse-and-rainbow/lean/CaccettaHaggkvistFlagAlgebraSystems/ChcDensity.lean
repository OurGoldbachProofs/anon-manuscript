import CaccettaHaggkvistFlagAlgebraSystems.ChcCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (p q : ℤ) (A : V → V → Prop) (s : Finset V)

def Dense : Prop :=
  ∀ x ∈ s, p * (s.card : ℤ) ≤ q * ((localOut A s x).card : ℤ)

def Critical : Prop :=
  s.Nonempty ∧ Dense p q A s ∧ ∀ t ⊂ s, t.Nonempty → ¬ Dense p q A t

variable {p q A s}

theorem minimal_dense (hs : s.Nonempty) (hd : Dense p q A s) : ∃ t ⊆ s, Critical p q A t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ t ⊂ s, t.Nonempty → ¬ Dense p q A t
    · exact ⟨s, Finset.Subset.refl _, hs, hd, h⟩
    push Not at h
    obtain ⟨t, ht, hn, hd'⟩ := h
    obtain ⟨u, hu, hcrit⟩ := ih t ht hn hd'
    exact ⟨u, Finset.Subset.trans hu ht.1, hcrit⟩

theorem capacity (hq : 0 ≤ q) {u t : Finset V} {w : V} (hd : Dense p q A s)
    (hw : w ∈ s) (ht : t ⊆ u) (hsafe : localOut A s w ⊆ u) :
    p * (s.card : ℤ) + q * (t.card : ℤ) ≤
      q * (u.card : ℤ) + q * ((localOut A t w).card : ℤ) := by
  classical
  have hu : localOut A s w ∪ t ⊆ u := Finset.union_subset hsafe ht
  have hi : localOut A s w ∩ t ⊆ localOut A t w := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
    exact mem_localOut.mpr ⟨h2, (mem_localOut.mp h1).2⟩
  have h : (localOut A s w).card + t.card ≤ u.card + (localOut A t w).card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)
  have h' : ((localOut A s w).card : ℤ) + (t.card : ℤ) ≤
      (u.card : ℤ) + (localOut A t w).card := by exact_mod_cast h
  linarith only [hd w hw, mul_le_mul_of_nonneg_left h' hq]

theorem common_bound (hq : 0 ≤ q) (hc : Critical p q A s) {t u : Finset V} (ht : t ⊂ s) (htu : t ⊆ u)
    (hsafe : ∀ w ∈ t, localOut A s w ⊆ u)
    (hbase : ∃ x ∈ s, localOut A s x ⊆ u) :
    0 ≤ q * (u.card : ℤ) - (s.card : ℤ) * p - (t.card : ℤ) * (q - p) := by
  classical
  by_cases h : t.Nonempty
  · have hs := hc.2.2 t ht h
    unfold Dense at hs
    push Not at hs
    obtain ⟨w,hw,hdeg⟩ := hs
    linarith only [capacity hq hc.2.1 (ht.1 hw) htu (hsafe w hw), hdeg]
  · obtain ⟨x,hx,hsub⟩ := hbase
    have hu : ((localOut A s x).card : ℤ) ≤ u.card := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Int.natCast_zero]
    linarith only [hc.2.1 x hx, mul_le_mul_of_nonneg_left hu hq]

theorem sum_const_on (s : Finset V) (p : V → Prop) [DecidablePred p] (k : ℤ) :
    (∑ w ∈ s, if p w then k else 0) = ((s.filter p).card : ℤ) * k := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end Chc
