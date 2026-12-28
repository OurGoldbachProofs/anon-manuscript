import NoetherCalogeroMoserAndBrauerObstructions.NcmFSignedDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}

def replaceTerminal (z : Fin n → E) (w : E) (i : Fin n) : E :=
  if i.val = n - 1 then w else z i

/-- Extract a square root of the final coordinate up to an invertible
factor. Once the original coordinates are recovered the factor is available. -/
theorem terminal_square_root (hn : 1 ≤ n) (T : IntermediateField k E)
    (z : Fin n → E) (hz : T = adjoin k (Set.range z))
    (t q : E) (hq : q ∈ T) (hne : q ≠ 0)
    (hs : ∀ i : Fin n, i.val = n - 1 → z i = (q * t) ^ 2) :
    T ⊔ adjoin k {t} = adjoin k (Set.range (replaceTerminal z (q * t))) := by
  let L := adjoin k (Set.range (replaceTerminal z (q * t)))
  have hm (i : Fin n) : replaceTerminal z (q * t) i ∈ L :=
    subset_adjoin k _ (Set.mem_range_self i)
  have hw : q * t ∈ L := by simpa [replaceTerminal] using hm ⟨n-1, by omega⟩
  have hT : T ≤ L := by
    rw [hz, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val = n - 1
    · rw [hs i hi]
      exact pow_mem hw _
    · simpa [replaceTerminal, hi] using hm i
  have hleft : T ≤ T ⊔ adjoin k {t} := le_sup_left
  have hright : adjoin k {t} ≤ T ⊔ adjoin k {t} := le_sup_right
  apply le_antisymm
  · apply sup_le hT
    apply adjoin_simple_le_iff.mpr
    have ht := L.div_mem hw (hT hq)
    rw [mul_div_cancel_left₀ _ hne] at ht
    exact ht
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    unfold replaceTerminal
    split
    · exact IntermediateField.mul_mem _ (hleft hq)
        (hright (mem_adjoin_simple_self k t))
    · have h : z i ∈ T := hz.symm ▸ subset_adjoin k _ (Set.mem_range_self i)
      exact hleft h

end

end NoetherCalogeroMoserAndBrauerObstructions
