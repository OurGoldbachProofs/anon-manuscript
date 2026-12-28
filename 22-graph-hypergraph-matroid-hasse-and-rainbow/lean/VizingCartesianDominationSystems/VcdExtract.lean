import VizingCartesianDominationSystems.VcdPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

theorem peel {S : Finset V} {k : ℕ} (hn : ¬ Limited G k S) :
    ∃ T : Finset V, T ⊂ S ∧ T.card + (k+1) ≤ S.card ∧ cost G S ≤ 1 + cost G T := by
  classical
  unfold Limited at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  let T := select S fun y => ¬ Near G x y
  have size : T.card + (k+1) ≤ S.card := by
    have e := split_card S (Near G x)
    unfold traceNear at hx
    dsimp [T]
    omega
  refine ⟨T, Finset.ssubset_iff_of_subset (sub_select _ _) |>.mpr ?_, size, ?_⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
    exact ⟨y, (selected.mp hy).1, fun hh => (selected.mp hh).2 (selected.mp hy).2⟩
  · have h : cost G S ≤ ({x} : Finset V).card + cost G T := by
      refine supplement G fun y hy => ?_
      by_cases hn : Near G x y
      · exact Or.inl ⟨x, Finset.mem_singleton_self _, turn G hn⟩
      · exact Or.inr (selected.mpr ⟨hy, hn⟩)
    simpa using h

theorem extractPack (S : Finset V) :
    ∃ P ⊆ S, Pack G P ∧ 2 * cost G S ≤ S.card + P.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Pack G S
    · exact ⟨S, Finset.Subset.refl _, h, by have := cost_card G S; omega⟩
    obtain ⟨T, ht, hc, he⟩ := peel G (k := 1) h
    obtain ⟨P, hp, hk, hi⟩ := ih T ht
    exact ⟨P, Finset.Subset.trans hp ht.1, hk, by omega⟩

variable [Fintype V]

theorem pairs (S : Finset V) : 2 * cost G S ≤ S.card + rho G := by
  obtain ⟨P, _, hp, hc⟩ := extractPack G S
  exact hc.trans (Nat.add_le_add_left (pack_le G hp) _)

omit [Fintype V] in
theorem trim (S : Finset V) :
    ∃ T ⊆ S, Limited G 2 T ∧ 3 * cost G S + T.card ≤ S.card + 3 * cost G T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Limited G 2 S
    · exact ⟨S, Finset.Subset.refl _, h, by omega⟩
    obtain ⟨U, hu, hc, he⟩ := peel G h
    obtain ⟨T, ht, hk, hi⟩ := ih U hu
    exact ⟨T, Finset.Subset.trans ht hu.1, hk, by omega⟩

theorem tripleEstimate (S : Finset V) :
    6 * cost G S ≤ 2 * S.card + capacity G 2 + 3 * rho G := by
  obtain ⟨T, _, ht, he⟩ := trim G S
  have hm : T.card ≤ capacity G 2 := (bestLimited G 2).choose_spec.2 T ht
  have hp := pairs G T
  omega

end VizingCartesianDominationSystems
