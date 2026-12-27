import PosetBalanceOneThird.PboPrefixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] {s : Finset α} {x y : α}

def totalRank (s : Finset α) (x : α) : ℕ := ∑ l ∈ orders s, l.idxOf x

theorem rank_ceiling (hx : x ∈ s) : totalRank s x + ways s ≤ s.card * ways s := by
  have h := Finset.sum_le_sum (s := orders s) (f := fun l => l.idxOf x + 1)
      (g := fun _ => s.card) fun l hl => by
    have he := mem_orders.mp hl
    exact (List.idxOf_lt_length_of_mem ((he.1 x).mpr hx)).trans_eq (extension_length he)
  simpa [totalRank,ways,Finset.sum_add_distrib,mul_comm] using h

theorem rank_separated (hx : x ∈ s) (hy : y ∈ s) (h : x < y) :
    totalRank s x + ways s ≤ totalRank s y := by
  have he (l : List α) (hl : l ∈ orders s) : l.idxOf x + 1 ≤ l.idxOf y := by
    have hr := mem_orders.mp hl
    have mx := (hr.1 x).mpr hx
    have my := (hr.1 y).mpr hy
    rcases lt_trichotomy (l.idxOf x) (l.idxOf y) with ha | ha | ha
    · exact ha
    · exact (h.ne ((List.idxOf_inj mx).mp ha)).elim
    have hb := List.pairwise_iff_getElem.mp hr.2 _ _ (List.idxOf_lt_length_of_mem my)
      (List.idxOf_lt_length_of_mem mx) ha
    rw [List.getElem_idxOf,List.getElem_idxOf] at hb
    exact (hb.2 h).elim
  simpa [totalRank,ways,Finset.sum_add_distrib] using Finset.sum_le_sum he

/-- A separated labelling in an interval of minimum length fills every step.
If a tight step forces comparison, transitivity then forces a chain. -/
theorem packed (f : α → ℕ) (e : ℕ) (hs : s.Nonempty)
    (cap : ∀ a ∈ s, f a + e ≤ s.card * e)
    (step : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a ≤ f b →
      f a + e ≤ f b ∧ (f a + e = f b → a < b)) :
    (∃ x ∈ s, f x + e = s.card * e ∧ ∀ a ∈ s, a ≤ x) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s f hs
    have hc : s.card * e = (s.erase x).card * e + e := by
      rw [← Nat.succ_mul, Finset.card_erase_of_mem hx,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
    have hu := cap x hx
    have hb (a : α) (ha : a ∈ s.erase x) := step _ (Finset.mem_of_mem_erase ha)
      x hx (Finset.mem_erase.mp ha).1 (hm _ (Finset.mem_of_mem_erase ha))
    rcases (s.erase x).eq_empty_or_nonempty with he|he
    · have he' : s = {x} := by rw [← Finset.insert_erase hx,he]; rfl
      rw [he,Finset.card_empty,zero_mul] at hc
      refine ⟨⟨x,hx,by omega,?_⟩,?_⟩ <;> simp [he']
    obtain ⟨⟨y,hy,hv,hmax⟩,hchain⟩ := ih _ (Finset.erase_ssubset hx) he
      (fun a ha => (hb a ha).1.trans (by omega))
      (fun a ha b hb => step a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    obtain ⟨hf,hg⟩ := hb y hy
    have hyx := hg (by omega)
    have all (a : α) (ha : a ∈ s) : a ≤ x := by
      by_cases h : a = x
      · exact h.le
      exact (hmax a (Finset.mem_erase.mpr ⟨h,ha⟩)).trans hyx.le
    refine ⟨⟨x,hx,by omega,all⟩,?_⟩
    intro a ha b hb
    by_cases h : a = x
    · exact Or.inr (h.symm ▸ all b hb)
    by_cases g : b = x
    · exact Or.inl (g.symm ▸ all a ha)
    exact hchain a (Finset.mem_erase.mpr ⟨h,ha⟩) b (Finset.mem_erase.mpr ⟨g,hb⟩)

/-- Every finite nonchain has an incomparable pair with mean ranks
at distance at most one. The common denominator is the extension count. -/
theorem mean_pair (h : ∃ a ∈ s, ∃ b ∈ s, ¬ a ≤ b ∧ ¬ b ≤ a) :
    ∃ a ∈ s, ∃ b ∈ s, ¬ a ≤ b ∧ ¬ b ≤ a ∧ totalRank s a ≤ totalRank s b ∧
      totalRank s b ≤ totalRank s a + ways s := by
  obtain ⟨x,hx,y,hy,hxy,hyx⟩ := h
  by_contra hn
  have ht : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → totalRank s a ≤ totalRank s b →
      totalRank s a + ways s ≤ totalRank s b ∧
      (totalRank s a + ways s = totalRank s b → a < b) := by
    intro a ha b hb hab hh
    by_cases c : a ≤ b
    · exact ⟨rank_separated ha hb (lt_of_le_of_ne c hab),fun _ => lt_of_le_of_ne c hab⟩
    have d : ¬ b ≤ a := by
      intro hba
      have h' := rank_separated hb ha (lt_of_le_of_ne hba hab.symm)
      have : 0 < ways s := orders_pos _
      omega
    have : ¬ totalRank s b ≤ totalRank s a + ways s := fun e =>
      hn ⟨a,ha,b,hb,c,d,hh,e⟩
    exact ⟨by omega,fun he => (this he.ge).elim⟩
  exact (packed _ _ ⟨x,hx⟩ (fun _ ha => rank_ceiling ha) ht).2 x hx y hy |>.elim hxy hyx

end
end PosetBalanceOneThird
