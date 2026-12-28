import CaccettaHaggkvistFlagAlgebraSystems.ChcIndOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace CSS

variable {V : Type} {A : V → V → Prop}

/-- The last vertex contributes at least d violations. Remove it and recurse
with the degree target decreased by one. -/
theorem loss_lower (f : V → ℕ) {d : ℕ} (s : Finset V) (ho : Loopless A)
    (hs : s.Nonempty) (hd : ∀ x ∈ s, d ≤ (localOut A s x).card) :
    d * (d+1) ≤ 2 * loss A s f := by
  classical
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s f hs
    have hvd : d + 1 ≤ (localOut (bad A f) s v).card := by
      refine (hd v hv).trans (Finset.card_le_card fun y hy => ?_)
      obtain ⟨hy', e⟩ := mem_localOut.mp hy
      exact mem_localOut.mpr ⟨hy',e,hm y hy'⟩
    have hs' : (s.erase v).Nonempty := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_lt_succ d |>.trans_le (hd v hv))
      obtain ⟨hx',e⟩ := mem_localOut.mp hx
      exact ⟨x,Finset.mem_erase.mpr ⟨fun h => ho v (h ▸ e),hx'⟩⟩
    have hd' : ∀ x ∈ s.erase v, d ≤ (localOut A (s.erase v) x).card := by
      intro x hx
      have h := hd x (Finset.mem_erase.mp hx).2
      have sub : localOut A s x ⊆ insert v (localOut A (s.erase v) x) := by
        intro y hy
        obtain ⟨hy', e⟩ := mem_localOut.mp hy
        by_cases h' : y = v
        · exact Finset.mem_insert.mpr (Or.inl h')
        · exact Finset.mem_insert.mpr (Or.inr (mem_localOut.mpr
            ⟨Finset.mem_erase.mpr ⟨h',hy'⟩,e⟩))
      have he := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      omega
    have hi := ih (s.erase v) hs' hd'
    have hle : loss A (s.erase v) f ≤ mass (bad A f) (s.erase v) s := by
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
      obtain ⟨hy',e⟩ := mem_localOut.mp hy
      exact mem_localOut.mpr ⟨(Finset.mem_erase.mp hy').2,e⟩
    have he : loss A s f = (localOut (bad A f) s v).card + mass (bad A f) (s.erase v) s :=
      (Finset.add_sum_erase _ (fun x => (localOut (bad A f) s x).card) hv).symm
    rw [he]
    calc
      _ = 2 * (d+1) + d * (d+1) := by ring
      _ ≤ _ := by omega

theorem local_bound {d : ℕ} (ho : Oriented A) (ht : ¬ Triangle A)
    (s : Finset V) (hs : s.Nonempty) (hd : ∀ x ∈ s, d ≤ (localOut A s x).card) :
    d * (d+1) ≤ gaps A s := by
  obtain ⟨f,hf⟩ := css_order ho ht s
  exact (loss_lower f s ho.loopless hs hd).trans hf

end CSS

theorem css_local_strong {V : Type} {A : V → V → Prop} (ho : Oriented A)
    (ht : ¬ Triangle A) (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, (localOut A s x).card * ((localOut A s x).card + 1) ≤ gaps A s := by
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image s (fun x => (localOut A s x).card) hs
  exact ⟨x,hx,CSS.local_bound ho ht s hs hm⟩

theorem css_local {V : Type} {A : V → V → Prop} (ho : Oriented A)
    (ht : ¬ Triangle A) (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, (localOut A s x).card ^ 2 ≤ gaps A s := by
  obtain ⟨x,hx,h⟩ := css_local_strong ho ht s hs
  exact ⟨x,hx,by rw [sq]; exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) h⟩

end Chc
