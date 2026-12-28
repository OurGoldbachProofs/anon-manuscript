import CaccettaHaggkvistFlagAlgebraSystems.ChcIndPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace IndTwo

variable {V : Type} [Fintype V] {A : V → V → Prop}

theorem base_data [Nonempty V] (ho : Oriented A) (ht : ¬ Triangle A) (ha : alpha A ≤ 2)
    {d : ℕ} (hd : MinOut A d) (hp : 0 < d) :
    ∃ v s, CSS.gap A v s ∧ (∀ w, CSS.gap A v w → ¬ A s w) ∧ (∀ c, A s c → A c v) ∧
      ∀ b, A v b → ∃ w, CSS.gap A v w ∧ A b w := by
  obtain ⟨v,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun x => (out A x).card) Finset.univ_nonempty
  have hv : ∀ x, (out A v).card ≤ (out A x).card := fun x => hm x (Finset.mem_univ x)
  obtain ⟨s,hg,hn,hs⟩ := anchor ho ht ha hv (hp.trans_le (hd v))
  exact ⟨v,s,hg,hn,hs,fun _ e => escape ho ht hv e⟩

theorem large_if_avoided (ho : Oriented A) (ht : ¬ Triangle A) (ha : alpha A ≤ 2)
    {v s : V} (hvs : CSS.gap A v s) (hs : ∀ c, A s c → A c v)
    (hn : ∀ b, A v b → ¬ A b s) {d : ℕ} (hd : MinOut A d) (hp : 0 < d) :
    3 * d < Fintype.card V := by
  have hv := first_clique ho ha hs hvs.2.1 hn
  obtain ⟨b,hb,hb'⟩ := tournament_sink ho ht hv (Finset.card_pos.mp (hp.trans_le (hd v)))
  have e := mem_out.mp hb
  have h1 : v ∉ out A v := fun h => ho.loopless v (mem_out.mp h)
  have h2 : v ∉ out A s := fun h => hvs.2.2 (mem_out.mp h)
  have h3 : v ∉ out A b := fun h => ho e (mem_out.mp h)
  have h := three_blocks h1 h2 h3 (anchor_disjoint ho hs)
    (sink_disjoint hb') (two_step_disjoint ht hs e)
  have hvd := hd v
  have hsd := hd s
  have hbd := hd b
  omega

end IndTwo

/-- The triangle threshold at independence number at most two. -/
theorem alpha_two_triangle {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop}
    (ho : Oriented A) (ha : alpha A ≤ 2) {d : ℕ} (hd : MinOut A d)
    (hn : Fintype.card V ≤ 3*d) : Triangle A := by
  by_contra ht
  have hp : 0 < d := by have := Fintype.card_pos (α := V); omega
  obtain ⟨v,s,hvs,hns,hs,_⟩ := IndTwo.base_data ho ht ha hd hp
  have hh : ∀ b, A v b → ¬ A b s := fun _ eb ebs =>
    (not_lt_of_ge hn) (IndTwo.large_if_hit ho ht ha hvs hns hs eb ebs hd hp)
  exact (not_lt_of_ge hn) (IndTwo.large_if_avoided ho ht ha hvs hs hh hd hp)

end Chc
