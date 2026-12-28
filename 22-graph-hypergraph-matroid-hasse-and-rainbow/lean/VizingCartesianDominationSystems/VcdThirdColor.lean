import VizingCartesianDominationSystems.VcdRequests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {p q c : V} {R : W → Finset V} {z : W → V} {M : Finset W}
variable [Fintype V]

theorem zero_sees (hg : 3 ≤ gamma G) (he : Eligible G p q c)
    (hs : Supplies G H R z M) (hn : ∀ y, Near G c (z y))
    (hz : ∀ y, y ∉ M → z y = c) {y : W} (h : (R y).card = 0) :
    Sees H (Request G H M R p q) y := by
  have hy : ∀ x, x ∉ R y := by simp [Finset.card_eq_zero.mp h]
  by_cases hm : y ∈ M
  · exact request_exclusive hg he hs hn (fun x hx => (hy x hx).elim) (Or.inl hm)
  · exact request_fresh hs hz (fun e => he.2.1 (turn G e))
      (fun ⟨x,hx,_⟩ => hy x hx) hm q

theorem requested_sees (hg : 3 ≤ gamma G) (he : Eligible G p q c)
    (hs : Supplies G H R z M) (hn : ∀ y, Near G c (z y))
    (hz : ∀ y, y ∉ M → z y = c) {y : W} (h : Request G H M R q p y) :
    Sees H (Request G H M R p q) y := by
  by_cases hl : 2 ≤ (R y).card
  · exact signal_self H (p := Request G H M R p q) (Or.inl hl)
  have hu := (Finset.card_le_one (s := R y)).mp (by omega)
  rcases h with h|h|⟨⟨v,hv,_,hp⟩,hm|⟨t,ht,_,hs'⟩⟩
  · exact (hl h).elim
  · exact request_exclusive hg he hs hn (fun x hx => hu x hx _ h) (Or.inr h)
  · apply request_fresh hs hz (fun e => he.2.1 (turn G e)) _ hm
    rintro ⟨w,hw,he'⟩
    exact hp (by rw [hu _ hv _ hw]; exact turn G he')
  · exact ⟨t,ht,Or.inr (Or.inl hs')⟩

theorem lonely (hg : 3 ≤ gamma G) (hs : Supplies G H R z M)
    (y : W) (hp : 0 < (R y).card) (hl : (R y).card ≤ 1) :
    ∃ t, Near H y t ∧ t ≠ y ∧ 0 < (R t).card := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
  obtain ⟨x,hx,he⟩ := no_pair hg (z y) v
  have hm : ¬ Hits G (R y) x := by
    rintro ⟨w,hw,hn⟩
    exact he (by rw [Finset.card_le_one.mp hl _ hv _ hw]; exact hn)
  obtain ⟨t,ht,hu,hh,_⟩ := hs y x hx hm
  exact ⟨t,ht,hu,Finset.card_pos.mpr ⟨_,hh⟩⟩

end VizingCartesianDominationSystems
