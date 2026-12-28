import CaccettaHaggkvistFlagAlgebraSystems.ChcIndReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace IndTwo

variable {V : Type} [Fintype V] {A : V → V → Prop} {v b w : V}

theorem second_clique (ho : Oriented A) (ht : ¬ Triangle A)
    (ha : alpha A ≤ 2) (e : A v b) (h : ∀ x ∈ out A v, ¬ A b x) :
    Clique A (out A b) := by
  apply clique_of_common_nonadjacent ha v
  intro y hy
  have ey := mem_out.mp hy
  exact ⟨fun he => ho e (he ▸ ey),fun ex => h _ (mem_out.mpr ex) ey,
    fun ex => ht ⟨v,b,y,e,ey,ex⟩⟩

theorem no_cross_back (ho : Oriented A) (ht : ¬ Triangle A)
    (hc : Clique A (out A v)) (hb : b ∈ out A v) (h : ∀ x ∈ out A v, ¬ A b x)
    (e : A b w) : Disjoint (out A v) (out A w) := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  have ey := mem_out.mp hy'
  have hne : y ≠ b := fun he => ho e (he ▸ ey)
  have e' := (hc y hy b hb hne).resolve_right (h y hy)
  exact ht ⟨b,w,y,e,ey,e'⟩

theorem four_or_less [Nonempty V] (ha : alpha A ≤ 2) {d : ℕ}
    (hd : MinOut A d) (hn : Fintype.card V ≤ 4 * d) : Short A 4 := by
  by_contra h
  have hp : 0 < d := by have := Fintype.card_pos (α := V); omega
  have ho : Oriented A := fun _ _ e e' => h (pair_return (by decide) e e')
  have ht : ¬ Triangle A := fun e => h (triple_return (by decide) e)
  obtain ⟨v,s,hvs,_,hs,_⟩ := base_data ho ht ha hd hp
  have havoid : ∀ b, A v b → ¬ A b s := by
    intro b eb ebs
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (hp.trans_le (hd s))
    have ec := mem_out.mp hc
    exact h (four_return (le_refl _) eb ebs ec (hs c ec))
  have hB := first_clique ho ha hs hvs.2.1 havoid
  obtain ⟨b,hb,hb'⟩ := tournament_sink ho ht hB (Finset.card_pos.mp (hp.trans_le (hd v)))
  have eb := mem_out.mp hb
  have hD := second_clique ho ht ha eb hb'
  obtain ⟨w,hw,hw'⟩ := tournament_sink ho ht hD (Finset.card_pos.mp (hp.trans_le (hd b)))
  have ew := mem_out.mp hw
  have h1 : v ∉ out A v := fun he => ho.loopless _ (mem_out.mp he)
  have h2 : v ∉ out A s := fun he => hvs.2.2 (mem_out.mp he)
  have h3 : v ∉ out A b := fun he => ho eb (mem_out.mp he)
  have h4 : v ∉ out A w := fun he => ht ⟨v,b,w,eb,ew,mem_out.mp he⟩
  have hce : Disjoint (out A s) (out A w) := Finset.disjoint_left.mpr fun c hc hc' =>
    h (four_return (le_refl _) eb ew (mem_out.mp hc') (hs c (mem_out.mp hc)))
  have hk := four_blocks h1 h2 h3 h4 (anchor_disjoint ho hs) (sink_disjoint hb')
    (two_step_disjoint ht hs eb) (no_cross_back ho ht hB hb hb' ew) hce (sink_disjoint hw')
  have hvd := hd v
  have hsd := hd s
  have hbd := hd b
  have hwd := hd w
  omega

end IndTwo

/-- The Lichiardopol bound, including graphs with digons. -/
theorem alpha_two_short {V : Type} [Fintype V] [Nonempty V] {A : V → V → Prop}
    (ha : alpha A ≤ 2) {r d : ℕ} (hr : 3 ≤ r)
    (hd : MinOut A d) (hn : Fintype.card V ≤ r * d) : Short A r := by
  rcases (show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with rfl | rfl | hr'
  · by_contra h
    have ho : Oriented A := fun _ _ e e' => h (IndTwo.pair_return (by decide) e e')
    exact h (IndTwo.triple_return (le_refl _) (alpha_two_triangle ho ha hd hn))
  · exact IndTwo.four_or_less ha hd hn
  · have hp : 0 < d := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at hn
      exact (not_lt_of_ge hn) Fintype.card_pos
    exact IndTwo.five_or_less ha hd hp hr'

end Chc
