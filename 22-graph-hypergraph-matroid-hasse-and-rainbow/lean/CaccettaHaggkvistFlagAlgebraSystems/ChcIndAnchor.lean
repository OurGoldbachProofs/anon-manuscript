import CaccettaHaggkvistFlagAlgebraSystems.ChcIndAlpha

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace IndTwo

variable {V : Type} [Fintype V] {A : V → V → Prop}

theorem escape (ho : Oriented A) (ht : ¬ Triangle A) {v b : V}
    (hv : ∀ x, (out A v).card ≤ (out A x).card) (e : A v b) :
    ∃ w, CSS.gap A v w ∧ A b w := by
  classical
  have hb : b ∈ out A v := mem_out.mpr e
  have hlt := (Finset.card_erase_lt_of_mem hb).trans_le (hv b)
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ew := mem_out.mp hw
  have hwb : w ≠ b := fun he => ho.loopless b (he ▸ ew)
  have nw : ¬ A v w := fun h => hn (Finset.mem_erase.mpr ⟨hwb,mem_out.mpr h⟩)
  exact ⟨w,⟨fun he => ho e (he ▸ ew),nw,fun h => ht ⟨v,b,w,e,ew,h⟩⟩,ew⟩

/-- For a minimum-degree vertex v the non-neighbours form a transitive
tournament. Every successor of its sink s points back to v. -/
theorem anchor (ho : Oriented A) (ht : ¬ Triangle A) (ha : alpha A ≤ 2)
    {v : V} (hv : ∀ x, (out A v).card ≤ (out A x).card)
    (hp : 0 < (out A v).card) :
    ∃ s, CSS.gap A v s ∧ (∀ w, CSS.gap A v w → ¬ A s w) ∧
      (∀ c, A s c → A c v) := by
  classical
  let S := Finset.univ.filter (CSS.gap A v)
  have hS (x : V) : x ∈ S ↔ CSS.gap A v x := by simp [S]
  have hc : Clique A S := clique_of_common_nonadjacent ha v fun x hx => (hS x).mp hx
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hp
  obtain ⟨w,hw,_⟩ := escape ho ht hv (mem_out.mp hb)
  obtain ⟨s,hs,hsink⟩ := tournament_sink ho ht hc ⟨w,(hS w).mpr hw⟩
  have hgap := (hS s).mp hs
  refine ⟨s,hgap,fun x hx => hsink x ((hS x).mpr hx),?_⟩
  intro c e
  by_contra hn
  have hcv : c ≠ v := fun he => hgap.2.2 (he ▸ e)
  have ec : A v c := by
    by_contra hn'
    exact hsink c ((hS c).mpr ⟨hcv,hn',hn⟩) e
  obtain ⟨y,hy,ey⟩ := escape ho ht hv ec
  have hys : y ≠ s := fun he => ho e (he ▸ ey)
  have es := (hc y ((hS y).mpr hy) s hs hys).resolve_right (hsink y ((hS y).mpr hy))
  exact ht ⟨s,c,y,e,ey,es⟩

theorem anchor_out_clique (ho : Oriented A) (ht : ¬ Triangle A) (ha : alpha A ≤ 2)
    {v s b : V} (hs : ∀ c, A s c → A c v) (eb : A v b) (ebs : A b s) :
    Clique A (out A s) := by
  apply clique_of_common_nonadjacent ha b
  intro c hc
  have ec := mem_out.mp hc
  have ev := hs c ec
  exact ⟨fun he => ho eb (he ▸ ev),fun e => ht ⟨v,b,c,eb,e,ev⟩,
    fun e => ht ⟨b,s,c,ebs,ec,e⟩⟩

theorem first_clique (ho : Oriented A) (ha : alpha A ≤ 2) {v s : V}
    (hs : ∀ c, A s c → A c v) (hvs : ¬ A v s) (hn : ∀ b, A v b → ¬ A b s) :
    Clique A (out A v) := by
  apply clique_of_common_nonadjacent ha s
  intro b hb
  have eb := mem_out.mp hb
  exact ⟨fun he => hvs (he ▸ eb),
    fun e => ho eb (hs b e),hn b eb⟩

end IndTwo

end Chc
