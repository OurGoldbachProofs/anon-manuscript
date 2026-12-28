import VizingCartesianDominationSystems.VcdExtensions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Eligible (p q c : V) := p ≠ q ∧ ¬ Near G c p ∧ ¬ Near G c q ∧
  ∀ x, x ≠ c → Near G x p ∨ Near G x q

omit [Fintype V] in
theorem eligible_swap {p q c : V} (h : Eligible G p q c) : Eligible G q p c :=
  ⟨h.1.symm,h.2.2.1,h.2.1,fun x hx => (h.2.2.2 x hx).symm⟩

theorem find_triple (hg : gamma G = 3)
    (hm : ∀ K, G ≤ K → gamma G ≤ gamma K → K ≤ G) : ∃ p q c, Eligible G p q c := by
  classical
  obtain ⟨S,hs,_⟩ := minimumSet G
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := no_single (G := G) (by omega) a
  let K := G ⊔ SimpleGraph.fromRel (fun x y => x = a ∧ y = b)
  have hk : G ≤ K := le_sup_left
  have hba : K.Adj b a := Or.inr ⟨fun e => hb (Or.inl e), Or.inr ⟨rfl,rfl⟩⟩
  have hlt : gamma K < 3 := by
    by_contra! he
    exact hb (Or.inr (hm K hk (by omega) hba))
  obtain ⟨T,ht,hc⟩ := minimumSet K
  have he : T.card = 2 := by
    by_contra hn
    have ht' : T.card ≤ 1 := by omega
    obtain ⟨z,hz,hza⟩ := no_pair (G := G) (by omega) a b
    obtain ⟨u,hu,_⟩ := hc z
    obtain ⟨x,hx,ha⟩ := no_pair (G := G) (by omega) u a
    obtain ⟨y,hy,hn'⟩ := hc x
    have e := Finset.card_le_one.mp ht' _ hu _ hy
    subst y
    rcases hn' with e|(e|⟨_,h|h⟩)
    · exact hx (Or.inl e)
    · exact hx (Or.inr e)
    · exact ha (Or.inl h.1)
    · obtain ⟨w,hw,hw'⟩ := no_pair (G := G) (by omega) a b
      obtain ⟨v,hv,hv'⟩ := hc w
      have e := Finset.card_le_one.mp ht' _ hu _ hv
      subst v
      rcases hv' with e|(e|⟨_,k|k⟩)
      · exact hw (Or.inl (e.trans h.1))
      · exact hw (Or.inr (by rw [← h.1]; exact e))
      · exact hw (Or.inl k.1)
      · exact hw' (Or.inl k.2)
  obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp he
  have hcov (x : V) : Near G x p ∨ Near G x q ∨
      (x = a ∧ (p = b ∨ q = b)) ∨ (x = b ∧ (p = a ∨ q = a)) := by
    obtain ⟨y,hy,hn⟩ := hc x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [K,Near, SimpleGraph.sup_adj,SimpleGraph.fromRel_adj] at hn ⊢
    grind
  obtain ⟨c,hp,hq⟩ := no_pair (G := G) (by omega) p q
  refine ⟨p,q,c,hne,hp,hq,fun x hx => ?_⟩
  have h1 := hcov x
  have h2 := hcov c
  unfold Near at *
  grind

end VizingCartesianDominationSystems
