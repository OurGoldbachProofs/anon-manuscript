import CaccettaHaggkvistFlagAlgebraSystems.ChcIndTriangle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace IndTwo

variable {V : Type} {A : V → V → Prop} {r : ℕ}

theorem pair_return {v b : V} (h : 2 ≤ r) (e : A v b) (e' : A b v) :
    Short A r := by
  refine ⟨2,by decide,h,fun i => if i = 1 then b else v,rfl,?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact e
  · exact e'

theorem triple_return (h : 3 ≤ r) (ht : Triangle A) : Short A r := by
  obtain ⟨x,y,z,e1,e2,e3⟩ := ht
  refine ⟨3,by decide,h,fun i => if i = 1 then y else if i = 2 then z else x,rfl,?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3

theorem four_return {v b s c : V} (h : 4 ≤ r)
    (e1 : A v b) (e2 : A b s) (e3 : A s c) (e4 : A c v) : Short A r := by
  refine ⟨4,by decide,h,fun i => if i = 1 then b else if i = 2 then s
    else if i = 3 then c else v,rfl,?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem five_return {v b w s c : V} (h : 5 ≤ r)
    (e1 : A v b) (e2 : A b w) (e3 : A w s) (e4 : A s c) (e5 : A c v) :
    Short A r := by
  refine ⟨5,by decide,h,fun i => if i = 1 then b else if i = 2 then w
    else if i = 3 then s else if i = 4 then c else v,rfl,?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

variable [Fintype V]

theorem five_or_less [Nonempty V] (ha : alpha A ≤ 2) {d : ℕ}
    (hd : MinOut A d) (hp : 0 < d) (hr : 5 ≤ r) : Short A r := by
  classical
  by_contra h
  have ho : Oriented A := fun _ _ e e' => h (pair_return (by omega) e e')
  have ht : ¬ Triangle A := fun e => h (triple_return (by omega) e)
  obtain ⟨v,s,hvs,hn,hs,he⟩ := base_data ho ht ha hd hp
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (hp.trans_le (hd v))
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (hp.trans_le (hd s))
  have eb := mem_out.mp hb
  have ec := mem_out.mp hc
  obtain ⟨w,hw,ew⟩ := he b eb
  by_cases hw' : w = s
  · subst w
    exact h (four_return (by omega) eb ew ec (hs c ec))
  let S := Finset.univ.filter (CSS.gap A v)
  have hS : Clique A S := clique_of_common_nonadjacent ha v fun _ h' => (Finset.mem_filter.mp h').2
  have ews := (hS w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩) s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvs⟩) hw').resolve_right (hn w hw)
  exact h (five_return hr eb ew ews ec (hs c ec))

end IndTwo

end Chc
