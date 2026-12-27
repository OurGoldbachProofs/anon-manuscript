import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpMinimal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem simplicialSquare (h : MinThree G) (x : V)
    (cl : ∀ y z, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z) :
    HasCycle G 4 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp (h.2 x)
  simp only [memNbr, Finset.mem_univ, true_and] at ha hb hc
  exact square ha (cl a b ha hb ab) (cl b c hb hc bc) hc.symm hb.ne ac

theorem twinSquare (h : MinThree G) {x y : V} (ne : x ≠ y)
    (dom : ∀ z, z ≠ y → G.Adj x z → G.Adj y z) : HasCycle G 4 := by
  classical
  let s := nbr G Finset.univ x
  have a : 3 ≤ s.card := h.2 x
  have b : s ⊆ insert y (s.erase y) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_erase]
    tauto
  have := (Finset.card_le_card b).trans (Finset.card_insert_le _ _)
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase y).card)
  obtain ⟨uy,us⟩ := Finset.mem_erase.mp hu
  obtain ⟨vy,vs⟩ := Finset.mem_erase.mp hv
  have xu := ((memNbr G _ x u).mp us).2
  have xv := ((memNbr G _ x v).mp vs).2
  exact square xu (dom u uy xu).symm (dom v vy xv) xv.symm ne uv

theorem eliminationSquare (h : MinThree G) (rank : V → ℕ) (hi : Function.Injective rank)
    (elim : ∀ x y z, rank x < rank y → rank x < rank z →
      G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z) :
    HasCycle G 4 := by
  let : Nonempty V := h.1
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ rank Finset.univ_nonempty
  apply simplicialSquare G h x
  intro y z hy hz
  exact elim x y z (lt_of_le_of_ne (hx y (Finset.mem_univ _)) (hi.ne hy.ne))
    (lt_of_le_of_ne (hx z (Finset.mem_univ _)) (hi.ne hz.ne)) hy hz

theorem splitSquareForced (h : MinThree G) (K : Set V)
    (cl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (stable : ∀ x ∉ K, ∀ y ∉ K, ¬ G.Adj x y) : HasCycle G 4 := by
  by_cases allK : ∀ x, x ∈ K
  · obtain ⟨x⟩ := h.1
    exact simplicialSquare G h x (fun y z _ _ => cl y (allK y) z (allK z))
  push Not at allK
  obtain ⟨x,hx⟩ := allK
  have a (y : V) (e : G.Adj x y) : y ∈ K := by
    by_contra hn
    exact stable _ hx _ hn e
  exact simplicialSquare G h x (fun y z hy hz => cl y (a y hy) z (a z hz))

omit [Fintype V] in
theorem threeHighExample :
    ∃ F : SimpleGraph (Fin 7), MinThree F ∧
    (∀ H : SimpleGraph (Fin 7), H < F → ¬ MinThree H) ∧
    ∃ x ∈ low F, (nbr F (high F) x).card = 3 := by
  classical
  let F : SimpleGraph (Fin 7) := {
    Adj := fun x y => (x.val < 3 ↔ 3 ≤ y.val)
    symm := ⟨by intro x y he; omega⟩
    loopless := ⟨by intro x; omega⟩ }
  let t := Finset.univ.filter (fun x : Fin 7 => x.val < 3)
  have d (x : Fin 7) : (nbr F Finset.univ x).card = if x.val < 3 then 4 else 3 := by
    have e : nbr F Finset.univ x = if x.val < 3 then tᶜ else t := by
      ext y
      split <;> simp [memNbr,t,F] <;> omega
    rw [e]
    split <;> decide +kernel
  have h : MinThree F := ⟨inferInstance,fun x => by rw [d]; split <;> decide⟩
  have forced (H : SimpleGraph (Fin 7)) (hs : H ≤ F) (m : MinThree H) (x y : Fin 7)
      (hx : 3 ≤ x.val) (e : F.Adj x y) : H.Adj x y := by
    have sub : nbr H Finset.univ x ⊆ nbr F Finset.univ x := by
      intro z hz
      simp only [memNbr,Finset.mem_univ,true_and] at hz ⊢
      exact hs hz
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [d,ite_eq_right (by omega)]
      exact m.2 x)
    exact ((memNbr _ _ _ _).mp (eq.symm ▸ (show y ∈ nbr F Finset.univ x from
      (memNbr _ _ _ _).mpr ⟨Finset.mem_univ _, e⟩))).2
  refine ⟨F,h,?_,3,(memLow _ _).mpr (d 3),?_⟩
  · intro H he m
    apply he.not_ge
    rw [SimpleGraph.le_iff_adj]
    intro x y e
    by_cases hx : 3 ≤ x.val
    · exact forced H he.le m x y hx e
    · have hy : 3 ≤ y.val := by change x.val < 3 ↔ 3 ≤ y.val at e; omega
      exact (forced H he.le m y x hy e.symm).symm
  · have e : nbr F (high F) 3 = t := by
      ext y
      simp [memNbr,memHigh,F,t,d]
      grind
    rw [e]
    decide +kernel

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.simplicialSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.twinSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.eliminationSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.splitSquareForced
#print axioms ErdosGyarfasPowerOfTwoCycles.threeHighExample
