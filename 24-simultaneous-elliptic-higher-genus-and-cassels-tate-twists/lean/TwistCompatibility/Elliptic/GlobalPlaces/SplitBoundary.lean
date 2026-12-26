import TwistCompatibility.Elliptic.GlobalPlaces.Three

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Boundary (offset vec V localSpace adjoin Codes profile)
open TwistCompatibility.Elliptic.Dyadic (orderedIndex layer)

def finitePart (v : V) : V := ![v 0,v 1,v 2,v 3,v 4,v 5,0,0]

theorem finite_low (z : ℕ) (hz : z < 64) : finitePart (vec z) = vec z := by
  have hf : ∀ z : Fin 64, ∀ i, finitePart (vec z.val) i = vec z.val i := by decide +kernel
  exact funext (hf ⟨z,hz⟩)

theorem finite_real (v : V) (a b : F) :
    finitePart (v + realPart a b) = finitePart v := by
  ext i
  fin_cases i <;> simp [finitePart,realPart]

theorem finite_line (v : V) (o : Fin 2) (j : Label) :
    finitePart (v + vec (line o j)) = finitePart v := by
  have h : ∀ (o : Fin 2) (j : Label), ∃ a b, vec (line o j) = realPart a b := by decide +kernel
  obtain ⟨a,b,he⟩ := h o j
  rw [he,finite_real]

theorem decompose {z : ℕ} (hz : z < 64) (a b : F) (i : Fin 56) (o : Fin 2) (j : Label)
    (hv : vec z + realPart a b ∈ localSpace (entry (orderedIndex (i,o)) j)) :
    z ∈ layer i (Redei.unit j) ∧ (realPart a b = 0 ∨ realPart a b = vec (line o j)) := by
  let s := layer i (Redei.unit j)
  have hb : ∀ x ∈ s, x < 64 := (Boundary.dyadic_bounds i (Redei.unit j)
    ((by decide : ∀ u, Redei.unit u ∈ Boundary.units) j)).1
  have hline : 64 ≤ line o j := by unfold line; split <;> omega
  have hw : s.contains (line o j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    exact (hb _ (List.contains_iff_mem.mp hm)).not_ge hline
  have hc : Boundary.closed (entry (orderedIndex (i,o)) j) :=
    (Boundary.profile_space _ _ (List.getElem_mem _)).1
  change _ ∈ (localSpace _ : Set V) at hv
  rw [Boundary.localSpace_eq _ hc,entry_eq,Boundary.image_adjoin _ _ _ hw] at hv
  rcases hv with ⟨x,hx,he⟩|⟨_,⟨x,hx,rfl⟩,he⟩
  · have ht := congrArg finitePart he
    rw [finite_real,finite_low x (hb _ hx),finite_low z hz] at ht
    have h := Boundary.vec_inj (show x < 256 from (hb _ hx).trans (by decide))
      (show z < 256 by omega) ht
    subst x
    exact ⟨hx, Or.inl ((add_left_cancel (he.symm.trans (add_zero _).symm)))⟩
  have ht := congrArg finitePart he
  rw [finite_real,finite_line,finite_low x (hb _ hx),finite_low z hz] at ht
  have h := Boundary.vec_inj (show x < 256 from (hb _ hx).trans (by decide))
    (show z < 256 by omega) ht
  subst x
  exact ⟨hx,Or.inr (add_left_cancel he.symm)⟩

theorem boundary_iff (E : Normalized.Curve) {l : Label} {q : ℕ} (hq : q.Prime)
    (hr : q % 8 = Redei.qResidue l) (v : Restoration.X E.places.card) :
    Restoration.out E.core E.f v ∈ E.model.L (offset E.shift l) ↔
    localPair 2 (vector E v) ∈ localImage 2 (twist E (Redei.signed l q)*E.H)
      (twist E (Redei.signed l q)*E.K) ∧
    signPair (vector E v) ∈ Set.range (realMap (twist E (Redei.signed l q)*E.H)
      (twist E (Redei.signed l q)*E.K)) := by
  have he : orderedIndex (index E,orientation E) = E.profile := Dyadic.normalized E
  change _ ∈ localSpace (entry E.profile (offset E.shift l)) ↔ _
  rw [← he,out_eq,real_equiv E hq l,two_iff E hq hr]
  constructor
  · apply decompose _ _ _ _ _ _
    rw [localPair_two]
    exact DyadicPadic.pack_lt _ _
  rw [entry_eq]
  exact fun h => adjoining h.1 h.2

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
