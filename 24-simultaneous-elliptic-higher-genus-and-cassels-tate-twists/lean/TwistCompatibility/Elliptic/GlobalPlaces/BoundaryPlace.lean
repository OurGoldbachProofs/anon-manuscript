import TwistCompatibility.Elliptic.GlobalPlaces.DyadicPlace

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Boundary (offset vec V localSpace adjoin Codes profile)
open TwistCompatibility.Elliptic.Dyadic (orderedIndex layer)

def realPart (a b : F) : V := ![0,0,0,0,0,0,a,b]

def line (o : Fin 2) (j : Label) := if j.val < 4 then 128 else 64+128*o.val

def entry (i : Fin 112) (j : Label) : Codes :=
  (profile i.val)[j.val]'(by rw [Boundary.profile_length];exact j.isLt)

theorem entry_eq (i : Fin 56) (o : Fin 2) (j : Label) :
    entry (orderedIndex (i,o)) j = adjoin (line o j) (layer i (Redei.unit j)) := by
  apply Option.some.inj
  unfold entry
  rw [← List.getElem?_eq_getElem,Dyadic.lines]
  fin_cases j <;> rfl

theorem adjoining {s : Codes} {w z : ℕ} {r : V} (hz : z ∈ s)
    (hr : r = 0 ∨ r = vec w) : vec z + r ∈ localSpace (adjoin w s) := by
  have hv : vec z ∈ Boundary.imageSet s := ⟨z,hz,rfl⟩
  by_cases hw : s.contains w = true
  · simp only [adjoin,hw,↓reduceIte]
    refine Submodule.add_mem _ (Submodule.subset_span hv) ?_
    rcases hr with rfl|rfl
    · exact Submodule.zero_mem _
    exact Submodule.subset_span (show vec w ∈ Boundary.imageSet s from
      ⟨w,List.contains_iff_mem.mp hw,rfl⟩)
  apply Submodule.subset_span
  rw [Boundary.image_adjoin w s _ (Bool.eq_false_iff.mpr hw)]
  rcases hr with rfl|rfl
  · rw [add_zero]
    exact Or.inl hv
  exact Or.inr ⟨_,hv,rfl⟩

theorem sign_lines (a b : F) :
    (realTest 1 a b = 0 ↔ realPart a b = 0 ∨ realPart a b = vec 128) ∧
    (realTest 2 a b = 0 ↔ realPart a b = 0 ∨ realPart a b = vec 64) ∧
    (realTest 3 a b = 0 ↔ realPart a b = 0 ∨ realPart a b = vec 192) := by
  revert a b
  decide +kernel

variable (E : Normalized.Curve) {l : Label} {q : ℕ}

def orientation : Fin 2 := if E.H < E.K then 1 else 0

theorem real_equiv (hq : q.Prime) (l : Label) (x : Pair) :
    signPair x ∈ Set.range (realMap (twist E (Redei.signed l q)*E.H)
      (twist E (Redei.signed l q)*E.K)) ↔
    realPart (signBit x.1) (signBit x.2) = 0 ∨
    realPart (signBit x.1) (signBit x.2) = vec (line (orientation E) (offset E.shift l)) := by
  let d := twist E (Redei.signed l q)
  rw [signPair,real_iff (twist_distinct E (signed_ne hq l))]
  change realTest (realRow (d*E.H) (d*E.K)) _ _ = 0 ↔ _
  obtain ⟨h₁,h₂,h₃⟩ := sign_lines (signBit x.1) (signBit x.2)
  have hh : 0 < (E.H:ℤ) := by have := E.Hpos; omega
  have hk : 0 < (E.K:ℤ) := by have := E.Kpos; omega
  have hs : 0 < d ↔ (offset E.shift l).val < 4 := sign_product E hq l
  rcases lt_or_gt_of_ne (show d ≠ 0 from twist_ne E (signed_ne hq l)) with hn|hp
  · rw [line,ite_eq_right (mt hs.mpr hn.not_gt)]
    have ht : ¬ 0 < d * E.H := (mul_neg_of_neg_of_pos hn hh).not_gt
    by_cases he : E.H < E.K
    · have hk' := mul_lt_mul_of_neg_left (Int.ofNat_lt.mpr he) hn
      rw [orientation,ite_eq_left he]
      simpa [realRow,ht,hk'.not_gt] using h₃
    have hk' := mul_lt_mul_of_neg_left (Int.ofNat_lt.mpr (lt_of_le_of_ne
      (le_of_not_gt he) E.distinct.symm)) hn
    rw [orientation,ite_eq_right he]
    simpa [realRow,ht,hk'] using h₂
  rw [line,ite_eq_left (hs.mp hp)]
  simpa [realRow,mul_pos hp hh,mul_pos hp hk] using h₁

theorem out_eq (v : Restoration.X E.places.card) :
    Restoration.out E.core E.f v = vec (localPair 2 (vector E v)) +
      realPart (signBit (vector E v).1) (signBit (vector E v).2) := by
  have ht : ∀ a b : DyadicPadic.Cl2, vec (DyadicPadic.pack a b) =
      ![a.2.1,a.2.2,a.1,b.2.1,b.2.2,b.1,0,0] := by
    intro a b
    funext i
    revert a b i
    decide +kernel
  rw [localPair_two,ht]
  simp only [vector,two,sign]
  ext i
  fin_cases i <;> simp [Restoration.out,Restoration.pack,realPart]

theorem boundary (hq : q.Prime) (hr : q % 8 = Redei.qResidue l)
    {v : Restoration.X E.places.card} (hm : Everywhere (twist E (Redei.signed l q)*E.H)
      (twist E (Redei.signed l q)*E.K) (vector E v)) :
    Restoration.out E.core E.f v ∈ E.model.L (offset E.shift l) := by
  have he : orderedIndex (index E,orientation E) = E.profile := Dyadic.normalized E
  change _ ∈ localSpace (entry E.profile (offset E.shift l))
  rw [← he,entry_eq,out_eq]
  exact adjoining ((two_iff E hq hr _).mp (hm.2 2)) ((real_equiv E hq l _).mp hm.1)

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
