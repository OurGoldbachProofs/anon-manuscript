import TwistCompatibility.Elliptic.Redei.Sharp
import TwistCompatibility.Elliptic.Instances.Old

noncomputable section
namespace TwistCompatibility.Elliptic.Redei

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}

def splitSupport (p : ι → ℕ) : Prop :=
  (∀ i, p i % 8 = 1) ∧ ∀ i j, i ≠ j → symbol (star (p i)) (p j) = 0

theorem diagonal_form (hs : splitSupport p) (l : Label) (i j : ι) (z : Bit) :
    oddEntry p 1 l i z j = if i = j then z else 0 := by
  by_cases hij : i = j
  · subst j
    have hr : p i % 4 = 1 := by have := hs.1 i; omega
    have hm : minus (p i) = 0 := by simp [minus,hr]
    have hd : delta 1 l = 1 ∨ delta 1 l = -4 :=
      (show ∀ t, delta 1 t = 1 ∨ delta 1 t = -4 by decide) l
    have ht : symbol (-4) (p i) = 0 := by
      have ho : Odd (p i) := Nat.odd_iff.mpr (by omega)
      have h₄ : jacobiSym (-4) (p i) = 1 := by
        rw [show (-4:ℤ) = -1*2*2 by decide, jacobiSym.mul_left,jacobiSym.mul_left,
          jacobiSym.at_neg_one ho,jacobiSym.at_two ho,ZMod.χ₄_nat_eq_if_mod_four,
          ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hs.1 i,hr,Nat.odd_iff.mp ho]
      simp [symbol,h₄]
    have hz : (∑ k, if k = i then 0 else symbol (star (p k)) (p i)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      split
      · rfl
      · exact hs.2 k i (by assumption)
    rcases hd with h|h <;> simp [oddEntry,hz,qCol,qRow,hm,h,ht]
  simp [oddEntry,hij,Ne.symm hij,hs.2 i j hij]

theorem forced_bits (hs : splitSupport p) {l : Label} {z : ι → Bit}
    (hf : full p 1 l z) (i : ι) : z i = 1 := by
  by_contra hn
  have hz : z i = 0 := ((show ∀ t : Bit, t = 0 ∨ t = 1 by decide) _).resolve_right hn
  have hm : minus (p i) = 0 := by
    have := hs.1 i
    rw [minus,ite_eq_right (by omega)]
  have ht : two (p i) = 0 := by simp [two,hs.1 i]
  unfold full at hf
  split at hf
  · apply (full_iff _).mp hf |>.ne_zero i
    funext j
    cases j <;> simp [oddColumn,diagonal_form hs,hz,qRow,hm]
  · apply (full_iff _).mp hf |>.ne_zero (some i)
    funext j
    rcases j with _|_|j <;>
      simp [withFixed,extended,diagonal_form hs,hz,qRow,hm,ht]

theorem attainable_ones (hs : splitSupport p) (l : Label) (hd : delta 1 l = 1) :
    full p 1 l (fun _ => 1) := by
  rw [full,ite_eq_left hd,full_iff]
  let f := LinearMap.funLeft Bit Bit (@some ι)
  apply LinearIndependent.of_comp f
  let M : Matrix ι ι Bit := Matrix.of (f ∘ fun i => oddColumn p 1 l i 1)
  have he : M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact diagonal_form hs l i j 1
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := M) (by rw [he,Matrix.det_one];simp)

theorem split_criterion (hs : splitSupport p) (z : ι → Bit) :
    (∃ l, full p 1 l z) ↔ ∀ i, z i = 1 := by
  constructor
  · rintro ⟨l,hl⟩
    exact forced_bits hs hl
  intro he
  rw [show z = fun _ => 1 from funext he]
  exact ⟨0,attainable_ones hs 0 (by decide)⟩

end TwistCompatibility.Elliptic.Redei
