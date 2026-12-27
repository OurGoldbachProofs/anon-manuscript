import Mathlib
import DiagonalRamseyBookDescent.DrbSmallBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

def smallPaint (w : ℕ → ℕ) (x y : ℕ) : Bool :=
  (w (max x y)).testBit (min x y)

theorem smallPaintSym (w : ℕ → ℕ) : smallSym (smallPaint w) := by
  intro x y
  simp only [smallPaint, max_comm x y, min_comm x y]

def smallMask (w : ℕ → ℕ) (d : Bool) (n : ℕ) :=
  if d then w n else w n ^^^ (2 ^ n - 1)

theorem smallMaskTrue (w : ℕ → ℕ) (d : Bool) {i n : ℕ} (hi : i < n)
    (h : smallPaint w n i = d) : (smallMask w d n).testBit i = true := by
  simp only [smallPaint, max_eq_left hi.le, min_eq_right hi.le] at h
  cases d <;> simp [smallMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, h]

/-- Exclude a clique of size k+1 in the set of bits of m strictly below position n. -/
def smallSearch (w : ℕ → ℕ) (d : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, m => m == 0
  | n + 1, k, m =>
    if m == 0 then true
    else if k == 0 then false
    else
      let lower := m % 2^n
      smallSearch w d n k lower &&
        (Nat.ble m (2^n - 1) || smallSearch w d n (k - 1) (lower &&& smallMask w d n))

theorem smallSearchSound (w : ℕ → ℕ) (d : Bool) (n k m : ℕ) (t : Finset ℕ)
    (hs : smallSearch w d n k m = true)
    (ht : ∀ i ∈ t, i < n ∧ m.testBit i = true)
    (hc : t.card = k + 1)
    (he : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → smallPaint w x y = d) : False := by
  induction n generalizing k m t with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show t.card > 0 by omega)
    exact Nat.not_lt_zero i (ht i hi).1
  | succ n ih =>
    have mpos : m ≠ 0 := by
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show t.card > 0 by omega)
      have := (ht i hi).2
      rintro rfl
      simp at this
    cases k with
    | zero => simp [smallSearch, mpos] at hs
    | succ k =>
      simp only [smallSearch, beq_iff_eq, mpos, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, Nat.ble_eq] at hs
      have lower (i : ℕ) (hi : i ∈ t) (hne : i ≠ n) :
          i < n ∧ (m % 2^n).testBit i = true := by
        have ilt : i < n := by have := (ht i hi).1; omega
        exact ⟨ilt, by simp [Nat.testBit_mod_two_pow, ilt, (ht i hi).2]⟩
      by_cases hn : n ∈ t
      · have hhi : ¬m ≤ 2^n - 1 := by
          intro h
          have p : 0 < 2^n := by positivity
          have h' := Nat.testBit_eq_false_of_lt (show m < 2^n by omega)
          rw [(ht n hn).2] at h'
          contradiction
        refine ih k _ (t.erase n) (hs.2.resolve_left hhi) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hx
          obtain ⟨hlt,hbit⟩ := lower x hi hne
          refine ⟨hlt, ?_⟩
          rw [Nat.testBit_and, hbit, smallMaskTrue w d hlt (he _ hn _ hi hne.symm)]
          rfl
        · rw [Finset.card_erase_of_mem hn, hc]
          rfl
        exact fun x hx y hy => he x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
      exact ih _ _ t hs.1 (fun x hx => lower x hx (by rintro rfl; contradiction)) hc he

theorem smallSearchNoClique (w : ℕ → ℕ) {d : Bool} {n k : ℕ}
    (hs : smallSearch w d n k (2^n - 1) = true) :
    ¬smallClique (smallPaint w) d (Finset.range n) (k + 1) := by
  rintro ⟨t,ht,hc,he⟩
  refine smallSearchSound w d n k _ t hs ?_ hc he
  intro x hx
  have h := Finset.mem_range.mp (ht hx)
  exact ⟨h, by simp [Nat.testBit_two_pow_sub_one, h]⟩

def smallCycle (n d : ℕ) (i : ℕ) : ℕ := d >>> (n - i)

theorem smallCycleRule {n d i j : ℕ} (hi : i < n) (hj : j < n) :
    smallPaint (smallCycle n d) i j = d.testBit (n - (max i j - min i j)) := by
  unfold smallPaint smallCycle
  rw [Nat.testBit_shiftRight]
  congr 1
  omega

theorem smallCycleShift {n d i j a : ℕ} (hi : i + a < n) (hj : j + a < n) :
    smallPaint (smallCycle n d) (i + a) (j + a) = smallPaint (smallCycle n d) i j := by
  rw [smallCycleRule hi hj, smallCycleRule (by omega : i < n) (by omega : j < n)]
  congr 1
  omega

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.smallPaintSym
#print axioms DiagonalRamseyBookDescent.smallMaskTrue
#print axioms DiagonalRamseyBookDescent.smallSearchSound
#print axioms DiagonalRamseyBookDescent.smallSearchNoClique
#print axioms DiagonalRamseyBookDescent.smallCycleRule
#print axioms DiagonalRamseyBookDescent.smallCycleShift
