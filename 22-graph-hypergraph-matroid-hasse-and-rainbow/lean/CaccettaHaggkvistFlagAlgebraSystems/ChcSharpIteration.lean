import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Balanced iterated substitution of directed (r+1)-cycles.
A vertex at depth k is a word of length k in an alphabet of size r+1.
The first unequal symbols decide the direction. -/

namespace Sharp

def Words (r : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (r + 1) × Words r k

instance wordsFintype (r : ℕ) : (k : ℕ) → Fintype (Words r k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    let _ := wordsFintype r k
    inferInstanceAs (Fintype (Fin (r + 1) × Words r k))

def fill (r : ℕ) : (k : ℕ) → Words r k
  | 0 => ()
  | k + 1 => (0, fill r k)

instance wordsNonempty (r k : ℕ) : Nonempty (Words r k) := ⟨fill r k⟩

theorem words_card (r k : ℕ) : Fintype.card (Words r k) = (r + 1) ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Fin (r + 1) × Words r k) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.pow_succ']

def tower (r : ℕ) : (k : ℕ) → Words r k → Words r k → Prop
  | 0 => fun _ _ => False
  | k + 1 => blowup (circ (r + 1) 1) (tower r k)

theorem tower_transitive (r k : ℕ) : VertexTransitive (tower r k) := by
  induction k with
  | zero =>
    change VertexTransitive (fun _ _ : Unit => False)
    exact fun x y => ⟨Equiv.refl _, Subsingleton.elim x y, fun _ _ => Iff.rfl⟩
  | succ k ih => exact blowup_transitive (circ_transitive (r + 1) 1) ih

theorem tower_oriented {r : ℕ} (hr : 2 ≤ r) (k : ℕ) : Oriented (tower r k) := by
  induction k with
  | zero => exact fun _ _ he => False.elim he
  | succ k ih => exact blowup_oriented (circ_oriented (n := r + 1) (d := 1) (by omega)) ih

theorem tower_no_short (r k : ℕ) : ¬ Short (tower r k) r := by
  induction k with
  | zero =>
    rintro ⟨j, hj, _, _, _, ha⟩
    exact ha 0 hj
  | succ k ih =>
    have hb : ¬ Short (circ (r + 1) 1) r := by
      intro h
      have := order_le_of_short h
      omega
    exact no_short_blowup hb ih

theorem tower_short_iff {r k s : ℕ} (hr : 0 < r) (hk : 0 < k) :
    Short (tower r k) s ↔ r + 1 ≤ s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · rintro ⟨t, ht, hl, f, hf, ha⟩
    by_contra h
    exact tower_no_short r (j + 1) ⟨t, ht, by omega, f, hf, ha⟩
  · intro h
    have hb : Short (circ (r + 1) 1) s :=
      (circ_short_iff (by omega)).mpr (by simpa using h)
    exact blowup_short_iff.mpr (Or.inl hb)

theorem tower_no_triangle (k : ℕ) : ¬ Triangle (tower 3 k) :=
  fun h => tower_no_short 3 k (triangle_short h)

end Sharp

end Chc
