module

public import SingmasterPascalAndErdosMoserSystems.SpmBinGaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Cells with independent positive row and column widths. -/
def cell (u v : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / u, x.2 / v)

def hasEarlier (t u v : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ y ∈ leftFiber t, y.2 < x.2 ∧ cell u v x = cell u v y

theorem same_bin {n m d : ℕ} (hd : 0 < d) (h : n / d = m / d) : n - m < d := by
  have a := Nat.lt_mul_div_succ n hd
  rw [h, mul_add, mul_one] at a
  have := Nat.mul_div_le m d
  omega

/-- Count all but the first column of each occupied cell. Each such point
permits a short displacement. The displacement already determines the point. -/
theorem short_gap_count {s : Finset (ℕ × ℕ)} {t u v : ℕ} (ht : 1 < t)
    (hu : 0 < u) (hv : 0 < v) (hs : s ⊆ leftFiber t)
    (h : ∀ x ∈ s, hasEarlier t u v x) : s.card ≤ u * v := by
  unfold hasEarlier at h
  choose! f hf hf' hc using h
  rw [← Finset.card_range u, ← Finset.card_range v, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => gap x (f x))
  · intro x hx
    have eq := hc x hx
    simp only [cell, Prod.mk.injEq] at eq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (same_bin hu eq.1.symm),
      Finset.mem_range.mpr (same_bin hv eq.2)⟩
  · intro x hx y hy e
    exact (gap_unique ht (hs hx) (hf x hx) (hs hy) (hf y hy)
      (hf' x hx) (hf' y hy) e).1

/-- While the column increases, the row decreases. Thus a single integer
can distinguish occupied cells in a rectangle of cell indices. -/
def cellRank (u v r : ℕ) (x : ℕ × ℕ) := x.2 / v + (r - x.1 / u)

theorem same_cellRank {t u v r : ℕ} (ht : 1 < t) {x y : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hy : y ∈ leftFiber t) (h : y.2 < x.2) (hr : y.1 / u ≤ r)
    (he : cellRank u v r x = cellRank u v r y) : hasEarlier t u v x := by
  have a := Nat.div_le_div_right (c := u) (row_antitone ht hy hx h).le
  have b := Nat.div_le_div_right (c := v) h.le
  unfold cellRank at he
  exact ⟨y,hy,h, Prod.ext (show x.1 / u = y.1 / u by omega)
    (show x.2 / v = y.2 / v by omega)⟩

theorem first_cell_count {s : Finset (ℕ × ℕ)} {t u v r c : ℕ} (ht : 1 < t)
    (hs : s ⊆ leftFiber t) (hr : ∀ x ∈ s, x.1 / u ≤ r) (hc : ∀ x ∈ s, x.2 / v ≤ c)
    (h : ∀ x ∈ s, ¬ hasEarlier t u v x) : s.card ≤ r + c + 1 := by
  rw [← Finset.card_range (r + c + 1)]
  apply Finset.card_le_card_of_injOn (cellRank u v r)
  · intro x hx
    apply Finset.mem_range.mpr
    unfold cellRank
    exact Nat.lt_succ_of_le (by
      rw [add_comm r c]
      exact Nat.add_le_add (hc x hx) (Nat.sub_le _ _))
  · intro x hx y hy he
    rcases lt_trichotomy y.2 x.2 with e | e | e
    · exact False.elim (h x hx (same_cellRank ht (hs hx) (hs hy) e (hr y hy) he))
    · exact same_column ht (hs hx) (hs hy) e.symm
    · exact False.elim (h y hy (same_cellRank ht (hs hy) (hs hx) e (hr x hx) he.symm))

theorem box_bound {s : Finset (ℕ × ℕ)} {t u v r c : ℕ} (ht : 1 < t)
    (hu : 0 < u) (hv : 0 < v) (hs : s ⊆ leftFiber t)
    (hr : ∀ x ∈ s, x.1 / u ≤ r) (hc : ∀ x ∈ s, x.2 / v ≤ c) :
    s.card ≤ u * v + (r + c + 1) := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := s) (hasEarlier t u v)]
  apply Nat.add_le_add
  · exact short_gap_count ht hu hv (fun _ hx => hs (Finset.mem_filter.mp hx).1)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  · exact first_cell_count ht (fun _ hx => hs (Finset.mem_filter.mp hx).1)
      (fun x hx => hr x (Finset.mem_filter.mp hx).1)
      (fun x hx => hc x (Finset.mem_filter.mp hx).1)
      (fun _ hx => (Finset.mem_filter.mp hx).2)

end Spm
