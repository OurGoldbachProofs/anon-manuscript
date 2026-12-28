module

public import SingmasterPascalAndErdosMoserSystems.SpmBinFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem same_column {t : ℕ} (ht : 1 < t) {x y : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hy : y ∈ leftFiber t) (e : x.2 = y.2) : x = y := by
  obtain ⟨a,b⟩ := (mem_leftFiber ht).mp hx
  obtain ⟨c,d⟩ := (mem_leftFiber ht).mp hy
  have := left_bounds ht hx
  rw [← e] at c
  exact Prod.ext (row_unique (by omega) (by omega) (by omega) (a.trans c.symm)) e

/-- In the left half, an increase of column forces a strict decrease of row.
This order constraint will permit a one-dimensional count of occupied boxes. -/
theorem row_antitone {t : ℕ} (ht : 1 < t) {x y : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hy : y ∈ leftFiber t) (e : x.2 < y.2) : y.1 < x.1 := by
  obtain ⟨a,_⟩ := (mem_leftFiber ht).mp hx
  obtain ⟨c,d⟩ := (mem_leftFiber ht).mp hy
  by_contra! le
  have := lt_of_le_of_lt (Nat.choose_le_choose _ le) (column_lt e d)
  exact this.ne (a.trans c.symm)

theorem same_row {t : ℕ} (ht : 1 < t) {x y : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hy : y ∈ leftFiber t) (e : x.1 = y.1) : x = y := by
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact False.elim ((row_antitone ht hx hy h).ne e.symm)
  · exact same_column ht hx hy h
  · exact False.elim ((row_antitone ht hy hx h).ne e)

end Spm
