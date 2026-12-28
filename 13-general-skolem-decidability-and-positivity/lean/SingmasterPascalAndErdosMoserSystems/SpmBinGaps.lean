module

public import SingmasterPascalAndErdosMoserSystems.SpmBinChain
public import SingmasterPascalAndErdosMoserSystems.SpmBinRatio

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Absolute coordinate differences for motion towards the first column. -/
def gap (x y : ℕ × ℕ) := (y.1 - x.1, x.2 - y.2)

/-- The same displacement cannot link two pairs in increasing starting columns:
the two shifted entries would be strictly ordered. -/
theorem gap_conflict {t : ℕ} (ht : 1 < t) {x x' y y' : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hx' : x' ∈ leftFiber t)
    (hy : y ∈ leftFiber t) (hy' : y' ∈ leftFiber t)
    (h0 : x'.2 < x.2) (h1 : y'.2 < y.2) (hg : gap x x' = gap y y')
    (h : x.2 < y.2) : False := by
  have rx := row_antitone ht hx' hx h0
  have ry := row_antitone ht hy' hy h1
  have r := row_antitone ht hx hy h
  have by' := left_bounds ht hy
  simp only [gap, Prod.mk.injEq] at hg
  let d := x'.1 - x.1
  let e := x.2 - x'.2 - 1
  have a := shift_rows r.le h (by omega)
    ((((mem_leftFiber ht).mp hx).1.trans ((mem_leftFiber ht).mp hy).1.symm).le) d
  have xn : x.1 + d = x'.1 := by unfold d; omega
  have yn : y.1 + d = y'.1 := by unfold d; omega
  have xk : x'.2 + e + 1 = x.2 := by unfold e; omega
  have yk : y'.2 + e + 1 = y.2 := by unfold e; omega
  rw [xn, yn, ← xk, ← yk] at a
  have b := shift_columns (show y'.1 ≤ x'.1 by omega)
    (show x'.2 < y'.2 by omega) (by omega) a
  exact b.ne (((mem_leftFiber ht).mp hx').1.trans ((mem_leftFiber ht).mp hy').1.symm)

theorem gap_unique {t : ℕ} (ht : 1 < t) {x x' y y' : ℕ × ℕ}
    (hx : x ∈ leftFiber t) (hx' : x' ∈ leftFiber t)
    (hy : y ∈ leftFiber t) (hy' : y' ∈ leftFiber t)
    (h0 : x'.2 < x.2) (h1 : y'.2 < y.2) (hg : gap x x' = gap y y') :
    x = y ∧ x' = y' := by
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact False.elim (gap_conflict ht hx hx' hy hy' h0 h1 hg h)
  · simp only [gap, Prod.mk.injEq] at hg
    exact ⟨same_column ht hx hy h, same_column ht hx' hy' (by omega)⟩
  · exact False.elim (gap_conflict ht hy hy' hx hx' h1 h0 hg.symm h)

end Spm
