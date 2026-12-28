module

public import SingmasterPascalAndErdosMoserSystems.SpmBinBoxes
public import SingmasterPascalAndErdosMoserSystems.SpmBinPowers
public import SingmasterPascalAndErdosMoserSystems.SpmBinMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem prefix_count {s : Finset (ℕ × ℕ)} {t b : ℕ} (ht : 1 < t) (hb : 0 < b)
    (hs : s ⊆ leftFiber t) (hk : ∀ x ∈ s, b * x.2 ≤ Nat.log 2 t) :
    s.card ≤ Nat.log 2 t / b := by
  rw [← Finset.card_range (Nat.log 2 t / b)]
  apply Finset.card_le_card_of_injOn (fun x => x.2 - 1)
  · intro x hx
    have := left_bounds ht (hs hx)
    have a := (Nat.le_div_iff_mul_le hb).mpr ((mul_comm _ _).trans_le (hk x hx))
    exact Finset.mem_range.mpr (show x.2 - 1 < Nat.log 2 t / b by omega)
  · intro x hx y hy h
    have := left_bounds ht (hs hx)
    have := left_bounds ht (hs hy)
    exact same_column ht (hs hx) (hs hy) (by dsimp at h; omega)

/-- Outside the short prefix, both cell indices have the same upper bound
when the row width is 2^b times the column width. -/
theorem tail_count {s : Finset (ℕ × ℕ)} {t b v : ℕ} (ht : 1 < t) (hv : 0 < v)
    (hs : s ⊆ leftFiber t) (hk : ∀ x ∈ s, Nat.log 2 t < b * x.2) :
    s.card ≤ 2 ^ b * v * v + (Nat.log 2 t / v + Nat.log 2 t / v + 1) := by
  apply box_bound ht (by positivity) hv hs
  · intro x hx
    rw [← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have e := Nat.div_le_div_right (c := 2 ^ b) (row_window ht (hs hx) (hk x hx)).le
    rw [Nat.mul_div_cancel_left _ (by positivity : 0 < (2 : ℕ) ^ b)] at e
    exact e.trans (left_log ht (hs hx))
  · exact fun _ hx => Nat.div_le_div_right (left_log ht (hs hx))

theorem N_window {t b v : ℕ} (ht : 1 < t) (hb : 0 < b) (hv : 0 < v) :
    N t ≤ 2 * (Nat.log 2 t / b + (2 ^ b * v * v +
      (Nat.log 2 t / v + Nat.log 2 t / v + 1))) := by
  apply (N_le_twice_left ht).trans
  apply Nat.mul_le_mul_left
  rw [← Finset.card_filter_add_card_filter_not (s := leftFiber t)
    (fun x => b * x.2 ≤ Nat.log 2 t)]
  apply Nat.add_le_add
  · exact prefix_count ht hb (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2)
  · exact tail_count ht hv (Finset.filter_subset _ _)
      (fun _ hx => lt_of_not_ge (Finset.mem_filter.mp hx).2)

end Spm
