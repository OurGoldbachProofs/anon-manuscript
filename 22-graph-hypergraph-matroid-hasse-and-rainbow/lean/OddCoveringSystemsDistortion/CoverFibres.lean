import Mathlib
import OddCoveringSystemsDistortion.CoverStage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

theorem split_range {u : ℕ} (hu : 0 < u) (v : ℕ) (f : ℕ → ℚ) :
    (∑ x ∈ Finset.range (u * v), f x) =
      ∑ x ∈ Finset.range u, ∑ y ∈ Finset.range v, f (x + u * y) := by
  rw [← Finset.sum_product' ]
  apply Finset.sum_bij' (fun x _ => (x % u, x / u)) (fun t _ => t.1 + u * t.2)
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, Nat.div_lt_iff_lt_mul hu]
    exact ⟨Nat.mod_lt _ hu, by rw [mul_comm]; exact Finset.mem_range.mp hx⟩
  · rintro ⟨x,y⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact (Nat.add_lt_add_right h.1 _).trans_le
      (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left u h.2)
  · exact fun x _ => Nat.mod_add_div _ _
  · rintro ⟨x,y⟩ h
    have hx := Finset.mem_range.mp (Finset.mem_product.mp h).1
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hu,
      Nat.div_eq_of_lt hx]
  · intro x _
    rw [Nat.mod_add_div]

theorem mean_split {u : ℕ} (hu : 0 < u) (v : ℕ) (f : ℕ → ℚ) :
    meanR (u * v) f = meanR u (fun x => meanR v (fun y => f (x + u * y))) := by
  simp only [meanR, split_range hu v, Nat.cast_mul, ← Finset.sum_div]
  ring

def mark (m a n : ℕ) : ℚ := bitR (decide (n % m = a % m))

theorem mark_bounds (m a n : ℕ) : 0 ≤ mark m a n ∧ mark m a n ≤ 1 := bit_bounds _

theorem mark_eq_one {m a n : ℕ} (h : Nat.ModEq m n a) : mark m a n = 1 := by
  have hn : n % m = a % m := h
  simp [mark, bitR, hn]

theorem mark_eq_zero {m a n : ℕ} (h : ¬Nat.ModEq m n a) : mark m a n = 0 := by
  have hn : n % m ≠ a % m := h
  simp [mark, bitR, hn]

theorem mark_down {m d a n : ℕ} (h : m ∣ d) : mark d a n ≤ mark m a n := by
  by_cases hn : Nat.ModEq d n a
  · rw [mark_eq_one hn, mark_eq_one (hn.of_dvd h)]
  · rw [mark_eq_zero hn]
    exact (mark_bounds _ _ _).1

theorem old_mod {m u : ℕ} (h : m ∣ u) (x y : ℕ) :
    Nat.ModEq m (x + u * y) x := by
  apply Nat.ModEq.of_dvd h
  exact Nat.add_mul_mod_self_left _ _ _

theorem mark_lift {m u : ℕ} (h : m ∣ u) (a x y : ℕ) :
    mark m a (x + u * y) = mark m a x := by
  have e : (x + u * y) % m = x % m := old_mod h _ _
  simp only [mark, e]

theorem mean_mark {b m u : ℕ} (hb : 0 < b) (hm : m ∣ b) (hc : Nat.Coprime m u)
    (a x : ℕ) : meanR b (fun y => mark m a (x + u * y)) ≤ 1 / (m : ℚ) := by
  have hp := Nat.pos_of_dvd_of_pos hm hb
  obtain ⟨v, rfl⟩ := hm
  have hv := Nat.pos_of_mul_pos_left hb
  rw [mean_split hp]
  have aux (i j : ℕ) :
      mark m a (x + u * (i + m * j)) = mark m a (x + u * i) := by
    rw [show x + u * (i + m * j) = x + u * i + m * (u * j) by ring,
        mark_lift (dvd_refl m)]
  simp_rw [aux, mean_const hv]
  rw [meanR]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases he : ∃ i < m, Nat.ModEq m (x + u * i) a
  · obtain ⟨i, hi, hit⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · exact (mark_bounds _ _ _).2
    · intro j hj hji
      apply mark_eq_zero
      intro hj'
      have h : j % m = i % m :=
        Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' x (hj'.trans hit.symm))
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj), Nat.mod_eq_of_lt hi] at h
      exact hji h
  · rw [Finset.sum_eq_zero (fun i hi =>
        mark_eq_zero (fun e => he ⟨i, Finset.mem_range.mp hi, e⟩))]
    exact zero_le_one

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.split_range
#print axioms OddCoveringSystemsDistortion.mean_split
#print axioms OddCoveringSystemsDistortion.mark_bounds
#print axioms OddCoveringSystemsDistortion.mark_eq_one
#print axioms OddCoveringSystemsDistortion.mark_eq_zero
#print axioms OddCoveringSystemsDistortion.mark_down
#print axioms OddCoveringSystemsDistortion.old_mod
#print axioms OddCoveringSystemsDistortion.mark_lift
#print axioms OddCoveringSystemsDistortion.mean_mark
