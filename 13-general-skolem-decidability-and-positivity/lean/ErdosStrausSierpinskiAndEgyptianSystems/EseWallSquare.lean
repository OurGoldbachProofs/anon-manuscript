module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {k n x y z t : ℕ}

theorem Representation.rotate (h : Representation k n x y z) :
    Representation k n y z x := by
  refine ⟨h.2.1, h.2.2.1, h.1, ?_⟩
  calc
    _ = 4 * k * x * y * z := by ring
    _ = _ := by rw [h.2.2.2]; ring

theorem all_coprime (h : Representation k n x y z) (hx : n.Coprime x)
    (hy : n.Coprime y) (hz : n.Coprime z) : n ∣ 4 * k :=
  hx.dvd_of_dvd_mul_right (hy.dvd_of_dvd_mul_right (hz.dvd_of_dvd_mul_right ⟨_, h.2.2.2⟩))

theorem all_divisible (hk : 0 < k) (hn : 0 < n) (h : Representation k n x y z)
    (hx : n ∣ x) (hy : n ∣ y) (hz : n ∣ z) : False := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨hx, hy, hz, he⟩ := h
  have hx' := Nat.pos_of_mul_pos_left hx
  have hy' := Nat.pos_of_mul_pos_left hy
  have hz' := Nat.pos_of_mul_pos_left hz
  have H : 4 * k * x * y * z = x * y + x * z + y * z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < n ^ 3)
    calc
      _ = 4 * k * (n * x) * (n * y) * (n * z) := by ring
      _ = _ := by rw [he]; ring
  have h₁ := Nat.mul_le_mul_left (x * y) (show 1 ≤ z from hz')
  have h₂ := Nat.mul_le_mul_left (x * z) (show 1 ≤ y from hy')
  have h₃ := Nat.mul_le_mul_left (y * z) (show 1 ≤ x from hx')
  have h₄ := Nat.mul_le_mul_left (x * y * z) (show 1 ≤ k from hk)
  linarith only [h₁, h₂, h₃, h₄, H, (by positivity : 0 < x * y * z)]

/-- A square admits no such solution if each denominator is either a multiple of
the full square or a unit modulo it. Allowing intermediate divisors is essential. -/
theorem square (hk : 0 < k) (hn : 0 < n) (hs : n = t ^ 2) (hd : ¬ n ∣ 4 * k)
    (h : Representation k n x y z) (hx : n ∣ x ∨ n.Coprime x)
    (hy : n ∣ y ∨ n.Coprime y) (hz : n ∣ z ∨ n.Coprime z) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact all_divisible hk hn h hx hy hz
  · exact type_two hk hn hs h.rotate.rotate hz hx hy
  · exact type_two hk hn hs h.rotate hy hz hx
  · exact type_one hk hn hs h hx hy hz
  · exact type_two hk hn hs h hx hy hz
  · exact type_one hk hn hs h.rotate hy hz hx
  · exact type_one hk hn hs h.rotate.rotate hz hx hy
  · exact hd (all_coprime h hx hy hz)

/-- A nontrivial common factor is forced in at least one denominator. -/
theorem proper_factor (hk : 0 < k) (hn : 4 * k < n) (hs : n = t ^ 2)
    (h : Representation k n x y z) :
    ∃ w : ℕ, (w = x ∨ w = y ∨ w = z) ∧ ¬n ∣ w ∧ ¬n.Coprime w := by
  by_contra H
  have h' (w : ℕ) (hw : w = x ∨ w = y ∨ w = z) : n ∣ w ∨ n.Coprime w := by
    by_cases hd : n ∣ w
    · exact Or.inl hd
    · exact Or.inr (by_contradiction fun hu => H ⟨w, hw, hd, hu⟩)
  exact square hk (by omega) hs (fun hd => hn.not_ge (Nat.le_of_dvd (by positivity) hd)) h
    (h' x (Or.inl rfl)) (h' y (Or.inr (Or.inl rfl))) (h' z (Or.inr (Or.inr rfl)))

end Ese.Wall
