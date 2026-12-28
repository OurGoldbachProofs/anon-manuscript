module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallRosati

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- We keep the general positive numerator divisible by four. -/
def Representation (k n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * k * x * y * z = n * (x * y + x * z + y * z)

/-- If the original denominator is a square, one full divisible denominator
and two coprime denominators cannot occur. -/
theorem type_one {k n x y z t : ℕ} (hk : 0 < k) (hn : 0 < n) (hs : n = t ^ 2)
    (h : Representation k n x y z) (hx : n ∣ x) (hy : n.Coprime y)
    (hz : n.Coprime z) : False := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨hx, hy', hz', hh⟩ := h
  have hx' := Nat.pos_of_mul_pos_left hx
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (by positivity : 0 < 4 * k * x)
  have H : l * (y * z) = n * (x * (y + z)) := by
    apply Nat.eq_of_mul_eq_mul_left hn
    apply Nat.add_right_cancel (m := n * y * z)
    calc
      _ = n * ((l + 1) * y * z) := by ring
      _ = 4 * k * (n * x) * y * z := by rw [← hl]; ring
      _ = _ := by rw [hh]; ring
  have hd : n ∣ l := (hy.mul_right hz).dvd_of_dvd_mul_right ⟨_, H⟩
  obtain ⟨e, rfl⟩ := hd
  have hc : e.Coprime x := by
    have : (n * e).Coprime (n * e + 1) := Nat.coprime_self_add_right.mpr
      (Nat.coprime_one_right _)
    rw [← hl] at this
    exact (Nat.coprime_mul_iff_right.mp this.coprime_mul_left).2
  rw [mul_assoc] at H
  have he : e * y * z = x * (y + z) := by rw [mul_assoc]; exact Nat.eq_of_mul_eq_mul_left hn H
  obtain ⟨a, b, c, d, hb, hc', hd, hxab, hab⟩ := extract hx' hy' hz' hc he
  apply rosati_one (t := t) hb hc' (Nat.mul_pos hd hk) _ hab
  calc
    _ = 4 * k * x := by rw [hxab]; ring
    _ = _ := by rw [hl, hs]

/-- Two full divisible denominators and a third coprime denominator are
likewise excluded. -/
theorem type_two {k n x y z t : ℕ} (hk : 0 < k) (hn : 0 < n) (hs : n = t ^ 2)
    (h : Representation k n x y z) (hx : n.Coprime x)
    (hy : n ∣ y) (hz : n ∣ z) : False := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨hx', hy', hz', hh⟩ := h
  have hy := Nat.pos_of_mul_pos_left hy'
  have hz := Nat.pos_of_mul_pos_left hz'
  have H : 4 * k * x * (y * z) = x * (y + z) + n * (y * z) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn)
    calc
      _ = 4 * k * x * (n * y) * (n * z) := by ring
      _ = _ := by rw [hh]; ring
  have hle : n ≤ 4 * k * x := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
    rw [H]
    exact Nat.le_add_left _ _
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hle
  have hc : e.Coprime x := by
    apply Nat.coprime_of_dvd
    intro p hp hpe hpx
    have hd : p ∣ e + n := he ▸ dvd_mul_of_dvd_right hpx (4 * k)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hx ((Nat.dvd_add_right hpe).mp hd) hpx)
  rw [he, add_mul] at H
  have he' : e * y * z = x * (y + z) := by rw [mul_assoc]; exact Nat.add_right_cancel H
  obtain ⟨a, b, c, d, hb, hc', hd, hxab, hab⟩ := extract hx' hy hz hc he'
  apply rosati_two (t := t) hb hc' (Nat.mul_pos hd hk) _ hab
  calc
    _ = 4 * k * x := by rw [hxab]; ring
    _ = _ := by rw [he, hs, add_comm]

end Ese.Wall
