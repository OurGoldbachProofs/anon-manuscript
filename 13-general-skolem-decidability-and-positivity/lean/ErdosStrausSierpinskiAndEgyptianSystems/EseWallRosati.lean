module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallJacobi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- A reduced two-term equation supplies a product dividing the denominator
and a sum divisible by the numerator. -/
theorem extract {e x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : e.Coprime x) (h : e * y * z = x * (y + z)) :
    ∃ a b c d : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ x = a * b * d ∧ a + b = c * e := by
  obtain ⟨a, b, hab, hay, hbz⟩ := Nat.exists_coprime y z
  have hg := Nat.gcd_pos_of_pos_left z hy
  have hb : 0 < b := Nat.pos_of_mul_pos_right (hbz ▸ hz)
  have H : e * (a * b) * y.gcd z = x * (a + b) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = e * (a * y.gcd z) * (b * y.gcd z) := by ring
      _ = x * (a * y.gcd z + b * y.gcd z) := by rw [← hay, ← hbz, h]
      _ = _ := by ring
  have hc' : (a * b).Coprime (a + b) :=
    (Nat.coprime_self_add_right.mpr hab).mul_left (Nat.coprime_add_self_right.mpr hab.symm)
  have habx : a * b ∣ x := by
    apply hc'.dvd_of_dvd_mul_right
    rw [← H]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : e ∣ a + b := by
    apply hc.dvd_of_dvd_mul_left
    rw [← H]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨d, hd⟩ := habx
  obtain ⟨c, hc⟩ := he
  have hpos : 0 < a + b := by omega
  exact ⟨a, b, c, d, hb, Nat.pos_of_mul_pos_left (hc ▸ hpos),
    Nat.pos_of_mul_pos_left (hd ▸ hx), hd, hc.trans (mul_comm _ _)⟩

/-- The first Rosati system cannot have square parameter, even without
pairwise coprimality of its parameters. -/
theorem rosati_one {a b c d t e : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hu : 4 * a * b * d = t ^ 2 * e + 1)
    (hv : a + b = c * e) : False := by
  have he : 0 < e := Nat.pos_of_mul_pos_left (hv ▸ (by omega : 0 < a + b))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by positivity : 0 < 4 * b * c * (d * e))
  apply obstruction (t := t * e) (e := e) hb (Nat.mul_pos hd he) hm.symm
  apply Nat.add_right_cancel (m := e)
  calc
    _ = (t ^ 2 * e + 1) * e + 4 * b ^ 2 * d * e := by ring
    _ = 4 * b * (a + b) * d * e := by rw [← hu]; ring
    _ = (4 * b * c * (d * e)) * e := by rw [hv]; ring
    _ = _ := by rw [hm]; ring

/-- The second Rosati system yields the same Jacobi contradiction. -/
theorem rosati_two {a b c d t e : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hu : 4 * a * b * d = t ^ 2 + e)
    (hv : a + b = c * e) : False := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by positivity : 0 < 4 * b * c * d)
  apply obstruction (t := t) (e := e) hb hd hm.symm
  apply Nat.add_right_cancel (m := e)
  calc
    _ = (t ^ 2 + e) + 4 * b ^ 2 * d := by ring
    _ = 4 * b * (a + b) * d := by rw [← hu]; ring
    _ = (4 * b * c * d) * e := by rw [hv]; ring
    _ = _ := by rw [hm]; ring

end Ese.Wall
