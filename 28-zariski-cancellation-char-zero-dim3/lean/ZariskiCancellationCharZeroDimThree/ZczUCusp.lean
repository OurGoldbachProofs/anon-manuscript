import ZariskiCancellationCharZeroDimThree.ZczUQuadratic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

/-- For the quadratic-cubic cusp, it suffices to check exactly the
first and third derivatives of y. -/
theorem cusp_rigid_two_tests {x y z t : A}
    (hD : IsLND D) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) (hz0 : D z = 0)
    (h2 : x ∣ D (D x)) (h1 : x ∣ D y) (h3 : x ∣ (D^[3]) y) :
    D x = 0 ∧ D y = 0 ∧ D t = 0 := by
  have hx0 : D x = 0 := by
    by_contra hn
    have hxo : HasLndOrder D x 1 :=
      ⟨hn, lnd_iterate_self_multiple hD hx (n := 2) (by decide) h2⟩
    obtain ⟨i, hi⟩ := exists_lndOrder hD hy
    obtain ⟨j, hj⟩ := exists_lndOrder hD ht
    have hzo : HasLndOrder D z 0 := ⟨hz, hz0⟩
    rcases cusp_quadratic_alternatives hD hxo hi hzo hj he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact cusp_top_not_dvd hD hxo hi h1
    · exact cusp_top_not_dvd hD hxo hi h3
  exact ⟨hx0, cusp_fixed_axis hD hx hy hz ht he hz0 hx0⟩

theorem cusp_rigid {x y z t : A}
    (hD : IsLND D) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) (hz0 : D z = 0)
    (h2 : x ∣ D (D x)) (hodd : ∀ n : ℕ, Odd n → x ∣ (D^[n]) y) :
    D x = 0 ∧ D y = 0 ∧ D t = 0 :=
  cusp_rigid_two_tests hD hx hy hz ht he hz0 h2
    (hodd 1 ⟨0, rfl⟩) (hodd 3 ⟨1, rfl⟩)

end ZariskiCancellationCharZeroDimThree
