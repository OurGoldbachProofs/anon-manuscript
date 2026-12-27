import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

theorem map_raw (A : Matrix (Slots m) (Slots m) R) (φ : R →+* S) :
    φ (raw A) = raw (φ.mapMatrix A) := by
  simp only [raw, map_sum, map_mul, map_intCast, map_prod,
    RingHom.mapMatrix_apply, Matrix.map_apply]

def universal (m : ℕ) : Matrix (Slots m) (Slots m) (MvPolynomial (Slots m × Slots m) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (i,j) - MvPolynomial.X (j,i)

theorem universal_alt : Alternating (universal m) := by
  constructor
  · intro i
    exact sub_self _
  · intro i j
    exact (neg_sub _ _).symm

theorem universal_map {A : Matrix (Slots m) (Slots m) R} (ha : Alternating A) :
    ∃ φ : MvPolynomial (Slots m × Slots m) ℤ →+* R, φ.mapMatrix (universal m) = A := by
  let q := Fintype.equivFin (Slots m)
  let w := fun z : Slots m × Slots m => if q z.1 < q z.2 then A z.1 z.2 else 0
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) w, ?_⟩
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, universal, Matrix.of_apply, map_sub,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  rcases lt_trichotomy (q i) (q j) with h|h|h
  · simp [w, h, not_lt.mpr h.le]
  · obtain rfl := q.injective h
    simp [w, ha.1]
  simp [w, h, not_lt.mpr h.le, ha.2 i j]

/-- Base change from the universal alternating matrix removes even the
integral-domain hypothesis from the square identity. -/
theorem raw_sq_all {A : Matrix (Slots m) (Slots m) R} (ha : Alternating A) :
    raw A ^ 2 = (2 ^ m * (m.factorial : R)) ^ 2 * A.det := by
  obtain ⟨φ,hφ⟩ := universal_map ha
  have h := congrArg φ (raw_sq (universal_alt (m := m)))
  simp only [map_pow, map_mul, map_raw, RingHom.map_det, hφ, map_natCast, map_ofNat] at h
  exact h

end Lec.Skew

