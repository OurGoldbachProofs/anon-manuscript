module
public import LehmerHedgehogAndHankelSystems.LhhHankelBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset PowerSeries

variable {R : Type*} [CommRing R]

/-- Changing the last coefficient of a leading Hankel minor by x
changes the determinant by x times the preceding leading minor. -/
theorem hankel_last_change (f : PowerSeries R) (n : ℕ) (x : R) :
    (hankel (n+1) (f + C x * X^(2*(n+1)))).det - (hankel (n+1) f).det =
      x * (hankel n f).det := by
  let g := f + C x * X^(2*(n+1))
  let L := Fin.last (n+1)
  have hv : L.val = n+1 := rfl
  have hr (i : Fin (n+1)) (j : Fin (n+2)) :
      hankel (n+1) g i.castSucc j = hankel (n+1) f i.castSucc j := by
    change coeff (i.val + j.val) (f + C x * X^(2*(n+1))) = coeff (i.val + j.val) f
    rw [map_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]
  have hs (j : Fin (n+2)) : (hankel (n+1) g).submatrix L.succAbove j.succAbove =
      (hankel (n+1) f).submatrix L.succAbove j.succAbove := by
    unfold L
    rw [Fin.succAbove_last]
    ext i k
    exact hr i _
  change (hankel (n+1) g).det - (hankel (n+1) f).det = _
  rw [Matrix.det_succ_row _ L, Matrix.det_succ_row (hankel (n+1) f) L, ← sum_sub_distrib,
    sum_eq_single_of_mem L (mem_univ L)]
  · have he : (hankel (n+1) f).submatrix L.succAbove L.succAbove = hankel n f := by
      unfold L
      rw [Fin.succAbove_last]
      rfl
    have ha : hankel (n+1) g L L = hankel (n+1) f L L + x := by
      change coeff (L.val + L.val) (f + C x * X^(2*(n+1))) = coeff (L.val + L.val) f + x
      rw [map_add, coeff_C_mul_X_pow, ite_eq_left (by omega)]
    rw [hs, he, ha, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
    ring
  · intro j _ hj
    have hj' : j.val < n+1 := by
      by_contra h
      exact hj (Fin.eq_last_of_not_lt h)
    have ha : hankel (n+1) g L j = hankel (n+1) f L j := by
      change coeff (L.val + j.val) (f + C x * X^(2*(n+1))) = coeff (L.val + j.val) f
      rw [map_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]
    rw [hs, ha, sub_self]

/-- Start with arbitrary higher coefficients and adjust only the new
even index at each stage. -/
noncomputable def unitMinorStep (f : PowerSeries R) : ℕ → PowerSeries R
  | 0 => f
  | n+1 => let g := unitMinorStep f n
           g + C (1 - (hankel (n+1) g).det) * X^(2*(n+1))

lemma unitMinorStep_det {f : PowerSeries R} (h : coeff 0 f = 1) (n : ℕ) :
    (hankel n (unitMinorStep f n)).det = 1 := by
  induction n with
  | zero => rw [unitMinorStep, Matrix.det_fin_one]; exact h
  | succ n ih =>
    have eq := hankel_last_change (unitMinorStep f n) n (1-(hankel (n+1) (unitMinorStep f n)).det)
    rw [ih, mul_one] at eq
    rw [unitMinorStep]
    exact sub_left_inj.mp eq

lemma unitMinorStep_stable (f : PowerSeries R) {n m i : ℕ} (hnm : n ≤ m) (hi : i ≤ 2*n) :
    coeff i (unitMinorStep f m) = coeff i (unitMinorStep f n) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [unitMinorStep, map_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, ih]

theorem unitMinor_extension {f : PowerSeries R} (h : coeff 0 f = 1) :
    ∃ g : PowerSeries R, (∀ n, (hankel n g).det = 1) ∧ ∀ i, coeff (2*i+1) g = coeff (2*i+1) f := by
  let g := PowerSeries.mk (fun i => coeff i (unitMinorStep f i))
  refine ⟨g,?_,?_⟩
  · intro n
    have he : hankel n g = hankel n (unitMinorStep f n) := by
      ext i j
      change coeff (i.val+j.val) g = coeff (i.val+j.val) (unitMinorStep f n)
      unfold g
      rw [coeff_mk]
      rcases le_total n (i.val+j.val) with hle | hle
      · exact unitMinorStep_stable f hle (by omega)
      · exact (unitMinorStep_stable f hle (by omega)).symm
    rw [he, unitMinorStep_det h]
  · intro i
    have odd (m : ℕ) : coeff (2*i+1) (unitMinorStep f m) = coeff (2*i+1) f := by
      induction m with
      | zero => rw [unitMinorStep]
      | succ m ih =>
        rw [unitMinorStep, map_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, ih]
    unfold g
    rw [coeff_mk, odd]

/-- Even over the integers, zero in place of a strict saving is insufficient.
One can prescribe every odd coefficient before constructing the counterexample. -/
theorem hankel_boundary (u : ℕ → ℤ) :
    ∃ g : PowerSeries ℤ, (∀ i, coeff (2*i+1) g = u i) ∧ (∀ N, (hankel N g).det = 1) ∧
      let f := PowerSeries.map (Int.castRingHom ℚ) g
      ¬IsRational f ∧ ∀ S : Finset ℕ, HankelRates f S 0 0 (fun _ => 0) := by
  let a := PowerSeries.mk (fun n => if n = 0 then 1 else u (n/2))
  obtain ⟨g,hg,hod⟩ := unitMinor_extension (f := a) (by simp [a])
  let f := PowerSeries.map (Int.castRingHom ℚ) g
  have hf (N : ℕ) : (hankel N f).det = 1 := by
    unfold f
    rw [← map_hankel_det, hg, map_one]
  refine ⟨g,?_,hg,?_,?_⟩
  · intro i
    rw [hod]
    unfold a
    rw [coeff_mk, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]
  · change ¬ IsRational f
    intro h
    obtain ⟨r,hr⟩ := (kronecker_iff f).mp h
    exact one_ne_zero ((hf r).symm.trans (hr r le_rfl))
  · intro S
    change HankelRates f S 0 0 (fun _ => 0)
    refine ⟨0,?_⟩
    intro N _
    simp [hf, outsideLog]

#print axioms hankel_last_change
#print axioms unitMinorStep_det
#print axioms unitMinorStep_stable
#print axioms unitMinor_extension
#print axioms hankel_boundary

end LehmerHedgehogAndHankelSystems
