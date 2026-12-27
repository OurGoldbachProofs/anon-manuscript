import KugaSatakeCliffordLifting.KscLattices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Matrix

def rationalGram (d : ℤ) := (lattice d).map (Int.castRingHom ℚ)

theorem gramDet (d : ℤ) : (rationalGram d).det = 4*(d:ℚ)^2 := by
  change ((Int.castRingHom ℚ).mapMatrix (lattice d)).det = _
  rw [← RingHom.map_det,latticeDet]
  simp

theorem rationalIndex (d : ℤ) (M : Matrix (Fin 2) (Fin 2) ℚ)
    (h : Mᵀ * rationalGram 1 * M = rationalGram d) : |M.det| = |(d:ℚ)| := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,gramDet,gramDet,Int.cast_one] at e
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs]
  nlinarith

theorem clearedInverse (d k : ℤ) (hd : 0 < d) (hk : 0 < k)
    (M : Matrix (Fin 2) (Fin 2) ℚ) (h : Mᵀ * rationalGram 1 * M = rationalGram d)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (e : M * N.map (Int.castRingHom ℚ) = (k:ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) :
    d ∣ k^2 ∧ d ≤ k^2 := by
  have t := congrArg (fun x => |Matrix.det x|) e
  have en : (N.map (Int.castRingHom ℚ)).det = (N.det:ℚ) := ((Int.castRingHom ℚ).map_det N).symm
  simp only [det_mul,en,abs_mul,rationalIndex d M h,abs_of_pos (show (0:ℚ) < d by positivity),
    det_smul,Fintype.card_fin,det_one,mul_one,abs_of_nonneg (sq_nonneg (k:ℚ)),← Int.cast_abs] at t
  have hv : d ∣ k^2 := ⟨|N.det|,by exact_mod_cast t.symm⟩
  exact ⟨hv,Int.le_of_dvd (pow_pos hk _) hv⟩

/-- The two columns are the images of 1 and d i in the Gaussian lattice. -/
def gaussianMap (d : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (a : ℂ) : Prop :=
  a = M 0 0 + (M 1 0 : ℂ)*Complex.I ∧
    a * ((d:ℂ)*Complex.I) = M 0 1 + (M 1 1 : ℂ)*Complex.I

theorem gaussianIndex (d : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (a : ℂ)
    (h : gaussianMap d M a) :
    M.det = d * ((M 0 0)^2 + (M 1 0)^2) := by
  obtain ⟨rfl,he⟩ := h
  have e := congrArg Complex.re he
  have f := congrArg Complex.im he
  simp [Complex.mul_re,Complex.mul_im] at e f
  have g : -(M 1 0 * d) = M 0 1 := by exact_mod_cast e
  have k : M 0 0 * d = M 1 1 := by exact_mod_cast f
  rw [det_fin_two,← g,← k]
  ring

theorem minimumDegree (d : ℤ) (hd : 0 < d) :
    IsLeast {m : ℤ | ∃ M a, gaussianMap d M a ∧ M.det ≠ 0 ∧ M.det = m} d := by
  refine ⟨⟨inclusion d,1,by simp [gaussianMap,inclusion],(realizesIndex d).2.symm ▸ hd.ne',
    (realizesIndex d).2⟩,?_⟩
  rintro _ ⟨M,a,h,hne,rfl⟩
  have e := gaussianIndex d M a h
  rw [e] at hne ⊢
  have hn : 0 < (M 0 0)^2 + (M 1 0)^2 :=
    lt_of_le_of_ne (by positivity) (right_ne_zero_of_mul hne).symm
  exact le_mul_of_one_le_right hd.le (by omega)

end KugaSatakeCliffordLifting
