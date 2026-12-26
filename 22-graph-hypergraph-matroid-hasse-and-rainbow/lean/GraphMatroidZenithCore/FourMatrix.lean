import GraphMatroidZenithCore.FourAssemble

namespace GraphMatroidZenith
open GraphMatroidApex GraphMatroidUltimate Equiv

abbrev FourMatrix (F : Type*) := Matrix (Fin 4) (Fin 4) F

variable {F : Type*} [Field F]

def fCols (B : FourMatrix F) : FBlock F := fun i j => B j i

theorem fVol_det (B : FourMatrix F) : fVol (fCols B) = B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, fVol, fCols, volume]
  ring

theorem fourClassification [CharP F 2] :
    (∃ B : Matrix.GeneralLinearGroup (Fin 4) F,
      fourZeros (fCols B.val 0) (fCols B.val 1) (fCols B.val 2) (fCols B.val 3)) ↔
    ∃ t : F, t^2 + t + 1 = 0 := by
  constructor
  · rintro ⟨B,h⟩
    have hv : fVol (fCols B.val) ≠ 0 := by
      rw [fVol_det]
      exact B.det_ne_zero
    exact (fZero_span _ hv ((fZeros_iff _).mpr h)).1
  rintro ⟨t,ht⟩
  let B : FourMatrix F := Matrix.of fun i j => fSample t 0 0 0 0 j i
  have h := fourCubic t 0 0 0 ht
  have hv : B.det ≠ 0 := by
    rw [← fVol_det]
    exact ne_zero_of_eq_one h.1
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero B hv,h.2⟩

def fBasisVec (i : Fin 4) : Quad F := fun j => if j=i then 1 else 0

def fRowBasis (i : Fin 4) (b d z : Quad F) : FourMatrix F :=
  Matrix.of fun j k => ![fBasisVec i, b, d, z] k j

def fP (B D : FourMatrix F) (p q : FPerm) : FourMatrix F :=
  Matrix.of fun i j => (fRowBasis i (fCols B (p i)) (fCols D (q i)) (fBasisVec j)).det

theorem fRowBasis_det (i : Fin 4) (b d z : Quad F) :
    (fRowBasis i b d z).det = volume (fBasisVec i) b d z := by
  rw [← fVol_det]
  rfl

theorem fP_entry (B D : FourMatrix F) (p q : FPerm) (i j : Fin 4) :
    fP B D p q i j = volume (fBasisVec i) (fCols B (p i)) (fCols D (q i)) (fBasisVec j) :=
  fRowBasis_det _ _ _ _

set_option maxHeartbeats 5000000 in
theorem fP_det (B D : FourMatrix F) (p q : FPerm) :
    (fP B D p q).det = fGenerator (fCols B) p q (fCols D) := by
  rw [← fVol_det]
  unfold fVol fCols volume
  simp only [fP_entry]
  simp [volume, fBasisVec, fGenerator, fEnd, endDet, fMove, fCols]
  ring

theorem fourSpan (B : FourMatrix F) (hv : B.det ≠ 0) :
    ∃ c : FPerm × FPerm → F, ∀ D : FourMatrix F,
      ∑ r, c r * (fP B D r.1 r.2).det = D.det := by
  have h := (fSpan_iff _).mp (fAll_span (fCols B) (by rwa [fVol_det]))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  refine ⟨c,fun D => ?_⟩
  have he := congrFun hc (fCols D)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fVol_det, ← fP_det] at he
  exact he

end GraphMatroidZenith
