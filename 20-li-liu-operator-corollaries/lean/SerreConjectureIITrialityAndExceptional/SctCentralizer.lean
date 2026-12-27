import SerreConjectureIITrialityAndExceptional.SctCentralQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

def sl (K : Type) [Field K] := LinearMap.ker (Matrix.traceLinearMap I K K)

theorem dimSL : Module.finrank K (sl K) = 24 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap I K K)
  rw [LinearMap.range_eq_top.mpr Matrix.trace_surjective,finrank_top,
    Module.finrank_self,Module.finrank_matrix] at h
  simp only [I,Fintype.card_fin,Module.finrank_self] at h
  unfold sl I
  omega

theorem commMono (A : Mat K) (a b c : I) (i j : I) :
    (mono z a b c * A) (i+a) j = phase z (b*i+c) * A i j ∧
    (A * mono z a b c) (i+a) j = A (i+a) (j+a) * phase z (b*j+c) := by
  constructor
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [mono]
    · intro k _ hk
      simp [mono,Ne.symm hk]
    · simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single (j+a)]
    · simp [mono]
    · intro k _ hk
      simp [mono,hk]
    · simp

theorem scalarOnly (h : IsPrimitiveRoot z 5) (b : I) (hb : Function.Injective (b * ·))
    (A : Mat K) (hs : mono z 1 0 0 * A = A * mono z 1 0 0)
    (hd : mono z 0 b 0 * A = A * mono z 0 b 0) : A = A 0 0 • (1 : Mat K) := by
  have e (i : I) : A i i = A (i+1) (i+1) := by
    obtain ⟨l,r⟩ := commMono z A 1 0 0 i i
    rw [hs,r] at l
    simpa [phaseZero] using l.symm
  have same (i : I) : A i i = A 0 0 := by
    have a := e 0
    have c := e 1
    have d := e 2
    have f := e 3
    fin_cases i
    · rfl
    · exact a.symm
    · exact (a.trans c).symm
    · exact ((a.trans c).trans d).symm
    · exact (((a.trans c).trans d).trans f).symm
  ext i j
  by_cases eq : i = j
  · subst j
    simp [same]
  obtain ⟨l,r⟩ := commMono z A 0 b 0 i j
  rw [hd,r] at l
  simp only [add_zero] at l
  rw [mul_comm] at l
  have hh := sub_eq_zero.mpr l
  rw [← sub_mul] at hh
  have n : phase z (b*j) - phase z (b*i) ≠ 0 :=
    sub_ne_zero.mpr ((phaseFaithful z h).ne (hb.ne (Ne.symm eq)))
  simp [eq,(mul_eq_zero.mp hh).resolve_left n]

theorem noCentralizer [NeZero (5 : K)] (h : IsPrimitiveRoot z 5)
    (b : I) (hb : Function.Injective (b * ·)) (A : sl K)
    (hs : mono z 1 0 0 * A.val = A.val * mono z 1 0 0)
    (hd : mono z 0 b 0 * A.val = A.val * mono z 0 b 0) : A = 0 := by
  have e := scalarOnly z h b hb A.val hs hd
  have t : Matrix.trace A.val = 0 := A.property
  rw [e, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at t
  have u : A.val 0 0 = 0 := (mul_eq_zero.mp (by simpa using t :
    A.val 0 0 * 5 = 0)).resolve_right (NeZero.ne _)
  exact Subtype.ext (e.trans (by rw [u,zero_smul]; rfl))

end SerreConjectureIITrialityAndExceptional.Five
