import RotaLorentzianAndAbsorption.RlaFractional
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

noncomputable def transversals : Finset (Finset (I × I)) := by
  classical
  exact Finset.univ.filter (Common M Prod.fst)

noncomputable def projection (x : I × I → ℝ) : ℝ :=
  ∑ T ∈ transversals M, ∏ e ∈ T, x e

theorem transMem (T : Finset (I × I)) :
    T ∈ transversals M ↔ Common M Prod.fst T := by
  classical
  simp [transversals]

theorem realLoads (h : Fractional M) :
    ∃ w : Finset (I × I) → ℝ, (∀ T, 0 ≤ w T) ∧
    ∑ T ∈ transversals M, w T = (Fintype.card I : ℝ) ∧
    ∀ e, ∑ T ∈ transversals M, (if e ∈ T then w T else 0) = 1 := by
  obtain ⟨v,hp,hc,hs,he⟩ := h
  have hzero : ∀ T, T ∉ transversals M → v T = 0 := by
    intro T hn
    by_contra hv
    exact hn ((transMem M T).mpr (hc T hv))
  refine ⟨fun T => (v T : ℝ), fun T => by dsimp; exact_mod_cast hp T, ?_, fun e => ?_⟩
  · have ht := Finset.sum_subset (f := v) (Finset.subset_univ (transversals M))
      (fun T _ hn => hzero T hn)
    simpa [Rat.cast_sum] using congrArg (fun u : ℚ => (u : ℝ)) (ht.trans hs)
  have ht := Finset.sum_subset (f := fun T => v T * bit T e)
    (Finset.subset_univ (transversals M)) (fun T _ hn => by rw [hzero T hn,zero_mul])
  have hq := ht.trans (he e)
  have hr := congrArg (fun u : ℚ => (u : ℝ)) hq
  simpa [Rat.cast_sum,bit,mul_ite,apply_ite Rat.cast] using hr

theorem loadBound {w : Finset (I × I) → ℝ} (hw : ∀ T, 0 ≤ w T)
    (he : ∀ e, ∑ T ∈ transversals M, (if e ∈ T then w T else 0) = 1)
    (hm : Square M) (hn : 0 < Fintype.card I) {T : Finset (I × I)}
    (ht : T ∈ transversals M) : w T ≤ 1 := by
  have hx := ((transMem M T).mp ht).2.1
  rw [hm.1] at hx
  obtain ⟨e,he'⟩ := Finset.card_pos.mp (hn.trans_eq hx.symm)
  rw [← he e]
  have hle := Finset.single_le_sum (f := fun S => if e ∈ S then w S else 0)
    (fun S (_ : S ∈ transversals M) => by split; exact hw S; exact le_rfl) ht
  simpa [he'] using hle

theorem logLoads {w : Finset (I × I) → ℝ}
    (he : ∀ e, ∑ T ∈ transversals M, (if e ∈ T then w T else 0) = 1)
    (x : I × I → ℝ) (hx : ∀ e, 0 < x e) :
    ∑ T ∈ transversals M, w T * Real.log (∏ e ∈ T, x e) = Real.log (∏ e, x e) := by
  calc
    _ = ∑ T ∈ transversals M, ∑ e, (if e ∈ T then w T else 0) * Real.log (x e) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Real.log_prod (fun e _ => (hx e).ne'),Finset.mul_sum]
      simp only [ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    _ = _ := by
      rw [Finset.sum_comm, Real.log_prod (fun e _ => (hx e).ne')]
      simp only [← Finset.sum_mul,he,one_mul]

theorem logTangent (u a z : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (hz : 0 < z) :
    u * Real.log z - u * Real.log u ≤ u * Real.log a + z/a - u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    simpa using (div_pos hz ha).le
  have h₀ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos hz (mul_pos h ha))) h.le
  rw [Real.log_div hz.ne' (mul_pos h ha).ne', Real.log_mul h.ne' ha.ne',
    mul_sub u (z / (u * a)), show u * (z / (u * a)) = z / a by field_simp] at h₀
  linarith only [h₀]

theorem entropyCapacity {w : Finset (I × I) → ℝ} (hw : ∀ T, 0 ≤ w T)
    (hs : ∑ T ∈ transversals M, w T = (Fintype.card I : ℝ))
    (he : ∀ e, ∑ T ∈ transversals M, (if e ∈ T then w T else 0) = 1)
    (hn : 0 < Fintype.card I) (x : I × I → ℝ) (hx : ∀ e, 0 < x e) :
    0 < projection M x ∧
    Real.log (∏ e, x e) - ∑ T ∈ transversals M, w T * Real.log (w T) ≤
      Fintype.card I * Real.log (projection M x / Fintype.card I) := by
  have hn' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  have ht : (transversals M).Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at hs
    exact hn'.ne hs
  have hp : 0 < projection M x :=
    Finset.sum_pos (fun T _ => Finset.prod_pos fun e _ => hx e) ht
  let a := projection M x / Fintype.card I
  have hpos : 0 < a := div_pos hp hn'
  have hi := Finset.sum_le_sum (s := transversals M) (fun T _ =>
    logTangent (w T) a (∏ e ∈ T, x e) (hw T) hpos (Finset.prod_pos fun e _ => hx e))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul,  hs, logLoads M he x hx] at hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hi
  have ha : projection M x / a = Fintype.card I := by
    unfold a
    field_simp
  change _ ≤ _ + projection M x * a⁻¹ - _ at hi
  rw [← div_eq_mul_inv] at hi
  rw [ha,add_sub_cancel_right] at hi
  exact ⟨hp,hi⟩

theorem projectedCapacity (hm : Square M) (hn : 0 < Fintype.card I)
    (x : I × I → ℝ) (hx : ∀ e, 0 < x e) :
    (Fintype.card I : ℝ) ^ Fintype.card I * (∏ e, x e) ≤
      projection M x ^ Fintype.card I := by
  obtain ⟨w,hw,hs,he⟩ := realLoads M (fractionalRota M hm hn)
  obtain ⟨hp,hlog⟩ := entropyCapacity M hw hs he hn x hx
  have hn' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  have hz : ∑ T ∈ transversals M, w T * Real.log (w T) ≤ 0 := by
    apply Finset.sum_nonpos
    intro T ht
    exact mul_nonpos_of_nonneg_of_nonpos (hw T)
      (Real.log_nonpos (hw T) (loadBound M hw he hm hn ht))
  have hx' : 0 < ∏ e, x e := Finset.prod_pos (fun e _ => hx e)
  apply (Real.log_le_log_iff (mul_pos (pow_pos hn' _) hx') (pow_pos hp _)).mp
  rw [Real.log_mul (pow_pos hn' _).ne' hx'.ne',Real.log_pow,Real.log_pow]
  rw [Real.log_div hp.ne' hn'.ne'] at hlog
  linarith only [hlog,hz]

end RotaLorentzianAndAbsorption
