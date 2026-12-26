import AlgebraicLifting.Convex.PavingSum
import AlgebraicLifting.MixedVolume.VolumePolarization

/-! Brunn–Minkowski for compact sets in finite Cartesian powers. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Metric MixedVolume
variable {P Q : Set (ι → ℝ)} {a b : ℝ}

theorem compact_estimate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (p : IsCompact P) (q : IsCompact Q) : Estimate a b P Q := by
  have h := p.add q
  have hv : Tendsto (fun r => volume.real (cthickening r (P+Q))) (𝓝[>] 0)
      (𝓝 (volume.real (P+Q))) :=
    ((ENNReal.tendsto_toReal h.measure_ne_top).comp
      (tendsto_measure_cthickening_of_isCompact h)).mono_left nhdsWithin_le_nhds
  unfold Estimate
  refine ge_of_tendsto (tendsto_const_nhds.mul hv) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hd : 0 < r/2 := half_pos hr
  obtain ⟨S,s,l,u⟩ := pave_neighbourhood p isOpen_thickening (self_subset_thickening hd P)
  obtain ⟨T,t,k,v⟩ := pave_neighbourhood q isOpen_thickening (self_subset_thickening hd Q)
  have hs : S+T ⊆ cthickening r (P+Q) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp (u hx)
    obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.mp (v hy)
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
      ⟨_,add_mem_add hz hw,(dist_add_add_le x y z w).trans_lt ?_⟩)
    linarith
  exact (mul_le_mul (Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono l s.compact.measure_ne_top) ha.le)
      (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono k t.compact.measure_ne_top) hb.le)
      (by positivity) (by positivity)).trans ((s.estimate ha hb hab t).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono hs h.cthickening.measure_ne_top)
          (by positivity)))

theorem brunn_minkowski_mul (p : IsCompact P) (q : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    volume.real P ^ (1-t) * volume.real Q ^ t ≤ volume.real ((1-t) • P + t • Q) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,sub_zero,Real.rpow_one,Real.rpow_zero,mul_one,one_smul,
      zero_smul_set hq,add_zero]
  rcases (sub_nonneg.mpr ht').eq_or_lt with e|e
  · rw [show t = 1 by linarith,sub_self,Real.rpow_zero,Real.rpow_one,one_mul,
      zero_smul_set hp,one_smul,zero_add]
  have H := compact_estimate e h (by ring) (p.smul (1-t)) (q.smul t)
  unfold Estimate at H
  rw [volume_dilate P e.le,volume_dilate Q h.le,Real.mul_rpow (by positivity) measureReal_nonneg,
    Real.mul_rpow (pow_nonneg h.le _) measureReal_nonneg,
    ← Real.rpow_natCast_mul e.le,← Real.rpow_natCast_mul h.le,
    mul_comm (Fintype.card ι : ℝ) (1-t),mul_comm (Fintype.card ι : ℝ) t,
    Real.rpow_mul_natCast e.le,Real.rpow_mul_natCast h.le,mul_mul_mul_comm,← mul_pow] at H
  exact le_of_mul_le_mul_left H (by positivity)

theorem volume_le_sum (p : IsCompact P) (q : IsCompact Q) (hp : P.Nonempty) :
    volume.real Q ≤ volume.real (P+Q) := by
  obtain ⟨x,hx⟩ := hp
  have h := measureReal_mono (μ := volume)
    (add_subset_add (singleton_subset_iff.mpr hx) (Subset.rfl (s := Q)))
    (p.add q).measure_ne_top
  rw [singleton_add,Measure.real] at h
  exact (congrArg ENNReal.toReal (measure_vadd volume x Q)).symm.le.trans h

/-- The additive estimate follows by weighting the rescaled sets to have equal volumes. -/
theorem brunn_minkowski [Nonempty ι] (p : IsCompact P) (q : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) :
    volume.real P ^ (1 / (Fintype.card ι : ℝ)) + volume.real Q ^ (1 / (Fintype.card ι : ℝ)) ≤
      volume.real (P+Q) ^ (1 / (Fintype.card ι : ℝ)) := by
  let m := Fintype.card ι
  have hm : m ≠ 0 := Fintype.card_ne_zero
  simp only [one_div]
  rcases (measureReal_nonneg (μ := volume) (s := P)).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by positivity),zero_add]
    exact Real.rpow_le_rpow measureReal_nonneg (volume_le_sum p q hp) (by positivity)
  rcases (measureReal_nonneg (μ := volume) (s := Q)).eq_or_lt with k|k
  · rw [← k,Real.zero_rpow (by positivity),add_zero,add_comm P Q]
    exact Real.rpow_le_rpow measureReal_nonneg (volume_le_sum q p hq) (by positivity)
  let x := volume.real P ^ (m : ℝ)⁻¹
  let y := volume.real Q ^ (m : ℝ)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos h _
  have hy : 0 < y := Real.rpow_pos_of_pos k _
  let a := x/(x+y)
  let b := y/(x+y)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b=1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  have H := compact_estimate ha hb hab p q
  have aux {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t)
      (e : s ^ (m : ℝ)⁻¹ / (x+y) = t) :
      s ^ t = (x+y) ^ ((m : ℝ)*t) * (t ^ t)^m := by
    have he : s = (x+y)^m * t^m := by
      rw [← mul_pow,← e,mul_div_cancel₀ _ (by positivity),Real.rpow_inv_natCast_pow hs.le hm]
    conv => lhs; rw [he]
    rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast_mul ht.le,mul_comm (m : ℝ),Real.rpow_mul_natCast ht.le]
  unfold Estimate at H
  rw [aux h ha rfl,aux k hb rfl,mul_mul_mul_comm,← mul_pow,← Real.rpow_add (by positivity),
    ← mul_add,hab,mul_one,Real.rpow_natCast,mul_comm ((x+y)^m)] at H
  have hh : (x+y)^m ≤ volume.real (P+Q) := le_of_mul_le_mul_left H (by positivity)
  simpa only [Real.pow_rpow_inv_natCast (add_pos hx hy).le hm] using
    Real.rpow_le_rpow (pow_nonneg (add_pos hx hy).le m) hh (inv_nonneg.mpr (Nat.cast_nonneg m))

theorem brunn_minkowski_fin {m : ℕ} (hm : 1 ≤ m) {S T : Set (Fin m → ℝ)}
    (p : IsCompact S) (q : IsCompact T) (hp : S.Nonempty) (hq : T.Nonempty) :
    volume.real S ^ (1/(m:ℝ)) + volume.real T ^ (1/(m:ℝ)) ≤
      volume.real (S+T) ^ (1/(m:ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  simpa using brunn_minkowski p q hp hq

/-- Brunn–Minkowski gives concavity on the entire closed ray, including
the endpoint even for lower-dimensional bodies. -/
theorem volume_root_concave [Nonempty ι] (p : IsCompact P) (q : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) (cp : Convex ℝ P) (cq : Convex ℝ Q) :
    ConcaveOn ℝ (Set.Ici (0:ℝ))
      (fun t : ℝ => volume.real (P + t • Q) ^ (1/(Fintype.card ι : ℝ))) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have H := brunn_minkowski ((p.add (q.smul x)).smul a) ((p.add (q.smul y)).smul b)
    ((hp.add (hq.image (fun z => x • z))).image _) ((hp.add (hq.image (fun z => y • z))).image _)
  have e : a • (P + x • Q) + b • (P + y • Q) = P + (a*x+b*y) • Q := by
    rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
      ← cp.add_smul ha hb,hab,one_smul,← cq.add_smul (mul_nonneg ha hx') (mul_nonneg hb hy')]
  rw [e,volume_dilate _ ha,volume_dilate _ hb,one_div,Real.mul_rpow (by positivity)
    measureReal_nonneg,Real.mul_rpow (by positivity) measureReal_nonneg,
    Real.pow_rpow_inv_natCast ha Fintype.card_ne_zero,Real.pow_rpow_inv_natCast hb
      Fintype.card_ne_zero] at H
  simp only [smul_eq_mul,one_div]
  exact H

end AlgebraicLifting.Convex
