import PoissonMaster.SchurFlat
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def mixedD (s : ℝ) := 50-35*s+72*s^2
def mixedF (s : ℝ) := s^2 / mixedD s
def mixedWeight (s : ℝ) := mixedF s / mixedF (1-s)
def evenD (s : ℝ) := (329-250*s)^2
def evenWeight (s : ℝ) := (s/(329/250-s))^4

theorem mixedD_pos (s : ℝ) : 0 < mixedD s := by
  unfold mixedD
  linarith only [sq_nonneg (144*s-35)]

theorem mixedF_pos {s : ℝ} (h : 0 < s) : 0 < mixedF s :=
  div_pos (by positivity) (mixedD_pos _)

theorem mixedF_mono : MonotoneOn mixedF (Icc 0 1) := by
  intro x hx y hy hxy
  unfold mixedF
  rw [div_le_div_iff₀ (mixedD_pos _) (mixedD_pos _)]
  have he : 0 ≤ 50*(x+y)-35*x*y := by
    have h := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
    linarith only [hx.1,hy.1,h]
  unfold mixedD
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) he]

theorem mixedWeight_reciprocal {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    mixedWeight s * mixedWeight (1-s) = 1 := by
  unfold mixedWeight
  have hp := mixedF_pos hs.1
  have hq := mixedF_pos (sub_pos.mpr hs.2)
  rw [sub_sub_cancel]
  field_simp

theorem mixed_admissible : Admissible mixedWeight := by
  constructor
  · unfold mixedWeight mixedF mixedD
    fun_prop
  · intro x hx y hy hxy
    unfold mixedWeight
    have hx' : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hy' : 1-y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact div_le_div₀ (mixedF_pos hy.1).le
      (mixedF_mono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
      (mixedF_pos (sub_pos.mpr hy.2)) (mixedF_mono hy' hx' (sub_le_sub_left hxy _))
  · intro s hs
    exact div_pos (mixedF_pos hs.1) (mixedF_pos (sub_pos.mpr hs.2))
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs => (mixedWeight_reciprocal hs).ge

theorem mixed_zone {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hz : 1 < s+t) : 1 ≤ mixedWeight s * mixedWeight t := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],hs.2⟩
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.2],ht.2⟩
  have hh : 1-s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs'.2],by linarith [hs'.1]⟩
  exact (mixedWeight_reciprocal hs').ge.trans
    (mul_le_mul_of_nonneg_left (mixed_admissible.mono hh ht' (by linarith))
      (mixed_admissible.pos s hs').le)

theorem even_properties :
    Measurable evenWeight ∧ MonotoneOn evenWeight (Ico 0 1) ∧
    (∀ s ∈ Ioo (0:ℝ) 1, 0 < evenWeight s) ∧
    (∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1,
      329/250 < s+t → 1 < evenWeight s * evenWeight t) := by
  refine ⟨by unfold evenWeight; fun_prop, ?_,?_,?_⟩
  · intro x hx y hy hxy
    unfold evenWeight
    apply pow_le_pow_left₀ (div_nonneg hx.1 (by linarith [hx.2]))
    exact div_le_div₀ hy.1 hxy (by linarith [hy.2]) (sub_le_sub_left hxy _)
  · intro x hx
    exact pow_pos (div_pos hx.1 (by linarith [hx.2])) _
  · intro x hx y hy hxy
    unfold evenWeight
    rw [← mul_pow,div_mul_div_comm]
    apply one_lt_pow₀ _ (by decide)
    rw [lt_div_iff₀ (mul_pos (by linarith [hx.2]) (by linarith [hy.2]))]
    linarith

def poly (d : List ℚ) (s : ℝ) := (d.zipIdx.map fun v => (v.1:ℝ)*s^v.2).sum

theorem mixed_polynomials (s : ℝ) (hs : s < 1) :
    poly [50,-35,72] s = mixedD s ∧
    poly [0,0,50*87,-35*87-50*109,72*87+35*109+50*72,-72*109-35*72,72*72] s =
      (1-s)^2*mixedWeight s*mixedD s^2 := by
  have ha := mixedD_pos s
  have hb := mixedD_pos (1-s)
  have hu : 0 < 1-s := sub_pos.mpr hs
  constructor
  · norm_num [poly,List.zipIdx,mixedD]
    ring
  · norm_num [poly,List.zipIdx,mixedWeight,mixedF]
    field_simp
    unfold mixedD
    ring

theorem even_polynomials (s : ℝ) (hs : s < 1) :
    poly [329^2,-2*329*250,250^2] s = evenD s ∧
    poly [0,0,0,0,250^4,-2*250^4,250^4] s = (1-s)^2*evenWeight s*evenD s^2 := by
  have hu : 0 < 329/250-s := by linarith
  have hv : 0 < 329-250*s := by linarith
  have hw : 0 < 329-s*250 := by linarith
  constructor
  · norm_num [poly,List.zipIdx,evenD]
    ring
  · norm_num [poly,List.zipIdx,evenWeight,evenD]
    field_simp
    ring

end PoissonMaster.Schur
