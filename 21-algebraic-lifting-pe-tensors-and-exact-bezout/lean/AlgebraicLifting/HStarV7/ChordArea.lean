import AlgebraicLifting.HStarV7.LatticeWidth

/-! Chord bounds for planar lattice width. Comparing at both roof peaks
retains the two vertical face lengths under the nearest integral shear. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open AlgebraicLifting.Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


theorem chord_area {P : Set (ℝ × ℝ)} (hk : IsCompact P) (hc : Convex ℝ P)
    {a b u v : ℝ} (ha : (a,u) ∈ P) (hb : (b,v) ∈ P) (hab : a ≤ b) :
    (b-a)*(u+v) ≤ 2 * ∫ x in a..b, upper P x := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  let m := (v-u)/(b-a)
  let c := u - m*a
  have h₁ : m*a+c = u := by unfold c; ring
  have h₂ : m*b+c = v := by
    have h : m * (b-a) = v-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
    unfold c
    linarith
  have h := intervalIntegral.integral_mono_on (f := fun x => m*x+c) hab
    ((show Continuous (fun x : ℝ => m*x+c) by fun_prop).intervalIntegrable a b)
    (integrable_upper hk hab (proj_Icc hc ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩))
    (fun _ hx => le_upper hk (chord_mem hc (by rwa [h₁]) (by rwa [h₂]) hx))
  rw [intervalIntegral.integral_add (by exact
    (continuous_const.mul continuous_id').intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [h,congrArg (fun z => z*(b-a)) h₁,congrArg (fun z => z*(b-a)) h₂]

theorem roof_peak (P : Polygon) {x y : ℝ} (hz : (x,y) ∈ P.body) :
    (x - P.xmin)*P.roof P.xmin + spanX P*y + ((P.xmax : ℝ)-x)*P.roof P.xmax ≤
      2*P.upperArea := by
  have hk : IsCompact P.body := compact_hull _
  have hc : Convex ℝ P.body := convex_hull _
  have hx := P.proj.le (show x ∈ Prod.fst '' P.body from ⟨_,hz,rfl⟩)
  have hl := P.integral_xmin.1
  have hr := P.integral_xmax.1
  have hu : x ∈ Prod.fst '' P.body := ⟨_,hz,rfl⟩
  have ha := chord_area hk hc (upper_mem hk hl) hz hx.1
  have hb := chord_area hk hc hz (upper_mem hk hr) hx.2
  rw [Polygon.upperArea,Polygon.roof,← intervalIntegral.integral_add_adjacent_intervals
    (integrable_upper hk hx.1 (proj_Icc hc hl hu)) (integrable_upper hk hx.2 (proj_Icc hc hu hr))]
  unfold spanX
  linarith

theorem roof_base (P : Polygon) :
    spanX P * (P.roof P.xmin + P.roof P.xmax) ≤ 2*P.upperArea :=
  chord_area (P := P.body) (compact_hull _) (convex_hull _)
    (upper_mem (compact_hull _) P.integral_xmin.1)
    (upper_mem (compact_hull _) P.integral_xmax.1) (Int.cast_le.mpr P.xmin_le_xmax)

def ends (P : Polygon) := P.height P.xmin + P.height P.xmax

theorem ends_nonneg (P : Polygon) : 0 ≤ ends P :=
  add_nonneg (P.height_nonneg le_rfl P.xmin_le_xmax) (P.height_nonneg P.xmin_le_xmax le_rfl)

theorem ends_integral (P : Polygon) : ∃ z : ℤ, ends P = (z : ℝ) := by
  obtain ⟨a,ha⟩ := P.integral_xmin.2
  obtain ⟨b,hb⟩ := P.integral_xmax.2
  obtain ⟨c,hc⟩ := P.flip.integral_xmin.2
  obtain ⟨d,hd⟩ := P.flip.integral_xmax.2
  rw [P.flip_extrema.1] at hc
  rw [P.flip_extrema.2] at hd
  exact ⟨a+c+(b+d),by
    rw [ends,Polygon.height,Polygon.height,Polygon.roof,Polygon.roof,ha,hb,hc,hd]
    push_cast
    rfl⟩

theorem double_base (P : Polygon) :
    spanX P * ends P ≤ 2 * volume.real P.body := by
  have h := roof_base P.flip
  rw [spanX_flip,P.flip_extrema.1,P.flip_extrema.2] at h
  rw [P.area,ends,Polygon.height,Polygon.height]
  linarith only [h,roof_base P]

theorem choose_shear {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ m : ℤ, -p ≤ d + 2*p*m ∧ d + 2*p*m ≤ p := by
  let m := ⌊(p-d)/(2*p)⌋
  have h := (le_div_iff₀ (by positivity : 0 < 2*p)).mp (Int.floor_le ((p-d)/(2*p)))
  have h' := (div_lt_iff₀ (by positivity : 0 < 2*p)).mp (Int.lt_floor_add_one ((p-d)/(2*p)))
  exact ⟨m,by unfold m; constructor <;> linarith⟩

theorem shear_error {a b p l r d x w : ℝ} (hp : p = b-a)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r ≤ p)
    (hx : a ≤ x ∧ x ≤ b) (hw : a ≤ w ∧ w ≤ b) (hd : -p ≤ d ∧ d ≤ p) :
    p*(l+r-p) ≤ (x-w)*d + (x+w-2*a)*l + (2*b-x-w)*r := by
  rcases le_total w x with h|h
  · linarith only [mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hw.1) hl,mul_nonneg (sub_nonneg.mpr hx.2) hr,
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ p-x+w by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hx.1) hl,mul_nonneg (sub_nonneg.mpr hw.2) hr,
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ p-w+x by linarith)]

/-- Scott's area estimate in the narrow presentation. -/
theorem narrow_area {P : Polygon} (hn : Narrow P) (hp : 0 < spanX P)
    (hs : ends P ≤ spanX P) :
    spanX P * (spanX P + ends P) ≤ 4 * volume.real P.body := by
  obtain ⟨m,hm⟩ := choose_shear hp
    (P.roof P.xmin - P.flip.roof P.xmin - P.roof P.xmax + P.flip.roof P.xmax)
  obtain ⟨⟨x,y⟩,hx,⟨w,z⟩,hw,hwid⟩ := hn m
  have hb := shear_error (p := spanX P) rfl
    (P.height_nonneg le_rfl P.xmin_le_xmax) (P.height_nonneg P.xmin_le_xmax le_rfl) hs
    (P.proj.le ⟨_,hx,rfl⟩) (P.proj.le ⟨_,hw,rfl⟩) hm
  have ha := roof_peak P hx
  have hc := roof_peak P.flip (show (w,-z) ∈ P.flip.body by
    rw [P.body_flip,mem_mirror,neg_neg]; exact hw)
  rw [spanX_flip,P.flip_extrema.1,P.flip_extrema.2] at hc
  have hd := mul_le_mul_of_nonneg_left hwid hp.le
  rw [P.area,ends]
  simp only [Polygon.height,spanX] at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

end AlgebraicLifting.HStarV7
