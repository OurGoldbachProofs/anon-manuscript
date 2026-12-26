import AlgebraicLifting.HStarV7.ScottExamples

/-! Equality forces two integral-slope chords. Their slopes differ by
one, and the two end heights are zero and three in some order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open AlgebraicLifting.Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


theorem straight_roof (P : Polygon) (hp : spanX P = 3)
    (ha : spanX P*(P.roof P.xmin+P.roof P.xmax) = 2*P.upperArea)
    (hl : P.upperLength = spanX P) :
    ∃ m c : ℤ, ∀ x ∈ Set.Icc (P.xmin:ℝ) P.xmax,
      P.roof x = (m:ℝ)*(x-P.xmin) + c := by
  obtain ⟨c,hc⟩ := P.integral_xmin.2
  change P.roof P.xmin = c at hc
  let k := (P.roof P.xmax-P.roof P.xmin)/3
  let d := P.roof P.xmin-k*P.xmin
  have h₀ : k*P.xmin+d = P.roof P.xmin := by unfold d; ring
  have h₁ : k*P.xmax+d = P.roof P.xmax := by
    have h : k * spanX P = P.roof P.xmax-P.roof P.xmin := by rw [hp]; unfold k; ring
    unfold d
    unfold spanX at h
    linarith
  have hline (x : ℝ) (hx : x ∈ Set.Icc (P.xmin:ℝ) P.xmax) :
      P.roof x = k*(x-P.xmin) + c := by
    have hk : IsCompact P.body := compact_hull _
    have hs := le_upper hk (chord_mem (convex_hull _)
      (m := k) (c := d)
      (by rw [h₀]; exact upper_mem hk P.integral_xmin.1)
      (by rw [h₁]; exact upper_mem hk P.integral_xmax.1) hx)
    have ht := roof_peak P (upper_mem hk (P.proj.ge hx))
    change k*x+d ≤ P.roof x at hs
    change _ + spanX P*P.roof x + _ ≤ _ at ht
    apply le_antisymm _ (by unfold d at hs; linarith)
    rw [← hc]
    unfold k
    rw [hp] at ht ha
    unfold spanX at hp
    linarith only [ht,ha,congrArg (fun z => z * P.roof P.xmax) hp]
  have he : P.xmin + 3 = P.xmax := by
    have h : (P.xmin:ℝ)+3 = P.xmax := by unfold spanX at hp; linarith
    exact_mod_cast h
  obtain ⟨b,hb⟩ := (upper_count P).2 hl (P.xmin+1) (Finset.mem_Ioc.mpr (by omega))
  have hi := hline (P.xmin+1) (by unfold spanX at hp; constructor <;> linarith)
  rw [Int.cast_add,Int.cast_one,hi] at hb
  have hm : ((↑(b-c : ℤ)) : ℝ) = k := by
    rw [Int.cast_sub]
    linarith
  exact ⟨b-c,c,fun x hx => by rw [hm]; exact hline x hx⟩

def GridMap.normal (a m c : ℤ) :=
  ((GridMap.translate (-a,c)).trans (GridMap.shear (-m))).trans (GridMap.shear 0)

theorem normal_apply (a m c : ℤ) (x y : ℝ) :
    (GridMap.normal a m c).real (x,y) = (x-a,y+((m:ℝ)*(x-a)+c)) := by
  change (x+↑(-a)-(↑(0:ℤ):ℝ)*(y+c-(↑(-m):ℝ)*(x+↑(-a))),y+c-(↑(-m):ℝ)*(x+↑(-a))) = _
  push_cast
  ext <;> simp <;> ring

def GridMap.reflect := GridMap.reverseX.trans (GridMap.translate (3,0))

theorem reflect_apply (x y : ℝ) :
    GridMap.reflect.real (x,y) = (3-x,y) := by
  change (-x + (↑(3:ℤ) : ℝ),y + (↑(0:ℤ) : ℝ)) = _
  push_cast
  ext <;> simp; ring

theorem normal_triangle {S : Set (ℝ × ℝ)} {a m c r b : ℤ}
    (he : ∀ x y : ℝ, (x,y) ∈ S ↔
      (0 ≤ x-a ∧ x-a ≤ 3) ∧ -((m:ℝ)*(x-a)+c) ≤ y ∧ y ≤ (r:ℝ)*(x-a)+b)
    (hl : 0 ≤ b+c) (hr : 0 ≤ b+c+3*(r+m)) (hs : 2*(b+c)+3*(r+m) = 3) :
    Unimodular S threeDelta.body := by
  let A := GridMap.normal a m c
  have e : ∀ x y : ℝ, (x,y) ∈ (A.real '' S) ↔
      (0 ≤ x ∧ x ≤ 3) ∧ 0 ≤ y ∧ y ≤ (↑(r+m:ℤ):ℝ)*x + ↑(b+c:ℤ) := by
    intro x y
    let z := (x+a,y-((m:ℝ)*x+c))
    have h : A.real z = (x,y) := by
      rw [show A = _ from rfl,show z = _ from rfl,normal_apply,add_sub_cancel_right,
        sub_add_cancel]
    have eq : (x,y) ∈ A.real '' S ↔ z ∈ S := by
      constructor
      · rintro ⟨w,hw,h'⟩
        exact A.real.injective (h'.trans h.symm) ▸ hw
      exact fun hz => ⟨z,hz,h⟩
    rw [eq,show z = _ from rfl,he,add_sub_cancel_right,Int.cast_add,Int.cast_add]
    exact and_congr_right' (and_congr (by constructor <;> intro h' <;> linarith)
      (by constructor <;> intro h' <;> linarith))
  rcases (show b+c = 3 ∧ r+m = -1 ∨ b+c = 0 ∧ r+m = 1 by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨A,?_⟩
    ext ⟨x,y⟩
    rw [e,threeDelta_mem,h₁,h₂]
    push_cast
    constructor <;> intro h <;> constructor <;> first | linarith | constructor <;> linarith
  apply Unimodular.trans (show Unimodular S (A.real '' S) from ⟨_,rfl⟩)
  refine ⟨GridMap.reflect,?_⟩
  ext ⟨x,y⟩
  have h : GridMap.reflect.real (3-x,y) = (x,y) := by rw [reflect_apply,sub_sub_cancel]
  have eq : (x,y) ∈ GridMap.reflect.real '' (A.real '' S) ↔ (3-x,y) ∈ A.real '' S := by
    constructor
    · rintro ⟨w,hw,h'⟩
      exact GridMap.reflect.real.injective (h'.trans h.symm) ▸ hw
    exact fun hz => ⟨_,hz,h⟩
  rw [eq,e,threeDelta_mem,h₁,h₂]
  push_cast
  constructor <;> intro ht <;> constructor <;> first | linarith | constructor <;> linarith

theorem narrow_triangle {P : Polygon} (hi : inside P.body = 1) (hb : boundary P.body = 9)
    (hp : spanX P = 3) (hq : ends P = 3) : Unimodular P.body threeDelta.body := by
  have h := inside_nonempty (show 0 < inside P.body by omega)
  have ha := P.pick h
  rw [hi,hb] at ha
  obtain ⟨⟨hu,ha'⟩,⟨hv,ha''⟩⟩ := roof_saturation P h (by rw [hb,hp,hq]; norm_num)
    (by rw [hp,hq,ha]; norm_num)
  obtain ⟨r,b,ht⟩ := straight_roof P hp ha' hu
  obtain ⟨m,c,hl⟩ := straight_roof P.flip ((spanX_flip P).trans hp) ha'' hv
  rw [P.flip_extrema.1,P.flip_extrema.2] at hl
  have he : ∀ x y : ℝ, (x,y) ∈ P.body ↔
      (0 ≤ x-P.xmin ∧ x-P.xmin ≤ 3) ∧
      -((m:ℝ)*(x-P.xmin)+c) ≤ y ∧ y ≤ (r:ℝ)*(x-P.xmin)+b := by
    intro x y
    have hx : x ∈ Set.Icc (P.xmin:ℝ) P.xmax ↔ 0 ≤ x-P.xmin ∧ x-P.xmin ≤ 3 := by
      unfold spanX at hp
      rw [Set.mem_Icc]
      constructor <;> intro hx <;> constructor <;> linarith
    rw [← hx]
    have eq (hx' : x ∈ Set.Icc (P.xmin:ℝ) P.xmax) :
        (x,y) ∈ P.body ↔ -((m:ℝ)*(x-P.xmin)+c) ≤ y ∧ y ≤ (r:ℝ)*(x-P.xmin)+b := by
      rw [← hl x hx',← ht x hx',Polygon.roof,Polygon.roof,P.body_flip]
      exact Set.ext_iff.mp (fiber_eq (P := P.body) (compact_hull _) (convex_hull _)
        (P.proj.ge hx')) y
    exact ⟨fun hxy => ⟨P.proj.le ⟨_,hxy,rfl⟩,(eq (P.proj.le ⟨_,hxy,rfl⟩)).mp hxy⟩,
      fun ⟨hx',hxy⟩ => (eq hx').mpr hxy⟩
  have hmin := Set.left_mem_Icc.mpr (show (P.xmin : ℝ) ≤ P.xmax from Int.cast_le.mpr P.xmin_le_xmax)
  have hmax := Set.right_mem_Icc.mpr (show (P.xmin : ℝ) ≤ P.xmax from Int.cast_le.mpr P.xmin_le_xmax)
  have l : P.height P.xmin = (↑(b+c:ℤ):ℝ) := by
    rw [Polygon.height,ht _ hmin,hl _ hmin,Int.cast_add]
    ring
  have u : P.height P.xmax = (↑(b+c+3*(r+m):ℤ):ℝ) := by
    rw [Polygon.height,ht _ hmax,hl _ hmax,← spanX,hp]
    push_cast
    ring
  apply normal_triangle he
  · have h' := P.height_nonneg le_rfl P.xmin_le_xmax
    rw [l] at h'
    exact_mod_cast h'
  · have h' := P.height_nonneg P.xmin_le_xmax le_rfl
    rw [u] at h'
    exact_mod_cast h'
  rw [ends,l,u,← Int.cast_add] at hq
  have hn : b+c+(b+c+3*(r+m)) = 3 := by exact_mod_cast hq
  omega

theorem scott_equality_iff (P : Polygon) (hi : 0 < inside P.body) :
    boundary P.body = 2*inside P.body + 7 ↔ Unimodular P.body threeDelta.body := by
  constructor
  · intro he
    obtain ⟨Q,hq,hn⟩ := choose_narrow P
    rw [hq.counts.1] at hi he
    rw [hq.counts.2] at he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (scott_narrow hn hi).2 he
    exact hq.trans (narrow_triangle h₁ h₂ h₃ h₄)
  intro h
  rw [h.counts.1,h.counts.2,threeDelta_witness.1,threeDelta_witness.2.1]

theorem scott_exact (P : Polygon) (hi : 0 < inside P.body) :
    boundary P.body = 2*inside P.body + 7 ↔
      inside P.body = 1 ∧ boundary P.body = 9 ∧ Unimodular P.body threeDelta.body := by
  rw [scott_equality_iff P hi]
  exact ⟨fun h => ⟨h.counts.1.trans threeDelta_witness.1,h.counts.2.trans threeDelta_witness.2.1,h⟩,
    fun h => h.2.2⟩

end AlgebraicLifting.HStarV7
