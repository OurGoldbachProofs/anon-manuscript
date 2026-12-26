import AlgebraicLifting.HStarV7.ScottEstimate

/-! Explicit sharp and hollow lattice triangles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open AlgebraicLifting.Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


def rightTriangle (w h : ℕ) : Polygon :=
  ⟨{(0,0),((w : ℤ),0),(0,(h : ℤ))},by simp⟩

theorem triangle_mem {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (x y : ℝ) :
    (x,y) ∈ (rightTriangle w h).body ↔ 0 ≤ x ∧ 0 ≤ y ∧
      (h:ℝ)*x + w*y ≤ (w:ℝ)*h := by
  let P := (rightTriangle w h).body
  have hw' : 0 < (w:ℝ) := by positivity
  have hh' : 0 < (h:ℝ) := by positivity
  constructor
  · let S := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (h:ℝ)*p.1 + w*p.2 ≤ (w:ℝ)*h}
    have hs : Convex ℝ S := by
      rintro ⟨a,b⟩ ⟨ha,hb,hab⟩ ⟨c,d⟩ ⟨hc,hd,hcd⟩ s t h₁ h₂ hst
      exact ⟨add_nonneg (mul_nonneg h₁ ha) (mul_nonneg h₂ hc),
        add_nonneg (mul_nonneg h₁ hb) (mul_nonneg h₂ hd),
        show (h:ℝ)*(s*a+t*c) + w*(s*b+t*d) ≤ (w:ℝ)*h by
          linarith only [mul_le_mul_of_nonneg_left hab h₁,mul_le_mul_of_nonneg_left hcd h₂,
            congrArg (fun z => z * ((w:ℝ)*h)) hst]⟩
    have hp : P ⊆ S := by
      apply convexHull_min _ hs
      rintro _ ⟨p,hp,rfl⟩
      simp only [rightTriangle,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp [S,embed,mul_comm]
      positivity
    exact fun hz => hp hz
  rintro ⟨hx,hy,hxy⟩
  have h₀ : ((0:ℝ),(0:ℝ)) ∈ P := by
    simpa [embed,P,Polygon.body] using mem_hull (V := (rightTriangle w h).pts) (v := (0,0)) (by simp [rightTriangle])
  have h₁ : ((w:ℝ),(0:ℝ)) ∈ P := by
    simpa [embed,P,Polygon.body] using mem_hull (V := (rightTriangle w h).pts) (v := (w,0)) (by simp [rightTriangle])
  have h₂ : ((0:ℝ),(h:ℝ)) ∈ P := by
    simpa [embed,P,Polygon.body] using mem_hull (V := (rightTriangle w h).pts) (v := (0,h)) (by simp [rightTriangle])
  have hwx : x ≤ w := (mul_le_mul_iff_right₀ hh').mp (by linarith [mul_nonneg hw'.le hy])
  let m := -(h:ℝ)/w
  have he : m * w + h = 0 := by rw [show m = _ from rfl,div_mul_cancel₀ _ hw'.ne',neg_add_cancel]
  have hk : IsCompact P := compact_hull _
  have hc : Convex ℝ P := convex_hull _
  have hx' : x ∈ Prod.fst '' P := proj_Icc hc (a := 0) (b := w)
    ⟨_,h₀,rfl⟩ ⟨_,h₁,rfl⟩ ⟨hx,hwx⟩
  apply (fiber_eq hk hc hx').ge
  refine ⟨(lower_le hk (chord_mem hc (a := 0) (b := w) (m := 0) (c := 0)
    (by simpa using h₀) (by simpa using h₁) ⟨hx,hwx⟩)).trans (by simpa using hy),?_⟩
  apply le_trans _ (le_upper hk (chord_mem hc (a := 0) (b := w) (m := m) (c := h)
    (by simpa using h₂) (by rwa [he]) ⟨hx,hwx⟩))
  exact (mul_le_mul_iff_right₀ hw').mp (by linarith only [congrArg (fun z => z*x) he,hxy])

def threeDelta := rightTriangle 3 3

theorem threeDelta_mem (x y : ℝ) :
    (x,y) ∈ threeDelta.body ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ 3-x := by
  rw [threeDelta,triangle_mem (by decide) (by decide)]
  norm_num
  intro _ _
  constructor <;> intro h <;> linarith

theorem threeDelta_inside : inside threeDelta.body = 1 := by
  have e : lattice (interior threeDelta.body) = {(1,1)} := by
    ext ⟨x,y⟩
    change ((x:ℝ),(y:ℝ)) ∈ interior threeDelta.body ↔ _
    constructor
    · intro h
      have ha : (x:ℝ) ∈ interior {t : ℝ | (t,(y:ℝ)) ∈ threeDelta.body} :=
        mem_interior_iff_mem_nhds.mpr ((continuous_id'.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h))
      have hb : (y:ℝ) ∈ interior {t : ℝ | ((x:ℝ),t) ∈ threeDelta.body} :=
        mem_interior_iff_mem_nhds.mpr ((continuous_const.prodMk continuous_id').continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h))
      have hx : (x:ℝ) ∈ interior (Set.Ici (0:ℝ)) :=
        interior_mono (s := {t : ℝ | (t,(y:ℝ)) ∈ threeDelta.body})
          (t := Set.Ici 0) (fun u ht => ((threeDelta_mem u _).mp ht).1) ha
      have hy : (y:ℝ) ∈ interior (Set.Icc 0 (3-(x:ℝ))) :=
        interior_mono (s := {t : ℝ | ((x:ℝ),t) ∈ threeDelta.body})
          (t := Set.Icc 0 (3-(x:ℝ))) (fun u ht => ((threeDelta_mem _ u).mp ht).2) hb
      rw [interior_Ici,Set.mem_Ioi] at hx
      rw [interior_Icc,Set.mem_Ioo] at hy
      have hx' : 0 < x := by exact_mod_cast hx
      have hy' : 0 < y ∧ y < 3-x := by exact_mod_cast hy
      exact Set.mem_singleton_iff.mpr (Prod.ext (by change x = 1; omega) (by change y = 1; omega))
    intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    let S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.2 < 3-z.1}
    have hs : IsOpen S := by
      change IsOpen ({z : ℝ × ℝ | 0 < z.1} ∩ ({z | 0 < z.2} ∩ {z | z.2 < 3-z.1}))
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd (show Continuous (fun z : ℝ × ℝ => 3-z.1) by fun_prop)))
    exact interior_maximal (show S ⊆ threeDelta.body from fun ⟨x,y⟩ hz =>
      (threeDelta_mem x y).mpr ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hs (by norm_num [S])
  rw [inside,count,e,Set.ncard_singleton]

theorem threeDelta_count : count threeDelta.body = 10 := by
  let T : Finset (ℤ × ℤ) :=
    {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)}
  have e : lattice threeDelta.body = (T : Set _) := by
    ext ⟨x,y⟩
    change ((x:ℝ),(y:ℝ)) ∈ threeDelta.body ↔ _
    rw [threeDelta_mem]
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    norm_cast
    omega
  rw [count,e,Set.ncard_coe_finset]
  decide +kernel

theorem threeDelta_witness : inside threeDelta.body = 1 ∧ boundary threeDelta.body = 9 ∧
    volume.real threeDelta.body = 9/2 ∧ count threeDelta.body = 10 := by
  have hi := threeDelta_inside
  have ht := threeDelta_count
  have hb := threeDelta.count_partition
  have ha := threeDelta.pick (inside_nonempty (by omega))
  have h : boundary threeDelta.body = 9 := by omega
  rw [hi,h] at ha
  norm_num at ha
  exact ⟨hi,h,by linarith,ht⟩

/-- Hollow examples of every boundary size at least three. -/
theorem scott_hollow (n : ℕ) (hn : 0 < n) :
    inside (rightTriangle 1 n).body = 0 ∧ boundary (rightTriangle 1 n).body = n+2 := by
  let P := rightTriangle 1 n
  have e : lattice P.body =
      insert (1,0) ((fun i : ℤ => ((0:ℤ),i)) '' Set.Icc 0 (n:ℤ)) := by
    ext ⟨x,y⟩
    change ((x:ℝ),(y:ℝ)) ∈ P.body ↔ _
    rw [show P = _ from rfl,triangle_mem Nat.one_pos hn]
    simp only [Set.mem_insert_iff,Prod.mk.injEq,Set.mem_image,Set.mem_Icc,Nat.cast_one,one_mul]
    norm_cast
    constructor
    · rintro ⟨hx,hy,hxy⟩
      have h : x ≤ 1 := (mul_le_mul_iff_right₀ (by omega : (0:ℤ) < n)).mp (by omega)
      rcases h.eq_or_lt with rfl|hlt
      · left; exact ⟨rfl,by omega⟩
      right
      have hx' : x = 0 := by omega
      subst x
      exact ⟨y,⟨hy,by omega⟩,rfl,rfl⟩
    rintro (⟨rfl,rfl⟩|⟨z,⟨hz,hz'⟩,rfl,rfl⟩) <;> simp [*]
  have hi : inside P.body = 0 := by
    by_contra! h
    have ht := spanX_two P (Nat.pos_of_ne_zero h)
    have hp : (P.xmax:ℝ) ≤ 1 := by
      obtain ⟨y,hy,hy'⟩ := P.integral_xmax.1
      rw [← hy']
      have t := (triangle_mem Nat.one_pos hn y.1 y.2).mp hy
      norm_num at t
      exact (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) by positivity)).mp (by linarith)
    have hl : 0 ≤ (P.xmin:ℝ) := by
      obtain ⟨y,hy,hy'⟩ := P.integral_xmin.1
      rw [← hy']
      exact ((triangle_mem Nat.one_pos hn y.1 y.2).mp hy).1
    unfold spanX at ht
    linarith
  have hc : count P.body = n+2 := by
    rw [count,e,Set.ncard_insert_of_notMem (by simp) ((Set.finite_Icc ..).image _),
      Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    rw [← Finset.coe_Icc,Set.ncard_coe_finset,Int.card_Icc]
    omega
  rw [P.count_partition,hi,zero_add] at hc
  exact ⟨hi,hc⟩

end AlgebraicLifting.HStarV7
