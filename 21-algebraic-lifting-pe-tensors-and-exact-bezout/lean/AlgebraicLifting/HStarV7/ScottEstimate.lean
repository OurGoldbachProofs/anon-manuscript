import AlgebraicLifting.HStarV7.ChordArea

/-! Scott's inequality and simultaneous saturation of the two roof bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open AlgebraicLifting.Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


theorem upper_count (P : Polygon) :
    P.upperLength ≤ spanX P ∧ (P.upperLength = spanX P →
      ∀ i ∈ Finset.Ioc P.xmin P.xmax, ∃ z : ℤ, P.roof i = z) := by
  classical
  have h : spanX P = ((Finset.Ioc P.xmin P.xmax).card : ℝ) := by
    rw [Int.card_Ioc,spanX_cast]
  rw [Polygon.upperLength,Finset.sum_boole,h,Nat.cast_le,Nat.cast_inj,
    Finset.card_filter_eq_iff]
  exact ⟨Finset.card_filter_le _ _,id⟩

theorem perimeter_bound (P : Polygon) (hi : (interior P.body).Nonempty) :
    (boundary P.body : ℝ) ≤ 2 * spanX P + ends P := by
  have h := (upper_count P.flip).1
  rw [spanX_flip] at h
  rw [← P.perimeter_eq_boundary hi,Polygon.perimeter,ends]
  linarith only [h,(upper_count P).1]

theorem roof_saturation (P : Polygon) (hi : (interior P.body).Nonempty)
    (hb : (boundary P.body : ℝ) = 2 * spanX P + ends P)
    (ha : spanX P * ends P = 2 * volume.real P.body) :
    (P.upperLength = spanX P ∧ spanX P*(P.roof P.xmin+P.roof P.xmax) = 2*P.upperArea) ∧
    (P.flip.upperLength = spanX P.flip ∧
      spanX P.flip*(P.flip.roof P.flip.xmin+P.flip.roof P.flip.xmax) = 2*P.flip.upperArea) := by
  have hl := (upper_count P.flip).1
  have hr := roof_base P.flip
  rw [spanX_flip] at hl
  rw [spanX_flip,P.flip_extrema.1,P.flip_extrema.2] at hr ⊢
  rw [← P.perimeter_eq_boundary hi,Polygon.perimeter,ends] at hb
  rw [P.area,ends,Polygon.height,Polygon.height] at ha
  have hu := (upper_count P).1
  have hv := roof_base P
  constructor <;> constructor <;> linarith

theorem scott_arithmetic {i b p q : ℤ} {A : ℝ}
    (hi : 1 ≤ i) (hp : 2 ≤ p) (hq : 0 ≤ q)
    (hb : (b : ℝ) ≤ 2*p+q) (ha : (p : ℝ)*q ≤ 2*A)
    (hn : (q : ℝ) ≤ p → (p : ℝ)*(p+q) ≤ 4*A)
    (he : 2*A = 2*i+b-2) :
    b ≤ 2*i+7 ∧ (b = 2*i+7 → i = 1 ∧ b = 9 ∧ p = 3 ∧ q = 3) := by
  suffices h : 2*i+7 ≤ b → i = 1 ∧ b = 9 ∧ p = 3 ∧ q = 3 by
    exact ⟨by by_contra! h'; have := h h'.le; omega,fun hh => h hh.ge⟩
  intro hl
  have h₀ : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have h₁ : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₂ : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₃ : 2*(i:ℝ)+7 ≤ b := by exact_mod_cast hl
  have h₄ : (p : ℝ) < 4 := by
    by_contra! h
    by_cases hs : (q:ℝ) ≤ p
    · linarith only [sq_nonneg ((p:ℝ)-4),mul_nonneg (sub_nonneg.mpr h) h₂,hn hs,hb,he,h₃]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ (q:ℝ)-4 by linarith),hb,ha,he,h₃]
  have h₅ : (p : ℝ) ≠ 2 := by intro h; rw [h] at hb ha; linarith
  have h₆ : p < 4 := by exact_mod_cast h₄
  have h₇ : p ≠ 2 := by exact_mod_cast h₅
  have h₈ : p = 3 := by omega
  subst p
  norm_num at hb ha
  exact ⟨by exact_mod_cast (show (i:ℝ) = 1 by linarith),
    by exact_mod_cast (show (b:ℝ) = 9 by linarith),rfl,
    by exact_mod_cast (show (q:ℝ) = 3 by linarith)⟩

theorem inside_nonempty {P : Polygon} (hi : 0 < inside P.body) : (interior P.body).Nonempty := by
  obtain ⟨z,hz⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt hi :
    (lattice (interior P.body)).ncard ≠ 0)
  exact ⟨embed z,hz⟩

theorem scott_narrow {P : Polygon} (hn : Narrow P) (hi : 0 < inside P.body) :
    boundary P.body ≤ 2*inside P.body + 7 ∧
      (boundary P.body = 2*inside P.body + 7 →
        inside P.body = 1 ∧ boundary P.body = 9 ∧ spanX P = 3 ∧ ends P = 3) := by
  have h := inside_nonempty hi
  obtain ⟨q,hq⟩ := ends_integral P
  let p := P.xmax - P.xmin
  have hp : spanX P = (p : ℝ) := by simp [spanX,p]
  have hh := spanX_two P hi
  have hq₀ : 0 ≤ (q:ℝ) := hq ▸ ends_nonneg P
  have hp₀ : 2 ≤ (p:ℝ) := hp ▸ hh
  have ht := scott_arithmetic (i := (inside P.body : ℤ)) (b := (boundary P.body : ℤ))
    (p := p) (q := q) (A := volume.real P.body) (by omega)
    (by exact_mod_cast hp₀) (by exact_mod_cast hq₀)
    (by rw [Int.cast_natCast,← hp,← hq]; exact perimeter_bound P h)
    (by rw [← hp,← hq]; exact double_base P)
    (by rw [← hp,← hq]; exact narrow_area hn (by linarith))
    (by rw [Int.cast_natCast,Int.cast_natCast]; exact P.pick h)
  rw [hp,hq]
  constructor
  · omega
  intro he
  obtain ⟨hi',hb',hp',hq'⟩ := ht.2 (by omega)
  exact ⟨by omega,by omega,by exact_mod_cast hp',by exact_mod_cast hq'⟩

/-- Scott's bound for every finite nonempty lattice presentation,
including presentations with redundant points. -/
theorem scott_bound (P : Polygon) (hi : 0 < inside P.body) :
    boundary P.body ≤ 2*inside P.body + 7 := by
  obtain ⟨Q,hq,hn⟩ := choose_narrow P
  rw [hq.counts.1] at hi ⊢
  rw [hq.counts.2]
  exact (scott_narrow hn hi).1

theorem scott_one (P : Polygon) (hi : inside P.body = 1) :
    boundary P.body ≤ 9 ∧ volume.real P.body ≤ 9/2 ∧ count P.body ≤ 10 := by
  have h := scott_bound P (by omega)
  have h' : (boundary P.body : ℝ) ≤ 9 := by exact_mod_cast (show boundary P.body ≤ 9 by omega)
  have he := P.pick (inside_nonempty (by omega))
  rw [hi,Nat.cast_one] at he
  rw [P.count_partition]
  exact ⟨by omega,by linarith,by omega⟩

end AlgebraicLifting.HStarV7
