import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Occurrences of a position form one directed cycle, ordered by stage. -/

namespace GraphMatroidZenith
open Finset

structure SwitchOrder (I : Type) (k s : ℕ) where
  slot : I → Fin k
  time : I → Fin s
  side : I → Fin 2
  sameSlot : ∀ {x y}, slot x = slot y → time x = time y → x = y
  sameSide : ∀ {x y}, side x = side y → time x = time y → x = y

variable {I : Type} {k s : ℕ} (C : SwitchOrder I k s)

def IsFirstSwitch (x : I) : Prop :=
  ∀ z, C.slot z = C.slot x → C.time x ≤ C.time z

def PriorSwitch (x y : I) : Prop :=
  C.slot x = C.slot y ∧ ((C.time x < C.time y ∧
    ∀ z, C.slot z = C.slot y → C.time z < C.time y → C.time z ≤ C.time x) ∨
    (IsFirstSwitch C y ∧ ∀ z, C.slot z = C.slot y → C.time z ≤ C.time x))

theorem prior_unique {x x' y : I} (h : PriorSwitch C x y) (h' : PriorSwitch C x' y) :
    x = x' := by
  apply C.sameSlot (h.1.trans h'.1.symm)
  rcases h with ⟨hx,⟨h₀,h₁⟩|⟨h₀,h₁⟩⟩ <;> rcases h' with ⟨hx',⟨h₂,h₃⟩|⟨h₂,h₃⟩⟩
  · exact le_antisymm (h₃ x hx h₀) (h₁ x' hx' h₂)
  · exact False.elim (h₀.not_ge (h₂ x hx))
  · exact False.elim (h₂.not_ge (h₀ x' hx'))
  · exact le_antisymm (h₃ x hx) (h₁ x' hx')

theorem prior_ne {x y z : I} (h : PriorSwitch C x y) (hz : C.slot z = C.slot y)
    (hne : z ≠ y) : x ≠ y := by
  rintro rfl
  rcases h.2 with ⟨h₁,_⟩|⟨h₁,h₂⟩
  · exact lt_irrefl _ h₁
  · exact hne (C.sameSlot hz (le_antisymm (h₂ z hz) (h₁ z hz)))

variable [Fintype I]

theorem prior_exists (y : I) : ∃ x, PriorSwitch C x y := by
  classical
  by_cases h : IsFirstSwitch C y
  · obtain ⟨x,hx,hmax⟩ := exists_max_image (univ.filter fun x => C.slot x = C.slot y)
      C.time ⟨y,by simp⟩
    exact ⟨x,(mem_filter.mp hx).2,Or.inr ⟨h,fun z hz => hmax z (by simp [hz])⟩⟩
  · unfold IsFirstSwitch at h
    push Not at h
    obtain ⟨x,hx,hmax⟩ := exists_max_image
      (univ.filter fun x => C.slot x = C.slot y ∧ C.time x < C.time y) C.time
      (by simpa only [filter_nonempty_iff,mem_univ,true_and] using h)
    obtain ⟨hs,ht⟩ := (mem_filter.mp hx).2
    exact ⟨x,hs,Or.inl ⟨ht,fun z hz hlt => hmax z (by simp [hz,hlt])⟩⟩

theorem later_exists (x : I) : ∃ y, PriorSwitch C x y := by
  classical
  by_cases h : ∀ z, C.slot z = C.slot x → C.time z ≤ C.time x
  · obtain ⟨y,hy,hmin⟩ := exists_min_image (univ.filter fun y => C.slot y = C.slot x)
      C.time ⟨x,by simp⟩
    have hs := (mem_filter.mp hy).2
    refine ⟨y,hs.symm,Or.inr ⟨?_,?_⟩⟩
    · intro z hz
      exact hmin z (mem_filter.mpr ⟨mem_univ _,hz.trans hs⟩)
    · exact fun z hz => h z (hz.trans hs)
  · push Not at h
    obtain ⟨y,hy,hmin⟩ := exists_min_image
      (univ.filter fun y => C.slot y = C.slot x ∧ C.time x < C.time y) C.time
      (by simpa only [filter_nonempty_iff,mem_univ,true_and] using h)
    obtain ⟨hs,ht⟩ := (mem_filter.mp hy).2
    refine ⟨y,hs.symm,Or.inl ⟨ht,?_⟩⟩
    intro z hz hlt
    exact le_of_not_gt fun hgt => hlt.not_ge (hmin z (mem_filter.mpr
      ⟨mem_univ _,hz.trans hs,hgt⟩))

noncomputable def priorSwitch (y : I) : I := (prior_exists C y).choose

theorem priorSwitch_spec (y : I) : PriorSwitch C (priorSwitch C y) y :=
  (prior_exists C y).choose_spec

theorem priorSwitch_bijective : Function.Bijective (priorSwitch C) := by
  have hs : Function.Surjective (priorSwitch C) := by
    intro x
    obtain ⟨y,hy⟩ := later_exists C x
    exact ⟨y,prior_unique C (priorSwitch_spec C y) hy⟩
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

theorem switch_const {R : Type} (f : I → R) (h : ∀ y, f y = f (priorSwitch C y))
    (x : I) (hfirst : IsFirstSwitch C x) (z : I) (hz : C.slot z = C.slot x) :
    f z = f x := by
  classical
  by_contra bad
  obtain ⟨y,hy,hmin⟩ := exists_min_image
    (univ.filter fun y => C.slot y = C.slot x ∧ f y ≠ f x) C.time ⟨z,by simp [hz,bad]⟩
  obtain ⟨hs,he⟩ := (mem_filter.mp hy).2
  obtain ⟨hp,⟨hlt,_⟩|⟨h0,_⟩⟩ := priorSwitch_spec C y
  · apply hlt.not_ge
    exact hmin _ (mem_filter.mpr ⟨mem_univ _,hp.trans hs,fun e => he ((h y).trans e)⟩)
  · exact he (congrArg f (C.sameSlot hs
      (le_antisymm (h0 x hs.symm) (hfirst y hs))))

variable [DecidableEq I] {K : Type} [Field K]

noncomputable def cycleIncidence (K : Type) [Field K] : Matrix I I K :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if priorSwitch C i = j then 1 else 0

theorem incidence_mul (x : I → K) (i : I) :
    (cycleIncidence C K).mulVec x i = x i - x (priorSwitch C i) := by
  simp [Matrix.mulVec,dotProduct,cycleIncidence,sub_mul,ite_mul,sum_sub_distrib]

theorem incidence_param (x c : I → K) :
    (cycleIncidence C K).mulVec x = (cycleIncidence C K).mulVec c ↔
      ∃ y : Fin k → K, ∀ i, x i = y (C.slot i) + c i := by
  classical
  constructor
  · intro he
    have h : ∀ i, x i - c i = x (priorSwitch C i) - c (priorSwitch C i) := by
      intro i
      have e := congrFun he i
      rw [incidence_mul, incidence_mul] at e
      linear_combination e
    have hc (j : Fin k) : ∃ a : K, ∀ z, C.slot z = j → x z = a + c z := by
      by_cases hj : ∃ z, C.slot z = j
      · obtain ⟨w,hw⟩ := hj
        obtain ⟨u,hu,hmin⟩ := exists_min_image (univ.filter fun u => C.slot u = j) C.time
          ⟨w,by simp [hw]⟩
        have hu' := (mem_filter.mp hu).2
        have hfirst : IsFirstSwitch C u := fun z hz =>
          hmin z (mem_filter.mpr ⟨mem_univ _,hz.trans hu'⟩)
        exact ⟨x u - c u,fun z hz => sub_eq_iff_eq_add.mp
          (switch_const C (fun i => x i - c i) h u hfirst z (hz.trans hu'.symm))⟩
      · exact ⟨0,fun z hz => False.elim (hj ⟨z,hz⟩)⟩
    choose y hy using hc
    exact ⟨y,fun i => hy _ i rfl⟩
  · rintro ⟨y,hy⟩
    funext i
    rw [incidence_mul,incidence_mul,hy,hy,(priorSwitch_spec C i).1,add_sub_add_left_eq_sub]

end GraphMatroidZenith
