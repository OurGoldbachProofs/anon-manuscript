import AlgebraicLifting.HStarV7.Scott

/-! Lattice coordinates adapted to the first open column of a hollow polygon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise

variable {P : Polygon}

theorem gap (hf : (interior P.body).Nonempty) (hi : inside P.body = 0)
    {x : ℤ} (hx : P.xmin < x ∧ x < P.xmax) :
    ∃ k : ℤ, ∀ y : ℝ, ((x:ℝ),y) ∈ P.body → (k:ℝ) ≤ y ∧ y ≤ (k:ℝ)+1 := by
  have hx' : (x:ℝ) ∈ Set.Ioo (P.xmin : ℝ) P.xmax :=
    ⟨Int.cast_lt.mpr hx.1,Int.cast_lt.mpr hx.2⟩
  let b := -upper (mirror '' P.body) x
  refine ⟨⌊b⌋,fun y hy => ⟨(Int.floor_le _).trans (lower_le (compact_hull _) hy),?_⟩⟩
  by_contra! h
  have hy' : embed (x,⌊b⌋+1) ∈ interior P.body := by
    change (↑(⌊b⌋+1 : ℤ) : ℝ) ∈ {t | ((x:ℝ),t) ∈ interior P.body}
    rw [interior_fiber (P := P.body) (compact_hull _) (convex_hull _) hf P.proj hx',Int.cast_add,Int.cast_one]
    exact ⟨Int.lt_floor_add_one _,h.trans_le (le_upper (compact_hull _) hy)⟩
  have he : (lattice (interior P.body)).Finite :=
    P.finite_lattice.subset (Set.preimage_mono interior_subset)
  exact ((Set.ncard_pos he).mpr ⟨_,hy'⟩).ne' hi

def straighten (a b m : ℤ) := GridMap.normal a (-m) (-b)

theorem straighten_apply (a b m : ℤ) (x y : ℝ) :
    (straighten a b m).real (x,y) = (x-a,y-b-m*(x-a)) := by
  rw [straighten,normal_apply]
  push_cast
  ext <;> simp
  ring

structure Strip (S : Set (ℝ × ℝ)) (p l : ℝ) : Prop where
  convex : Convex ℝ S
  hull : ∀ T, Convex ℝ T → (∀ i j : ℤ, ((i:ℝ),(j:ℝ)) ∈ S → ((i:ℝ),(j:ℝ)) ∈ T) → S ⊆ T
  left : (0,0) ∈ S
  top : (0,l) ∈ S
  right : ∃ y : ℝ, (p,y) ∈ S
  rangeX : ∀ x y : ℝ, (x,y) ∈ S → 0 ≤ x ∧ x ≤ p
  rangeY : ∀ y : ℝ, (0,y) ∈ S → 0 ≤ y ∧ y ≤ l
  first : ∀ y : ℝ, (1,y) ∈ S → 0 ≤ y ∧ y ≤ 1
  last : ∃ c : ℝ, ∀ y : ℝ, (p-1,y) ∈ S → c ≤ y ∧ y ≤ c+1
  narrow : ∀ m : ℤ, ∃ x y z w : ℝ, (x,y) ∈ S ∧ (z,w) ∈ S ∧ p ≤ (y-m*x)-(w-m*z)

theorem hull_grid (A : GridMap) (T : Set (ℝ × ℝ)) (hc : Convex ℝ T)
    (ht : ∀ i j : ℤ, ((i:ℝ),(j:ℝ)) ∈ A.real '' P.body → ((i:ℝ),(j:ℝ)) ∈ T) :
    A.real '' P.body ⊆ T := by
  change A.real.toAffineMap '' convexHull ℝ _ ⊆ T
  rw [AffineMap.image_convexHull]
  refine convexHull_min ?_ hc
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  change A.real (embed v) ∈ T
  rw [A.agree]
  apply ht
  exact ⟨embed v,mem_hull hv,A.agree v⟩

theorem image_convex (A : GridMap) (P : Polygon) : Convex ℝ (A.real '' P.body) := by
  obtain ⟨Q,hq⟩ := A.transform P
  rw [hq]
  exact convex_hull _

theorem end_column (P : Polygon) (a : ℤ) (ha : a = P.xmin ∨ a = P.xmax) :
    ∃ b l : ℤ, 0 ≤ l ∧ (∀ y : ℝ, ((a:ℝ),y) ∈ P.body ↔ (b:ℝ) ≤ y ∧ y ≤ b+(l:ℝ)) := by
  have h : integralHeight P.body a ∧ integralHeight P.flip.body a := by
    rcases ha with rfl|rfl
    · exact ⟨P.integral_xmin, P.flip_extrema.1 ▸ P.flip.integral_xmin⟩
    exact ⟨P.integral_xmax, P.flip_extrema.2 ▸ P.flip.integral_xmax⟩
  obtain ⟨⟨hp,r,hr⟩,_,s,hs⟩ := h
  rw [P.body_flip] at hs
  have hn := lower_le (P := P.body) (compact_hull _) (upper_mem (compact_hull _) hp)
  rw [hs,hr] at hn
  refine ⟨-s,r+s,by exact_mod_cast (show 0 ≤ (r:ℝ)+s by linarith),fun y => ?_⟩
  change y ∈ {t | ((a:ℝ),t) ∈ P.body} ↔ _
  rw [fiber_eq (P := P.body) (compact_hull _) (convex_hull _) hp,hs,hr,Int.cast_neg,Int.cast_add,
    show -(s:ℝ)+(r+s) = r by ring]
  rfl

theorem straight_strip (hf : (interior P.body).Nonempty) (hi : inside P.body = 0)
    (hn : Narrow P) (hp : P.xmin+2 ≤ P.xmax) :
    ∃ (S : Set (ℝ × ℝ)) (l : ℝ), Unimodular P.body S ∧ Strip S (spanX P) l := by
  obtain ⟨b,l,hl,hb⟩ := end_column P P.xmin (Or.inl rfl)
  obtain ⟨k,hk⟩ := gap hf hi (x := P.xmin+1) (by omega)
  obtain ⟨j,hj⟩ := gap hf hi (x := P.xmax-1) (by omega)
  let m := k-b
  let A := straighten P.xmin b m
  let S := A.real '' P.body
  have eq (x y : ℝ) :
      (x,y) ∈ S ↔ (x+P.xmin,y+b+m*x) ∈ P.body := by
    have h : A.real (x+P.xmin,y+b+m*x) = (x,y) := by
      rw [show A = _ from rfl,straighten_apply]
      ext <;> simp
      ring
    constructor
    · rintro ⟨w,hw,he⟩
      exact A.real.injective (he.trans h.symm) ▸ hw
    exact fun h' => ⟨_,h',h⟩
  have el (y : ℝ) : (0,y) ∈ S ↔ 0 ≤ y ∧ y ≤ l := by
    rw [eq,zero_add,mul_zero,add_zero,hb]
    constructor <;> intro h <;> constructor <;> linarith
  refine ⟨S,l,⟨A,rfl⟩,image_convex A P,hull_grid A,
    (el _).mpr ⟨le_rfl,by exact_mod_cast hl⟩,
    (el _).mpr ⟨by exact_mod_cast hl,le_rfl⟩,?_,?_,fun _ => (el _).mp,?_,?_,?_⟩
  · obtain ⟨⟨x,y⟩,hy,rfl'⟩ := P.integral_xmax.1
    change x = _ at rfl'
    subst x
    exact ⟨_,_,hy,straighten_apply _ _ _ _ _⟩
  · intro x y hz
    have h := P.proj.le (show x+P.xmin ∈ Prod.fst '' P.body from ⟨_,(eq x y).mp hz,rfl⟩)
    unfold spanX
    constructor <;> linarith [h.1,h.2]
  · intro y hy
    rw [Int.cast_add,Int.cast_one,add_comm (P.xmin:ℝ)] at hk
    have h := hk _ ((eq 1 y).mp hy)
    unfold m at h
    rw [Int.cast_sub] at h
    constructor <;> linarith
  · refine ⟨j-(b:ℝ)-m*(spanX P-1),fun y hy => ?_⟩
    rw [Int.cast_sub,Int.cast_one,show (P.xmax:ℝ)-1 = spanX P-1+P.xmin by
      unfold spanX; ring] at hj
    have h := hj _ ((eq _ _).mp hy)
    constructor <;> linarith
  intro t
  obtain ⟨⟨x,y⟩,hy,⟨z,w⟩,hw,hh⟩ := hn (t+m)
  rw [Int.cast_add] at hh
  refine ⟨x-P.xmin,y-b-m*(x-P.xmin),z-P.xmin,w-b-m*(z-P.xmin),
    ⟨_,hy,straighten_apply _ _ _ _ _⟩,⟨_,hw,straighten_apply _ _ _ _ _⟩,?_⟩
  dsimp only at hh
  linarith

end AlgebraicLifting.StapledonAll
