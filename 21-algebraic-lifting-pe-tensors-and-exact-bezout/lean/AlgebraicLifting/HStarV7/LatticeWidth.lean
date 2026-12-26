import AlgebraicLifting.Intersection.PickTheorem
import Mathlib.Analysis.Normed.Affine.Isometry

/-! Integral affine equivalences and a minimum-width presentation of a polygon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open AlgebraicLifting.Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


/-- An invertible affine transformation of the plane carrying the standard
lattice bijectively onto itself. -/
structure GridMap where
  real : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)
  integer : (ℤ × ℤ) ≃ (ℤ × ℤ)
  agree : ∀ z, real (embed z) = embed (integer z)

namespace GridMap

def refl : GridMap := ⟨AffineEquiv.refl _ _,Equiv.refl _,fun _ => rfl⟩

def trans (A B : GridMap) : GridMap :=
  ⟨A.real.trans B.real,A.integer.trans B.integer,fun z => by
    change B.real (A.real (embed z)) = _
    rw [A.agree,B.agree]
    rfl⟩

def shear (m : ℤ) : GridMap where
  real := LinearEquiv.toAffineEquiv (show (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) from
    { toFun := fun z => (z.2 - m*z.1,z.1)
      invFun := fun z => (z.2,z.1 + m*z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by intro z w; ext <;> simp; ring
      map_smul' := by intro r z; ext <;> simp; ring })
  integer :=
    { toFun := fun z => (z.2 - m*z.1,z.1)
      invFun := fun z => (z.2,z.1 + m*z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  agree := by
    intro z
    change ((z.2 : ℝ) - m*z.1,(z.1 : ℝ)) = ((↑(z.2 - m*z.1 : ℤ) : ℝ),(z.1 : ℝ))
    push_cast
    rfl

def translate (a : ℤ × ℤ) : GridMap :=
  ⟨AffineEquiv.vaddConst ℝ (embed a),Equiv.addRight a,by
    intro z
    change embed z + embed a = embed (z+a)
    simp [embed]⟩

def reverseX : GridMap :=
  ⟨((LinearEquiv.neg ℝ (M := ℝ)).prodCongr (LinearEquiv.refl ℝ ℝ)).toAffineEquiv,
    (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ),by
    intro z
    change (-(z.1 : ℝ),(z.2 : ℝ)) = ((↑(-z.1) : ℝ),(z.2 : ℝ))
    rw [Int.cast_neg]⟩

def homeo (A : GridMap) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (AffineEquiv.toContinuousAffineEquiv A.real).toHomeomorph

theorem count_image (A : GridMap) (S : Set (ℝ × ℝ)) :
    count (A.real '' S) = count S := by
  have e : lattice (A.real '' S) = A.integer '' lattice S := by
    ext z
    obtain ⟨z,rfl⟩ := A.integer.surjective z
    rw [lattice,Set.mem_preimage,← A.agree]
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨z,show embed z ∈ S from A.real.injective he ▸ hx,rfl⟩
    rintro ⟨x,hx,he⟩
    exact ⟨embed z,show embed z ∈ S from A.integer.injective he ▸ (show embed x ∈ S from hx),rfl⟩
  rw [count,e,Set.ncard_image_of_injective _ A.integer.injective,count]

theorem transform (A : GridMap) (P : Polygon) :
    ∃ Q : Polygon, A.real '' P.body = Q.body := by
  refine ⟨⟨P.pts.image A.integer,P.ne.image _⟩,?_⟩
  change A.real.toAffineMap '' convexHull ℝ _ = convexHull ℝ (embed '' (↑(P.pts.image A.integer)))
  rw [AffineMap.image_convexHull,Finset.coe_image,Set.image_image,Set.image_image]
  exact congrArg (convexHull ℝ) (Set.image_congr fun z _ => A.agree z)

end GridMap

def Unimodular (S T : Set (ℝ × ℝ)) : Prop := ∃ A : GridMap, A.real '' S = T

variable {S T W : Set (ℝ × ℝ)}

theorem Unimodular.trans (h : Unimodular S T) (h' : Unimodular T W) : Unimodular S W := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := h'
  exact ⟨A.trans B,(Set.image_image B.real A.real S).symm⟩

theorem Unimodular.counts (h : Unimodular S T) :
    inside S = inside T ∧ boundary S = boundary T := by
  obtain ⟨A,rfl⟩ := h
  change count (interior S) = count (interior (A.homeo '' S)) ∧
    count (frontier S) = count (frontier (A.homeo '' S))
  rw [← Homeomorph.image_interior,← Homeomorph.image_frontier]
  exact ⟨(A.count_image _).symm,(A.count_image _).symm⟩

theorem Unimodular.full (h : Unimodular S T) (hi : (interior S).Nonempty) :
    (interior T).Nonempty := by
  obtain ⟨A,rfl⟩ := h
  change (interior (A.homeo '' S)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hi.image _

def spanX (P : Polygon) : ℝ := (P.xmax : ℝ) - P.xmin

theorem spanX_cast (P : Polygon) : spanX P = ((P.xmax-P.xmin).toNat : ℝ) := by
  rw [spanX,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr P.xmin_le_xmax),Int.cast_sub]

theorem spanX_flip (P : Polygon) : spanX P.flip = spanX P := by
  rw [spanX,spanX,P.flip_extrema.1,P.flip_extrema.2]

def Narrow (P : Polygon) : Prop := ∀ m : ℤ, ∃ z ∈ P.body, ∃ w ∈ P.body,
  spanX P ≤ (z.2 - (m : ℝ)*z.1) - (w.2 - (m : ℝ)*w.1)

/-- In a presentation of smallest horizontal lattice width, every integral
shear followed by coordinate exchange has at least the same width. -/
theorem choose_narrow (P : Polygon) :
    ∃ Q : Polygon, Unimodular P.body Q.body ∧ Narrow Q := by
  classical
  let good (k : ℕ) := ∃ Q : Polygon, Unimodular P.body Q.body ∧ spanX Q = k
  have hex : ∃ k, good k := ⟨_,P,⟨GridMap.refl,Set.image_id _⟩,spanX_cast P⟩
  obtain ⟨Q,hQ,he⟩ := Nat.find_spec hex
  refine ⟨Q,hQ,fun m => ?_⟩
  obtain ⟨R,hR⟩ := (GridMap.shear m).transform Q
  have hm : spanX Q ≤ spanX R := by
    rw [he,spanX_cast,Nat.cast_le]
    exact Nat.find_min' hex ⟨R,hQ.trans ⟨_,hR⟩,spanX_cast R⟩
  have hx := R.proj.ge (Set.right_mem_Icc.mpr (Int.cast_le.mpr R.xmin_le_xmax))
  have hy := R.proj.ge (Set.left_mem_Icc.mpr (Int.cast_le.mpr R.xmin_le_xmax))
  rw [← hR,Set.image_image] at hx hy
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨x,hx,y,hy,?_⟩
  unfold spanX at hm
  rw [← hx',← hy'] at hm
  exact hm

theorem spanX_two (P : Polygon) (hi : 0 < inside P.body) : 2 ≤ spanX P := by
  obtain ⟨⟨x,y⟩,h⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt hi :
    (lattice (interior P.body)).ncard ≠ 0)
  have hx := proj_interior P.proj (show ((x:ℝ),(y:ℝ)) ∈ interior P.body from h)
  have hl := Int.cast_lt.mp hx.1
  have hr := Int.cast_lt.mp hx.2
  rw [spanX,← Int.cast_sub]
  exact_mod_cast (show 2 ≤ P.xmax - P.xmin by omega)

end AlgebraicLifting.HStarV7
