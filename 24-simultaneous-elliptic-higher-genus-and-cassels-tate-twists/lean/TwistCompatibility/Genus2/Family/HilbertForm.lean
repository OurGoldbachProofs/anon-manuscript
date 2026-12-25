import TwistCompatibility.Genus2.Family.HilbertData
import TwistCompatibility.Genus2.Family.Pullback

namespace TwistCompatibility.Genus2.Curves.Hilbert

open Pullback
local notation "𝔹" => ZMod 2

/-- The three scalar matrices are [1] at infinity, [[0,1],[1,ε]] at odd p,
and [[1,0,1],[0,0,1],[1,1,0]] at two in the basis 3, 5, 2.
The vector coordinates use the Weil matrix I + 11ᵀ. -/
def weilRow (x : Word) (j i : ℕ) : 𝔹 :=
  x (4*j+i) + (x (4*j) + (x (4*j+1) + (x (4*j+2) + x (4*j+3))))

def output (p : ℕ) (x : Word) (k : ℕ) : 𝔹 :=
  let row := weilRow x
  let i := k%4
  if p = 0 then row 0 i
  else if p = 2 then
    if k/4 = 0 then row 0 i + row 2 i
    else if k/4 = 1 then row 2 i
    else row 0 i + row 1 i
  else if k/4 = 0 then row 1 i
  else if p%4 = 3 then row 0 i + row 1 i else row 0 i

def tensor (p : ℕ) : Word →ₗ[𝔹] (Fin (2*half p) → 𝔹) where
  toFun x i := output p x i.val
  map_add' := by
    intro x y
    funext i
    simp only [output, weilRow, Pi.add_apply]
    split_ifs <;> abel
  map_smul' := by
    intro c x
    funext i
    simp only [output, weilRow, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add]

def castBit (b : Bool) : 𝔹 := if b then 1 else 0

theorem castBit_add (a b : Bool) : castBit (a ^^ b) = castBit a + castBit b := by
  cases a <;> cases b <;> decide

theorem direction_value (x j i : ℕ) :
    castBit (direction x j i) = weilRow (bit x) j i := by
  simp only [direction,castBit_add]
  rfl

theorem coordinate_value (p x k : ℕ) :
    castBit (coordinate p x k) = output p (bit x) k := by
  simp only [coordinate,output,beq_iff_eq]
  split_ifs <;> simp only [castBit_add,direction_value]

theorem tensor_dual {c : Chart} (h : certified c = true) {x : ℕ} (hx : x ∈ c.rows) :
    tensor c.p (bit x) = bits (2*half c.p) (dual c.p x) := by
  simp only [certified,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  funext i
  change output c.p (bit x) i.val = castBit ((dual c.p x).testBit i.val)
  rw [h x hx i.val i.isLt,coordinate_value]

def perpendicular (c : Chart) : Prop :=
  ∀ v : Fin (2*half c.p) → 𝔹, v ∈ rowSpace _ c.rows ↔
    ∀ x ∈ c.rows, tensor c.p (bit x) ⬝ᵥ v = 0

theorem full_perpendicular {E : Curve} {c : Chart} (hb : LocalBasis E c)
    (h : certified c = true) : perpendicular c := by
  intro v
  rw [hb.2.2.2.2, LinearMap.mem_ker, Matrix.mulVecLin_apply,funext_iff]
  constructor
  · intro hv x hx
    rw [tensor_dual h hx]
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := dual c.p) hx)
    rw [←hi]
    exact hv i
  · intro hv i
    change bits (2*half c.p) ((c.rows.map (dual c.p)).get i) ⬝ᵥ v = 0
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.get_mem (c.rows.map (dual c.p)) i)
    rw [←he,←tensor_dual h hx]
    exact hv x hx

theorem all_perpendicular :
    (∀ c ∈ CurveH.charts, perpendicular c) ∧
    (∀ c ∈ CurveG.charts, perpendicular c) ∧
    (∀ c ∈ CurveD.charts, perpendicular c) ∧
    (∀ c ∈ CurveF.charts, perpendicular c) :=
  ⟨fun c h => full_perpendicular (CurveH.descent.localBases c h)
      (List.all_eq_true.mp chart_coordinates.1 c h),
    fun c h => full_perpendicular (CurveG.descent.localBases c h)
      (List.all_eq_true.mp chart_coordinates.2.1 c h),
    fun c h => full_perpendicular (CurveD.descent.localBases c h)
      (List.all_eq_true.mp chart_coordinates.2.2.1 c h),
    fun c h => full_perpendicular (CurveF.descent.localBases c h)
      (List.all_eq_true.mp chart_coordinates.2.2.2 c h)⟩

end TwistCompatibility.Genus2.Curves.Hilbert
