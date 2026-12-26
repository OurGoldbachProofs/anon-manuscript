import AlgebraicLifting.HStarV7.RefineWindow

/-! Strip integral coordinates, change frame, and put back the endpoint
digits prescribed by the new half-open convention. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

namespace Stellar
variable {β ι : Type} [Fintype β] {F : Frame β ι} {q : Space ι}
  {m : β → Prop} {k : ℕ} {z : β → ℝ}

def coordsOf (y : markedBox F m q k) := F.coord (castGrid y.val.val)

def residueOf (y : markedBox F m q k) := trim ∘ coordsOf y

theorem marked_zero (y : markedBox F m q k) (j : β) (hj : m j) :
    trim (coordsOf y j) = 0 :=
  trim_zero.mpr ((integral_endpoint (y.val.property j)).mp (y.property.1 j hj))

theorem residue_injective : Function.Injective (residueOf (F := F) (m := m) (q := q) (k := k)) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply castGrid_closed.injective
  apply F.coord.injective
  exact funext fun j => trim_inj (x.val.property j) (y.val.property j) (congrFun he j)

theorem marked_corner (F : Frame β ι) (m : β → Prop) (q : Space ι)
    (hv : ∀ j, F.coord q j ≠ 0) (hk : (∑ j, digit (F.coord q j)) = k) :
    ∃ y : markedBox F m q k, residueOf y = 0 := by
  let n := fun j => digit (F.coord q j)
  let y : F.Box (F.coord q) :=
    ⟨F.shift n,fun j => by rw [F.shift_coord]; exact (window_digit (hv j)).1⟩
  have hm : admissible m (F.coord (castGrid y.val)) := by
    rw [show y.val = F.shift n from rfl,F.shift_coord]
    exact fun j _ => ⟨n j,by simp⟩
  have he : y.val.1.toNat = k := by
    change (∑ j, (n j : ℤ)).toNat = k
    rw [← Nat.cast_sum,Int.toNat_natCast]
    exact hk
  refine ⟨⟨y,hm,he⟩,funext fun j => ?_⟩
  change trim (F.coord (castGrid (F.shift n)) j) = 0
  rw [F.shift_coord]
  exact (window_digit (hv j)).2

/-- A new frame agrees with its parent on vectors whose removed coordinate is zero. -/
def replaceAt (F G : Frame β ι) (z : β → ℝ) (i : β) : Prop :=
  ∀ x, signs z (F.coord x) (G.coord x) i

theorem replaceAt.fixed {G : Frame β ι} {i : β} (h : replaceAt F G z i)
    {w : Space ι} (hw : F.coord w i = 0) : G.coord w = F.coord w := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [(h w).1,slope,hw,zero_div]
  rw [(h w).2 j hj,slope,hw,zero_div,zero_mul,sub_zero]

theorem transport {G : Frame β ι} {i : β} (y : markedBox F m q k)
    (h : replaceAt F G z i) (hv : ∀ j, G.coord q j ≠ 0)
    (hz : ∀ j, 0 ≤ z j) (hi : i ∈ active z (coordsOf y))
    (hs : score (active z (coordsOf y)) (slope z (F.coord q)) i =
      below (active z (coordsOf y)) (slope z (F.coord q)) 0) :
    ∃ w : markedBox G (fun j => m j ∨ j = i) q k, residueOf w = residueOf y := by
  let n := fun j => move (F.coord q j) (coordsOf y j)
  let p := fun j => move (G.coord q j) (coordsOf y j)
  let r := y.val.val - F.shift n
  have hr : F.coord (castGrid r) = residueOf y := by
    unfold r
    rw [map_sub,map_sub,F.shift_coord]
    exact funext fun j => recover (y.val.property j)
  have hi' : trim (coordsOf y i) = 0 := (mem_filter.mp hi).2
  have hg : G.coord (castGrid r) = residueOf y :=
    (h.fixed ((congrFun hr i).trans hi')).trans hr
  let w := r + G.shift p
  have hw (j : β) : G.coord (castGrid w) j = trim (coordsOf y j) + move (G.coord q j) (coordsOf y j) := by
    unfold w
    rw [map_add,map_add,hg,G.shift_coord]
    rfl
  have hb (j : β) : window (G.coord q j) (G.coord (castGrid w) j) ∧
      trim (G.coord (castGrid w) j) = trim (coordsOf y j) := by
    rw [hw]
    exact restore (y.val.property j) (hv j)
  have hm : admissible (fun j => m j ∨ j = i) (G.coord (castGrid w)) := by
    intro j hj
    apply (integral_endpoint (hb j).1).mpr
    apply trim_zero.mp
    rw [(hb j).2]
    rcases hj with hj|rfl
    · exact marked_zero y j hj
    exact hi'
  have ht : w.1.toNat = k := by
    have he : ∑ j, n j = ∑ j, p j := move_sum (h q) hi hz hs
    change (y.val.val.1 - (∑ j, (n j : ℤ)) + (∑ j, (p j : ℤ))).toNat = k
    rw [← Nat.cast_sum,← Nat.cast_sum,he,sub_add_cancel]
    exact y.property.2
  exact ⟨⟨⟨w,fun j => (hb j).1⟩,hm,ht⟩,funext fun j => (hb j).2⟩

end Stellar

end AlgebraicLifting.HStarV7
