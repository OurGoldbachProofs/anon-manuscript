import AlgebraicLifting.Ehrhart.ConeSlices
import AlgebraicLifting.MixedVolume.VolumeTorusLaurent

/-! A lattice simplex is used through its homogenized coordinate system.
The inverse matrix need not be integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume

abbrev Grid (ι : Type) := ℤ × (ι → ℤ)
variable {β ι : Type}

theorem embedGrid (v : ι → ℤ) : embedZ v = fun i => (v i : ℝ) := rfl

def castGrid : Grid ι →+ Space ι where
  toFun y := (y.1,embedZ y.2)
  map_zero' := by ext <;> simp [embedGrid]
  map_add' y z := by ext <;> simp [embedGrid]

theorem castGrid_closed : IsClosedEmbedding (castGrid (ι := ι)) :=
  Real.isClosedEmbedding_intCast.prodMap
    (IsClosedEmbedding.piMap (fun _ : ι => Real.isClosedEmbedding_intCast))

variable [Fintype β] [Fintype ι]

structure Frame (β ι : Type) [Fintype β] where
  vertices : β → ι → ℤ
  coord : Space ι ≃ₗ[ℝ] (β → ℝ)
  inverse : ∀ x, coord.symm x = liftMap (embedZ ∘ vertices) x

def Frame.shift (F : Frame β ι) (n : β → ℕ) : Grid ι :=
  (∑ i, (n i : ℤ), ∑ i, n i • F.vertices i)

variable (F : Frame β ι)

omit [Fintype ι] in
theorem Frame.height (x : Space ι) : ∑ i, F.coord x i = x.1 := by
  have e := (F.inverse (F.coord x)).symm.trans (F.coord.symm_apply_apply x)
  exact congrArg Prod.fst e

include F in
theorem Frame.size : Fintype.card β = Fintype.card ι + 1 := by
  rw [← Module.finrank_pi ℝ,← F.coord.finrank_eq,Module.finrank_prod,Module.finrank_self,
    Module.finrank_pi,Nat.add_comm]

omit [Fintype ι] in
theorem Frame.shift_coord (n : β → ℕ) :
    F.coord (castGrid (F.shift n)) = fun i => (n i : ℝ) := by
  apply F.coord.symm.injective
  rw [F.coord.symm_apply_apply,F.inverse]
  ext i <;> simp [shift,castGrid,liftMap,embedGrid,Finset.sum_apply,nsmul_eq_mul]

def window (v a : ℝ) : Prop := side v a ∧ side (-v) (1-a)

theorem window.lt {v a : ℝ} (h : window v a) (hv : 0 < v) : a < 1 := by
  have hs := h.2.1
  exact lt_of_le_of_ne (by linarith) (fun e => by
    have := h.2.2 (by linarith)
    linarith)

theorem window.unique {v a b : ℝ} {n m : ℕ} (ha : window v a) (hb : window v b)
    (h : a + n = b + m) : n = m := by
  have ht (x y : ℝ) (hx : window v x) (hy : window v y) : x < y + 1 := by
    have hx' := hx.2.1
    have hy' := hy.1.1
    by_cases h : y = 0
    · linarith [hx.lt (hy.1.2 h)]
    linarith [lt_of_le_of_ne hy' (Ne.symm h)]
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hl
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hl
    linarith [ht a b ha hb]
  have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hl
  linarith [ht b a hb ha]

theorem window.peel {v a : ℝ} (hv : v ≠ 0) (h : side v a) :
    ∃ n : ℕ, window v (a-n) := by
  rcases hv.lt_or_gt with hn|hp
  · have ha : 0 < a := h.1.lt_of_ne (fun e => hn.not_gt (h.2 e.symm))
    have hc : 0 < ⌈a⌉ := Int.ceil_pos.mpr ha
    refine ⟨(⌈a⌉-1).toNat,?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_one]
    have h₁ := Int.le_ceil a
    have h₂ := Int.ceil_lt_add_one a
    exact ⟨⟨by linarith,by intro e; linarith⟩,by constructor <;> intros <;> linarith⟩
  refine ⟨⌊a⌋.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr h.1)]
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  exact ⟨⟨by linarith,fun _ => hp⟩,by constructor <;> intros <;> linarith⟩

def Frame.Box (v : β → ℝ) :=
  {x : Grid ι // ∀ i, window (v i) (F.coord (castGrid x) i)}

instance (v : β → ℝ) : Finite (F.Box v) := by
  let K := Set.Icc (0 : β → ℝ) (fun _ => 1)
  have hc : IsCompact K := isCompact_Icc
  have hc' := castGrid_closed.isCompact_preimage
    (hc.image F.coord.symm.toLinearMap.continuous_of_finiteDimensional)
  unfold Frame.Box
  apply (Set.finite_coe_iff (s := {x : Grid ι | ∀ i, window (v i) (F.coord (castGrid x) i)})).mpr
  apply hc'.finite_of_discrete.subset
  intro x hx
  refine ⟨F.coord (castGrid x),⟨fun i => (hx i).1.1,?_⟩,F.coord.symm_apply_apply _⟩
  intro i
  exact sub_nonneg.mp (hx i).2.1

end AlgebraicLifting.Ehrhart
