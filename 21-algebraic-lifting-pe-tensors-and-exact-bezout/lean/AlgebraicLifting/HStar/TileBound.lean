import AlgebraicLifting.HStar.TilePartition
import AlgebraicLifting.HStar.TileChart

/-! Every upper vertex contributes a distinguished lattice point at height equal to its number of open facets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan

section Boxes
variable {β ι : Type} [Fintype β] [Fintype ι] (F : Frame β ι) {u : β → ℝ}

omit [Fintype ι] in
/-- In the fundamental box put 1 on open facets and 0 elsewhere. -/
theorem corner_height (hu : ∀ i, u i ≠ 0) :
    ∃ z : F.Box u, z.val.1.toNat = (univ.filter fun i => u i < 0).card := by
  let a (i : β) := if u i < 0 then 1 else 0
  have ha (i : β) : window (u i) (F.coord (castGrid (F.shift a)) i) := by
    rw [F.shift_coord]
    delta window
    rcases (hu i).lt_or_gt with hi|hi
    · simp [a,hi,side]
    simp [a,hi,hi.not_gt,side]
  refine ⟨⟨F.shift a,ha⟩,?_⟩
  change (∑ i, (a i : ℤ)).toNat = _
  rw [← Nat.cast_sum,Int.toNat_natCast,card_filter]

theorem corner_coeff (hu : ∀ i, u i ≠ 0) :
    1 ≤ (F.numerator u).coeff (univ.filter fun i => u i < 0).card := by
  obtain ⟨z,hz⟩ := corner_height F hu
  rw [Frame.numerator,finsetSum_coeff]
  refine le_trans ?_ (single_le_sum (fun y _ => ?_) (mem_univ z))
  · rw [coeff_X_pow,hz,ite_eq_left rfl]
  rw [coeff_X_pow]
  split <;> norm_num

end Boxes

variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {v : α → Fin d → ℤ} {o : α} (B : Cap (embedZ ∘ v) o)

namespace Cap

theorem tile_negatives (x : B.roof) (q : Space (Fin d)) :
    (univ.filter fun i => (B.tile x).coord q i < 0).card =
      (B.negative (tilt (embedZ (v o)) q) x.val).card := by
  classical
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(B.mem_marks _ _).mp i.property,(mem_filter.mp hi).2⟩
  intro i hi
  obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
  exact ⟨⟨i,(B.mem_marks _ _).mpr ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

theorem layer_bound (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v))))
    {q : Space (Fin d)} (hq : q ∈ interior (Ehrhart.cone (liftMap (embedZ ∘ v)))) (hq₀ : 0 < q.1)
    (hg : B.transverse (tilt (embedZ (v o)) q)) (k : ℕ) :
    ((B.layer (tilt (embedZ (v o)) q) k).card : ℝ) ≤
      (hStar (convexHull ℝ (Set.range (embedZ ∘ v)))).coeff k := by
  rw [B.tile_numerator ho hq hq₀ hg,finsetSum_coeff,layer,card_filter,
    ← sum_finset_coe,Nat.cast_sum]
  apply sum_le_sum
  intro x _
  split
  · rename_i hk
    have h := corner_coeff (B.tile x) (B.tile_nonzero x hg)
    rw [B.tile_negatives,hk] at h
    rw [Nat.cast_one]
    exact h
  obtain ⟨n,hn⟩ := box_integral (B.tile x) ((B.tile x).coord q) k
  rw [Nat.cast_zero,hn]
  exact Nat.cast_nonneg _

end Cap

/-- A single perturbation works in all degrees and points downward
on the extra facet of the truncated chamber. -/
theorem tile_bound (ho : embedZ (v o) ∈ interior (convexHull ℝ (Set.range (embedZ ∘ v)))) :
    ∃ q : U d, B.transverse q ∧
      (∀ x ∈ (B.D.K B.h).extremePoints ℝ, B.D.L none x = B.h none → q (B.dualRow x none) < 0) ∧
      ∀ k : ℕ, ((B.layer q k).card : ℝ) ≤
        (hStar (convexHull ℝ (Set.range (embedZ ∘ v)))).coeff k := by
  obtain ⟨p,hp,hp₀,hg,hb⟩ := B.generic_tilt ho
  exact ⟨_,hg,hb,B.layer_bound ho hp hp₀ hg⟩

end AlgebraicLifting.HStar
