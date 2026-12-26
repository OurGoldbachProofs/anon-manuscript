import AlgebraicLifting.LogConcave.Isoperimetry
import AlgebraicLifting.Ehrhart.BMEquality

/-! Equality in the first variation inequality and in Euclidean isoperimetry. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Ehrhart.Brunn
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P Q : Set (ι → ℝ)}

theorem term_self (p : Body P) : term P P 1 = volume.real P := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [term,coeff_one P P i,Function.update_eq_self,mixedVolume_unmixed _ p.convex p.ne,
    mul_div_cancel_left₀ _ (by positivity)]

theorem term_copy (p : Body P) {s : ℝ} (hs : 0 ≤ s) (v : ι → ℝ) :
    term P ({v} + s • P) 1 = s * volume.real P := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f := Function.update (fun _ : ι => P) i (s • P)
  have e : Function.update (fun _ : ι => P) i ({v} + s • P) =
      fun j => {Function.update (0 : ι → ι → ℝ) i v j} + f j := by
    funext j
    by_cases hj : j = i
    · simp [hj,f]
    simp only [f,Function.update_of_ne hj,Pi.zero_apply]
    exact (zero_add (M := Set (ι → ℝ)) P).symm
  rw [term,coeff_one P _ i,e,mixedVolume_translate]
  unfold f
  rw [mixed_smul (fun _ => p) i p hs,Function.update_eq_self,mixedVolume_unmixed _ p.convex p.ne,
    mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem tangent_equality (p : Body P) (q : Body Q) (hp : 0 < volume.real P)
    (h : term P Q 1 ≤ radius Q * radius P ^ (Fintype.card ι - 1)) :
    radius (P+Q) = radius P + radius Q := by
  refine le_antisymm ?_ (radius_add p.compact q.compact p.ne q.ne)
  have hu := tangent p q hp (show (0:ℝ) ≤ 1 by norm_num)
  dsimp only at hu
  rw [one_smul,one_mul,← div_div] at hu
  exact hu.trans (add_le_add le_rfl
    ((div_le_iff₀ (pow_pos (radius_pos hp) _)).mpr h))

theorem minkowski_first_eq_iff (p : Body P) (q : Body Q)
    (hp : 0 < volume.real P) (hq : 0 < volume.real Q) :
    term P Q 1 ^ Fintype.card ι = volume.real P ^ (Fintype.card ι - 1) * volume.real Q ↔
    ∃ s : ℝ, 0 < s ∧ ∃ v : ι → ℝ, Q = {v} + s • P := by
  constructor
  · intro he
    have h : term P Q 1 ≤ radius Q * radius P ^ (Fintype.card ι - 1) := by
      rw [← pow_le_pow_iff_left₀ (term_nonneg p q 1)
        (mul_nonneg (radius_nonneg Q) (pow_nonneg (radius_nonneg P) _)) (show Fintype.card ι ≠ 0 from Fintype.card_ne_zero),
        he,mul_pow,radius_pow,pow_right_comm,radius_pow,mul_comm]
    obtain ⟨v,hv⟩ := equality_homothety p.compact q.compact p.convex q.convex hp hq
      (tangent_equality p q hp h)
    exact ⟨_,div_pos (radius_pos hq) (radius_pos hp),v,hv.trans Set.singleton_add.symm⟩
  rintro ⟨s,hs,v,rfl⟩
  rw [term_copy p hs.le,translate_volume,volume_dilate P hs.le,mul_pow,mul_left_comm,
    ← pow_succ,Nat.sub_add_cancel (show 1 ≤ Fintype.card ι from Fintype.card_pos)]

theorem equal_volume_translation (p : Body P) (q : Body Q)
    (hp : 0 < volume.real P) (hq : 0 < volume.real Q)
    (h : volume.real Q = volume.real P) (ht : term P Q 1 ≤ volume.real P) :
    ∃ v : ι → ℝ, Q = P + {v} := by
  have he : radius Q = radius P := by rw [radius,radius,h]
  have h' : term P Q 1 ≤ radius Q * radius P ^ (Fintype.card ι - 1) := by
    rw [he,← pow_succ',Nat.sub_add_cancel (show 1 ≤ Fintype.card ι from Fintype.card_pos),radius_pow]
    exact ht
  obtain ⟨v,hv⟩ := equality_homothety p.compact q.compact p.convex q.convex hp hq
    (tangent_equality p q hp h')
  rw [he,div_self (radius_pos hp).ne',one_smul] at hv
  exact ⟨v,(hv.trans Set.singleton_add.symm).trans (add_comm _ _)⟩

/-- The positive radius prevents lower-dimensional equality cases. -/
def Round (P : Set (ι → ℝ)) := ∃ r : ℝ, 0 < r ∧ ∃ z, P = {z} + r • unitBall ι

omit [DecidableEq ι] [Nonempty ι] in
theorem round_iff : Round P ↔ ∃ s : ℝ, 0 < s ∧ ∃ z, unitBall ι = {z} + s • P := by
  have flip (A B : Set (ι → ℝ)) {s : ℝ} (hs : 0 < s) {v} (h : B = {v} + s • A) :
      ∃ r : ℝ, 0 < r ∧ ∃ z, A = {z} + r • B := by
    refine ⟨s⁻¹,inv_pos.mpr hs,-(s⁻¹ • v),?_⟩
    rw [h,smul_add,Set.smul_set_singleton,inv_smul_smul₀ hs.ne',← add_assoc,
      Set.singleton_add_singleton,neg_add_cancel]
    exact (zero_add A).symm
  constructor <;> rintro ⟨_,hs,_,h⟩ <;> exact flip _ _ hs h

theorem isoperimetric_plane_iff {A : Set (Fin 2 → ℝ)} (p : Body A) (hp : 0 < volume.real A) :
    4 * Real.pi * volume.real A = surface A ^ 2 ↔ Round A := by
  unfold surface
  rw [round_iff,← minkowski_first_eq_iff p (unitBall_body _) hp (by rw [disk_area]; exact Real.pi_pos),
    disk_area,variation]
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem isoperimetric_space_iff {A : Set (Fin 3 → ℝ)} (p : Body A) (hp : 0 < volume.real A) :
    36 * Real.pi * volume.real A ^ 2 = surface A ^ 3 ↔ Round A := by
  unfold surface
  rw [round_iff,← minkowski_first_eq_iff p (unitBall_body _) hp (by rw [sphere_volume]; positivity),
    sphere_volume,variation]
  norm_num
  constructor <;> intro h <;> linarith only [h]

end AlgebraicLifting.Uniqueness
